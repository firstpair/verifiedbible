"""Look up a theorem, extract its checked batch or audit the entire distribution."""
import argparse
import collections
import functools
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent


def read(name):
    return json.loads((root / name).read_text(encoding="utf8"))


def require(condition, message):
    if not condition:
        raise SystemExit(f"Audit failed at {message}")


def safe(name):
    path = Path(name)
    require(not path.is_absolute() and ".." not in path.parts, name)
    return path


@functools.lru_cache(maxsize=2)
def unpack(pack):
    return subprocess.check_output(["zstd", "-qdc", root / safe(pack)])


def source(name, digest):
    if name in variants:
        pack, start, size = variants[name]
        data = unpack(pack)[start:start + size]
    else:
        data = (root / safe(name)).read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, name)
    return data


def source_links():
    """Find the checked declaration of each registered theorem in the public source tree."""
    modules = collections.defaultdict(dict)
    for theorem, (_, name, symbol, _) in index.items():
        require(name.startswith("sources/src/") and symbol not in modules[name], theorem)
        modules[name][symbol] = theorem
    links = {}
    for name, symbols in modules.items():
        with (root / safe(name)).open(encoding="utf8") as src:
            for number, line in enumerate(src, 1):
                if line.startswith(("pub ", "abbrev pub ")):
                    parts = line.removeprefix("abbrev ").split(maxsplit=2)
                    if len(parts) == 3 and parts[1] in symbols and parts[2].startswith(":"):
                        theorem = symbols[parts[1]]
                        require(theorem not in links, theorem)
                        links[theorem] = f"AnTT/{name}#L{number}"
    require(links.keys() == index.keys(), "source links")
    return links


def check_repair(data, row):
    """The repaired signature and proof occupy one declaration in the checked source."""
    symbol = row.get("symbol", row["name"].replace(".", "-"))
    head = ("pub " + symbol + " : ").encode()
    if b"abbrev " + head in data:
        head = b"abbrev " + head
    require(data.count(head) == 1, symbol)
    begin = data.index(head)
    end = data.find(b"\n\n", begin)
    text = data[begin:end if end >= 0 else len(data)].rstrip(b"\n")
    sep = ("\n" + symbol + " =").encode()
    require(text.count(sep) == 1, symbol)
    sig, proof = text.split(sep, 1)
    proof = sep[1:] + proof
    require(hashlib.sha256(sig).hexdigest() == row["signature"], symbol + " type")
    require(hashlib.sha256(proof).hexdigest() == row["after"] != row["before"], symbol + " proof")
    if "entries" in row:
        require(proof.count(b"  cons_row (\n") == row["entries"], symbol)
        require(proof.count(b" one_list)") == row["moving"] <= row["entries"], symbol)
    else:
        require(proof.count(b"(translation-nat_eq j)") == row["translation_calls"], symbol)
        require(b"let one_page :" in proof and b"(one_page i)" in proof, symbol)


def audit():
    summary = read("summary.json")
    inputs = read("inputs.json")
    snapshot = hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()
    require(snapshot == summary["input_sha256"] and snapshot[:40] == summary["base"], "snapshot")
    if args.talmud_root:
        imported = read("imports.json")
        require(len(imported) == summary["imports"], "import count")
        for name, digest in imported.items():
            path = args.talmud_root / safe(name)
            require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, name)
        print(f"Matched {len(imported):,} imported VerifiedTalmud files.")
    for name, digest in inputs.items():
        data = (root.parent / safe(name)).read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, name)
    hashes = {}
    seen = set()
    batches = list((root / "batches").glob("*.json"))
    fixes = collections.defaultdict(list)
    volumes, lists = {}, {}
    for path in batches:
        batch = read(path)
        require(batch["verdict"].startswith("PASSED:"), path)
        if "parallel_kernels" in batch:
            pair = batch["parallel_kernels"]
            require(pair["parallel"] is True and set(pair["kernels"]) == {"new", "proved"}, path)
            a, b = pair["kernels"].values()
            require(a["exit"] == b["exit"] == 0 and a["items"] == b["items"] > 0, path)
            require(a["modules"] == b["modules"] > 0 and min(a["threads"], b["threads"]) > 0, path)
            require(max(a["start"], b["start"]) < min(a["end"], b["end"]), path)
            require(batch["verdict"].endswith(f"each kernel checked {a['items']} items"), path)
        require(batch["inputs"]["bible"] == summary["base"], path)
        require(batch["inputs"]["talmud"] == summary["talmud"], path)
        for name, digest in batch["files"].values():
            require(hashes.setdefault(name, digest) == digest, name)
        for row in batch.get("proof_repairs", []):
            module = row["name"].removeprefix("Bible.").removesuffix(".volume.nat_eq")
            rel = "src/" + module.replace(".", "/") + ".antt"
            loc, _ = batch["files"][rel]
            fixes[loc].append(row)
            fingerprint = (row["signature"], row["before"], row["after"])
            require(volumes.setdefault(row["name"], fingerprint) == fingerprint, row["name"])
        if "citation_proofs" in batch:
            rows = batch["citation_proofs"]["proofs"]
            require(len(rows) == 7 and sum(r["entries"] for r in rows) == 2312, path)
            loc, _ = batch["files"]["src/Citations/Directory.antt"]
            fixes[loc].extend(rows)
            lists[path.stem] = {r["name"] for r in rows}
        locations = {entry[0] for entry in batch["files"].values()}
        for name in batch["targets"]:
            label, loc, symbol, _ = index[name]
            require(label == path.stem and loc in locations and symbol and name not in seen, name)
            seen.add(name)
    require(len(batches) == summary["batches"], "batch count")
    require(seen == set(index) and len(seen) == summary["verified"], "coverage")
    require(collections.Counter(row[3] for row in index.values()) == summary["axioms"], "axioms")
    require(set(variants) <= hashes.keys(), "variants")
    require(len(volumes) == 20 and sum(map(len, fixes.values())) == 48, "reconstructed proofs")
    require(len(lists) == 2 and len(set.intersection(*lists.values())) == 7, "citation lists")
    for name in sorted(hashes, key=lambda n: variants.get(n, [""])[0]):
        data = source(name, hashes[name])
        for row in fixes.get(name, []):
            check_repair(data, row)
    print("Matched 34 volume and 14 citation-list proof terms and their signatures in two batches.")
    print(f"Matched {len(seen):,} targets in {len(batches):,} batches and {len(hashes):,} source files.")


def extract(batch, dest, antt):
    dest.mkdir(parents=True, exist_ok=False)
    project = batch["project"]
    if antt:
        lib = antt.resolve() / "lib"
        project["mounts"] = {"std": str(lib), "native": str(lib / "native")}
    (dest / "antt-project.json").write_text(json.dumps(project, indent=2))
    for rel, (name, digest) in batch["files"].items():
        path = dest / safe(rel)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source(name, digest))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("theorem", nargs="?")
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--links", type=Path, help="write a new JSON file of repository-relative source links")
    parser.add_argument("--extract", type=Path)
    parser.add_argument("--antt-root", type=Path)
    parser.add_argument("--talmud-root", type=Path, help="also audit the Lean dependency in this checkout")
    args = parser.parse_args()
    if args.talmud_root and not args.audit:
        parser.error("--talmud-root requires --audit")
    index = read("theorems.json")
    variants = read("packs.json")
    if args.audit or args.links:
        links = source_links()
    if args.audit:
        audit()
    if args.links:
        with args.links.open("x", encoding="utf8") as out:
            json.dump(links, out, sort_keys=True, ensure_ascii=False, indent=1)
            out.write("\n")
    if args.theorem:
        if args.theorem not in index:
            parser.error("Use an exact Lean name from theorems.json")
        label, path, symbol, axioms = index[args.theorem]
        batch = read(safe(f"batches/{label}.json"))
        print(label, path, symbol, axioms, batch["verdict"], sep="\n")
        if args.extract:
            extract(batch, args.extract, args.antt_root)
    elif not (args.audit or args.links) or args.extract:
        parser.error("Provide a theorem name, --audit or --links")
