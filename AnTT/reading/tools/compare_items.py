"""Compare the item directories of the original and quoted Bible citation projects.

The encoding is described by antt-formats/src/{head,directory}.rs and
antt-bytes/src/bytes.rs in the pinned Rattle checkout. This is a census,
independent of the proof checks performed by the two stock kernels.
"""
from collections import defaultdict
import argparse
import hashlib
import json
from pathlib import Path
import re
import os
import subprocess
import sys
from tempfile import TemporaryDirectory


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def header(stream):
    """Stop at --@ head. Large interfaces and proof bodies stay on disk."""
    fields = {}
    for line in stream:
        require(line.startswith(b"--@ "), "Malformed header")
        if line.startswith(b"--@ head "):
            break
        name, _, value = line[4:].rstrip(b"\n").partition(b" ")
        if name in {b"antt-checked", b"module", b"source", b"items", b"declarations",
                    b"directory", b"shows", b"reads"}:
            require(name not in fields, "Repeated header field")
            fields[name] = value
    else:
        raise ValueError("Missing header boundary")
    require(fields.get(b"antt-checked") == b"98", "Expected stock artifact version 98")
    return fields


def decode(data):
    """Read the ADR2 item directory without interpreting any proof."""
    require(data.startswith(b"ADR2"), "Missing ADR2 directory")
    cursor = 4

    def number():
        nonlocal cursor
        total = 0
        for shift in range(0, 70, 7):
            require(cursor < len(data), "Truncated directory")
            b = data[cursor]
            cursor += 1
            total |= (b & 127) << shift
            if b < 128:
                return total
        raise ValueError("Long integer in directory")

    def name():
        nonlocal cursor
        length = number()
        require(length <= len(data) - cursor, "Truncated name")
        cursor += length
        return data[cursor-length:cursor].decode("utf-8")

    def count():
        n = number()
        require(n <= len(data) - cursor, "Directory count too large")
        return n

    modules = count()
    for _ in range(modules):
        name()
    outside = count()
    for _ in range(outside):
        require(number() < modules, "Invalid module index")
        name()
    result = []
    items = count()
    for _ in range(items):
        number()
        key = name()
        kind = min(number(), 2)
        statement = number()
        require(statement in (0, 1), "Bad statement flag")
        for bound in (items, outside) * (2 if statement else 1):
            for _ in range(count()):
                require(number() < bound, "Invalid item dependency")
        axioms = [name() for _ in range(count())] if statement else None
        result.append([key, kind, axioms])
    require(cursor == len(data), "Directory size mismatch")
    return result


def module(stream):
    fields = header(stream)
    name = fields[b"module"].decode("utf-8")
    reads = fields[b"reads"].split()
    require(reads[0] in (b"complete", b"incomplete"), f"{name} reads")
    tail = (int(reads[-1]) if reads[0] == b"complete" else 0) + int(fields[b"shows"])
    size = int(fields[b"directory"])
    require(0 < size <= stream.seek(0, 2) - tail, "Invalid directory extent")
    stream.seek(-tail-size, 2)
    entries = decode(stream.read(size))
    require(len(entries) == int(fields[b"items"]), f"Directory count in {name}")
    return name, {"entries": entries, "declarations": int(fields[b"declarations"]),
                  "source": fields[b"source"].decode("ascii")}


def census(cache):
    result = {}
    for file in sorted(cache.glob("*.oantt")) + sorted((cache / "long").glob("*.oantt")):
        require(file.is_file() and not file.is_symlink(), f"Unexpected artifact at {file}")
        with file.open("rb") as f:
            name, record = module(f)
        require(name not in result, f"Duplicate {name}")
        result[name] = record
    require(bool(result), "No stock artifacts")
    return result


DIRECTORY = "ml.Citations.Directory"
HELPER = re.compile(r"(citations[12]?_[a-z]{2,4}(?:-nat(?:_eq)?)?)\.@(0|[1-9][0-9]*)")
TEXT = "ml.LeanText"
TEXT_NAMES = {"charLit", "charList", "charList.@clauses", "strLit", "[]", "◌∷◌"}


def encoded(object_):
    return json.dumps(object_, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def source_index(folder, modules):
    """Bind every local artifact to its file, and return the project source digest."""
    files, names = {}, set()
    for file in sorted((folder / "src").rglob("*.antt")):
        require(file.is_file() and not file.is_symlink(), f"Unexpected local module {file}")
        parts = file.relative_to(folder / "src").with_suffix("").parts
        if parts[-1] == "Lib":
            parts = parts[:-1]
        key = ".".join(("ml", *parts))
        require(key not in names and key in modules, f"Unexpected module {key}")
        names.add(key)
        # In AnTT's --@ source field, Sha256.bytes feeds a little-endian
        # length before the file bytes. The release table uses ordinary SHA-256.
        local = hashlib.sha256(file.stat().st_size.to_bytes(8, "little"))
        raw = hashlib.sha256()
        with file.open("rb") as src:
            while block := src.read(1024 * 1024):
                local.update(block)
                raw.update(block)
        require(modules[key]["source"] == "sha256:" + local.hexdigest(), f"Source mismatch for {key}")
        files[file.relative_to(folder).as_posix()] = raw.hexdigest()
    require({m for m in modules if m == "ml" or m.startswith("ml.")} == names, "Local modules differ")
    return hashlib.sha256(json.dumps(sorted(files.items()), separators=(",", ":")).encode()).hexdigest()


def inventory(modules, quoted):
    """Keep the name, kind and statement axiom list of every non-auxiliary item."""
    require(DIRECTORY in modules and (TEXT in modules) == quoted, "Wrong citation project")
    if quoted:
        text = modules[TEXT]
        expected = sorted([[TEXT + "." + k, 2, None] for k in TEXT_NAMES])
        require(text["declarations"] == 5 and sorted(text["entries"]) == expected, "Different LeanText")
    index = {}
    numbers = defaultdict(list)
    for key, module_ in modules.items():
        if key == TEXT:
            continue
        entries = []
        seen = set()
        for item in module_["entries"]:
            name, kind, axioms = item
            require(name not in seen, f"Repeated kernel item {name}")
            seen.add(name)
            match = None
            if key == DIRECTORY and name.startswith(DIRECTORY + "."):
                match = HELPER.fullmatch(name[len(DIRECTORY) + 1:])
            if match:
                require(kind == 2 and axioms is None, f"Expected internal definition {name}")
                numbers[match[1]].append(int(match[2]))
            else:
                entries.append(item)
        # Include exact source identities of unchanged standard library modules.
        lib = None if key == "ml" or key.startswith("ml.") else module_["source"]
        index[key] = [module_["declarations"], sorted(entries), lib]
    owners = {e[0] for e in index[DIRECTORY][1] if e[1] == 2}
    for owner, ids in numbers.items():
        require(DIRECTORY + "." + owner in owners, f"Missing owner {owner}")
        require(sorted(ids) == list(range(len(ids))), f"Gap in {owner} auxiliaries")
    common = {
        "shared_modules": len(index),
        "shared_declarations": sum(v[0] for v in index.values()),
        "shared_items": sum(len(v[1]) for v in index.values()),
        "directory_items": len(index[DIRECTORY][1]),
        "index_sha256": hashlib.sha256(encoded(index)).hexdigest(),
    }
    return common, {owner: len(ids) for owner, ids in sorted(numbers.items())}


def compare(original, stock):
    """Only LeanText and numeric compiler helpers within citations may differ."""
    before, older = inventory(original, False)
    after, newer = inventory(stock, True)
    require(before == after, f"Item inventory changed {before} versus {after}")
    counts = {k: [older.get(k, 0), newer.get(k, 0)] for k in sorted(older.keys() | newer.keys())}
    return {**before, "helpers": counts}


def totals(report):
    """Return item totals for the archived and quoted projects independently."""
    require(all(type(report[k]) is int and report[k] > 0 for k in
                ("shared_modules", "shared_declarations", "shared_items", "directory_items")),
            "Unexpected shared counts")
    require(re.fullmatch("[a-f0-9]{64}", report["index_sha256"]), "Expected an item index digest")
    counts = report["helpers"]
    require(isinstance(counts, dict) and counts, "Missing auxiliary counts")
    for owner, pair in counts.items():
        require(HELPER.fullmatch(owner + ".@0") and isinstance(pair, list) and len(pair) == 2
                and all(type(i) is int and i >= 0 for i in pair) and any(pair),
                f"Invalid counts for {owner}")
    old = report["shared_items"] + sum(pair[0] for pair in counts.values())
    new = report["shared_items"] + len(TEXT_NAMES) + sum(pair[1] for pair in counts.values())
    return old, new


def examine(folder, cache, source_sha256):
    modules = census(cache)
    require(source_index(folder, modules) == source_sha256, "Different project source")
    return modules


def comparison_entry(root, label, args):
    """Reproduce a recorded exception from source in two fresh elaborations."""
    import collection as c
    import quote_project
    import kernel_pair
    sys.path.insert(0, str(root))
    import replay

    row = c.receipts(root / "reading")[label]
    doc, _ = c.load_batch(c.manifest(root, label), label, row)
    evidence = row["citation_check"]
    replay.variants = replay.read("packs.json")
    limit = row["limit"]
    with TemporaryDirectory(prefix="citation-") as tmp:
        old, new = Path(tmp) / "archive", Path(tmp) / "stock"
        replay.extract(doc, old, args.antt_root)
        quote_project.convert(old, new, jobs=args.jobs, reading=False)
        data = []
        for folder, result in ((old, evidence["original"]), (new, row)):
            require(c.source_digest(folder) == result["source_sha256"], f"Different input for {label}")
            cache = folder / "cache"
            cache.mkdir()
            front = subprocess.run(
                ["antt", "check", "-j", str(args.jobs), "--memory-limit", limit,
                 "--step-limit", "500000000", "src"], cwd=folder,
                env={**os.environ, "ANTT_CACHE_DIR": str(cache)}, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True, check=True,
            )
            require("1 library checked together:" in front.stdout
                    and not re.search(r"\b[1-9]\d* (?:rejected|with holes|not\b)", front.stdout),
                    f"Elaboration failed for {label}")
            modules = examine(folder, cache, result["source_sha256"])
            require(len(modules) == result["kernels"]["new"]["modules"], "Unexpected module count")
            common = ["-j", str(args.workers), "--memory-limit", limit, "--step-limit", "500000000",
                      "--arena-nodes", "1073741823", "--allow-native-ext", ",".join(result["extensions"]),
                      "--allow-axioms", ",".join(quote_project.AXIOMS)]
            checked = kernel_pair.run_pair(cache, common, expected=result["each"], parallel=True, echo=False)
            require(len(modules) == checked["kernels"]["new"]["modules"], "Incomplete kernel replay")
            data.append(modules)
    matched = compare(*data)
    require(matched == evidence["inventory"], f"Item names, kinds, axioms or counts changed in {label}")
    require(totals(matched) == (evidence["original"]["each"], row["each"]), "Different totals")
    return matched


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("batch", help="a manifest that imports Citations.Directory")
    parser.add_argument("--antt-root", type=Path, default=Path("/opt/antt"))
    parser.add_argument("-j", "--jobs", type=int, default=2)
    parser.add_argument("--workers", type=int, help="workers per kernel")
    params = parser.parse_args()
    if params.workers is None:
        params.workers = max(1, params.jobs // 2)
    if not 1 <= params.jobs <= 256 or not 1 <= params.workers <= 256:
        parser.error("Use 1 to 256 workers")
    report = comparison_entry(Path(__file__).resolve().parents[2], params.batch, params)
    print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True))
    print("Both projects match the published inventory and passed both kernels.", file=sys.stderr)
