"""Replay the AnTT translations of one or all Verified Bible batches.

The JSON Lines receipt format follows Verified Talmud's AnTT/check.py.
Parallel checking is the default. A successful receipt requires both kernels.
"""

import argparse
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import kernel_pair, replay
else:
    import kernel_pair

    import replay


def cpu_count():
    count = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1
    try:
        quota, period = Path("/sys/fs/cgroup/cpu.max").read_text().split()
        count = min(count, max(1, int(quota) // int(period)))
    except (OSError, ValueError, ZeroDivisionError):
        pass
    return count


def manifest(path, memory=None):
    data = path.read_bytes()
    batch = json.loads(data)
    verdict = re.fullmatch(
        r"PASSED: (\d+) of (\d+) declarations; each kernel checked (\d+) items", batch["verdict"]
    )
    if (
        not verdict
        or verdict[1] != verdict[2]
        or not batch["targets"]
        or int(verdict[3]) < int(verdict[1])
    ):
        raise ValueError(f"Unexpected original verdict for {path.stem}")
    limit = memory or batch.get("task_memory", "8GiB")
    receipt = dict(
        batch=path.stem,
        sha256=sha256(data).hexdigest(),
        count=len(batch["targets"]),
        limit=limit,
        each=int(verdict[3]),
        both="passed",
    )
    return batch, receipt


def compare(files, stream, memory=None):
    wanted = {f.stem: manifest(f, memory)[1] for f in files}
    if len(wanted) != len(files):
        raise ValueError("Repeated batch name")
    for line in stream:
        row = json.loads(line)
        if (
            not isinstance(row, dict)
            or not isinstance(row.get("batch"), str)
            or wanted.pop(row["batch"], None) != row
        ):
            raise ValueError("Unknown, different or repeated receipt")
    if wanted:
        raise ValueError(f"Missing {len(wanted)} batch receipts")


def check(path, args):
    batch, receipt = manifest(path, args.memory_limit)
    limits = ["--memory-limit", receipt["limit"], "--step-limit", "500000000"]
    common = [
        "-j",
        str(args.workers),
        *limits,
        "--arena-nodes",
        "1073741823",
        "--allow-native-ext",
        "nat",
        "--allow-axioms",
        "Prim.Axiom.ac,Prim.Axiom.lem,ml.Base.Choice.eps",
    ]
    with TemporaryDirectory() as tmp:
        project = Path(tmp).resolve() / "proof"
        replay.extract(batch, project, args.antt_root)
        cache = project / "cache"
        cache.mkdir()
        front = subprocess.run(
            ["antt", "check", "-j", str(args.elab_workers), *limits, "src"],
            cwd=project,
            env={**os.environ, "ANTT_CACHE_DIR": str(cache)},
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if (
            front.returncode
            or "1 library checked together:" not in front.stdout
            or re.search(r"\b[1-9]\d* (?:rejected|with holes|not\b)", front.stdout)
        ):
            raise ValueError(f"Elaboration failed for {path.stem}\n{front.stdout[-1500:]}")
        result = kernel_pair.run_pair(cache, common, receipt["each"], args.parallel, echo=False)
        if args.timing:
            print(
                json.dumps({"batch": path.stem, "workers": args.workers, **result}),
                file=sys.stderr,
                flush=True,
            )
    if kernel_pair.digest(path) != receipt["sha256"]:
        raise ValueError(f"Changed manifest for {path.stem}")
    return receipt


def workers_for(args, batches):
    """Allocate workers for the number of batches that can actually run together."""
    cores = max(1, cpu_count() // batches)
    return args.requested_workers or max(1, min(3, cores // (2 if args.parallel else 1)))


def groups(files, jobs):
    """Separate memory-intensive batches, keeping both kernels active within each."""
    if jobs == 1 or len(files) <= 1:
        yield files
        return
    ordinary, large = [], []
    for f in files:
        items = manifest(f)[1]["each"]
        (large if items >= 70000 else ordinary).append(f)
    if ordinary:
        yield ordinary
    for f in large:
        yield [f]


def arguments(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    select = p.add_mutually_exclusive_group(required=True)
    select.add_argument("theorem", nargs="?", help="exact name in theorems.json")
    select.add_argument("--all", action="store_true", help="check all registered batches")
    select.add_argument(
        "--compare", type=Path, help="compare a full report with the manifests without running kernels"
    )
    mode = p.add_mutually_exclusive_group()
    mode.add_argument(
        "--parallel-kernels",
        dest="parallel",
        action="store_true",
        help="check simultaneously (default)",
    )
    mode.add_argument(
        "--serial-kernels", dest="parallel", action="store_false", help="use only when memory is tight"
    )
    p.set_defaults(parallel=True)
    p.add_argument("--jobs", type=int, default=1, help="batches at a time")
    p.add_argument("--workers", type=int, help="threads for each kernel (default up to three)")
    p.add_argument("--elab-workers", type=int, help="threads per front end (default up to two)")
    p.add_argument("--memory-limit", help="per-task limit for both kernels and the front end")
    p.add_argument("--antt-root", type=Path, help="AnTT directory containing lib (default /opt/antt)")
    p.add_argument(
        "--timing", action="store_true", help="record cache digest and kernel timings on stderr"
    )
    args = p.parse_args(argv)
    if not 1 <= args.jobs <= 1024:
        p.error("Set --jobs to a positive integer up to 1024")
    batches = 1 if args.theorem else args.jobs
    cores = max(1, cpu_count() // batches)
    args.requested_workers = args.workers
    if args.workers is None:
        args.workers = workers_for(args, batches)
    if args.elab_workers is None:
        args.elab_workers = min(2, cores)
    if not all(1 <= n <= 1024 for n in (args.elab_workers, args.workers)):
        p.error("Each worker count must be between 1 and 1024")
    return args


def main():
    args = arguments()
    base = replay.root / "batches"
    if args.theorem:
        index = replay.read("theorems.json")
        if args.theorem not in index:
            raise SystemExit("Use an exact Lean name from theorems.json")
        files = [base / replay.safe(index[args.theorem][0] + ".json")]
    else:
        files = sorted(base.glob("*.json"))
        if len(files) != replay.read("summary.json")["batches"]:
            raise SystemExit("Incomplete batch directory")
    if args.compare:
        with args.compare.open(encoding="utf8") as stream:
            compare(files, stream, args.memory_limit)
        print(f"Matched {len(files):,} receipts to their manifests. No proofs were run.")
        return 0
    replay.variants = replay.read("packs.json")
    failed = False
    for group in groups(files, args.jobs):
        active = min(args.jobs, len(group))
        args.workers = workers_for(args, active)
        with ThreadPoolExecutor(max_workers=active) as pool:
            jobs = {pool.submit(check, f, args): f for f in group}
            for job in as_completed(jobs):
                try:
                    print(json.dumps(job.result(), sort_keys=True), flush=True)
                except (KeyError, OSError, subprocess.SubprocessError, ValueError, SystemExit) as error:
                    print(jobs[job].name, error, file=sys.stderr, flush=True)
                    failed = True
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
