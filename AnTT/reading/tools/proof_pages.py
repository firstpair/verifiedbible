#!/usr/bin/env python3
"""Bound the size of GitHub previews for proofs in long Bible modules."""
import argparse
from collections import defaultdict
from pathlib import Path
import sys

import collection as c

READING = Path(__file__).resolve().parents[1]


def pages(reading, fresh=None):
    # Rebuild from the exact editable declaration, including the entire proof.
    # The page headers do not participate in elaboration or the stock digests.
    path = fresh if fresh else reading / "excerpts"
    if fresh:
        path.mkdir()
    requested = defaultdict(dict)
    for name, (_, module, symbol, _) in c.theorems(reading.parent, reading).items():
        c.require(symbol not in requested[module], f"Repeated symbol at {name}")
        requested[module][symbol] = name
    number, locations, expected = 0, {}, set()
    for module, (_, editable, _) in sorted(c.digests(reading).items()):
        src = reading / c.safe(module + ".in")
        if module not in requested or src.stat().st_size <= 950_000:
            continue
        data = src.read_bytes()
        c.require(c.sha(data) == editable, f"Changed quoted file {src}")
        lines = data.decode("utf-8").split("\n")
        prefix = "AnTT/reading/" + module + ".in"
        found = locations["AnTT/" + module] = {}
        header = [
            "-- Complete declarations from " + prefix,
            "-- The numbers beside the Lean names refer to that file. See AnTT/reading/README.md.",
        ]
        page = []

        def finish():
            if not page:
                return
            file = path / f"{number:04}.txt"
            expected.add(file)
            content = ("\n".join(page) + "\n").encode("utf-8")
            c.require(len(content) < 450_000, f"Large preview {file}")
            if fresh:
                with file.open("xb") as output:
                    output.write(content)
            else:
                c.require(not file.is_symlink() and file.read_bytes() == content,
                          f"Changed proof excerpt {file}")

        for i, line in enumerate(lines):
            match = c.PUBLIC.match(line)
            if not match or match[1] not in requested[module]:
                continue
            name = requested[module].pop(match[1])
            end = lines.index("", i + 1)
            block = lines[i:end]
            c.require(any(x.startswith(match[1] + " ") for x in block[1:]), f"Missing proof of {name}")
            if not page or len(page) + len(block) + 2 > 1800:
                finish()
                number += 1
                page = list(header)
            page.extend(["", f"-- {name} · line {i+1}"])
            found[str(i+1)] = [number, len(page)+1]
            page.extend(block)
        finish()
        c.require(not requested[module], f"Missing declarations in {module}")
    c.require(expected and not path.is_symlink() and set(path.iterdir()) == expected,
              "Unexpected or missing excerpt pages")
    return locations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, help="export to a fresh directory instead of comparing")
    args = parser.parse_args()
    try:
        index = pages(READING, args.write)
        print(f"Located {sum(map(len, index.values())):,} complete declarations from {len(index)} large modules.")
    except (OSError, ValueError, KeyError) as exc:
        sys.exit(f"Proof excerpt error. {exc}")
