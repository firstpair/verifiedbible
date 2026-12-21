#!/usr/bin/env python3
"""Compare the text fields of every readable profile with its Lean declaration."""
import json
from pathlib import Path
import re

from collection import require
from lean_strings import read_quote

READING = Path(__file__).resolve().parents[1]
LEAN = READING.parents[1] / "Concordance/Names"
EDITABLE = READING / "sources/src/Concordance/Names"

# These generated Lean fields use only double-quote escapes. Decode them
# independently of the bridge. Do not normalize accents or reorder the marks.
STRING = r'"(?:[^"\\]|\\.)*"'
NAMES = ("english", "hebrew", "greek", "strong", "aliases", "kind", "era", "summary", "detail")
LEAN_TITLE = re.compile(r'^def «([^»]+)» : Profile := ⟨\.«([^»]+)», (.*)⟩$', re.M)
HEADER = re.compile(r"^abbrev pub (\S+) : Profile\n\1 =", re.M)
KEY = re.compile(r"record \{\s*key = Key-([^;]+);\s*")
ALIASES = r"\[\s*(?:" + STRING + r"(?:,\s*" + STRING + r")*)?\s*\]"
LEAN_ROW = re.compile(r", ".join("(" + (ALIASES if k == "aliases" else STRING) + ")" for k in NAMES)
                      + r", \[(.*)\]")
READING_ROW = re.compile("".join(
    k + r" = (" + (ALIASES + "|List-nil-con" if k == "aliases" else STRING) + r");\s*" for k in NAMES
) + r"relations = (.*)", re.S)


def decode(field):
    if field == "List-nil-con":
        return []
    if field.startswith("["):
        return [read_quote(word, 0)[0] for word in re.findall(STRING, field)]
    return read_quote(field, 0)[0]


def lean_profiles(path):
    for key, self_key, row in LEAN_TITLE.findall(path.read_text(encoding="utf-8")):
        fields = LEAN_ROW.fullmatch(row)
        require(fields and key == self_key, f"Unexpected Lean profile for {key}")
        texts = [json.loads(field) for field in fields.groups()[:-1]]
        labels = [json.loads(s) for s in re.findall(STRING, fields.groups()[-1])]
        yield key, texts + [labels]


def reading_profiles(path):
    text = path.read_text(encoding="utf-8")
    for declaration in HEADER.finditer(text):
        stop = text.find("\n\n", declaration.end())
        block = text[declaration.end():stop if stop >= 0 else None]
        matches = list(KEY.finditer(block))
        require(len(matches) == 1, f"Expected one key for {declaration[1]}")
        key = matches[0][1].replace("_", "-")
        fields = READING_ROW.match(block, matches[0].end())
        require(fields, f"Unexpected readable profile for {key}")
        texts = [decode(field) for field in fields.groups()[:-1]]
        labels = [decode(s) for s in re.findall(STRING, fields.groups()[-1])]
        yield key, texts + [labels]


def table(rows):
    data = {}
    for key, values in rows:
        require(key not in data, f"Repeated profile key {key}")
        data[key] = values
    return data


def main():
    original = table(item for file in sorted(LEAN.glob("*.lean")) for item in lean_profiles(file))
    reading = table(item for file in sorted(EDITABLE.glob("*.antt.in")) for item in reading_profiles(file))
    require(len(original) == 7486 and original.keys() == reading.keys(), "Different profile keys")
    for key, values in original.items():
        for field, left, right in zip((*NAMES, "relation labels"), values, reading[key], strict=True):
            require(left == right, f"Different {field} at {key}")
    hebrew = sum(bool(v[1]) for v in original.values())
    greek = sum(bool(v[2]) for v in original.values())
    aliases = sum(len(v[4]) for v in original.values())
    relations = sum(len(v[9]) for v in original.values())
    print(f"{len(original):,} profiles match by key, including {hebrew:,} Hebrew and {greek:,} Greek entries, "
          f"{aliases:,} aliases and {relations:,} relation labels.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as e:
        raise SystemExit(str(e)) from e
