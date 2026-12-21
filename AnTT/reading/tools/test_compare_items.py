"""Keep the scope of the recorded differences narrow."""
from copy import deepcopy
import hashlib
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import compare_items as ci


def record(declarations, entries, data=b""):
    h = hashlib.sha256(len(data).to_bytes(8, "little") + data).hexdigest()
    return {"source": "sha256:" + h, "declarations": declarations, "entries": entries}


class CitationChecks(unittest.TestCase):
    def setUp(self):
        self.name = ci.DIRECTORY + ".citations_exo"
        self.old = {
            "ml": record(0, [], b"root"),
            "ml.Exodus": record(1, [["ml.Exodus.place", 2, []]], b"text"),
            ci.DIRECTORY: record(1, [[self.name + ".@0", 2, None],
                                     [self.name + ".@1", 2, None],
                                     [self.name, 2, None]]),
        }
        self.new = deepcopy(self.old)
        self.new[ci.TEXT] = record(5, [[ci.TEXT + "." + key, 2, None] for key in ci.TEXT_NAMES])
        del self.new[ci.DIRECTORY]["entries"][1]

    def test_count_by_owner(self):
        report = ci.compare(self.old, self.new)
        self.assertEqual({"citations_exo": [2, 1]}, report["helpers"])
        self.assertEqual((4, 9), ci.totals(report))
        # The index is independent of the order in which modules were built.
        self.assertEqual(report, ci.compare(self.old, dict(reversed(list(self.new.items())))))

    def test_spelling_or_axioms_changed(self):
        for entry in (["ml.Exodus.wrong", 2, []], ["ml.Exodus.place", 1, []],
                      ["ml.Exodus.place", 2, ["extra"]], ["ml.Exodus.place", 2, None]):
            edited = deepcopy(self.new)
            edited["ml.Exodus"]["entries"][0] = entry
            with self.subTest(entry=entry), self.assertRaises(ValueError):
                ci.compare(self.old, edited)

    def test_keep_other_helpers(self):
        for key, item in (("ml.Exodus", ["ml.Exodus.place.@0", 2, None]),
                          (ci.DIRECTORY, [self.name + ".@wrong", 2, None]),
                          (ci.DIRECTORY, [self.name + ".@2", 2, None]),
                          (ci.DIRECTORY, [self.name + ".@1", 2, []]),
                          (ci.DIRECTORY, [self.name + ".@1", 0, None]),
                          (ci.DIRECTORY, [self.name + ".@0", 2, None]),
                          (ci.DIRECTORY, [self.name + "x.@0", 2, None]),
                          (ci.TEXT, ["ml.LeanText.extra", 2, None])):
            edited = deepcopy(self.new)
            edited[key]["entries"].append(item)
            with self.subTest(item=item), self.assertRaises(ValueError):
                ci.compare(self.old, edited)

    def test_missing_module_or_declaration(self):
        for key in self.new:
            edited = deepcopy(self.new)
            del edited[key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                ci.compare(self.old, edited)
        self.new[ci.DIRECTORY]["declarations"] += 1
        with self.assertRaises(ValueError):
            ci.compare(self.old, self.new)

    def test_negative_counts_or_unexpected_names(self):
        for helper in ({"citations_exo": [-1, 1]}, {"citations_exo": [False, 2]},
                       {"place": [2, 0]}, {"citations_exo": [0, 0]}, {}):
            report = ci.compare(self.old, self.new)
            report["helpers"] = helper
            with self.subTest(helper=helper), self.assertRaises(ValueError):
                ci.totals(report)

    def test_module_bound_to_source(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            src = folder / "src"
            src.mkdir()
            (src / "Lib.antt").write_bytes(b"root")
            path = src / "Exodus.antt"
            path.write_bytes(b"text")
            subset = {k: self.old[k] for k in ("ml", "ml.Exodus")}
            self.assertEqual(len(ci.source_index(folder, subset)), 64)
            path.write_bytes(b"edit")
            with self.assertRaises(ValueError):
                ci.source_index(folder, subset)

    def test_directory_framing(self):
        data = b"ADR2\x00\x00\x01\x00\x01x\x02\x00\x00\x00"
        self.assertEqual([["x", 2, None]], ci.decode(data))
        for damaged in (b"", b"ADR1", data[:-1], data + b"\x00", data[:-2] + b"\x01\x05\x00"):
            with self.subTest(data=damaged), self.assertRaises(ValueError):
                ci.decode(damaged)


if __name__ == "__main__":
    unittest.main()
