"""Small counterexamples for the two accepted shapes of anchored Hebrew text."""
import unittest
from quotations import match_quote, references, verses


def compare(bible, source):
    return match_quote("Sample", "words", source.split(), 0, "Gen.3.9", verses(bible))


class Quotations(unittest.TestCase):
    def test_exact(self):
        hit = compare("וַיִּקְרָא יהוה אֱלֹהִים אֶל־הָאָדָם", "אלהים אל האדם")
        self.assertIsNone(hit.initial)
        self.assertEqual((hit.offset, hit.start, hit.length), (2, 0, 3))

    def test_abbreviated(self):
        hit = compare("ויקרא יהוה אלהים אל האדם", "ויקרא ה' אלהים אל האדם")
        self.assertEqual((hit.offset, hit.start, hit.length), (2, 2, 3))
        self.assertEqual(hit.initial, ["ויקרא"])
        self.assertEqual(hit.quoted, ["אלהים", "אל", "האדם"])

    def test_first_three_words_still_win(self):
        hit = compare("אלהים אל האדם יהוה אלהים אל האדם", "אלהים אל האדם ה' אלהים אל האדם")
        self.assertIsNone(hit.initial)
        self.assertEqual(hit.offset, 0)

    def test_no_unanchored_or_ambiguous_matches(self):
        bible = "ויקרא יהוה אלהים אל האדם"
        for text in ["ויקרא ה' אלהים אל", "ויאמר ה' אלהים אל האדם",
                     "ויקרא אדני אלהים אל האדם", "ויקרא ה' כי אלהים אל האדם",
                     "ויקרא ה' אלהים עד האדם"]:
            with self.subTest(text=text):
                self.assertIsNone(compare(bible, text))
        self.assertIsNone(compare(bible + " " + bible, "ה' אלהים אל האדם"))
        self.assertIsNone(compare("ויקרא אדני אלהים אל האדם", "ויקרא ה' אלהים אל האדם"))

    def test_numbered_books_and_start(self):
        words = "אמר (מלכים א יד, טו) והכה ה' את ישראל כאשר ינוד הקנה במים".split()
        self.assertEqual(list(references(words)), [(5, "1Ki", 14, 15)])


if __name__ == "__main__":
    unittest.main()
