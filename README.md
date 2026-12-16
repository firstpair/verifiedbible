# Verified Bible

Lean 4 models for [Bible.yachts](https://bible.yachts). Each argument identifies its passage and assumptions. A checked theorem establishes a consequence inside the stated model. It does not certify an interpretation or the historical truth of the premises.

Old Testament comparisons import [VerifiedTalmud](https://github.com/firstpair/verifiedtalmud). The shared cases are expressed in both directions, with the additional interpretive premises stated separately.

## Check from source

Install the toolchain in `lean-toolchain` and Python 3.11 or later. Run

```sh
lake update
lake build Bible
python3 verify.py
```

For an existing checkout use `python3 verify.py --talmud /path/to/verifiedtalmud`. The verifier checks the dependency revision in lakefile.toml and compiles the necessary imports in a separate directory. It checks every registered theorem with Lean and rejects axiom dependencies outside propext, Classical.choice and Quot.sound. The website reads the resulting statements.json.

## Coverage

Voyages covers selected passages from Genesis to Acts. Agreements imports the corresponding Talmud models. Verse numbers follow Douay–Rheims, including Jonah 2:1. A header gives the passage, editorial name associations, question and model assumptions. The register lists direct name occurrences separately. Other arguments and further connections to the Talmud remain to be formalized.
