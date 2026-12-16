# Verified Bible

Lean 4 models for [Bible.yachts](https://bible.yachts). A checked theorem establishes a consequence of its premises. The choice of premises, interpretation, names and passage references still require editorial judgment.

## Check from source

Install the toolchain in `lean-toolchain` and Python 3.11 or later. Run

```sh
lake update
python3 verify.py
python3 quotations.py
```

With an existing checkout of [VerifiedTalmud](https://github.com/firstpair/verifiedtalmud), skip the update and pass `--talmud /path/to/verifiedtalmud` to both scripts. They check the revision in `lakefile.toml` and build the necessary imports in isolation. Their cache depends on the Lean version, sources, imported modules and compiled object hashes. Set `LEAN_JOBS` to control the number of workers. Both checks query Lean for the axioms of each result and reject dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

The default Lake target covers the arguments. The quotation module is a separate target because it imports thousands of modules. The Python checks also validate the exported registers.

## Arguments

The sixty-eight argument modules in Bible cover 1,001 arguments from all 73 books, including 186 shared models in Agreements, Parallels, ReadingAgreements, ArkAgreements, ShipAgreements, FloodAndSign, CrossingAgreements, JordanAgreements, LakesideAgreement, SpringAgreements, MarineAgreements, StormAgreements, EasternAgreements, NileAgreements, BrookAgreements, EstherAgreements and FurnaceAgreements. SongOfThree, FurnaceAgreements, Susanna and Bel add 35 models citing all 207 verses of Douay Daniel 3, 13 and 14. The tests of testimony distinguish inconsistent statements from proof of intent and separate the evidence of the seal from the evidence of footprints. EstherDream, EstherCourt, EstherLetters and EstherAgreements add 54 models covering the 275 Douay verses of Esther, including the 108 verses after 10:3. The register links each Esther quotation in the pinned Talmud snapshot to a model by verse and proof dependency. A shared model establishes the specified equivalence under its stated premises. BorderStreams, BrookCrossings and BrookAgreements add 26 arguments about boundaries, crossings, distribution at Besor and six connections to Talmud readings. Nile and NileAgreements add 14 arguments, including the reversal of the attributions in the riverbank debate. FourRivers, Euphrates, BeyondTheRiver and EasternAgreements add 40 models covering the eastern rivers, royal correspondence and the two men named Lysias. StormWisdom, StormProphets, StormReadings and StormAgreements add 52 arguments, bringing citations to all 257 verses in the flood and storm index. Fishing, TradeRoutes, Markets and MarineAgreements add 47 models. The register now cites all 165 fishing and 115 fleet and trade verses. Springs, WaterWitnesses and SpringAgreements add 35 models. Across the register, every one of the 401 distinct verses used by the 56 maritime stories appears in at least one argument. Galilee, GalileeMeals and LakesideAgreement add 30 arguments, including the Tiberias sea wall question and the remembered meals on the lake. PaulJourneys adds 13 models, completing citations for the 100 verses indexed under Paul’s voyages. Six Jordan modules add 76 arguments spanning the river as a boundary, the crossing narratives, poetic comparisons and Gospel testimony. Together with earlier arguments they cite all 265 verses indexed under Jordan River. Jonah, Covenant, RedSea, FloodAndSign and CrossingAgreements add 60 models. Together with related modules they cite all 48 verses in Jonah, including the prayer, the response of Nineveh and the concluding comparison with the ivy. Readings, ReadingAgreements and GospelReadings supply 61 arguments for the daily series, which also draws on earlier modules. Fleets, GospelBoats, SeaPassages, ArkAndShore, AtSea, ArkAgreements and ShipAgreements add 100 arguments about shipping, crossings and the ark. Together with earlier models they cite all 338 verses in the reader’s English ship and voyage categories. A citation indicates that a passage participates in a model. Further interpretations remain possible. Modin examines the family of Mathathias, the memorial visible from sea and the example of Eleazar. Voyages, Waters and SeaJourneys cover crossings, wells, ships, rivers and other maritime passages. Comparisons covers the 29 verses containing “how much more” or “how much less” in the reader’s Douay–Rheims text. Conditions and the related modules cover the 57 verses where “if” occurs before “then”. Unless covers all 58 verses that contain “unless”. It distinguishes necessary conditions, oath formulas, rhetorical questions and counterfactuals. Some of these are sequences or questions. The notes distinguish them from conditional rules. Parallel passages can share a model. The source notes state each question, its Douay–Rheims passages and assumptions. For example, the comparison of Jordan heights takes its numbers from the commentary. Joshua 3:16 itself describes a heap. Each shared model imports the corresponding Talmud proofs and proves a biconditional under its stated assumptions.

Households uses catalog identities to distinguish the two men named Tobias, their family ties, and three figures called Jesus in Ecclesiasticus. The patriarch Jacob uses the STEP key `israel`, shared with `Talmud.Catalog.jacob`. The key `jacob` belongs to the father of Joseph in Matthew 1. The widow of Bethulia uses `judith-douay`, while `judith` refers to Esau’s wife.

For all seventeen shared modules the verifier requires a biconditional and checks each registered Talmud link against constants in the elaborated Lean proof term. This prevents a comment or an unused import from being counted as a proof dependency. The interpretation of the biblical passage and the relevance of a commentary still require reading the notes. For instance, Ezekiel names the ship’s mast and sail. The count of fittings in `Bible.Parallels.shipSale` comes from Bava Batra.

The website reads `statements.json`. Editorial name associations are separate from constants that occur in the theorem type. Many further arguments and connections remain to be formalized.

## Hebrew quotations

`Quotations.lean` checks 3,410 quotations in 2,498 imported modules against 2,370 Hebrew verses. `quotations.json` records the Hebrew reference, words, zero-based verse offset, Talmud reference and linked declarations. The Hebrew text comes from the Westminster Leningrad Codex via [Bible Databases](https://github.com/scrollmapper/bible_databases). Numbers follow the Hebrew edition here. The site adds a separate Douay reference.

The generator parses explicit book, chapter and verse references in Talmud word lists. It splits the Hebrew verse at spaces and maqaf, retains Hebrew letters, and takes the longest exact run of at least three words immediately after the reference. It leaves paraphrases, shorter matches and implicit citations unclassified. To regenerate, pass `--generate path/to/he.json` to the quotation script. The JSON maps three-letter book codes to chapter arrays of verse strings. The committed sources suffice to check the existing proofs.

Each biconditional accepts an arbitrary word list on the Bible side exactly when the Talmud excerpt matches it and the linked results hold. The forward direction supplies the actual imported proofs. The reverse direction projects the matching text. This establishes agreement on the quoted words. It does **not** derive the commentary from scripture or establish equivalence of interpretations. The shared arguments have their own proofs for that purpose.

## Name keys

`directory.json` gives the stable keys and groups for all 7,158 directory entries. The keys are adapted from [STEPBible.org](https://www.stepbible.org/) TIPNR by Tyndale House Cambridge ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)) and supplemented with Douay spellings. A spelling may refer to several people or places.

`identities.json` records 120 editorial links to Talmud.name. For these figures, Bible.Catalog uses the exact imported person constant. Unlinked people have a separate slug prefix. Places, groups, spellings and other entries have their own type. In particular, the prophet Micah has key `micah-h4318k`, distinct from `micah` in Judges.

Run `python3 catalog.py` to rebuild the Lean constants from the public directory or pass the path to the reader's names.json to update the directory first. The verifier rebuilds the catalog from source, checks all statement name keys and checks that the identity map is one-to-one.


## Tyre and Babylon

The verifier checks that the verse groups and terms in `market.json` match the list in `Bible/Markets.lean`. The site checks each indexed term against the cited Douay verse. Lean counts distinct selected terms and their intersection, including two Tyrian mentions of iron but only one entry for iron in the intersection. The list is an editorial selection. It retains “precious stone” and “precious stones” separately and indexes the material in expressions such as “vessels of brass”. Merchant labels summarize the passages. Ezekiel 27:23 names traders, and the following verse lists wares collectively.
