# Verified Bible

[Explore and replay 19,225 AnTT proofs](AnTT/README.md) · [Theorem index](AnTT/theorems.json)

Lean 4 models for [Bible.yachts](https://bible.yachts). A checked theorem establishes a consequence of its premises. The choice of premises, interpretation, names and passage references still require editorial judgment.

[Open Aaron’s profile](AnTT/reading/sources/src/Concordance/Names/A.antt.in#L12628) to see `"אַהֲרֹן"` with its vowel marks. On [Bible.yachts](https://bible.yachts/#about), **Reading** shows Hebrew, word lists and familiar operators. **Copy** takes the text on screen. Select **Source** first to copy the exact checked declaration.

[Offline Bible reader](https://github.com/firstpair/verifiedbible/releases/download/readable-antt-1/verified-bible-reader-1.html) · [Read and edit quoted AnTT](AnTT/reading/README.md) · [Download stock AnTT projects](https://github.com/firstpair/verifiedbible/releases/download/readable-antt-1/verified-bible-stock-antt-1.tar.zst) · [Checksums](https://github.com/firstpair/verifiedbible/releases/download/readable-antt-1/SHA256SUMS)

## Check from source

Install the toolchain in `lean-toolchain` and Python 3.11 or later. Run

```sh
lake update
python3 verify.py
python3 quotations.py
python3 canon.py
python3 register.py
python3 citations.py
python3 psalter.py
python3 editions.py
python3 versions.py
python3 variants.py
python3 concordance.py
```

With an existing checkout of [VerifiedTalmud](https://github.com/firstpair/verifiedtalmud), skip the update and pass `--talmud /path/to/verifiedtalmud` to the first three scripts. The last seven reuse compiled objects from the earlier checks. The import checks verify the revision in `lakefile.toml` and build the necessary imports in isolation. Their cache depends on the Lean version, sources, imported modules and compiled object hashes. Set `LEAN_JOBS` for imported modules and `BIBLE_JOBS` for the Bible modules. The checks query Lean for the axioms of each result and reject dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

The default Lake targets include the six-edition text, the five-edition Psalm parallels, the quotation module, verse arguments, the concordance and maritime readings. The Python checks also validate the exported registers.

## Hebrew and Greek editions

`import Editions` adds the 39 books of the Westminster Leningrad Codex and the 27 books of the Greek Textus Receptus in the [reader’s pinned source](https://github.com/scrollmapper/bible_databases/tree/59b18c5af5845728c275d5b7178ad0d024172b1f/formats/json). The Hebrew edition includes the Aramaic passages. The Greek closing notes stay bracketed, with their own name records in `Canon`.

| Edition | Chapters | Verses | Links to Douay | Distinct Douay verses |
| --- | ---: | ---: | ---: | ---: |
| Hebrew and Aramaic | 929 | 23,213 | 23,417 | 23,203 |
| Greek | 260 | 7,957 | 8,045 | 7,951 |

The theorem `parallel_iff` makes the two lookup directions equivalent. Every target exists in the Douay text. The theorem `all_sources` gives each source verse a checked reading. Two Hebrew verses have no separate Douay counterpart. `purchase` connects the notice at Genesis 49:32 with the account of the purchase at Douay 49:30. `heading` gives the title of the Song its own place before the words of the first speaker. The command line marks both readings as contextual.

`shared_reading` locates all 3,472 excerpts in the consonant words of complete Hebrew verses. Each interval agrees with the Talmud word list and each of its Douay addresses has an argument using a common Talmud theorem. The Lean audit tokenizes the pointed text afresh, compares all 306,773 words with the stored lists and reconstructs both editions from their compiled declarations. The same audit compares all 141,058 space-delimited Greek tokens with the Textus Receptus, including the bracketed closing notes. The verse divisions and the choice of readings are editorial.

`water_subject` requires the topic and the name to share a Douay address even if a longer source verse corresponds to several shorter verses. The index uses the precise Hebrew Psalm excerpts. For other divided verses, `imageAt` excludes the clauses without the relevant image. For example, the torrent of Gaas occurs in 1 Chronicles 11:32. The next pair of warriors, also in the same Douay verse, occupies Hebrew 11:33. The Hebrew and Aramaic edition has 4,518 topic links at 2,184 verses, with 244 verses in 39 titled readings. The Greek edition has 2,213 topic links at 1,167 verses, with 247 verses in 45 titled readings. The two readings at Acts 27:27 and 27:28 overlap in both languages of that comparison.

After changing reader data, use `python3 editions.py --generate --site ../public`. This invokes the reader’s verse tables in Node and compares every result with the compiled register. Ordinary `python3 editions.py` works with this checkout alone.

## The six editions

`import Versions` adds the complete Clementine Vulgate, Martini and Synodal texts to the English, Hebrew and Greek collections. All six use the [reader’s verse numbers](https://github.com/firstpair/bibleyachts). The 73-book canon is the same throughout the project. Hebrew and Greek cover different parts of it. A gap in an edition stays in its numbered position. Across six editions there are 174,140 verses with text and 342,778 pairs of corresponding verses, counted once in each pair of languages.

| Edition | Verses | Name links | Water verses | Episodes | Verses in episodes |
| --- | ---: | ---: | ---: | ---: | ---: |
| English | 35,811 | 82,947 | 3,790 | 90 | 526 |
| Hebrew and Aramaic | 23,213 | 33,433 | 2,184 | 39 | 244 |
| Greek | 7,957 | 7,893 | 1,167 | 45 | 247 |
| Latin | 35,809 | 44,992 | 3,824 | 90 | 526 |
| Italian | 35,761 | 44,985 | 3,841 | 90 | 526 |
| Russian | 35,589 | 44,916 | 3,825 | 90 | 526 |

Only the English count includes the 36,864 spelling links. Each other edition has its own subject and title index. The 51 independent Synodal readings in `Versions/Readings.lean` cover every verse without a Douay parallel, including Psalm 151. They are separate from the Douay register. Theorems `verse_coverage` and `Library.story_proof` give readings at every occupied address and every episode address. Each episode points to a common Douay passage, even across verse divisions. Two overlapping episodes remain separately accessible at Acts 27:27–28.

```lean
import Versions
open Bible.Versions Bible.Canon
#eval (reader.parallels .ru .la ⟨.Tob,6,2⟩).map Ref.code
#eval (reader.together .he .jonah .«Ships & boats»).map Ref.code
#eval (reader.proofs .ru ⟨.Psa,151,1⟩).map Bible.Register.Reading.name
#check Library.reciprocal
#check Library.direct_witness
#check unpaired_name
#check translation_reading
```

`Library.reciprocal` checks both directions for every pair of non-English editions. A split in a third edition cannot add a target. `translation_reading` connects each Latin, Italian and Russian address for a quotation to the Hebrew word interval and a Douay argument using the same Verified Talmud theorem. All 3,472 quotations have a passage in each translation. The choice of a translation parallel remains editorial.

```sh
export LEAN_PATH=.lake/audit
lean --run Lookup.lean parallel ru la Tob.6.2
lean --run Lookup.lean names ru tigris
lean --run Lookup.lean edition ru Psa.151.1
lean --run Lookup.lean waters he "Ships & boats" jonah
lean --run Lookup.lean story it "Four anchors in the dark"
```

For repeated lookups use `lean --run Lookup.lean --batch`. Supply one tab-separated command per line. Each reply ends with `-- end of lookup --`. To regenerate the translation files after a reader change, run `python3 versions.py --generate --site ../public`. The standalone audit reconstructs each text and index from compiled Lean, checks its dimensions, compares the files and verifies that every quotation and independent reading occupies the expected position.

## Subject proofs in each edition

`import Variants` connects the five non-English indexes to the subjects used by the formal readings. The 142,380 specific subject links at 66,064 edition addresses have 173,891 direct links to proofs. This excludes the separate title index for Lord. The same test covers the 19,105 subject links on water passages and 2,862 in maritime episodes.

```lean
import Variants
open Bible.Variants

#check native_subject
#check native_water
#check native_episode
#check distinctive
```

The first three theorems characterize membership in the respective indexes by the existence of a checked reading whose proposition uses that catalog key. The reader’s identification of an unnamed participant can be interpretive. Lean checks the premises, conclusions and keys supplied by the readings.

For 375 links at 271 addresses, the key is missing from every parallel Douay index. `distinctive` requires both a marked occurrence in the local verse text and a direct reading. Some arguments already mention a person in a joint passage. Another 100 readings in `Variants` cover differences in wording and numbering. For example, in Synodal Judith 12:6 Judith asks permission of Holofernes. His subsequent order is a separate reading. Try either lookup with `LEAN_PATH=.lake/audit`.

```sh
lean --run Lookup.lean names ru holofernes Jdt.12.6
lean --run Lookup.lean names ru ecbatana Tob.6.6
```

`Variants/Forms.tsv` records reviewed words and zero-based Unicode code point positions. Edit this file before regenerating the relevant `Editions` or `Versions` volumes. Run `python3 variants.py --generate --site ../public` after the volume checks. The audit compares all direct proofs, marked words, water tags and episode anchors in the compiled library with the reader. The standalone check uses the checked-in manifest.

## Maritime readings across editions

`import Maritime` connects all 90 titles to their exact passages in the concordance. Each row of `Maritime/Questions.lean` is an editorial choice of one question, one Douay verse and one proof. The opening verses and proof names are distinct. Lean checks that the cited proof occurs at the selected verse and at each corresponding address inside the local passage.

```lean
import Maritime
open Bible.Maritime

#check for_each_title
#check has_question
#check focused
#check indexed_subject
#check mem_withSubject
#check excerpt_reading
```

The six editions supply 444 passages. The selected verses have 446 local addresses because the measurement in Ezekiel 47 spans verses 4 and 5 in Hebrew and Russian. The two readings of the soundings in Acts share verses 27 and 28. Counting both gives 2,605 verse appearances at 2,595 distinct edition addresses.

The passages contain 3,610 links from subjects to verses. These yield 7,454 links to proofs when counted separately for each subject, verse and episode. For each of the 47 distinct Hebrew quotations in this selection, the local argument and the quotation check use a common Verified Talmud theorem. The audit keeps the Hebrew, English, Latin, Italian and Russian addresses separate.

```sh
export LEAN_PATH=.lake/audit
lean --run Lookup.lean question he "A river from the threshold"
lean --run Lookup.lean stories ru paul
lean --run Lookup.lean episode el Act.27.28
```

`python3 concordance.py` runs the maritime audit after the profile checks. Use `python3 concordance.py --site ../public --generate` to compare with the reader and write the manifests. With the prerequisites compiled, `python3 maritime.py --site ../public` repeats the maritime check alone.

## Hebrew Psalms and parallel verses

`import Psalter` adds the 2,527 verses of the Hebrew Psalter, with 19,656 consonantal words in the normalization used by the quotation proofs. For each clause the index records corresponding addresses in the Douay, Clementine, Synodal and Martini editions. The 2,780 rows include split headings and verses. A missing counterpart stays absent. Russian Psalm 151 is outside this comparison.

```lean
import Psalter
open Bible.Psalter

#eval (parallels rows .he .it (ps 104 26)).map Bible.Canon.Ref.code
#eval wordsAt (ps 104 26)
#eval (quotationsAt .it (ps 103 27)).map (fun c => c.text.words)
#check reciprocal
#check covered
#check common_reading
#check all_water
#check all_selah
```

`covered` compares against the actual Douay volume. Every verse except the repeated refrain at 135:27 has a Hebrew parallel. The editorial correspondence is checked in both directions. `common_reading` relates all 287 quotations to word windows in this volume, their Douay passages and proofs using the same Talmud theorem. At the 24 divided Hebrew verses with quotations, the cut counts from zero. For example the first three words of 104:26 concern ships. The next five, cited in Bava Batra 74b, correspond to Martini 103:27.

`all_selah` compares the entire English Selah index with the Hebrew words. `all_water` compares all 170 selections with the water topic in the canon. `mem_waterWith` keeps the subject and the water image at the same Douay address. `merchants` follows the ten verses of the storm from Psalm 106 to Hebrew Psalm 107.

Run `python3 psalter.py --site ../public` to compare the compiled tables against the reader. After changing the edition map, pass `--generate` to replace the two generated Lean tables and the manifest. Running without a reader checkout checks the compiled register against the manifest, the canon and the quotations.

## The text in Lean

`import Canon` loads the Douay–Rheims text in 73 books, 1,334 chapters and 35,811 verses. Each line carries its directory keys and water topics. The lists of verse addresses in `Canon/Episodes.lean` preserve the order of the maritime readings. The public text and the argument register are separate. Adding a verse to the corpus gives it an address and a text, while a proof expresses a particular reading under stated assumptions.

```lean
import Canon
open Bible.Canon

#eval textAt ⟨.Jon, 1, 3⟩
#eval (atWater library .jonah .«Ships & boats»).map Ref.code
#eval (byWater library .«Solomon’s Sea»).map Ref.code
#check same_verse
```

`lookup` uses one-based addresses and returns `none` outside the book. Theorems in `Canon/Index.lean` prove that the index contains precisely the graph of lookup, that the two filters retrieve exactly their annotated verses, and that combined results cannot borrow a name from a different verse. The `Key` type distinguishes catalog entries from persons, including shared Verified Talmud persons. A name may represent a spelling, a cross-edition identification, a participant inferred from context or an ambiguous heading. Membership alone cannot prove identity or historical participation.

`python3 canon.py` compiles the declarations and checks the computed rows against `Canon/manifest.json`. It checks canonical order, chapter lengths, nonempty text, every directory key, each episode and its water links, and the axioms used by the lookup proofs. It re-renders each generated Lean source from the evaluated data. To compare the records byte for byte against an existing reader snapshot use `python3 canon.py --site /path/to/public`. To regenerate from a reviewed snapshot, add `--generate`. Set `BIBLE_JOBS` to control parallelism.

The English basis is the public-domain [1899 Douay–Rheims](https://ebible.org/engDRA/copyright.htm) via [Catholic-Bible at 080adc5](https://github.com/jesuslovestyler/Catholic-Bible/tree/080adc55a71f3e8a3700fcff7fc20943c530f5be), with the reader’s transcription corrections and chapter numbering. Name and reference data are adapted from [STEPBible.org](https://www.stepbible.org/) at Tyndale House Cambridge, [TIPNR and TVTMS](https://github.com/STEPBible/STEPBible-Data/tree/5de0a47f35f0fc13dfe1430d104e5db8a4285f9c) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The adaptations consolidate keys, map references to Douay numbering, distinguish spelling headings and supplement the index with Catholic books and editorial identifications.

## Printed words and titles

The English text is stored as an opening and a sequence of marked words with the intervening text. `printed%` separates the words while elaborating the original line. `retained%` marks an additional title reference. The audit compares the reconstructed text with the reader and extracts the words a second time with an independent tokenizer. It checks capitalization, order and repetition. The concordance audit also checks each marked spelling against the corresponding profile heading.

The kernel checks `indexedVolume` and `sourceRows` on all 73 books. By `lexical_iff`, a lexical index entry has a word in the verse or an explicit title record, and the converse holds. The 2,613 spelling headings give 36,864 verse links and 39,935 tokens. The general title has 12,929 capitalized tokens at 9,665 verses. Both indexes can mark the same word. In Jonah 1:6 both occurrences of “God” appear under each key.

The other 43 title references have source notes in `Canon/TitleSources.lean`. By `Bible.Editions.title_source`, every note has a nonempty phrase in the words of a parallel Hebrew, Aramaic or Greek verse. The translation can differ. At Psalm 67:15 the English has “he that is in heaven” and Hebrew 68:15 has שדי. In Hosea 11:7 the English speaks of a yoke. The source note leaves the reading open.

```sh
LEAN_PATH=.lake/audit lean --run Lookup.lean printed god Jon.1.6
LEAN_PATH=.lake/audit lean --run Lookup.lean printed lord Psa.67.15
LEAN_PATH=.lake/audit lean --run Lookup.lean printed lord Mrk.14.36
```

## Proofs by verse

`import Register` loads the canon and the arguments attached to each verse. Each entry carries the theorem name, its proposition, the catalog keys used in that proposition, the imported Talmud theorems used in the proof and the proof itself. A chapter is an array of nonempty bundles. Lean checks equality of the full lists of chapter lengths for each book. `argument_iff` proves that a bundle with a checked reading exists exactly at valid verse addresses.

```lean
import Register
open Bible.Canon Bible.Register

#eval (arguments ⟨.Jon, 1, 3⟩).map Reading.name
#eval (arguments ⟨.Rev, 22, 22⟩).map Reading.name
#eval (episodesAt ⟨.Act, 27, 28⟩).map List.head?
#eval (episodesFor .«mariners-babylon»).map (fun ep => ep.map Ref.code)
#check argument_iff
#check named_coverage
#check name_witness
#check water_name_witness
#eval (directAt .jonah ⟨.Jon,1,3⟩).map Reading.name
#check same_argument
#check directAt_iff
#check namedProofsAt_iff
#check direct_coverage
#check direct_water_coverage
#check same_direct_argument
#check destination_on_board
#check episode_coverage
#check episode_named_coverage
```

The first query includes the fare at Joppe. The second is out of range and returns the empty list. Acts 27:27–28 belongs to two episodes, both retained in reading order. `episode_coverage` shows that an episode returned for a key contains a verse with that key, the story tag and a proof. An argument attached to the passage may concern another detail in it. The editorial choice of premises and the connection between the proposition and the words still need human review.

`name_witness` accounts for all 82,947 links at Douay addresses. It exhibits a proof naming the entry, a word in the text or a source note. `water_name_witness` restricts the result to a water topic. `Bible.Editions.water_witness` also keeps the parallel address and verifies the words of a retained title in its source.

The kernel evaluates `coversVolume` for each of the 73 books. `aligned` rules out a dropped chapter or verse and `covers_lookup` transfers the per-book check to a one-based address. By `direct_coverage`, an individual, people or place occurs in the index at a verse exactly when the direct lookup has a proof at that verse. This checks all 34,930 links involving 4,726 keys at 16,245 verses. Each use can be in a premise or a conclusion.

`subject_coverage` extends the result to the rest of the specific subjects. Its check covers all 36,375 links to 4,867 subjects at 16,937 verses. Five other entries occur only in Greek closing notes. The 9,708 occurrences of the general title “Lord” and the 36,864 spelling occurrences are indexed separately. The complete argument register has 56,547 verse-to-proof links.

`subject_water_coverage` applies to all 4,838 subject links at 2,187 water verses, involving 1,014 keys. `episode_subject_coverage` covers 723 links at 365 distinct episode verses, involving 231 keys. For example, `Bible.MerchantsAndGuards.fish` uses the Sabbath at Nehemiah 13:16. Try `lean --run Lookup.lean proofs sabbath "Fish & fishing"`.

`direct_water_coverage` applies this to every water topic, including the 4,587 distinct name links across all 73 topics. `episode_named_coverage` specializes it to the 654 links in the 90 episodes. Spelling headings and miscellaneous entries remain in the full index.

The verse index includes the fare argument. The narrower `directAt` lookup includes the destination proof and excludes the fare argument because only the former uses Jonah’s catalog constant. `directAtWater` also requires the selected topic at that address. In both lookups, a claim spanning several verses can use a name in a premise or a conclusion.

`Register/Keys.lean` reads constants in the elaborated proposition. The name and proof come from the same theorem. A name in a comment, a proof tactic or an auxiliary definition alone does not count. The Bible and Talmud namespaces stay distinct even when a slug occurs in both catalogs. The entry for Esther’s Mordecai reuses the Talmud value `mordekhai`. In `RomansAgreements.chullinReading` the steward maps to the prophet for the Chullin comparison, preserving the two separate Bible profiles.

Run `python3 register.py --generate` after changing the checked statements or references. The verifier rejects missing and duplicate citations and addresses outside the canon. It compares the theorem names and their direct keys read back from Lean for every verse with the checked statement register. With the files already generated, `python3 register.py` performs the checks without rewriting sources.

The five books of Moses have 6,093 verse links to people, peoples and places with corresponding constants in theorem statements. For the itinerary, compare `CampsByName.entries` with `Itinerary.route` and `BeyondJordan.torrents`. For the daughters of Zelophehad, `MoabRoll.order` checks the reordering across three chapters and `MoabRoll.advice` uses the discussion in Verified Talmud. The claim about the order is independent of that interpretation.

In Joshua and Judges, 2,964 personal and geographical links occur in the statements of checked readings at their indexed verses. `JoshuaKings.thirtyOne` tests the order and distinct city keys of the western kings. `FieldsAndCities.refuges` deducts the six cities of refuge from the four Levitical grants to recover the other forty-two. `CrossingsOfIsrael.lodging` and `RiversOfJudges.torrent` use the imported results about the stones from the Jordan and the pledge of the Kishon. `JudgesNoKing.jonathan` keeps the two readings of the grandfather’s name separate. `JudgesNoKing.remnant` checks both reported loss totals against the Douay muster.

## Looking up a name or an episode

`import Concordance` exposes 7,486 profiles with 7,863 aliases, 18,824 directed relationships and 90 titled readings. The profiles preserve the language forms, Strong identifiers, descriptions, family labels and other relationships as editorial data. The 429 shared identities reuse the exact values in the pinned Verified Talmud catalog. For example `Profiles.david.shared?` is `some Talmud.Catalog.«king-david»`. A Bible-only person has no shared value. A spelling can have several bearers. The name fields and relationships follow the attribution and license of the English name index above.

```lean
import Concordance
open Bible.Concordance Bible.Canon

#eval (matching directory "Jonas").map (·.key.id)
#eval (matching directory "H1521").map (·.key.id)
#check two_gihons
#check six_bearers
#check return_names
#check sea_and_house
#check bearer_proof_at_verse
#check lexicalAt_iff
#check bearer_coverage
#check directArgumentsFor_iff
#check namedStories_direct
#eval (byIdentity directory Talmud.Catalog.«king-david»).map (·.english)
#eval (Profiles.jonah.targets "Parents").map Key.id
#eval (namedStories "H3124").map (·.2.title)
#eval (atAddress stories ⟨.Act,27,27⟩).map Episode.title
#eval (directArgumentsFor "H3124").map (fun (p,r,item) => (p.key.id,r.code,item.name))
#eval (argumentsFor "H3124").map (fun (p,r,item) => (p.english,r.code,item.name))
```

To use these indexes from a terminal after the Python checks, run the following from the proof repository.

```sh
export LEAN_PATH=.lake/audit
lean --run Lookup.lean verse Act.27.27
lean --run Lookup.lean edition he Gen.49.32
lean --run Lookup.lean edition el Act.27.27
lean --run Lookup.lean parallels Psa.103.26
lean --run Lookup.lean waters he "Ships & boats" jonah
lean --run Lookup.lean name Jonas
lean --run Lookup.lean name H1521
lean --run Lookup.lean bearers tobias Tob.4.1
lean --run Lookup.lean bearers melchia Ezr.10.25
lean --run Lookup.lean bearers caesar Act.27.24
lean --run Lookup.lean talmud king-david
lean --run Lookup.lean quotations Psa.5.5
lean --run Lookup.lean psalm he Psa.104.26
lean --run Lookup.lean psalm it Psa.103.27
lean --run Lookup.lean hebrew Psa.5.4
lean --run Lookup.lean source Talmud.VigilanceInEveningAndMorning.consequence
lean --run Lookup.lean quotations water "Ships & boats" noah
lean --run Lookup.lean water "Ships & boats" jonah
lean --run Lookup.lean proofs jonah "Ships & boats"
lean --run Lookup.lean story "Four anchors in the dark"
```

The Lean lookup uses exact strings, including accents. `two_jonas` checks the distinction between the prophet and Peter’s father at Jonah 1:1 and John 21:15. `argumentsFor_iff` gives a proof at precisely the indexed passages of the selected profile. `mem_namedStories` requires the catalog key, story tag and proof to coincide at a verse in the episode. `passages` checks that the titles follow the same lists of verses as the canon.

`bearersAt` requires the spelling, the bearer and a reviewed relation at the same verse. `Concordance/Uses.lean` excludes 227 cases where a different use of the same word elsewhere could give a false match. For example, the visitors ask for Simon’s house in Acts 10:17. In verse 32 both Simon Peter and Simon the tanner are named. `bearer_proof_at_verse` checks what a hit from `bearerProofs` entails. `lexicalAt_iff` restricts a note to a use without an identified bearer.

The compiled audit visits all 36,864 spelling occurrences. There are 25,434 links to bearers at 25,384 occurrences, including 49 with several bearers. Each link has a direct proof at the same address. The theorem `registered_bearer_iff` applies to every profile in the directory, including a spelling whose bearers name feasts. At 2 Machabees 12:32 the two keys for Pentecost and the Feast of Weeks both occur in `Bible.FeastOfUnleavenedBread.pentecost`. The remaining 11,480 occurrences have notes, including the use of Caesar as a title in the promise to Paul during the storm. The audit checks the catalog and proofs against these choices. The identifications are editorial.

`python3 concordance.py` compiles and evaluates all profiles, checks every relationship target, compares identity slugs with the two catalogs and reconstructs the generated Lean files. Add `--site ../public` to compare them with reader data. Use `--generate` with that option after updating the profiles or episode list.

## Arguments

The 760 argument modules in Bible cover 13,539 arguments from all 73 books. The 3,237 shared models span modules such as CrossingsOfIsrael, FieldsAndCities, RiversOfJudges, NileDecree, CovenantAtSinai, PriestlyPortions, ConsecrationHouse, CampAndSanctuary, AssemblyAndInheritance, JacobKin, CampsAndKin, JosephHouse, Counsellors, MegiddoLament, ApocalypseAgreements, SecondCorinthAgreements, FirstCorinthAgreements, RomansAgreements, ActsAgreements, JohnWitnessAgreements, LukeAgreements, MarkAgreements, MatthewAgreements, ProverbsInstructionAgreements, ProverbsSpeechAgreements, ProverbsJudgmentAgreements, JobTalmudAgreements, IsaiahTalmudOne, IsaiahTalmudTwo, JeremiahTalmudAgreements, EzekielTalmudAgreements, OneKingsAgreements, TwoKingsAgreements, OneSamuelAgreements, TwoSamuelAgreements, JudgesAgreements, GenesisBeginningsAgreements, GenesisPatriarchsAgreements, GenesisJosephAgreements, ExodusEgyptAgreements, ExodusLawAgreements, ExodusCovenantAgreements, ExodusSanctuaryAgreements, NazariteAgreements, WildernessAgreements, BalaamAgreements, RefugeAgreements, FestivalAgreements, RedemptionAgreements, PriestlyAgreements, AltarAndKinship, InspectionAgreements, InaugurationAgreements, OfferingAgreements, SongOfMosesAgreements, FirstFruitsAgreements, PledgeAgreements, WitnessAgreements, ReleaseAgreements, RainAndTitheAgreements, HorebAgreements, FinalPsalmAgreements, HallelAgreements, RainPsalmAgreements, DoveAgreements, SongPsalmAgreements, DawnAgreements, EarlyPsalmAgreements, HoseaAgreements, SongAgreements, LamentAgreements, AmosAgreements, ReturnAgreements, TempleAgreements, ChroniclesAgreements, ZechariahAgreements, CoastAgreements, ShoreAgreements, MicahAgreements, GateAndGiftAgreements, PreacherAgreements, KoheletAgreements, InquiryAgreements, MeasureAgreements, CampAgreements, BirthrightAgreements, PeaceAgreements, RestitutionAgreements, NeighbourAgreements, AtonementAgreements, JubileeAgreements, ErrorAgreements, SacredFood, Offerings, HolinessAgreements, ExodusJudgments, AdventAgreements, AlternativeAgreements, LeviticusChoices, VowAgreements, RoyalAgreements, GateAgreements, Agreements, Parallels, ReadingAgreements, ArkAgreements, ShipAgreements, FloodAndSign, CrossingAgreements, JordanAgreements, LakesideAgreement, SpringAgreements, MarineAgreements, StormAgreements, EasternAgreements, NileAgreements, BrookAgreements, EstherAgreements, FurnaceAgreements, DanielAgreements, WellAgreements, JamesAgreements, JohnAgreements, PsalmAgreements, IsaiahAgreements, EzekielAgreements, BasinAgreements, JobAgreements, NumAgreements, LevAgreements, JoshuaAgreements, SirachAgreements, ExodusAgreements, DeuAgreements, TorahAgreements, KingdomAgreements and WaterReadings. JacobsWell, JerusalemPools, BreadAndBasin and JohnAgreements add 74 models for John’s Gospel. Fourteen compare readings of the underlying Old Testament passages in the Talmud. These comparisons concern textual evidence and the logic of the cited interpretations. They do not identify the Talmudic and Christian readings with one another. Patmos and Apocalypse add 30 models for Revelation. They compare the two sequences of trumpets and vials, count the seven destinations and twelve tribes, and distinguish the river in the city from the absent sea. James, JamesSpeech and JamesAgreements add 41 arguments citing all 108 verses of the letter. Six shared models examine the readings of Proverbs 3:34 and Deuteronomy 24:15 in the Talmud discussions. GenesisWells, WaterRoad and WellAgreements add 50 arguments for the Genesis and Exodus readings, including 16 biconditionals that use the imported Talmud proofs. DanielCourt, DanielVisions and DanielAgreements add 58 arguments. Across the register all 531 Douay verses of Daniel are cited, and all 23 Daniel quotation records have a model using a theorem from the corresponding Talmud discussion. Some of the imported results concern language, attribution or the arithmetic of a commentary. Their use does not establish the historical claims of either text. SongOfThree, FurnaceAgreements, Susanna and Bel add 35 models citing all 207 verses of Douay Daniel 3, 13 and 14. The tests of testimony distinguish inconsistent statements from proof of intent and separate the evidence of the seal from the evidence of footprints. EstherDream, EstherCourt, EstherLetters and EstherAgreements add 54 models covering the 275 Douay verses of Esther, including the 108 verses after 10:3. The register links each Esther quotation in the pinned Talmud snapshot to a model by verse and proof dependency. A shared model establishes the specified equivalence under its stated premises. BorderStreams, BrookCrossings and BrookAgreements add 26 arguments about boundaries, crossings, distribution at Besor and six connections to Talmud readings. Nile and NileAgreements add 14 arguments, including the reversal of the attributions in the riverbank debate. FourRivers, Euphrates, BeyondTheRiver and EasternAgreements add 40 models covering the eastern rivers, royal correspondence and the two men named Lysias. StormWisdom, StormProphets, StormReadings and StormAgreements add 52 arguments, bringing citations to all 257 verses in the flood and storm index. Fishing, TradeRoutes, Markets and MarineAgreements add 47 models. The register now cites all 165 fishing and 115 fleet and trade verses. Springs, WaterWitnesses and SpringAgreements add 35 models. Across the register, every one of the 401 distinct verses used by the 56 maritime stories appears in at least one argument. Galilee, GalileeMeals and LakesideAgreement add 30 arguments, including the Tiberias sea wall question and the remembered meals on the lake. PaulJourneys adds 13 models, completing citations for the 100 verses indexed under Paul’s voyages. Six Jordan modules add 76 arguments spanning the river as a boundary, the crossing narratives, poetic comparisons and Gospel testimony. Together with earlier arguments they cite all 265 verses indexed under Jordan River. Jonah, Covenant, RedSea, FloodAndSign and CrossingAgreements add 60 models. Together with related modules they cite all 48 verses in Jonah, including the prayer, the response of Nineveh and the concluding comparison with the ivy. Readings, ReadingAgreements and GospelReadings supply 61 arguments for the daily series, which also draws on earlier modules. Fleets, GospelBoats, SeaPassages, ArkAndShore, AtSea, ArkAgreements and ShipAgreements add 100 arguments about shipping, crossings and the ark. Together with earlier models they cite all 338 verses in the reader’s English ship and voyage categories. A citation indicates that a passage participates in a model. Further interpretations remain possible. Modin examines the family of Mathathias, the memorial visible from sea and the example of Eleazar. Voyages, Waters and SeaJourneys cover crossings, wells, ships, rivers and other maritime passages. Comparisons covers the 29 verses containing “how much more” or “how much less” in the reader’s Douay–Rheims text. Conditions and the related modules cover the 57 verses where “if” occurs before “then”. Unless covers all 58 verses that contain “unless”. It distinguishes necessary conditions, oath formulas, rhetorical questions and counterfactuals. Some of these are sequences or questions. The notes distinguish them from conditional rules. Parallel passages can share a model. The source notes state each question, its Douay–Rheims passages and assumptions. For example, the comparison of Jordan heights takes its numbers from the commentary. Joshua 3:16 itself describes a heap. Each shared model imports the corresponding Talmud proofs and proves a biconditional under its stated assumptions.

NileDecree.washing uses the shared identity of the daughter of Pharaoh in the proof from Sotah. CovenantAtSinai.letters uses Betzalel’s identity in Berakhot. ConsecrationHouse.washing and ConsecrationHouse.twoRams distinguish the use of water at Leviticus 8:6 and 8:21. In Exodus and Leviticus together, 1,386 personal and geographical verse links have corresponding catalog constants in checked theorem statements citing the same verse.

Households uses catalog identities to distinguish the two men named Tobias, their family ties, and three figures called Jesus in Ecclesiasticus. The patriarch Jacob uses the STEP key `israel`, shared with `Talmud.Catalog.jacob`. The key `jacob` belongs to the father of Joseph in Matthew 1. The widow of Bethulia uses `judith-douay`, while `judith` refers to Esau’s wife.

For all shared modules the verifier requires a biconditional and checks each registered Talmud link against constants in the elaborated Lean proof term. This prevents a comment or an unused import from being counted as a proof dependency. The interpretation of the biblical passage and the relevance of a commentary still require reading the notes. For instance, Ezekiel names the ship’s mast and sail. The count of fittings in `Bible.Parallels.shipSale` comes from Bava Batra.

The website reads `statements.json`. Editorial name associations are separate from constants that occur in the theorem type. Many further arguments and connections remain to be formalized.

## Hebrew quotations

`Quotations.lean` checks 3,472 quotations in 2,498 imported modules against 2,422 Hebrew verses. `quotations.json` records the Hebrew reference, words, zero-based verse offset, Talmud reference and linked declarations. The Hebrew text comes from the Westminster Leningrad Codex via [Bible Databases](https://github.com/scrollmapper/bible_databases). Numbers follow the Hebrew edition here. The site adds a separate Douay reference.

The generator parses explicit book, chapter and verse references in Talmud word lists. It splits the Hebrew verse at spaces and maqaf, retains Hebrew letters, and takes the longest exact run of at least three words immediately after the reference. This accounts for 3,410 matches. For another 62 the Talmud abbreviates the divine name after zero to two shared words. In this case `afterAbbreviation` checks the two sequences ending with יהוה and ה' separately. The proposed list `q` contains only the subsequent uninterrupted match of at least three words. The generator requires a unique such location and the verifier rechecks the anchor in the pinned word list. Paraphrases, shorter matches and implicit citations remain unclassified. To regenerate, pass `--generate path/to/he.json` to the quotation script. The JSON maps three-letter book codes to chapter arrays of verse strings. The committed sources suffice to check the existing proofs.

Each biconditional accepts an arbitrary word list on the Bible side exactly when the Talmud excerpt matches it and the linked results hold. The forward direction supplies the actual imported proofs. The reverse direction projects the matching text. This establishes agreement on the quoted words. It does **not** derive the commentary from scripture or establish equivalence of interpretations. The shared arguments have their own proofs for that purpose.

`GardenAndFlood`, `BlessingsAndReturn`, `WisdomAndGifts`, `PrayerInThePsalms`, `WordsInThePsalms`, `IsaiahInDiscussion` and `WordsOfLament` add 44 comparisons for these citations. For example, `IsaiahInDiscussion.seaAndCity` relates the prayer of Jonas at sea to the furnace in Jerusalem in Eruvin 19a. `PrayerInThePsalms.morning` cites both parts of the line split across Douay Psalm 5:4–5. The paired reader checks that a single proof covers the whole span and uses an imported theorem of the same discussion.

### Finding the shared proof

`import Citations` adds 3,472 checked excerpts and 4,176 links to 3,195 readings. `excerpt%` takes the named quotation theorem and extracts its two word lists, offsets and Hebrew address from the proposition. It obtains the imported declarations from the proof. The Douay addresses and page labels are editorial. A Talmud theorem has to occur directly in both proof terms. The reader register also checks that each reading with such a dependency has a biconditional in its conclusion.

```lean
import Citations
open Bible.Citations

#check shared_proof
#check name_and_water
#check mem_fromTalmud
#eval (atHebrew ⟨.Psa,5,4⟩).map fun c => (c.refs.map (·.code), c.text.words)
#eval (atDouay ⟨.Psa,5,5⟩).map fun c => (c.page, (companions c).map (·.name))
#eval (atWater .noah .«Ships & boats»).map fun (c,r) => (c.page,r.code)
#eval (fromTalmud ``Talmud.VigilanceInEveningAndMorning.consequence).map fun (c,a) =>
  (c.text.name, a.name)
```

`shared_proof` gives the equal word lists and a single reading that uses the same imported theorem at every mapped verse. It allows the verse split in Psalm 5. `name_and_water` requires the address of the quotation to carry both the name and the water topic. A name in that verse can occur outside the excerpt.

`Citations/Douay.json` records exceptions to matching verse numbers, keyed by Hebrew address, zero-based word offset and length. For example, the two excerpts at Ecclesiastes 8:1 fall on opposite sides of the Douay chapter division. To rebuild the index after changing the quotations or their mappings, run `python3 citations.py --generate --site ../public` with the updated reader data. With no arguments the verifier checks the standalone files and the kernel proofs. It compares every word list, passage, declaration and companion read back from Lean with both registers.

### Proverbs

The seven modules from ProverbsCounsel to ProverbsClosingSayings add 236 readings. Together with the earlier readings they cite all 915 verses. The royal heading in 25:1 separates the source of the sayings from the court of the copyists. The opening of chapter 30 distinguishes names supplied by the directory from translated words in the English heading. The pilot, the way of a ship and the cargo comparison are read separately.

The three Proverbs agreement modules add 91 readings. For example, the comparison of Proverbs 26:4–5 assigns the two responses to different settings, and the comparison at 21:27 derives repentance and forgiveness from an accepted offering under Rava’s stated premises. The discussion of guarding one’s life at 22:5 uses a fish out of water as an illustration. That image comes from the discussion.

### Job and Wisdom

The five modules from JobTrials to JobWhirlwind add 193 readings. They follow the speakers separately and address all previously uncited verses. In Job 28:16 the Douay names India and the Hebrew names Ophir. The comparison in JobReplies keeps both identifiers distinct. Job 31:33 preserves a possible personal reading of Adam alongside the generic English wording.

WisdomAndJustice, WisdomAndMemory, WisdomAndCraft and WisdomAtTheSea add 87 readings, including the objections quoted in chapter 2, the prayer for wisdom and the paired experiences of water in the Exodus accounts. The anonymous figures of chapter 10 are linked by parallel accounts, with the identifications stated as editorial premises.

### Ecclesiasticus

Eight modules from SirachCounsel to SirachAncestors add 270 arguments. The register now cites all 1,591 verses of Ecclesiasticus. Every local link to a person, people or place has a corresponding directory constant in a theorem type at that verse. For example, the discussion of the wells in chapter 50 distinguishes a date in Simon’s term of office from a claim that he caused water to flow. The account of the three figures called Jesus uses the shared identities for Joshua, Joshua the high priest and Ben Sira.

### First and Second Machabees

MachabeesOpening, MachabeesCampaigns, MachabeesEnvoys and MachabeesSuccession add 169 readings for First Machabees. NehemiasFire, MachabeesTestimony and MachabeesPeace add 113 for Second Machabees. The register now covers all 1,487 verses of the two books and 1,715 local links to people, peoples and places. The nineteen typed destinations of the Roman circular reproduce the order in the English, Italian and Latin lists in RomanLetters. Separate arguments follow the two crossings of the Jordan in the relief of Galaad, the swim by Jonathan’s company, the carved ships at Modin and the two harbour fires at Joppe and Jamnia.

### Psalms

Eleven modules from PsalmsPaths to PsalmsAscent add 473 readings. The register cites all 2,530 verses and uses all 516 local links to people, peoples and places in theorem statements. In Psalm 118, PsalmsAlphabet proves that the stanza and line are unique. In Bible.Canon, `psalm_stanzas` relates the possible pairs to lookup in the actual English book. Two more theorems inspect the text and indexes directly. `ships_and_dragon` checks the ship and fishing topics together with the Leviathan entry at Psalm 103:26. `merchant_refrain` checks both pairs of identical refrains in Psalm 106.

### Isaiah

Nine modules from IsaiahVision to IsaiahGlory add 345 arguments, citing all 1,292 verses of the book. The theorem statements include all 750 local links to people, peoples and places. The 175 water passages include the boats of bulrushes, the voyage to Cethim, the rivers closed to galleys and the ships carrying people home. IsaiahRoad checks the different lists of envoys at the upper pool in Isaiah and Fourth Kings. IsaiahGlory.fiveSlots connects the five edition lists in IsaiahIslands to the directory, including the spelling key for Africa and the person key for Lud. The common final key identifies the position of Greece in the comparison.

### Jeremiah

The twelve modules from JeremiahCall to JeremiahBabylon contribute 349 readings covering all 1,363 verses, with all 1,624 local person, people and place links in theorem statements. JeremiahDeed.price makes the exchange rate in the purchase at Anathoth explicit. JeremiahCisternRescue follows the descent, the appeal, the order to take thirty men and the transfer back to the prison entry. JeremiahNations.jazer separates the place from its sea. JeremiahBabylon.sink orders the reading, fastening of a stone, casting into the Euphrates and explanation. The three counts in the final deportation list add to 4,600.

### Ezekiel

Twelve modules from `EzekielChobar` through `EzekielBanks` add 278 arguments on all 1,272 verses. Every one of the 705 local person, people and place associations occurs in the type of a theorem on the passage. `EzekielTyre.fiveReadings` compares equipment, rowing crews, metal suppliers and the wind at the wreck in five editions. Its four fields distinguish three combinations. `EzekielBanks.fourSoundings` locates the third thousand-cubit measurement by depth across the verse divisions. The land portions and gate inscriptions use the lists in `EzekielCity`.

The calculations separate the units in 42:16–20 and the two scopes of the seven-day instructions in 43:22–27. The names of the valley by the sea in 39:11 and 39:15 have separate catalogue entries and a common referent under the naming statement.

### Matthew

Fifteen modules add 264 arguments over all 1,070 verses. MatthewBirth keeps three lists of Talmud.Person. Counting Jechonias on both sides of the exile gives three fourteens with 41 different entries. The first group ends with the ten entries of Ruth 4. The model checks this convention without claiming a complete biological descent. MatthewTwelve compares the two verse divisions of the apostle list. The sons of Zebedee change verse without changing place in the list.

MatthewAgreements uses ten imported discussions in ten biconditionals. Each comparison cites the corresponding Hebrew Bible passage. For example, the proof about David’s loaves tests both flags of ShewbreadForDavid, and the comparison of the cry in Matthew 27:46 and Psalm 21:2 locates the end of the four-word Hebrew quotation before the separate questions attributed to Esther. The claims about the cited passages and the readings in the commentary have different speakers and settings.

MatthewSigns proves the partition of any catch in the net. MatthewSea follows the command to embark, Peter’s two requests, the hand that rescues him and the return aboard. It compares the landings in Matthew 15:39 and Mark 8:10 in five editions. MatthewRock identifies the collectors and the first fish, distinguishing the direction about payment from a report that payment occurred.

### Mark

Thirteen modules add 183 arguments covering all 677 verses. The five readings in MarkWatch.shore distinguish the sailing instruction of 6:45 from the landing in 6:53. MarkLanding.keepers follows the news inland from the herd in all three Synoptic accounts. MarkTemple.mites compares the proportional value of two gifts by cross multiplication. MarkBurial.women links the two descriptions of the second Mary to the list in 15:40.

MarkAgreements imports eleven discussions at fifteen proof dependencies. The comparisons include the word covenant and the effect of salt in Berakhot, different emphases on hearing and attention in reciting the Shema, the words about hiding the face in Exodus 3:6 and the need for agreement as well as numbers in a model of testimony. A comparison uses an Old Testament verse quoted by the imported discussion. It makes no claim that the discussion cites Mark.

### Luke

Twenty-three modules give 278 arguments across 1,151 verses. LukeDescent.count proves that the list from Jesus to Adam contains 76 distinct person keys. The fourteen names from David to Abraham reverse MatthewBirth.first. LukePlain.names compares the two orders of the twelve with MarkHouse.called. The proof uses the directory identification of Jude with Thaddeus.

LukeReadings compares the spellings in the genealogy, the two loaded boats, the landing across the lake and the meal of fish. LukeStorm.crossing states the assumption connecting the unnamed lake in chapter 8 to Genesareth in chapter 5. LukeEmmaus.distance uses a separate hypothesis of an equally long return route. LukePilate.languages checks the changed order of the three languages in John.

LukeAgreements contains fourteen biconditionals with 22 dependencies on imported theorems. They include the status of the loaves given to David, repetition of a rebuke, two requirements on brothers who succeed one another, preparation of the pasch and the use of Psalm 30 at bedtime.

### John

All 880 verses are cited in 236 arguments across 23 additional modules. The theorem statements use all 865 local links to people, groups and places. JohnWitness and JohnBethany distinguish the two places called Bethania. JohnPorches and JohnSiloe compare the two pools and the instructions given to the men. JohnCrossing follows the boats that come from Tiberias and JohnShore counts the seven disciples and distinguishes dragging the net from drawing it onto land.

JohnReadings tests ten comparisons of strings, numbers and addresses in the five editions. JohnWitnessAgreements adds fourteen biconditionals with nineteen dependencies on Verified Talmud theorems. The earlier JohnAgreements remains separate. The water passages include the question about drawing water at the feast, the brook crossed on the way to the garden, the basin at supper and the 153 fish at the shore.

### Acts

Thirty-three modules from ActsUpperRoom to ActsReadings add 299 arguments covering all 1,004 verses. Every one of the 1,372 indexed references to people, groups and places in Acts appears directly in a theorem type citing that verse. ActsTyre uses the seven from ActsSeven. ActsVessels and ActsMalta apply the transfer, soundings, rescue and replacement results from VoyageToRome to the directory entries for the ships, the boat and the people aboard.

ActsAgreements adds 17 comparisons using 21 checked dependencies in Verified Talmud. The three discussions at the Red Sea are Berakhot 54a, Megillah 10b and Sotah 11a. The names in Yevamot 63a use the same person constants as Ruth and Naama the Ammonitess, mother of Roboam. The use of the latter identity excludes the woman in Genesis 4 and the town in Josue 15.

ActsReadings compares 15 passages in 14 arguments. The five editions are ordered English, Latin, Italian, Russian and Greek. The extra stop at Trogyllium in Acts 20, the port in Lycia called Lystra in English, the storm wind and the sign on the replacement ship are checked against the corresponding local readings by the companion reader tests.

### Romans

Nineteen modules from RomansOpening through RomansReadings add 177 arguments. All 433 verses have checked readings. All 219 indexed occurrences of people, groups and places in this letter occur directly in theorem types citing those verses. RomansSpirit uses the existing chapter 8 proofs. RomansGreetings checks the order of greetings, distinguishing 26 individual recipients, including two unnamed relatives, from eight individual senders.

RomansAgreements adds 17 comparisons using 21 checked dependencies. Romans 10:8 and Eruvin 54a share the mouth and heart of Deuteronomy 30:14. Romans 11:4 and Chullin 4b use the seven thousand of 1 Kings 19:18 in different arguments. For the meal in 2 Chronicles 18, the king of Judah uses the shared person `Talmud.Catalog.«yehoshafat»`. The steward in 1 Kings and the prophet of Abdias retain separate Bible entries.

RomansReadings compares 19 addresses in 17 arguments. In edition order the forms are English, Latin, Italian, Russian and Greek. Russian places the last three verses at 14:24–26. In the English text, Romans 9:8 and 9:24 follow [Challoner in Project Gutenberg 8352](https://www.gutenberg.org/ebooks/8352) for “but they” and “not only”.

### Septuagint forms in STEP

`Canon/Septuagint.lean` records 27 references for 11 keys on lines that TIPNR marks as LXX additions. `septuagintByName` retrieves the key, Greek form, source address and part, and the parallel Douay address. `mem_septuagint` characterizes the lookup. `asen_at_hareph` checks that Nehemiah 7:24 carries the Hareph entry in English and the Asen form in STEP. `israel_source_parts` retains both parts of 1 Samuel 14:41. These links document STEP’s indexing and do not independently establish a Greek manuscript reading. The canon audit reads the forms back from Lean and checks them against the manifest.

### Greek subscriptions

`Canon/Subscriptions.lean` retains the 14 bracketed Greek closing notes, each with its Greek address, the corresponding final Douay address and every indexed Greek form in source order. The 51 links are separate from the English verse index. `subscriptionsByName` has a membership theorem. `phebe_subscription` shows that Phebe occurs in the Greek note at Romans 16:27 while her key is absent from the English verse at that address. Both the standalone audit and the site comparison check this data. The subscription text records the edition’s claims about transmission without establishing their historicity.

### First Corinthians

The 23 FirstCorinth modules add 203 arguments and cover all 437 verses, including 139 occurrences of people, peoples and places in theorem types. FirstCorinthOpening and FirstCorinthFarewell use the earlier Corinth results about baptism and workers. FirstCorinthSea connects the cloud and passage to Exodus and the explicit Red Sea name to Hebrews. FirstCorinthWitnesses bounds overlap between groups without assuming that every appearance involved different people. FirstCorinthChange distinguishes fish, birds, beasts and humans in the comparison of flesh.

FirstCorinthAgreements checks 13 comparisons using 19 proof dependencies across 14 Verified Talmud modules. Both results about the toll in Numbers 25 use the same person as Bible.Catalog.phinehas. The son of Eli and the priest in Ezra have separate keys. The sea comparison in Taanit 22b checks the words for the ship in danger before the quotation from Genesis 2:7. FirstCorinthReadings checks 28 comparisons against 32 sets of five source phrases. The English statement about all rising and the Russian and Greek statements about all being changed are recorded separately.

### Second Corinthians

The 16 SecondCorinth modules add 144 arguments covering all 256 verses. The companion roles in chapters 8 and 12 remain distinct, as do the person rebuked in 2:6 and the offender in the first letter. SecondCorinthShipwrecks counts the eight perils in order and separates the time spent in the deep from the number of wrecks. It also tests the limits of using Acts 27 to identify a particular ship.

SecondCorinthAgreements pairs 11 arguments with 14 Verified Talmud proofs on topics including the order of the waters and light, generosity, the number of lashes and the threshold for witnesses. SecondCorinthReadings checks 29 sets of expressions across five editions in 22 comparisons. They include the river and sea terms, two adjoining Greek spellings of Belial, the basket in the Russian account and the final blessing in Greek.

### Galatians through Jude

The 1,638 verses in these eighteen letters have 651 indexed links to people, groups and places. Each occurs in at least one theorem statement citing that same verse. `GalatianWitnesses`, `EphesianWitnesses`, `JamesExamples`, `HebrewsPriesthood` and `HebrewsFaith` apply the earlier readings to the catalog entries. `GalatianWitnesses.twoCities` distinguishes two uses of the name Jerusalem in the same argument. `HebrewsPriesthood.twoBearers` keeps Joshua and Jesus distinct in chapter four. The six modules covering the shorter letters now include explicit cases of the scope of an instruction, its converse and the difference between the reader’s family links and the names given in the text.

`LetterReadings` checks 24 comparisons using 42 sets of phrases in English, Latin, Italian, Russian and Greek. Italian describes Noah together with seven others in 2 Peter 2:5. Adding him to that group gives the eight in 1 Peter 3:20. The reader tests match all 210 forms to their local verse numbers and to the statements. The words belong to the five editions distributed in the reader. The classification of the phrases is editorial.

### Revelation

The 23 modules from ApocalypseOpening through ApocalypseReadings add 228 readings covering all 405 verses. The statements use all 183 local references to people, peoples and places. John on Patmos has a separate key with a link to the traditional identification. Michael and Gabriel use the imported Talmud people. In chapter 18 the lists of speakers overlap in verse 17. A statement about the wealth of shipowners does not establish the wealth of every sailor.

ApocalypseAgreements uses 27 Verified Talmud theorems in 20 comparisons. Each comparison also cites the earlier passage at which the Talmud quotation was checked. For example, the river in Revelation 22 is compared with Ezekiel 47. The proof about boats preserves the assumptions of the discussion of the future river.

ApocalypseReadings compares 59 phrases across five editions, including the two descriptions of the mariners in 18:17–18. The numbers and categories assigned to the words are editorial inputs. Lean checks what follows from the assignments and the reader tests locate each extract in its edition.

## Douay readings and names at water

`Canon.longerReadings` records clauses present in the [Gutenberg Challoner edition](https://www.gutenberg.org/ebooks/1581) at Judges 7:18, Mark 8:6, Ephesians 1:18 and Hebrews 11:9. Surrounding punctuation follows the reader. The theorem `reader_clauses` checks each shorter form against the text stored in Lean and verifies that the longer reading differs.

`Bible.NamesAtWater` follows the families in Genesis 5, the eastern boundary in Numbers 34, the Fish Gate in Nehemiah 3 and the crossing of the Jordan at flood. `PatriarchWaters.ana` and `OneChroniclesNations.seir` distinguish the Ana associated with the hot waters from the Ana listed with Sebeon.

The 90 indexed episodes have 654 person, people and place links across 526 distinct verses. `EpisodeWells`, `JordanEpisodes` and `EpisodeWitnesses` complete their use in arguments. Each such link has a theorem whose statement names the catalog key and whose references include the very same verse. The 27 New Testament books satisfy this check across all 7,951 verses and 5,759 links of these kinds.

## Name keys

`directory.json` gives the stable keys and groups for all 7,486 directory entries. The keys are adapted from [STEPBible.org](https://www.stepbible.org/) TIPNR by Tyndale House Cambridge ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)) and supplemented with Douay spellings. A spelling may refer to several people or places.

`identities.json` records 429 editorial links to Talmud.name. For these figures, Bible.Catalog uses the exact imported person constant. Unlinked people have a separate slug prefix. Places, groups, spellings and other entries have their own type. In particular, the prophet Micah has key `micah-h4318k`, distinct from `micah` in Judges.

Run `python3 catalog.py` to rebuild the Lean constants from the public directory or pass the path to the reader's names.json to update the directory first. The verifier rebuilds the catalog from source, checks all statement name keys and checks that the identity map is one-to-one.


## Tyre and Babylon

The verifier checks that the verse groups and terms in `market.json` match the list in `Bible/Markets.lean`. The site checks each indexed term against the cited Douay verse. Lean counts distinct selected terms and their intersection, including two Tyrian mentions of iron but only one entry for iron in the intersection. The list is an editorial selection. It retains “precious stone” and “precious stones” separately and indexes the material in expressions such as “vessels of brass”. Merchant labels summarize the passages. Ezekiel 27:23 names traders, and the following verse lists wares collectively.

RomanLetters, CoastalLetters and Nephthar add 50 arguments concerning Maccabean waterways. The verifier checks the four ordered lists in `recipients.json` against Lean. The Russian opening remains unidentified, and the other 18 entries match across editions.

ActsWater compares baptism in Samaria, Caesarea and Ephesus. The Caesarea event is the command in Acts 10:48. Its separate date of performance is unspecified. The audit builds imported local modules in dependency order so the comparison of gifts in Acts can reuse the earlier Conditions proof.

PsalmPrayer, PsalmSeas and PsalmAgreements contribute 51 arguments about water in the Psalms. The 22 new biconditionals use the imported Talmud theorems directly. Their assumptions distinguish the words of the psalm from the interpretation in the cited discussion.

IsaiahPools, IsaiahIslands and IsaiahAgreements contribute 59 arguments. The 21 biconditionals include a comparison of two readings about helping relatives in Isaiah 58:7. The verifier checks the five lists in `isaiah.json` against the ordered data in IsaiahIslands. The unkeyed sea in the English, Italian and Latin lists occupies the position of Tarshish in Hebrew and Russian.

EzekielWaters, EzekielCity and EzekielAgreements contribute 40 arguments, including ten two-way agreements with VerifiedTalmud. The verifier compares the ordered portions and gates of Ezekiel 48 in `tribes.json` across five editions. EzekielCity imports the list of tribes sealed in Revelation 7 from Patmos and checks both membership and count.

Corinth, LetterWaters and RainAndWashing cover 30 arguments from the letters. Corinth distinguishes the named individuals from the household Paul adds and leaves room for unremembered baptisms. The argument on the spiritual drink imports the crossing result from RedSea, and the comparison in 1 Peter reuses the household count from Letters.

BaptismQuestion, CoastReadings and CupAndPitcher check 34 arguments in Matthew, Mark and Luke. The dilemma about John’s baptism separates the objections to the two replies and proves when both are needed. The route to the Passover room distinguishes the guide from the role of host. Neither the directory keys nor the argument establish whether one individual occupied both roles. The coastal readings reuse JordanGospels, Galilee and GalileeMeals.

TempleSea, JeremiahWaters, JeremiahCoasts and BasinAgreements add 42 arguments. Nine use imported Talmud results in both directions, including two ways to count the support groups. The Sea’s reported capacities remain separate fields in the two accounts. The unit conversion and upper-bound readings are explicit hypotheses. The catalog distinguishes King Hiram from the craftsman and King Zedekiah from the son of Chenaanah.

JobSpeeches, JobCreatures, JobHousehold and JobAgreements add 58 arguments. Sixteen use imported Talmud results in biconditionals. The register distinguishes Eliphaz the Temanite from his namesake, Elihu from the opening three visitors, and the four doubled livestock counts from the repeated numbers of children. In Job’s dialogue the speaker’s assumptions belong to the model of that speech. For instance, JobSpeeches.accusation checks why Eliphaz’s inference about the withheld drink cannot establish guilt from distress alone.

The five registers in `stations.json` share the 42 directory keys and verse numbers in `Bible/Itinerary.lean`. The audit compares every register to the Lean route. The site importer also checks every printed form against Numbers 33 in its edition.

`Bible.Wilderness` examines the well song, the requests for passage, the borders and the distinction between a report of thirst and a later supply. `Bible.NumAgreements` includes 24 equivalences using imported proofs. These include competing interpretations of the two dates in Numbers 19 and the sea boundary in Numbers 34. The commentary’s assumptions are stated separately from the verse references.

`Bible.Leviticus` compares the aquatic clauses in Leviticus 11 and Deuteronomy 14, including the difference between “neither” and “at least one missing.” This is a logical comparison of descriptions. The three habitats follow the English text. `Bible.LevAgreements` imports 29 Talmud arguments, including the discussion of moderate rain. The English rain clause is in Leviticus 26:3 and the Hebrew quotation is in 26:4.

`Bible.JoshuaBorders` compares the order of eight selected markers in Joshua 15 and 18. The audit checks the directory keys and verse positions in all five registers in `border.json` against the two Lean lists. Within each verse, the site importer checks the order of the printed forms. The name Bohan identifies the person after whom a stone is named. Russian and Hebrew place that stone and the ascent in 18:17.

`Bible.JoshuaAgreements` supplies 22 further equivalences for Joshua. Jair in Numbers 32:41 and Deuteronomy 3:14 shares the identifier for Yair son of Manasseh in the interpretation of Joshua 7:5. The verse itself has no personal name for this reading.

`Bible.SirachWaters` verifies the five named rivers in the four edition registers from `sirach.json`. Their order is compared to the list in `Bible.FourRivers`. `Bible.WisdomVoyage` reuses the ark argument when comparing the ship, the ark and the idol. The association of the anonymous survivors with Noah and Moses follows the narrative parallels identified in the notes.

`Bible.SirachAgreements` uses the name Ben Sira as a shared attribution for Jesus son of Sirach. The catalogue traditions differ in their full names. The comparison at Sirach 26:1 is about doubling within a unit. It preserves the distinction between the years in Douay and the days in the Talmud. The extension of the proverb about poverty to nights comes from the discussion of Proverbs 15:15.

### Waters in the prophets

`Bible/PropheticWaters.lean` compares the endings of Amos 5:8 and 9:6 in five editions. The proof checks equality of each final sequence and disagreement on the preceding word. The audit checks both token lists against `amos.json`. The reader export independently reconstructs them from each edition, ignoring punctuation, case and Hebrew pointing. Other arguments in this module make their assumptions explicit, including the whole-unit interpretation of the equal shares in Zechariah 14:8.

### Gates and the water readings in Judith

`GateAgreements` checks four equivalences using the imported proofs about Ezra, the early gloss on admission to the assembly and the restriction on song during the drowning. `Gates` reuses the earlier Bible arguments for the port at Joppa, the Red Sea, bitter springs, cisterns and the proposed deadline. The four edition records in `periods.json` carry the counted event, two numbers and the wording and verse for each. The audit checks the numerical records against Lean and the site export checks the phrases in Judith 7.

### Samuel, Kings and Chronicles

`bethlehem.json` gives six selected phrases in each account of the water brought to David, with zero-based Unicode character offsets for five editions. The site export verifies every substring against the text. The register checks the rows against `Bible/Bethlehem.lean`, where the theorem checks the number of witnesses and the order of the phrases. Matching the phrases by meaning is editorial.

`RoyalAgreements` checks six equivalences using imported proofs. These include the two distinct Mephibosheth entries in 2 Samuel 21:7–8 and the conflicting attributions concerning Michal. The count of seven is independent of the question about Michal. `SamuelWaters` and `KingsWaters` state assumptions for the narrative, numerical and conditional arguments.

### Boolean truth tables

During the register check, `verify.py` passes each eligible proved biconditional to a Lean evaluator. The evaluator obtains the left and right propositions from the theorem application itself and computes each truth value independently using its decidable instance. The current selection covers a single group of one to four Boolean parameters, a single equivalence and no explicit quantifiers. It yields 7,040 rows for 2,290 theorems.

The `inputs` field gives the parameter order. Rows run from all false to all true with the rightmost input changing fastest. The two characters in each `truthRows` entry encode the left and right truth values in order. The audit rejects mismatched results or missing rows. Both `00` and `11` satisfy the equivalence. The separately checked theorem and its imported dependencies remain available in the same record.

The 61 arguments in `AlternativeAgreements`, `LeviticusChoices` and `VowAgreements` follow discussions quoting verses with alternatives or explicit conditional wording. They include multiple readings of one verse and discussions citing several verses. A verse’s inclusion records the connection to that discussion. It does not imply that every part of the verse states the model’s assumptions.

## Advent and Christmas readings

Advent covers 16 questions from the daily articles, including the difference between silence and inability to communicate in Luke 1. AdventAgreements imports 19 Talmud discussions of Hannah, the firstborn and the laws in Leviticus 12. A comparison can preserve a dispute. For example, the wilderness model proves exactly when the two readings of Exodus 13 yield different answers. Luke 2 supplies the occasion for revisiting the command, without assigning either later interpretation to Luke.

## Exodus 21

ExodusJudgments uses 37 VerifiedTalmud modules in 33 comparisons. The proof for Exodus 21:18 isolates the case where witnesses saw an object that the court cannot examine. The two readings of the evidence agree in the remaining three cases. These models describe historical interpretations. Verse coverage records a citation, and a chapter with every indexed quotation linked can still contain other arguments.

## Ezra, Nehemiah, Tobias and Judith

No indexed Talmud quotation remains open in these four books, so these are direct modules only. EzraReturn and EzraScribe follow the decree of Cyrus, the census of the return, the altar and foundation, the letters to Artaxerxes and Darius, the journey of Esdras and the separation of the strange wives. NehemiahWall and NehemiahLaw follow the report from Susa, the night survey, the builders by their gates, the sword and trowel, the release of debts, the reading of the law, the covenant, the dedication of the wall and the last reforms. Both census lists are recorded as data: in each, the named entries fall short of the total of forty-two thousand three hundred and sixty, and the modules prove the sums rather than reconcile them. Ezra’s vessels likewise sum to two thousand four hundred and ninety-nine against the stated five thousand four hundred. TobiasJourney and TobiasReturn count the ten talents, the seven husbands, the three nights and the hundred and two years of the elder Tobias. JudithSiege and JudithVictory count the army of a hundred and forty-two thousand, the five days, the three years and six months of widowhood and the hundred and five years of Judith’s life. The eight narrative modules cite every Douay verse of the four books.

ReturnRolls compares the two registers using an explicit alignment by verse. It checks that every entry in Ezra 2:3–35 is accounted for exactly once, including Megbis with no counterpart. Sixteen paired counts agree. The increases of 1,745 and decreases of 327, with 156 for Megbis, give a family subtotal difference of 1,262. The other counted groups add nine to the difference. The proof uses the two modules’ data and leaves the shared assembly figure of 42,360 intact.

JudithMarch traces the early campaigns and the positions on either side of Bethulia. TobiasRoutes distinguishes the Galilean landmark from the bearer of Naasson and the two stops on the journey. Across Ezra, Nehemiah, Tobias and Judith the register includes the catalog key in the statement of a theorem for each of the 669, 939, 202 and 323 indexed person, people and place links respectively.

## The shorter letters

JohnJudeLetters, PastoralCharges, CatholicLetters, PeterThessalonians, TimothyCharges and ColossiansPhilippians add 186 arguments for 2 and 3 John, Philemon, Jude, Titus, 2 Thessalonians, 2 Peter, 1 John, 1 Peter, 1 Thessalonians, 1 and 2 Timothy, Colossians and Philippians. Lists record the ladder of eight virtues in 2 Peter, the three witnesses in 1 John, the seven closing commands of 1 Thessalonians, the qualities of a bishop in Titus, Paul’s seven credentials in Philippians and the six household rules in Colossians. Every Douay verse of these fourteen letters is cited.

## First and Second Chronicles

Each of the 2,944 local name links in 1 Chronicles and 1,630 in 2 Chronicles occurs in a statement at the corresponding address. `LeviticalTowns` compares Joshua’s 48 names with the 42 in the four lists of Chronicles. Six cities of refuge occur in both. `TempleLots` follows the eighth priestly course into Luke 1 and gives the assumptions under which the extra name in the musical lots supplies a sixth son. `RecordsAndPrayers` uses the Talmudic readings of the sons of Josias, the response to the psalm, Solomon’s appeal, Manasses and the two names of the son of Jonathan.

`ChronicleParallels` keeps distinct reports of the mother of Abia, the year of the fortification of Rama and the age of Ochozias. `TempleWaters` follows the two Gihon keys, the timber shipments to Joppe and the ships at Asiongaber. `two_gihons` verifies that a shared Strong number and Hebrew form return different locations in the Eden lists and the Jerusalem passages.

Eleven direct modules add 327 arguments alongside the existing comparisons for all 12 indexed quotations from 1 Chronicles and 21 from 2 Chronicles. OneChroniclesNations, OneChroniclesTribes and OneChroniclesReturn count the genealogies: ten generations from Adam to Noe and ten from Sem to Abram, the thirteen sons of Jectan, the eight kings and eleven dukes of Edom, the seven sons of Isai, the sixteen kings from Solomon to Josias, the twenty-two high priests to Josedec, Heman’s line back to Israel, and those who first dwelt again in Jerusalem. OneChroniclesArk, OneChroniclesHouse and OneChroniclesCourses follow David from Hebron through the ark, the promise of a house, the census of eleven hundred thousand and four hundred and seventy thousand, Ornan’s floor, the twenty-four priestly courses, the two hundred and eighty-eight singers and the twelve monthly companies. TwoChroniclesSolomon, TwoChroniclesAsa, TwoChroniclesJosaphat, TwoChroniclesOzias and TwoChroniclesCaptivity run from Gabaon and the dedication to the seventy years and the decree of Cyrus. With these 327 arguments every Douay verse of both books is cited.

## First and Second Kings

All 2,887 personal and geographical links across Kings have direct arguments. `RoyalDistricts` checks the names and family relations behind the twelve appointments. `KingsAtSea.sameCoast` uses the two fleet accounts to compare the weights of gold despite agreement on the coast, partners and destination. `PrayersAndKings` checks the direction of prayer, Elias running before Achab and the speech of Rabsaces alongside the waters of Siloe against three imported proofs.

`TwoKingsExile.reignsInMonths` retains both three-month reigns. The comparisons in the closing chapter keep the day of arrival of Nabuzardan, the height of the capital, the number of courtiers and the date of Joachin’s release separate from the parallel readings in Jeremias 52. `TwoKingsExile.siege` makes the twelve-month assumption explicit.

OneKingsAgreements imports the 42 Talmud discussions that quote 1 Kings and had no model, in 54 shared biconditionals: Abisag in the narrative sequence, Adonias whom the crown did not fit, Nathan uninvited, the three kinds of bowing, Joab at the altar, Solomon’s thirteenth officer, the four hundred and eightieth year, the heights of the house and the oracle, the two handbreadths left in the ark, the king judged before the congregation, Solomon’s turned heart, the calves of Bethel and Dan, the matter of Urias, Asa’s conscripts, the keys of rain, the King in the third troop after wind, earthquake and fire, and the vineyard of Naboth. OneKingsThrone, OneKingsTemple, OneKingsDivided, OneKingsDynasties, OneKingsElijah and OneKingsAhab add 162 direct arguments, from Solomon’s twelve governors and the judgment of the two mothers to the thrice-drenched altar on Carmel and Micheas before the two kings. TwoKingsAgreements imports the 28 discussions that quote 2 Kings, in 34 shared biconditionals: what Eliseus saw at Bethel, the minstrel and the joy of a mitzva, the Sunamitess who knew he was holy, the firstfruits in famine, Naaman in the house of Remmon, Giezi and his sons as the four lepers, Eliseus’ three illnesses, the salamander, the brazen serpent left for Ezechias, causeless hatred, Holda and Jeremias, and the great house. TwoKingsElisha, TwoKingsJehu, TwoKingsSamaria, TwoKingsHezekiah and TwoKingsExile add 153, from the three captains of fifty and the double portion to the fall of Samaria, the hundred and eighty-five thousand, Josias’ Pasch and Joachin raised in the thirty-seventh year. With them every Douay verse of both books is cited and every indexed quotation starting in them has a model linked through a shared theorem. Citation and pairing do not exhaust the arguments of these books.

## First and Second Samuel

The 1,540 name links in 1 Samuel and 1,508 in 2 Samuel all occur directly in statements at the indexed verses. `BesorShares.samePortion` applies the rule for equal shares at the brook. `MessengersAtWater.passesTheCushite` separates the order in which Joab sends the runners from the order in which they arrive. `SamuelParallels.fatherOfBenaiah` reads the father’s name from the Hebrew quotation, leaving the priest of the Joas narrative separate. The comparisons with Chronicles keep the measures and currencies of the two purchases distinct, and record both starting points in the pursuit after the breakthrough at Baal Pharisim.

OneSamuelAgreements imports the 30 Talmud discussions that quote 1 Samuel and had no model, in 43 shared biconditionals: Heli’s sons and the bad report, the house that dies young unless it studies, Samuel withholding nothing, flight as the beginning of falling, the golden vessels beside the ark, the men of Bethsames who gazed, Saul a year old in sin, the great stone for slaughter by day, the messenger on a mitzva errand, David’s six praises, Saul spared for his modesty in the cave, and the woman of Endor. OneSamuelShiloh, OneSamuelKingdom, OneSamuelSaul, OneSamuelDavid, OneSamuelFugitive and OneSamuelGilboa add 198 direct arguments, from Anna’s vow and the five golden emerods to Goliath’s armour, the arrows of Jonathan, Abigail’s gift and the death of Saul on Gelboe. TwoSamuelAgreements imports the 39 discussions that quote 2 Samuel, in 48 shared biconditionals: the Book of the Just and the bow, Abner’s back stroke, Phaltiel weeping to Bahurim, the leprosy of Joab’s house, the screen before Bethsabee, Nathan’s judgment, Thamar’s hair, the intervals before Absalom’s revolt, the giant with twenty-four digits, and Areuna’s gift. TwoSamuelHebron, TwoSamuelCovenant, TwoSamuelHouse, TwoSamuelAbsalom and TwoSamuelMighty add 169: the reigns of seven and a half and thirty-three years, the six sons born in Hebron and eleven in Jerusalem, the one ewe lamb restored fourfold, the counsels of Achitophel and Chusai, the four giants of Arapha, the thirty-seven mighty men and the three choices after the census. With them every Douay verse of both books is cited and every indexed quotation starting in them has a model linked through a shared theorem. Citation and pairing do not exhaust the arguments of these books.

## Deuteronomy, Joshua and Judges

DeuteronomyReview, DeuteronomyCommand, DeuteronomyStatutes and DeuteronomyBlessing add 109 direct arguments, from the forty years and eleven days’ journey through the blessings and curses to the death of Moses at a hundred and twenty. With them every Douay verse of Deuteronomy is cited. JoshuaJericho, JoshuaKings, JoshuaLots and JoshuaCovenant add 99, among them the thirty-one kings, the city counts of each tribe’s lot including Juda’s ten town groups, the six cities of refuge and the forty-eight cities of the Levites. With them every verse of Joshua is cited. JudgesAgreements imports the 35 Talmud discussions that quote Judges and had no model, in 50 shared biconditionals: the Book of the Upright, Debbora’s wicks, the curse of Meroz, Samson’s bell between Saraa and Esthaol, the foxes that turn back, and Delilah recognizing words of truth. JudgesCycles, JudgesDeliverers, JudgesAbimelech, JudgesSamson and JudgesNoKing add 148 direct arguments: the years of oppression and rest, Gedeon’s army reduced to three hundred, Joatham’s four trees, the minor judges’ years, Samson’s three false answers before the true one, and the six hundred of Benjamin left after the war, four hundred of whom found wives at Jabes Galaad. With them every verse of Judges is cited and every indexed quotation starting in Judges has a model linked through a shared theorem. Citation and pairing do not exhaust the arguments of these books.

## Genesis

GenesisBeginningsAgreements, GenesisPatriarchsAgreements and GenesisJosephAgreements import the 122 Talmud discussions that quote Genesis and had no model, in 162 shared biconditionals. Among them are the years of the righteous filled to the day, Abimelech’s curse fulfilled in Isaac’s eyes, the binding read on the second day of the new year, Ephron’s silver, the ladder as wide as four angels, the signs Rachel passed to Leah, Joseph’s beard and the procession at Jacob’s burial. GenesisCreation, GenesisFlood, GenesisAbram, GenesisPromise, GenesisJacob, GenesisReturn, GenesisJoseph and GenesisEgypt add 220 direct arguments. They check that each patriarch’s years before and after his son add up to the stated total and that Mathusala dies in the year of the flood, that the table of nations counts fourteen, thirty and twenty-six for seventy, that Shem’s line puts Thare two hundred twenty-two years after the flood, that Jacob’s present to Esau numbers 560 head, that Edom has eight kings, and that the souls of Jacob’s house total seventy. With them every Douay verse of Genesis is cited and every indexed quotation starting in Genesis has a model linked through a shared theorem. Citation and pairing do not exhaust the arguments of the book.

## Exodus

ExodusEgyptAgreements, ExodusLawAgreements, ExodusCovenantAgreements and ExodusSanctuaryAgreements import the 147 Talmud discussions that quote Exodus and had no model, in 219 shared biconditionals. Among them are the king who knew not Joseph, the midwives’ houses, Amram’s marriage to his aunt, the Egyptian Passover, the manna stored after Moses died, the mountain held over Sinai, the conspiring witness, the hundred sockets of silver and the weekday of the first of Nisan. ExodusBondage, ExodusPlagues, ExodusSinai, ExodusTabernacle, ExodusCalf and ExodusBuilding add 162 direct arguments. They count the ten plagues and the point where the magicians fail, the rulers of thousands, hundreds, fifties and tens, the forty-eight boards on ninety-six sockets, the twenty-two cups of the candlestick and the sixty pillars of the court. They also check that every piece made in chapters 36–39 has the measures commanded in chapters 25–30, and that the hundred silver sockets of chapter 38 equal the ninety-six under the boards and the four under the veil. With them every Douay verse of Exodus is cited and every indexed quotation starting in Exodus has a model linked through a shared theorem. Citation and pairing do not exhaust the arguments of the book.

## Numbers

NazariteAgreements, WildernessAgreements, BalaamAgreements and RefugeAgreements import the 159 Talmud discussions that quote Numbers and had no model, in 201 shared biconditionals. Among them are the Nazarite’s shaving, the second Passover, the spies’ report, Core’s sons, the red cow, Balaam’s blessings, the vows of a betrothed girl and the cities of refuge. NumbersCensus checks the arithmetic of the book in Lean: the twelve tribal counts give 603,550 at Sinai and 601,730 in Moab, the camps and the princes’ days follow one order, the 273 excess firstborn pay 1,365 sicles, the Tabernacles calves number seventy, and the Midianite spoil divides into the stated halves and portions. It also records that the Levite clans of Numbers 3 sum to 22,300 against a stated 22,000. NumbersMarch, NumbersRebellion and NumbersInheritance add direct arguments for the march, the rebellions and the inheritance laws. With them every Douay verse of Numbers is cited and every indexed quotation starting in Numbers has a model linked through a shared theorem. Citation and pairing do not exhaust the arguments of the book.

## Leviticus 19–27

PriestlyAgreements, FestivalAgreements and RedemptionAgreements import the 60 Talmud discussions that quote Leviticus 20–27 and had no model, in 67 shared biconditionals. Among them are the Moloch law’s “of his seed,” the trace of a divorce, the high priest who stays in the holy places, the scope of the festival readings, the prosbul and the added fifth. SeparationAndPriesthood, FeastsAndVows and RitesAndDistinctions add 69 direct arguments. With them every Douay verse of Leviticus is cited and every indexed quotation starting in Leviticus has a model linked through a shared theorem. Citation and pairing do not exhaust the arguments of the book.

## Leviticus 17–18

AltarAndKinship imports Talmud discussions quoting Leviticus 16–18 in 21 shared models, among them the sacrifice outside the camp, covering of blood and the degrees of kinship. FieldAndHousehold adds 12 direct arguments. The kinship model shows that the daughter-in-law case defeats reading the list as blood relatives alone. Every Douay verse of Leviticus 16–18 is cited and every indexed quotation starting in those chapters has a model. A citation records participation in a model, not an exhaustive reading.

## Leviticus 19

HolinessAgreements connects 37 Talmud discussions to 32 two-way arguments. The comparison of mixed planting tests two different formal accounts of Rabbi Akiva’s position on maintaining growth. Neighbour adds 14 arguments about the chapter and related passages, including the gleanings left for Ruth, the deadline for wages, and the questions about neighbours in Luke 10. Together these modules cite each of the 37 verses. A chapter can have additional interpretations beyond those represented here.

## Leviticus 22

SacredFood and Offerings compare 35 Talmud discussions with the biblical passages they cite. The betrothal argument uses two independent imports to show when the accounts give the same answer. OfferingDays adds ten readings of the text, including a comparison of the deadlines in chapters 7, 19 and 22. The three modules cite all 33 verses of the chapter. An age condition or deadline in these models is one part of a larger rule.

## Five cases in Leviticus 4

`Bible.Unwitting` records the priest, assembly, prince and two individual offerings as five readings. Fields track explicit wording, so absence of a closing formula says nothing about whether forgiveness was granted. The proofs check consequences of this transcription. Readers can inspect the passages in the [chapter comparison](https://bible.yachts/#read/Lev.4).

`Bible.ErrorAgreements` uses declarations from 29 VerifiedTalmud modules. For example, `matter` identifies the two conditions shared by the court and elder models. It does not equate the full laws governing the two offices. The verifier checks the imported theorem constants in the proofs and evaluates 56 Boolean cases in this module.

## Jubilee and redemption

`Bible.JubileeCycle` distinguishes ordinary harvests from elapsed years. In the illustrative seven-week cycle, `crops n` counts completed harvests and `remaining n` counts those still to come. The verifier evaluates the latter at all 50 starting points with Lean and independently counts the working years. The resulting array is exported on the `step` theorem for the reader. The `surplus` calculation assumes one fixed value per ordinary harvest. The `wages` theorem separately counts years of service.

`Bible.JubileeAgreements` compares 30 imported Talmud discussions. The models of slavery describe historical arguments. The chapter distinguishes debt service with a release provision from hereditary slavery. Its unequal treatment is explicit in `JubileeCycle.unequal`.

## The Day of Atonement

`Bible.AtonementAgreements` uses proofs from 28 VerifiedTalmud modules. The theorem `likeness` adds height to the shorter comparison of appearance and value. The theorem `validException` identifies the nonideal pairs admitted under the interpretation of the repeated word for goat. Both truth tables use appearance, height and value in that order.

`Bible.AtonementDay.lots` checks the two complementary assignments independently of those features. The chapter also compares the two return-to-camp clauses and the recurrence of an annual observance with the single offering described in Hebrews. This last comparison concerns frequency alone.

## Deuteronomy 22

`Bible.NeighbourAgreements` imports 28 Talmud discussions. The theorem `evidence` proves when the model can distinguish two competing claims to a lost item. The verifier evaluates the imported function for zero, one and two witnesses per claimant. Entries in `witnessAwards` run by row for A and by column for B. Zero means hold, one selects A and two selects B. The imported theorem explicitly checks (0,0), (0,2), (1,0) and (2,0). The other five entries are applications of its definition.

`Bible.NeighbourDuties` distinguishes the duties in the text from the later cases. The final clause of the English chapter appears at 23:1 in Italian and Hebrew. The chapter’s historical judgments are studied as texts. In particular, the proof about the absence of help uses the field passage as a counterexample to an inference from lack of rescue to lack of a cry.

## Restitution and offerings in Leviticus 6

`Bible.RestitutionAgreements` uses 26 discussions. Its `exactFifth` theorem generalizes the ratio from the ten-unit example of `ChangeAcquiresAndTheFathersRobbery` to multiples of five. The verifier evaluates the two branches of the imported function for every multiple of five from 5 through 100. Each entry of `fifths` gives the supplement for the person’s own taking and for the parent’s taking, respectively. This convention concerns the particular imported model.

`Bible.Restitution` compares the total with the pledge in Luke 19:8 and checks other arguments about the offerings. Hebrew Leviticus 5:20–26 corresponds to the first seven verses of this chapter in the four translations.

## The peace offering in Leviticus 7

`Bible.PeaceOfferings.window` checks the time limit for thanksgiving and for vowed or voluntary offerings. Its second and third inputs mark the start of the second and third days. The reader uses only chronological combinations. `Bible.PeaceOfferings.meal` then considers the time, the meat and the eater. The formalization assumes known ritual status.

`Bible.PeaceAgreements` uses 21 VerifiedTalmud discussions. The theorem `intention` considers the earlier intention to eat outside the permitted period. The theorem `doubtful` compares the initial inferences drawn from the two clauses of verse 19. Neither is a ruling on the six day and offering combinations in the reader.

## The birthright in Deuteronomy 21

`Bible.Birthright.division` proves that the shares sum to the stated number of units for any number of other sons. The verifier evaluates seven family sizes, with equal and double shares in that order, for an illustrative estate of 2,520 units. Each triple gives the firstborn’s share, one other son’s share and the other sons’ combined share.

`Bible.BirthrightAgreements` uses 24 imported discussions. The yoke test refers to verse 3. Its Talmud module also discusses the elders’ declaration and explicitly cites verse 7 there. Only the declaration receives the verse 7 quotation link.

## Numbers 5

The nine arguments in `Bible.Camp` include the recipient of restitution and a counterexample to inferring guilt from suspicion. The report in `Camp.uncertainty` records jealousy and absence of a witness. Verse 14 supplies two accounts with different truth values for the allegation. The equivalence checks when both fit the report.

The 22 equivalences in `Bible.CampAgreements` compare the passage with 22 imported discussions. The models describe the premises of the historical readings. They make no claim that an ordeal can determine guilt.

## Deuteronomy 25

`Bible.MeasureAgreements` compares 21 Talmud discussions. The theorem `allowances` specializes both parts of the imported weighing theorem to the same quantity, a multiple of twenty. The verifier exports ten triples giving the quantity, the extra amount for liquids and the extra amount for dry goods. The fractions come from the discussion of exact weighing.

`Bible.Measures` separates the ox rule from the premise Paul uses to apply it to human work. It also distinguishes uniform weights from accurate weights and the immediate call to remember from a later obligation conditioned on rest.

## Deuteronomy 13 and 18

`Bible.Inquiry.objections` combines two grounds for rejecting a speaker’s claim. `converse` uses a fulfilled prediction followed by an invitation to other gods as a counterexample. The absence of both objections supplies no positive proof of authority. `exactScope` addresses the instruction at the chapter boundary, numbered 12:32 in English and 13:1 in Hebrew.

`Bible.InquiryAgreements` uses 21 Talmud discussions in 20 equivalences. The verse links include two occurrences of בליעל in Deuteronomy 13 and 15. The comparison of the three verbs of inquiry refers to the one verse in chapter 13.

## Ecclesiastes 7 and 8

`Bible.Kohelet.reversal` checks the two mismatches in the narrator’s observations. `sample` supplies a two-person counterexample to generalizing a search result beyond the people examined. The 18 equivalences in `Bible.KoheletAgreements` use 15 Talmud discussions, including the two pairs of landforms and waters in Rabbi Meir’s reading.

The Hebrew questions at the beginning of 8:1 correspond to the end of 7:30 in the Douay numbering. The quotation witness preserves the Hebrew address. The interpretation about Moses cites the English address of the questions. The next phrase, about the shining face, is in 8:1 in both editions.

## The remaining Ecclesiastes readings

`Bible.Preacher` adds 41 arguments about labour, time, companionship, knowledge and judgment. `Bible.PreacherAgreements` adds 33 equivalences across 33 Talmud discussions. In particular, `trade` fixes both duties assumed by the discussion and switches the interpretation of the word for wife. `swimming` fixes the reason given for the additional opinion while allowing the opinion itself to be accepted or declined. Both use the imported proof terms of `TeachingATradeAndSwimming`.

Across the book each English verse has at least one citation. A citation may supply context or a premise for an argument involving several verses. This does not count or exhaust the possible interpretations.

## The Twelve

The argument register includes all 1,051 verses and all 785 local person, people and place links in the Twelve. `AmosAddresses.ravine` distinguishes the boast involving Lo-debar and Karnaim from the threat extending to the Brook of the Arabah. `ZechariahWaters.equal` derives the change in the full seasonal outflow when the change in half is given. `TwoWarnings.turn` distinguishes Jonah’s intended first destination from the city of the second command.

`MegiddoLament.twoKings` imports `TwoMourningsInTheTargum.consequence` and uses the same catalog constants for Ahab, Josiah and Necho. The verse itself locates the lament. The two kings belong to the interpretation. `MegiddoLament.journeys` checks where Kings and Chronicles differ in the order of wounding, death, transport and burial. The two entries for Jeroboam identify the son of Nebat and the son of Jehoash separately.

## Ruth and Malachi

The statement keys cover the 120 local personal, collective and geographical links in Ruth, 7 in Ecclesiastes, 43 in the Song, 42 in Lamentations and 91 in Baruch. `SongWitnesses.scentAndSpring` compares the scent of the garments to the origin of the water across five editions. `CityInLament.prayer` preserves the English and Italian positions of Jeremiah’s heading. `BaruchExile.ancestry` links five father–son pairs, a writer in Babylon and a reading beside the Sedi.

`GateAndGiftAgreements.anchors` uses the earlier Ezekiel ship-sale proof and the imported four-category case. The separate `wording` theorem checks the terms for anchors and waiting at positions 31 and 50 of paragraph 4, counted from zero. The verifier exports the two inventory counts and the shortfalls for gatherings of zero to twelve people from VerifiedTalmud.

`Ruth.lineage` checks the ten names from Perez through David and the suffix beginning with Obed. The reader importer verifies each successive pair against its parent-child records and chapter references. Malachi’s final six verses are 3:19–24 in Hebrew.

Micah and MicahAgreements add 35 arguments. The seven shared models use eight imported discussions. The decree count in Micah 3 depends on both JudgesOfIsraelAndThreeCalamities and ThreeDecreesForThreeSins. The group count in Micah 5 allows overlapping roles. The short measure in Micah 6 assumes identical container weights.

Obadiah, Nahum, Haggai and ShoreAgreements add 41 arguments covering all 106 Douay verses across the three books. Eight shared models use seven Talmud discussions. ShoreAgreements.comparison uses both Kiddushin 82b and Niddah 70b, keeping the receipt of mercy distinct from a request for mercy. Nahum.nineveh compares the reprieve in Jonah with the judgment in Nahum without assuming dates.

Habakkuk, Joel, Zephaniah and CoastAgreements add 63 arguments across 182 Douay verses. Fifteen shared models use fourteen Talmud discussions. The positions in CoastAgreements.chain count words in Shabbat 33a from zero. CoastAgreements.watch and CoastAgreements.rain distinguish the initial lack of rain from the two extremes that follow.

NightVisions, Zechariah and ZechariahAgreements add 76 arguments citing all 211 Douay verses. The 22 shared models use 21 Talmud discussions. Zechariah.seasons applies PropheticWaters.halves independently to summer and winter to compare the two seasonal totals. The model assumes equal division in whole units within each season. It assumes no particular volume.

Chronicles adds 30 arguments across 34 previously uncited chapters. They distinguish joint counts from overlapping lists, age eligibility from head counts, and the duration of a reign from inclusive year labels. The register now cites at least one passage in each chapter of both books.

ChroniclesAgreements checks eleven readings of 1 Chronicles against eleven imported discussions. The two names in Shabbat 56b give the same father. The clothing verbs in Megillah 15a match after the two specified changes to their inflected forms.

TempleAgreements checks fifteen additional discussions of 2 Chronicles. The comparison in vessels keeps the objection and the reply separate. They can yield equal truth values while referring to different sets of vessels.

ReturnAgreements compares Ezra and Nehemiah with 22 Talmud discussions. The royalYear theorem checks two ways to read the dates in Nehemiah 1 and 2. For a year beginning in Tishrei or Nisan, crossing no boundary agrees with placing Kislev before Nisan within the year.

Resettlement checks six inferences about the unfinished wall, household debt, the governor’s allowance and the distribution of households in Nehemiah 4, 5 and 11.

AmosAgreements checks nineteen discussions in seventeen arguments. The paired readings of Amos 6:7 distinguish the precedence of a mourner from that of a bridegroom and compare two accounts of priority in exile.

Amos adds sixteen arguments for the causal questions, judgments, reversals and restoration. The three-and-four calculation varies overlap, leaving the literary interpretation open.

LamentAgreements compares eighteen discussions of Lamentations. The tears theorem checks the singular and plural Hebrew readings in Berakhot 32b and Bava Metzia 59a against the position of the negated verb. Lamentations distinguishes the present refusal from a permanent one and separates resemblance to the sea from the question of equal sorrow.

SongAgreements checks thirty Talmud discussions. The vineyard proof compares two denominators at every positive scale. The feast proof connects the friends in the Song and the merchants in Hosea to Job’s question about Leviathan. SongReadings considers the conditional directions, requests and garden visits.

HoseaAgreements compares thirty discussions, including the harvest and Jubilee readings, the two conditions for reconciliation and the contrast between two walkers. HoseaReadings adds seventeen inferences about the wilderness, the vanished harvest, judgment and return.

ShortLetters, Thessalonica and PrisonLetters check fifty-one arguments across ten letters. ShortLetters.eighth derives the total aboard the ark and the number accompanying Noah from the Genesis account and the two Petrine references.

FirstPeter and FirstJohn add 39 arguments about hope, suffering, baptism, conduct, love and testimony. The verifier rejects links from the Johannine letters alone to the catalog entry for John the Baptist. The testimony readings in LetterWaters refer to Jesus and leave the writer’s identity open.

LakeNames adds 23 arguments. The boundary accounts use Cenereth and Ceneroth for the lake. The module also checks the five fortified cities, the two waters of the pursuit from Merom, the child rescued in Wisdom and the casting and removal of the bronze sea.

SeaCrossings and FishingAccounts add 28 and 16 arguments. They distinguish the commanded campsite from the landmarks of the pursuit, trace the Red Sea through later recollections, separate the gates from the towers in Nehemias and follow the fish from the Tigris to the return of Tobias.

StormWitnesses adds 14 arguments about the ark, Jonah and storms. The remnant argument removes Noe from the eight survivors to count his seven companions. The sign of Jonas counts three days and three nights separately.

HarbourRoutes adds 37 arguments. The companions in Acts 20:4 number seven when Pyrrhus is counted as Sopater’s father. Removing the Greek stop at Trogyllium preserves the order of the other landmarks in Acts 20:14–15. The merchant lists distinguish the printed Douay terms from concordance labels derived from other editions.

ShipNames and ShipAccounts add 64 direct arguments about the ark, royal fleets, the prophets, harbour accounts, fishing and sea journeys. They distinguish a proposed destination from a shipyard, compare the 420 and 450 talents reported from Ophir, and follow the roles of the passengers and crew. The catalogue keys include ancestral labels used for tribes and editorial links between language editions. Their use in a premise leaves the identification open to review.

VoyageToRome adds 19 arguments with 42 directly referenced directory keys. The arguments distinguish the harbour of departure from the proposed winter destination, the two Alexandrian ships, and the named port from the neighbouring city. The two soundings in Adria establish a five-fathom decrease in depth. The calculation makes no assumption about distance sailed. The spelling arguments distinguish Lystra in Lycaonia from the Lycia stop and keep the title Caesar separate from an identification of a ruler.

GalatiansReadings, EphesiansReadings and SongRefrains add 31, 27 and 28 direct arguments. Together with the earlier modules they cite all 420 verses of the three books. The Galatian lists check the wording of the Douay edition. The Song counts summit names independently of the number of geographical features, and distinguishes the two searches in which the speaker encounters watchmen.

AmosVisions and LamentVoices add 24 and 21 arguments. Together with earlier work they cite all 147 verses of Amos and all 154 of Lamentations. HoseaSigns adds 26 arguments and completes citations for all 198 verses of Hosea. HebrewsWitnesses adds 35 arguments and completes citations for all 303 verses of Hebrews. BaruchExile adds 35 arguments and completes citations for all 213 verses of Baruch. The register now cites 20,479 distinct verses, with every verse cited in 54 of 73 books. These counts measure citations and leave open further questions about each passage.

Galatians adds 19 arguments across the six chapters. The interval theorem derives chronological order from the 430 years in Galatians 3:17. It requires a separate premise about confirmed agreements to derive protection against cancellation.

Ephesians adds 18 arguments across six chapters. The winds theorem tests the implication from maturity to stability and exhibits a counterexample to its converse. The ascent theorem states the letter’s interpretation as a premise and preserves the difference between receiving and giving gifts.

Watering follows the hills, the restored garden and the workers in Corinth. PsalmAgreements.rainSources uses both VerifiedTalmud theorems from UpperChambersAndTheDeep to identify the assignments to Rabbi Yehoshua and Rabbi Eliezer in Taanit 9b.

FirstTimothy adds 16 arguments across six chapters. The shipwreck theorem uses three positions to show why the two named examples do not determine a total. SeaPassages.conscience separately checks the scope of “some” in the preceding verse.

HebrewsRest and HebrewsHope add 33 arguments across the thirteen chapters. The later invitation in Hebrews 4:8 concerns Joshua. The appeal in 4:14–16 concerns Jesus. The self-oath in 6:13–19 connects the account in Genesis to the existing anchor models. HebrewsHope.esau and NeighbourAgreements.field give different readings of the same Genesis passage.

RevelationWarnings adds 25 arguments including the three laments in Revelation 18. The time model gives all three voices the same interval. It demonstrates a possible reading without fixing a historical chronology. The catalog distinguishes the figure addressed at Thyatira from the queen of Israel.

DawnAgreements adds 25 reciprocal models for Psalms 20–39 and related passages. The heading in Hebrew 22:1 is checked separately from the cry in 22:2. The night reading is fixed in the scroll example, and the day reading supplies the second count.

SongPsalmAgreements adds 29 reciprocal readings covering Psalms 40–59 and associated passages. PsalmWashings distinguishes a request from its fulfilment, an observer’s conclusion from a command and present prosperity from the final outcome.

DoveAgreements pairs the quotations from Psalms 60–79 and associated passages with 34 readings. The two discussions of fear and calm share a single ordering predicate. The proof of immediate succession uses both imported results.

RainPsalmAgreements pairs Psalms 80–99 and their related quotations with 24 readings. The cloud narrative and the palm and cedar comparison are separate propositions in the same discussion.

HallelAgreements links Psalms 100–119 and associated passages to 40 Talmud discussions. The count of Hallel themes includes the sea crossing, and the comparison of habitats links the catalogue of creatures with the following verse about the sea.

FinalPsalmAgreements pairs the remaining Psalm quotations through Psalm 150. The three readings of the closing line distinguish the short divine name, the blessing for fragrance and the dispute over recitation. The livelihood model compares a count of three keys with a count of four.

HorebAgreements connects Deuteronomy 1–9 with 38 Talmud discussions. The comparisons of renewed speech and the timing of performance each use proofs from both discussions. BeforeJordan adds 16 arguments about exceptions, conditions, warnings and the limits of an inference from the text.

RainAndTitheAgreements connects 47 Talmud discussions with Deuteronomy 10–14 and related verses. The two coin proofs distinguish exemption from liability and availability for redemption. RainAndHarvest adds ten arguments about conditional promises, the scope of commands and the difference between possession and provision.

ReleaseAgreements connects 37 Talmud discussions with Deuteronomy 15–17 and related verses. The voluntary repayment and city court comparisons each invoke two imported proofs. OpenHand covers release, the risk of bias, the qualifications of witnesses and tests of a prophetic claim. Its final argument uses the case in Deuteronomy 13 to show why fulfillment alone cannot establish an obligation to obey.

WitnessAgreements compares 24 discussions of Deuteronomy 19–20. The forest reading is checked directly against the single restriction in a second imported module. NeighborsAndElders treats the evidence needed for a charge, the conditions for returning home, the elders’ declaration and the firstborn share.

PledgeAgreements connects 35 Talmud discussions with Deuteronomy 23–24, Proverbs, Leviticus and Exodus. The deed, altar and acceptance comparisons use two discussions apiece. LostAndFound includes custody of an animal, the risk of a fall, the difference between silence and a delayed vow, and the separate obligations of a creditor and an employer at sunset.

FirstFruitsAgreements connects 23 discussions with Deuteronomy 26–28 and their parallel passages. The rewards comparison uses both accounts of Abraham’s thread and strap. HarvestAndRain treats consistent weights, the recipients of the tithe, and the contrasts between rain and dust, abundance and thirst, and the promised land and the voyage back to Egypt.

SongOfMosesAgreements connects 33 discussions with Deuteronomy 29–34 and related passages. Its Hanukkah comparison invokes both discussions about the authority of a rabbinic commandment. LastAssembly treats the scope of the covenant, the song as a witness, images of rain and dew, and the succession of Joshua.

OfferingAgreements connects 34 discussions to Leviticus 1–7 and Numbers 18. The voluntary participation comparison uses both DaughtersOfIsraelAndLeaning and HandsOptional. OfferingChoices treats changes in means, ingredients, timing and the amount restored. The arithmetic example explicitly assumes a fifth of the principal.
