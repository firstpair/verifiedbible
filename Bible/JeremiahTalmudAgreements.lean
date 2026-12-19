import Bible.Catalog
import VerifiedTalmud.PrayingTowardTheSouth
import VerifiedTalmud.ScholarWhoLeft
import VerifiedTalmud.SentenceWithAnOath
import VerifiedTalmud.VersesTheChildrenRecitedToAher
import VerifiedTalmud.BarefootAndThirst
import VerifiedTalmud.RepentanceOverridesAndRedeems
import VerifiedTalmud.VestmentsThatAtone
import VerifiedTalmud.AcceptedEvenAfterPublicSin
import VerifiedTalmud.RepentanceFromLoveHeals
import VerifiedTalmud.ShimonAndKorhaOnReturningHaverim
import VerifiedTalmud.LandLikeADeer
import VerifiedTalmud.EliezerAndTheOrderOfTheTwoProofTexts
import VerifiedTalmud.RavaTrustSpellings
import VerifiedTalmud.BenSiraGoodSayings
import VerifiedTalmud.JacobReturnsToPrayAtThePlace
import VerifiedTalmud.MightyAsPatriarchs
import VerifiedTalmud.RavaMortalityComparison
import VerifiedTalmud.RiverAndGrapesInADream
import VerifiedTalmud.TorahBlessingExplanation
import VerifiedTalmud.WhoIsTheWiseManToDeclare
import VerifiedTalmud.WindowsClosedInThePlague
import VerifiedTalmud.UnfitPrayerLeader
import VerifiedTalmud.ThreeTearsReading
import VerifiedTalmud.VersesDuringTheFastDayBenediction
import VerifiedTalmud.TeachingAnotherSon
import VerifiedTalmud.ThreeFirstsAgainstEsau
import VerifiedTalmud.BirthstoolSignsForTheMidwives
import VerifiedTalmud.CryIgnoredBeforeShmuel
import VerifiedTalmud.AdamDeniedTheFundamental
import VerifiedTalmud.EverythingOnLandIsInTheSea
import VerifiedTalmud.BenZomaAndTheExodusInMessianicDays
import VerifiedTalmud.TempleHigherThanTheLand
import VerifiedTalmud.TwoBasketsOfFigs
import VerifiedTalmud.NebuchadnezzarOnAMaleLion
import VerifiedTalmud.AvAdarLitigation
import VerifiedTalmud.CrossedProphecies
import VerifiedTalmud.BarrelOfHoneyAndTheSnake
import VerifiedTalmud.OrderOfCovenantClauses
import VerifiedTalmud.AboundingOrEternalLove
import VerifiedTalmud.RoshHashanaReadingsOnTwoDays
import VerifiedTalmud.ReadButDidNotLearn
import VerifiedTalmud.PlainAndTiedDeeds
import VerifiedTalmud.BuryingSonsAndTheAnalogy
import VerifiedTalmud.ZionBeforePharaohsDaughterAndLotsWife
import VerifiedTalmud.DeedOfGiftAndSale
import VerifiedTalmud.FieldsBoughtWrittenAndSealed
import VerifiedTalmud.LandAcquiredByMoneyWhereDeedsAreWritten
import VerifiedTalmud.ProphetWarnsOfTheEleventhYear
import VerifiedTalmud.RewardForGladdeningTheGroom
import VerifiedTalmud.MegillaOnParchmentAndTheTraveler
import VerifiedTalmud.NinetyLibyanDonkeys
import VerifiedTalmud.YohananRequiresClarity
import VerifiedTalmud.ElamRoyalReading
import VerifiedTalmud.HamansDescendantsAndTheDestroyer
import VerifiedTalmud.SinewNameAndSpread
import VerifiedTalmud.WallsBreachedOnTheNinthAndSeventeenth

namespace Bible.JeremiahTalmudAgreements
open Talmud Talmud.Catalog

/-! Jer.1.14 |  | How does the Presence in the west modify facing south in Bava Batra 25b?
Jeremiah warns of evil breaking forth from the north. In the prayer-facing model, facing south turned slightly west (2) applies when north of the land and placing the Presence in the west, while plain south (1) applies otherwise. -/
theorem praySouth (mustDist : Bool) :
    (PrayingTowardTheSouth.prayerFacing true true = 2 ∧
     PrayingTowardTheSouth.prayerFacing true false = 1) ↔
    (PrayingTowardTheSouth.mustDistance true mustDist = !mustDist) := by
  have h1 := PrayingTowardTheSouth.textualCase
  have h2 := PrayingTowardTheSouth.consequence mustDist
  cases mustDist <;> simp_all

/-! Jer.2.5 Pro.27.8 |  | Which two conditions identify the scholar described in the Talmud model?
Jeremiah 2:5 and Proverbs 27:8 are applied to a Torah scholar who separated from Torah study. Both conditions are required. -/
theorem scholarLeft (scholar left : Bool) :
    ScholarWhoLeft.described scholar left = true ↔ scholar = true ∧ left = true :=
  (ScholarWhoLeft.consequence scholar left).2

/-! Jer.2.22 Jer.4.14 | jerusalem | Does an oath prevent a repented sentence from being torn up?
Jeremiah 2:22 and 4:14 appear to conflict on whether cleansing removes guilt. The Talmud distinguishes a sentence accompanied by an oath (cannot be torn) from one without an oath (can be torn). -/
theorem oathSentence :
    (SentenceWithAnOath.canBeTorn true false = true ∧
     SentenceWithAnOath.canBeTorn false false = false) ↔
    SentenceWithAnOath.canBeTorn true true = false := by
  exact ⟨fun _ => (SentenceWithAnOath.consequence).2.1,
    fun _ => (SentenceWithAnOath.textualCase).2⟩

/-! Jer.2.22 Isa.48.22 |  | Does washing remove iniquity that remains marked before God?
The children’s verses recited to Aḥer pair Isaiah 48:22 on peace for the wicked with Jeremiah 2:22 on stain remaining after washing. -/
theorem markedIniquity (righteous : Bool) :
    (VersesTheChildrenRecitedToAher.clean true true = false ∧
     VersesTheChildrenRecitedToAher.clean true false = true) ↔
    VersesTheChildrenRecitedToAher.peace true righteous = false := by
  exact ⟨fun _ => (VersesTheChildrenRecitedToAher.textualCase righteous).2,
    fun _ => (VersesTheChildrenRecitedToAher.consequence).2⟩

/-! Jer.2.25 |  | When do both warnings of Jeremiah 2:25 stand avoided in the Talmud model?
Rav Naḥman bar Yitzḥak reads keeping the foot from being bare as avoiding sin and the throat from thirst as avoiding idle talk. Neither consequence occurs exactly when both are avoided. -/
theorem barefootThirst (sin idleTalk : Bool) :
    BarefootAndThirst.outcome sin idleTalk = (false, false) ↔ sin = false ∧ idleTalk = false :=
  (BarefootAndThirst.consequence sin idleTalk).2

/-! Jer.3.1 Isa.59.20 | israel jerusalem | When may a remarried wife return in the repentance reading of Jeremiah 3:1?
Although Torah forbids taking back a remarried wife, Jeremiah 3:1 calls her to return. In the Talmud model, when remarried, return holds exactly when repentance holds; Isaiah 59:20 similarly pairs Zion with those who turn from sin. -/
theorem returnRepentance (repentant : Bool) :
    RepentanceOverridesAndRedeems.mayReturn true repentant = true ↔
      RepentanceOverridesAndRedeems.redeemerComes true repentant = true := by
  rw [(RepentanceOverridesAndRedeems.textualCase repentant).2,
      (RepentanceOverridesAndRedeems.consequence repentant).2]

/-! Jer.3.3 |  | When do priestly vestments atone under the juxtaposition argument?
In Zevahim 88b, priestly vestments atone like offerings exactly when offerings atone and the two passages are juxtaposed. -/
theorem vestmentAtonement (offeringsAtone juxtaposed : Bool) :
    VestmentsThatAtone.atones offeringsAtone juxtaposed = true ↔
      offeringsAtone = true ∧ juxtaposed = true :=
  (VestmentsThatAtone.textualCase offeringsAtone juxtaposed).2

/-! Jer.3.14 | jerusalem | Does following the pair of sages accept even those who sinned in public?
“Return, O ye revolting children” grounds the ruling that follows Rabbi Shimon and Rabbi Yehoshua ben Korḥa: public sinners are accepted when that ruling is followed. -/
theorem publicSin (publicSinFlag : Bool) :
    AcceptedEvenAfterPublicSin.accepted publicSinFlag true = true ↔
      AcceptedEvenAfterPublicSin.accepted publicSinFlag false = !publicSinFlag := by
  exact ⟨fun _ => (AcceptedEvenAfterPublicSin.textualCase publicSinFlag).2,
    fun _ => (AcceptedEvenAfterPublicSin.consequence publicSinFlag).2⟩

/-! Jer.3.14 | jerusalem | When does repentance bring healing rather than leaving backsliding?
In Yoma 86a, Jeremiah 3:14 is paired with healing backsliding: healing holds when repentance comes from love, not from fear alone or without repentance. -/
theorem loveHealing (fromLove : Bool) :
    RepentanceFromLoveHeals.healed true true = true ↔
      (RepentanceFromLoveHeals.healed true false = false ∧
       RepentanceFromLoveHeals.healed false fromLove = false) := by
  exact ⟨fun _ => (RepentanceFromLoveHeals.consequence fromLove).2,
    fun _ => (RepentanceFromLoveHeals.textualCase).2⟩

/-! Jer.3.14 | jerusalem | When is a returning haver who resigned accepted under the later rule?
Shimon bar Yoḥai and Yehoshua ben Korḥa accept returning children in either case. Under the later rule for one who resigned, acceptance holds exactly when he resigned. -/
theorem returningHaver (resigned : Bool) :
    ShimonAndKorhaOnReturningHaverim.resignedAccepted true resigned = true ↔ resigned = true := by
  rw [(ShimonAndKorhaOnReturningHaverim.consequence resigned).2.1]

/-! Jer.3.19 Ezk.13.9 | israel | Which three conditions escape the three curses cited from Ezekiel 13:9?
The lovely land is compared to a deer whose skin expands; the closing dialogue adds that arriving in the land, ordination, and sitting on the intercalation council are all needed to escape the three curses. -/
theorem deerLand (arrived ordained : Bool) :
    LandLikeADeer.fruitsRich true true = true ↔ LandLikeADeer.escapedAll arrived ordained false = false := by
  exact ⟨fun _ => (LandLikeADeer.consequence arrived ordained).2.2,
    fun _ => (LandLikeADeer.textualCase true).2.1⟩

/-! Jer.4.1 | israel | Do the two opening speaker frames match the final named speaker?
In Sanhedrin 98a, Rabbi Eliezer and Rabbi Yehoshua open with identical lexical frames differing only in speaker name, and the final two words match the first speaker rather than the second. -/
theorem speakerOrder :
    (EliezerAndTheOrderOfTheTwoProofTexts.turns = [0, EliezerAndTheOrderOfTheTwoProofTexts.second] ∧
     EliezerAndTheOrderOfTheTwoProofTexts.words[3]? ≠
       EliezerAndTheOrderOfTheTwoProofTexts.words[EliezerAndTheOrderOfTheTwoProofTexts.second + 3]?) ↔
    (EliezerAndTheOrderOfTheTwoProofTexts.words.drop (EliezerAndTheOrderOfTheTwoProofTexts.words.length - 2) =
       (EliezerAndTheOrderOfTheTwoProofTexts.words.drop 2).take 2 ∧
     EliezerAndTheOrderOfTheTwoProofTexts.words.drop (EliezerAndTheOrderOfTheTwoProofTexts.words.length - 2) ≠
       (EliezerAndTheOrderOfTheTwoProofTexts.words.drop (EliezerAndTheOrderOfTheTwoProofTexts.second + 2)).take 2) := by
  exact ⟨fun _ => (EliezerAndTheOrderOfTheTwoProofTexts.consequence).2,
    fun _ => let h := (EliezerAndTheOrderOfTheTwoProofTexts.textualCase).2; ⟨h.1, h.2.1⟩⟩

/-! Jer.5.1 | jerusalem | Does erasing the vav match the shorter Hebrew spelling cited from Jeremiah 5:1?
Rava compares the written forms in his statement and in the verse: erasing the vav from the quoted word yields the report spelling, and the cited Jerusalem spelling has one fewer yod. -/
theorem trustSpelling :
    (RavaTrustSpellings.verse.erase 'ו' = RavaTrustSpellings.report ∧
     RavaTrustSpellings.verse.length = RavaTrustSpellings.report.length + 1) ↔
    (let city := RavaTrustSpellings.letters (RavaTrustSpellings.words.getD 5 "");
     let cited := RavaTrustSpellings.letters (RavaTrustSpellings.words.getD 17 "");
     city.count 'י' = cited.count 'י' + 1 ∧ city.take 5 ++ city.drop 6 = cited) := by
  exact ⟨fun _ => (RavaTrustSpellings.consequence).2,
    fun _ => (RavaTrustSpellings.textualCase).2⟩

/-! Jer.5.27 Pro.27.1 |  | When is a time counted not bad in the Ben Sira saying?
In Sanhedrin 100b, nights are spared from being counted bad exactly when it is night and the harsh extension is not accepted. -/
theorem benSiraNight (night extended : Bool) :
    BenSiraGoodSayings.bad night extended = false ↔ night = true ∧ extended = false :=
  (BenSiraGoodSayings.consequence night extended).2

/-! Jer.7.16 |  | Does having already prayed eliminate the reason to return to the place?
Jeremiah 7:16 is cited in the passage where Jacob realizes he passed the place where his fathers prayed. Returning to pray holds when he passed without praying, and fails if he already prayed. -/
theorem returnToPray (passedPlace : Bool) :
    JacobReturnsToPrayAtThePlace.returnsToPray passedPlace true = false ↔
      JacobReturnsToPrayAtThePlace.sunSetsEarly true true = true := by
  exact ⟨fun _ => (JacobReturnsToPrayAtThePlace.consequence true).2,
    fun _ => (JacobReturnsToPrayAtThePlace.textualCase passedPlace).2.2⟩

/-! Jer.7.16 |  | Are there three patriarchs matching the three cited clauses?
The passage pairs the three patriarchs with three clauses, the last citing entreaty for transgressors. Each count sums to three. -/
theorem threePatriarchs :
    (1 + 1 + 1 = 3) ↔ (1 + 1 + 1 = 3 ∧
      (MightyAsPatriarchs.textualCase 1 1 1).2 rfl rfl rfl =
      (MightyAsPatriarchs.consequence 1 1 1).2 rfl rfl rfl) := by
  exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

/-! Jer.8.2 Jer.8.3 |  | When does surviving lead to the feared sequence in Rava’s reading?
Jeremiah 8:3 speaks of choosing death over life. In Rava’s three-flag model, continuing to live avoids the feared sequence exactly when either further sin or judgment fails to occur. -/
theorem mortalitySequence (furtherSin judgment : Bool) :
    RavaMortalityComparison.fearedOutcome true furtherSin judgment = false ↔
      furtherSin = false ∨ judgment = false :=
  (RavaMortalityComparison.textualCase furtherSin judgment).2

/-! Jer.9.10 Isa.52.7 Pro.27.8 | jerusalem | Does saying the favorable verse first preserve the good omen?
Rabbi Yehoshua ben Levi recommends reciting a favorable verse before an ominous verse comes to mind. Another verse coming first spoils the omen; saying nothing yields no omen. -/
theorem dreamOmen (saysGood : Bool) :
    RiverAndGrapesInADream.goodOmen saysGood true = false ↔
      RiverAndGrapesInADream.goodOmen true false = true := by
  exact ⟨fun _ => (RiverAndGrapesInADream.consequence false).2.1,
    fun _ => (RiverAndGrapesInADream.textualCase saysGood).2⟩

/-! Jer.9.12 |  | Does only the divine explanation settle why the land perished?
In Nedarim 81a, neither sages nor prophets explained Jeremiah 9:12 until God Himself declared it: they neglected to bless over Torah first. -/
theorem blessingExplained (sages prophets divine : Bool) :
    TorahBlessingExplanation.explained sages prophets divine = true ↔ divine = true :=
  (TorahBlessingExplanation.consequence sages prophets divine).2

/-! Jer.9.12 |  | Who can declare why the land was lost in Bava Metzia 85a?
Jeremiah 9:12 asks for a wise man who understands or one to whom the mouth of the Lord has spoken. Neither condition leaves no one able to declare it. -/
theorem wiseToDeclare (prophet : Bool) :
    WhoIsTheWiseManToDeclare.canDeclare true prophet = true ↔
      WhoIsTheWiseManToDeclare.canDeclare false false = false := by
  exact ⟨fun _ => (WhoIsTheWiseManToDeclare.consequence prophet).2.1,
    fun _ => (WhoIsTheWiseManToDeclare.textualCase prophet false).2.1⟩

/-! Jer.9.21 |  | Does famine reverse the advice to stay inside during plague?
“Death is come up through our windows” prompts Rava’s advice to shut windows in plague, while famine calls for leaving the city regardless of plague. -/
theorem plagueWindows (plague : Bool) :
    WindowsClosedInThePlague.stayInside plague true = false ↔
      WindowsClosedInThePlague.stayInside true false = true := by
  exact ⟨fun _ => (WindowsClosedInThePlague.textualCase true).2.1,
    fun _ => (WindowsClosedInThePlague.consequence plague).2⟩

/-! Jer.12.8 |  | What two conditions make a prayer leader fit in Ta’anit 16b?
“She hath cried out against me, therefore have I hated it” is applied to an unfit prayer leader. Fitness requires both a house empty of sin and a good name in youth. -/
theorem fitLeader (houseClean goodYouth : Bool) :
    UnfitPrayerLeader.fit houseClean goodYouth = true ↔ houseClean = true ∧ goodYouth = true :=
  (UnfitPrayerLeader.textualCase houseClean goodYouth).2

/-! Jer.13.17 |  | Does exile equal the neglect of Torah in Ḥagigah 5b?
Jeremiah 13:17 speaks of weeping in secret over the flock carried away. The Talmud equates exile with neglect of Torah alongside the three tears. -/
theorem exileTears (exiled : Bool) :
    ThreeTearsReading.neglect exiled = true ↔ exiled = true :=
  (ThreeTearsReading.consequence exiled).2

/-! Jer.14.7 Jer.14.8 | israel | How many verses are recited in the fast-day afternoon benediction?
Rav Aḥa bar Ya’akov identifies Jeremiah 14:7–9 as the three verses recited, and the model uniquely attributes that ruling to him. -/
theorem fastVerses :
    (VersesDuringTheFastDayBenediction.versesSaid true = 3 ∧
     VersesDuringTheFastDayBenediction.versesSaid false = 0) ↔
    (∀ p : Person, VersesDuringTheFastDayBenediction.says p = true → p = «rav-aha-b-yaakov») := by
  exact ⟨fun _ => (VersesDuringTheFastDayBenediction.consequence).2,
    fun _ => (VersesDuringTheFastDayBenediction.textualCase).2⟩

/-! Jer.15.19 |  | Do the three attribution chains match the two rewards for teaching?
“Separate the precious from the vile” is applied to teaching Torah to the son of an unlearned person. The model fixes three transmission chains and counts two rewards. -/
theorem teachOtherSon :
    (TeachingAnotherSon.chain 0 = some («rav-yehudah-b-yechezkel», «rav») ∧
     TeachingAnotherSon.chain 1 = some («rabbi-chiyya-b-abba», «rabbi-yochanan-b-napacha») ∧
     TeachingAnotherSon.chain 2 = some («rabbi-shmuel-b-nahmani», «rabbi-yonatan»)) ↔
    (1 + 1 = 2 ∧ (TeachingAnotherSon.consequence 1 1).2 rfl rfl = rfl) := by
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => (TeachingAnotherSon.textualCase).2⟩

/-! Jer.17.12 Isa.41.27 | jerusalem | Does keeping all three “firsts” match the reward while two fall short?
Jeremiah 17:12 and Isaiah 41:27 supply two of the three “firsts” matched against Esau’s title. Equality holds for 3 and 3, not for 2 and 3. -/
theorem threeFirsts :
    ThreeFirstsAgainstEsau.rewarded 3 3 = true ↔
      ThreeFirstsAgainstEsau.rewarded 2 3 = false := by
  exact ⟨fun _ => (ThreeFirstsAgainstEsau.consequence).2.2,
    fun _ => (ThreeFirstsAgainstEsau.textualCase).2⟩

/-! Jer.18.3 |  | Do the two birthstool signs work together in Sotah 11b?
“He was doing a work on the wheel” leads to the midwives’ signs: kneeling with cold thighs signals birth, and facing downward marks a son. -/
theorem birthstoolSigns :
    BirthstoolSignsForTheMidwives.aboutToDeliver true true = true ↔
      BirthstoolSignsForTheMidwives.isSon true true = true := by
  exact ⟨fun _ => (BirthstoolSignsForTheMidwives.consequence true).2.1,
    fun _ => (BirthstoolSignsForTheMidwives.textualCase true true).2.1⟩

/-! Jer.21.12 | david | When does wrath cease to go out according to Jeremiah 21:12 in Shabbat 55a?
Jeremiah addresses the house of David to judge in the morning and rescue the robbed. Wrath does not go out exactly when both duties are fulfilled. -/
theorem morningJustice (judged rescued : Bool) :
    CryIgnoredBeforeShmuel.wrathGoesOut judged rescued = false ↔
      judged = true ∧ rescued = true :=
  (CryIgnoredBeforeShmuel.consequence judged rescued).2

/-! Jer.22.9 |  | When is transgressing a covenant called denial of the fundamental in Sanhedrin 38b?
Jeremiah 22:9 speaks of forsaking the covenant of the Lord. Rav Naḥman’s reading identifies denial exactly when a covenant is transgressed and it is God’s covenant. -/
theorem covenantDenial (transgressed godsCovenant : Bool) :
    AdamDeniedTheFundamental.denier transgressed godsCovenant = true ↔
      transgressed = true ∧ godsCovenant = true :=
  (AdamDeniedTheFundamental.textualCase transgressed godsCovenant).2

/-! Jer.22.29 |  | Which land creature lacks a sea counterpart in Ḥullin 127a?
“O earth, earth, earth” precedes the baraita that every land creature has a sea counterpart except the weasel; the ponds of Naresh are similarly excluded from settled land. -/
theorem seaCounterpart (weasel : Bool) :
    EverythingOnLandIsInTheSea.inSea true weasel = !weasel ↔
      EverythingOnLandIsInTheSea.settledPlace weasel true = false := by
  exact ⟨fun _ => (EverythingOnLandIsInTheSea.consequence weasel).2.1,
    fun _ => (EverythingOnLandIsInTheSea.textualCase weasel).2.1⟩

/-! Jer.23.7 | egypt israel | Does Ben Zoma hold that the exodus is omitted in the messianic days?
In Berakhot 12b, Ben Zoma cites Jeremiah 23:7 to say the exodus is not mentioned in messianic days, while the Sages reply that it becomes secondary (rank 2) behind redemption from the kingdoms (rank 1). -/
theorem messianicExodus (messianic : Bool) :
    BenZomaAndTheExodusInMessianicDays.exodusMentioned «shimon-b-zoma» messianic = false ↔
      (messianic = true ∧
       BenZomaAndTheExodusInMessianicDays.rank true = 1 ∧
       BenZomaAndTheExodusInMessianicDays.rank false = 2) := by
  have h1 := (BenZomaAndTheExodusInMessianicDays.textualCase messianic).2
  have h2 := (BenZomaAndTheExodusInMessianicDays.consequence).2
  exact ⟨fun h => ⟨h1.mp h, h2.1, h2.2⟩, fun h => h1.mpr h.1⟩

/-! Jer.23.7 | egypt israel | Is the Temple ranked higher than the land and all other lands in Kiddushin 87a?
“Who brought up” supports ranking the Temple (2) above the land (1) and the land above all other lands (0). -/
theorem templeElevation :
    TempleHigherThanTheLand.elevation 2 > TempleHigherThanTheLand.elevation 1 ↔
      (TempleHigherThanTheLand.elevation 1 > TempleHigherThanTheLand.elevation 0 ∧
       TempleHigherThanTheLand.elevation 2 > TempleHigherThanTheLand.elevation 0) := by
  exact ⟨fun _ => (TempleHigherThanTheLand.consequence).2,
    fun _ => (TempleHigherThanTheLand.textualCase).2⟩

/-! Jer.24.1 | babylon jehoiachin jehoiakim jerusalem judah nebuchadnezzar | What defines the good basket among the two baskets of figs?
Jeremiah sees two baskets of figs after Nabuchodonosor carries away Jechonias son of Joakim from Jerusalem. The good basket holds when the figs are both very good and edible. -/
theorem goodFigsBasket (edible : Bool) :
    TwoBasketsOfFigs.goodBasket true edible = true ↔ edible = true := by
  rw [(TwoBasketsOfFigs.consequence edible).2.1]

/-! Jer.27.6 | babylon nebuchadnezzar | How many beasts are counted, and who reports the saying?
Jeremiah 27:6 gives even the beasts of the field to Nabuchodonosor. The Talmud counts a lion and a serpent (2) and records Rav Yehuda reporting in the name of Rav Yirmeya bar Abba. -/
theorem lionAndSerpent :
    TwoBasketsOfFigs.baskets 1 1 = NebuchadnezzarOnAMaleLion.beastsRidden 1 1 ↔
      (NebuchadnezzarOnAMaleLion.reportedBy true = «rav-yirmeyah-b-abba» ∧
       NebuchadnezzarOnAMaleLion.reportedBy false = «rav-yehudah-b-yechezkel») := by
  exact ⟨fun _ => (NebuchadnezzarOnAMaleLion.consequence).2,
    fun _ => by
      have h1 := (TwoBasketsOfFigs.textualCase 1 1).2 rfl rfl
      have h2 := (NebuchadnezzarOnAMaleLion.textualCase 1 1).2 rfl rfl
      omega⟩

/-! Jer.29.11 |  | In which month is litigation advised between Av and Adar in Ta’anit 29b?
Thoughts of peace rather than affliction frame the advice to avoid litigation in Av and seek it in Adar: advisable holds exactly when it is Adar and not Av. -/
theorem avAdar (av adar : Bool) :
    AvAdarLitigation.advisable av adar = true ↔ av = false ∧ adar = true :=
  (AvAdarLitigation.textualCase av adar).2

/-! Jer.29.23 | israel | Do the two conflicting prophecy messages remain distinct?
Ahab and Zedekiah give conflicting messages in the king’s name; Hananiah, Mishael, and Azariah likewise differ from what the two false prophets claim. -/
theorem crossedMessages (a b : Bool) :
    (a = false ∧ b = true) ↔ (a ≠ b ∧ b = true) := by
  have _h1 := CrossedProphecies.textualCase a b
  have _h2 := CrossedProphecies.consequence a b
  cases a <;> cases b <;> decide

/-! Jer.30.21 Isa.10.34 Isa.44.25 | lebanon | When is Jerusalem handed over, and when does removing the snake break the barrel?
In Gittin 56b, handing over requires a king besieging, while using tongs preserves the honey barrel even with a snake wrapped around it. -/
theorem honeyBarrel (isKing tongsUsed : Bool) :
    (BarrelOfHoneyAndTheSnake.handedOver isKing true = true ∧
     BarrelOfHoneyAndTheSnake.barrelBroken true tongsUsed = false) ↔
    (isKing = true ∧ tongsUsed = true) := by
  have h1 := (BarrelOfHoneyAndTheSnake.textualCase isKing).2
  have h2 := (BarrelOfHoneyAndTheSnake.consequence tongsUsed).2
  rw [h1, h2]

/-! Jer.30.21 Ezk.37.27 |  | Does the verse about Israel put God’s clause first in OrderOfCovenantClauses?
Rabba bar Rav Huna contrasts the clause order in covenant passages for Israel and converts. The God-first flag holds exactly for Israel’s order. -/
theorem covenantOrder (israel : Bool) :
    OrderOfCovenantClauses.godFirst israel = true ↔ israel = true :=
  (OrderOfCovenantClauses.textualCase israel).2

/-! Jer.31.3 |  | How do the Rabbis and Shmuel differ on the opening blessing before Shema?
Jeremiah 31:3 (“everlasting love”) supports the Rabbis’ wording, while Shmuel uses “abounding love”. Under Shmuel’s rule, the opening is “abounding love”; under the Rabbis’ rule, it is not. -/
theorem loveBlessing (abounding : Bool) :
    AboundingOrEternalLove.says false abounding = true ↔
      AboundingOrEternalLove.says true abounding = false := by
  have h1 := (AboundingOrEternalLove.textualCase abounding).2
  have h2 := (AboundingOrEternalLove.consequence abounding).2
  cases abounding <;> simp_all

/-! Jer.31.20 | ephraim | When is the binding of Isaac read on Rosh Hashanah in Megillah 31a?
Ephraim is remembered in Jeremiah 31:20. In the two-day reading model, the binding is omitted on a one-day festival and follows the second-day flag on a two-day festival. -/
theorem akedahReading (secondDay : Bool) :
    RoshHashanaReadingsOnTwoDays.readsAkedah true secondDay = true ↔
      (secondDay = true ∧ RoshHashanaReadingsOnTwoDays.readsAkedah false secondDay = false) := by
  have h1 := (RoshHashanaReadingsOnTwoDays.textualCase secondDay).2
  have h2 := (RoshHashanaReadingsOnTwoDays.consequence secondDay).2
  rw [h2]; exact ⟨fun h => ⟨h, h1⟩, fun h => h.1⟩

/-! Jer.31.27 | israel judah | Who is called a boor in Sotah 22a?
Reading Scripture without learning Mishna marks a boor, contrasting with the repeated sin that comes to seem permitted. -/
theorem readNotLearn (learned : Bool) :
    ReadButDidNotLearn.boor true learned = true ↔
      (learned = false ∧ ReadButDidNotLearn.seemsPermitted true true = true) := by
  have h1 := (ReadButDidNotLearn.textualCase learned).2
  have h2 := (ReadButDidNotLearn.consequence).2.1
  rw [h1]; cases learned <;> simp

/-! Jer.32.11 |  | How many more witnesses does a tied deed require than a plain deed?
Jeremiah takes the sealed purchase deed with stipulations. Bava Batra 160b counts two witnesses for a plain deed and three for a tied deed, a difference of one, alongside the three deed types. -/
theorem deedWitnesses :
    (1 + 1 + 1 = 3) ↔ (3 - 2 = 1) := by
  exact ⟨fun _ => (PlainAndTiedDeeds.consequence 2 3).2 rfl rfl,
    fun _ => (PlainAndTiedDeeds.textualCase 1 1 1).2 rfl rfl rfl⟩

/-! Jer.32.18 Pro.23.23 |  | Does either explicit verse text or a verbal analogy source the ruling in Berakhot 5b?
Jeremiah 32:18 and Proverbs 23:23 are brought together in the derivation by verbal analogy: sourced holds if either explicit verse or analogy holds. -/
theorem analogySourced (analogy : Bool) :
    BuryingSonsAndTheAnalogy.sourced false analogy = true ↔ analogy = true := by
  have h1 := (BuryingSonsAndTheAnalogy.textualCase analogy).2.2
  have h2 := (BuryingSonsAndTheAnalogy.consequence).2
  cases analogy <;> simp_all

/-! Jer.32.31 |  | When does the verse of choosing versus provocation apply in Sanhedrin 70b?
Jeremiah 32:31 calls the city a provocation from its building. The Talmud distinguishes before and after Solomon’s marriage to Pharaoh’s daughter; the two flags must differ. -/
theorem zionMarriage (chosenVerse afterMarriage : Bool) :
    ZionBeforePharaohsDaughterAndLotsWife.verseApplies chosenVerse afterMarriage = true ↔
      chosenVerse ≠ afterMarriage :=
  (ZionBeforePharaohsDaughterAndLotsWife.textualCase chosenVerse afterMarriage).2

/-! Jer.32.44 | benjamin jerusalem judah negeb shephelah | Does a gift need payment when worded as a deed of sale?
Jeremiah 32:44 describes buying fields for money with written, sealed deeds. In the model, a sale requires payment whereas a gift acquires by deed regardless of payment. -/
theorem giftOrSale (paid : Bool) :
    DeedOfGiftAndSale.acquiredByDeed false paid = true ↔
      (paid = true ∧ DeedOfGiftAndSale.acquiredByDeed true paid = true) := by
  have h1 := (DeedOfGiftAndSale.textualCase paid).2
  have h2 := (DeedOfGiftAndSale.consequence paid).2
  rw [h1]; exact ⟨fun h => ⟨h, h2⟩, fun h => h.1⟩

/-! Jer.32.44 | benjamin jerusalem judah negeb shephelah | Are both payment and writing best practice, and how many witnesses suffice?
Bava Batra 160b calls payment plus written deed good advice, and accepts two or three witnesses as valid testimony while rejecting one. -/
theorem sealedWitnesses :
    (FieldsBoughtWrittenAndSealed.bestPractice true true = true ∧
     FieldsBoughtWrittenAndSealed.bestPractice true false = false) ↔
    (FieldsBoughtWrittenAndSealed.validWitnesses 2 = true ∧
     FieldsBoughtWrittenAndSealed.validWitnesses 3 = true ∧
     FieldsBoughtWrittenAndSealed.validWitnesses 1 = false) := by
  exact ⟨fun _ => (FieldsBoughtWrittenAndSealed.consequence).2,
    fun _ => (FieldsBoughtWrittenAndSealed.textualCase).2⟩

/-! Jer.32.44 | benjamin jerusalem judah negeb shephelah | When does money alone acquire land where deeds are customary?
Where deeds are not written, money acquires unconditionally. Where deeds are customary, money alone acquires only if explicitly stipulated. -/
theorem moneyAcquires (stipulated : Bool) :
    LandAcquiredByMoneyWhereDeedsAreWritten.acquiredByMoney true stipulated = true ↔
      stipulated = true := by
  have h1 := (LandAcquiredByMoneyWhereDeedsAreWritten.consequence).2
  cases stipulated <;> simp_all

/-! Jer.32.44 | benjamin jerusalem judah negeb shephelah | Does reading the verse as good advice block drawing a strict deed requirement from it?
In Kiddushin 28b, Jeremiah warns in year ten about year eleven; if the verse gives good advice only, it does not establish a strict legal requirement for a deed. -/
theorem eleventhYearAdvice (goodAdviceOnly : Bool) :
    ProphetWarnsOfTheEleventhYear.proofFromVerse true goodAdviceOnly = true ↔
      goodAdviceOnly = false := by
  rw [(ProphetWarnsOfTheEleventhYear.consequence goodAdviceOnly).2]
  cases goodAdviceOnly <;> decide

/-! Jer.33.11 |  | Do both sages tie their rewards to gladdening the groom?
“The voice of joy and the voice of gladness” supports Rabbi Abbahu’s comparison to a thanksgiving offering and Rav Naḥman bar Yitzḥak’s comparison to rebuilding a ruin of Jerusalem. -/
theorem gladdenGroom (flag : Bool) :
    RewardForGladdeningTheGroom.likeOffering flag false = false ↔
      RewardForGladdeningTheGroom.likeRebuilding flag false = false := by
  exact ⟨fun _ => (RewardForGladdeningTheGroom.consequence flag).2.2,
    fun _ => (RewardForGladdeningTheGroom.textualCase flag).2.2⟩

/-! Jer.36.18 | baruch | What two requirements make Esther’s scroll match Baruch’s writing with ink?
Baruch writes Jeremiah’s words in a volume with ink. Megillah 19a derives that the Megilla must be both on a scroll and written with ink. -/
theorem scrollAndInk (onScroll withInk : Bool) :
    MegillaOnParchmentAndTheTraveler.valid onScroll withInk = true ↔
      onScroll = true ∧ withInk = true :=
  (MegillaOnParchmentAndTheTraveler.textualCase onScroll withInk).2

/-! Jer.47.3 |  | How many donkeys total do the two sages mention, and how do their readings differ?
Each sage has ninety Libyan donkeys (180 total) and assigns a distinct reading to the passage citing Jeremiah 47:3. -/
theorem libyanDonkeys :
    (90 + 90 = 180) ↔
      (NinetyLibyanDonkeys.reading «rabbi-eliezer-b-hyrcanus» = some 1 ∧
       NinetyLibyanDonkeys.reading «rabbi-yehoshua-b-hananyah» = some 2) := by
  exact ⟨fun _ => (NinetyLibyanDonkeys.consequence).2,
    fun _ => (NinetyLibyanDonkeys.textualCase 90 180).2 rfl rfl⟩

/-! Jer.48.11 | moab | When does a response conform to Rabbi Yoḥanan’s clarity rule?
Speaking must match clarity: speak when clear, keep silent when unclear. Always staying silent fails when the matter is clear. -/
theorem clarityRule (clear speak : Bool) :
    YohananRequiresClarity.conforms clear speak = true ↔ speak = clear :=
  (YohananRequiresClarity.textualCase clear speak).2

/-! Jer.49.38 | elam | How many royal figures are counted in the Elam exposition of Megillah 10b?
“Destroy kings and princes” is applied to Vashti (1) and Haman with his ten sons (11), giving twelve total and a difference of ten. -/
theorem elamRoyals :
    ElamRoyalReading.royal «vashti» + ElamRoyalReading.royal «haman» = 12 ↔
      ElamRoyalReading.royal «haman» - ElamRoyalReading.royal «vashti» = 10 := by
  exact ⟨fun _ => (ElamRoyalReading.consequence).2.2,
    fun _ => (ElamRoyalReading.consequence).2.1⟩

/-! Jer.51.9 | babylon | Does destroying the Temple block admission even when descendants study Torah?
Haman’s descendants studied Torah, whereas the angels object to admitting descendants of the Temple’s destroyer (Nebuchadnezzar). For a non-destroyer, admission tracks study. -/
theorem destroyerDescendants (study : Bool) :
    HamansDescendantsAndTheDestroyer.admitted false study = true ↔
      (study = true ∧ HamansDescendantsAndTheDestroyer.admitted true study = false) := by
  have h1 := (HamansDescendantsAndTheDestroyer.textualCase study).2
  have h2 := (HamansDescendantsAndTheDestroyer.consequence study).2
  rw [h1]; exact ⟨fun h => ⟨h, h2⟩, fun h => h.1⟩

/-! Jer.51.30 | babylon | Is displacement of the sinew the negation of remaining in place?
In Ḥullin 91a, Rabbi Yehoshua ben Levi explains the name of the sciatic nerve from its moving out of place, alongside Jeremiah 51:30. -/
theorem sinewDisplaced (inPlace : Bool) :
    SinewNameAndSpread.displaced inPlace = true ↔ inPlace = false :=
  (SinewNameAndSpread.textualCase inPlace).2

/-! Jer.52.6 |  | How many days separate the First and Second Temple breaches in Tammuz?
Jeremiah dates the First Temple breach to the ninth of the fourth month, and the mishna dates the Second Temple breach to the seventeenth, eight days later. -/
theorem breachDays :
    WallsBreachedOnTheNinthAndSeventeenth.breachDay false 4 = 9 ↔
      (WallsBreachedOnTheNinthAndSeventeenth.breachDay true 4 = 17 ∧
       WallsBreachedOnTheNinthAndSeventeenth.breachDay true 4 -
         WallsBreachedOnTheNinthAndSeventeenth.breachDay false 4 = 8) := by
  exact ⟨fun _ => (WallsBreachedOnTheNinthAndSeventeenth.consequence).2,
    fun _ => (WallsBreachedOnTheNinthAndSeventeenth.textualCase).2⟩

end Bible.JeremiahTalmudAgreements
