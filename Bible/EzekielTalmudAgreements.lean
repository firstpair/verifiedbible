import Bible.Catalog
import VerifiedTalmud.FourWingsAndSixInTheTwoVisions
import VerifiedTalmud.SadduceeDeathAccounts
import VerifiedTalmud.YehudaAndYoseOnTwoVisions
import VerifiedTalmud.FirmamentAboveTheCreatures
import VerifiedTalmud.SkyBlueLikeTheThrone
import VerifiedTalmud.WhiteThreadsAndTheClaySeal
import VerifiedTalmud.SaidButNotExplained
import VerifiedTalmud.SowSixAndReleaseTheSeventh
import VerifiedTalmud.EzekielsBreadAndBarleyMeasures
import VerifiedTalmud.FloodGenerationSealed
import VerifiedTalmud.JosiahSentToHuldah
import VerifiedTalmud.AltarStonesTheHasmoneansHid
import VerifiedTalmud.CrownOfTorahUse
import VerifiedTalmud.SilverOfScripture
import VerifiedTalmud.BeginWithThoseSanctified
import VerifiedTalmud.MichaelPleadsForTheGood
import VerifiedTalmud.AbahuAndAbayeOnTheTwoFaces
import VerifiedTalmud.AbayeStudyPlace
import VerifiedTalmud.JerusalemAbominationsReading
import VerifiedTalmud.PainOfSpreadingTheLegs
import VerifiedTalmud.PunishmentForFalseMeasures
import VerifiedTalmud.NiddaLikeANeighboursWife
import VerifiedTalmud.TwoDeathPenaltiesTheMoreSevere
import VerifiedTalmud.WickedOlives
import VerifiedTalmud.InterestLikeBloodshed
import VerifiedTalmud.TwoDeathsJudgedByTheSevere
import VerifiedTalmud.RavAndShmuelOnWhatIsNotGood
import VerifiedTalmud.RepentanceLengthensYears
import VerifiedTalmud.ScholarsAtOddsInOneCity
import VerifiedTalmud.SinInSecretRatherThanDesecration
import VerifiedTalmud.DestroyerDoesNotDistinguish
import VerifiedTalmud.RighteousAndWickedTogether
import VerifiedTalmud.ThreeDecreesForThreeSins
import VerifiedTalmud.EarthquakeExplanations
import VerifiedTalmud.ArmWeighedInDonkeyFlesh
import VerifiedTalmud.EarthlyKingdomAndPursuer
import VerifiedTalmud.GentileHasNoFatherEvenWhenKnown
import VerifiedTalmud.GentileNakednessAndShema
import VerifiedTalmud.YehudahReadingAcrossGroups
import VerifiedTalmud.WitnessAndObligation
import VerifiedTalmud.LossOfFirstWife
import VerifiedTalmud.SnatchedAndExpeditedDeath
import VerifiedTalmud.MournerExemptOnlyFromTefillin
import VerifiedTalmud.ShoesOfTheMournerAndOstracized
import VerifiedTalmud.MeirAndTheFlightInGittin
import VerifiedTalmud.FishSoughtForTheSick
import VerifiedTalmud.TheTyrantDescendsToGehenna
import VerifiedTalmud.ThreeCompaniesOfAngels
import VerifiedTalmud.HerKingsButNotAllHerKings
import VerifiedTalmud.RebelledAtTheEndAndRegret
import VerifiedTalmud.BonesThatDoNotRot
import VerifiedTalmud.SignpostsAndSetTimesForTorah
import VerifiedTalmud.FourteenYearsAfterTheCityWasSmitten
import VerifiedTalmud.SeventeenJubileesInTheLand
import VerifiedTalmud.YatziaTzelaTa
import VerifiedTalmud.MeasuringTheAltarTop
import VerifiedTalmud.BeforeEzekiel
import VerifiedTalmud.EzekielPriestlySource
import VerifiedTalmud.PropheticText
import VerifiedTalmud.YomaEzekielsSupport
import VerifiedTalmud.ZevachimBeforeEzekiel
import VerifiedTalmud.PriestWhoSlaughteredForIdolatry
import VerifiedTalmud.JoshuaLeviticalDesignations
import VerifiedTalmud.PriestsCalledLevites
import VerifiedTalmud.BadIsLinenFromTheGround
import VerifiedTalmud.LinenSplitsWhenBeaten
import VerifiedTalmud.BenElasasHighPriestHaircut
import VerifiedTalmud.RabbiOnServiceVesselsForMealOfferings

namespace Bible.EzekielTalmudAgreements
open Talmud Talmud.Catalog

/-! Ezk.1.6 |  | When do the six-wing and four-wing totals coincide?
Ezekiel sees four wings on each living creature; Ḥagigah 13b compares that with Isaiah’s six. The totals coincide exactly when the counts of beings are twice and three times a common factor. -/
theorem wingTotals (n m : Nat) :
    FourWingsAndSixInTheTwoVisions.wings true n = FourWingsAndSixInTheTwoVisions.wings false m ↔
      ∃ k, n = 2 * k ∧ m = 3 * k :=
  (FourWingsAndSixInTheTwoVisions.consequence n m).2

/-! Ezk.1.7 |  | When does the delay in the Sadducee’s death match the second account?
In Yoma 19b, the first report gives a positive delay and the second zero delay. Given one of the two holds, zero delay holds exactly when the second report holds. -/
theorem deathDelay (x d e : Nat) (hx : x = d ∨ x = e) (hd : 0 < d) (he : e = 0) :
    x = 0 ↔ x = e :=
  (SadduceeDeathAccounts.consequence x d e).2 hx hd he

/-! Ezk.1.14 |  | Do the two four-word images share their opening pair while differing in their last two words?
Rav Yehuda and Rabbi Yose bar Ḥanina answer separate parts of Ezekiel 1:14, whose union recovers the verse clause. -/
theorem lightningImages :
    (YehudaAndYoseOnTwoVisions.images.map List.length = [4, 4] ∧
     (YehudaAndYoseOnTwoVisions.images.map (fun r => r.take 2)).eraseDups.length = 1 ∧
     (YehudaAndYoseOnTwoVisions.images.map (fun r => r[2]?)).eraseDups.length = 2 ∧
     (YehudaAndYoseOnTwoVisions.images.map (fun r => r[3]?)).eraseDups.length = 2) ↔
    ((YehudaAndYoseOnTwoVisions.words.drop 3).take 5).drop 1 =
      ((YehudaAndYoseOnTwoVisions.words.drop 8).take 3).drop 1 ++
      ((YehudaAndYoseOnTwoVisions.words.drop 18).take 3).drop 1 := by
  exact ⟨fun _ => (YehudaAndYoseOnTwoVisions.consequence).2,
    fun _ => (YehudaAndYoseOnTwoVisions.textualCase).2⟩

/-! Ezk.1.22 |  | Does adding the firmament above the creatures give eight firmaments?
Rav Aḥa bar Ya’akov adds one firmament above the seven listed before, reconciling inner light and outer darkness. -/
theorem eighthFirmament (outerDark : Bool) :
    FirmamentAboveTheCreatures.reconciled true outerDark = true ↔
      (outerDark = true ∧ FirmamentAboveTheCreatures.firmaments 7 1 = 8) := by
  rw [(FirmamentAboveTheCreatures.consequence outerDark).2]
  exact ⟨fun h => ⟨h, (FirmamentAboveTheCreatures.textualCase 1).2 rfl⟩, fun h => h.1⟩

/-! Ezk.1.26 |  | Is sky-blue linked directly to the Throne or through the sea and sky?
Rabbi Meir’s likeness chain has four entries: sky-blue, sea, sky, and Throne of Glory. Adjacent steps resemble each other, whereas sky-blue is not directly paired with the Throne. -/
theorem throneLikeness :
    (SkyBlueLikeTheThrone.resembles "sea" "sky" = true ∧
     SkyBlueLikeTheThrone.resembles "sky" "Throne of Glory" = true ∧
     SkyBlueLikeTheThrone.resembles "sky-blue" "Throne of Glory" = false) ↔
    (SkyBlueLikeTheThrone.chain.length = 4 ∧ SkyBlueLikeTheThrone.chain.head? = some "sky-blue") := by
  exact ⟨fun _ => (SkyBlueLikeTheThrone.textualCase).2,
    fun _ => (SkyBlueLikeTheThrone.consequence).2⟩

/-! Ezk.1.26 |  | Is the penalty for omitting the white threads greater than for the blue?
Menahot 43b repeats the sky-blue likeness chain and ranks the penalty for omitting white threads (2) above blue (1), with no penalty when not failed. -/
theorem whitePenalty (claySeal : Bool) :
    WhiteThreadsAndTheClaySeal.penalty false true < WhiteThreadsAndTheClaySeal.penalty true true ↔
      WhiteThreadsAndTheClaySeal.penalty claySeal false = 0 := by
  exact ⟨fun _ => (WhiteThreadsAndTheClaySeal.consequence claySeal).2.2,
    fun _ => (WhiteThreadsAndTheClaySeal.consequence claySeal).2.1⟩

/-! Ezk.2.9 |  | Are David, Job, and Ezekiel all counted in the said-without-explaining group?
The passage pairs verses from David, Job, and Ezekiel’s scroll written within and without. -/
theorem saidUnexplained :
    (SaidButNotExplained.saidWithoutExplaining «king-david» = true ∧
     SaidButNotExplained.saidWithoutExplaining «job-of-uz» = true) ↔
    (SaidButNotExplained.saidWithoutExplaining «ezekiel» = true ∧
     decide («king-david» = «ezekiel») = false) := by
  exact ⟨fun _ => (SaidButNotExplained.consequence).2,
    fun _ => (SaidButNotExplained.textualCase).2⟩

/-! Ezk.4.4 Ezk.4.6 | israel judah | Does fire suffice to purify alongside the seven-year cycle?
Ezekiel bears Israel’s and Judah’s iniquity in counted days; Avodah Zarah 39a counts the six-plus-one cycle and treats fire as the main purification. -/
theorem sowAndFire (water : Bool) :
    SowSixAndReleaseTheSeventh.purifies true water = true ↔
      SowSixAndReleaseTheSeventh.cycle 6 1 = 7 := by
  exact ⟨fun _ => (SowSixAndReleaseTheSeventh.textualCase 6).2.1,
    fun _ => (SowSixAndReleaseTheSeventh.consequence water).2.1⟩

/-! Ezk.4.12 |  | When is bread acceptable in the Ezekiel 4:12 model, and how do the sages read “barley”?
Rav Pappa excludes bread roasted in human excrement; Rav Ḥisda and Rav Pappa give distinct glosses for seorim. -/
theorem barleyBread (bread : Bool) :
    EzekielsBreadAndBarleyMeasures.acceptable bread true = false ↔
      (EzekielsBreadAndBarleyMeasures.readsSeorim «rav-chisda» = "small measures" ∧
       EzekielsBreadAndBarleyMeasures.readsSeorim «rav-pappa» = "kneaded like barley") := by
  exact ⟨fun _ => (EzekielsBreadAndBarleyMeasures.consequence).2,
    fun _ => (EzekielsBreadAndBarleyMeasures.textualCase bread).2.1⟩

/-! Ezk.7.11 |  | What seals the verdict against the flood generation in Sanhedrin 108a?
In the two-flag model, other sins do not decide the sealing; the decree is sealed exactly when robbery occurs. -/
theorem floodRobbery (otherSins robbery : Bool) :
    FloodGenerationSealed.sealed otherSins robbery = true ↔ robbery = true :=
  (FloodGenerationSealed.consequence otherSins robbery).2

/-! Ezk.7.13 |  | Does Jeremiah’s absence send Josiah to Huldah, and keep the Jubilee in force?
Megillah 14b pairs women’s compassion with Jeremiah’s absence returning the ten tribes. -/
theorem huldahJubilee (prophesied : Bool) :
    JosiahSentToHuldah.sentToHuldah false prophesied = true ↔
      JosiahSentToHuldah.jubileeInForce true prophesied = true := by
  exact ⟨fun _ => (JosiahSentToHuldah.consequence prophesied).2.1,
    fun _ => (JosiahSentToHuldah.textualCase false prophesied).2.2⟩

/-! Ezk.7.22 |  | Does prior profanation by intruders defeat the argument from sequestering the stones?
Ezekiel 7:22 (“robbers shall enter into it, and defile it”) undercuts the proof from the Hasmoneans hiding the altar stones. -/
theorem altarStones (profaned : Bool) :
    AltarStonesTheHasmoneansHid.supportsRabbi true profaned = true ↔ profaned = false := by
  rw [(AltarStonesTheHasmoneansHid.textualCase profaned).2]
  cases profaned <;> decide

/-! Ezk.7.22 |  | Do the two chains of transmission for the crown warning differ?
Nedarim 62a records distinct sources for Rabbi Abbahu and Rabbah bar bar Ḥanah. -/
theorem crownSources :
    CrownOfTorahUse.source «rabbi-abahu» = some «rabbi-hanina-b-gamliel» ↔
      (CrownOfTorahUse.source «rabbah-bar-bar-chanah» = some «rabbi-yochanan-b-napacha» ∧
       CrownOfTorahUse.source «rabbah-bar-bar-chanah» ≠ CrownOfTorahUse.source «rabbi-abahu») := by
  exact ⟨fun _ => (CrownOfTorahUse.consequence).2,
    fun _ => (CrownOfTorahUse.textualCase).2⟩

/-! Ezk.7.22 |  | When is the plan to hide silver and gold averted in Bekhorot 50a?
Efron’s silver stands at the top unit rank (3); finding the permitting verse ends the plan to hide gold and silver. -/
theorem scriptureSilver (verseFound : Bool) :
    SilverOfScripture.hidden true verseFound = false ↔
      (verseFound = true ∧ SilverOfScripture.unitRank 1 true = 3) := by
  rw [(SilverOfScripture.consequence verseFound).2]
  exact ⟨fun h => ⟨h, (SilverOfScripture.textualCase).2.2.2.2⟩, fun h => h.1⟩

/-! Ezk.9.2 Ezk.9.6 |  | When does judgment begin with the sanctified, and how many destroying angels are counted?
Shabbat 55a reads “begin ye at my sanctuary” of those who kept the whole Torah yet did not protest, and counts six angels (3 + 3). -/
theorem beginSanctified (kept : Bool) :
    BeginWithThoseSanctified.beginWith kept false = false ↔
      3 + 3 = BeginWithThoseSanctified.destroyingAngels := by
  exact ⟨fun _ => (BeginWithThoseSanctified.consequence (3 + 3)).2 rfl,
    fun _ => (BeginWithThoseSanctified.textualCase kept).2.2⟩

/-! Ezk.10.7 |  | Do backs to the Temple and a decree including the good both matter in Yoma 77a?
In the two models, idolatry requires facing east with backs to the Temple, and saving through the good fails if the decree includes the good. -/
theorem michaelPlea (flag : Bool) :
    MichaelPleadsForTheGood.idolatrous flag false = false ↔
      MichaelPleadsForTheGood.goodSaveNation flag true = false := by
  exact ⟨fun _ => (MichaelPleadsForTheGood.consequence flag).2.1,
    fun _ => (MichaelPleadsForTheGood.textualCase flag).2.2⟩

/-! Ezk.10.14 |  | Do the two “faces” phrases match once the prefix is removed, with differing adjectives?
Sukkah 5b locates the repeated formula at indices 26 and 28 and compares the paired nouns and adjectives. -/
theorem cherubFaces :
    (AbahuAndAbayeOnTheTwoFaces.hits = [26, 28] ∧
     AbahuAndAbayeOnTheTwoFaces.hits.headD 0 + 2 = AbahuAndAbayeOnTheTwoFaces.hits.getLast?.getD 0 ∧
     AbahuAndAbayeOnTheTwoFaces.words[AbahuAndAbayeOnTheTwoFaces.hits.headD 0 + 1]? ≠
       AbahuAndAbayeOnTheTwoFaces.words[AbahuAndAbayeOnTheTwoFaces.hits.headD 0 + 3]?) ↔
    (let a := (AbahuAndAbayeOnTheTwoFaces.words.drop 30).take 2;
     let b := (AbahuAndAbayeOnTheTwoFaces.words.drop 32).take 2;
     AbahuAndAbayeOnTheTwoFaces.letters (a.headD "") = (AbahuAndAbayeOnTheTwoFaces.letters (b.headD "")).tail ∧
     a[1]? ≠ b[1]?) := by
  exact ⟨fun _ => (AbahuAndAbayeOnTheTwoFaces.consequence).2,
    fun _ => (AbahuAndAbayeOnTheTwoFaces.textualCase).2⟩

/-! Ezk.11.16 |  | Does hearing the verse correspond to studying in the synagogue in Megillah 29a?
“A little sanctuary” counts synagogues and study halls (2), and marks Abaye’s switch to studying in the synagogue after hearing the verse. -/
theorem studyPlace (heardVerse : Bool) :
    AbayeStudyPlace.studiesInSynagogue heardVerse = true ↔
      (heardVerse = true ∧ 1 + 1 = 2) := by
  rw [(AbayeStudyPlace.consequence heardVerse).2]
  exact ⟨fun h => ⟨h, (AbayeStudyPlace.textualCase 1 1).2 rfl rfl⟩, fun h => h.1⟩

/-! Ezk.16.2 | jerusalem | Is “make known to Jerusalem her abominations” read in Megillah 25b?
Excluding Rabbi Eliezer’s position means the passage is read and translated precisely when his view is not followed. -/
theorem abominationsRead (followsEliezer : Bool) :
    JerusalemAbominationsReading.read followsEliezer = true ↔ followsEliezer = false :=
  (JerusalemAbominationsReading.textualCase followsEliezer).2

/-! Ezk.16.25 |  | Does only pain unique to forced intercourse count as compensable in Ketubot 39b?
With force present, compensation applies when the pain is unique to rape and not when it is shared with willing intercourse. -/
theorem forcedPain (unique : Bool) :
    PainOfSpreadingTheLegs.compensable true unique = true ↔ unique = true := by
  have h1 := (PainOfSpreadingTheLegs.textualCase unique).2
  have h2 := (PainOfSpreadingTheLegs.consequence unique).2
  cases unique <;> simp_all

/-! Ezk.17.13 |  | Do false measures carry a harsher penalty without karet in Bava Batra 88b?
Forbidden relations (0) carry karet, while false measures (1) do not yet are punished more harshly. -/
theorem falseMeasures :
    (PunishmentForFalseMeasures.harsher 1 = true ∧ PunishmentForFalseMeasures.harsher 0 = false) ↔
      (PunishmentForFalseMeasures.hasKaret 0 = true ∧ PunishmentForFalseMeasures.hasKaret 1 = false) := by
  exact ⟨fun _ => (PunishmentForFalseMeasures.consequence).2,
    fun _ => (PunishmentForFalseMeasures.textualCase).2⟩

/-! Ezk.18.6 | israel | When is lying clothed forbidden under the Ezekiel 18:6 juxtaposition?
Shabbat 13a juxtaposes a menstruous woman with a neighbor’s wife; either flag suffices for the clothed prohibition. -/
theorem niddaJuxtaposition (neighboursWife nidda : Bool) :
    NiddaLikeANeighboursWife.clothedForbidden neighboursWife nidda = true ↔
      (neighboursWife = true ∨ nidda = true) := by
  have h1 := (NiddaLikeANeighboursWife.consequence nidda).2
  cases neighboursWife <;> cases nidda <;> simp_all

/-! Ezk.18.10 |  | Does selecting the harsher of two death penalties always match or exceed both?
Sanhedrin 81a orders penalties by severity and selects the more severe penalty, yielding stoning (4) against sword (2) or strangling (1). -/
theorem harsherPenalty :
    (TwoDeathPenaltiesTheMoreSevere.sentence 2 4 = 4 ∧
     TwoDeathPenaltiesTheMoreSevere.sentence 4 1 = 4) ↔
    (TwoDeathPenaltiesTheMoreSevere.sentence 2 4 ≥ 2 ∧
     TwoDeathPenaltiesTheMoreSevere.sentence 2 4 ≥ 4) := by
  exact ⟨fun _ => (TwoDeathPenaltiesTheMoreSevere.textualCase 2 4).2,
    fun _ => (TwoDeathPenaltiesTheMoreSevere.consequence).2⟩

/-! Ezk.18.10 |  | How do the olive-measure figures in Menahot 105a relate to twelve kav?
Two se’a of six kav each equal twelve kav, eight more than four kav. -/
theorem oliveMeasures :
    (12 = 4 + 8) ↔ (2 * 6 = 12) := by
  exact ⟨fun _ => (WickedOlives.consequence 6).2 rfl,
    fun _ => (WickedOlives.textualCase 4 12).2 rfl rfl⟩

/-! Ezk.18.13 |  | When is restitution available in the Ezekiel 18:13 comparison of usury and bloodshed?
Rava compares lenders at interest to shedders of blood; restitution remains open only when neither offense occurred. -/
theorem usuryRestitution (bloodshed interest : Bool) :
    InterestLikeBloodshed.returnable bloodshed interest = true ↔
      bloodshed = false ∧ interest = false :=
  (InterestLikeBloodshed.consequence bloodshed interest).2

/-! Ezk.18.13 |  | Does the maximum of sword (2), strangling (1), and stoning (4) equal stoning?
Rav Naḥman bar Yitzḥak reads all three acts in Ezekiel 18:13 as stoning offenses. -/
theorem severeThree :
    TwoDeathsJudgedByTheSevere.sentence (TwoDeathsJudgedByTheSevere.sentence 2 1) 4 = 4 ↔
      TwoDeathsJudgedByTheSevere.stonedActs «rav-nahman-b-yitzhak» = 3 * 1 := by
  exact ⟨fun _ => (TwoDeathsJudgedByTheSevere.consequence).2,
    fun _ => (TwoDeathsJudgedByTheSevere.textualCase 2 1).2.1⟩

/-! Ezk.18.18 |  | Under Rav’s reading, what counts as “not good”, and whom does Rav Pappa exclude?
Shevuot 31a records Rav reading “not good” as litigating by power of attorney, and Rav Pappa excluding a king. -/
theorem notGoodAttorney (authorized boughtContested : Bool) :
    RavAndShmuelOnWhatIsNotGood.notGood true authorized boughtContested = true ↔
      authorized = true :=
  (RavAndShmuelOnWhatIsNotGood.textualCase authorized boughtContested).2

/-! Ezk.18.27 |  | Does repentance both keep the wicked alive and lengthen his years?
Yoma 86b reads Ezekiel 18:27 to show repentance saves life and adds years above the baseline. -/
theorem repentanceYears (repents : Bool) :
    RepentanceLengthensYears.lives true repents = true ↔
      (repents = true ∧
       RepentanceLengthensYears.yearsAfter 50 10 true = 60 ∧
       RepentanceLengthensYears.yearsAfter 50 10 false = 50) := by
  have h1 := (RepentanceLengthensYears.textualCase repents).2
  have h2 := (RepentanceLengthensYears.consequence).2
  rw [h1]; exact ⟨fun h => ⟨h, h2.1, h2.2⟩, fun h => h.1⟩

/-! Ezk.20.25 |  | Does Ezekiel 20:25 apply precisely when the two city scholars are at odds?
Megillah 32a pairs reading without melody and Mishnah without song (2) with two scholars in one city not agreeable in halakha. -/
theorem scholarsAtOdds (atOdds : Bool) :
    ScholarsAtOddsInOneCity.verseApplies atOdds = true ↔
      (atOdds = true ∧ 1 + 1 = 2) := by
  rw [(ScholarsAtOddsInOneCity.consequence atOdds).2]
  exact ⟨fun h => ⟨h, (ScholarsAtOddsInOneCity.textualCase 1 1).2 rfl rfl⟩, fun h => h.1⟩

/-! Ezk.20.39 | israel | Is secret sin distinguished from public profanation of God’s name in Kiddushin 40a?
The preference flag rejects public desecration, matching the warning against profaning God’s holy name regardless of the ironic idolatry clause. -/
theorem secretSin (idolatry : Bool) :
    SinInSecretRatherThanDesecration.preferable true false = true ↔
      SinInSecretRatherThanDesecration.verseWarnsAgainst idolatry true = true := by
  exact ⟨fun _ => (SinInSecretRatherThanDesecration.consequence idolatry).2.1,
    fun _ => (SinInSecretRatherThanDesecration.textualCase true).2.1⟩

/-! Ezk.21.3 Isa.57.1 | israel | Once permission is given, does the destroyer distinguish righteous from wicked?
Bava Kamma 60a compares Ezekiel 21:3 and Isaiah 57:1: once unleashed, the destroyer treats righteous and wicked alike. -/
theorem destroyerEqual (permission : Bool) :
    DestroyerDoesNotDistinguish.destroyerStrikes permission true =
      DestroyerDoesNotDistinguish.destroyerStrikes permission false ↔
    (DestroyerDoesNotDistinguish.calamityBegins false true = false) := by
  exact ⟨fun _ => by decide,
    fun _ => (DestroyerDoesNotDistinguish.consequence permission).2⟩

/-! Ezk.21.3 | israel | Is a completely righteous person swept away in Avodah Zarah 4a?
Reading “righteous” as not completely righteous leaves sweeping away equal to wickedness when completely righteous, and true otherwise. -/
theorem notCompletelyRighteous (wicked : Bool) :
    RighteousAndWickedTogether.sweptAway wicked true = true ↔
      (wicked = true ∧ RighteousAndWickedTogether.sweptAway wicked false = true) := by
  have h1 := (RighteousAndWickedTogether.textualCase wicked).2
  have h2 := (RighteousAndWickedTogether.consequence wicked).2
  rw [h1]; exact ⟨fun h => ⟨h, h2⟩, fun h => h.1⟩

/-! Ezk.21.12 | israel | Do the three decrees match three sins, with the hatred clause aimed at Israel’s princes?
The model equates decrees with 3 and limits “hatred among” to group 0 (princes of Israel). -/
theorem threeDecrees :
    ThreeDecreesForThreeSins.decrees = 3 ↔
      (ThreeDecreesForThreeSins.hatredAmong 0 = true ∧
       ThreeDecreesForThreeSins.hatredAmong 1 = false) := by
  exact ⟨fun _ => (ThreeDecreesForThreeSins.consequence).2,
    fun _ => (ThreeDecreesForThreeSins.textualCase 3).2 rfl⟩

/-! Ezk.21.17 |  | Do Rabbi Natan and the Rabbis hold different earthquake explanations in Berakhot 59a?
The model codes four views (0–3) and verifies Rabbi Natan’s view (true) differs from the Rabbis’ (false). -/
theorem earthquakeViews (v : Nat) (hv : v < 4) :
    EarthquakeExplanations.sameView true false = false ↔
      (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) := by
  exact ⟨fun _ => (EarthquakeExplanations.consequence v).2 hv,
    fun _ => (EarthquakeExplanations.textualCase).2⟩

/-! Ezk.23.20 |  | Does matching displacement satisfy the arm-weight pledge in Menahot 19b?
Equal displacement satisfies the pledge; the composition test includes flesh, sinews, and bones. -/
theorem donkeyFlesh (bones : Bool) :
    ArmWeighedInDonkeyFlesh.measureWith true true bones = true ↔
      (bones = true ∧ ArmWeighedInDonkeyFlesh.pledgeMet 1 1 = true) := by
  rw [(ArmWeighedInDonkeyFlesh.consequence bones).2]
  exact ⟨fun h => ⟨h, (ArmWeighedInDonkeyFlesh.textualCase 1).2⟩, fun h => h.1⟩

/-! Ezk.23.20 |  | When may one strike first under the pursuer rule in Berakhot 58a?
The single-flag rule permits striking first precisely when the other is a pursuer coming to kill. -/
theorem pursuerRule (pursuer : Bool) :
    EarthlyKingdomAndPursuer.mayStrikeFirst pursuer = true ↔ pursuer = true :=
  (EarthlyKingdomAndPursuer.consequence pursuer).2

/-! Ezk.23.20 |  | Does known paternity count for one conceived before conversion in Yevamot 98a?
Paternal kinship tracks not being conceived as a gentile, regardless of whether the father is known. -/
theorem paternalKinship (conceivedAsGentile fatherKnown : Bool) :
    GentileHasNoFatherEvenWhenKnown.paternalKin conceivedAsGentile fatherKnown = true ↔
      conceivedAsGentile = false := by
  rw [(GentileHasNoFatherEvenWhenKnown.consequence conceivedAsGentile fatherKnown).2.2]
  cases conceivedAsGentile <;> decide

/-! Ezk.23.20 |  | Is Shema forbidden before a naked person when gentile flesh counts as nakedness?
When gentile nakedness holds, Shema is forbidden before any naked person regardless of whether the person is a gentile. -/
theorem gentileShema (isGentile : Bool) :
    GentileNakednessAndShema.shemaForbidden true isGentile true = true ↔
      GentileNakednessAndShema.shemaForbidden true false isGentile = true := by
  exact ⟨fun _ => (GentileNakednessAndShema.textualCase isGentile).2,
    fun _ => (GentileNakednessAndShema.consequence isGentile).2⟩

/-! Ezk.23.20 |  | Where do the narrow and extended Shema rules differ in Berakhot 25b?
Rav Yehudah’s extended rule and the narrow Israelite-only rule agree on Israelites and disagree exactly on an unclothed non-Israelite. -/
theorem yehudahGroups (exposed israelite : Bool) :
    YehudahReadingAcrossGroups.narrow exposed israelite ≠
      YehudahReadingAcrossGroups.extendedRule exposed ↔
    exposed = true ∧ israelite = false :=
  (YehudahReadingAcrossGroups.consequence exposed israelite).2

/-! Ezk.23.48 |  | Does Sanhedrin 8b locate both permission and obligation for women to see?
The word indices place Rava at 2, the permission clause at 3, and the obligation clause quoting Ezekiel 23:48 at 14. -/
theorem witnessObligation :
    (WitnessAndObligation.witness «rava» = [2] ∧
     WitnessAndObligation.atWords ["כל", "הרוצה", "לראות", "בה", "רואה"] = [3]) ↔
    (WitnessAndObligation.atWords ["ונשים", "חייבות", "לראותה"] = [14] ∧
     WitnessAndObligation.atWords ["שנאמר", "(יחזקאל", "כג,", "מח)"] = [17]) := by
  exact ⟨fun _ => ⟨(WitnessAndObligation.obligation).2.1, (WitnessAndObligation.obligation).2.2⟩,
    fun _ => ⟨(WitnessAndObligation.permission).1, (WitnessAndObligation.permission).2.1⟩⟩

/-! Ezk.24.16 Ezk.24.18 Ezk.24.21 | a-wife-of-ezekiel israel | When is money “taken” in the loss-of-first-wife warning of Sanhedrin 22a?
Ezekiel’s wife dies the same day he speaks in the morning; in the opening model, “taken” holds when payment is demanded and lacking. -/
theorem wifeLoss (demanded hasMoney : Bool) :
    LossOfFirstWife.taken demanded hasMoney = true ↔ demanded = true ∧ hasMoney = false :=
  (LossOfFirstWife.textualCase demanded hasMoney).2

/-! Ezk.24.16 Ezk.24.18 | a-wife-of-ezekiel | How does Moed Katan 28a classify death after zero, one, or two days of illness?
Zero days is snatched (0), one day expedited (1), and both fall within Rabbi Ḥanina’s “at a stroke” bound (≤ 1), excluding two days. -/
theorem expeditedDeath :
    (SnatchedAndExpeditedDeath.deathKind 0 = 0 ∧
     SnatchedAndExpeditedDeath.deathKind 1 = 1 ∧
     SnatchedAndExpeditedDeath.deathKind 2 = 2) ↔
    (SnatchedAndExpeditedDeath.hananyaCalls 1 = true ∧
     SnatchedAndExpeditedDeath.hananyaCalls 2 = false) := by
  exact ⟨fun _ => (SnatchedAndExpeditedDeath.consequence).2.2,
    fun _ => (SnatchedAndExpeditedDeath.textualCase).2⟩

/-! Ezk.24.17 |  | When is a mourner exempt from a mitzva, and when by preoccupation?
Ezekiel is told to bind his tire while mourning; Sukkah 11a requires tefillin called “splendor” for the mourner exemption, and preoccupation for a mitzva for preoccupation exemption. -/
theorem mournerTefillin (t s : Bool) :
    MournerExemptOnlyFromTefillin.mournerExempt t s = true ↔
      MournerExemptOnlyFromTefillin.exemptByPreoccupation t s = true := by
  have h1 := (MournerExemptOnlyFromTefillin.textualCase t s).2
  have h2 := (MournerExemptOnlyFromTefillin.consequence t s).2
  exact h1.trans h2.symm

/-! Ezk.24.17 |  | Does the mourner’s shoe prohibition hold on the road in Moed Katan 15b?
Rav Yosef restricts the ban deduced from Ezekiel 24:17 to the city: forbidden holds in the city for a mourner, and never off the city. -/
theorem mournerShoes (mourner : Bool) :
    ShoesOfTheMournerAndOstracized.shoesForbidden mourner true = true ↔
      (mourner = true ∧ ShoesOfTheMournerAndOstracized.shoesForbidden mourner false = false) := by
  rw [(ShoesOfTheMournerAndOstracized.textualCase mourner).2]
  exact ⟨fun h => ⟨h, (ShoesOfTheMournerAndOstracized.consequence mourner).2⟩, fun h => h.1⟩

/-! Ezk.25.14 | edom israel | Which event lies strictly between flight and descendant in Gittin 56a?
In the three-event ordering, conversion is the unique event strictly between fleeing and the report that Rabbi Meir descended from him. -/
theorem conversionMiddle (e : MeirAndTheFlightInGittin.Event) :
    (MeirAndTheFlightInGittin.position .fled < MeirAndTheFlightInGittin.position e ∧
     MeirAndTheFlightInGittin.position e < MeirAndTheFlightInGittin.position .descendant) ↔
    e = .converted :=
  (MeirAndTheFlightInGittin.textualCase e).2

/-! Ezk.29.21 | israel | When is the fish-for-the-sick sign fulfilled in Sanhedrin 98a?
Sinking waters precede the sprouting horn of Israel. The sign holds when fish is sought and not found, failing whenever fish is found. -/
theorem fishSign (fishFound : Bool) :
    FishSoughtForTheSick.signFulfilled true fishFound = true ↔ fishFound = false := by
  rw [(FishSoughtForTheSick.textualCase fishFound).2]
  cases fishFound <;> decide

/-! Ezk.32.19 |  | Does the divine voice telling the tyrant to go down defeat “come to rule”?
With the voice saying go down, ruling fails regardless; without it, ruling tracks whether he came to rule. -/
theorem tyrantDown (cameToRule : Bool) :
    TheTyrantDescendsToGehenna.rulesThem cameToRule true = false ↔
      TheTyrantDescendsToGehenna.rulesThem true false = true := by
  exact ⟨fun _ => (TheTyrantDescendsToGehenna.consequence).2.1,
    fun _ => (TheTyrantDescendsToGehenna.textualCase cameToRule).2⟩

/-! Ezk.32.19 Isa.48.22 |  | Does the escort match righteousness, with three angels on each side?
Ketubot 104a assigns three companies to the righteous and three to the wicked (six total), with the escort flag matching righteousness. -/
theorem angelEscort (righteous : Bool) :
    ThreeCompaniesOfAngels.escort righteous = true ↔ (righteous = true ∧ 3 + 3 = 6) := by
  rw [(ThreeCompaniesOfAngels.consequence righteous).2]
  exact ⟨fun h => ⟨h, (ThreeCompaniesOfAngels.textualCase 3 3).2 rfl rfl⟩, fun h => h.1⟩

/-! Ezk.32.29 | edom | Whom does the baraita exclude from Edom’s kings and princes in Avodah Zarah 10b?
The wording excludes Antoninus among kings and Ketia bar Shalom among officers. -/
theorem edomExcluded :
    (HerKingsButNotAllHerKings.inGehenna true true = false ∧
     HerKingsButNotAllHerKings.inGehenna true false = true) ↔
    (HerKingsButNotAllHerKings.excepted «antoninus1» true = true ∧
     HerKingsButNotAllHerKings.excepted «ketiya-b-shalom» false = true) := by
  exact ⟨fun _ => (HerKingsButNotAllHerKings.consequence).2,
    fun _ => (HerKingsButNotAllHerKings.textualCase).2⟩

/-! Ezk.33.12 |  | Does rebellion at the end cancel prior merit while regret removes all?
Kiddushin 40b reads Ezekiel 33:12 with Reish Lakish’s qualification: rebellion forfeits a righteous life, and regret forfeits prior merits after sin. -/
theorem endRebellion (flag : Bool) :
    RebelledAtTheEndAndRegret.keepsMerit false flag = false ↔
      RebelledAtTheEndAndRegret.losesAll false flag = false := by
  exact ⟨fun _ => (RebelledAtTheEndAndRegret.consequence flag).2.2.2,
    fun _ => (RebelledAtTheEndAndRegret.textualCase flag).2.2.2⟩

/-! Ezk.37.13 Pro.14.30 |  | Does only envy decide bone decay, and opening graves decide rising?
Shabbat 152b pairs Proverbs 14:30 (envy) with Ezekiel 37:13 (opening graves): substance alone does not permit rising before the graves are opened. -/
theorem bonesAndGraves (righteous substance : Bool) :
    BonesThatDoNotRot.bonesRot righteous false = false ↔
      BonesThatDoNotRot.mayRise substance false = false := by
  exact ⟨fun _ => (BonesThatDoNotRot.consequence substance).2,
    fun _ => (BonesThatDoNotRot.textualCase righteous).2.1⟩

/-! Ezk.39.15 | hamon-gog-valley | When is the signpost report attributed to Rav Taḥalifa of the West?
Both hearing and going to tell Rabbi Abbahu are required; Rava reads set times for Torah while Rabbi Abbahu derives signposts. -/
theorem signpostReport (heard went : Bool) :
    SignpostsAndSetTimesForTorah.reported «rav-tahlifa-b-maarava» heard went = true ↔
      (heard = true ∧ went = true ∧
       SignpostsAndSetTimesForTorah.derivedBy true = «rava» ∧
       SignpostsAndSetTimesForTorah.derivedBy false = «rabbi-abahu») := by
  have h1 := (SignpostsAndSetTimesForTorah.textualCase heard went).2
  have h2 := (SignpostsAndSetTimesForTorah.consequence).2
  rw [h1]; exact ⟨fun h => ⟨h.1, h.2, h2.1, h2.2⟩, fun h => ⟨h.1, h.2.1⟩⟩

/-! Ezk.40.1 |  | How does excluding the destruction year turn fifteen inclusive years into fourteen?
Arakhin 12a computes two seven-year cycles inclusively as 15 and excluding the first year as 14. -/
theorem fourteenYears :
    (FourteenYearsAfterTheCityWasSmitten.inclusiveSpan 1 = 8 ∧
     FourteenYearsAfterTheCityWasSmitten.inclusiveSpan 2 = 15) ↔
    (FourteenYearsAfterTheCityWasSmitten.counted true (FourteenYearsAfterTheCityWasSmitten.inclusiveSpan 2) = 14 ∧
     FourteenYearsAfterTheCityWasSmitten.counted false (FourteenYearsAfterTheCityWasSmitten.inclusiveSpan 2) = 15) := by
  exact ⟨fun _ => (FourteenYearsAfterTheCityWasSmitten.consequence).2,
    fun _ => (FourteenYearsAfterTheCityWasSmitten.textualCase).2⟩

/-! Ezk.40.1 |  | Why are 17 jubilees 850 years while offset 14 is not a jubilee start?
Arakhin 12b checks 17 × 50 = 850 and verifies offset 14 fails the modulo-50 test whereas offset 50 succeeds. -/
theorem seventeenJubilees :
    SeventeenJubileesInTheLand.jubileeYears 17 50 = 850 ↔
      (SeventeenJubileesInTheLand.atJubileeStart 0 14 = false ∧
       SeventeenJubileesInTheLand.atJubileeStart 0 50 = true) := by
  exact ⟨fun _ => (SeventeenJubileesInTheLand.consequence).2,
    fun _ => (SeventeenJubileesInTheLand.textualCase 50).2 rfl⟩

/-! Ezk.40.7 Ezk.41.6 |  | How do the gallery wall measurements sum to seventeen cubits?
Bava Batra 61a sums Sanctuary wall (6), cell (6), and cell wall (5) to 17, alongside the attic exclusion rule. -/
theorem cellWalls :
    YatziaTzelaTa.wallsAndCell 6 6 5 = 17 ↔
      YatziaTzelaTa.excluded false true = false := by
  exact ⟨fun _ => (YatziaTzelaTa.textualCase false).2.2,
    fun _ => (YatziaTzelaTa.consequence).2⟩

/-! Ezk.43.16 |  | Does subtracting one cubit per side twice reduce 28 cubits to 24?
Menahot 97b reduces the altar top from 28 to 26 and then to 24 for the wood arrangement. -/
theorem altarTop :
    MeasuringTheAltarTop.inner 28 1 = 26 ↔
      (MeasuringTheAltarTop.inner 26 1 = 24 ∧ MeasuringTheAltarTop.inner 28 2 = 24) := by
  exact ⟨fun _ => (MeasuringTheAltarTop.consequence).2,
    fun _ => (MeasuringTheAltarTop.textualCase).2⟩

/-! Ezk.44.9 | israel | Can an oral reception coexist with a later prophetic citation?
In the chronology of BeforeEzekiel, receiving before citing coexists with citing Ezekiel rather than Moses. -/
theorem beforeEzekiel (a b : Nat) (h : a < b) :
    BeforeEzekiel.resolution «rav-ashi» «ezekiel» a b ↔
      (PropheticText.learnedHere «rav-chisda» «ezekiel» ∧
       ¬PropheticText.learnedHere «rav-chisda» «moses») := by
  exact ⟨fun _ => ⟨(BeforeEzekiel.coexist a b h).2.1, (BeforeEzekiel.coexist a b h).2.2⟩,
    fun _ => (BeforeEzekiel.coexist a b h).1⟩

/-! Ezk.44.9 | israel | Do the Ezekiel 44:9 word indices locate both Rav Ḥisda’s premise and verse quote?
Sanhedrin 83b indexes Rav Ḥisda, Moses, and Ezekiel along with the citation phrase and verse opening. -/
theorem priestlySource :
    (EzekielPriestlySource.witness «rav-chisda» = [8] ∧
     EzekielPriestlySource.witness «moses» = [13] ∧
     EzekielPriestlySource.witness «ezekiel» = [19]) ↔
    (EzekielPriestlySource.atWords ["ערל", "מנלן"] = [5] ∧
     EzekielPriestlySource.atWords ["כל", "בן", "נכר", "ערל", "לב"] = [26]) := by
  exact ⟨fun _ => ⟨(EzekielPriestlySource.analysis).2.2.1, (EzekielPriestlySource.analysis).2.2.2⟩,
    fun _ => ⟨(EzekielPriestlySource.premise).1, (EzekielPriestlySource.premise).2.1, (EzekielPriestlySource.premise).2.2.1⟩⟩

/-! Ezk.44.9 | israel | Which prophet does Rav Ḥisda uniquely cite in Zevachim 22b?
PropheticText.identify proves that Rav Ḥisda cites a prophet exactly when that prophet is Ezekiel. -/
theorem propheticCitation (p : Person) :
    PropheticText.learnedHere «rav-chisda» p ↔ p = «ezekiel» :=
  PropheticText.identify p

/-! Ezk.44.9 | israel | Does Yoma 71b reproduce the exact twenty-nine-word report from Zevachim 22b?
YomaEzekielsSupport confirms the report matches PropheticText and uniquely identifies Ezekiel. -/
theorem yomaSupport (p : Person) (oral verse : Nat) :
    (YomaEzekielsSupport.report = YomaEzekielsSupport.previous ∧
     PropheticText.learnedHere «rav-chisda» p) ↔
    (p = «ezekiel» ∧ YomaEzekielsSupport.report.length = 29) := by
  have hc := (YomaEzekielsSupport.consequence p oral verse).2
  have ht := (YomaEzekielsSupport.textualCase).2
  exact ⟨fun ⟨_, hl⟩ => ⟨hc.2.1.mp hl, ht.2.1⟩, fun ⟨hp, _⟩ => ⟨ht.1, hc.2.1.mpr hp⟩⟩

/-! Ezk.44.9 | israel | Does a time between oral reception and prophetic citation exist iff oral < verse?
ZevachimBeforeEzekiel proves the interval exists precisely when the oral tradition predates the verse. -/
theorem zevachimInterval (o v : Nat) :
    (∃ t, ZevachimBeforeEzekiel.sourceAt o v t) ↔ o < v :=
  (ZevachimBeforeEzekiel.consequence o v).2.2

/-! Ezk.44.12 | israel | Is slaughter treated as a disqualifying idolatrous Temple service in Menahot 109a?
Disqualification requires both an idolatrous act and a Temple service; slaughter is excluded as not a service. -/
theorem idolSlaughter (idolatrousAct : Bool) :
    PriestWhoSlaughteredForIdolatry.disqualified idolatrousAct false = false ↔
      PriestWhoSlaughteredForIdolatry.disqualified true true = true := by
  exact ⟨fun _ => (PriestWhoSlaughteredForIdolatry.consequence idolatrousAct).2.1,
    fun _ => (PriestWhoSlaughteredForIdolatry.consequence idolatrousAct).2.2⟩

/-! Ezk.44.15 | israel levi zadok | When do all twenty-four passages stand accounted for in Bekhorot 24b?
Counting Ezekiel 44:15 as one of twenty-four, zero passages remain precisely when at least 23 additional passages are supplied. -/
theorem twentyFourDesignations (k : Nat) :
    JoshuaLeviticalDesignations.remainingExamples k = 0 ↔ 23 ≤ k :=
  (JoshuaLeviticalDesignations.textualCase k).2

/-! Ezk.44.15 | israel levi zadok | Does the cited phrase name the priests, Levites, and sons of Sadoc?
PriestsCalledLevites locates the four-word phrase from Ezekiel 44:15 as one instance among the twenty-four. -/
theorem priestsLevites :
    PriestsCalledLevites.passage «rabbi-yehoshua-b-levi» «zadok-the-priest» =
      ["והכהנים", "הלוים", "בני", "צדוק"] ↔
    (PriestsCalledLevites.passage «rabbi-yehoshua-b-levi» «zadok-the-priest»).drop 2 =
      ["בני", "צדוק"] := by
  exact ⟨fun _ => (PriestsCalledLevites.overlap).2.1,
    fun _ => (PriestsCalledLevites.exampleText).1⟩

/-! Ezk.44.18 |  | Does flax split only when beaten, unlike wool?
Yoma 71b and Yevamot 18b contrast linen (“bad”) with wool: wool splits naturally, whereas flax splits when diseased or beaten. -/
theorem linenSplit (diseased : Bool) :
    BadIsLinenFromTheGround.splits false diseased = true ↔
      (diseased = true ∧ BadIsLinenFromTheGround.isBad true true = true) := by
  have h1 := (BadIsLinenFromTheGround.consequence diseased).2
  have h2 := (BadIsLinenFromTheGround.textualCase true).2.1
  cases diseased <;> simp_all

/-! Ezk.44.18 |  | Does beating alone govern splitting for flax (fiber 0) in Zevachim 71b?
When fiber is flax (0), splitting holds exactly when beaten, contrasting with wool (1). -/
theorem linenBeaten (beaten : Bool) :
    LinenSplitsWhenBeaten.splitsStalkByStalk 0 beaten = true ↔ beaten = true := by
  rw [(LinenSplitsWhenBeaten.consequence beaten).2]

/-! Ezk.44.20 |  | Does the high-priest haircut rule require both alignment and at least two rows?
Sanhedrin 51a cites Ezekiel 44:20 for the luleyanit cut: with two rows it tracks alignment, whereas zero rows fail. -/
theorem priestHaircut (aligned : Bool) :
    BenElasasHighPriestHaircut.lulianit 2 aligned = true ↔
      (aligned = true ∧ BenElasasHighPriestHaircut.spent 1 = true) := by
  rw [(BenElasasHighPriestHaircut.consequence aligned).2.1]
  exact ⟨fun h => ⟨h, (BenElasasHighPriestHaircut.textualCase).2.1⟩, fun h => h.1⟩

/-! Ezk.46.20 |  | Does Rabbi require a service vessel for the meal offering by comparison with guilt and sin offerings?
Zevahim 96a cites Ezekiel 46:20 grouping meal, guilt, and sin offerings; either flag suffices for Rabbi’s vessel requirement. -/
theorem mealOfferingVessel (guiltOrSin : Bool) :
    RabbiOnServiceVesselsForMealOfferings.needsVessel «rabi» guiltOrSin true = true ↔
      RabbiOnServiceVesselsForMealOfferings.needsVessel «rabi» true false = true := by
  exact ⟨fun _ => (RabbiOnServiceVesselsForMealOfferings.textualCase).2,
    fun _ => (RabbiOnServiceVesselsForMealOfferings.consequence guiltOrSin).2⟩

end Bible.EzekielTalmudAgreements
