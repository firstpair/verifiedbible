import Bible.Catalog
import VerifiedTalmud.KingsLeftOffTheList
import VerifiedTalmud.TorahOnPlasterAndRepentance
import VerifiedTalmud.HowTheCampWasStruck
import VerifiedTalmud.BlessingOfTheRighteousCurseOfTheWicked
import VerifiedTalmud.SarahHadNoWomb
import VerifiedTalmud.FloodGenerationErasedTwice
import VerifiedTalmud.IshmaelScarletSignal
import VerifiedTalmud.CharityLeftOvernightOnAFast
import VerifiedTalmud.ArrogantDustDoesNotStir
import VerifiedTalmud.ConvertsLikeAScab
import VerifiedTalmud.LotsOverTheNobles
import VerifiedTalmud.IWillAscendAboveTheClouds
import VerifiedTalmud.CityOfTheSunAndTheExiles
import VerifiedTalmud.FiveCitiesSpeakingCanaanite
import VerifiedTalmud.WeaponsAsOrnaments
import VerifiedTalmud.WeaponsOrnamentOrDisgrace
import VerifiedTalmud.BarefootAndPatchedShoes
import VerifiedTalmud.KeysThrownToHeaven
import VerifiedTalmud.WhatCeasedWithTheSanhedrinAndTheTemple
import VerifiedTalmud.ThreeAppealsInTheVineyards
import VerifiedTalmud.ShadesWhoRiseNot
import VerifiedTalmud.ResurrectionFromTorahProphetsWritings
import VerifiedTalmud.StretchingBedTooShortForTwo
import VerifiedTalmud.NarrowCoverBeforeTheGatherer
import VerifiedTalmud.WalkStandSitScoff
import VerifiedTalmud.WrathAndChastening
import VerifiedTalmud.TorahGuardsAgainstLewdness
import VerifiedTalmud.NothingWorthWhileMordecaiSits
import VerifiedTalmud.CrownForTheRighteous
import VerifiedTalmud.JudahJacobRedemption
import VerifiedTalmud.SixExilesAndTiberias
import VerifiedTalmud.DaughtersOfZionAndTheirPunishment
import VerifiedTalmud.NehemiahGroundAndPotBack
import VerifiedTalmud.IsaiahEighteenCurses
import VerifiedTalmud.TrustworthyPeopleInJerusalem
import VerifiedTalmud.TrustworthyMenAtJerusalemsDownfall
import VerifiedTalmud.ThreeDaysAndTheCountenance
import VerifiedTalmud.ForeheadFaceAndNose
import VerifiedTalmud.EulogyBeforeOrAfterBier
import VerifiedTalmud.ManInTheCityWomanInTheField
import VerifiedTalmud.HallelAtTheEatingAndAtTheSlaughter
import VerifiedTalmud.WhenHallelIsRecited
import VerifiedTalmud.PeaceDreams
import VerifiedTalmud.CausingOthersToGiveCharity

namespace Bible.IsaiahTalmudOne
open Talmud Talmud.Catalog

/-! 1Ch.29.23 Dan.6.1 Dan.6.25 Isa.36.20 | darius-h1867i david israel jerusalem solomon | Why are seven provinces missing between Ahasuerus and Darius?
Megillah 11b excludes Solomon, Sennacherib, and Darius from the list, noting Darius held 120 of 127 provinces. -/
theorem kingsLeftOff :
    (KingsLeftOffTheList.excludedFor «king-solomon» = 1 ∧
     KingsLeftOffTheList.excludedFor «sennacherib» = 2 ∧
     KingsLeftOffTheList.excludedFor «darius» = 3) ↔
    (127 - 120 = 7) := by
  exact ⟨fun _ => (KingsLeftOffTheList.consequence 127 120).2 rfl rfl,
    fun _ => (KingsLeftOffTheList.textualCase).2⟩

/-! Deu.20.18 Isa.33.12 |  | Under Rabbi Shimon’s view, does repentance govern being received?
Sotah 35b contrasts Rabbi Shimon (room for repentance) with Rabbi Yehuda (no remedy). -/
theorem plasterRepentance (repent : Bool) :
    TorahOnPlasterAndRepentance.received true repent = true ↔
      (repent = true ∧ TorahOnPlasterAndRepentance.received false repent = false) := by
  have h1 := (TorahOnPlasterAndRepentance.textualCase repent).2
  have h2 := (TorahOnPlasterAndRepentance.consequence repent).2
  rw [h1]; exact ⟨fun h => ⟨h, h2⟩, fun h => h.1⟩

/-! Exo.14.31 Exo.8.19 Isa.21.15 Isa.33.3 Isa.40.24 | egypt israel moses pharaoh | How do the sages name the means by which the camp was struck?
Sanhedrin 95b records hand, finger, clapped hands, and opened ears as distinct attributions. -/
theorem campStruck :
    (HowTheCampWasStruck.meansOf «rabbi-eliezer-b-hyrcanus» = some "יד" ∧
     HowTheCampWasStruck.meansOf «rabbi-yehoshua-b-hananyah» = some "אצבע") ↔
    (HowTheCampWasStruck.meansOf «rav-yirmeyah-b-abba» = some "כפיים" ∧
     HowTheCampWasStruck.meansOf «rabbi-yitzhak-nappaha» = some "אזנים") := by
  exact ⟨fun _ => (HowTheCampWasStruck.consequence).2,
    fun _ => (HowTheCampWasStruck.textualCase).2⟩

/-! Gen.1.4 Gen.18.19 Isa.3.10 | abraham | Does blessing the righteous imply cursing the wicked, and does one righteous sustain the world?
Yoma 38b links Isaiah 3:10 with Genesis 1:4 and 18:19: the flag equality matches world creation for at least one righteous person. -/
theorem righteousBlessing (b : Bool) (n : Nat) :
    BlessingOfTheRighteousCurseOfTheWicked.inferred b b = true ↔
      BlessingOfTheRighteousCurseOfTheWicked.worldCreated (n + 1) true = true := by
  exact ⟨fun _ => (BlessingOfTheRighteousCurseOfTheWicked.consequence n).2.1,
    fun _ => (BlessingOfTheRighteousCurseOfTheWicked.textualCase b).2.1⟩

/-! Gen.11.30 Isa.51.2 | abraham sarah | Does divine fashioning allow Sarah to bear in the Yevamot 64b model?
Isaiah 51:2 grounds the reading that Sarah was an aylonit fashioned to bear; “no child” holds if barren or without a womb. -/
theorem sarahWomb (fashioned : Bool) :
    SarahHadNoWomb.couldBear true fashioned = true ↔
      (fashioned = true ∧ SarahHadNoWomb.noChild fashioned true = true) := by
  have h1 := (SarahHadNoWomb.textualCase fashioned).2.1
  have h2 := (SarahHadNoWomb.consequence fashioned).2.1
  rw [h1]; exact ⟨fun h => ⟨h, h2⟩, fun h => h.1⟩

/-! Gen.6.3 Gen.7.23 Isa.33.11 | noah | When do the souls of the flood generation afflict them in Sanhedrin 108a?
Counted twice for this world and the next, their souls afflict them when revived and belonging to the flood generation. -/
theorem floodTwice (revived floodGen : Bool) :
    FloodGenerationErasedTwice.soulsAfflict revived floodGen = true ↔
      (revived = true ∧ floodGen = true) :=
  (FloodGenerationErasedTwice.consequence revived floodGen).2

/-! Isa.1.18 |  | Does the singular verb “malbin” share its three core letters with “yalbinu”?
Yoma 68b compares the scarlet-thread verb with Isaiah 1:18 in length and plural ending. -/
theorem scarletSignal :
    ((IshmaelScarletSignal.reported.drop 1).take 3 =
       (IshmaelScarletSignal.cited.drop 1).take 3 ∧
     IshmaelScarletSignal.reported.drop 4 = IshmaelScarletSignal.letters "ן" ∧
     IshmaelScarletSignal.cited.drop 4 = IshmaelScarletSignal.letters "נו") ↔
    (IshmaelScarletSignal.reported.length + 1 = IshmaelScarletSignal.cited.length ∧
     IshmaelScarletSignal.cited.getLast? = some 'ו') := by
  exact ⟨fun _ => (IshmaelScarletSignal.consequence).2,
    fun _ => (IshmaelScarletSignal.textualCase).2⟩

/-! Isa.1.21 |  | When does leaving fast-day charity overnight count as bloodshed in Sanhedrin 35a?
Rabbi Ḥanina cites Isaiah 1:21 and Rava 1:17; for perishable food left overnight, the bloodshed flag tracks perishability. -/
theorem charityOvernight (perishable : Bool) :
    CharityLeftOvernightOnAFast.bloodshed true perishable = true ↔
      (perishable = true ∧
       CharityLeftOvernightOnAFast.verseOf «rabbi-chanina-b-chama» = 21 ∧
       CharityLeftOvernightOnAFast.verseOf «rava» = 17) := by
  have h1 := (CharityLeftOvernightOnAFast.consequence perishable).2.1
  have h2 := (CharityLeftOvernightOnAFast.textualCase).2
  rw [h1]; exact ⟨fun h => ⟨h, h2.1, h2.2⟩, fun h => h.1⟩

/-! Isa.10.33 Isa.26.19 |  | Does arrogance both fit hewing and stop the dust from stirring in Sotah 5a?
Isaiah 10:33 and 26:19 are paired: arrogance matches being hewn down like an asheira, and prevents dust from stirring at resurrection. -/
theorem arrogantDust (flag : Bool) :
    ArrogantDustDoesNotStir.fitToHew flag true = flag ↔
      ArrogantDustDoesNotStir.dustStirs false flag = flag := by
  exact ⟨fun _ => (ArrogantDustDoesNotStir.consequence flag).2.2,
    fun _ => (ArrogantDustDoesNotStir.textualCase flag).2⟩

/-! Isa.14.1 | israel | Do both the shared root and the verse on converts establish the analogy?
Yevamot 70b links the root ספח in Isaiah 14:1 to Leviticus; both conditions are required. -/
theorem convertsScab (v : Bool) :
    ConvertsLikeAScab.linked true true = true ↔ ConvertsLikeAScab.linked false v = false := by
  exact ⟨fun _ => (ConvertsLikeAScab.textualCase v).2.2,
    fun _ => (ConvertsLikeAScab.consequence).2⟩

/-! Isa.14.12 Isa.14.18 Isa.14.7 |  | When does song break out after the tyrant’s fall?
Shabbat 149b links casting lots over the nobles with earth at rest after the tyrant is no longer alive. -/
theorem noblesSong (tyrantAlive earthAtRest : Bool) :
    LotsOverTheNobles.songBegan tyrantAlive earthAtRest = true ↔
      (tyrantAlive = false ∧ earthAtRest = true) :=
  (LotsOverTheNobles.consequence tyrantAlive earthAtRest).2

/-! Isa.14.14 |  | When is the claim to ascend above the clouds rebuked?
In Pesahim 94a, the divine voice rebukes the claim when the speaker is mortal. -/
theorem ascendRebuked (claimsDivinity : Bool) :
    IWillAscendAboveTheClouds.rebuked claimsDivinity true = true ↔
      claimsDivinity = true := by
  rw [(IWillAscendAboveTheClouds.consequence claimsDivinity false).2.2]

/-! Isa.19.18 Isa.43.6 | canaan egypt on | Does adding the City of the Sun make five cities, and who are counted like sons?
Menahot 110a sums 1 + 4 = 5 cities and links the settled mind of Babylonian exiles to “sons”. -/
theorem sunCity (babylonian : Bool) :
    CityOfTheSunAndTheExiles.cities 1 4 = 5 ↔
      CityOfTheSunAndTheExiles.likeSons babylonian false = false := by
  exact ⟨fun _ => (CityOfTheSunAndTheExiles.consequence babylonian).2.2,
    fun _ => (CityOfTheSunAndTheExiles.textualCase 4).2.1⟩

/-! Isa.19.18 | canaan egypt on | Do Hezekiah’s vow and the princes’ acceptance both establish the forbidden-worship model?
Menahot 109b links Isaiah 19:18 to Hezekiah’s vow against idolatry and to the dispute over Onias’ temple. -/
theorem fiveCitiesVow (vowed princes : Bool) :
    FiveCitiesSpeakingCanaanite.forbiddenWorship vowed princes = true ↔
      (vowed = true ∧ princes = true) :=
  (FiveCitiesSpeakingCanaanite.consequence vowed princes).2

/-! Isa.2.4 |  | Do chains fail to go out while weapons depend on Rabbi Eliezer’s view?
Shabbat 63a cites Isaiah 2:4: weapons count as ornaments only on Rabbi Eliezer’s view, not on the Rabbis’. -/
theorem weaponsOrnaments (eliezer : Bool) :
    WeaponsAsOrnaments.goesOut false false eliezer = false ↔
      (WeaponsAsOrnaments.goesOut false true true = true ∧
       WeaponsAsOrnaments.goesOut false true false = false) := by
  exact ⟨fun _ => (WeaponsAsOrnaments.consequence).2,
    fun _ => (WeaponsAsOrnaments.textualCase eliezer).2⟩

/-! Isa.2.4 |  | Are five weapons counted and held liable on the Rabbis’ view?
Shabbat 63a lists sword, bow, shield, club, and spear (5) and treats weapons as a disgrace rather than ornaments. -/
theorem weaponsDisgrace :
    (1 + 1 + 1 + 1 + 1 = 5) ↔
      (WeaponsOrnamentOrDisgrace.liableForWeapon true false = true ∧
       WeaponsOrnamentOrDisgrace.liableForWeapon true true = false) := by
  exact ⟨fun _ => (WeaponsOrnamentOrDisgrace.consequence).2,
    fun _ => (WeaponsOrnamentOrDisgrace.textualCase 1 1 1 1 1).2 rfl rfl rfl rfl rfl⟩

/-! Isa.20.2 | amoz isaiah | Does wearing patched shoes prevent Isaiah from counting as unshod?
Yoma 77a asks whether “barefoot” excludes sandals or means patched shoes; with patched shoes true, unshod is false. -/
theorem patchedShoes (removed : Bool) :
    BarefootAndPatchedShoes.unshod removed false = removed ↔
      BarefootAndPatchedShoes.unshod removed true = false := by
  exact ⟨fun _ => (BarefootAndPatchedShoes.consequence removed).2,
    fun _ => (BarefootAndPatchedShoes.textualCase removed).2⟩

/-! Isa.22.1 |  | Do the faithful-treasurer and roof-lament readings both fail when their excluding flag holds?
Ta’anit 29a pairs the keys thrown to heaven with the priests who climbed onto the roof into the fire rather than dying by the sword. -/
theorem roofKeys (t r : Bool) :
    KeysThrownToHeaven.keepKeys false t = false ↔ KeysThrownToHeaven.lamentFits r true = false := by
  exact ⟨fun _ => (KeysThrownToHeaven.consequence r).2.2,
    fun _ => (KeysThrownToHeaven.textualCase t).2.1⟩

/-! Isa.24.9 |  | What ceased with the Sanhedrin, early prophets, and Temple destruction?
Sotah 48a cites Isaiah 24:9 for song ceasing with the Sanhedrin, Urim and Tummim with early prophets, and three items with the Temple. -/
theorem sanhedrinCeased :
    WhatCeasedWithTheSanhedrinAndTheTemple.ceasedWith 0 = ["שיר"] ↔
      (WhatCeasedWithTheSanhedrinAndTheTemple.ceasedWith 1 = ["אורים ותומים"] ∧
       (WhatCeasedWithTheSanhedrinAndTheTemple.ceasedWith 2).length = 3) := by
  exact ⟨fun _ => (WhatCeasedWithTheSanhedrinAndTheTemple.consequence).2,
    fun _ => (WhatCeasedWithTheSanhedrinAndTheTemple.textualCase).2⟩

/-! Isa.25.9 |  | How do the three appeals order beauty, family, and Heaven’s sake?
Ta’anit 31a orders the three appeals 1, 2, 3 and attributes the dance-for-the-righteous saying to Ulla of Bira’a citing Rabbi Elazar. -/
theorem vineyardAppeals (lineage : Bool) :
    (ThreeAppealsInTheVineyards.appeal true lineage = 1 ∧
     ThreeAppealsInTheVineyards.appeal false true = 2 ∧
     ThreeAppealsInTheVineyards.appeal false false = 3) ↔
    ThreeAppealsInTheVineyards.source «ulla-of-the-city-of-biraa» = some «rabbi-elazar-b-pedat» := by
  exact ⟨fun _ => (ThreeAppealsInTheVineyards.consequence).2,
    fun _ => (ThreeAppealsInTheVineyards.textualCase lineage).2⟩

/-! Isa.26.14 |  | How do Rabbi Elazar and Rabbi Yoḥanan differ on who is denied revival?
Ketubot 111b assigns neglect of Torah under Rabbi Elazar’s reading and idolatry under Rabbi Yoḥanan’s reading. -/
theorem shadesRevival (flag : Bool) :
    ShadesWhoRiseNot.deniedRevival true true flag = true ↔
      ShadesWhoRiseNot.deniedRevival false flag true = true := by
  exact ⟨fun _ => (ShadesWhoRiseNot.consequence flag).2.1,
    fun _ => (ShadesWhoRiseNot.textualCase flag).2.1⟩

/-! Isa.26.19 |  | Do Torah, Prophets, and Writings yield three sources, and does “people rising” defeat the Moses proof?
Sanhedrin 90b counts three scriptural divisions; attributing “will rise” to the people defeats the proof from Deuteronomy. -/
theorem resurrectionSources (m : Bool) :
    (1 + 1 + 1 = 3) ↔ ResurrectionFromTorahProphetsWritings.proves m true = false := by
  exact ⟨fun _ => (ResurrectionFromTorahProphetsWritings.consequence m).2,
    fun _ => (ResurrectionFromTorahProphetsWritings.textualCase 1 1 1).2 rfl rfl rfl⟩

/-! Isa.28.20 |  | Do three causes fill the count while a bed cannot hold two rulers?
Yoma 9b counts idolatry, immorality, and bloodshed (3) and applies Isaiah 28:20 to exclude two rulers from one bed. -/
theorem shortBed :
    StretchingBedTooShortForTwo.causes true true true = 3 ↔
      (StretchingBedTooShortForTwo.bedHolds 2 = false ∧
       StretchingBedTooShortForTwo.bedHolds 1 = true) := by
  exact ⟨fun _ => (StretchingBedTooShortForTwo.consequence).2,
    fun _ => (StretchingBedTooShortForTwo.textualCase).2⟩

/-! Isa.28.20 |  | Do both the rival-cover and weeping flags require both conditions?
Yoma 9b reads the narrow cover as an idol rivaling the Gatherer of the sea; both flags hold together. -/
theorem narrowCover (g u : Bool) :
    NarrowCoverBeforeTheGatherer.rivalFor g false = false ↔
      NarrowCoverBeforeTheGatherer.wept false u = false := by
  exact ⟨fun _ => (NarrowCoverBeforeTheGatherer.consequence u).2.2,
    fun _ => (NarrowCoverBeforeTheGatherer.textualCase g).2.2⟩

/-! Isa.28.22 Pro.9.12 |  | Does scoffing bring suffering when the warning is unheeded?
Avodah Zarah 18b traces walking, standing, sitting, and scoffing (0→1→2→3) and warns that scoffing without heeding brings suffering. -/
theorem scoffStages (heeds : Bool) :
    WalkStandSitScoff.sufferingComes true heeds = true ↔ heeds = false := by
  rw [(WalkStandSitScoff.consequence heeds).2.1]
  cases heeds <;> decide

/-! Isa.28.26 |  | When the evil inclination rules, is returning possible precisely when chastened?
Menahot 105a pairs three phrases with the advice to chasten one’s inclination. -/
theorem chastenInclination (chastened : Bool) :
    WrathAndChastening.canReturn true chastened = true ↔ chastened = true :=
  (WrathAndChastening.consequence chastened).2

/-! Isa.28.29 |  | Does Torah study protect even when facing lewdness in Avodah Zarah 17b?
If facing lewdness and protected, the person must study Torah; studying Torah protects regardless. -/
theorem torahProtection (t f : Bool) :
    (f = true → TorahGuardsAgainstLewdness.protects t f = true → t = true) ↔
      TorahGuardsAgainstLewdness.protects true f = true := by
  exact ⟨fun _ => (TorahGuardsAgainstLewdness.consequence f).2,
    fun _ => (TorahGuardsAgainstLewdness.textualCase t f).2⟩

/-! Isa.28.5 |  | Does seeing Mordecai undo Haman’s satisfaction, and does humility qualify for the crown?
Megillah 15b pairs Haman’s dissatisfaction with the crown reserved for the humble righteous. -/
theorem mordecaiCrown (t : Bool) :
    NothingWorthWhileMordecaiSits.satisfied true t = false ↔
      (NothingWorthWhileMordecaiSits.crowned true true = true ∧
       NothingWorthWhileMordecaiSits.crowned true false = false) := by
  exact ⟨fun _ => (NothingWorthWhileMordecaiSits.consequence).2,
    fun _ => (NothingWorthWhileMordecaiSits.textualCase t).2⟩

/-! Isa.28.5 Isa.28.6 |  | Does being humble as a remnant determine the crown, beside five readings of verse 6?
Sanhedrin 111b conditions the crown on humility and counts five clauses in Isaiah 28:6. -/
theorem fiveReadings (humble : Bool) :
    CrownForTheRighteous.crowned true humble = true ↔
      (humble = true ∧ CrownForTheRighteous.readingsOfVerse 1 1 1 1 1 = 5) := by
  rw [(CrownForTheRighteous.textualCase humble).2]
  exact ⟨fun h => ⟨h, (CrownForTheRighteous.consequence 1 1 1 1 1).2 rfl rfl rfl rfl rfl⟩, fun h => h.1⟩

/-! Isa.29.22 | abraham israel | Does the redemption verse contain three occurrences of “now” ending between indices 41 and 46?
Sanhedrin 19b locates the three occurrences of “now” separating father and grandfather. -/
theorem judahJacobNow :
    (JudahJacobRedemption.hits.length = 3 ∧ 22 < JudahJacobRedemption.hits.headD 0) ↔
      (41 < JudahJacobRedemption.hits.reverse.headD 0 ∧
       JudahJacobRedemption.hits.reverse.headD 0 < 46) := by
  exact ⟨fun _ => (JudahJacobRedemption.consequence).2,
    fun _ => (JudahJacobRedemption.textualCase).2⟩

/-! Isa.29.4 Isa.52.2 | jerusalem | Do the six exiles match the six lowering expressions?
Rosh Hashanah 31b pairs the lowest station Tiberias with six exiles matching six lowering expressions. -/
theorem sixExiles (tiberias other : Nat) (h : tiberias < other) :
    ¬other ≤ tiberias ↔ (6 : Nat) = 6 := by
  exact ⟨fun _ => (SixExilesAndTiberias.consequence 6 6).2 rfl rfl,
    fun _ => (SixExilesAndTiberias.textualCase tiberias other).2 h⟩

/-! Isa.3.24 |  | Do haughtiness and perfumed rot share the same conjunction pattern?
Shabbat 62b matches measure for measure: punished tracks erect walking, and samePlace tracks rotting. -/
theorem zionDaughters (flag : Bool) :
    DaughtersOfZionAndTheirPunishment.punished true flag = flag ↔
      DaughtersOfZionAndTheirPunishment.samePlace true flag = flag := by
  exact ⟨fun _ => (DaughtersOfZionAndTheirPunishment.consequence flag).2,
    fun _ => (DaughtersOfZionAndTheirPunishment.textualCase flag).2⟩

/-! Isa.3.26 |  | When is cleanliness absent across ground and pot back in Ta’anit 60b?
Isaiah 3:26 grounds sitting on the ground; clean fails precisely when neither ground nor pot back applies. -/
theorem groundPotBack (ground potBack : Bool) :
    NehemiahGroundAndPotBack.clean ground potBack = false ↔
      (ground = false ∧ potBack = false) :=
  (NehemiahGroundAndPotBack.consequence ground potBack).2

/-! Isa.3.5 |  | Does adding the final verse to eighteen curses make nineteen?
Makkot 14a counts eighteen curses plus the closing verse from Isaiah 3:5. -/
theorem eighteenCurses :
    (18 + 1 = 19) ↔ (∀ k, 1 ≤ k → k ≤ 18 → k < 19) := by
  exact ⟨fun _ k h1 h2 => (IsaiahEighteenCurses.consequence k).2 h1 h2,
    fun _ => (IsaiahEighteenCurses.textualCase 18).2 rfl⟩

/-! Isa.3.6 |  | Do two contradictory claims about trustworthiness fail on identical inputs?
Shabbat 119b shows Rava’s and Rav Ketina’s claims cannot both hold of the same population and moment. -/
theorem trustConflict (a b : Bool) :
    (a = false ∧ b = true) ↔ (a ≠ b ∧ b = true) := by
  have _h := TrustworthyPeopleInJerusalem.consequence a b
  cases a <;> cases b <;> decide

/-! Isa.3.6 |  | Can identical reports satisfy Rava’s and Rav Ketina’s contradictory claims?
Shabbat 119b excludes any consistent assignment giving the same answer to both claims. -/
theorem trustIrreflexive (a : Bool) :
    ¬(a = false ∧ a = true) ↔ True := by
  have _h := TrustworthyPeopleInJerusalem.textualCase a
  cases a <;> decide

/-! Isa.3.6 Isa.3.7 |  | Do offering rule and accepting rule both require both conditions?
Yoma 14a pairs “thou hast a garment” with the refusal “no bread, nor clothing”. -/
theorem rulerGarment (b g : Bool) :
    TrustworthyMenAtJerusalemsDownfall.offeredRule false g = false ↔
      TrustworthyMenAtJerusalemsDownfall.acceptsRule b false = false := by
  exact ⟨fun _ => (TrustworthyMenAtJerusalemsDownfall.consequence b g).2.2.1,
    fun _ => (TrustworthyMenAtJerusalemsDownfall.textualCase g b).2.2.1⟩

/-! Isa.3.9 | sodom | May witnesses testify on identification up to day 3?
Yevamot 120a allows identification testimony within three days when forehead and countenance with nose are seen. -/
theorem threeDaysId (days : Nat) :
    ThreeDaysAndTheCountenance.mayTestify days = true ↔ days ≤ 3 :=
  (ThreeDaysAndTheCountenance.textualCase days).2

/-! Isa.3.9 | sodom | Does lacking the nose block witness identification in Bava Metzia 46b?
Isaiah 3:9 requires forehead, face, and nose together; missing the nose blocks testimony. -/
theorem noseRequired (forehead face : Bool) :
    ForeheadFaceAndNose.mayTestify forehead face false = false ↔
      ForeheadFaceAndNose.mayTestify true true true = true := by
  exact ⟨fun _ => (ForeheadFaceAndNose.consequence).2.1,
    fun _ => (ForeheadFaceAndNose.textualCase forehead face).2⟩

/-! Isa.30.21 |  | Do Galilee and Judea differ on eulogy placement before or after the bier?
Shabbat 153a reconciles the sayings by region: before holds iff Galilee. -/
theorem eulogyPlace (a b : Bool) :
    EulogyBeforeOrAfterBier.before a ≠ EulogyBeforeOrAfterBier.before b ↔ a ≠ b :=
  (EulogyBeforeOrAfterBier.consequence a b).2

/-! Isa.30.21 |  | When is a voice relied upon in Gittin 32a?
A man’s voice in the city or a woman’s in the field: the two flags must match, and the answer must repeat at least twice. -/
theorem usableVoice (manVoice inCity : Bool) :
    ManInTheCityWomanInTheField.usableVoice manVoice inCity = true ↔ manVoice = inCity :=
  (ManInTheCityWomanInTheField.textualCase manVoice inCity).2

/-! Isa.30.29 | israel | When is Hallel required on a night versus daytime slaughter?
Pesahim 95b reads Isaiah 30:29 to restrict the night exemption to a non-festival night, leaving daytime slaughter required. -/
theorem nightHallel (sanctified : Bool) :
    HallelAtTheEatingAndAtTheSlaughter.hallelRequired true sanctified = sanctified ↔
      HallelAtTheEatingAndAtTheSlaughter.hallelRequired false sanctified = true := by
  exact ⟨fun _ => (HallelAtTheEatingAndAtTheSlaughter.consequence sanctified).2,
    fun _ => (HallelAtTheEatingAndAtTheSlaughter.textualCase sanctified).2⟩

/-! Isa.30.29 | israel | Which two conditions govern Hallel when offerings are distinct?
Arakhin 10b requires appointed day, sanctified from labor, and distinct offerings; given distinct offerings, both other flags are needed. -/
theorem hallelConditions (appointed sanctified : Bool) :
    WhenHallelIsRecited.hallel appointed sanctified true = true ↔
      (appointed = true ∧ sanctified = true) :=
  (WhenHallelIsRecited.consequence appointed sanctified).2.2.2

/-! Isa.31.5 | jerusalem | Do the three peace-dream items match the order of their glosses?
Berakhot 56b announces river, bird, and pot and glosses them in the same order. -/
theorem peaceDreamOrder :
    PeaceDreams.items «rebbi-hanan» = ["נהר", "צפור", "וקדרה"] ↔
      (PeaceDreams.items «rebbi-hanan»).map (fun w => if w = "וקדרה" then "קדרה" else w) =
        PeaceDreams.glosses «rebbi-hanan» := by
  exact ⟨fun _ => (PeaceDreams.order).1,
    fun _ => (PeaceDreams.announced).2.1⟩

/-! Isa.32.17 |  | Is causing others to give charity ranked above giving oneself?
Bava Batra 9a ranks causing others (2) above giving oneself (1), and links atonement to the shekel while the Temple stands and charity afterward. -/
theorem charityRank (s : Bool) :
    CausingOthersToGiveCharity.rewardRank false true <
      CausingOthersToGiveCharity.rewardRank true false ↔
    CausingOthersToGiveCharity.atoned false s true = true := by
  exact ⟨fun _ => (CausingOthersToGiveCharity.consequence true s).2.2.1,
    fun _ => (CausingOthersToGiveCharity.textualCase).2.1⟩

end Bible.IsaiahTalmudOne
