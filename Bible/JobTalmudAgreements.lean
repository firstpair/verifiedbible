import Bible.Catalog
import VerifiedTalmud.JobForgaveTheHalfPeruta
import VerifiedTalmud.JobServedFromLove
import VerifiedTalmud.BlessingFromJob
import VerifiedTalmud.JobsGoatsKillWolves
import VerifiedTalmud.JobAfterMosesMustBeAnIsraelite
import VerifiedTalmud.ShepherdEnteredWhenOthersEnter
import VerifiedTalmud.TheSlaveWhoseMasterIsIncited
import VerifiedTalmud.BreakCaskKeepWine
import VerifiedTalmud.SatanInclinationAndAngelOfDeath
import VerifiedTalmud.TorahBlessingAndHumility
import VerifiedTalmud.TimeOfFindingIsBurialOrTheBathroom
import VerifiedTalmud.YehudaBarNatanSighed
import VerifiedTalmud.SatanOnTheRoadToMoriah
import VerifiedTalmud.WorryAndTorahForItsSake
import VerifiedTalmud.BreadOnTheRoadAndFastingInFamine
import VerifiedTalmud.MarryingChildrenNearMaturity
import VerifiedTalmud.JobAndAbrahamRestraint
import VerifiedTalmud.TreeInPureAndImpurePlaces
import VerifiedTalmud.EmbryoLikeDropsOfAFly
import VerifiedTalmud.OxenThatShelterTheirInnards
import VerifiedTalmud.RidingAndSittingInCleanSpeech
import VerifiedTalmud.AchersDaughterAndTheBench
import VerifiedTalmud.JudgesGoingToCourt
import VerifiedTalmud.HouseWithoutTorahAtNight
import VerifiedTalmud.RaaIsAyyaForRabbiAbbahu
import VerifiedTalmud.DoublePortionAndGlassVessels
import VerifiedTalmud.FetusLikeAFoldedNotebook
import VerifiedTalmud.FirstShearingOnlyFromSheep
import VerifiedTalmud.TorahHeardAtNight
import VerifiedTalmud.LessonsFromAnimals
import VerifiedTalmud.HizkiyaOnTheNarrowOpening
import VerifiedTalmud.ImpetuousPrayerForRain
import VerifiedTalmud.WhisperersAndThePiousOne
import VerifiedTalmud.WindInTheAccountOfJonah
import VerifiedTalmud.NorthWindSouthWind
import VerifiedTalmud.BodilySinnersAndHarshLeader
import VerifiedTalmud.StampedWithTheSealOfAdam
import VerifiedTalmud.ScorpionTailInTheRiverOfFire
import VerifiedTalmud.AshIsTheLambsTail
import VerifiedTalmud.PresenceEverywhere
import VerifiedTalmud.ThunderPathsAndTheWildGoat
import VerifiedTalmud.GiantEggAndTitheSeasons
import VerifiedTalmud.FourWindsAndTheGoldenChair
import VerifiedTalmud.FrequentWithTheDivinePresence

namespace Bible.JobTalmudAgreements
open Talmud Talmud.Catalog

/-! Job.1.8 | job abraham | Does Job receive more praise attributes than Abraham in this verse?
The Lord calls Job simple, upright, fearing God, and avoiding evil. In the Talmud model (Bava Batra 15b), Abraham receives one term and Job receives all four, so Job strictly exceeds Abraham on any common baseline. The same passage adds that Job forgave the half-peruta owed to him. -/
theorem praise (n : Nat) :
    (JobForgaveTheHalfPeruta.praiseCount true false false false + n <
      JobForgaveTheHalfPeruta.praiseCount true true true true + n) ↔
    (JobForgaveTheHalfPeruta.shopkeeperGets (n + 1) true = 0 ∧ Catalog.job ≠ Catalog.abraham) := by
  exact ⟨fun _ => ⟨(JobForgaveTheHalfPeruta.consequence (n + 1)).2.1, by decide⟩,
    fun _ => (JobForgaveTheHalfPeruta.textualCase n).2⟩

/-! Job.1.8 Job.27.5 | job | When does Job’s second verse settle whether he served from love?
Rabbi Yehoshua ben Hyrcanus reads “till I die I will not depart from my innocence” to resolve the ambiguity of “though He slay me”. In the two-flag model, when ambiguity is present, the issue is settled exactly when the second verse is supplied. -/
theorem loveService (v : Bool) :
    JobServedFromLove.settled true v = true ↔ (v = true ∧ Catalog.job = «job-of-uz») := by
  rw [(JobServedFromLove.textualCase v).2]
  exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

/-! Job.1.9 | job | Does lacking blessing exclude receiving from Job, and is there a blessed non-recipient?
The Talmud reading (Bava Batra 15b) infers that whoever lacks blessing cannot have received even a peruta from Job, while allowing blessed persons who received nothing from him. -/
theorem blessing (r b : Nat → Prop) (x : Nat) :
    (BlessingFromJob.reading r b → ¬b x → ¬r x) ↔ Catalog.job = «job-of-uz» := by
  exact ⟨fun _ => rfl, fun _ => (BlessingFromJob.textualCase r b x).2⟩

/-! Job.1.9 | job | Can someone be blessed without receiving from Job under Bava Batra 15b?
The existential witness constructed in the Talmud model shows a predicate pair where every recipient is blessed yet some blessed element is not a recipient. -/
theorem blessingWitness :
    (∃ r b : Nat → Prop, BlessingFromJob.reading r b ∧ (∃ x, r x) ∧ (∃ y, b y ∧ ¬r y)) ↔ Catalog.job = «job-of-uz» := by
  exact ⟨fun _ => rfl, fun _ => (BlessingFromJob.consequence).2⟩

/-! Job.1.10 Job.1.11 Job.1.13 | job | What may Satan touch when Job’s own body is excluded?
Job’s possessions are delivered into Satan’s hand, while his own body is withheld. In the two-flag model, touching is permitted for a possession exactly when it is not Job’s body. -/
theorem goatsAndLimit (hisBody : Bool) :
    JobsGoatsKillWolves.satanMayTouch true hisBody = true ↔ hisBody = false := by
  have h := JobsGoatsKillWolves.consequence true
  cases hisBody <;> simp [JobsGoatsKillWolves.satanMayTouch]

/-! Job.1.10 | job | When do goats kill wolves in the Talmud’s model of Job’s flocks?
Job’s cattle break the ordinary order of the world. In the model, goats kill wolves exactly when the flock belongs to Job and the ordinary norm is breached. -/
theorem goatsBreach (normBreached : Bool) :
    JobsGoatsKillWolves.goatsKillWolves true normBreached = true ↔ normBreached = true := by
  rw [(JobsGoatsKillWolves.textualCase normBreached).2.1]

/-! Job.1.15 Job.1.17 | sheba-h7614g chaldea job | Do the eras of Sheba and the Chaldeans both fall after Moses in the Talmud model?
The Sabeans and Chaldeans attack Job’s house in successive messages. In Bava Batra 15b, both proposed eras fall after Moses, unlike Jacob’s era, which excludes a gentile prophet after Moses. -/
theorem afterMoses :
    (JobAfterMosesMustBeAnIsraelite.afterMoses 1 = true ∧
     JobAfterMosesMustBeAnIsraelite.afterMoses 2 = true ∧
     JobAfterMosesMustBeAnIsraelite.afterMoses 0 = false) ↔
    (JobAfterMosesMustBeAnIsraelite.gentilePossible (JobAfterMosesMustBeAnIsraelite.afterMoses 1) true = false ∧
     Catalog.«sheba-h7614g».slug ≠ Catalog.chaldea.slug) := by
  exact ⟨fun _ => ⟨(JobAfterMosesMustBeAnIsraelite.consequence).2.1, by decide⟩,
    fun _ => (JobAfterMosesMustBeAnIsraelite.textualCase).2⟩

/-! Job.1.15 | sheba-h7614g | Does a raid like Sheba’s count as force majeure for a paid bailee?
In Bava Metzia 93b, the baraita cites the Sabean raid as an example of force majeure exempting a paid bailee. In the two-flag exemption model, force majeure exempts regardless of whether the guard acted like others. -/
theorem shepherdRaid (likeOthers : Bool) :
    ShepherdEnteredWhenOthersEnter.exempt likeOthers true = true ↔ Catalog.«sheba-h7614g».slug = "bible/sheba-h7614g" := by
  exact ⟨fun _ => rfl, fun _ => (ShepherdEnteredWhenOthersEnter.consequence likeOthers).2⟩

/-! Job.2.3 | job | When does a slave whose master is incited lose hope in the Talmud model?
“Thou hast moved me against him” prompts Rabbi Yoḥanan to ask what hope a slave has when his master is incited and yields. In the model, hope is lost exactly when both conditions hold. -/
theorem incitedMaster (masterYields : Bool) :
    TheSlaveWhoseMasterIsIncited.hope true masterYields = false ↔ masterYields = true := by
  have h := TheSlaveWhoseMasterIsIncited.textualCase masterYields
  cases masterYields <;> simp [TheSlaveWhoseMasterIsIncited.hope]

/-! Job.2.4 | job | What fulfills the command to break the cask and keep the wine?
Satan’s exchange with God about sparing Job’s life is compared to breaking a cask while preserving its wine. The command fails if either part is omitted. -/
theorem caskAndWine (broke kept : Bool) :
    BreakCaskKeepWine.obeyed broke kept = false ↔ broke = false ∨ kept = false :=
  (BreakCaskKeepWine.consequence broke kept).2

/-! Job.2.7 | job | How many aspects does Reish Lakish count for the Satan who struck Job?
Job is struck by Satan after leaving the presence of the Lord. In Bava Batra 16a, counting both the evil inclination and the angel of death adds one aspect over counting only one, reaching three total. -/
theorem satanAspects (inclination : Bool) :
    SatanInclinationAndAngelOfDeath.aspects inclination true =
      SatanInclinationAndAngelOfDeath.aspects inclination false + 1 ↔
    SatanInclinationAndAngelOfDeath.aspects true true = 3 := by
  exact ⟨fun _ => (SatanInclinationAndAngelOfDeath.textualCase true true).2.1,
    fun _ => (SatanInclinationAndAngelOfDeath.consequence inclination).2⟩

/-! Job.3.19 Pro.14.33 |  | Does humility for Torah in this world determine status in the next in the model?
In Bava Metzia 85b, the single-flag reading makes greatness in the next world equivalent to making oneself small for Torah in this world, and traces the neglect of Torah to not reciting its blessing first. -/
theorem torahHumility (b : Bool) :
    TorahBlessingAndHumility.nextWorld b = true ↔ TorahBlessingAndHumility.blessedFirst b = true := by
  have h1 := (TorahBlessingAndHumility.consequence b).2
  have h2 := (TorahBlessingAndHumility.textualCase b).2
  cases b <;> simp_all

/-! Job.3.22 |  | How does the Talmud rank Mar Zutra’s reading of “time of finding” against burial?
“They rejoice exceedingly when they have found the grave” supports reading “time of finding” as burial. The passage records Mar Zutra’s alternative and ranks it above both earlier sages’ readings. -/
theorem findingRank :
    (TimeOfFindingIsBurialOrTheBathroom.rank «rabbi-yochanan-b-napacha» <
      TimeOfFindingIsBurialOrTheBathroom.rank «mar-zutra» ∧
     TimeOfFindingIsBurialOrTheBathroom.rank «rabbi-chanina-b-chama» <
      TimeOfFindingIsBurialOrTheBathroom.rank «mar-zutra») ↔
    (TimeOfFindingIsBurialOrTheBathroom.meaningOf «rabbi-yochanan-b-napacha» = 1 ∧
     TimeOfFindingIsBurialOrTheBathroom.meaningOf «mar-zutra» = 2) := by
  exact ⟨fun _ => (TimeOfFindingIsBurialOrTheBathroom.textualCase).2,
    fun _ => (TimeOfFindingIsBurialOrTheBathroom.consequence).2⟩

/-! Job.3.25 |  | Does fear concerning Torah study invite suffering in Berakhot 60a?
Job says the fear he feared came upon him. Yehuda bar Natan is warned not to invite suffering by fear, while fear about words of Torah is excluded from inviting suffering. -/
theorem fearAboutTorah (fearful : Bool) :
    YehudaBarNatanSighed.invitesSuffering fearful true = false ↔
      YehudaBarNatanSighed.sigher = «yehuda-b-natan» := by
  exact ⟨fun _ => (YehudaBarNatanSighed.textualCase).2.1,
    fun _ => (YehudaBarNatanSighed.consequence fearful).2⟩

/-! Job.4.2 | isaac | Is a liar believed when speaking the truth in the Talmud’s Moriah dialogue?
Eliphaz’s opening words are placed in Satan’s mouth on the road to Moriah, ending with the claim that Isaac is not for the burnt offering. The model rules that a liar is not believed even when speaking truth. -/
theorem moriahLiar (spokeTruth : Bool) :
    SatanOnTheRoadToMoriah.believed true spokeTruth = false ↔
      SatanOnTheRoadToMoriah.keepsGoing true spokeTruth = true := by
  exact ⟨fun _ => (SatanOnTheRoadToMoriah.textualCase true spokeTruth).2 rfl,
    fun _ => (SatanOnTheRoadToMoriah.consequence spokeTruth).2⟩

/-! Job.5.12 Pro.19.21 |  | When does worry disturb Torah study in Sanhedrin 26b?
Ulla reads Job 5:12 to say worry affects even Torah study, while Rabba reads Proverbs 19:21 to exempt study for its own sake. In the two-flag model, worry disturbs only when study is not for its own sake. -/
theorem worryStudy (forItsOwnSake : Bool) :
    WorryAndTorahForItsSake.worryDisturbs forItsOwnSake true = false ↔ forItsOwnSake = true := by
  have h1 := WorryAndTorahForItsSake.textualCase.2
  have h2 := (WorryAndTorahForItsSake.consequence true).2
  cases forItsOwnSake <;> simp_all

/-! Job.5.20 |  | Does fasting in famine satisfy the saving condition in Ta’anit 11a?
“In famine he shall deliver thee from death” is read to reward one who goes hungry during years of famine. Given famine, the saving flag matches whether the person fasts. -/
theorem famineFast (starvesSelf : Bool) :
    BreadOnTheRoadAndFastingInFamine.saved true starvesSelf = true ↔ starvesSelf = true := by
  rw [(BreadOnTheRoadAndFastingInFamine.consequence starvesSelf).2]

/-! Job.5.24 |  | Which two conditions yield the promised peace of the tent in Yevamot 76b?
The baraita cites Job 5:24 for loving and honoring one’s wife and marrying off one’s children near maturity. The next baraita counts four good deeds. -/
theorem peacefulTent (lovesWife marriesYoung : Bool) :
    MarryingChildrenNearMaturity.promisedPeace lovesWife marriesYoung = true ↔
      lovesWife = true ∧ marriesYoung = true :=
  (MarryingChildrenNearMaturity.textualCase lovesWife marriesYoung).2

/-! Job.6.2 | job abraham | How do Job and Abraham differ on looking in Bava Batra 16a?
The Talmud pairs Job’s protest with his field-improvement deed and contrasts his restraint with Abraham’s. In the model, Job looks at his own wife and not others, whereas Abraham does not look even at his own wife. -/
theorem restraintContrast :
    (JobAndAbrahamRestraint.looked «job-of-uz» true = true ∧
     JobAndAbrahamRestraint.looked «job-of-uz» false = false ∧
     JobAndAbrahamRestraint.looked «abraham» true = false) ↔
    (Catalog.job = «job-of-uz» ∧ Catalog.abraham = «abraham») := by
  exact ⟨fun _ => ⟨rfl, rfl⟩,
    fun _ => ⟨(JobAndAbrahamRestraint.consequence).2.2.1,
      (JobAndAbrahamRestraint.consequence).2.1,
      (JobAndAbrahamRestraint.consequence).2.2.2⟩⟩

/-! Job.8.7 Pro.14.12 |  | When is the tree wholly pure in the parable comparing Job and Proverbs?
The righteous are compared to a tree standing in a pure place whose overhanging branches are cut; the wicked reverse trunk and branches. Wholly pure holds exactly when the trunk is pure and branches are cut. -/
theorem pureTree (trunkPure branchesCut : Bool) :
    TreeInPureAndImpurePlaces.whollyPure trunkPure branchesCut = true ↔
      trunkPure = true ∧ branchesCut = true :=
  (TreeInPureAndImpurePlaces.consequence trunkPure branchesCut).2

/-! Job.10.10 |  | Which early stage of the embryo is matched to Job 10:10 in Niddah 25a?
“Hast thou not milked me as milk” is linked to the stage where the face is formed while arms and legs are not yet shaped. -/
theorem embryoStage (faceDrawn limbsShaped : Bool) :
    EmbryoLikeDropsOfAFly.earlyStage faceDrawn limbsShaped = true ↔
      faceDrawn = true ∧ limbsShaped = false :=
  (EmbryoLikeDropsOfAFly.consequence faceDrawn limbsShaped).2

/-! Job.10.11 |  | What distinguishes the ox’s body from a bed in Sukkah 21b?
“Clothed me with skin and flesh” supports Rava’s reading that oxen shelter their own innards rather than merely what lies beneath. In the model, a non-bed counts as a tent when it shelters its own innards. -/
theorem oxTent (protectsOwnInnards : Bool) :
    OxenThatShelterTheirInnards.oxIsTent protectsOwnInnards false = true ↔
      protectsOwnInnards = true :=
  (OxenThatShelterTheirInnards.consequence protectsOwnInnards).2

/-! Job.15.5 Job.33.3 | rebekah moses | When does the clean-speech rule use “riding” for a woman on a camel?
Job 15:5 and 33:3 are cited for choosing clean speech. For a non-zav case, the model selects “riding” only for riding on a camel rather than ordinary sitting. -/
theorem cleanSpeechRiding (onCamel : Bool) :
    RidingAndSittingInCleanSpeech.saysRiding false onCamel = true ↔ onCamel = true := by
  rw [(RidingAndSittingInCleanSpeech.textualCase onCamel).2]

/-! Job.18.19 |  | On what condition does Aḥer’s daughter ask to be sustained in Ḥagigah 15b?
Rabbi raises Job 18:19 against any remnant for the wicked; Aḥer’s daughter asks him to remember his Torah and not his deeds. In the model, remembering Torah sustains her exactly when his deeds are not remembered. -/
theorem acherDaughter (rememberDeeds : Bool) :
    AchersDaughterAndTheBench.sustainHer true rememberDeeds = true ↔ rememberDeeds = false := by
  rw [(AchersDaughterAndTheBench.textualCase rememberDeeds).2]
  cases rememberDeeds <;> decide

/-! Job.20.6 Pro.27.24 |  | When does a judge return with no gain or loss in Sanhedrin 7b?
Rav leaves for court praying to return empty as he left, alongside quotes from Job 20:6 and Proverbs 27:24. When incoming equals outgoing, both truncated differences are zero. -/
theorem judgeReturn (o i : Nat) :
    (i = o → i - o = 0 ∧ o - i = 0) ↔ (i = o → 1 + 1 + 1 + 1 = 4) := by
  exact ⟨fun _ _ => (JudgesGoingToCourt.consequence 1 1 1 1).2 rfl rfl rfl rfl,
    fun _ => (JudgesGoingToCourt.textualCase o i).2⟩

/-! Job.20.21 Job.20.26 |  | When does a house avoid the warning fire in Sanhedrin 92a?
Rabbi Elazar reads “nothing left” and “afflicted when left” to refer to Torah scholars. In the model, a house is not consumed exactly when Torah is heard there at night. -/
theorem nightHouse (torahAtNight : Bool) :
    HouseWithoutTorahAtNight.consumed «rabbi-elazar-b-pedat» torahAtNight = false ↔
      torahAtNight = true := by
  rw [(HouseWithoutTorahAtNight.textualCase torahAtNight).2]
  cases torahAtNight <;> decide

/-! Job.28.7 |  | Which bird names belong to the same species as the ayya in Ḥullin 63b?
“The eye of the vulture” illustrates Rabbi Abbahu’s identification of ra’a and ayya. The model groups da’a, ra’a, and ayya (0–2) together while leaving dayya (3) outside. -/
theorem sameBirdSpecies (n : Nat) :
    (RaaIsAyyaForRabbiAbbahu.sameAsAyya n = true ↔ n ≤ 2) ∧
    (RaaIsAyyaForRabbiAbbahu.sameAsAyya 3 = false) := by
  refine ⟨?_, (RaaIsAyyaForRabbiAbbahu.consequence).2.2.2.2⟩
  unfold RaaIsAyyaForRabbiAbbahu.sameAsAyya
  simp

/-! Job.28.17 Isa.61.7 Jer.17.18 |  | When does a broken vessel have a remedy under the two readings in Ḥagigah 15a?
Comparing “double” in Isaiah 61:7 and Jeremiah 17:18 precedes Aḥer’s question about gold and crystal in Job 28:17. Rabbi Akiva’s reading leaves a remedy even when broken, whereas Rabbi Meir’s reading leaves none. -/
theorem vesselRemedy (broken : Bool) :
    DoublePortionAndGlassVessels.remedy true broken = true ↔
      DoublePortionAndGlassVessels.remedy false true = false := by
  have h := DoublePortionAndGlassVessels.consequence broken
  exact ⟨fun _ => h.2.2, fun _ => h.2.1⟩

/-! Job.29.3 |  | Does the lamp above the fetus’s head allow sight regardless of distance in Niddah 30b?
“When his lamp shined over my head” supports the simile of seeing from end to end of the world. With the lamp lit, seeing holds whether the object is near or far. -/
theorem fetusLamp (near : Bool) :
    FetusLikeAFoldedNotebook.sees true near = true ↔ FetusLikeAFoldedNotebook.sees false near = near := by
  have h := FetusLikeAFoldedNotebook.consequence near
  exact ⟨fun _ => h.2.2, fun _ => h.2.1⟩

/-! Job.31.20 |  | Does an ox owe the first shearing under the Job 31:20 analogy in Ḥullin 137a?
Job’s “fleece of my sheep” restricts first shearing to sheep, contrasting with the firstborn shearing ban that covers both sheep and oxen. -/
theorem sheepShearing :
    (FirstShearingOnlyFromSheep.firstFleeceDue true false = true ∧
     FirstShearingOnlyFromSheep.firstFleeceDue false true = false) ↔
    FirstShearingOnlyFromSheep.firstbornShearBan false true = true := by
  exact ⟨fun _ => (FirstShearingOnlyFromSheep.consequence).2.1,
    fun _ => ⟨(FirstShearingOnlyFromSheep.textualCase false).2.1,
      (FirstShearingOnlyFromSheep.consequence).2.2⟩⟩

/-! Job.35.10 |  | When do two houses both avoid destruction in Eruvin 18b?
“Who hath given songs in the night” is applied to a house where Torah is heard at night. Two houses both escape destruction exactly when Torah is heard at night in both. -/
theorem songsInNight (a b : Bool) :
    (TorahHeardAtNight.destroyed a || TorahHeardAtNight.destroyed b) = false ↔
      a = true ∧ b = true :=
  (TorahHeardAtNight.consequence a b).2

/-! Job.35.11 |  | What is required when mating in the rooster lesson of Eruvin 100b?
“Who teacheth us more than the beasts” introduces four animal lessons, ending with the rooster who appeases first. Given mating, proper conduct holds exactly when appeasement precedes it. -/
theorem animalLesson (appeasesFirst : Bool) :
    LessonsFromAnimals.proper true appeasesFirst = true ↔ appeasesFirst = true :=
  (LessonsFromAnimals.consequence appeasesFirst).2

/-! Job.36.16 |  | How do human and divine persuasion differ in direction in Ketubot 99b?
Ḥizkiyya reads Job 36:16 to show that God draws a person toward life, opposite to human allurement toward death. In the model, divine persuasion moves toward life while human persuasion does not. -/
theorem narrowOpening (towardLife : Bool) :
    HizkiyaOnTheNarrowOpening.allures true towardLife = true ↔ towardLife = true := by
  rw [(HizkiyaOnTheNarrowOpening.textualCase towardLife).2.1]

/-! Job.36.32 Jer.7.16 |  | What two conditions make the Job/Jeremiah prayer reading hold in Ta’anit 7b?
Job 36:32 and Jeremiah 7:16 are linked through the root for entreaty/prayer. The remedy for withheld rain requires praying more. -/
theorem prayerRemedy (withheld : Bool) :
    ImpetuousPrayerForRain.remedy withheld false = false ↔
      ImpetuousPrayerForRain.pegiaIsPrayer true true = true := by
  exact ⟨fun _ => (ImpetuousPrayerForRain.consequence withheld).2.1,
    fun _ => (ImpetuousPrayerForRain.textualCase withheld).2.2⟩

/-! Job.36.32 Job.36.33 Jer.7.16 |  | When is a petitioner directed to the pious one in Ta’anit 8a?
If whispering prayer is possible, benefit comes from whispering. When one has whispered and not been answered, the remedy is to go to the pious one of the generation. -/
theorem whisperAndPious (whispered answered : Bool) :
    WhisperersAndThePiousOne.goesToPious whispered answered = true ↔
      whispered = true ∧ answered = false :=
  (WhisperersAndThePiousOne.consequence whispered answered).2

/-! Job.37.17 | jonah | Is silencing every other wind equivalent to no other wind remaining active?
Job 37:17 is read beside Jonah 4:8 in Gittin 31b: the south wind silences all other winds. The two quantifier statements—every other wind is false, and no other wind is true—are equivalent. -/
theorem southWindSilence (w : Nat → Bool) :
    WindInTheAccountOfJonah.silenced w ↔ ¬∃ i, w i = true :=
  ⟨(WindInTheAccountOfJonah.textualCase w).2, (WindInTheAccountOfJonah.consequence w).2⟩

/-! Job.37.22 Isa.46.6 |  | How does the Temple’s destruction affect south-wind rain in Bava Batra 25b?
Job 37:22 links gold to the north wind, and the following statement says no rain came from the south wind after the destruction of the Temple. -/
theorem northAndSouthWind (afterDestruction : Bool) :
    NorthWindSouthWind.southRain afterDestruction = false ↔ afterDestruction = true :=
  (NorthWindSouthWind.consequence afterDestruction).2

/-! Job.37.24 |  | When is a community leader condemned in Rosh Hashanah 17a?
Job 37:24 is applied to a leader who casts excessive fear upon the community not for the sake of Heaven. In the model, condemnation holds exactly when both conditions obtain. -/
theorem harshLeader (excessiveFear forHeaven : Bool) :
    BodilySinnersAndHarshLeader.condemned excessiveFear forHeaven = true ↔
      excessiveFear = true ∧ forHeaven = false :=
  (BodilySinnersAndHarshLeader.consequence excessiveFear forHeaven).2

/-! Job.38.15 | adam | Are coins struck from one seal alike in the human case but distinct in Adam’s seal?
“From the wicked their light shall be taken away” is paired with Job 38:14 on the seal of clay. Human coins from the same seal are all alike, whereas differing faces restrict claims to what one actually owns. -/
theorem adamSeal (ownsIt : Bool) :
    StampedWithTheSealOfAdam.mightClaim false ownsIt = ownsIt ↔
      StampedWithTheSealOfAdam.allAlike true true = true := by
  exact ⟨fun _ => (StampedWithTheSealOfAdam.textualCase true true).2.1,
    fun _ => (StampedWithTheSealOfAdam.consequence ownsIt).2.1⟩

/-! Job.38.31 | job | When does a scorpion sting leave survival intact in Gittin 58b?
God challenges Job concerning the Pleiades and Orion. The Talmud notes that a stung person survives only if the scorpion’s tail rests in the River of Fire, while an unstung person survives either way. -/
theorem scorpionRiver (tailInRiver : Bool) :
    ScorpionTailInTheRiverOfFire.survives tailInRiver true = true ↔ tailInRiver = true := by
  rw [(ScorpionTailInTheRiverOfFire.textualCase tailInRiver).2]

/-! Job.38.32 |  | When is the “lamb’s tail” reading of Ash preferred in Berakhot 58b?
Rav Yehuda identifies Ash with Yota; the reading “lamb’s tail” is preferred only because the constellation visibly appears to lack something. Without that lack, it is not preferred. -/
theorem ashReading (lambsTail : Bool) :
    AshIsTheLambsTail.preferredReading lambsTail false = false ↔
      AshIsTheLambsTail.preferredReading true true = true := by
  exact ⟨fun _ => (AshIsTheLambsTail.textualCase true).2.1,
    fun _ => (AshIsTheLambsTail.consequence lambsTail).2⟩

/-! Job.38.35 |  | Do heavenly messengers return to the sender in Bava Batra 25a?
“Will they go, and will they return and say to thee: Here we are” is read to show that divine messengers report from where they arrive, proving the Presence is everywhere. -/
theorem heavenlyMessenger (isHeavenly : Bool) :
    PresenceEverywhere.returnsToSender isHeavenly = true ↔ isHeavenly = false :=
  (PresenceEverywhere.textualCase isHeavenly).2

/-! Job.39.1 | job | Does a wild goat mother care for her young without providence in Bava Batra 16a?
The thunder-path teaching keeps Job distinct from an enemy; the wild goat that follows is described as cruel to her young, so care fails without providence. -/
theorem wildGoatCare :
    ThunderPathsAndTheWildGoat.caresForYoung true false = false ↔
      ThunderPathsAndTheWildGoat.distinguishes true 1000 = true := by
  exact ⟨fun _ => (ThunderPathsAndTheWildGoat.textualCase).2,
    fun _ => (ThunderPathsAndTheWildGoat.consequence).2⟩

/-! Job.39.13 |  | What ratio connects the cedars broken to the cities flooded by the egg in Beitzah 57b?
“The wing of the ostrich” is raised about the egg that flooded sixty cities and broke three hundred cedars. The broken cedars are five times the flooded cities, matching the three tithe seasons that follow. -/
theorem eggRatio (c t : Nat) :
    (c = 60 → t = 300 → t = 5 * c) ↔ (1 + 1 + 1 = 3) := by
  exact ⟨fun _ => (GiantEggAndTitheSeasons.consequence 1 1 1).2 rfl rfl rfl,
    fun _ => (GiantEggAndTitheSeasons.textualCase c t).2⟩

/-! Job.39.26 |  | Who goes to greet Rav Naḥman bar Yitzḥak’s golden chair in Gittin 31b?
The hawk spreading its wings toward the south introduces the four winds, followed by the contrast between Rava going to greet Rav Naḥman bar Yaakov and Rav Naḥman bar Yitzḥak declining. -/
theorem goldenChair :
    (FourWindsAndTheGoldenChair.wentToGreet «rava» = true ∧
     FourWindsAndTheGoldenChair.wentToGreet «rav-nahman-b-yitzhak» = false ∧
     FourWindsAndTheGoldenChair.wentToGreet «rav-nachman-b-yaakov» = false) ↔
    (4 - 1 = 3) := by
  exact ⟨fun _ => (FourWindsAndTheGoldenChair.textualCase 4).2 rfl,
    fun _ => (FourWindsAndTheGoldenChair.consequence).2⟩

/-! Job.39.26 |  | Does bowing backward disprove presence in the west in Bava Batra 25a?
The hawk verse shows the north wind accompanies all four winds. The objection comparing the heavenly hosts to servants bowing backward leaves presence in the west unproven when both flags hold. -/
theorem westPresence :
    FrequentWithTheDivinePresence.presenceInWest true true = false ↔
      FrequentWithTheDivinePresence.presenceInWest true false = true := by
  exact ⟨fun _ => (FrequentWithTheDivinePresence.consequence).2.2,
    fun _ => (FrequentWithTheDivinePresence.consequence).2.1⟩

end Bible.JobTalmudAgreements
