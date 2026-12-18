import VerifiedTalmud.GuardedForMeNotForAnotherMaster
import VerifiedTalmud.NegligenceAndAtonement
import VerifiedTalmud.NewMoonEightVerses
import VerifiedTalmud.WhichPortionIsShekalim
import VerifiedTalmud.MorningLambOppositeTheSun
import VerifiedTalmud.TwoLibationsWaterAndWine
import VerifiedTalmud.HinOfTwelveLogForLibations
import VerifiedTalmud.GoatForUnknownSin
import VerifiedTalmud.TwoLoavesLeftOvernight
import VerifiedTalmud.PriestsAndTheShofar

import VerifiedTalmud.RavaAndTheTempleObjection
import VerifiedTalmud.ShofarotCompletion
import VerifiedTalmud.ShofarSourcesAndSkill
import VerifiedTalmud.BetrothedJointAuthority
import VerifiedTalmud.BondBetweenVowAndOath
import VerifiedTalmud.LastBetrothedAnnulsEarlierVows
import VerifiedTalmud.OnceOutOfTheFathersAuthority
import VerifiedTalmud.SilentToAnnoyAndSilentToRatify
import VerifiedTalmud.FatherAndHusbandOfTheBetrothedGirl
import VerifiedTalmud.BalaamRewardAndCamel

import VerifiedTalmud.ConvertGirlUnderThreeYears
import VerifiedTalmud.PinchasAgeCutoff
import VerifiedTalmud.HornsAndHoovesFromGoats
import VerifiedTalmud.ShetachRestoredImpurity
import VerifiedTalmud.PeopleAreCalledAdam
import VerifiedTalmud.AgilAndKumaz
import VerifiedTalmud.TempleUpkeepCalledAnOffering
import VerifiedTalmud.UntoTheLordExcludesTempleUpkeep
import VerifiedTalmud.OneLeviteLambForManyDonkeys
import VerifiedTalmud.SpiritThatEnteredTheHusband

import VerifiedTalmud.LeviAndHiyyaOnTheDrivenOutInhabitants
import VerifiedTalmud.LaunderingBeforeOthersLives
import VerifiedTalmud.KarpefBetweenTwoTowns
import VerifiedTalmud.OpenSpaceAroundLeviteCities
import VerifiedTalmud.ThirdLoafAndCityLimits
import VerifiedTalmud.AvengerBeforeTrial
import VerifiedTalmud.NeitherEnemyNorFriendToJudge
import VerifiedTalmud.MothersOfHighPriests
import VerifiedTalmud.RefugeThreeOutcomes
import VerifiedTalmud.LeviteExiledDistrictToDistrict

import VerifiedTalmud.NoExecutionOnShabbat
import VerifiedTalmud.DaughtersOfZelophehadAdvised

namespace Bible.RefugeAgreements
open Talmud Talmud.Catalog

/-! Num.28.2 |  | Must the daily lamb be guarded beforehand?
“Offer ye my oblation … in their due seasons.” The verse means “to me” and not to another master. Only setting the animal aside for an idol disqualifies it. -/
theorem guarded (guarded forIdol : Bool) :
    GuardedForMeNotForAnotherMaster.unfitFinal guarded forIdol = true ↔ forIdol = true := by
  have k := (GuardedForMeNotForAnotherMaster.consequence guarded).2
  revert k; cases guarded <;> cases forIdol <;> decide

/-! Num.28.2 |  | When is negligence feared?
On the view concerned with negligence, it is feared only for an offering that does not atone for those who fund it. -/
theorem negligence (atonesForThem : Bool) :
    NegligenceAndAtonement.negligenceFeared true atonesForThem = true ↔ atonesForThem = false :=
  (NegligenceAndAtonement.textualCase atonesForThem).2

/-! Num.28.2 Num.28.15 |  | Which communal offerings come from the chamber?
The bull for an unwitting communal sin and the goats for idol worship are both included. Neither is excluded unless both are absent. -/
theorem chamber (communalBull idolatryGoats : Bool) :
    NegligenceAndAtonement.fromChamber communalBull idolatryGoats = false ↔ communalBull = false ∧ idolatryGoats = false :=
  (NegligenceAndAtonement.consequence communalBull idolatryGoats).2

/-! Num.28.2 Num.28.9 Num.28.11 |  | How are the verses of the reading divided?
The opening passage has eight verses. Removing three and three leaves two exactly when the passage has eight. -/
theorem eightVerses (v : Nat) : v - 3 - 3 = 2 ↔ v = 8 :=
  ⟨fun h => by omega, (NewMoonEightVerses.textualCase v).2⟩

/-! Num.28.9 Num.28.11 |  | Does the Shabbat passage with the New Moon make seven?
The Shabbat passage has two verses. With seven read, the New Moon passage has five. -/
theorem newMoon (m : Nat) : 7 = 2 + m ↔ m = 5 :=
  ⟨fun h => by omega, fun h => (NewMoonEightVerses.consequence 7 2 m).2 rfl rfl h⟩

/-! Num.28.2 Exo.30.12 |  | Which portion is read for the shekels?
Rav reads “my oblation and my bread,” Shmuel “a price for their souls.” Rav’s reading is explained only with Rabbi Tavi’s help. -/
theorem shekalim (tavi : Bool) : WhichPortionIsShekalim.explained false tavi = true ↔ tavi = true :=
  (WhichPortionIsShekalim.consequence tavi).2

/-! Num.28.3 Num.28.4 |  | Where is the morning lamb slaughtered?
“One you shall offer in the morning, and the other in the evening.” The lambs face the sun. The lamb is opposite exactly when the sun’s side and the slaughter side agree. -/
theorem morningLamb (sunInEast slaughterOnWest : Bool) :
    MorningLambOppositeTheSun.opposite sunInEast slaughterOnWest = true ↔ sunInEast = slaughterOnWest := by
  have k := MorningLambOppositeTheSun.textualCase.2
  have k' := (MorningLambOppositeTheSun.consequence sunInEast).2
  revert k k'; cases sunInEast <;> cases slaughterOnWest <;> decide

/-! Num.28.7 Num.29.31 |  | How many libations does the doubled word teach?
The doubled phrase for pouring teaches two libations, one of water and one of wine. -/
theorem libations (n : Nat) : n = TwoLibationsWaterAndWine.libationCount ↔ n = 2 :=
  ⟨(TwoLibationsWaterAndWine.consequence n).2, fun h => by subst h; rfl⟩

/-! Num.28.14 Exo.30.31 |  | How many log are in a hin?
Half a hin for a calf, a third for a ram, a fourth for a lamb. The letters of “this” in “holy unto me” add to twelve, the log in a hin. -/
theorem hin :
    HinOfTwelveLogForLibations.zayin + HinOfTwelveLogForLibations.heLetter = HinOfTwelveLogForLibations.hin ↔
      HinOfTwelveLogForLibations.hin / 4 = 3 :=
  ⟨fun _ => HinOfTwelveLogForLibations.textualCase.2.2.2, fun _ => HinOfTwelveLogForLibations.consequence.2⟩

/-! Num.28.15 |  | Which sin does the New Moon goat cover?
“A buck goat also shall be offered to the Lord for a sin.” It atones for a sin known to God alone, with no awareness before or after. -/
theorem unknownSin (knownBefore knownAfter : Bool) :
    GoatForUnknownSin.covered knownBefore knownAfter = true ↔ knownBefore = false ∧ knownAfter = false :=
  (GoatForUnknownSin.textualCase knownBefore knownAfter).2

/-! Num.28.26 |  | May leftover loaves be burned on the festival?
The day of firstfruits is “venerable and holy.” Consecrated food is not burned on a festival. It is burned now unless both hold. -/
theorem loaves (festival holy : Bool) :
    TwoLoavesLeftOvernight.burnNow festival holy = false ↔ festival = true ∧ holy = true := by
  have k := (TwoLoavesLeftOvernight.textualCase holy).2
  revert k; cases festival <;> cases holy <;> decide

/-! Num.28.26 |  | Why do the loaves wait overnight?
Lambs may still become available, and the Sages decreed waiting. The loaves wait only when both hold. -/
theorem overnight (sheepMayCome decree : Bool) :
    TwoLoavesLeftOvernight.waitForSheep sheepMayCome decree = true ↔ sheepMayCome = true ∧ decree = true := by
  have k := (TwoLoavesLeftOvernight.consequence decree).2
  revert k; cases sheepMayCome <;> cases decree <;> decide

/-! Num.29.1 Num.10.10 |  | Are the priests obligated in the shofar?
It is “the day of the sounding and of trumpets.” A group is obligated if it takes part in the Jubilee commandment or a teaching says so explicitly. -/
theorem shofar (inJubilee taught : Bool) :
    PriestsAndTheShofar.obligated inJubilee taught = true ↔ inJubilee = true ∨ taught = true := by
  have k := (PriestsAndTheShofar.consequence taught).2
  revert k; cases inJubilee <;> cases taught <;> decide

/-! Num.29.1 Lev.23.24 |  | Does the Temple exception change the rule?
A rule keyed to the sabbath alone and one that excepts the Temple differ exactly on the sabbath in the Temple. -/
theorem temple (sabbath temple : Bool) :
    RavaAndTheTempleObjection.blanket sabbath ≠ RavaAndTheTempleObjection.localRule sabbath temple ↔ sabbath = true ∧ temple = true :=
  (RavaAndTheTempleObjection.textualCase sabbath temple).2

/-! Num.29.1 Lev.23.24 |  | Can a ban on labor alone reproduce the day rule?
Conditioning on labor matches the day rule exactly when it is not the sabbath or the act is labor. -/
theorem labor (sabbath labor : Bool) : (sabbath && labor) = sabbath ↔ sabbath = false ∨ labor = true :=
  (RavaAndTheTempleObjection.consequence sabbath labor).2

/-! Num.29.1 |  | Is this verse said with the Shofarot?
Rabbi Yose says it with the Shofarot. Rabbi Yehuda omits it. -/
theorem shofarot (yoseView withShofarot : Bool) :
    ShofarotCompletion.said yoseView withShofarot = true ↔ yoseView = true ∧ withShofarot = true :=
  (ShofarotCompletion.textualCase yoseView withShofarot).2

/-! Num.29.1 |  | Is blowing the shofar labor?
It is an act of skill and not labor. An act is not labor exactly when it is skill. -/
theorem skill (s : Bool) : ShofarSourcesAndSkill.labor s = false ↔ s = true :=
  (ShofarSourcesAndSkill.consequence s).2

/-! Num.30.7 Num.30.4 |  | Who annuls the vows of a betrothed girl?
“If she have a husband, and shall vow any thing.” Her father and her betrothed annul together. -/
theorem jointly (father fiance : Bool) :
    BetrothedJointAuthority.annul father fiance = true ↔ father = true ∧ fiance = true :=
  (BetrothedJointAuthority.joint father fiance).2.2.2

/-! Num.30.7 Num.30.3 |  | Is the bond a vow or an oath?
For Rava the bond stands between vow and oath. Said in vow language it is a vow and in oath language an oath. -/
theorem bond (oathLanguage : Bool) : BondBetweenVowAndOath.kind true 1 oathLanguage = 2 ↔ oathLanguage = false := by
  have k := BondBetweenVowAndOath.consequence.2
  revert k; cases oathLanguage <;> decide

/-! Num.30.7 |  | Does the last betrothed annul earlier vows?
“Her vows upon her” means vows made before this betrothal. Unless she was once on her own, the last betrothed annuls them. -/
theorem lastBetrothed (wentOut : Bool) : LastBetrothedAnnulsEarlierVows.annulBy wentOut = true ↔ wentOut = false := by
  have k := (LastBetrothedAnnulsEarlierVows.textualCase wentOut).2
  revert k; cases wentOut <;> decide

/-! Num.30.10 |  | Who is outside both authorities?
“The widow, and she that is divorced, shall fulfill whatsoever they vow.” They are outside the authority of father and husband. -/
theorem widow (fromFather fromHusband : Bool) :
    OnceOutOfTheFathersAuthority.excluded fromFather fromHusband = true ↔ fromFather = true ∧ fromHusband = true :=
  (OnceOutOfTheFathersAuthority.textualCase fromFather fromHusband).2

/-! Num.30.10 |  | When does her vow stand once she has left her father?
Once she has left, the father can no longer annul. Her vow stands when her husband no longer holds it. -/
theorem stands (husbandAlive : Bool) :
    OnceOutOfTheFathersAuthority.vowStands true husbandAlive = true ↔ husbandAlive = false :=
  (OnceOutOfTheFathersAuthority.consequence husbandAlive).2

/-! Num.30.15 |  | Does silence ratify a vow?
“If the husband hearing it hold his peace … she shall fulfill.” Silence ratifies unless it is meant to annoy. -/
theorem silence (silent toAnnoy : Bool) :
    SilentToAnnoyAndSilentToRatify.ratified silent toAnnoy = true ↔ silent = true ∧ toAnnoy = false := by
  have k := SilentToAnnoyAndSilentToRatify.textualCase.2
  have k' := (SilentToAnnoyAndSilentToRatify.consequence toAnnoy).2
  revert k k'; cases silent <;> cases toAnnoy <;> decide

/-! Num.30.17 |  | Who nullifies the vows of a girl in her father’s house?
The laws stand “between the father and the daughter.” For a betrothed girl, father and husband nullify together. -/
theorem fatherAndHusband (father husband : Bool) :
    FatherAndHusbandOfTheBetrothedGirl.bothNullify true father husband = true ↔ father = true ∧ husband = true := by
  have k := (FatherAndHusbandOfTheBetrothedGirl.textualCase father).2
  revert k; cases father <;> cases husband <;> decide

/-! Num.30.17 |  | Who nullifies for a married woman?
For a married woman the husband alone acts. -/
theorem husbandAlone (father husband : Bool) :
    FatherAndHusbandOfTheBetrothedGirl.bothNullify false father husband = true ↔ husband = true := by
  rw [(FatherAndHusbandOfTheBetrothedGirl.consequence father husband).2]

/-! Num.31.8 Num.31.16 | balaam | Did Balaam gain by his journey?
“Balaam also the son of Beer they killed with the sword.” He sought payment and lost his life. Gaining nothing while losing can never leave a net gain. -/
theorem camel (initial ambition loss : Nat) : BalaamRewardAndCamel.gain initial ambition 0 loss ↔ False :=
  ⟨(BalaamRewardAndCamel.textualCase initial ambition loss).2, False.elim⟩

/-! Num.31.8 | balaam | When does a partial acquisition improve the stock?
For a count of items within what was sought and what was held, there is a gain exactly when the loss is smaller than what was taken. -/
theorem partialGain (initial wanted taken loss : Nat) (h₁ : taken ≤ wanted) (h₂ : loss ≤ initial) :
    BalaamRewardAndCamel.gain initial wanted taken loss ↔ loss < taken :=
  (BalaamRewardAndCamel.consequence initial wanted taken loss).2 h₁ h₂

/-! Num.31.18 | phinehas | Does a convert disqualify the girl?
“The girls, and all the women that are virgins save for yourselves.” On Rabbi Yehuda’s view a convert disqualifies by intercourse. -/
theorem convert (convert yehudaView : Bool) :
    ConvertGirlUnderThreeYears.disqualifies convert yehudaView = true ↔ convert = true ∧ yehudaView = true := by
  have k := (ConvertGirlUnderThreeYears.textualCase yehudaView).2
  revert k; cases convert <;> cases yehudaView <;> decide

/-! Num.31.18 | phinehas | Which day is the last below the cutoff?
Counting the third birthday as an actual day, exactly one day passes the age test while its successor fails it: the birthday itself. -/
theorem cutoff (birthday elapsed : Nat) :
    (PinchasAgeCutoff.below birthday elapsed ∧ ¬ PinchasAgeCutoff.below birthday (elapsed + 1)) ↔ elapsed = birthday :=
  (PinchasAgeCutoff.consequence birthday elapsed).2

/-! Num.31.20 |  | Are vessels from animals and birds alike?
“Of the skins, or hair of goats, or of wood, shall be purified.” Vessels from beasts are included and from birds excluded. -/
theorem goats (fromBeast fromBird : Bool) :
    HornsAndHoovesFromGoats.susceptible fromBeast fromBird = true ↔ fromBeast = true ∧ fromBird = false := by
  have k := (HornsAndHoovesFromGoats.textualCase fromBird).2
  have k' := (HornsAndHoovesFromGoats.consequence fromBeast).2
  revert k k'; cases fromBeast <;> cases fromBird <;> decide

/-! Num.31.22 Num.31.23 |  | Does remaking a metal vessel restore its impurity?
“Gold, and silver, and brass, and iron, and lead, and tin.” Shimon ben Shetaḥ restored impurity to remade vessels. Two vessels with the same remaking differ exactly when they were remade and their former states differ. -/
theorem restored (a b r : Bool) :
    ¬ (ShetachRestoredImpurity.restored a r ↔ ShetachRestoredImpurity.restored b r) ↔ r = true ∧ a ≠ b :=
  (ShetachRestoredImpurity.consequence a b r).2

/-! Num.31.46 Ezk.34.31 |  | Who is called man?
Ezechiel says “the flocks of my pasture are men.” Israel is called man, and elsewhere the word only excludes animals. -/
theorem adam (israel excludesAnimals : Bool) :
    PeopleAreCalledAdam.calledAdam israel excludesAnimals = true ↔ israel = true ∨ excludesAnimals = true := by
  have k := (PeopleAreCalledAdam.textualCase excludesAnimals).2
  have k' := PeopleAreCalledAdam.consequence.2
  revert k k'; cases israel <;> cases excludesAnimals <;> decide

/-! Num.31.50 |  | How many ornaments remain besides the last two?
Douay lists “garters and tablets, rings and bracelets, and chains.” The Talmud explains the last two words. Three others remain of five. -/
theorem ornaments (k : Nat) : k + 2 = AgilAndKumaz.listedOrnaments ↔ k = 3 :=
  ⟨(AgilAndKumaz.textualCase k).2, fun h => by subst h; rfl⟩

/-! Num.31.50 |  | Which ornament was lewd?
Read by its acronym, the kumaz alone is the lewd item, whether or not the Targum is relied on. -/
theorem kumaz (isKumaz byTargum : Bool) : AgilAndKumaz.lewdItem isKumaz byTargum true = true ↔ isKumaz = true := by
  have k := (AgilAndKumaz.consequence byTargum true).2
  revert k; cases isKumaz <;> cases byTargum <;> decide

/-! Num.31.50 |  | Are Temple upkeep gifts called an offering?
They are offered “as gifts to the Lord.” For Temple upkeep the gift is called an offering only on Rabbi Shimon’s view. -/
theorem upkeep (shimonView : Bool) : TempleUpkeepCalledAnOffering.calledOffering shimonView true = true ↔ shimonView = true :=
  (TempleUpkeepCalledAnOffering.textualCase shimonView).2

/-! Num.31.50 Lev.1.2 |  | Why does the verse add “unto the Lord”?
Temple upkeep items are called an offering. The added words limit liability to what is for the altar. -/
theorem untoTheLord (lordsWord forAltar : Bool) :
    UntoTheLordExcludesTempleUpkeep.included lordsWord forAltar = true ↔ (lordsWord = true → forAltar = true) := by
  have k := UntoTheLordExcludesTempleUpkeep.textualCase.2
  have k' := UntoTheLordExcludesTempleUpkeep.consequence.2
  revert k k'; cases lordsWord <;> cases forAltar <;> decide

/-! Num.3.46 Num.3.47 |  | Why did the lambs need no surplus count?
Scripture counted a surplus among the people but not among the animals. -/
theorem surplus (inHumans inAnimals : Bool) :
    OneLeviteLambForManyDonkeys.excessListed inHumans inAnimals = true ↔ inHumans = true ∧ inAnimals = false :=
  (OneLeviteLambForManyDonkeys.textualCase inHumans inAnimals).2

/-! Num.32.1 | reuben gad | Who had many cattle?
“The sons of Ruben and Gad had many flocks of cattle.” Both are said to have had them. -/
theorem cattle (reuben gad : Bool) :
    OneLeviteLambForManyDonkeys.manyCattle reuben gad = true ↔ reuben = true ∧ gad = true :=
  (OneLeviteLambForManyDonkeys.consequence reuben gad).2

/-! Num.32.22 Num.5.14 |  | When may the husband warn his wife?
Before the land is subdued, “then shall you be blameless.” Warning needs a spirit to have entered the husband, and the woman to be his wife. -/
theorem warn (spiritEntered wife : Bool) :
    SpiritThatEnteredTheHusband.mayWarn spiritEntered wife = true ↔ spiritEntered = true ∧ wife = true := by
  have k := (SpiritThatEnteredTheHusband.textualCase wife).2
  revert k; cases spiritEntered <;> cases wife <;> decide

/-! Num.33.55 Num.33.56 |  | Who opens with the following verse?
Rabbi Levi opens with “as nails in your eyes,” and Rabbi Ḥiyya with the next verse, “whatsoever I had thought to do to them.” The verse after Rabbi Levi’s belongs to Rabbi Ḥiyya. -/
theorem nextVerse :
    LeviAndHiyyaOnTheDrivenOutInhabitants.introducer (LeviAndHiyyaOnTheDrivenOutInhabitants.leviVerse + 1) = «rabbi-chiyya» ↔ True :=
  ⟨fun _ => trivial, fun _ => by
    rw [← LeviAndHiyyaOnTheDrivenOutInhabitants.consequence.2]
    exact LeviAndHiyyaOnTheDrivenOutInhabitants.textualCase.2.2⟩

/-! Num.35.3 |  | Does laundering come before others’ lives?
The suburbs are “for their cattle and beasts.” Rabbi Yosei gives the townspeople’s laundering precedence over others’ drinking. -/
theorem laundering (citizensLaunder othersDrink : Bool) :
    LaunderingBeforeOthersLives.launderingFirst citizensLaunder othersDrink = true ↔ citizensLaunder = true ∨ othersDrink = false := by
  have k := (LaunderingBeforeOthersLives.textualCase othersDrink).2
  revert k; cases citizensLaunder <;> cases othersDrink <;> decide

/-! Num.35.4 |  | Which towns have a karpef?
Rabbi Meir gives every town a karpef. The Sages give one only between two towns. -/
theorem karpef (meir betweenTwo : Bool) :
    KarpefBetweenTwoTowns.karpefFor meir betweenTwo = true ↔ meir = true ∨ betweenTwo = true := by
  have k := (KarpefBetweenTwoTowns.textualCase betweenTwo).2
  revert k; cases meir <;> cases betweenTwo <;> decide

/-! Num.35.4 Num.35.5 |  | How wide are the fields beyond the open space?
The suburbs reach “a thousand paces” and the bounds two thousand cubits. With a thousand of open space, the fields are a thousand wide. -/
theorem fields (openSpace : Nat) (h : openSpace ≤ 2000) :
    OpenSpaceAroundLeviteCities.fieldsWidth 2000 openSpace = 1000 ↔ openSpace = 1000 :=
  ⟨fun e => by unfold OpenSpaceAroundLeviteCities.fieldsWidth at e; omega,
   fun e => by subst e; exact OpenSpaceAroundLeviteCities.textualCase.2⟩

/-! Num.35.4 Num.35.5 |  | How do the two measures relate?
Take two thousand and one thousand cubits as stated. With two thousand outer, a thousand remain exactly when the inner is a thousand. -/
theorem limits (inner : Nat) : 2000 - inner = 1000 ↔ inner = 1000 :=
  ⟨fun h => by omega, fun h => ((ThirdLoafAndCityLimits.consequence 2000 inner).2 rfl h).2⟩

/-! Num.35.5 |  | Is the third loaf impure?
It is impure exactly when a verse supports its impurity, as Rabbi Akiva supplied. -/
theorem thirdLoaf (hasVerse : Bool) : ThirdLoafAndCityLimits.impure hasVerse = true ↔ hasVerse = true :=
  (ThirdLoafAndCityLimits.textualCase hasVerse).2

/-! Num.35.12 |  | May the avenger kill before trial?
The kinsman “may not have power to kill him, until he stand before the multitude.” Without a trial he may not. -/
theorem avenger (stoodTrial : Bool) : AvengerBeforeTrial.mayKill stoodTrial = false ↔ stoodTrial = false :=
  (AvengerBeforeTrial.textualCase stoodTrial).2

/-! Num.35.22 Num.35.23 |  | Who may judge the case?
The killing was “without hatred and enmity.” An enemy is disqualified, and by reasoning a friend too. Only one who is neither is fit. -/
theorem enemy (enemy friend : Bool) :
    NeitherEnemyNorFriendToJudge.disqualified enemy friend = true ↔ enemy = true ∨ friend = true := by
  have k := (NeitherEnemyNorFriendToJudge.textualCase friend).2
  have k' := (NeitherEnemyNorFriendToJudge.consequence enemy).2
  revert k k'; cases enemy <;> cases friend <;> decide

/-! Num.35.25 Num.35.28 |  | Why do the mothers of high priests provide?
The fugitive abides “until the death of the high priest.” A mother provides when her son is high priest and an exile depends on his death. -/
theorem mothers (sonIsHighPriest exileAlive : Bool) :
    MothersOfHighPriests.mothersProvide sonIsHighPriest exileAlive = true ↔ sonIsHighPriest = true ∧ exileAlive = true := by
  have k := (MothersOfHighPriests.textualCase exileAlive).2
  revert k; cases sonIsHighPriest <;> cases exileAlive <;> decide

/-! Num.35.25 Num.35.11 |  | Does every killer flee first?
“The innocent shall be … brought back … into the city, to which he had fled.” Intentional and unintentional killers both go first to a city of refuge. -/
theorem flee (a b : Bool) : RefugeThreeOutcomes.flees a = RefugeThreeOutcomes.flees b ↔ True :=
  ⟨fun _ => trivial, fun _ => (RefugeThreeOutcomes.textualCase a b).2⟩

/-! Num.35.25 |  | How many outcomes does the trial have?
The baraita lists three outcomes, numbered from zero. -/
theorem outcomes (v : Nat) : v < 3 ↔ v = 0 ∨ v = 1 ∨ v = 2 :=
  ⟨(RefugeThreeOutcomes.consequence v).2, fun h => by omega⟩

/-! Num.35.28 |  | Where is a Levite exiled?
A Levite goes from district to district, and his own district absorbs him when he was exiled within it. -/
theorem levite (levite within : Bool) :
    LeviteExiledDistrictToDistrict.ownDistrictAbsorbs levite within = true ↔ levite = true ∧ within = true :=
  (LeviteExiledDistrictToDistrict.textualCase levite within).2

/-! Num.35.28 |  | Does the city absorb one who kills again?
“The fugitive ought to have stayed in the city.” A city that already absorbed him absorbs him again if he kills there. -/
theorem again (absorbed killedAgain : Bool) :
    LeviteExiledDistrictToDistrict.cityAbsorbsAgain absorbed killedAgain = true ↔ absorbed = true ∧ killedAgain = true :=
  (LeviteExiledDistrictToDistrict.consequence absorbed killedAgain).2

/-! Num.35.29 Exo.35.3 |  | What does “in all your dwellings” teach?
Shabbat is a personal duty, binding everywhere anyway. The phrase is needed for something else exactly when it would otherwise add a place. -/
theorem dwellings (everywhereAnyway : Bool) :
    NoExecutionOnShabbat.habitationsNeeded true everywhereAnyway = true ↔ everywhereAnyway = true := by
  rw [(NoExecutionOnShabbat.textualCase everywhereAnyway).2]

/-! Num.35.29 Exo.31.14 |  | Does the court execute on the sabbath?
“These things shall be … for an ordinance in all your dwellings” refers to the court. If kindling is forbidden, the court does not execute. -/
theorem execution (kindling : Bool) :
    NoExecutionOnShabbat.courtExecutesOnShabbat true kindling = true ↔ kindling = false := by
  have h := (NoExecutionOnShabbat.consequence kindling).2
  revert h; cases kindling <;> decide

/-! Num.36.6 | zelophehad | Were the daughters of Salphaad bound to their tribe?
“Let them marry to whom they will, only so that it be to men of their own tribe.” Any tribe was permitted. Marrying a fitting husband was advice. -/
theorem advised (sameTribe fitting : Bool) :
    DaughtersOfZelophehadAdvised.status sameTribe fitting = 2 ↔ fitting = true := by
  have k := (DaughtersOfZelophehadAdvised.consequence sameTribe).2
  revert k; cases sameTribe <;> cases fitting <;> decide

end Bible.RefugeAgreements
