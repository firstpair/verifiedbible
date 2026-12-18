import VerifiedTalmud.FoxFromTheHolyOfHolies
import VerifiedTalmud.CollectionByAFitPriestInVestments
import VerifiedTalmud.PresenceNeedsTwentyTwoThousand
import VerifiedTalmud.CarryingAsTheKohathitesDid
import VerifiedTalmud.VesselsMosesMade
import VerifiedTalmud.HeightOfTheAltarAndTheCurtains
import VerifiedTalmud.AkivaAndTheTwoNaziriteExclusions
import VerifiedTalmud.NaziriteshipForSlavesNotGentiles
import VerifiedTalmud.NaziriteFloggedAfterHisDays
import VerifiedTalmud.NaziriteMayBenefitFromWine

import VerifiedTalmud.NaziritePortionsCombine
import VerifiedTalmud.MetMitzvaBurialAndShabbat
import VerifiedTalmud.SuddenlyUnexpectedlyNazirite
import VerifiedTalmud.TwoHairsLeftAfterShaving
import VerifiedTalmud.CountingFromOfferingsOrShaving
import VerifiedTalmud.ThatDayExclusions
import VerifiedTalmud.WifesNaziriteSinOfferingHaKappar
import VerifiedTalmud.ImpurityAtTheStartMiddleAndEndOfTheTerm
import VerifiedTalmud.NaziritesRamNotMostSacred
import VerifiedTalmud.NaziritesRamGeneralAndParticular

import VerifiedTalmud.ConsecratorAndAtoned
import VerifiedTalmud.PriestWhoDoesNotAscendThePlatform
import VerifiedTalmud.CupsOfThePrincesRepeated
import VerifiedTalmud.JoiningInTheSpoonByTorahLaw
import VerifiedTalmud.VesselJoinsItsContentsForTheSacred
import VerifiedTalmud.LampsFacingTheMiddleLamp
import VerifiedTalmud.SongIndispensableLikeAtonement
import VerifiedTalmud.MinorityImpureOnBothPassovers
import VerifiedTalmud.MosesAtTheFirstPesachWarnsOfTheSecond
import VerifiedTalmud.ImpureFromACreepingAnimalAndThePaschalLamb

import VerifiedTalmud.ImpureOnTheSeventhDayBeforePassover
import VerifiedTalmud.AkivaSharedPhrase
import VerifiedTalmud.SecondPesachRepairsTheFirst
import VerifiedTalmud.WomenAndTheSecondPesach
import VerifiedTalmud.BlastAndTeruaAsOne
import VerifiedTalmud.TekiaTeruaTekiaAsOne
import VerifiedTalmud.KingshipWithRemembrances
import VerifiedTalmud.TabernacleYearsAndCloud
import VerifiedTalmud.PresenceCountLacksOne

namespace Bible.NazariteAgreements
open Talmud Talmud.Catalog

/-! Num.1.51 |  | When did the Sages weep over the foxes?
Douay says that a stranger who comes to the tabernacle “shall be slain.” The Sages wept to see foxes walking where a non-priest who approached would die. Weeping follows when the place is the Holy of Holies and the foxes walk there. -/
theorem foxes (holyOfHolies foxesWalk : Bool) :
    FoxFromTheHolyOfHolies.shouldWeep holyOfHolies foxesWalk = true ↔ holyOfHolies = true ∧ foxesWalk = true := by
  have k := (FoxFromTheHolyOfHolies.textualCase foxesWalk).2
  revert k; cases holyOfHolies <;> cases foxesWalk <;> decide

/-! Num.3.3 | aaron | Who may collect the blood?
Douay names “the sons of Aaron the priests that were anointed, and whose hands were filled.” Rabbi Akiva reads the phrase to require a fit priest in the vestments of service. Collection is valid exactly when both hold. -/
theorem collection (fitPriest vestments : Bool) :
    CollectionByAFitPriestInVestments.validCollection fitPriest vestments = true ↔ fitPriest = true ∧ vestments = true := by
  have k := (CollectionByAFitPriestInVestments.textualCase vestments).2
  revert k; cases fitPriest <;> cases vestments <;> decide

/-! Num.3.4 Gen.17.7 | nadab abiu | When is a childless man liable to death on Rabbi Eliezer’s view?
Douay says that Nadab and Abiu “died, without children.” Rabbi Eliezer infers liability for one who does not engage in procreation. The model holds him liable exactly on that view with that failure. -/
theorem childless (childless eliezerView : Bool) :
    PresenceNeedsTwentyTwoThousand.liableToDeath childless eliezerView = true ↔ childless = true ∧ eliezerView = true := by
  have k := (PresenceNeedsTwentyTwoThousand.consequence eliezerView).2
  revert k; cases childless <;> cases eliezerView <;> decide

/-! Num.3.4 Num.10.36 |  | How many are needed for the Presence to rest?
Two thousands and two ten-thousands make twenty-two thousand. The Presence rests on a count exactly when it reaches that number. -/
theorem quorum (count : Nat) :
    PresenceNeedsTwentyTwoThousand.presenceRests count = true ↔ 22000 ≤ count := by
  have k := PresenceNeedsTwentyTwoThousand.textualCase.2.1
  simp [PresenceNeedsTwentyTwoThousand.presenceRests, k]

/-! Num.3.26 Num.4.15 |  | Does carrying above ten handbreadths incur liability?
The Kohathites carried the altar on their shoulders, above ten handbreadths. Liability requires carrying in the usual way. Above ten handbreadths it holds only if the Kohathites’ carrying is the model. -/
theorem carrying (usualWay aboveTen kohathRule : Bool) :
    CarryingAsTheKohathitesDid.liable usualWay aboveTen kohathRule = true ↔ usualWay = true ∧ (aboveTen = true → kohathRule = true) := by
  have k := (CarryingAsTheKohathitesDid.textualCase aboveTen kohathRule).2
  have k' := (CarryingAsTheKohathitesDid.consequence kohathRule).2
  revert k k'; cases usualWay <;> cases aboveTen <;> cases kohathRule <;> decide

/-! Num.4.12 Exo.25.9 | moses | How are later vessels consecrated?
The vessels “wherewith they minister in the sanctuary” are made after the likeness shown to Moses. Moses’ vessels were consecrated by anointing. A later vessel is consecrated exactly when it is used in the service. -/
theorem vessels (anointed used : Bool) :
    VesselsMosesMade.consecrated false anointed used = true ↔ used = true := by
  rw [(VesselsMosesMade.textualCase anointed used).2.2]

/-! Num.4.26 |  | Could a priest on the altar be seen over the curtains?
The court’s curtains are five cubits high. On Rabbi Yosei’s reading the altar is ten cubits, as the Tabernacle; the other figure is three. The altar rises above the curtains exactly on his reading. -/
theorem curtains (yose : Bool) :
    HeightOfTheAltarAndTheCurtains.courtHeight < HeightOfTheAltarAndTheCurtains.altarHeight yose ↔ yose = true := by
  have k := HeightOfTheAltarAndTheCurtains.textualCase.2
  revert k; cases yose <;> decide

/-! Num.6.2 |  | Where does Rabbi Akiva’s stronger exclusion matter?
The verse opens the law for “a man, or woman” who vows. The weaker exclusion and the stronger one disagree exactly for a binding vow without its offering. -/
theorem exclusions (vow offering : Bool) :
    AkivaAndTheTwoNaziriteExclusions.excluded vow offering ≠ AkivaAndTheTwoNaziriteExclusions.stronger vow offering ↔ vow = true ∧ offering = false :=
  (AkivaAndTheTwoNaziriteExclusions.textualCase vow offering).2

/-! Num.6.2 |  | Who may vow to be a Nazarite?
“Speak to the children of Israel” excludes gentiles and “say to them” includes slaves. Either an Israelite or a slave may take the vow. -/
theorem whoMayVow (israelite slave : Bool) :
    NaziriteshipForSlavesNotGentiles.canVowNazir israelite slave = true ↔ israelite = true ∨ slave = true := by
  have k := (NaziriteshipForSlavesNotGentiles.textualCase slave).2
  revert k; cases israelite <;> cases slave <;> decide

/-! Num.6.2 Num.30.3 |  | Does the slave own his soul for vows?
For ordinary vows the Hebrew speaks of one who binds his own soul, which excludes a slave; Douay has “bind himself by an oath.” The exclusion applies exactly to a slave in the context of vows. -/
theorem ownsSoul (slave forVows : Bool) :
    NaziriteshipForSlavesNotGentiles.ownsSoul slave forVows = false ↔ slave = true ∧ forVows = true := by
  have k := (NaziriteshipForSlavesNotGentiles.consequence forVows).2
  revert k; cases slave <;> cases forVows <;> decide

/-! Num.6.4 Num.6.5 Num.6.6 |  | Is a Nazarite flogged for shaving after his days are complete?
“All the days” is written of wine, the razor and the dead. Rabbi Yosei son of Rabbi Ḥanina extends only impurity past completion. Shaving is flogged exactly before completion. -/
theorem afterDays (afterCompletion : Bool) :
    NaziriteFloggedAfterHisDays.flogged afterCompletion "shaving" = true ↔ afterCompletion = false := by
  cases afterCompletion
  · exact ⟨fun _ => rfl, fun _ => NaziriteFloggedAfterHisDays.consequence.2.1⟩
  · rw [NaziriteFloggedAfterHisDays.textualCase.2.2.1]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-! Num.6.3 Num.6.4 |  | May the Nazarite benefit from wine he may not drink?
He abstains “from wine, and from every thing that may make a man drunk.” The verse about his naziriteship makes the wine his own. With eating banned, benefit depends on that verse. -/
theorem benefit (verseMakesItHis : Bool) :
    NaziriteMayBenefitFromWine.mayBenefit true verseMakesItHis = true ↔ verseMakesItHis = true := by
  rw [(NaziriteMayBenefitFromWine.textualCase verseMakesItHis).2]

/-! Num.6.3 Num.6.4 |  | Do portions of different grape products combine?
Douay forbids “nothing that cometh of the vineyard, from the raisin even to the kernel.” For the Rabbis two half olive-bulks combine. Measured in tenths of an olive-bulk, lashes require at least ten. -/
theorem combine (tenths : Nat) :
    NaziritePortionsCombine.lashed false tenths = true ↔ 10 ≤ tenths := by
  have k := NaziritePortionsCombine.textualCase.2
  simp [NaziritePortionsCombine.lashed] at *

/-! Num.6.7 |  | For whom may the Nazarite become unclean?
Douay forbids him to become unclean “even for his father, or for his mother, or for his brother, or for his sister.” On the way to his Paschal offering he does so only for a met mitzva. -/
theorem metMitzva (forSister metMitzva : Bool) :
    MetMitzvaBurialAndShabbat.becomesImpure forSister metMitzva = true ↔ metMitzva = true := by
  have k := (MetMitzvaBurialAndShabbat.consequence forSister).2
  revert k; cases forSister <;> cases metMitzva <;> decide

/-! Num.6.9 Num.12.4 | moses | What does “suddenly” cover?
Douay says “if any man die suddenly before him.” “Unexpectedly” is unwitting and “suddenly” is forced, as in the Hebrew of Numbers 12:4, where Douay has “immediately he spoke.” Either kind of defilement is covered. -/
theorem suddenly (unwitting forced : Bool) :
    SuddenlyUnexpectedlyNazirite.covered unwitting forced = true ↔ unwitting = true ∨ forced = true := by
  have k := (SuddenlyUnexpectedlyNazirite.consequence unwitting forced).2
  revert k; cases unwitting <;> cases forced <;> decide

/-! Num.6.9 |  | Does shaving most of the head suffice?
By Torah law the majority of an act usually counts. The impure Nazarite shaves his head, and the verse is read to demand every hair. The majority counts exactly when most was done and the verse does not demand all. -/
theorem twoHairs (majorityDone verseDemandsAll : Bool) :
    TwoHairsLeftAfterShaving.majorityCounts majorityDone verseDemandsAll = true ↔ majorityDone = true ∧ verseDemandsAll = false := by
  have k := (TwoHairsLeftAfterShaving.textualCase majorityDone).2
  have k' := (TwoHairsLeftAfterShaving.consequence majorityDone).2
  revert k k'; cases majorityDone <;> cases verseDemandsAll <;> decide

/-! Num.6.11 |  | Does “that day” mean the day of offerings or of shaving?
Douay says “he shall sanctify his head that day.” Rabbi counts from the day of the offerings and Rabbi Yose son of Rabbi Yehuda from the day of shaving. Their starting points never coincide. -/
theorem thatDay :
    CountingFromOfferingsOrShaving.countsFrom «rabi» = CountingFromOfferingsOrShaving.countsFrom «rabbi-yose-b-yehudah» ↔ False :=
  ⟨fun h => absurd h (by rw [CountingFromOfferingsOrShaving.textualCase.2, CountingFromOfferingsOrShaving.consequence.2]; decide), False.elim⟩

/-! Num.6.11 |  | Which offering does “that day” exclude?
Rabbi Eliezer excludes all the offerings and Rabbi Yishmael the burnt offering. Their two exclusions never coincide. -/
theorem exclusion :
    ThatDayExclusions.excluded «rabbi-eliezer-b-hyrcanus» = ThatDayExclusions.excluded «rabbi-yishmael-b-elisha» ↔ False :=
  ⟨ThatDayExclusions.consequence.2, False.elim⟩

/-! Num.6.11 Num.30.9 |  | Does a wife whose vow was annulled bring the bird sin offering?
Douay calls the offering one “for sin.” Rabbi Elazar HaKappar holds the Nazarite sinned by denying himself wine, so the sin offering survives annulment. She brings it unless the annulment uproots the vow and his view is rejected. -/
theorem annulled (husbandUproots kapparView : Bool) :
    WifesNaziriteSinOfferingHaKappar.bringsBirdSinOffering husbandUproots kapparView = true ↔ (husbandUproots = true → kapparView = true) := by
  have k := (WifesNaziriteSinOfferingHaKappar.textualCase husbandUproots).2
  have k' := (WifesNaziriteSinOfferingHaKappar.consequence kapparView).2
  revert k k'; cases husbandUproots <;> cases kapparView <;> decide

/-! Num.6.12 |  | When does impurity void the former days?
Douay says “the former days be made void.” On the first day there are no former days and on the last no remaining days. In a term of a hundred days, impurity voids exactly on the days between. -/
theorem voided (day : Nat) :
    ImpurityAtTheStartMiddleAndEndOfTheTerm.voids day = true ↔ 1 < day ∧ day < 100 := by
  have k := ImpurityAtTheStartMiddleAndEndOfTheTerm.consequence.2
  simp [ImpurityAtTheStartMiddleAndEndOfTheTerm.voids] at *

/-! Num.6.14 Num.6.19 |  | Is the Nazarite’s ram restricted to male priests?
The ram is offered with the sin offering and its shoulder is given to the Nazarite. The ram is sacred but not most sacred. The restriction applies only to a most sacred offering set beside the sin offering. -/
theorem ram (mostSacred juxtaposed : Bool) :
    NaziritesRamNotMostSacred.onlyMalePriests mostSacred juxtaposed = true ↔ mostSacred = true ∧ juxtaposed = true := by
  have k := (NaziritesRamNotMostSacred.textualCase juxtaposed).2
  revert k; cases mostSacred <;> cases juxtaposed <;> decide

/-! Num.6.17 |  | What does a general term followed by a particular cover?
Douay says “the ram he shall immolate for a sacrifice.” Read as a generalization followed by a particular, the verse covers only slaughter. The act is covered unless that reading applies to something other than slaughter. -/
theorem generalParticular (generalThenParticular isSlaughter : Bool) :
    NaziritesRamGeneralAndParticular.covered generalThenParticular isSlaughter = true ↔ (generalThenParticular = true → isSlaughter = true) := by
  have k := (NaziritesRamGeneralAndParticular.consequence isSlaughter).2
  revert k; cases generalThenParticular <;> cases isSlaughter <;> decide

/-! Num.6.21 Lev.27.15 |  | Who adds the fifth and who makes a substitute?
The added fifth follows the one who consecrated and substitution follows the one atoned for. The fifth depends only on the consecrator. -/
theorem fifthFollows (consecrator atoned : Bool) :
    ConsecratorAndAtoned.addsFifth consecrator atoned = true ↔ consecrator = true := by
  rw [(ConsecratorAndAtoned.consequence consecrator atoned).2.1]

/-! Num.6.21 Lev.27.10 |  | Who can make a substitute?
Substitution follows the one atoned for, whoever consecrated the animal. -/
theorem substituteFollows (consecrator atoned : Bool) :
    ConsecratorAndAtoned.makesSubstitute consecrator atoned = true ↔ atoned = true := by
  rw [(ConsecratorAndAtoned.consequence consecrator atoned).2.2]

/-! Num.6.23 Num.6.27 | aaron | Who brings the blessing?
Douay ends “they shall invoke my name upon the children of Israel, and I will bless them.” For a priest, the people are blessed exactly when he recites the blessing. -/
theorem blessing (blesses : Bool) :
    PriestWhoDoesNotAscendThePlatform.blessed true blesses = true ↔ blesses = true :=
  (PriestWhoDoesNotAscendThePlatform.textualCase blesses).2

/-! Num.7.13 |  | Can a law for generations be learned from the princes’ offering?
The same offering is written out once for each of the twelve princes. A one-time event teaches for generations exactly when the verse is repeated at least twice. -/
theorem repeated (repetitions : Nat) :
    CupsOfThePrincesRepeated.learnsForGenerations true repetitions = true ↔ 2 ≤ repetitions := by
  have k := CupsOfThePrincesRepeated.textualCase.2
  simp [CupsOfThePrincesRepeated.learnsForGenerations] at *

/-! Num.7.14 |  | Does the spoon join its contents by Torah law?
Douay has “a little mortar of ten sicles of gold full of incense.” Rabbi Ḥanin holds the joining is by Torah law. It holds exactly on his view for items in one vessel. -/
theorem spoon (haninView inOneVessel : Bool) :
    JoiningInTheSpoonByTorahLaw.joinsByTorah haninView inOneVessel = true ↔ haninView = true ∧ inOneVessel = true :=
  (JoiningInTheSpoonByTorahLaw.textualCase haninView inOneVessel).2

/-! Num.7.14 |  | When does a vessel join its contents?
The verse calls the full spoon one. A vessel joins its contents for sacred food but not for teruma. -/
theorem vessel (forSacred sameVessel : Bool) :
    VesselJoinsItsContentsForTheSacred.joined forSacred sameVessel = true ↔ forSacred = true ∧ sameVessel = true := by
  have k := (VesselJoinsItsContentsForTheSacred.textualCase sameVessel).2
  revert k; cases forSacred <;> cases sameVessel <;> decide

/-! Num.8.2 | aaron | How many lamps face the middle lamp?
Aaron places the seven lamps to give light toward one side. Rabbi Natan learns that six face the middle one. When the lamps turn toward the middle, six face it exactly when there are seven. -/
theorem lamps (lamps : Nat) :
    LampsFacingTheMiddleLamp.facesTurned lamps true = 6 ↔ lamps = 7 := by
  have k := LampsFacingTheMiddleLamp.consequence.2
  simp [LampsFacingTheMiddleLamp.facesTurned] at *
  all_goals omega

/-! Num.8.19 | aaron | Is the Levites’ song indispensable?
The Levites are given “to serve me for Israel … and to pray for them.” Rabbi Meir compares song to atonement and Rabbi Elazar learns that song is by day. With atonement made, the service is valid exactly when there is song by day. -/
theorem song (song daytime : Bool) :
    SongIndispensableLikeAtonement.serviceValid true song daytime = true ↔ song = true ∧ daytime = true := by
  have k := (SongIndispensableLikeAtonement.textualCase song).2
  have k' := SongIndispensableLikeAtonement.consequence.2
  revert k k'; cases song <;> cases daytime <;> decide

/-! Num.9.2 |  | When does an individual bring the second Passover?
The children of Israel make the phase “in its due time.” An individual brings the second Passover exactly when the public brought the first. -/
theorem minority (publicOnFirst : Bool) :
    MinorityImpureOnBothPassovers.individualOnSecond publicOnFirst = true ↔ publicOnFirst = true :=
  (MinorityImpureOnBothPassovers.textualCase publicOnFirst).2

/-! Num.9.2 Num.9.6 | moses aaron | Why does Moses speak of the second Passover at the first?
Some men “were unclean by occasion of the soul of a man” and came to Moses and Aaron. The warning about the second Passover is given exactly when impure men are present at the first. -/
theorem warns (impurePresent atFirst : Bool) :
    MosesAtTheFirstPesachWarnsOfTheSecond.warnsSecond impurePresent atFirst = true ↔ impurePresent = true ∧ atFirst = true := by
  have k := MosesAtTheFirstPesachWarnsOfTheSecond.consequence.2
  revert k; cases impurePresent <;> cases atFirst <;> decide

/-! Num.9.10 |  | May one slaughter for a man who will be pure by evening?
On Rav’s view even one who becomes pure by evening is unfit by Torah law. Slaughter for him is allowed exactly when he is pure, or will be pure by evening on the other view. -/
theorem evening (impure pureByEvening ravView : Bool) :
    ImpureFromACreepingAnimalAndThePaschalLamb.slaughterFor impure pureByEvening ravView = true ↔
      (impure = true → pureByEvening = true ∧ ravView = false) := by
  have k := (ImpureFromACreepingAnimalAndThePaschalLamb.textualCase pureByEvening).2
  revert k; cases impure <;> cases pureByEvening <;> cases ravView <;> decide

/-! Num.9.10 |  | Who is deferred to the second Passover?
Douay defers one “unclean by occasion of one that is dead.” Rav Yehuda holds the Torah also defers one impure from a creeping animal. Deferral holds for corpse impurity, or on his view for a creeping animal. -/
theorem deferred (corpse creeping yehuda : Bool) :
    ImpureOnTheSeventhDayBeforePassover.deferredBy corpse creeping yehuda = true ↔ corpse = true ∨ (yehuda = true ∧ creeping = true) := by
  have k := (ImpureOnTheSeventhDayBeforePassover.consequence corpse creeping yehuda).2
  revert k; cases corpse <;> cases creeping <;> cases yehuda <;> decide

/-! Num.9.13 |  | How does the shared phrase divide around the reply to Rabbi Akiva?
The penalty formula occurs three times in the passage, once in the introduction and twice in the response. Three occurrences in all is the same as two in the response, given one before it. -/
theorem sharedPhrase :
    AkivaSharedPhrase.hits.length = 3 ↔ (AkivaSharedPhrase.hits.filter (· ≥ 27)).length = 2 :=
  ⟨fun _ => AkivaSharedPhrase.consequence.2.2, fun _ => AkivaSharedPhrase.textualCase.2⟩

/-! Num.9.13 |  | Does the second Passover repair the first?
On Rabbi Ḥananya ben Akavya’s view the second repairs the first, so cutting off needs both to be missed. Rabbi reads the verse as cutting off for missing either. -/
theorem repairs (rabbiView missedFirst missedSecond : Bool) :
    SecondPesachRepairsTheFirst.karet rabbiView missedFirst missedSecond = true ↔
      (rabbiView = true ∧ (missedFirst = true ∨ missedSecond = true)) ∨ (missedFirst = true ∧ missedSecond = true) := by
  have k := (SecondPesachRepairsTheFirst.textualCase missedFirst).2
  have k' := (SecondPesachRepairsTheFirst.consequence missedSecond).2
  revert k k'; cases rabbiView <;> cases missedFirst <;> cases missedSecond <;> decide

/-! Num.9.13 |  | When does Rabbi Yehuda slaughter for a woman alone?
“That man shall bear his sin” excludes a woman from a lamb of her own on the second Passover. On Rabbi Yehuda’s view she has her own offering exactly at the first. -/
theorem women (secondPesach : Bool) :
    WomenAndTheSecondPesach.womanStatus 0 secondPesach = 2 ↔ secondPesach = false :=
  (WomenAndTheSecondPesach.consequence secondPesach).2

/-! Num.10.7 |  | When is only half the commandment done?
Douay says that for the assembly “the sound of the trumpets shall be plain.” If the plain blast and the broken sound are one commandment, sounding only the plain blast does half of it. -/
theorem halfDone (oneCommand plainOnly : Bool) :
    BlastAndTeruaAsOne.halfDone oneCommand plainOnly = true ↔ oneCommand = true ∧ plainOnly = true :=
  (BlastAndTeruaAsOne.consequence oneCommand plainOnly).2

/-! Num.10.5 Num.10.7 |  | When do the blasts count as one unit per set?
Rabbi Yehuda learns that blast, broken sound and blast are one. Three sets are then three units, not nine. A count of units equals the count of sets exactly on his view or when there are no sets. -/
theorem units (yehuda : Bool) (sets : Nat) :
    TekiaTeruaTekiaAsOne.units yehuda sets = sets ↔ yehuda = true ∨ sets = 0 := by
  have k := TekiaTeruaTekiaAsOne.textualCase.2
  cases yehuda <;> simp [TekiaTeruaTekiaAsOne.units] at *
  all_goals omega

/-! Num.10.10 |  | Do kingship verses accompany the remembrances?
Douay has the trumpets sound “for a remembrance of your God. I am the Lord your God.” The phrase is a paradigm: wherever remembrances are said, kingship verses accompany them. -/
theorem kingship (remembrances kingship : Bool) :
    KingshipWithRemembrances.accompanies remembrances kingship = true ↔ (remembrances = true → kingship = true) := by
  have k := (KingshipWithRemembrances.consequence kingship).2
  revert k; cases remembrances <;> cases kingship <;> decide

/-! Num.10.11 Exo.40.15 | moses | In which year was the tabernacle set up?
Exodus places the setting up in the first month of the second year, and Numbers the lifting of the cloud in the second month. Counting from the exodus, a year after the first is the second. -/
theorem secondYear (year : Nat) : year = 1 + 1 ↔ year = 2 :=
  ⟨fun h => (TabernacleYearsAndCloud.textualCase 1 year).2 rfl h, fun h => by omega⟩

/-! Num.10.35 Num.10.36 | moses | How many were lacking for the Presence to rest?
Douay has “Return, O Lord, to the multitude of the host of Israel”; the Hebrew speaks of myriads and thousands. If one more completes twenty-two thousand, the people number twenty-one thousand nine hundred ninety-nine. -/
theorem lacksOne (people : Nat) : people + 1 = 22000 ↔ people = 21999 :=
  ⟨fun h => ((PresenceCountLacksOne.consequence people).2 h).2, fun h => by omega⟩

end Bible.NazariteAgreements
