import VerifiedTalmud.NoPreparingFromAHolyDay
import VerifiedTalmud.ManaMeltsAtFourHours
import VerifiedTalmud.MannaStoredAfterMosesDied
import VerifiedTalmud.MosesAndTheChoiceOfAStone
import VerifiedTalmud.RemembranceFromAScroll
import VerifiedTalmud.YoursOLordIsTheGreatness
import VerifiedTalmud.ThreeInPharaohsCounsel
import VerifiedTalmud.GodOfJacobAndTheBeam
import VerifiedTalmud.GreatAndDifficult
import VerifiedTalmud.KingOfPersiaLowersTheBelt

import VerifiedTalmud.MosesReportedTheWordsTwice
import VerifiedTalmud.MountainOverturnedLikeABasin
import VerifiedTalmud.WarPriestSpeaksInHebrew
import VerifiedTalmud.GodsOfSilverAndJudgesForMoney
import VerifiedTalmud.MoonDiagramsOnTheWall
import VerifiedTalmud.HillelReciprocity
import VerifiedTalmud.RamsReturnedByTheBurglars
import VerifiedTalmud.SavingLifeOnTheRoad
import VerifiedTalmud.AppraisedBesideAnotherField
import VerifiedTalmud.BenefitOrDamageForTheTurnedHead

import VerifiedTalmud.BestOfWhoseField
import VerifiedTalmud.DoublePaymentOnlyWithAnOath
import VerifiedTalmud.IntentToMisappropriateADeposit
import VerifiedTalmud.ThiefClaimWithoutMisappropriation
import VerifiedTalmud.SeducedNotForMarriage
import VerifiedTalmud.SorcererStoningJuxtaposition
import VerifiedTalmud.SorceressByJuxtaposition
import VerifiedTalmud.CursingOneWhoActsAsYourPeople
import VerifiedTalmud.MamzerFatherWhoRepented
import VerifiedTalmud.ReturningTheFathersDistinctiveGoods

import VerifiedTalmud.TerumaBeforeFirstFruits
import VerifiedTalmud.HangingLimbAfterSlaughter
import VerifiedTalmud.LungsLikeLiverOrDodder

namespace Bible.ExodusLawAgreements
open Talmud Talmud.Catalog

/-! Exo.16.5 Exo.16.22 |  | Which day may prepare for a holy day?
“The sixth day let them provide.” A weekday prepares for the sabbath. A festival may not prepare for it. Preparation is valid exactly when it comes from an ordinary day for a holy one. -/
theorem prepare (fromHoly forHoly : Bool) :
    NoPreparingFromAHolyDay.validPrep fromHoly forHoly = true ↔ fromHoly = false ∧ forHoly = true :=
  (NoPreparingFromAHolyDay.textualCase fromHoly forHoly).2

/-! Exo.16.21 |  | When did the manna melt?
“After the sun grew hot, it melted,” at four hours. Counting hours past the fourth, nothing had melted at the fourth hour. Hours past four are counted exactly. -/
theorem melts (n : Nat) : ManaMeltsAtFourHours.melted (4 + n) = n ↔ True :=
  ⟨fun _ => trivial, fun _ => (ManaMeltsAtFourHours.textualCase n).2.2⟩

/-! Exo.16.21 |  | Is the daily offering on time at four hours?
Rabbi Yehuda’s limit for the morning prayer is four hours. The offering is on time at four hours on his view. -/
theorem tamid (fourHours yehuda : Bool) :
    ManaMeltsAtFourHours.tamidOnTime fourHours yehuda = true ↔ fourHours = true ∧ yehuda = true := by
  have k := (ManaMeltsAtFourHours.consequence yehuda).2
  revert k; cases fourHours <;> cases yehuda <;> decide

/-! Exo.16.35 Jos.5.12 | moses | What did they eat after Moses died?
“The children of Israel ate manna forty years.” Moses died and the manna stopped falling. They ate what was stored in their vessels until the Passover. With Moses dead and stores left, the stored manna is the source. -/
theorem stored (mosesAlive storedLeft : Bool) :
    MannaStoredAfterMosesDied.mannaSource mosesAlive storedLeft = 2 ↔ mosesAlive = false ∧ storedLeft = true := by
  have k := MannaStoredAfterMosesDied.textualCase.2
  revert k; cases mosesAlive <;> cases storedLeft <;> decide

/-! Exo.16.35 Exo.12.39 |  | Did they taste manna in the cakes from Egypt?
They tasted manna’s taste in the manna itself or in the cakes they brought from Egypt. -/
theorem cakes (manna egyptCakes : Bool) :
    MannaStoredAfterMosesDied.tastedManna manna egyptCakes = true ↔ manna = true ∨ egyptCakes = true := by
  have k := (MannaStoredAfterMosesDied.consequence egyptCakes).2
  revert k; cases manna <;> cases egyptCakes <;> decide

/-! Exo.17.12 | moses aaron hur | Did Moses have a cushion to choose?
“They took a stone, and put under him, and he sat on it.” Sitting on a stone shows something only if something softer was there to decline. The availability of a cushion matters only when no pillow was there. -/
theorem stone (pillow : Bool) :
    MosesAndTheChoiceOfAStone.evidence (pillow || true) true ≠ MosesAndTheChoiceOfAStone.evidence (pillow || false) true ↔ pillow = false :=
  (MosesAndTheChoiceOfAStone.textualCase pillow).2

/-! Exo.17.14 | moses joshua amalek | How must Amalec be remembered?
“Write this for a memorial in a book.” The reading must be from a scroll, and remembering means aloud. Both are needed. -/
theorem scroll (fromScroll aloud : Bool) :
    RemembranceFromAScroll.fulfills fromScroll aloud = true ↔ fromScroll = true ∧ aloud = true :=
  (RemembranceFromAScroll.consequence fromScroll aloud).2

/-! Exo.17.16 1Ch.29.11 | amalek | To what does each attribute refer?
“Yours, O Lord, is the greatness, and the power, and the glory, and the victory.” The two readings assign each attribute a different event. On Rabbi Akiva’s view the event is five places later. -/
theorem attributes (a : Nat) :
    YoursOLordIsTheGreatness.refersTo true a ≠ YoursOLordIsTheGreatness.refersTo false a ↔ True :=
  ⟨fun _ => trivial, fun _ => (YoursOLordIsTheGreatness.consequence a).2.2.2⟩

/-! Exo.18.11 | jethro | Why did Egypt’s punishment come by water?
“They dealt proudly against them.” The oath covers only a flood God brings. The Egyptians entered the water themselves. They were not judged by water only if neither happened. -/
theorem byWater (godBrings theyEnter : Bool) :
    ThreeInPharaohsCounsel.byWater godBrings theyEnter = false ↔ godBrings = false ∧ theyEnter = false :=
  (ThreeInPharaohsCounsel.textualCase godBrings theyEnter).2.2

/-! Exo.18.11 Exo.1.10 | jethro balaam job | Who sat in Pharao’s counsel?
Three counselors: Balaam, Job and Jethro. Jethro is among them. -/
theorem counselors : ThreeInPharaohsCounsel.counselors.length = 3 ↔ «yitro» ∈ ThreeInPharaohsCounsel.counselors :=
  ⟨fun _ => ThreeInPharaohsCounsel.consequence.2.2.2, fun _ => ThreeInPharaohsCounsel.consequence.2.1⟩

/-! Exo.18.12 | jethro moses aaron | Why “before God” at a meal?
Aaron and the ancients eat bread with Jethro “before God.” A meal with a Torah scholar present is like enjoying the Divine splendour. -/
theorem meal (scholarPresent : Bool) :
    GodOfJacobAndTheBeam.likeDivineSplendour scholarPresent = true ↔ scholarPresent = true :=
  (GodOfJacobAndTheBeam.consequence scholarPresent).2

/-! Exo.18.12 Psa.146.5 | israel abraham | Why the God of Jacob and not of Abraham?
The verse invokes the God of Jacob, not of Abraham. Jacob is invoked and Abraham is not. -/
theorem jacob :
    GodOfJacobAndTheBeam.invoked «jacob» = GodOfJacobAndTheBeam.invoked «abraham» ↔ False :=
  ⟨fun h => absurd h (by rw [GodOfJacobAndTheBeam.textualCase.2.1, GodOfJacobAndTheBeam.textualCase.2.2]; decide), False.elim⟩

/-! Exo.18.26 Exo.18.22 | moses jethro | Which matters go to Moses?
“Whatsoever was of greater difficulty they referred to him.” The passage speaks of the difficult matter three times and of Moses once. -/
theorem difficult :
    GreatAndDifficult.atWords ["דבר", "קשה"] = [3, 7, 27] ↔ GreatAndDifficult.atWords ["הרי", "דבר", "קשה", "אמור"] = [26] :=
  ⟨fun _ => GreatAndDifficult.explicit.2.2, fun _ => GreatAndDifficult.readings.2.2.1⟩

/-! Exo.19.6 Isa.49.23 |  | Why may a king lower the belt for Israel?
“You shall be to me a priestly kingdom, and a holy nation.” Kings serve Israel when a king acts and Israel is called holy. -/
theorem holyNation (kingActed holyNation : Bool) :
    KingOfPersiaLowersTheBelt.kingsServe kingActed holyNation = true ↔ kingActed = true ∧ holyNation = true := by
  have k := (KingOfPersiaLowersTheBelt.consequence holyNation).2
  revert k; cases kingActed <;> cases holyNation <;> decide

/-! Exo.19.6 |  | Where does the belt belong?
The belt belongs at the elbows, not raised above them. -/
theorem belt (atElbows raised : Bool) :
    KingOfPersiaLowersTheBelt.beltProper atElbows raised = true ↔ atElbows = true ∧ raised = false := by
  have k := (KingOfPersiaLowersTheBelt.textualCase atElbows).2
  revert k; cases atElbows <;> cases raised <;> decide

/-! Exo.19.8 Exo.19.9 | moses | Did Moses report the words of the people twice?
One verse says Moses “related the people’s words,” another that he “told the words.” A repetition with a different verb is a second report. -/
theorem twice (sameWords differentVerb : Bool) :
    MosesReportedTheWordsTwice.repeatedReport sameWords differentVerb = true ↔ sameWords = true ∧ differentVerb = true := by
  have k := (MosesReportedTheWordsTwice.consequence sameWords).2
  revert k; cases sameWords <;> cases differentVerb <;> decide

/-! Exo.19.8 Exo.19.9 | moses | How many reports are there?
One report returned and one told make two. With one returned, there are two reports exactly when one was told. -/
theorem reports (told : Nat) : MosesReportedTheWordsTwice.reports 1 told = 2 ↔ told = 1 :=
  ⟨fun h => by unfold MosesReportedTheWordsTwice.reports at h; omega,
   fun h => (MosesReportedTheWordsTwice.textualCase 1 told).2 rfl h⟩

/-! Exo.19.17 | moses | What does “at the bottom of the mount” mean?
Read literally, they stood beneath the mountain, held over them like a basin. -/
theorem basin (literal stoodThere : Bool) :
    MountainOverturnedLikeABasin.lifted literal stoodThere = true ↔ literal = true ∧ stoodThere = true :=
  (MountainOverturnedLikeABasin.textualCase literal stoodThere).2

/-! Exo.19.17 |  | What if they had refused beneath the mountain?
Beneath the mountain, acceptance is excellent, and refusal would bury them. -/
theorem buried (under accept : Bool) :
    MountainOverturnedLikeABasin.buried under accept = true ↔ under = true ∧ accept = false :=
  (MountainOverturnedLikeABasin.consequence under accept).2

/-! Exo.19.19 Deu.20.2 | moses | In what language does the priest of war speak?
“Moses spoke, and God answered him.” The analogy of speaking carries the sacred tongue to the priest’s address. -/
theorem hebrew (analogy address : Bool) :
    WarPriestSpeaksInHebrew.speaksHebrew analogy address = true ↔ analogy = true ∧ address = true := by
  have k := (WarPriestSpeaksInHebrew.textualCase address).2
  revert k; cases analogy <;> cases address <;> decide

/-! Deu.20.2 Exo.19.19 |  | Who qualifies as the priest anointed for war?
He must be appointed and have an appointed superior. -/
theorem appointed (isAppointed hasSuperior : Bool) :
    WarPriestSpeaksInHebrew.qualifies isAppointed hasSuperior = true ↔ isAppointed = true ∧ hasSuperior = true := by
  have k := (WarPriestSpeaksInHebrew.consequence hasSuperior).2
  revert k; cases isAppointed <;> cases hasSuperior <;> decide

/-! Exo.20.23 |  | Is a judge appointed for money forbidden?
“You shall not make gods of silver, nor … gods of gold.” On Rav Ashi’s reading, the gods are judges appointed for money, and whatever the metal it is forbidden. -/
theorem judges (forMoney silverOrGold : Bool) :
    GodsOfSilverAndJudgesForMoney.forbidden true forMoney silverOrGold = true ↔ forMoney = true := by
  have k := (GodsOfSilverAndJudgesForMoney.consequence silverOrGold).2
  revert k; cases forMoney <;> cases silverOrGold <;> decide

/-! Exo.20.23 |  | May the moon’s form be drawn?
Rabban Gamliel kept forms of the moon to question witnesses. A forbidden likeness needs an object that can be reproduced in its exact form. -/
theorem moon (replicable exactForm : Bool) :
    MoonDiagramsOnTheWall.forbiddenImage replicable exactForm = true ↔ replicable = true ∧ exactForm = true := by
  have k := MoonDiagramsOnTheWall.textualCase.2
  have k' := (MoonDiagramsOnTheWall.consequence replicable).2
  revert k k'; cases replicable <;> cases exactForm <;> decide

/-! Exo.20.24 |  | Does the answer mirror the coming?
“In every place where the memory of my name shall be, I will come to thee.” Hillel reads: if you come to my house, I will come to yours. The reply matches exactly when the coming does. -/
theorem reciprocity (a b : Bool) :
    HillelReciprocity.reply a = HillelReciprocity.reply b ↔ a = b :=
  (HillelReciprocity.textualCase a b).2

/-! Exo.20.24 |  | Whom does measure for measure reach?
The saying applies measure for measure to the one who drowned another. -/
theorem drowned (d : Bool) : HillelReciprocity.drowned d = true ↔ d = true :=
  (HillelReciprocity.consequence d).2

/-! Exo.22.2 |  | Does a burglar who may be killed own what he took?
“If a thief be found breaking open a house … he that slew him shall not be guilty of blood.” On Rav’s ruling, a burglar who may be killed acquires what he took. -/
theorem burglar (mayBeKilled ravRuling : Bool) :
    RamsReturnedByTheBurglars.thiefOwns mayBeKilled ravRuling = true ↔ mayBeKilled = true ∧ ravRuling = true := by
  have k := (RamsReturnedByTheBurglars.textualCase ravRuling).2
  revert k; cases mayBeKilled <;> cases ravRuling <;> decide

/-! Exo.22.2 Exo.22.3 |  | When may the burglar be killed?
On the first baraita, only when he is clearly hostile; on the other, unless he clearly comes in peace. -/
theorem mayKill (hostile peaceful : Bool) :
    RamsReturnedByTheBurglars.mayKill hostile peaceful false = true ↔ peaceful = false := by
  have k := (RamsReturnedByTheBurglars.consequence false).2
  revert k; cases hostile <;> cases peaceful <;> decide

/-! Exo.22.2 |  | May a householder stop a threat whether or not it is certain?
The householder may act whether the threat is certain or not. Rabbi Yishmael argues from this to saving life. -/
theorem certainty (certain : Bool) : SavingLifeOnTheRoad.mayStop certain = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (SavingLifeOnTheRoad.consequence certain).2⟩

/-! Exo.22.2 |  | How many sages walk on the road?
Three walk ahead and two follow. With three ahead, five walk in all exactly when two follow. -/
theorem walkers (behind : Nat) : 3 + behind = 5 ↔ behind = 2 :=
  ⟨fun h => by omega, fun h => (SavingLifeOnTheRoad.textualCase 3 behind).2 rfl h⟩

/-! Exo.22.5 |  | What does “another man’s field” teach?
The beast feeds on “that which is other men’s.” In the grazing clause, the phrase teaches appraisal relative to another field. -/
theorem another (saysAnother inPayment : Bool) :
    AppraisedBesideAnotherField.teaches saysAnother inPayment = true ↔ saysAnother = true ∧ inPayment = false := by
  have k := (AppraisedBesideAnotherField.textualCase inPayment).2
  have k' := (AppraisedBesideAnotherField.consequence inPayment).2
  revert k k'; cases saysAnother <;> cases inPayment <;> decide

/-! Exo.22.5 |  | Does the owner pay the benefit or the damage?
The first tanna has the owner pay the benefit, Rabbi Yosei the damage. -/
theorem benefitOrDamage (yosei : Bool) (benefit damage : Nat) :
    BenefitOrDamageForTheTurnedHead.payment yosei benefit damage = (if yosei then damage else benefit) ↔ True :=
  ⟨fun _ => trivial, fun _ => by
    cases yosei
    · exact (BenefitOrDamageForTheTurnedHead.textualCase benefit damage).2.2
    · exact (BenefitOrDamageForTheTurnedHead.textualCase benefit damage).2.1⟩

/-! Exo.22.5 |  | Whose best field measures the payment?
“He shall restore the best of whatsoever he hath in his own field.” For Rabbi Yishmael the payment is measured by the injured party’s best field. -/
theorem bestField (ishmael best : Bool) :
    BestOfWhoseField.assessByVictim ishmael best = true ↔ ishmael = true ∧ best = true :=
  (BestOfWhoseField.textualCase ishmael best).2

/-! Exo.22.5 |  | From whose best land are damages collected?
For Rabbi Akiva, damages are collected from the payer’s best land. -/
theorem collect (akiva damages : Bool) :
    BestOfWhoseField.collectFromBest akiva damages = true ↔ akiva = true ∧ damages = true :=
  (BestOfWhoseField.consequence akiva damages).2

/-! Exo.22.8 Exo.22.11 |  | When does a bailee pay double?
“He shall swear that he did not lay his hand upon his neighbour’s goods.” Double payment needs a false claim of theft and an oath. -/
theorem doublePay (claimedTheft swore : Bool) :
    DoublePaymentOnlyWithAnOath.doublePay claimedTheft swore = true ↔ claimedTheft = true ∧ swore = true :=
  (DoublePaymentOnlyWithAnOath.textualCase claimedTheft swore).2

/-! Exo.22.8 |  | Does intent alone make the bailee liable?
On Beit Hillel’s view, which Rava follows, intent alone does not make him liable; taking does. -/
theorem intent (voiced took : Bool) :
    IntentToMisappropriateADeposit.liable true voiced took = true ↔ took = true := by
  have k := (IntentToMisappropriateADeposit.textualCase voiced).2
  revert k; cases voiced <;> cases took <;> decide

/-! Exo.22.8 |  | How much does he pay for a barrel he tilted?
If he lifted the barrel he pays for the whole, otherwise only for the quarter-log he took. -/
theorem tilted (lifted : Bool) (whole quarter : Nat) :
    IntentToMisappropriateADeposit.pays lifted whole quarter = (if lifted then whole else quarter) ↔ True :=
  ⟨fun _ => trivial, fun _ => by
    cases lifted
    · exact (IntentToMisappropriateADeposit.consequence whole quarter).2.1
    · exact (IntentToMisappropriateADeposit.consequence whole quarter).2.2⟩

/-! Exo.22.8 |  | Is a false claim of theft enough without misappropriation?
The bailee who falsely claims theft is not liable until he has put his hand to the deposit. -/
theorem misappropriated (claims taken : Bool) :
    ThiefClaimWithoutMisappropriation.liableDouble claims taken = true ↔ claims = true ∧ taken = true := by
  have k := (ThiefClaimWithoutMisappropriation.consequence claims).2
  revert k; cases claims <;> cases taken <;> decide

/-! Exo.22.16 |  | Which seduction does the baraita mean?
“If a man seduce a virgin not yet espoused.” The baraita may speak of seduction not for marriage. -/
theorem seduced (seduced forMarriage : Bool) :
    SeducedNotForMarriage.baraitaCase seduced forMarriage = true ↔ seduced = true ∧ forMarriage = false :=
  (SeducedNotForMarriage.textualCase seduced forMarriage).2

/-! Exo.22.16 Exo.22.17 |  | Whose consent does the betrothal need?
“He shall endow her, and have her to wife,” but the father may refuse. Betrothal needs her consent and her father’s. -/
theorem consent (hers fathers : Bool) :
    SeducedNotForMarriage.betrothed hers fathers = true ↔ hers = true ∧ fathers = true :=
  (SeducedNotForMarriage.consequence hers fathers).2

/-! Exo.22.18 Exo.22.19 |  | Why is the wizard stoned?
“Wizards thou shalt not suffer to live” stands beside the beast law, punished by stoning. The juxtaposition gives stoning when both the adjacency and the neighbour’s stoning hold. -/
theorem wizard (juxtaposed neighborStoned : Bool) :
    SorcererStoningJuxtaposition.stoned juxtaposed neighborStoned = true ↔ juxtaposed = true ∧ neighborStoned = true :=
  (SorcererStoningJuxtaposition.textualCase juxtaposed neighborStoned).2

/-! Exo.22.18 Lev.20.27 |  | Is the sorceress stoned without the juxtaposition?
Ben Azzai derives stoning from the adjacent verse, Rabbi Yehuda from the medium and the wizard. Either source suffices, and without both she is not stoned. -/
theorem sorceress (byJuxtaposition byAnalogy : Bool) :
    SorceressByJuxtaposition.stoned byJuxtaposition byAnalogy = false ↔ byJuxtaposition = false ∧ byAnalogy = false :=
  (SorceressByJuxtaposition.textualCase byJuxtaposition byAnalogy).2

/-! Exo.22.28 |  | Who is flogged for cursing?
“The prince of thy people thou shalt not curse.” One who curses a fellow Jew is flogged, for he acts as one of “your people.” -/
theorem curse (cursed actsAsPeople : Bool) :
    CursingOneWhoActsAsYourPeople.flogged cursed actsAsPeople = true ↔ cursed = true ∧ actsAsPeople = true := by
  have k := (CursingOneWhoActsAsYourPeople.textualCase cursed).2
  have k' := (CursingOneWhoActsAsYourPeople.consequence cursed).2
  revert k k'; cases cursed <;> cases actsAsPeople <;> decide

/-! Exo.22.28 |  | Is a son liable for striking a father who repented?
Once the father repents he again acts as one of the people, and the son is liable. -/
theorem repented (actsAsPeople repented : Bool) :
    MamzerFatherWhoRepented.sonLiable actsAsPeople repented = true ↔ actsAsPeople = true ∨ repented = true := by
  have k := MamzerFatherWhoRepented.textualCase.2
  have k' := (MamzerFatherWhoRepented.consequence repented).2
  revert k k'; cases actsAsPeople <;> cases repented <;> decide

/-! Exo.22.28 |  | Must heirs return their father’s distinctive goods?
For the father’s honour, heirs return a distinctive item if the father had repented. -/
theorem distinctive (isDistinctive repented : Bool) :
    ReturningTheFathersDistinctiveGoods.childrenReturn isDistinctive repented = true ↔ isDistinctive = true ∧ repented = true := by
  have k := (ReturningTheFathersDistinctiveGoods.textualCase repented).2
  have k' := (ReturningTheFathersDistinctiveGoods.consequence isDistinctive).2
  revert k k'; cases isDistinctive <;> cases repented <;> decide

/-! Exo.22.29 |  | Is separating teruma before firstfruits punished by lashes?
“Thou shalt not delay to pay thy tithes and thy firstfruits.” On the strict view the reversed order is punished by lashes. -/
theorem teruma (reversed strict : Bool) :
    TerumaBeforeFirstFruits.lashed reversed strict = true ↔ reversed = true ∧ strict = true := by
  have k := (TerumaBeforeFirstFruits.textualCase reversed).2
  revert k; cases reversed <;> cases strict <;> decide

/-! Exo.22.31 |  | Does slaughter permit a hanging limb?
“The flesh that beasts have tasted of before, you shall not eat.” Slaughter does not permit a hanging limb. -/
theorem hanging (hangingLimb proper : Bool) :
    HangingLimbAfterSlaughter.slaughterPermits hangingLimb proper = true ↔ hangingLimb = false ∧ proper = true := by
  have k := (HangingLimbAfterSlaughter.textualCase proper).2
  have k' := (HangingLimbAfterSlaughter.consequence proper).2
  revert k k'; cases hangingLimb <;> cases proper <;> decide

/-! Exo.22.31 |  | Which lung is kosher?
A lung like the liver is kosher, one like flesh is not. -/
theorem lungs (likeLiver likeFlesh : Bool) :
    LungsLikeLiverOrDodder.kosherLung likeLiver likeFlesh = true ↔ likeLiver = true ∧ likeFlesh = false :=
  (LungsLikeLiverOrDodder.textualCase likeLiver likeFlesh).2

/-! Exo.22.31 |  | Which colour makes a lung tereifa?
A yellowish colour like dodder makes it tereifa, but a green like leeks does not. -/
theorem colour (yellowish green : Bool) :
    LungsLikeLiverOrDodder.tereifaColor yellowish green = true ↔ yellowish = true ∧ green = false :=
  (LungsLikeLiverOrDodder.consequence yellowish green).2

end Bible.ExodusLawAgreements
