import VerifiedTalmud.GoatsOfYomKippurSlaughteredOutside
import VerifiedTalmud.BirdBurntOfferingAtNight
import VerifiedTalmud.TempleUpkeepIsNotCalledAnOffering
import VerifiedTalmud.WarningForOfferingOutside
import VerifiedTalmud.FatWithoutMeat
import VerifiedTalmud.LibationMealOfferingNoSprinkling
import VerifiedTalmud.PrivateAltarOfferingsWithoutKaret

import VerifiedTalmud.BloodExcludedFromMisuse
import VerifiedTalmud.BloodGivenForAtonementNotMisuse
import VerifiedTalmud.SqueezedBloodAndAtonement
import VerifiedTalmud.CoveringBloodOfBirds
import VerifiedTalmud.OneCoveringForAHundred
import VerifiedTalmud.ClosenessAndRelations
import VerifiedTalmud.RapedOrMarriedMotherOfTheGranddaughter

import VerifiedTalmud.PaternalAndMaternalAunts
import VerifiedTalmud.StepsonsWifeAsWitness
import VerifiedTalmud.MolekhRequiresHandingOverAndPassing
import VerifiedTalmud.SimaiTwoGrounds
import VerifiedTalmud.ForbiddenRelativesLikened
import VerifiedTalmud.ForbiddenUnionsComparedToNidda
import VerifiedTalmud.WhichAnalogyForForbiddenRelations

namespace Bible.AltarAndKinship
open Talmud Talmud.Catalog

/-! Lev.17.3 |  | Which goat remains subject to the outside slaughter rule after the lots are drawn?
The two goats have different destinations once the lots are drawn. In this case only the one assigned to the Lord is destined for the altar. -/
theorem lots (forLord : Bool) : GoatsOfYomKippurSlaughteredOutside.liableOutside true forLord = true ↔ forLord = true := by
  rw [(GoatsOfYomKippurSlaughteredOutside.textualCase forLord).2]

/-! Lev.17.4 |  | When does a bird offered at night fall within the derivation?
The discussion contrasts an inference from lambs with one from the broader expression for a burnt offering. The bird case separates those readings. -/
theorem bird (fromOffering : Bool) : BirdBurntOfferingAtNight.included fromOffering = true ↔ fromOffering = true :=
  (BirdBurntOfferingAtNight.textualCase fromOffering).2

/-! Lev.17.4 Num.31.50 |  | Is everything called an offering eligible for substitution?
The discussion compares the gift in Numbers with what comes to the tent entrance in Leviticus. The substitution rule singles out altar offerings and excludes property dedicated to upkeep. -/
theorem upkeep (altar upkeep : Bool) : TempleUpkeepIsNotCalledAnOffering.substitutes altar upkeep = true ↔ altar = true ∧ upkeep = false :=
  (TempleUpkeepIsNotCalledAnOffering.consequence altar upkeep).2

/-! Lev.17.4 |  | Does a stated penalty supply its own warning?
The punishment for offering outside is explicit. The discussion still looks for a separate command against the act. With the penalty fixed, that warning completes the argument. -/
theorem warning (warned : Bool) : WarningForOfferingOutside.complete true warned = true ↔ warned = true := by
  have h := (WarningForOfferingOutside.textualCase warned).2
  cases warned
  · rw [h.1]
  · rw [h.2.1]

/-! Lev.17.6 |  | Does the command to burn the fat require meat to remain?
The verse directs the priest to burn the fat. Holding its presence fixed, the discussion reaches the same result with or without meat. -/
theorem fat (meat : Bool) : FatWithoutMeat.burned true meat = true ↔ FatWithoutMeat.burned true false = true :=
  ⟨fun _ => (FatWithoutMeat.consequence false).2, fun _ => (FatWithoutMeat.consequence meat).2⟩

/-! Lev.17.6 |  | Can the accompanying meal offering alone justify sprinkling?
The discussion distinguishes flesh or fat from the accompanying meal offering. Varying the latter leaves the decision dependent on whether flesh or fat remains. -/
theorem sprinkle (remains meal : Bool) : LibationMealOfferingNoSprinkling.sprinkleBlood remains meal = true ↔ remains = true := by
  cases remains
  · rw [(LibationMealOfferingNoSprinkling.textualCase meal).2]
  · rw [(LibationMealOfferingNoSprinkling.consequence meal).2]

/-! Lev.17.7 |  | Which date matters for the penalty of being cut off?
Suppose the sacrifice took place after private altars were forbidden. Earlier consecration during the permitted period exempts this case from that penalty, even though later use of the altar is forbidden. -/
theorem earlier (earlier : Bool) : PrivateAltarOfferingsWithoutKaret.karet earlier true = false ↔ earlier = true := by
  cases earlier
  · decide
  · rw [(PrivateAltarOfferingsWithoutKaret.textualCase true).2]; decide

/-! Lev.17.11 |  | How does Ulla distinguish blood from other sacred property?
Ulla reads the words about giving blood to the people as an exclusion from the law of misuse. Within this two-item comparison, zero denotes blood and one denotes the other sacred property. -/
theorem blood (item : Nat) (sample : item = 0 ∨ item = 1) : BloodExcludedFromMisuse.meila item = false ↔ item = 0 := by
  have h := BloodExcludedFromMisuse.textualCase.2
  cases sample <;> subst item
  · rw [h.1]; decide
  · rw [h.2.1]; decide

/-! Lev.17.11 |  | Do the two discussions agree about blood given for atonement?
The first discussion identifies blood by name. The second asks whether a consecrated item was given for atonement. Fixing that purpose for blood gives the same exclusion in both models. -/
theorem atonement (given : Bool) (purpose : given = true) : BloodGivenForAtonementNotMisuse.misuseApplies true given = true ↔ BloodExcludedFromMisuse.meila 0 = true := by
  rw [(BloodGivenForAtonementNotMisuse.textualCase true given).2, BloodExcludedFromMisuse.consequence.2.2, purpose]
  decide

/-! Lev.17.11 |  | Is every kind of blood eligible to make atonement?
The discussion distinguishes the prohibition on consuming blood from the narrower rule for the altar. Atonement requires life blood and excludes blood obtained by squeezing. -/
theorem life (squeezed life : Bool) : SqueezedBloodAndAtonement.atones squeezed life = true ↔ squeezed = false ∧ life = true :=
  (SqueezedBloodAndAtonement.consequence squeezed life).2

/-! Lev.17.13 |  | Does a bird’s species decide whether to cover the blood?
The comparison with a wild animal turns on whether this bird was consecrated. A bird from a species used for offerings can still fall under the covering rule. -/
theorem birds (consecrated offeringSpecies : Bool) : CoveringBloodOfBirds.mustCover consecrated offeringSpecies = true ↔ consecrated = false :=
  (CoveringBloodOfBirds.textualCase consecrated offeringSpecies).2

/-! Lev.17.13 |  | When does the discussion call for an intervening covering?
A single covering can serve many animals of one kind. The distinct case in this reading is the transition from a wild animal to a bird. -/
theorem between (beastThenBird : Bool) : OneCoveringForAHundred.coverBetween beastThenBird = true ↔ beastThenBird = true :=
  (OneCoveringForAHundred.consequence beastThenBird).2

/-! Lev.18.6 |  | How far does the prohibition on approaching a relative extend?
Rabbi Pedat limits the rule to forbidden relations. Ulla’s statement extends it to other closeness. The two codes differ by exactly one step in this comparison. -/
theorem scope (level : Nat) : level = ClosenessAndRelations.scope «ulla» ↔ level = ClosenessAndRelations.scope «rabbi-pedat» + 1 := by
  rw [ClosenessAndRelations.consequence.2.1, ClosenessAndRelations.textualCase.2]

/-! Lev.18.10 Lev.18.17 |  | Why does the text distinguish one’s own granddaughter from a woman’s granddaughter?
The discussion distinguishes marriage from a case of sexual violence. Where the granddaughter is not his own descendant, marriage to the woman supplies the additional kinship ground in this comparison. -/
theorem granddaughter (married : Bool) : RapedOrMarriedMotherOfTheGranddaughter.forbiddenGranddaughter married false = true ↔ married = true := by
  cases married
  · rw [RapedOrMarriedMotherOfTheGranddaughter.textualCase.2]
  · rw [RapedOrMarriedMotherOfTheGranddaughter.consequence.2.1]

/-! Lev.18.12 |  | Which ties count in the sister comparison used for aunts?
The discussion considers whether to follow the example of a sister or the narrower example of an uncle’s wife. In the sister comparison either parental tie suffices. -/
theorem sister (paternal maternal : Bool) : PaternalAndMaternalAunts.liableSister paternal maternal = false ↔ paternal = false ∧ maternal = false :=
  (PaternalAndMaternalAunts.textualCase paternal maternal).2

/-! Lev.18.14 |  | Why does calling an uncle’s wife an aunt matter for testimony?
The discussion gives two ways of extending kinship through a spouse. Either argument excludes the stepson’s wife as a witness in the case under discussion. Only when both are absent does this test allow testimony. -/
theorem witness (husband wife : Bool) : StepsonsWifeAsWitness.mayTestify husband wife = true ↔ husband = false ∧ wife = false := by
  cases husband
  · cases wife
    · rw [(StepsonsWifeAsWitness.consequence false).2.2]; simp
    · rw [(StepsonsWifeAsWitness.consequence false).2.1]; simp
  · rw [(StepsonsWifeAsWitness.textualCase wife).2]; simp

/-! Lev.18.21 |  | Why is either act alone insufficient for this particular charge?
The discussion separates handing over a child from the subsequent passage in the rite. The absence of either element defeats this specific charge. -/
theorem molekh (handed passed : Bool) : MolekhRequiresHandingOverAndPassing.molekhLiable handed passed = false ↔ handed = false ∨ passed = false :=
  (MolekhRequiresHandingOverAndPassing.consequence handed passed).2

/-! Lev.18.22 |  | How many additional grounds does Rabbi Simai count?
The discussion attributes two grounds to Rabbi Simai. Taking the Rabbis’ reply to imply one ground, the difference is one. The comparison is conditional on that reading of their reply. -/
theorem grounds (simai rabbis delta : Nat) (two : simai = 2) (one : rabbis = 1) : delta = simai - rabbis ↔ delta = 1 := by
  rw [(SimaiTwoGrounds.consequence simai rabbis).2 two one]

/-! Lev.18.29 |  | How does the comparison with a wife’s sister affect betrothal?
The closing verse groups the forbidden relationships together. For a relative within the group, the discussion uses the example of a wife’s sister to deny that betrothal takes effect. -/
theorem betrothal (likened : Bool) : ForbiddenRelativesLikened.betrothalTakes true likened = false ↔ likened = true :=
  (ForbiddenRelativesLikened.consequence likened).2

/-! Lev.18.29 |  | What carries the rule about the initial stage to the other cases?
The discussion begins with the rule concerning a menstruant. With that rule granted, extending liability to the initial stage in another case depends on including it in the comparison. -/
theorem stage (compared : Bool) : ForbiddenUnionsComparedToNidda.initialStage true compared = true ↔ compared = true := by
  rw [(ForbiddenUnionsComparedToNidda.textualCase compared).2]

/-! Lev.18.29 |  | Can an example involving one prohibition establish a case involving two?
The discussion compares two possible sources. With two prohibitions in the target case, only the example that also involves two passes this numerical test. -/
theorem analogy (sources : Nat) (casesToCompare : sources = 1 ∨ sources = 2) : WhichAnalogyForForbiddenRelations.derivable sources 2 = true ↔ sources = 2 := by
  cases casesToCompare <;> subst sources
  · rw [WhichAnalogyForForbiddenRelations.consequence.2.2]; decide
  · rw [WhichAnalogyForForbiddenRelations.consequence.2.1]; decide

end Bible.AltarAndKinship
