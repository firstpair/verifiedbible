import VerifiedTalmud.PriestsIncludedInValuations
import VerifiedTalmud.LegDedicatedAsBurntOffering
import VerifiedTalmud.LegOfThisOneABurntOffering
import VerifiedTalmud.NoSubstituteAfterSubstitute
import VerifiedTalmud.OneForOneSubstitution
import VerifiedTalmud.SubstitutionVersesAndOfferings
import VerifiedTalmud.ConsecratorAddsTheFifth

import VerifiedTalmud.FifthOnTheFifth
import VerifiedTalmud.FifthOnTheSecondConsecration
import VerifiedTalmud.ConsecratedFieldNotRedeemedBeforeJubilee
import VerifiedTalmud.ConsecratedPropertyDoesNotGoOutFree
import VerifiedTalmud.ValuationMoneyUntilItReachesTheTreasurer
import VerifiedTalmud.ValuationWithoutUponMe

import VerifiedTalmud.InitialConsecrationEntirelyToHeaven
import VerifiedTalmud.OneHeirSubstitutesOneRedeems
import VerifiedTalmud.RedemptionFifthInHisDomain
import VerifiedTalmud.CorruptionFollowsTheBlemishRule
import VerifiedTalmud.NotRedeemedMeansNotSold
import VerifiedTalmud.TitheMeatAfterSlaughter

namespace Bible.RedemptionAgreements
open Talmud Talmud.Catalog

/-! Lev.27.8 |  | Are priests themselves subject to valuation?
Douay sends the poor man to “stand before the priest.” One might read that as excluding priests from being valuated. The baraita includes them. A priest is included exactly when the verse is not read to exclude priests. -/
theorem priests (priest excludes : Bool) :
    PriestsIncludedInValuations.included priest excludes = true ↔ (priest = true → excludes = false) := by
  have k := PriestsIncludedInValuations.textualCase.2
  revert k; cases priest <;> cases excludes <;> decide

/-! Lev.27.9 |  | Does dedicating a leg make the whole animal a burnt offering?
Douay says a beast vowed to the Lord “shall be holy.” On the first view of the baraita only the leg is consecrated, against Rabbi Yehuda and Rabbi Yosei. When the vow names only the leg, the whole is not an offering exactly on the first view. -/
theorem leg (firstView : Bool) :
    LegDedicatedAsBurntOffering.wholeIsOffering firstView true = false ↔ firstView = true :=
  (LegDedicatedAsBurntOffering.textualCase firstView).2

/-! Lev.27.9 |  | When is the whole animal consecrated through a limb?
Rabbi Yosei holds that “the leg of this is a burnt offering” consecrates the whole. The baraita reads “of it” to consecrate only the part. The whole is consecrated only on his view with a limb consecrated. -/
theorem limb (limbConsecrated yoseView : Bool) :
    LegOfThisOneABurntOffering.wholeConsecrated limbConsecrated yoseView = true ↔ limbConsecrated = true ∧ yoseView = true :=
  (LegOfThisOneABurntOffering.consequence limbConsecrated yoseView).2.2

/-! Lev.27.10 |  | Can a substitute be substituted again?
Douay says that both the animal and its exchange “shall be consecrated.” Only the animal exchanged at the outset becomes a substitute. An exchange takes effect exactly when it is declared on an animal that is not already an offering. -/
theorem again (declared alreadyOffering : Bool) :
    NoSubstituteAfterSubstitute.becomesSubstitute declared alreadyOffering = true ↔ declared = true ∧ alreadyOffering = false := by
  have k := (NoSubstituteAfterSubstitute.consequence declared).2
  revert k; cases declared <;> cases alreadyOffering <;> decide

/-! Lev.27.10 |  | How many animals may be exchanged on Rabbi Shimon’s view?
Douay’s “neither a better for a worse, nor a worse for a better” names one animal on each side. Rabbi Shimon accepts only one for one, against the first tanna who allows one for a hundred. -/
theorem oneForOne (holy plain : Nat) :
    OneForOneSubstitution.substitutes true holy plain = true ↔ holy = 1 ∧ plain = 1 := by
  have k := OneForOneSubstitution.consequence.2
  simp [OneForOneSubstitution.substitutes] at *

/-! Lev.27.10 Lev.27.33 |  | How many offerings fall under the substitution verses?
Two verses speak of substitution, one for the tithe and one in general. The Talmud counts two kinds of offering under each. With two from the first verse, the total reaches four exactly when the second also gives two. -/
theorem verses (second : Nat) : 2 + second = 4 ↔ second = 2 :=
  ⟨fun h => by omega, fun h => (SubstitutionVersesAndOfferings.consequence 2 second).2 rfl h⟩

/-! Lev.27.15 |  | Who adds the fifth when redeeming?
Douay says “if he that vowed will redeem it, he shall give the fifth part.” Rava reads this as the consecrator, not the one for whom atonement is made. The fifth is added exactly by a consecrator who is not that other person. -/
theorem consecrator (consecrator atoned : Bool) :
    ConsecratorAddsTheFifth.addsFifth consecrator atoned = true ↔ consecrator = true ∧ atoned = false := by
  have k := (ConsecratorAddsTheFifth.textualCase atoned).2
  revert k; cases consecrator <;> cases atoned <;> decide

/-! Lev.27.15 Lev.27.19 |  | Is a fifth added to the fifth?
The fifth is set beside the money of the estimation, which itself takes a fifth. That juxtaposition gives a fifth on the fifth only when the value also adds a fifth. -/
theorem fifthOnFifth (juxtaposed valueAddsFifth : Bool) :
    FifthOnTheFifth.fifthOnFifth juxtaposed valueAddsFifth = true ↔ juxtaposed = true ∧ valueAddsFifth = true :=
  (FifthOnTheFifth.textualCase juxtaposed valueAddsFifth).2

/-! Lev.27.15 Lev.27.19 |  | Does the one who transfers sanctity add a fifth?
Rava explains “he that vowed” as the one who consecrated, not one who extended sanctity to another item. The fifth requires a first consecration redeemed by its consecrator. -/
theorem firstConsecration (first consecratorRedeems : Bool) :
    FifthOnTheFifth.addsFifth first consecratorRedeems = true ↔ first = true ∧ consecratorRedeems = true :=
  (FifthOnTheFifth.consequence first consecratorRedeems).2

/-! Lev.27.15 |  | Does the second consecration carry a fifth?
The one who consecrates adds a fifth, not the one who transfers sanctity. When the consecration is the first, the fifth depends on whether its consecrator redeems. -/
theorem secondConsecration (consecratorRedeems : Bool) :
    FifthOnTheSecondConsecration.addsFifth true consecratorRedeems = true ↔ consecratorRedeems = true :=
  (FifthOnTheSecondConsecration.consequence consecratorRedeems).2

/-! Lev.27.20 Lev.27.21 |  | When does an unredeemed field go to the priests?
Douay says that if he does not redeem the field “he that vowed it may not redeem it any more.” At the jubilee the field passes to the priests. Rabbi Eliezer denies this, so the field goes to the priests only on the first view and when it was not redeemed. -/
theorem notRedeemed (eliezerView redeemed : Bool) :
    ConsecratedFieldNotRedeemedBeforeJubilee.toPriests eliezerView redeemed = true ↔ eliezerView = false ∧ redeemed = false := by
  have k := (ConsecratedFieldNotRedeemedBeforeJubilee.textualCase redeemed).2
  have k' := ConsecratedFieldNotRedeemedBeforeJubilee.consequence
  revert k k'; cases eliezerView <;> cases redeemed <;> decide

/-! Lev.27.21 |  | Which consecrated property goes to the priests at the jubilee?
Douay says the field “pertaineth to the right of the priests.” Rabbi Oshaya reads the verse as singling out the field. Other consecrated property stays as it is. -/
theorem field (isField unredeemed : Bool) :
    ConsecratedPropertyDoesNotGoOutFree.toPriests isField unredeemed = true ↔ isField = true ∧ unredeemed = true :=
  (ConsecratedPropertyDoesNotGoOutFree.consequence isField unredeemed).2

/-! Lev.25.28 Lev.27.21 |  | What goes out free at the jubilee?
Douay says that in the jubilee “all that is sold shall return to the owner.” Consecrated property goes out only by redemption. Property goes out free exactly when it was sold and not consecrated. -/
theorem jubilee (sold consecrated : Bool) :
    ConsecratedPropertyDoesNotGoOutFree.freeAtJubilee sold consecrated = true ↔ sold = true ∧ consecrated = false :=
  (ConsecratedPropertyDoesNotGoOutFree.textualCase sold consecrated).2

/-! Lev.27.23 |  | When is the owner responsible for the valuation money?
The vower “shall give that to the Lord.” The money remains non-sacred in his hand until it reaches the Temple treasurer. He bears responsibility for it exactly until then. -/
theorem treasurer (saidUponMe reachedTreasurer : Bool) :
    ValuationMoneyUntilItReachesTheTreasurer.ownerLiable saidUponMe reachedTreasurer = true ↔ reachedTreasurer = false := by
  rw [(ValuationMoneyUntilItReachesTheTreasurer.textualCase saidUponMe reachedTreasurer).2]
  cases reachedTreasurer <;> decide

/-! Lev.27.23 |  | Does “upon me” create responsibility for a valuation?
One view holds that a valuation cannot be vowed without the words “upon me,” so the words add nothing. Rava’s objection holds that it can. For a valuation said with those words, responsibility follows exactly on the second view. -/
theorem uponMe (view : Nat) :
    ValuationWithoutUponMe.liableForLoss view true true = true ↔ view = 2 := by
  have k := ValuationWithoutUponMe.consequence.2
  simp [ValuationWithoutUponMe.liableForLoss] at *

/-! Lev.27.27 |  | Which consecrated items are subject to misuse?
Douay redeems the unclean beast with the added fifth. Like a non-kosher animal, an item consecrated from the outset and belonging entirely to Heaven is subject to misuse. Offerings in which owners have a share are not. -/
theorem misuse (initial entirelyToHeaven : Bool) :
    InitialConsecrationEntirelyToHeaven.misuse initial entirelyToHeaven = true ↔ initial = true ∧ entirelyToHeaven = true := by
  have k := (InitialConsecrationEntirelyToHeaven.textualCase initial).2
  have k' := InitialConsecrationEntirelyToHeaven.consequence.2
  revert k k'; cases initial <;> cases entirelyToHeaven <;> decide

/-! Lev.27.31 |  | Does the singular verb bar two heirs?
Douay says “if any man will redeem his tithes, he shall add the fifth.” The same singular reasoning would exempt two heirs from the fifth, yet partners add it. The objection stands exactly when the reasoning is the same and partners add the fifth. -/
theorem heirs (sameReasoning partnersAddFifth : Bool) :
    OneHeirSubstitutesOneRedeems.objectionHolds sameReasoning partnersAddFifth = true ↔ sameReasoning = true ∧ partnersAddFifth = true := by
  have k := (OneHeirSubstitutesOneRedeems.consequence partnersAddFifth).2
  revert k; cases sameReasoning <;> cases partnersAddFifth <;> decide

/-! Lev.27.31 |  | Does the added fifth show that redemption lies in the owner’s domain?
The text cites the added fifth. Rabbi Meir’s view fits the teaching unless Rabbi Yoḥanan’s identification of the pious with Rabbi Dosa applies. -/
theorem domain (yohananEquates meirFits : Bool) :
    RedemptionFifthInHisDomain.toMeir yohananEquates meirFits = true ↔ yohananEquates = false ∧ meirFits = true :=
  (RedemptionFifthInHisDomain.textualCase yohananEquates meirFits).2

/-! Lev.27.32 Lev.27.33 |  | Does corruption disqualify the tithe animal?
Douay says the tithe “shall not be chosen neither good nor bad.” Corruption disqualifies only where a blemish does, and a blemish does not disqualify the tithe. -/
theorem corruption (blemishRule corrupt : Bool) :
    CorruptionFollowsTheBlemishRule.disqualified blemishRule corrupt = true ↔ blemishRule = true ∧ corrupt = true := by
  have k := (CorruptionFollowsTheBlemishRule.textualCase corrupt).2
  revert k; cases blemishRule <;> cases corrupt <;> decide

/-! Lev.27.33 |  | Can the tithe be redeemed after slaughter?
Douay ends “and shall not be redeemed.” If the phrase meant only redemption while alive, the tithe could be redeemed after slaughter. Reading it as “not sold” closes that gap. -/
theorem notSold (alive meansNotSold : Bool) :
    NotRedeemedMeansNotSold.redeemable alive meansNotSold = true ↔ alive = false ∧ meansNotSold = false := by
  have k := (NotRedeemedMeansNotSold.textualCase meansNotSold).2
  have k' := (NotRedeemedMeansNotSold.consequence alive).2
  revert k k'; cases alive <;> cases meansNotSold <;> decide

/-! Lev.27.33 |  | Which parts of the slaughtered tithe may be sold?
The decree applies to what was appraised while the animal lived, its meat. The hide, fat, sinews and horns are not. After slaughter, a part may be sold exactly when it was not appraised alive. -/
theorem meat (appraisedAlive : Bool) :
    TitheMeatAfterSlaughter.maySell false (TitheMeatAfterSlaughter.decree appraisedAlive) = true ↔ appraisedAlive = false := by
  cases appraisedAlive
  · exact ⟨fun _ => rfl, fun _ => TitheMeatAfterSlaughter.consequence.2.2⟩
  · rw [TitheMeatAfterSlaughter.consequence.2.1]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

end Bible.RedemptionAgreements
