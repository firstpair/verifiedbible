import VerifiedTalmud.RebellionsAndErrors
import VerifiedTalmud.UnwittingInWhat
import VerifiedTalmud.WaitForTheDoubt
import VerifiedTalmud.AnointedPriestAndEarlierSins
import VerifiedTalmud.BloodSpilledOnTheFloor
import VerifiedTalmud.BullBloodRemainder
import VerifiedTalmud.PriestBesideTheGoldenAltar
import VerifiedTalmud.AllFatAndAsItIsRemoved
import VerifiedTalmud.AshPlaceDispute
import VerifiedTalmud.TheWholeBullRemoved
import VerifiedTalmud.ThreeCampsAndTheBurnedBull
import VerifiedTalmud.ThreeCampsDerived
import VerifiedTalmud.ThreeCampsFromThreeVerses
import VerifiedTalmud.WhereTheBullsAreBurned
import VerifiedTalmud.KaretAndSinOfferingForTheCourt
import VerifiedTalmud.MatterLikeAnUnwittingCommunity
import VerifiedTalmud.TribalCourtRuling
import VerifiedTalmud.LeaningOnTheIdolatryGoats
import VerifiedTalmud.DismemberAfterThePortions
import VerifiedTalmud.ApostateForFat
import VerifiedTalmud.OfferingOnlyIfHeWouldRepent
import VerifiedTalmud.RepentingFromKnowledgeAndTheCourt
import VerifiedTalmud.NoDisputeWithinOneCategory
import VerifiedTalmud.PrinceGoatLeaningNotNorth
import VerifiedTalmud.FingerOrPriesthood
import VerifiedTalmud.HandNotStatedForCollection
import VerifiedTalmud.TwoOlivesOfFatAndSeparateAwareness
import VerifiedTalmud.CupMakesItsFellow
import VerifiedTalmud.LambsBeforeGoatsDovesBeforePigeons

namespace Bible.ErrorAgreements
open Talmud

/-! Lev.4.2 2Ki.3.7 2Ki.8.22 Lev.16.16 |  | How does the language of rebellion in Kings distinguish the two terms in Leviticus?
The discussion reads the rebellions of Moab and Edom alongside the sanctuary passage. In its two-term register, code two identifies error through ignorance. -/
theorem errorTerm (rebellion : Bool) :
    RebellionsAndErrors.term rebellion = 2 ↔ rebellion = false := by
  cases rebellion
  · rw [RebellionsAndErrors.consequence.2.2.1]
    decide
  · rw [RebellionsAndErrors.consequence.2.1]
    decide

/-! Lev.4.2 |  | Is ignorance of the penalty enough when the prohibition is known?
The person knows the prohibition but is unaware of the penalty of karet. Rabbi Yohanan accepts this case as inadvertent. Resh Lakish requires ignorance of the prohibition too. -/
theorem penalty (lakish : Bool) :
    UnwittingInWhat.inadvertent false true lakish = true ↔ lakish = false := by
  exact (UnwittingInWhat.textualCase lakish).2

/-! Lev.4.2 |  | When do both readings allow an offering for a doubtful offence?
Rabbi Eliezer permits the offering even before doubt arises. The sages require actual doubt. Taking the intersection gives the cases both permit. -/
theorem doubt (entered : Bool) :
    (WaitForTheDoubt.mayBring true entered = true ∧ WaitForTheDoubt.mayBring false entered = true) ↔
    entered = true := by
  rw [(WaitForTheDoubt.textualCase entered).2, (WaitForTheDoubt.consequence entered).2]
  simp

/-! Lev.4.3 |  | Can a later anointing bring an earlier act under the priest’s rule?
The test concerns status at the time of the act. The earlier-act exclusion still applies if the person holds office when the case comes to light. -/
theorem earlier (anointed beforeOffice : Bool) :
    AnointedPriestAndEarlierSins.bringsForSin anointed beforeOffice = true ↔
    (anointed = true ∧ beforeOffice = false) := by
  cases beforeOffice
  · rw [(AnointedPriestAndEarlierSins.consequence anointed).2]
    simp
  · rw [(AnointedPriestAndEarlierSins.textualCase anointed).2]
    simp

/-! Lev.4.5 |  | Which two conditions govern the priest’s collection?
The discussion distinguishes direct collection from recovery off the floor. Even direct collection must meet the separate requirement concerning lifeblood. -/
theorem collection (direct life : Bool) :
    BloodSpilledOnTheFloor.fitBlood direct life = true ↔ (direct = true ∧ life = true) := by
  cases direct
  · rw [(BloodSpilledOnTheFloor.textualCase life).2]
    simp
  · obtain ⟨no,yes⟩ := (BloodSpilledOnTheFloor.consequence true).2
    cases life
    · rw [no]
      decide
    · rw [yes]
      decide

/-! Lev.4.7 |  | Where does the objection about the remainder begin?
Rav’s rule concerns collection. His interlocutor asks whether the cited words concern the remainder. The five-word citation starts at offset 18 in the discussion, so the objection begins immediately after it. -/
theorem objection (offset : Nat) :
    BullBloodRemainder.atWords ["והא", "בשיריים", "כתיב"] = [offset + 5] ↔
    BullBloodRemainder.atWords ["ואת", "כל", "דם", "הפר", "ישפך"] = [offset] := by
  rw [BullBloodRemainder.analysis.2.2.1, BullBloodRemainder.analysis.2.2.2]
  simp
  omega

/-! Lev.4.7 Lev.4.18 |  | When does the special rule for standing beside the inner altar apply?
The discussion limits the special position to the Day of Atonement and excludes the communal bull. The mention of the inner altar alone cannot establish that position. -/
theorem position (atonement communal : Bool) :
    PriestBesideTheGoldenAltar.insideAltar atonement communal = true ↔ (atonement = true ∧ communal = false) := by
  cases communal
  · rw [(PriestBesideTheGoldenAltar.textualCase atonement).2]
    simp
  · rw [(PriestBesideTheGoldenAltar.consequence atonement).2]
    simp

/-! Lev.4.8 Lev.4.10 |  | What does the comparison to the peace offering add to “all the fat”?
For an item present in the ox but outside the ordinary name for fat, the comparison supplies the missing ground. The model keeps the general phrase fixed while testing the comparison. -/
theorem comparison (parallel : Bool) :
    AllFatAndAsItIsRemoved.coveredBy true parallel true false = true ↔ parallel = true := by
  cases parallel
  · rw [(AllFatAndAsItIsRemoved.textualCase true).2]
  · rw [(AllFatAndAsItIsRemoved.consequence true false).2.2.1]

/-! Lev.4.12 |  | Can the authorities agree on ashes yet disagree about the site?
Holding the ash requirement fixed isolates the proposed difference over a slope. The site tests then diverge exactly when their slope requirements differ. -/
theorem slope (ashes a b : Bool) :
    AshPlaceDispute.differ ashes a ashes b = true ↔ a ≠ b := by
  exact (AshPlaceDispute.consequence ashes a b).2

/-! Lev.4.11 Lev.4.12 |  | Does the repeated word “bull” still cover the whole remainder?
The word continues to identify the animal after the earlier rite. The instruction to take the whole applies even where portions have already been offered. -/
theorem whole (parts : Bool) :
    TheWholeBullRemoved.calledBull true true = true ↔ TheWholeBullRemoved.removesAll true parts = true := by
  exact iff_of_true (TheWholeBullRemoved.textualCase true).2 (TheWholeBullRemoved.consequence parts).2

/-! Lev.4.12 |  | Does leaving the first camp settle both questions?
Once one boundary is crossed the garment rule applies. In the same case the place requirement still depends on passage beyond all three camps. -/
theorem boundary (three : Bool) :
    (ThreeCampsAndTheBurnedBull.garmentsDefiled true three = true ∧ ThreeCampsAndTheBurnedBull.burnedAtPlace three true = false) ↔
    three = false := by
  rw [(ThreeCampsAndTheBurnedBull.textualCase three).2.1]
  cases three
  · rw [(ThreeCampsAndTheBurnedBull.consequence true).2.2]
    decide
  · rw [(ThreeCampsAndTheBurnedBull.consequence true).2.1]
    decide

/-! Lev.4.12 Lev.4.21 Lev.16.27 |  | Do the three ways of counting camp boundaries agree?
The two calves are both taken outside. The Day of Atonement supplies a third occurrence. Compare successive increments, the fixed verse count and the sum of one contribution from each occurrence. -/
theorem camps (a b c : Nat) (first : a = 1) (next : b = a + 1) (last : c = b + 1) :
    c = ThreeCampsFromThreeVerses.campsFromVerses ↔ c = a + 1 + 1 := by
  have fixed := (ThreeCampsFromThreeVerses.consequence _).2 rfl
  have sum := (WhereTheBullsAreBurned.textualCase a 1 1).2 first rfl rfl
  have count := (ThreeCampsDerived.consequence a b c).2 first next last
  exact iff_of_true (count.trans fixed.symm) (count.trans sum.symm)

/-! Lev.4.13 Lev.4.22 Deu.17.8 |  | Which matters meet both the court and elder tests?
The discussion transfers the category of matter from the unwitting assembly to the elder’s dispute. Both tests ask about karet for deliberate violation and a sin offering for inadvertence. The equivalence concerns these two conditions alone. -/
theorem matter (k o : Bool) :
    KaretAndSinOfferingForTheCourt.liable k o = true ↔ MatterLikeAnUnwittingCommunity.elderLiable k o = true := by
  obtain ⟨both,noOffer,noKaret⟩ := (KaretAndSinOfferingForTheCourt.textualCase k o).2
  cases k
  · rw [noKaret, (MatterLikeAnUnwittingCommunity.consequence o).2.2]
  · cases o
    · rw [noOffer, (MatterLikeAnUnwittingCommunity.consequence false).2.1]
    · rw [both, MatterLikeAnUnwittingCommunity.textualCase.2]

/-! Lev.4.13 Lev.4.14 |  | When does a local ruling separate the two views?
Fix a tribal court outside the great court. For Rabbi Yehuda the decisive question is whether the tribe acted. The sages exclude the local ruling in this example. -/
theorem localCourt (acted : Bool) :
    (TribalCourtRuling.yehudaLiable acted = true ∧ TribalCourtRuling.sagesLiable false = false) ↔
    acted = true := by
  rw [(TribalCourtRuling.textualCase acted).2, TribalCourtRuling.consequence.2]
  simp

/-! Lev.4.15 |  | Does the elders’ gesture extend to the communal goats?
The elders’ hands on the calf provide the common starting point. In the goat case the extension depends on adopting Rabbi Shimon’s view. -/
theorem elders (shimon : Bool) :
    (LeaningOnTheIdolatryGoats.leaning true shimon = true ∧ LeaningOnTheIdolatryGoats.leaning false shimon = true) ↔
    shimon = true := by
  rw [(LeaningOnTheIdolatryGoats.textualCase true shimon).2, (LeaningOnTheIdolatryGoats.textualCase false shimon).2]
  simp

/-! Lev.4.19 Lev.4.20 Lev.4.21 |  | What marks the transition to the next stage?
The discussion treats the portions as coming from the whole. For an offering it places their removal before further division. -/
theorem sequenceRule (taken : Bool) :
    DismemberAfterThePortions.mayDismember taken true = true ↔ taken = true := by
  obtain ⟨no,yes⟩ := (DismemberAfterThePortions.consequence true).2
  cases taken
  · rw [no]
  · rw [yes]

/-! Lev.4.22 |  | Does deliberate disregard of one rule exclude an offering for another?
The discussion considers fat and blood as separate prohibitions. With deliberate disregard of the first fixed, eligibility for the second turns on whether the disqualification extends across categories. -/
theorem extension (spreads : Bool) :
    ApostateForFat.brings true spreads = true ↔ spreads = false := by
  exact (ApostateForFat.textualCase spreads).2

/-! Lev.4.22 Lev.4.23 |  | How do the two tests of repentance compare?
Fix an unwitting act. Asking whether knowledge would have changed the person’s conduct now gives the same decision as the two-part test of inadvertence and repentance. -/
theorem knowledge (retract : Bool) :
    OfferingOnlyIfHeWouldRepent.brings retract = true ↔ RepentingFromKnowledgeAndTheCourt.bringsOffering true retract = true := by
  rw [(OfferingOnlyIfHeWouldRepent.textualCase retract).2, (RepentingFromKnowledgeAndTheCourt.textualCase true retract).2]
  simp

/-! Lev.4.23 |  | What if the person never intended the act itself?
The discussion draws a distinction between acting without intending the act and intending it under a mistake. Holding the breach fixed exposes this distinction. -/
theorem intention (unintended : Bool) :
    NoDisputeWithinOneCategory.liable unintended true = true ↔ unintended = false := by
  obtain ⟨no,yes⟩ := (NoDisputeWithinOneCategory.consequence true).2
  cases unintended
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Lev.4.24 Num.7.16 |  | Which feature carries over to Nahshon’s goat?
The prince’s offering joins the laying on of a hand with a place requirement. The comparison to Nahshon carries over the gesture alone. The equivalence records the two different outcomes for his goat. -/
theorem gesture :
    PrinceGoatLeaningNotNorth.needsLeaning false true = true ↔ PrinceGoatLeaningNotNorth.needsNorth false true = false := by
  obtain ⟨yes,no⟩ := PrinceGoatLeaningNotNorth.consequence.2
  exact iff_of_true yes no

/-! Lev.4.25 Lev.14.16 |  | Which words can signal the right hand?
The discussion compares references to a finger and to priestly office. Under the reading that accepts either signal, the inference fails precisely when both are absent. -/
theorem signals (finger priest : Bool) :
    FingerOrPriesthood.rightHandOnly finger priest = false ↔ (finger = false ∧ priest = false) := by
  exact (FingerOrPriesthood.consequence finger priest).2

/-! Lev.4.25 |  | Does the reference to the finger reach back to collection?
With no express hand requirement for collection, Rabbi Shimon restricts the phrase to the following action. In that setting the backward reading and the exclusion of the left hand stand or fall together. -/
theorem reach (shimon : Bool) :
    HandNotStatedForCollection.interpretedFor true shimon = true ↔ HandNotStatedForCollection.leftInvalid false shimon = true := by
  cases shimon
  · rw [HandNotStatedForCollection.consequence.2.2.2, HandNotStatedForCollection.textualCase.2.2.1]
  · rw [HandNotStatedForCollection.consequence.2.1, HandNotStatedForCollection.textualCase.2.1]

/-! Lev.4.26 |  | Does learning of two breaches separately divide the offerings?
The discussion imagines two measures of prohibited fat and two moments of discovery. Under that assumption Rabbi Yohanan counts two liabilities. Resh Lakish requires a further distinction involving atonement. -/
theorem awareness (yohanan : Bool) :
    TwoOlivesOfFatAndSeparateAwareness.liableTwo yohanan true = true ↔ yohanan = true := by
  exact (TwoOlivesOfFatAndSeparateAwareness.textualCase yohanan).2

/-! Lev.4.25 Lev.4.30 |  | What does the two-cup count leave undecided?
The discussion compares “its blood” with “all its blood” in Hebrew. Counting one used cup and one left over gives the same total as counting two proposed fates for the other cup. This arithmetic leaves the choice between rejection and remainder open. -/
theorem cups (used left total : Nat) (u : used = 1) (l : left = 1) :
    used + left = total ↔ 1 + 1 = total := by
  rw [(CupMakesItsFellow.consequence used left).2 u l,
      (CupMakesItsFellow.textualCase 1 1).2 rfl rfl]

/-! Lev.4.28 Lev.4.32 |  | How can one reversal affect the ranking of the two offerings?
The goat comes before the ewe here. In Rabbi Shimon’s argument a single reversed sequence suffices to show that the usual order gives neither animal priority. The model compares five occurrences with one in the opposite order. -/
theorem order :
    LambsBeforeGoatsDovesBeforePigeons.equalRank 5 1 = true ↔ LambsBeforeGoatsDovesBeforePigeons.equalRank 1 5 = true := by
  obtain ⟨forward,reverse⟩ := LambsBeforeGoatsDovesBeforePigeons.consequence.2
  exact iff_of_true forward reverse

end Bible.ErrorAgreements
