import VerifiedTalmud.DistinguishingMarksAndWitnesses
import VerifiedTalmud.RavaOnTakingALostSela
import VerifiedTalmud.BearableLoadAndPay
import VerifiedTalmud.LoadingWhenTheOwnerIsAbsent
import VerifiedTalmud.RemovingHairLikeAWomansGarment
import VerifiedTalmud.PreparedNestAndConsecratedNest
import VerifiedTalmud.KillerBirdExemptFromSending
import VerifiedTalmud.RewardNotInThisWorld
import VerifiedTalmud.SeizedFinesAndTheViciousDog
import VerifiedTalmud.PerforatedPotIncrease
import VerifiedTalmud.UnchangedWoolAndFlax
import VerifiedTalmud.WoolThreadsOnLinenGarment
import VerifiedTalmud.NightGarmentAndBlindMansGarment
import VerifiedTalmud.BetrothalDeedRulesAreHalakhot
import VerifiedTalmud.PlottingDivorceWhileShelters
import VerifiedTalmud.PriestlyExclusionsCount
import VerifiedTalmud.ThePaymentIsForTheBadName
import VerifiedTalmud.DefamingAMinorGirl
import VerifiedTalmud.AchanAndTheBetrothedMaiden
import VerifiedTalmud.HandedToHusbandsAgents
import VerifiedTalmud.BothOfThemAndTheUnborn
import VerifiedTalmud.BothOfThemOrTheManAlone
import VerifiedTalmud.MurdererAndBetrothedMaiden
import VerifiedTalmud.SoulAndMightBothNeeded
import VerifiedTalmud.WhoSaysYourBloodIsRedder
import VerifiedTalmud.EsauFieldAndIshmaelRepentance
import VerifiedTalmud.FatherSeenRelation
import VerifiedTalmud.WhichProhibitionsMakeMamzer

namespace Bible.NeighbourAgreements
open Talmud

/-! Deu.22.1 Deu.22.2 Deu.22.3 |  | What does it mean for the owner to seek the lost property?
The discussion reads the waiting period as an opportunity to examine a claim. On the assumption that identifying marks have authority under Torah law, the test for return by marks depends on supplying them. This first case has one claimant. -/
theorem signs (supplied : Bool) :
    DistinguishingMarksAndWitnesses.returnedBySigns true supplied = true ↔ supplied = true := by
  obtain ⟨yes,no⟩ := (DistinguishingMarksAndWitnesses.textualCase true).2
  cases supplied
  · rw [no]
  · rw [yes]

/-! Deu.22.2 |  | What happens when two claimants both describe the same marks?
The discussion compares marks alone, a single witness for the first claimant, and two witnesses for either side. The broader counting model also allows a tie at two or more. Zero means the item remains held. The proof identifies every case in which the model can choose a claimant. -/
theorem evidence (a b : Nat) :
    DistinguishingMarksAndWitnesses.awardTo a b ≠ 0 ↔
    ((2 ≤ a ∧ b < 2) ∨ (2 ≤ b ∧ a < 2)) := by
  obtain ⟨none,right,left,_⟩ := DistinguishingMarksAndWitnesses.consequence.2
  have reference : DistinguishingMarksAndWitnesses.awardTo a b =
      if 2 ≤ a ∧ b < 2 then DistinguishingMarksAndWitnesses.awardTo 2 0
      else if 2 ≤ b ∧ a < 2 then DistinguishingMarksAndWitnesses.awardTo 0 2
      else DistinguishingMarksAndWitnesses.awardTo 0 0 := by
    unfold DistinguishingMarksAndWitnesses.awardTo
    simp [ge_iff_le]
  rw [reference,none,right,left]
  split <;> simp_all <;> omega

/-! Deu.22.1 Deu.22.3 Lev.19.13 |  | What distinguishes Rava’s three violations from the one that remains?
In the lost coin example, taking the coin with intent to steal before the owner gives up hope brings together theft, failure to return and disregard. In the other cases represented here the count is one. -/
theorem coin (early intent : Bool) :
    RavaOnTakingALostSela.violations early intent = 3 ↔ (early = true ∧ intent = true) := by
  cases early
  · rw [(RavaOnTakingALostSela.consequence intent).2.1]
    simp
  · cases intent
    · rw [(RavaOnTakingALostSela.consequence true).2.2]
      decide
    · rw [RavaOnTakingALostSela.textualCase.2]
      decide

/-! Deu.22.4 Exo.23.5 |  | Does the owner have to be present before a passerby helps?
One discussion considers the animal’s capacity. Another reads the doubled verb to include an absent owner. With that reading fixed, imposing both tests leaves only the question about the load. -/
theorem load (bearable present : Bool) :
    (BearableLoadAndPay.mustHelp bearable = true ∧ LoadingWhenTheOwnerIsAbsent.mustHelp present true = true) ↔
    bearable = true := by
  rw [(BearableLoadAndPay.textualCase bearable).2]
  obtain ⟨absent,_,here⟩ := (LoadingWhenTheOwnerIsAbsent.textualCase true).2
  cases present
  · rw [absent]
    simp
  · rw [here]
    simp

/-! Deu.22.5 |  | Which additional circumstance does this reading require?
The baraita distinguishes putting on the clothing from doing so to mingle with another group. This is a historical reading of the verse’s closing expression. In that reading both conditions matter. -/
theorem clothing (garment mingling : Bool) :
    RemovingHairLikeAWomansGarment.abomination garment mingling = true ↔
    (garment = true ∧ mingling = true) := by
  obtain ⟨yes,no⟩ := (RemovingHairLikeAWomansGarment.consequence mingling).2
  cases garment
  · rw [no]
    simp
  · rw [yes]
    simp

/-! Deu.22.6 Deu.22.7 |  | How do the two nest discussions limit the sending rule?
One discussion excludes a nest already prepared. The second identifies exceptions involving a consecrated bird or one under judgment for a death. For a chance encounter, the intersection of their conditions leaves a nest and bird outside all three exceptions. -/
theorem nest (prepared sacred judgment : Bool) :
    (PreparedNestAndConsecratedNest.mitzvaApplies true prepared = true ∧ KillerBirdExemptFromSending.mustSend sacred judgment = true) ↔
    (prepared = false ∧ sacred = false ∧ judgment = false) := by
  rw [(KillerBirdExemptFromSending.textualCase sacred judgment).2]
  cases prepared
  · simp [PreparedNestAndConsecratedNest.mitzvaApplies]
  · rw [(PreparedNestAndConsecratedNest.textualCase true).2]
    simp

/-! Deu.22.7 Deu.5.16 |  | Where does Rabbi Yaakov locate the promise of long life?
Sending away the mother and honouring parents both carry a promise. Rabbi Yaakov reads its fulfilment in the resurrection. His account treats the two commands alike and leaves the result independent of present circumstances. -/
theorem reward (command present future : Bool) :
    (RewardNotInThisWorld.rewardHere command = false ∧ RewardNotInThisWorld.fulfilled present future = true) ↔
    future = true := by
  rw [(RewardNotInThisWorld.textualCase command).2, (RewardNotInThisWorld.consequence present future).2]
  simp

/-! Deu.22.8 |  | How does the roof command extend to a continuing danger?
The discussion uses the roof passage to address a dangerous animal kept on the premises. In its historical model the communal sanction depends on a danger being kept and remaining unremoved. -/
theorem danger (kept removed : Bool) :
    SeizedFinesAndTheViciousDog.excommunicate kept removed = true ↔ (kept = true ∧ removed = false) := by
  obtain ⟨yes,no⟩ := (SeizedFinesAndTheViciousDog.consequence removed).2
  cases kept
  · rw [no]
    simp
  · rw [yes]
    simp

/-! Deu.22.9 |  | What does one part in two hundred mean in the vineyard example?
The discussion considers a plant carried through a vineyard. Assume its starting measure is an exact multiple of two hundred. The threshold used in this reading can then be compared with the increase without rounding. -/
theorem vineyard (start unit increase : Nat) (scale : start = 200 * unit) :
    PerforatedPotIncrease.forbidden (decide (start / 200 ≤ increase)) = true ↔ unit ≤ increase := by
  rw [(PerforatedPotIncrease.textualCase _).2, (PerforatedPotIncrease.consequence start unit).2 scale, decide_eq_true_eq]

/-! Deu.22.11 |  | Which difference in the wool changes the ruling?
The discussion uses the unusual wool of a hybrid animal to test the scope of the woven-garment rule. In the two-category account different rulings occur exactly when one sample has ordinary wool and the other has altered wool. -/
theorem wool (a b : Bool) :
    UnchangedWoolAndFlax.lashes a ≠ UnchangedWoolAndFlax.lashes b ↔ a ≠ b := by
  exact not_congr (UnchangedWoolAndFlax.consequence a b).2.2

/-! Deu.22.11 Deu.22.12 |  | Does reversing the materials preserve the fringe ruling?
The example of wool threads on a linen garment is accepted on either view. For linen threads on wool the result depends on extending the exception to the reverse arrangement. -/
theorem fringe (reverse : Bool) :
    WoolThreadsOnLinenGarment.exempts true true reverse = WoolThreadsOnLinenGarment.exempts false false reverse ↔
    reverse = true := by
  rw [(WoolThreadsOnLinenGarment.textualCase reverse).2]
  obtain ⟨yes,no⟩ := WoolThreadsOnLinenGarment.consequence.2
  cases reverse
  · rw [no]
    decide
  · rw [yes]

/-! Deu.22.12 Num.15.38 Num.15.39 |  | Whose sight matters for a garment’s fringes?
Rabbi Shimon compares the general garment command with the direction to see the fringe. The discussion distinguishes a night garment from one worn by a blind person but visible to others. -/
theorem visible (night others : Bool) :
    NightGarmentAndBlindMansGarment.tzitzitApplies night others = true ↔
    (night = false ∧ others = true) := by
  cases night
  · obtain ⟨yes,no⟩ := (NightGarmentAndBlindMansGarment.consequence false).2
    cases others
    · rw [no]
      decide
    · rw [yes]
      decide
  · rw [(NightGarmentAndBlindMansGarment.textualCase others).2.1]
    simp

/-! Deu.22.16 Jer.32.11 Jer.32.44 | jeremiah | What is shared between Jeremiah’s deed and the discussion of betrothal?
The discussion compares acquisition by written deed in the field passages with the father’s declaration in Deuteronomy. Rava distinguishes accepting a rule from deriving it from this verse. The model checks which of the two settings is in view while keeping his objection to the derivation. -/
theorem deed (field betrothal : Bool) :
    (BetrothalDeedRulesAreHalakhot.acquiresByDeed field betrothal = true ∧
      BetrothalDeedRulesAreHalakhot.fromVerse Catalog.«rava» true = false) ↔
    (field = true ∨ betrothal = true) := by
  rw [(BetrothalDeedRulesAreHalakhot.textualCase field betrothal).2, (BetrothalDeedRulesAreHalakhot.consequence true).2]
  simp

/-! Deu.22.19 Pro.3.29 |  | How does the discussion use the neighbour’s trust in Proverbs?
Alongside the prohibition on dismissal, the discussion cites Proverbs about plotting against someone living in trust. Fix an intention to divorce in its example. The specific criticism concerns continuing to share the home under that intention. -/
theorem trust (together : Bool) :
    PlottingDivorceWhileShelters.condemned true together = true ↔ together = true := by
  obtain ⟨yes,no⟩ := (PlottingDivorceWhileShelters.consequence true).2
  cases together
  · rw [no]
  · rw [yes]

/-! Deu.22.19 Lev.21.7 Lev.21.14 |  | How does Rava count the exceptions in the priestly comparison?
The objection counts a widow in its high-priest example and two named categories in its ordinary-priest example, divorce and release from levirate marriage. This is a count of examples cited in the objection. -/
theorem exclusions (high ordinary total : Nat) (one : high = 1) (two : ordinary = 2) :
    total = high + ordinary ↔ total = 3 := by
  rw [(PriestlyExclusionsCount.textualCase high ordinary).2 one two]

/-! Deu.22.19 Deu.22.20 |  | Which explanation of the payment does Rava defend?
The objection points to the threatened consequence of the accusation. Rava points to the damage to reputation expressly named in the text. The two proposed grounds give different answers precisely when the two facts differ. -/
theorem reputation (defamed danger : Bool) :
    ThePaymentIsForTheBadName.reason true defamed danger ≠ ThePaymentIsForTheBadName.reason false defamed danger ↔
    defamed ≠ danger := by
  rw [(ThePaymentIsForTheBadName.consequence defamed danger).2, (ThePaymentIsForTheBadName.textualCase defamed danger).2]

/-! Deu.22.19 Deu.22.20 |  | How does the discussion limit the specific defamation payment?
Resh Lakish cites the full spelling of the Hebrew term for a young woman. In this historical category test a minor falls outside the particular payment rule. It says nothing about the truth of an accusation. -/
theorem category (minor : Bool) :
    DefamingAMinorGirl.defamerPays true minor = false ↔ minor = true := by
  rw [(DefamingAMinorGirl.consequence minor).2]
  simp

/-! Deu.22.21 Jos.7.15 | achan | How does the discussion connect Achan with the Deuteronomy passage?
The shared expression for a disgraceful deed supplies a verbal analogy. The model records both ends of that analogy. Matching language alone does not establish a historical event. -/
theorem analogy (achanCase betrothal : Bool) :
    AchanAndTheBetrothedMaiden.nevala achanCase betrothal = true ↔
    (achanCase = true ∧ betrothal = true) := by
  obtain ⟨yes,no,other⟩ := (AchanAndTheBetrothedMaiden.textualCase betrothal).2
  cases achanCase
  · rw [other]
    simp
  · cases betrothal
    · rw [no]
      decide
    · rw [yes]
      decide

/-! Deu.22.21 |  | What does the discussion mean by the father’s house?
One reading treats transfer to the husband’s representatives as a change of household status. In that reading the exclusion applies from the transfer itself. -/
theorem household (transferred : Bool) :
    HandedToHusbandsAgents.fatherHouse transferred = true ↔ transferred = false := by
  exact (HandedToHusbandsAgents.textualCase transferred).2

/-! Deu.22.22 Deu.22.25 |  | How do two discussions interpret the words “both of them”?
The first reading requires both parties to be of age. This agrees with the separate discussion of the age condition when the combined flag means that both meet it. Rabbi Yonatan’s alternative reading does not impose the same condition on the man. This compares historical interpretations only. -/
theorem both (he she : Bool) :
    BothOfThemAndTheUnborn.punished he she = true ↔
    BothOfThemOrTheManAlone.manExecuted false (he && she) = true := by
  rw [(BothOfThemAndTheUnborn.consequence he she).2, (BothOfThemOrTheManAlone.textualCase (he && she)).2]
  simp

/-! Deu.22.25 Deu.22.26 Deu.22.27 |  | Which two categories recur in the three discussions of coercion?
The verse compares the assault to murder and explicitly clears the victim. The three discussions draw a further analogy concerning refusal to commit either offence under coercion. Their simplified tests pick out the same pair of categories. The flags concern the coerced actor, never the victim’s culpability. -/
theorem coercion (murder assault : Bool) :
    (MurdererAndBetrothedMaiden.dieRatherThanTransgress murder assault = true ∧
      WhoSaysYourBloodIsRedder.dieRatherThan murder assault = true) ↔
    SoulAndMightBothNeeded.yieldsLife murder assault ≠ false := by
  rw [ne_eq, (SoulAndMightBothNeeded.consequence murder assault).2]
  obtain ⟨first,second⟩ := (MurdererAndBetrothedMaiden.consequence assault murder).2
  obtain ⟨a,b,c⟩ := (WhoSaysYourBloodIsRedder.textualCase murder assault).2
  cases murder
  · cases assault
    · rw [c]
      decide
    · rw [second,a]
      decide
  · rw [first,b]
    simp

/-! Deu.22.27 Gen.25.29 Gen.25.32 Gen.25.34 Jer.4.31 Exo.15.2 | esau | How does the interpretation of Esau’s return from the field reach five?
This homily links “field” to Deuteronomy and weariness to Jeremiah. It draws two readings from Esau’s words in verse 32 and a final one from his treatment of the birthright. Counting those readings gives five. The argument counts interpretive claims without establishing that Esau committed them. -/
theorem field (n : Nat) :
    n = (1 + 1) + (1 + 1) + 1 ↔ n = 5 := by
  have sum := (EsauFieldAndIshmaelRepentance.textualCase 1 1 1 1 1).2 rfl rfl rfl rfl rfl
  exact Iff.of_eq (congrArg (fun k => n = k) sum)

/-! Deu.22.30 |  | Which additional cases are considered in Rav’s reading of the covering?
The traditional discussion asks whether the prohibition extends beyond the explicit reference to a wife. In Rav Giddel’s report of Rav the extension covers either of two cases involving the father. The two descriptions remain distinct. The Italian and Hebrew editions place this verse at 23:1. -/
theorem covering (forced persuaded : Bool) :
    FatherSeenRelation.forbidden forced persuaded = false ↔
    (forced = false ∧ persuaded = false) := by
  exact (FatherSeenRelation.textualCase forced persuaded).2

/-! Deu.22.30 Deu.23.2 |  | When do the historical lineage classifications diverge?
The discussion connects the closing prohibition with the later assembly rule. In this comparison Rabbi Yeshevav’s classification alone includes a union forbidden solely by a positive command. The formalization records a difference of readings. -/
theorem lineage (positive : Bool) :
    WhichProhibitionsMakeMamzer.included positive true ≠ WhichProhibitionsMakeMamzer.included positive false ↔
    positive = true := by
  cases positive
  · rw [(WhichProhibitionsMakeMamzer.textualCase true).2, (WhichProhibitionsMakeMamzer.textualCase false).2]
    decide
  · rw [(WhichProhibitionsMakeMamzer.consequence true).2, (WhichProhibitionsMakeMamzer.consequence false).2]
    decide

end Bible.NeighbourAgreements
