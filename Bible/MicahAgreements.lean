import VerifiedTalmud.EggOfAnImpureBird
import VerifiedTalmud.SagesLikeGrassOfTheField
import VerifiedTalmud.SleepingInCoupleRoom
import VerifiedTalmud.SheerahIsFoodOrConjugalRights
import VerifiedTalmud.JudgesOfIsraelAndThreeCalamities
import VerifiedTalmud.ThreeDecreesForThreeSins
import VerifiedTalmud.BitterWatersAndClustersCeased
import VerifiedTalmud.EyesDimmedAndWitnessesWithin

namespace Bible.MicahAgreements
open Talmud

/-! Mic.1.8 Isa.13.21 Lev.11.16 | micah-h4318k | Why bring the cry of a bird into a discussion of eggs?
The lament gives another use of the bird name. The imported dietary argument needs both the bird’s classification and the division of the expression into two written words. Hearing the comparison in Micah alone leaves those premises open. -/
theorem bird (impure divided : Bool) :
    EggOfAnImpureBird.eggForbidden impure divided = true ↔ impure = true ∧ divided = true := by
  exact (EggOfAnImpureBird.textualCase impure divided).2

/-! Mic.1.14 | micah-h4318k | How does the reading about forsaking David’s house restrict the warning to kings?
In the discussion of the houses of Achzib, fix the addressee as a king of Israel. In this case the imported predicate turns on departure from David’s house. This applies the interpretation to the kings in the verse. -/
theorem house (left : Bool) :
    SagesLikeGrassOfTheField.forsaken left true = true ↔ left = true := by
  obtain ⟨yes, no⟩ := (SagesLikeGrassOfTheField.consequence true).2
  cases left
  · rw [no]
  · rw [yes]

/-! Mic.2.9 | micah-h4318k | Which circumstance makes the lodging an intrusion?
The prophet speaks of women driven out of their homes. Rav applies the image to an intruder sleeping where a couple lodges. The conditions describe this particular application. -/
theorem lodging (sleeps couple : Bool) :
    SleepingInCoupleRoom.censured sleeps couple = true ↔ sleeps = true ∧ couple = true := by
  exact (SleepingInCoupleRoom.textualCase sleeps couple).2

/-! Mic.3.3 Exo.21.10 Gen.31.50 Lev.18.6 | micah-h4318k | Do both readings attach food to the same word?
The first reading uses the language of eating flesh in Micah to interpret she’era. Rabbi Elazar assigns food to onata instead. Code the first word and food as zero in their respective lists. -/
theorem food (elazar : Bool) :
    SheerahIsFoodOrConjugalRights.meaning 0 elazar = 0 ↔ elazar = false := by
  cases elazar
  · rw [SheerahIsFoodOrConjugalRights.textualCase.2.1]
    simp
  · rw [SheerahIsFoodOrConjugalRights.consequence.2.1]
    decide

/-! Mic.3.9 Mic.3.10 Mic.3.11 Mic.3.12 | micah-h4318k jerusalem | How can the count of corrupt payments be checked against the three decrees?
Judges take bribes, priests teach for hire and prophets divine for money. Count the first two once each. The calamity sum in one discussion matches the field, heaps and forest in the other exactly when the last category contributes one. This compares categories, leaving the number of individual transactions open. -/
theorem decrees (money : Nat) :
    JudgesOfIsraelAndThreeCalamities.calamities 1 1 money = ThreeDecreesForThreeSins.decrees ↔ money = 1 := by
  rw [(JudgesOfIsraelAndThreeCalamities.consequence money).2.2, (ThreeDecreesForThreeSins.textualCase 3).2 rfl]
  omega

/-! Mic.7.1 Mic.7.2 | micah-h4318k | What does the missing cluster convey in the discussion of two teachers?
The prophet moves from a search for fruit to a search for an upright person. The discussion applies the cluster to a pair of teachers. With Yose ben Yoezer gone, the pair is lost regardless of the other teacher’s survival. -/
theorem cluster (other : Bool) :
    BitterWatersAndClustersCeased.clustersRemain false other = true ↔ False := by
  rw [(BitterWatersAndClustersCeased.consequence other).2]
  decide

/-! Mic.7.5 Hab.2.11 Isa.43.12 Psa.90.11 | micah-h4318k | How many witnesses can there be when speech seems private?
The warning about guarding one’s mouth leads to a question about witnesses. Select one interpretation at a time. The two accompanying angels exceed the single soul by one witness. -/
theorem witnesses (angels : Bool) :
    EyesDimmedAndWitnessesWithin.witnessesWithin angels (!angels) = 2 ↔ angels = true := by
  obtain ⟨two, one⟩ := EyesDimmedAndWitnessesWithin.consequence.2
  cases angels
  · change EyesDimmedAndWitnessesWithin.witnessesWithin false true = 2 ↔ false = true
    rw [one]
    decide
  · change EyesDimmedAndWitnessesWithin.witnessesWithin true false = 2 ↔ true = true
    rw [two]
    simp

end Bible.MicahAgreements
