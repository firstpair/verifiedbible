import VerifiedTalmud.AmonAndJehoiakimProvocations
import VerifiedTalmud.TradesOfPerfumersAndTanners
import VerifiedTalmud.WisdomWealthAndPrayer
import VerifiedTalmud.PartitionOfSixHandbreadths
import VerifiedTalmud.HaggaiImpureDeeds
import VerifiedTalmud.IndignationForTheIndividualAndTheCommunity
import VerifiedTalmud.BreadGivenToOneWithoutKnowledge

namespace Bible.ShoreAgreements
open Talmud

/-! Hag.2.9 | haggai | What premise drives Jehoiakim’s boast about light?
Haggai assigns the gold to God. Sanhedrin puts a claim about possessing gold in the king’s mouth and answers it with this verse. The equivalence describes the boast on its own terms. -/
theorem boast (hasGold : Bool) :
    AmonAndJehoiakimProvocations.needsLight hasGold = false ↔ hasGold = true := by
  exact (AmonAndJehoiakimProvocations.consequence hasGold).2

/-! Hag.2.9 | haggai | Can a trade alone settle who becomes wealthy?
Kiddushin cites the ownership of silver and gold in a discussion of occupations and prayer. In Rabbi Meir’s model the result tracks mercy for either value of the trade flag. -/
theorem trade (occupation mercy : Bool) :
    TradesOfPerfumersAndTanners.wealthy occupation mercy = true ↔ mercy = true := by
  rw [(TradesOfPerfumersAndTanners.consequence occupation mercy).2.1]

/-! Hag.2.9 | haggai | What does the instruction to trade honestly and pray require?
Niddah gives two pieces of advice. The effort flag means dealing in good faith. The prayer flag means asking for mercy. The model concerns the conjunction of the recommended steps. -/
theorem effort (honesty prayer : Bool) :
    WisdomWealthAndPrayer.attains honesty prayer = true ↔ honesty = true ∧ prayer = true := by
  cases prayer
  · rw [(WisdomWealthAndPrayer.textualCase honesty).2]
    simp
  · obtain ⟨no, yes⟩ := (WisdomWealthAndPrayer.consequence true).2
    cases honesty
    · rw [no]
      simp
    · rw [yes]
      simp

/-! Hag.2.9 | haggai | When do the two models about wealth give the same verdict?
One discussion speaks of receiving mercy, the other of asking for it. Keep these as separate inputs. The verdicts agree precisely when mercy has the same truth value as the completion of both recommended steps. This states the needed bridge without assuming every prayer has already been granted. -/
theorem comparison (honesty prayer mercy : Bool) :
    (TradesOfPerfumersAndTanners.wealthy honesty mercy = WisdomWealthAndPrayer.attains honesty prayer) ↔
      mercy = (honesty && prayer) := by
  have steps : WisdomWealthAndPrayer.attains honesty prayer = (honesty && prayer) := by
    cases prayer
    · rw [(WisdomWealthAndPrayer.textualCase honesty).2]
      simp
    · obtain ⟨no, yes⟩ := (WisdomWealthAndPrayer.consequence true).2
      cases honesty
      · exact no
      · exact yes
  rw [steps, (TradesOfPerfumersAndTanners.consequence honesty mercy).2.1]

/-! Hag.2.10 | haggai | What changes when the height in the partition example rises by one cubit?
One reading of the later house’s glory concerns its height. With the thickness held at six handbreadths, compare the discussion’s thirty cubits with thirty-one. These dimensions belong to the commentary. -/
theorem partition (taller : Bool) :
    PartitionOfSixHandbreadths.stands (if taller then 31 else 30) 6 = true ↔ taller = false := by
  cases taller
  · simp only [Bool.false_eq_true, ite_false]
    rw [PartitionOfSixHandbreadths.textualCase.2.1]
    simp
  · simp only [ite_true]
    rw [PartitionOfSixHandbreadths.consequence.2]
    simp

/-! Hag.2.15 | haggai | What would clear the offering under both readings?
The discussion considers literal impurity and corrupt deeds counted as impurity. To escape both grounds each must be absent. -/
theorem deeds (literal spoiled : Bool) :
    HaggaiImpureDeeds.impure literal spoiled = false ↔ literal = false ∧ spoiled = false := by
  exact (HaggaiImpureDeeds.textualCase literal spoiled).2

/-! Nam.1.6 | nahum-h5151 | How does the scope of Nahum’s question matter?
The Talmud reads the question about bearing indignation at the level of the community. It assigns the statement about daily indignation to an individual. Changing the subject changes the predicate in that interpretation. -/
theorem subject (individual : Bool) :
    IndignationForTheIndividualAndTheCommunity.bearable individual = true ↔ individual = true := by
  obtain ⟨yes, no⟩ := IndignationForTheIndividualAndTheCommunity.consequence.2
  cases individual
  · rw [no]
  · rw [yes]

/-! Oba.1.7 | obadiah-h5662r edom | Why do companions at the table enter a discussion of knowledge?
Obadiah puts betrayed hospitality beside a lack of understanding. Sanhedrin applies the juxtaposition to giving one’s bread. Fix the act of giving and vary the recipient’s knowledge to test that reading. -/
theorem bread (knows : Bool) :
    BreadGivenToOneWithoutKnowledge.suffers true knows = true ↔ knows = false := by
  exact (BreadGivenToOneWithoutKnowledge.textualCase knows).2

end Bible.ShoreAgreements
