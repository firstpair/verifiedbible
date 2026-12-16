import VerifiedTalmud.WhenceTheWorldDrinks
import VerifiedTalmud.DeepCallsToDeepAtTheLibation
import VerifiedTalmud.PillarsOfTheEarth
import VerifiedTalmud.WorldStandsForOneRighteous
import VerifiedTalmud.StormWindToConquerTheWorld
import VerifiedTalmud.JoshuaDustAnalogy
import VerifiedTalmud.ThreeShabbatMealsAndBoundlessPortion
import VerifiedTalmud.BlessingBeyondEnough
import VerifiedTalmud.YohananAndTheLastWordOfTheBlessing
import VerifiedTalmud.DaughterFirstSign
import VerifiedTalmud.DaughterOfTheSonInBenjamin

namespace Bible.StormAgreements
open Talmud

/-! Job.36.27 | job | When do the two accounts of the rain give different answers?
Job describes rising drops and falling showers. The discussion asks whether the source is the ocean or water above. The imported evaluations disagree exactly when one source is affirmed and the other denied. -/
theorem rain (sea sky : Bool) :
    WhenceTheWorldDrinks.wateredFrom sea sky true ≠
      WhenceTheWorldDrinks.wateredFrom sea sky false ↔
    (sea = true ∧ sky = false) ∨ (sea = false ∧ sky = true) := by
  have readings := (WhenceTheWorldDrinks.textualCase sea sky).2
  rw [readings.1, readings.2]
  cases sea <;> cases sky <;> decide

/-! Psa.41.8 |  | What does the libation interpretation require from the two depths?
In the commentary, fix a water libation and an active upper deep. For a call to occur without the water being held back, the festival and the response below must coincide. The ritual setting comes from the commentary. -/
theorem depths (festival lower : Bool) :
    (DeepCallsToDeepAtTheLibation.deepCalls true festival = true ∧
     DeepCallsToDeepAtTheLibation.holdsBack true lower = false) ↔
    (festival = true ∧ lower = true) := by
  rw [(DeepCallsToDeepAtTheLibation.textualCase festival).2,
    (DeepCallsToDeepAtTheLibation.consequence lower).2]
  simp

/-! Pro.10.25 |  | How does the one-pillar reading relate to the single righteous person?
Two discussions draw on the foundation image. One counts a single pillar in its third view, while the other asks whether even one righteous person suffices. Using the pillar count as a threshold, the numerical criteria agree for every count. This comparison concerns the interpretations, without identifying a person with a physical pillar. -/
theorem foundation (n : Nat) : WorldStandsForOneRighteous.worldStands n = true ↔
    PillarsOfTheEarth.pillars 2 ≤ n := by
  rw [PillarsOfTheEarth.consequence.2.2.2]
  cases n with
  | zero => rw [(WorldStandsForOneRighteous.textualCase 0).2.2.1]; decide
  | succ k => exact iff_of_true (WorldStandsForOneRighteous.textualCase k).2.2.2 (by omega)

/-! Ezk.1.4 | ezekiel | What gives the north wind a universal scope in this interpretation?
Ezekiel describes a wind from the north. The commentary interprets it through a ruler and the extent of his rule. Failure of either condition blocks the universal conclusion in that model. -/
theorem north (rule universal : Bool) :
    StormWindToConquerTheWorld.worldUnder rule universal = false ↔
    rule = false ∨ universal = false := by
  have casesByExtent := (StormWindToConquerTheWorld.textualCase rule).2
  cases universal
  · rw [casesByExtent.2]; simp
  · rw [casesByExtent.1]; simp

/-! Nam.1.3 | nahum-h5151 | Can the two mentions of dust be less than ten word positions apart?
The explanation and the citation describe dust in connection with the clouds. The imported positions put one occurrence before position eleven and the other after twenty. This gives a lower bound on the separation without assuming that all the intervening words belong to the verse. -/
theorem dust (gap : Nat) :
    let hits := JoshuaDustAnalogy.hits
    gap + hits.headD 0 = hits.reverse.headD 0 ↔
    gap = hits.reverse.headD 0 - hits.headD 0 ∧ 11 ≤ gap := by
  have first := JoshuaDustAnalogy.textualCase.2.2.1
  have last := JoshuaDustAnalogy.consequence.2.1
  dsimp only
  omega

/-! Zep.1.15 | zephaniah-h6846h | Which of the two meal counts reaches the threshold in the commentary?
The discussion links the repeated word “day” to the day of wrath. It compares three Sabbath meals with two and names three ordeals. The counts come from that reading of the passage. -/
theorem wrath (n : Nat) (casesOnly : n = 2 ∨ n = 3) :
    ThreeShabbatMealsAndBoundlessPortion.rescuedFrom n = 3 ↔ 2 < n := by
  have outcomes := ThreeShabbatMealsAndBoundlessPortion.textualCase.2
  rcases casesOnly with h | h <;> subst n
  · rw [outcomes.2]; decide
  · rw [outcomes.1]; decide

/-! Zep.1.15 Num.27.8 | zephaniah-h6846h | How do the two discussions use the word for wrath?
Both discussions connect the Hebrew wording of transfer and wrath. One distinguishes inheritance from consolation. The other asks whether a student counts as a successor when there is no son. Keeping those questions independent, the paired conclusions hold precisely for the consolation setting and the student criterion. -/
theorem successor (inheritance studentView : Bool) :
    (DaughterFirstSign.prefersSon inheritance = false ∧
      DaughterOfTheSonInBenjamin.lacksSuccessor false true studentView = false) ↔
    inheritance = false ∧ studentView = true := by
  rw [(DaughterFirstSign.textualCase inheritance).2]
  have casesByView := DaughterOfTheSonInBenjamin.consequence.2
  cases studentView
  · rw [casesByView.1]; simp
  · rw [casesByView.2]; simp

/-! Mal.3.10 | malachi | Which omission makes the storehouse test fail?
The imported reading requires the whole tithe and delivery to the storehouse. Negating that conjunction distinguishes either omission from the promise of plenty in the verse. -/
theorem storehouse (whole delivered : Bool) :
    BlessingBeyondEnough.blessed whole delivered = false ↔ whole = false ∨ delivered = false := by
  rw [← Bool.not_eq_true, (BlessingBeyondEnough.textualCase whole delivered).2]
  cases whole <;> cases delivered <;> decide

/-! Mal.3.10 | malachi | How much longer is the gloss ending with the same word?
The Hebrew phrase ending with “enough” receives a longer explanation. The imported text gives the same opening and closing words and two more words in the gloss. Subtraction therefore recovers the original length exactly. -/
theorem enough (n : Nat) :
    let a := (YohananAndTheLastWordOfTheBlessing.words.drop 22).take 3
    let b := (YohananAndTheLastWordOfTheBlessing.words.drop 30).take 5
    n = a.length ↔ n = b.length - 2 ∧ a.head? = b.head? ∧ a.getLast? = b.getLast? := by
  have facts := YohananAndTheLastWordOfTheBlessing.consequence.2
  dsimp only at facts ⊢
  rw [← facts.2.2, Nat.add_sub_cancel]
  exact ⟨fun h => ⟨h, facts.1, facts.2.1⟩, And.left⟩

end Bible.StormAgreements
