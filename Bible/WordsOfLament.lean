import Bible.Catalog
import VerifiedTalmud.EclipseOmens
import VerifiedTalmud.JeremiahAndTheWolves
import VerifiedTalmud.TorahBlessingAndHumility
import VerifiedTalmud.TorahBlessingExplanation
import VerifiedTalmud.TwoLamentationsGlosses

namespace Bible.WordsOfLament

open Talmud

/-! Jer.10.2 | gentile | Does exchanging the two times of the eclipse change the warning about the nations?
Sukkah 29a records two orders for interpreting an eclipse. In the order modelled here, delay belongs to the entry and haste to the exit. Reversing the time reverses the answer about delay, while the noun for the nations remains the same in both clauses of the quotation. -/
theorem signs (entry : Bool)
    (noun : String) :
    (EclipseOmens.paragraph12[38]? = some noun ∧ EclipseOmens.paragraph12[47]? = some noun ∧
      EclipseOmens.slow entry = true ∧ EclipseOmens.slow (!entry) ≠ true) ↔
    noun = "הגוים" ∧ entry = true := by
  have a : EclipseOmens.paragraph12[38]? = some "הגוים" := rfl
  have b : EclipseOmens.paragraph12[47]? = some "הגוים" := rfl
  rw [a,b,Option.some.injEq,(EclipseOmens.textualCase entry).2,Ne,(EclipseOmens.textualCase (!entry)).2]
  cases entry <;> simp [eq_comm]

/-! Lam.1.18 Lam.4.20 2Ch.35.23 2Ch.35.24 2Ch.35.25 | jeremiah josiah | Which of the two laments does Jeremias hear before speaking over Josias?
The account in Taanit 22b puts the confession of justice on the lips of the dying king. Jeremias then begins the lament about the breath of our mouth. The order of the words is taken from the Talmud passage. Chronicles records the wound, death and lamentation. -/
theorem dyingKing (complaint : Talmud.Person → Bool)
    (heard : List String) :
    (JeremiahAndTheWolves.inPassage Catalog.jeremiah = true ∧
      (JeremiahAndTheWolves.words.drop 29).take 6 = heard ∧
      heard ≠ (JeremiahAndTheWolves.words.drop 42).take 4 ∧
      JeremiahAndTheWolves.justifiesJudgment true (complaint Catalog.josiah) = true) ↔
    heard = ["צדיק","הוא","ה'","כי","פיהו","מריתי"] ∧ complaint Catalog.josiah = false := by
  have h := JeremiahAndTheWolves.textualCase (complaint Catalog.josiah)
  have j : JeremiahAndTheWolves.inPassage Catalog.jeremiah = true := h.1.1
  rw [j,h.1.2.2.2,h.2]
  constructor
  · rintro ⟨_,a,_,b⟩
    exact ⟨a.symm,by simpa using b⟩
  · rintro ⟨rfl,e⟩
    rw [e]
    exact ⟨rfl,rfl,by decide,rfl⟩

/-! Jer.9.12 Jer.9.13 |  | Which response to the question about the ruined land occurs in both discussions?
Nedarim 81a distinguishes the question to the sages and prophets from the answer in the next verse. Bava Metzia 85b also relates it to the omission of a blessing before study. Even if both human attempts are allowed to vary, the explanation in these models requires the divine answer and the omission. -/
theorem beforeStudy (answer blessed : Bool) :
    (∀ sages prophets, TorahBlessingExplanation.explained sages prophets answer = true ∧
      TorahBlessingAndHumility.blessedFirst blessed = false) ↔ answer = true ∧ blessed = false := by
  constructor
  · intro h
    exact ⟨(TorahBlessingExplanation.consequence false false answer).2.mp (h false false).1,
      (TorahBlessingAndHumility.textualCase blessed).2.mp (h false false).2⟩
  · rintro ⟨a,b⟩ s p
    exact ⟨(TorahBlessingExplanation.consequence s p answer).2.mpr a,
      (TorahBlessingAndHumility.textualCase blessed).2.mpr b⟩

/-! Lam.1.10 Lam.1.17 | israel | Whose example follows the quotation about the enemies around Jacob?
Yevamot 16b first discusses what the enemy reached for in the sanctuary. The later quotation names Jacob. Taking the speakers in the two parts separately puts Rabbi Yonatan before that second quotation and leaves Rav as the sole author of the example after it. -/
theorem twoGlosses (before after : Talmud.Person) :
    (TwoLamentationsGlosses.inPassage Catalog.israel = true ∧
      (TwoLamentationsGlosses.readings.filter fun x => x.2 < 30).map Prod.fst = [before] ∧
      (TwoLamentationsGlosses.readings.filter fun x => x.2 > 56).map Prod.fst = [after]) ↔
    before = Talmud.Catalog.«rabbi-yonatan» ∧ after = Talmud.Catalog.rav := by
  have j : TwoLamentationsGlosses.inPassage Catalog.israel = true := TwoLamentationsGlosses.textualCase.1.2.2.2.1
  rw [j,TwoLamentationsGlosses.consequence.2.1,TwoLamentationsGlosses.textualCase.2]
  simp [eq_comm]

end Bible.WordsOfLament
