import Editions.Library
import Citations

/-! The Hebrew address and offsets are extracted from the theorem type.
Compare its interval against the words stored with the whole source verse.
The compiled audit also tokenizes each pointed verse independently. -/
namespace Bible.Editions
open Canon Citations

def agrees (c : Citation) : Bool :=
  let e := c.text
  match find texts .he e.hebrew with
  | none => false
  | some l =>
    decide ((l.consonants.drop e.offset).take e.length = e.words) &&
      c.refs.all fun r => decide (r ∈ l.douay e.hebrew.book)

set_option maxRecDepth 24576
set_option maxHeartbeats 48000000

theorem all_matched : ∀ b, (forBook b).all agrees = true := by
  intro b
  cases b <;> decide

theorem matching {c : Citation} (hc : c ∈ directory) :
    ∃ l, find texts .he c.text.hebrew = some l ∧
      (l.consonants.drop c.text.offset).take c.text.length = c.text.sourceWords ∧
      ∀ r ∈ c.refs, c.text.hebrew ∈ fromDouay texts .he r := by
  have h := hc
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp h
  have ok := List.all_eq_true.mp (all_matched b) c hb
  unfold agrees at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i l hl
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    refine ⟨l, hl, ok.1.trans c.text.agreement.1.symm, fun r hr => ?_⟩
    exact (parallel_iff ..).mpr ((mem_toDouay ..).mpr ⟨l, hl, of_decide_eq_true (ok.2 r hr)⟩)

/-- Every registered quotation has its complete Hebrew verse and an
argument using the same Talmud theorem at every cited Douay address. -/
theorem shared_reading {c : Citation} (hc : c ∈ directory) :
    ∃ l, find texts .he c.text.hebrew = some l ∧
      (l.consonants.drop c.text.offset).take c.text.length = c.text.sourceWords ∧
      c.text.checks ∧ 3 ≤ c.text.sourceWords.length ∧
      ∃ a ∈ companions c, ∃ link ∈ c.text.imports,
        ∀ r ∈ c.refs, c.text.hebrew ∈ fromDouay texts .he r ∧
          ∃ b ∈ Register.arguments r, b.name = a.name ∧ link ∈ b.imports ∧ b.claim := by
  obtain ⟨l, found, words, refs⟩ := matching hc
  obtain ⟨eq, checks, size, a, ha, link, used, all⟩ := shared_proof c hc
  rw [← eq] at size
  exact ⟨l, found, words, checks, size, a, ha, link, used, fun r hr => ⟨refs r hr, all r hr⟩⟩

end Bible.Editions
