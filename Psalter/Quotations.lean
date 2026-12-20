import Psalter.Verses
import Citations

/-! Match the actual arguments and word intervals in Citations to the
complete Hebrew Psalter. No Hebrew reference is inferred from its chapter
number in a different edition. -/
namespace Bible.Psalter
open Canon Citations

def locations (e : Excerpt) (edition : Edition) : Option (List Ref) := do
  let line ← findLine book e.hebrew
  let selected ← line.window e.offset e.length
  return places selected edition

def agrees (c : Citation) : Bool :=
  let e := c.text
  match findLine book e.hebrew with
  | none => false
  | some l =>
    decide (l.ref = e.hebrew ∧ (l.words.drop e.offset).take e.length = e.words ∧
            locations e .en = some c.refs)

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem checked : citationsPsa.length = 287 ∧ citationsPsa.all agrees = true := by
  decide

theorem in_directory {c : Citation} (h : c ∈ citationsPsa) : c ∈ directory :=
  List.mem_flatMap.mpr ⟨.Psa, book_complete _, h⟩

theorem quoted {c : Citation} (h : c ∈ citationsPsa) :
    ∃ l, findLine book c.text.hebrew = some l ∧ l.ref = c.text.hebrew ∧
      (l.words.drop c.text.offset).take c.text.length = c.text.sourceWords ∧
      locations c.text .en = some c.refs := by
  have ok := List.all_eq_true.mp checked.2 c h
  rw [c.text.agreement.1]
  unfold agrees at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i l hl
    exact ⟨l, hl, of_decide_eq_true ok⟩

theorem quotation_parallel {c : Citation} (h : c ∈ citationsPsa) (edition : Edition)
    {result : List Ref} (ok : locations c.text edition = some result)
    {r : Ref} (hr : r ∈ result) :
    c.text.hebrew ∈ parallels rows edition .he r := by
  obtain ⟨l, found, atRef, _⟩ := quoted h
  rw [locations, found] at ok
  change (l.window c.text.offset c.text.length).bind (fun span =>
    some (places span edition)) = some result at ok
  obtain ⟨span, win, projected⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj projected
  obtain ⟨row, member, eq⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hr)
  have sub := window_subset l _ _ _ win member
  apply (mem_parallels ..).mpr
  refine ⟨row, List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, in_verses found, sub⟩), eq, ?_⟩
  obtain ⟨part, _, rfl⟩ := List.mem_map.mp sub
  exact congrArg some atRef

/-- Both the English address of the argument and the words compared with
the Talmud come from the same Hebrew window. -/
theorem common_reading {c : Citation} (h : c ∈ citationsPsa) :
    ∃ l, findLine book c.text.hebrew = some l ∧
      (l.words.drop c.text.offset).take c.text.length = c.text.sourceWords ∧
      c.text.checks ∧
      ∃ a ∈ companions c, ∃ link ∈ c.text.imports,
        ∀ r ∈ c.refs, c.text.hebrew ∈ parallels rows .en .he r ∧
          ∃ b ∈ Register.arguments r, b.name = a.name ∧ link ∈ b.imports ∧ b.claim := by
  obtain ⟨l, found, _, words, refs⟩ := quoted h
  obtain ⟨_, assumptions, _, a, ha, link, used, all⟩ := shared_proof c (in_directory h)
  exact ⟨l, found, words, assumptions, a, ha, link, used, fun r hr =>
    ⟨quotation_parallel h .en refs hr, all r hr⟩⟩

end Bible.Psalter
