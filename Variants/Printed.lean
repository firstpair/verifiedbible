import Variants.Index

/-! Audit each printed difference. The English and non-English verses
use the same word and gap representation. A form can consist of more
than one word, for example the Synodal name of the Red Sea. -/
namespace Bible.Variants
open Canon Editions Versions

def containsForm (l : Line) (key : Key) : Bool :=
  (l.wording.rest.map Prod.fst).any fun f =>
    decide (f.spelling = some key) && decide (f.word ≠ "")

def recorded (texts : Collection Version) (lang : Version) (pair : Ref × Key) : Bool :=
  (find texts lang pair.1).any fun l => containsForm l pair.2

theorem recorded_iff (texts : Collection Version) (lang : Version) (s : Ref) (k : Key) :
    recorded texts lang (s,k) = true ↔
      ∃ l, find texts lang s = some l ∧
        ∃ f ∈ l.wording.rest.map Prod.fst, f.spelling = some k ∧ f.word ≠ "" := by
  unfold recorded
  cases find texts lang s <;>
    simp [Option.any, containsForm, List.any_eq_true, decide_eq_true_eq]

theorem exact_word {texts : Collection Version} {lang : Version} {s : Ref} {k : Key}
    (h : recorded texts lang (s,k) = true) :
    ∃ l, find texts lang s = some l ∧
      ∃ f ∈ l.wording.formsFor k, f.spelling = some k ∧ f.word ≠ "" ∧
        ∃ left right, l.text = left ++ f.word ++ right := by
  obtain ⟨l,hit,f,member,spelling,nonempty⟩ := (recorded_iff ..).mp h
  have shown := (mem_formsFor l.wording k f).mpr
    ⟨member,by simp [Form.keys,spelling]⟩
  exact ⟨l,hit,f,shown,spelling,nonempty,printed_word shown⟩

end Bible.Variants
