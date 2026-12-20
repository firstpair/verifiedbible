import Canon.Keys

/-!
A printed occurrence is a word of the actual text. Keep the spaces and
punctuation between words unmodified. One printed word can supply both
a spelling heading and the more general title key.
-/
namespace Bible.Canon

structure Form where
  word : String
  spelling : Option Key
  deriving Repr

def Form.title (f : Form) : Bool :=
  f.word = "Lord" || f.word = "God" || f.word = "LORD" || f.word = "GOD"

def Form.keys (f : Form) : List Key :=
  f.spelling.toList ++ if f.title then [.lord] else []

structure Wording where
  opening : String
  rest : List (Form × String)
  sourceTitle : Bool
  deriving Repr

def Wording.render : List (Form × String) → String
  | [] => ""
  | (form, gap) :: xs => form.word ++ gap ++ render xs

def Wording.text (w : Wording) := w.opening ++ render w.rest

def Wording.keys (w : Wording) :=
  w.rest.flatMap (fun p => p.1.keys) ++ if w.sourceTitle then [.lord] else []

def Wording.formsFor (w : Wording) (k : Key) :=
  (w.rest.map Prod.fst).filter fun f => decide (k ∈ f.keys)

theorem mem_formsFor (w : Wording) (key : Key) (f : Form) :
    f ∈ w.formsFor key ↔ f ∈ w.rest.map Prod.fst ∧ key ∈ f.keys := by
  simp only [Wording.formsFor, List.mem_filter, decide_eq_true_eq]

theorem wording_keys (w : Wording) (key : Key) :
    key ∈ w.keys ↔ (∃ f, f ∈ w.formsFor key) ∨ key = Key.lord ∧ w.sourceTitle = true := by
  have extra : key ∈ (if w.sourceTitle then [Key.lord] else []) ↔
      key = Key.lord ∧ w.sourceTitle = true := by
    cases w.sourceTitle <;> simp
  rw [Wording.keys, List.mem_append, extra]
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h
    obtain ⟨p, hp, hk⟩ := List.mem_flatMap.mp h
    exact ⟨p.1, (mem_formsFor ..).mpr ⟨List.mem_map_of_mem hp, hk⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨shown, used⟩ := (mem_formsFor ..).mp hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp shown
    exact List.mem_flatMap.mpr ⟨p, hp, used⟩

theorem rendered_word (parts : List (Form × String)) (f : Form)
    (h : f ∈ parts.map Prod.fst) :
    ∃ left right, Wording.render parts = left ++ f.word ++ right := by
  induction parts with
  | nil => simp at h
  | cons head tail ih =>
    obtain ⟨word,gap⟩ := head
    rcases List.mem_cons.mp h with eq | later
    · subst f
      exact ⟨"", gap ++ Wording.render tail, by simp [Wording.render, String.append_assoc]⟩
    · obtain ⟨a,b,rest⟩ := ih later
      exact ⟨word.word ++ gap ++ a, b, by simp [Wording.render, rest, String.append_assoc]⟩

theorem printed_word {w : Wording} {key : Key} {f : Form} (h : f ∈ w.formsFor key) :
    ∃ left right, w.text = left ++ f.word ++ right := by
  obtain ⟨a,b,rest⟩ := rendered_word _ f ((mem_formsFor ..).mp h).1
  exact ⟨w.opening ++ a, b, by simp [Wording.text, rest, String.append_assoc]⟩

end Bible.Canon
