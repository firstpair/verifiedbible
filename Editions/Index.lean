import Canon.Index

/-!
An edition keeps its own chapter and verse numbers. A parallel passage
can contain multiple Douay verses or no verse. Each parallel stays in
the same book. An empty slot in a source chapter has no text or links.
-/
namespace Bible.Editions
open Canon

inductive Language where
  | he
  | el
  deriving DecidableEq, Repr

def Language.all : List Language := [.he, .el]
def Language.code : Language → String
  | .he => "he"
  | .el => "el"

/-- Plain verses retain the entire string in the opening field.
Marked verses keep the same lossless representation as the Douay text. -/
scoped instance : Coe String Wording where
  coe s := ⟨s, [], false⟩

/-- Preserve the complete text. Hebrew and Aramaic use the consonant
words of the quotation register. Greek keeps the space-delimited forms,
including the brackets around closing notes. Translations can use
this same address format with their own language identifiers. -/
structure Line where
  wording : Wording
  words : List String
  parallels : List (Nat × Nat)
  deriving Repr

def Line.text (l : Line) := l.wording.text

def Line.douay (l : Line) (b : Book) : List Ref :=
  l.parallels.map fun p => ⟨b, p.1, p.2⟩

abbrev Page := Array (Option Line)
abbrev Text := Array Page
abbrev Collection (α : Type) := α → Book → Text
abbrev Shelf := Collection Language

def find (s : Collection α) (lang : α) : Ref → Option Line
  | ⟨b, c+1, v+1⟩ => ((s lang b)[c]?.bind fun page => page[v]?).join
  | _ => none

def inVolume (b : Book) (t : Text) : List (Ref × Line) :=
  (List.finRange t.size).flatMap fun c =>
    (List.finRange t[c].size).filterMap fun v =>
      ((t[c.val]'c.isLt)[v.val]'v.isLt).map fun l => (⟨b,c.val+1,v.val+1⟩,l)

def lines (s : Collection α) (lang : α) (b : Book) := inVolume b (s lang b)

def withoutParallel : Language → Book → List Ref
  | .he, .Gen => [⟨.Gen,49,32⟩]
  | .he, .Sng => [⟨.Sng,1,1⟩]
  | _, _ => []

def gaps (b : Book) (t : Text) : List Ref :=
  ((inVolume b t).filter fun p => decide (p.2.parallels = [])).map Prod.fst

theorem mem_lines (s : Collection α) (lang : α) (b : Book) (r : Ref) (l : Line) :
    (r, l) ∈ lines s lang b ↔ r.book = b ∧ find s lang r = some l := by
  constructor
  · intro h
    obtain ⟨c, _, hv⟩ := List.mem_flatMap.mp h
    obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hv
    obtain ⟨val, found, pair⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    refine ⟨rfl, ?_⟩
    simp only [find, Array.getElem?_eq_getElem c.isLt, Option.bind_some]
    exact Option.join_eq_some_iff.mpr (Array.getElem?_eq_some_iff.mpr ⟨v.isLt, found⟩)
  · rintro ⟨rfl, h⟩
    rcases r with ⟨b, _ | c, _ | v⟩ <;> try contradiction
    simp only [find, Option.join_eq_some_iff, Option.bind_eq_some_iff,
      Array.getElem?_eq_some_iff] at h
    obtain ⟨page, ⟨hc, rfl⟩, hv, matchLine⟩ := h
    exact List.mem_flatMap.mpr ⟨⟨c, hc⟩, List.mem_finRange _,
      List.mem_filterMap.mpr ⟨⟨v, hv⟩, List.mem_finRange _,
        Option.map_eq_some_iff.mpr ⟨l, matchLine, rfl⟩⟩⟩

def toDouay (s : Collection α) (lang : α) (source : Ref) : List Ref :=
  ((find s lang source).map (·.douay source.book)).getD []

def fromDouay (s : Collection α) (lang : α) (target : Ref) : List Ref :=
  ((lines s lang target.book).filter fun p => decide (target ∈ p.2.douay target.book)).map Prod.fst

theorem mem_toDouay (s : Collection α) (lang : α) (source target : Ref) :
    target ∈ toDouay s lang source ↔
      ∃ l, find s lang source = some l ∧ target ∈ l.douay source.book := by
  cases h : find s lang source <;> simp [toDouay, h]

theorem same_book (l : Line) (b : Book) (r : Ref) (h : r ∈ l.douay b) : r.book = b := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- Going in the opposite direction recovers exactly the same pairs,
including when the boundary between verses crosses a chapter boundary. -/
theorem parallel_iff (s : Collection α) (lang : α) (source target : Ref) :
    source ∈ fromDouay s lang target ↔ target ∈ toDouay s lang source := by
  rw [mem_toDouay]
  constructor
  · intro h
    obtain ⟨⟨r,l⟩, row, rfl⟩ := List.mem_map.mp h
    obtain ⟨present, used⟩ := List.mem_filter.mp row
    obtain ⟨book, found⟩ := (mem_lines ..).mp present
    refine ⟨l, found, ?_⟩
    change target ∈ l.douay r.book
    rw [book]
    exact of_decide_eq_true used
  · rintro ⟨l, found, used⟩
    have book := same_book _ _ _ used
    refine List.mem_map.mpr ⟨(source,l), List.mem_filter.mpr ⟨(mem_lines ..).mpr
      ⟨book.symm, found⟩, ?_⟩, rfl⟩
    exact decide_eq_true (show target ∈ l.douay target.book from book.symm ▸ used)

def validText (volume : Volume) (b : Book) (t : Text) : Bool :=
  t.toList.all fun page => page.toList.all fun
    | none => true
    | some l => (l.douay b).all fun r => (lookup (fun _ => volume) r).isSome

theorem target_exists (canon : Corpus) (s : Collection α) (lang : α)
    (ok : ∀ b, validText (canon b) b (s lang b) = true)
    (source target : Ref) (paired : target ∈ toDouay s lang source) :
    ∃ v, lookup canon target = some v := by
  obtain ⟨l, h, used⟩ := (mem_toDouay ..).mp paired
  rcases source with ⟨b, _ | c, _ | v⟩ <;> try contradiction
  simp only [find, Option.join_eq_some_iff, Option.bind_eq_some_iff,
    Array.getElem?_eq_some_iff] at h
  obtain ⟨page, ⟨hc, rfl⟩, hv, matchLine⟩ := h
  have hc' := List.all_eq_true.mp (ok b) _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? (Array.getElem?_eq_getElem hc)))
  have hv' := List.all_eq_true.mp hc' _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? (Array.getElem?_eq_getElem hv)))
  rw [matchLine] at hv'
  have ht := Option.isSome_iff_exists.mp (List.all_eq_true.mp hv' target used)
  have book := same_book l b target used
  rcases target with ⟨book', _ | _, _ | _⟩ <;> try exact ht
  change book' = b at book
  subst book'
  exact ht

end Bible.Editions
