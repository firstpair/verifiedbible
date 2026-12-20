import Canon.Index

/-!
Addresses of corresponding clauses in the five editions of Psalms. A parallel
is an editorial correspondence, including partial verses and titles. Each
direction uses the same clause, even where a third edition joins two clauses.
-/
namespace Bible.Psalter
open Canon

inductive Edition where
  | en | he | la | ru | it
  deriving DecidableEq, Repr

def editions := [Edition.en, .he, .la, .ru, .it]

def ps (chapter verse : Nat) : Ref := ⟨.Psa, chapter, verse⟩

structure Part where
  douay : Ref
  latin : Ref
  russian : Option Ref
  italian : Option Ref
  deriving DecidableEq, Repr

/-- Verse numbers are one-based. Zero indicates a missing counterpart
    in a translated edition in the compact chapter tables. -/
def part (c en la ru it : Nat) : Part :=
  ⟨ps c en, ps c la, if ru = 0 then none else some (ps c ru),
    if it = 0 then none else some (ps c it)⟩

structure Clause where
  hebrew : Option Ref
  part : Part
  deriving DecidableEq, Repr

def Clause.address (row : Clause) : Edition → Option Ref
  | .en => some row.part.douay
  | .he => row.hebrew
  | .la => some row.part.latin
  | .ru => row.part.russian
  | .it => row.part.italian

def parallels (rows : List Clause) (src dst : Edition) (r : Ref) : List Ref :=
  ((rows.filter fun row => decide (row.address src = some r)).filterMap
    (fun row => row.address dst)).eraseDups

theorem mem_parallels (rows : List Clause) (src dst : Edition) (r s : Ref) :
    s ∈ parallels rows src dst r ↔
      ∃ row ∈ rows, row.address src = some r ∧ row.address dst = some s := by
  simp [parallels, List.mem_filterMap, and_assoc]

theorem reciprocal (rows : List Clause) (src dst : Edition) (r s : Ref) :
    s ∈ parallels rows src dst r ↔ r ∈ parallels rows dst src s := by
  rw [mem_parallels, mem_parallels]
  exact ⟨fun ⟨w,h,a,b⟩ => ⟨w,h,b,a⟩, fun ⟨w,h,a,b⟩ => ⟨w,h,b,a⟩⟩

/-- Consonantal tokens use the same normalization as Quotations. A positive
    cut is the first word of a second clause, counting from zero. We record
    cuts for the divided verses in the checked quotation register. -/
structure Line where
  ref : Ref
  words : List String
  first : Part
  further : List Part
  cut : Nat
  deriving Repr

def Line.clauses (l : Line) : List Clause :=
  (l.first :: l.further).map fun p => ⟨some l.ref, p⟩

/-- Fail closed on an invalid interval or an unreviewed division. -/
def Line.window (l : Line) (offset length : Nat) : Option (List Clause) :=
  if length = 0 ∨ l.words.length < offset + length then none else
  match l.further with
  | [] => some l.clauses
  | [b] =>
    if l.cut = 0 ∨ l.words.length ≤ l.cut then none
    else if offset + length ≤ l.cut then some [⟨some l.ref, l.first⟩]
    else if l.cut ≤ offset then some [⟨some l.ref, b⟩]
    else some l.clauses
  | _ => none

theorem window_subset (l : Line) (offset length : Nat) (span : List Clause)
    (h : l.window offset length = some span) :
    span ⊆ l.clauses := by
  unfold Line.window at h
  split at h <;> try contradiction
  split at h
  · exact (Option.some.inj h) ▸ List.Subset.refl _
  · rename_i b rest
    split at h <;> try contradiction
    split at h
    · rw [← Option.some.inj h, Line.clauses, rest]
      simp
    · split at h
      · rw [← Option.some.inj h, Line.clauses, rest]
        simp
      · exact (Option.some.inj h) ▸ List.Subset.refl _
  · contradiction

def places (rows : List Clause) (edition : Edition) : List Ref :=
  (rows.filterMap fun row => row.address edition).eraseDups

abbrev Psalms := Array (Array Line)

def findLine (book : Psalms) : Ref → Option Line
  | ⟨.Psa, c+1, v+1⟩ => book[c]?.bind fun ch => ch[v]?
  | _ => none

def verses (book : Psalms) : List Line := book.toList.flatMap Array.toList

theorem in_verses {book : Psalms} {r : Ref} {l : Line} (h : findLine book r = some l) :
    l ∈ verses book := by
  unfold findLine at h
  split at h
  · obtain ⟨chapter, hc, hv⟩ := Option.bind_eq_some_iff.mp h
    exact List.mem_flatMap.mpr ⟨chapter, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc),
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? hv)⟩
  · contradiction

/-- An image can occupy fewer clauses than the full verse. -/
structure Image where
  douay : Ref
  hebrew : List Ref
  latin : List Ref
  russian : List Ref
  italian : List Ref
  deriving Repr

def Image.span (image : Image) : Edition → List Ref
  | .en => [image.douay]
  | .he => image.hebrew
  | .la => image.latin
  | .ru => image.russian
  | .it => image.italian

end Bible.Psalter
