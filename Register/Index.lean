import Canon.Index
import Lean.Elab.Term

/-!
An argument attached to a passage carries the checked proposition and its proof.
The reference to the passage is an editorial choice. Every bundle is nonempty.
-/
namespace Bible.Register
open Canon

structure Reading where
  name : Lean.Name
  claim : Prop
  proof : claim

def evidence (name : Lean.Name) {P : Prop} (p : P) : Reading := ⟨name, P, p⟩

/-- Name and proof are taken from the same qualified identifier. -/
macro "reading% " decl:ident : term =>
  `(evidence $(Lean.quote decl.getId) (@$decl))

structure Bundle where
  first : Reading
  further : List Reading

def Bundle.all (group : Bundle) := group.first :: group.further

abbrev Table := Book → Array (Array Bundle)

def atRef (table : Table) : Ref → Option Bundle
  | ⟨b, c+1, v+1⟩ => (table b)[c]?.bind fun chapter => chapter[v]?
  | _ => none

def readings (table : Table) (r : Ref) : List Reading :=
  match atRef table r with
  | none => []
  | some group => group.all

def Aligned (table : Table) (corpus : Corpus) : Prop :=
  ∀ b, (table b).map Array.size = (corpus b).map Array.size

theorem exists_cell {α : Type} (volume : Array (Array α)) (c v : Nat) :
    (∃ x, (volume[c]?.bind fun ch => ch[v]?) = some x) ↔
    ∃ n, (volume.map Array.size)[c]? = some n ∧ v < n := by
  simp only [Option.bind_eq_some_iff, Array.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ch, hc, hv⟩
    exact ⟨ch.size, ⟨ch, hc, rfl⟩, (Array.getElem?_eq_some_iff.mp hv).choose⟩
  · rintro ⟨_, ⟨ch, hc, rfl⟩, hv⟩
    exact ⟨_, ch, hc, Array.getElem?_eq_getElem hv⟩

theorem lookup_iff {table : Table} {corpus : Corpus} (aligned : Aligned table corpus) (r : Ref) :
    (∃ group, atRef table r = some group) ↔ ∃ line, lookup corpus r = some line := by
  rcases r with ⟨b, _ | c, _ | v⟩
  · simp [atRef, lookup]
  · simp [atRef, lookup]
  · simp [atRef, lookup]
  · simp only [atRef, lookup]
    rw [exists_cell, exists_cell, aligned b]

/-- Exactly the valid addresses have a reading. Each reading supplies its own proof. -/
theorem readings_iff {table : Table} {corpus : Corpus} (aligned : Aligned table corpus) (r : Ref) :
    (∃ item ∈ readings table r, item.claim) ↔ ∃ line, (r, line) ∈ rows corpus := by
  simp only [mem_rows]
  rw [← lookup_iff aligned r]
  unfold readings
  cases atRef table r with
  | none => simp
  | some group =>
    constructor
    · exact fun _ => ⟨_, rfl⟩
    · exact fun _ => ⟨group.first, List.mem_cons_self, group.first.proof⟩

end Bible.Register
