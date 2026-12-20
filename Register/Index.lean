import Canon.Index
import Lean.Elab.Term
import Register.Keys

/-!
An argument attached to a passage carries the checked proposition and its proof.
The reference to the passage is an editorial choice. Every bundle is nonempty.
-/
namespace Bible.Register
open Canon

/-- Direct keys are the catalog constants in the elaborated proposition.
They exclude constants found only in a proof, another declaration or a comment. -/
structure Reading where
  name : Lean.Name
  keys : List Key
  imports : List Lean.Name
  claim : Prop
  proof : claim

def evidence (name : Lean.Name) (keys : List Key) (uses : List Lean.Name)
    {P : Prop} (p : P) : Reading :=
  ⟨name, keys, uses, P, p⟩

open Lean Elab Term in
elab "reading% " decl:ident : term => do
  let name ← resolveGlobalConstNoOverload decl
  let env ← getEnv
  let some (.thmInfo thm) := env.find? name | throwErrorAt decl "Expected a theorem"
  let mut keys : Array Term := #[]
  for (k, person) in catalogUses env thm.type do
    let .str _ slug := k | throwErrorAt decl "Invalid key {k}"
    let c := mkIdent k
    if person then
      keys := keys.push (← `(Key.person $(quote slug) $c))
    else
      keys := keys.push (← `(Key.entry $c))
  let uses := talmudUses env thm.value
  unless uses.isEmpty || hasAgreement thm.type do
    throwErrorAt decl "Shared reading requires a two-way conclusion"
  elabTerm (← `(evidence $(quote name) [$keys,*] $(quote uses) (@$decl))) none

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

/-- Keys representing individuals, peoples and places, as distinct from
spelling headings and miscellaneous entries. -/
def geographicOrPersonal : Key → Bool
  | .person .. => true
  | .entry e => match e.kind with
    | .place | .people => true
    | _ => false

theorem personal_is_subject {key : Key} (hk : geographicOrPersonal key = true) :
    key.isSubject = true := by
  cases key with
  | person => rfl
  | entry e =>
    cases e with
    | mk kind slug => cases kind <;> first | rfl | contradiction

def namesCovered (v : Verse) (items : List Reading) : Bool :=
  v.names.all fun key =>
    !key.isSubject || items.any (fun item => decide (key ∈ item.keys))

/-- Check the keys against the arguments at the very same chapter and verse.
The separate alignment proof ensures that neither zip can drop a row. -/
def coversVolume (lines : Volume) (groups : Array (Array Bundle)) : Bool :=
  (lines.toList.zip groups.toList).all fun ch =>
    (ch.1.toList.zip ch.2.toList).all fun row => namesCovered row.1 row.2.all

theorem pair_mem {α β : Type} {xs : Array α} {ys : Array β} {n : Nat} {x : α} {y : β}
    (hx : xs[n]? = some x) (hy : ys[n]? = some y) :
    (x, y) ∈ xs.toList.zip ys.toList := by
  apply List.mem_of_getElem? (i := n)
  rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
  exact ⟨hx, hy⟩

theorem covers_lookup {table : Table} {corpus : Corpus}
    (aligned : Aligned table corpus)
    (checked : ∀ b, coversVolume (corpus b) (table b) = true)
    {r : Ref} {v : Verse} (h : lookup corpus r = some v) :
    namesCovered v (readings table r) = true := by
  obtain ⟨group, hg⟩ := (lookup_iff aligned r).mpr ⟨v, h⟩
  rw [readings, hg]
  rcases r with ⟨b, _ | c, _ | i⟩ <;> try contradiction
  simp only [atRef, lookup, Option.bind_eq_some_iff] at h hg
  obtain ⟨lines, hc, hv⟩ := h
  obtain ⟨groups, hc', hi⟩ := hg
  have ch := List.all_eq_true.mp (checked b) (lines, groups) (pair_mem hc hc')
  exact List.all_eq_true.mp ch (v, group) (pair_mem hv hi)

end Bible.Register
