import Psalter.Verses
import Canon.Library

namespace Bible.Psalter
open Canon

/-- Enumerate the addresses from the compiled Douay text itself. -/
def douay (library : Corpus) : List Ref :=
  (List.finRange (library .Psa).size).flatMap fun c =>
    (List.finRange (library .Psa)[c].size).map fun v => ps (c.val+1) (v.val+1)

theorem mem_douay (library : Corpus) (r : Ref) :
    r ∈ douay library ↔ r.book = .Psa ∧ ∃ line, lookup library r = some line := by
  constructor
  · intro h
    obtain ⟨c, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    simp only [ps, lookup, Array.getElem?_eq_getElem c.isLt, Option.bind_some]
    exact ⟨trivial, _, Array.getElem?_eq_getElem v.isLt⟩
  · rcases r with ⟨b, _ | c, _ | v⟩ <;> rintro ⟨rfl, line, h⟩ <;> try contradiction
    simp only [lookup, Option.bind_eq_some_iff, Array.getElem?_eq_some_iff] at h
    obtain ⟨chapter, ⟨hc, rfl⟩, hv, _⟩ := h
    exact List.mem_flatMap.mpr ⟨⟨c,hc⟩, List.mem_finRange _,
      List.mem_map.mpr ⟨⟨v,hv⟩, List.mem_finRange _, rfl⟩⟩

/-- Collapse adjacent clauses of one verse. Retain the reading order. -/
def compact (rs : List Ref) : List Ref :=
  rs.foldr (fun r out => if out.head? = some r then out else r :: out) []

theorem mem_compact (rs : List Ref) (r : Ref) : r ∈ compact rs ↔ r ∈ rs := by
  induction rs with
  | nil => simp [compact]
  | cons a t ih =>
    change r ∈ (if (compact t).head? = some a then compact t else a :: compact t) ↔ _
    split
    · rename_i eq
      have ha : a ∈ compact t := List.mem_of_mem_head? eq
      simp only [List.mem_cons, ← ih]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ ha) id⟩
    · simp only [List.mem_cons, ih]

def parallelRows : List Clause := (verses book).flatMap Line.clauses

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

/-- The additional refrain in the Douay text has no separate Hebrew verse. -/
theorem outline :
    compact (parallelRows.map (fun row => row.part.douay)) =
      (douay library).filter (fun r => decide (r ≠ ps 135 27)) := by
  decide +kernel

theorem covered (r : Ref) :
    (∃ s, s ∈ parallels rows .en .he r) ↔
    r.book = .Psa ∧ (∃ line, lookup library r = some line) ∧ r ≠ ps 135 27 := by
  rw [← and_assoc, ← mem_douay]
  have step : r ∈ compact (parallelRows.map (fun row => row.part.douay)) ↔
      r ∈ douay library ∧ r ≠ ps 135 27 := by
    rw [outline, List.mem_filter, decide_eq_true_eq]
  rw [← step, mem_compact, List.mem_map]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨w, hw, e, h⟩ := (mem_parallels ..).mp hs
    rcases List.mem_append.mp hw with hm | hx
    · exact ⟨w, hm, Option.some.inj e⟩
    · simp only [additional, List.mem_singleton] at hx
      subst w
      contradiction
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨l, _, hp⟩ := List.mem_flatMap.mp hw
    refine ⟨l.ref, (mem_parallels ..).mpr ⟨w, List.mem_append_left _ hw, rfl, ?_⟩⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hp
    rfl

end Bible.Psalter
