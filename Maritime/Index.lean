import Concordance
import Versions.Coverage

/-! One question on a specific verse of each titled episode.
Projection is by the passage itself, so a divided verse can have two
addresses in another edition. A proof must be at the selected verse. -/
namespace Bible.Maritime
open Canon Register Versions Editions

structure Selection where
  anchor : Ref
  stop : Nat
  verse : Nat
  model : Lean.Name
  deriving Repr

namespace Selection

def refs (e : Selection) : List Ref :=
  (List.range (e.stop + 1 - e.anchor.verse)).map fun i =>
    { e.anchor with verse := e.anchor.verse + i }

def focus (e : Selection) := { e.anchor with verse := e.verse }

def supports (e : Selection) : Bool :=
  decide (e.refs.head? = some e.anchor ∧ e.focus ∈ e.refs) &&
    (arguments e.focus).any fun item => decide (item.name = e.model)

theorem supports_iff (e : Selection) :
    e.supports = true ↔ e.refs.head? = some e.anchor ∧ e.focus ∈ e.refs ∧
      ∃ item ∈ arguments e.focus, item.name = e.model ∧ item.claim := by
  simp only [supports, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨⟨head,member⟩,item,hit,name⟩
    exact ⟨head,member,item,hit,name,item.proof⟩
  · rintro ⟨head,member,item,hit,name,_⟩
    exact ⟨⟨head,member⟩,item,hit,name⟩

/-- Include all parts of the selected verse found within this episode. -/
def projection (e : Selection) (d : Library) (lang : Version) : List Ref :=
  (d.story lang e.anchor).filter fun s => decide (e.focus ∈ toDouay d.texts lang s)

theorem projected (e : Selection) (d : Library) (lang : Version) (s : Ref) :
    s ∈ e.projection d lang ↔
      s ∈ d.story lang e.anchor ∧ e.focus ∈ toDouay d.texts lang s := by
  simp only [projection, List.mem_filter, decide_eq_true_eq]

theorem shared_argument {e : Selection} {d : Library} {lang : Version} {s : Ref}
    (valid : e.supports = true) (site : s ∈ e.projection d lang) :
    s ∈ d.story lang e.anchor ∧
      ∃ item ∈ d.proofs lang s, item ∈ arguments e.focus ∧ item.name = e.model ∧ item.claim := by
  obtain ⟨story, parallel⟩ := (projected ..).mp site
  obtain ⟨_,_,item,mem,name,claim⟩ := (supports_iff ..).mp valid
  refine ⟨story,item,List.mem_append_left _ ?_,mem,name,claim⟩
  exact List.mem_map.mpr ⟨(e.focus,item),(mem_onPassages ..).mpr ⟨parallel,mem⟩,rfl⟩

/-- The only test for membership of a parallel here is the actual
relation between the local address and the selected Douay verse. -/
theorem reciprocal (e : Selection) (d : Library) (lang : Version) (s : Ref) :
    s ∈ e.projection d lang ↔
      s ∈ d.story lang e.anchor ∧ s ∈ fromDouay d.texts lang e.focus := by
  rw [projected, parallel_iff]

end Selection
end Bible.Maritime
