import Psalter.Coverage
import Psalter.Waters
import Psalter.Readings
import Psalter.Quotations

/-!
The Hebrew Psalter and its parallels in the reader. The proofs compare
the complete Douay address range, water selections, marks in the text
and the independently elaborated quotations with the compiled data.
-/
namespace Bible.Psalter
open Canon

def matching (predicate : Verse → Bool) :=
  (douay library).filter fun r => (lookup library r).any predicate

theorem mem_matching (predicate : Verse → Bool) (r : Ref) :
    r ∈ matching predicate ↔ r.book = .Psa ∧ r ∈ select library predicate := by
  simp only [matching, List.mem_filter, mem_douay, Option.any_eq_true, mem_select]
  exact ⟨fun ⟨⟨b, _⟩, hit⟩ => ⟨b, hit⟩,
    fun ⟨b, l, h, ok⟩ => ⟨⟨b, l, h⟩, l, h, ok⟩⟩

def water := matching fun v => decide (waterTopic ∈ v.waters)
def pauses := matching fun v => decide (Key.selah ∈ v.names)
def cues := (PausesInThePsalms.sites Catalog.selah).map fun p => ps p.1 p.2

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

theorem indexed_water : images.map Image.douay = water := by
  decide +kernel

theorem indexed_marks : pauses = cues := by
  decide +kernel

theorem all_water (r : Ref) :
    (∃ a ∈ images, a.douay = r) ↔ r.book = .Psa ∧ r ∈ byWater library waterTopic := by
  rw [← List.mem_map, indexed_water, water, mem_matching]
  rfl

theorem all_selah (r : Ref) :
    (∃ l ∈ verses book, PausesInThePsalms.cue Catalog.selah ∈ l.words ∧ l.closing = r) ↔
      r.book = .Psa ∧ r ∈ byName library .selah := by
  have h : (marked Catalog.selah).map Line.closing = pauses := by
    rw [indexed_marks, cues, ← all_pauses.1, List.map_map]
    apply List.map_congr_left
    intro l hl
    have hp : (marked Catalog.selah).all (fun m => decide (m.closing.book = .Psa)) = true := by
      decide +kernel
    have hb : l.closing.book = .Psa := of_decide_eq_true (List.all_eq_true.mp hp _ hl)
    simp [Line.marker, ps, ← hb]
  rw [byName, ← mem_matching, show matching (fun v => decide (Key.selah ∈ v.names)) = pauses from rfl,
    ← h]
  simp [marked, and_assoc]

theorem marked_water :
    (images.map Image.douay).filter (fun r => decide (r ∈ cues)) =
      [ps 45 4, ps 61 5, ps 80 8, ps 87 8, ps 142 6] := by
  decide +kernel

def quotationsAt (edition : Edition) (r : Ref) :=
  Citations.citationsPsa.filter fun c =>
    (locations c.text edition).any (fun localRefs => decide (r ∈ localRefs))

theorem mem_quotationsAt (edition : Edition) (r : Ref) (c : Citations.Citation) :
    c ∈ quotationsAt edition r ↔ c ∈ Citations.citationsPsa ∧
      ∃ rs, locations c.text edition = some rs ∧ r ∈ rs := by
  simp only [quotationsAt, List.mem_filter, Option.any_eq_true, decide_eq_true_eq]

theorem quotation_at_passage {edition : Edition} {r : Ref} {c : Citations.Citation}
    (h : c ∈ quotationsAt edition r) :
    c.text.hebrew ∈ parallels rows edition .he r ∧
    c ∈ Citations.atHebrew c.text.hebrew := by
  obtain ⟨hc, rs, found, hr⟩ := (mem_quotationsAt ..).mp h
  exact ⟨quotation_parallel hc edition found hr,
    (Citations.mem_atHebrew ..).mpr ⟨in_directory hc, rfl⟩⟩

end Bible.Psalter
