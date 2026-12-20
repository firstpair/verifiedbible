import Maritime.Questions
import Versions

/-! Every edition that has the episode also has the chosen argument.
The check tries the same number first. When chapters or clauses differ
it searches the local episode and accepts any actual parallel. -/
namespace Bible.Maritime
open Canon Editions Register Versions

def covers (d : Library) (lang : Version) (e : Selection) : Bool :=
  decide (e.anchor ∈ (d.note lang e.focus).anchors e.focus.book ∧
    e.focus ∈ toDouay d.texts lang e.focus) ||
  (d.story lang e.anchor).isEmpty || !(e.projection d lang).isEmpty

theorem covers_iff (d : Library) (lang : Version) (e : Selection) :
    covers d lang e = true ↔
      (d.story lang e.anchor ≠ [] → e.projection d lang ≠ []) := by
  simp only [covers, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ((⟨anchor,hit⟩ | empty) | projected) hs
    · obtain ⟨l,found,_⟩ := (mem_toDouay ..).mp hit
      exact List.ne_nil_of_mem ((e.projected d lang e.focus).mpr
        ⟨(d.mem_story ..).mpr ⟨⟨l,found⟩,rfl,anchor⟩,hit⟩)
    · exact (hs empty).elim
    · exact projected
  · intro h
    by_cases empty : d.story lang e.anchor = []
    · exact .inl (.inr empty)
    · exact .inr (h empty)

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem all_editions (lang : Version) :
    questions.all (covers reader lang) = true := by
  cases lang <;> decide +kernel

theorem shared_question {lang : Version} {e : Selection} (h : e ∈ questions)
    (available : reader.story lang e.anchor ≠ []) :
    ∃ s ∈ e.projection reader lang, s ∈ reader.story lang e.anchor ∧
      ∃ item ∈ reader.proofs lang s, item ∈ arguments e.focus ∧ item.name = e.model ∧ item.claim := by
  have ok := List.all_eq_true.mp (all_editions lang) e h
  have present := (covers_iff ..).mp ok available
  obtain ⟨s,site⟩ := List.exists_mem_of_ne_nil _ present
  exact ⟨s,site,Selection.shared_argument (List.all_eq_true.mp checked e h) site⟩

end Bible.Maritime
