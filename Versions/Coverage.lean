import Versions.Search
import Versions.Supplement
import Editions.Coverage

/-! A translation can express a clause that has no dedicated Douay
address. Keep contextual references and independent readings distinct
from actual parallels in both directions of the concordance. -/
namespace Bible.Versions
open Canon Register Editions

namespace Library
variable (d : Library)

theorem unpaired_iff {lang : Version} {r : Ref} {l : Line}
    (found : find d.texts lang r = some l) :
    r ∈ unpaired lang r.book ↔ toDouay d.texts lang r = [] := by
  rw [← d.checked]
  change r ∈ ((lines d.texts lang r.book).filter fun p =>
    decide (p.2.parallels = [])).map Prod.fst ↔ _
  rw [List.mem_map, toDouay, found]
  simp only [List.mem_filter, decide_eq_true_eq, Option.map_some, Option.getD_some,
    Line.douay, List.map_eq_nil_iff]
  constructor
  · rintro ⟨⟨s, line⟩, ⟨h, empty⟩, rfl⟩
    have f := ((mem_lines ..).mp h).2
    rw [found] at f
    cases Option.some.inj f
    exact empty
  · intro h
    exact ⟨(r,l), ⟨(mem_lines ..).mpr ⟨rfl, found⟩, h⟩, rfl⟩

def proofs (lang : Version) (s : Ref) : List Reading :=
  (onPassages (toDouay d.texts lang s)).map Prod.snd ++
    if lang = .he then (contextual .he s).map Prod.snd else additional lang s

theorem from_parallel {lang : Version} {s r : Ref}
    (hit : r ∈ toDouay d.texts lang s) :
    ∃ item ∈ d.proofs lang s, item ∈ arguments r ∧ item.claim := by
  have target := target_exists library d.texts lang (d.valid lang) s r hit
  obtain ⟨item, mem, claim⟩ := (argument_iff r).mpr target
  refine ⟨item, List.mem_append_left _ ?_, mem, claim⟩
  exact List.mem_map.mpr ⟨(r,item), (mem_onPassages ..).mpr ⟨hit, mem⟩, rfl⟩

theorem source_reading (hebrew : d.texts .he = Editions.texts .he)
    {s : Ref} {l : Line} (h : find d.texts .he s = some l) :
    ∃ item ∈ d.proofs .he s, item.claim := by
  have same : find d.texts .he s = find Editions.texts .he s := by
    rcases s with ⟨b,_|c,_|v⟩ <;> simp [find, hebrew]
  rw [same] at h
  obtain ⟨r,item,mem,_,claim⟩ := Editions.all_sources h
  refine ⟨item, ?_, claim⟩
  rw [proofs, ite_eq_left rfl, ← List.map_append, toDouay, same]
  exact List.mem_map.mpr ⟨(r,item),mem,rfl⟩

theorem every_line (hebrew : d.texts .he = Editions.texts .he)
    {lang : Version} {s : Ref} {l : Line} (found : find d.texts lang s = some l) :
    ∃ item ∈ d.proofs lang s, item.claim := by
  cases h : toDouay d.texts lang s with
  | cons r rs =>
    obtain ⟨item,mem,_,proof⟩ := d.from_parallel
      (show r ∈ toDouay d.texts lang s by rw [h]; exact List.mem_cons_self)
    exact ⟨item,mem,proof⟩
  | nil =>
    have gap := (d.unpaired_iff found).mpr h
    cases lang with
    | he => exact d.source_reading hebrew found
    | ru =>
      obtain ⟨item,mem,proof⟩ := (local_coverage s).mpr gap
      exact ⟨item, List.mem_append_right _ mem, proof⟩
    | el | la | it => cases s with | mk b c v => cases b <;> contradiction

theorem story_proof {lang : Version} {anchor s : Ref} (h : s ∈ d.story lang anchor) :
    ∃ passage ∈ episodes, passage.head? = some anchor ∧
      ∃ r ∈ passage, r ∈ toDouay d.texts lang s ∧
        ∃ item ∈ d.proofs lang s, item ∈ arguments r ∧ item.claim := by
  obtain ⟨passage,hp,head,r,hit,hr,_⟩ := d.story_passage lang anchor s h
  exact ⟨passage,hp,head,r,hr,hit,d.from_parallel hit⟩

end Library
end Bible.Versions
