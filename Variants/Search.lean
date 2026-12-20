import Versions.Coverage
import Variants.Printed
import Variants.Supplement

/-! Subject witnesses use an actual catalog constant in the type of
a theorem at the same local address. There are two ways to find it.
A shared index entry uses the English register. The remaining names
have a marked printed form and a separate check of the local proofs. -/
namespace Bible.Variants
open Canon Register Editions Versions

def readings (d : Library) (lang : Version) (s : Ref) :=
  Variants.supplement lang s ++ d.proofs lang s

def witnessed (d : Library) (lang : Version) (pair : Ref × Key) : Bool :=
  (readings d lang pair.1).any fun item => decide (pair.2 ∈ item.keys)

/-- Check index membership as well as occurrence in the theorem.
A second key in a joint reading need not occur in this particular verse. -/
def direct (d : Library) (lang : Version) (k : Key) (s : Ref) : List Reading :=
  if (find d.texts lang s).isSome ∧ k ∈ (d.note lang s).names then
    (readings d lang s).filter fun item => decide (k ∈ item.keys)
  else []

theorem direct_iff (d : Library) (lang : Version) (k : Key) (s : Ref) (item : Reading) :
    item ∈ direct d lang k s ↔
      s ∈ d.names lang k ∧ item ∈ readings d lang s ∧ k ∈ item.keys := by
  rw [direct, d.mem_names, ← Option.isSome_iff_exists]
  split
  · rename_i h
    simp only [h,true_and,List.mem_filter,decide_eq_true_eq]
  · rename_i h
    simp [h]

theorem difference (d : Library) (lang : Version) (s : Ref) (k : Key) :
    (s,k) ∈ differences s.book (d.texts lang s.book) (d.indexes lang s.book) (library s.book) ↔
      s ∈ d.names lang k ∧ k.isSubject = true ∧
        ¬ ∃ r ∈ toDouay d.texts lang s, r ∈ byName library k := by
  rw [difference_iff library d.texts d.indexes lang s.book s k, d.mem_names]
  simp only [Library.note, true_and, and_assoc]

theorem shared_proof {d : Library} {lang : Version} {s r : Ref} {k : Key}
    (subject : k.isSubject = true) (label : s ∈ d.names lang k)
    (parallel : r ∈ toDouay d.texts lang s) (english : r ∈ byName library k) :
    ∃ item ∈ direct d lang k s, item ∈ arguments r ∧ item.claim := by
  obtain ⟨item,mem,claim⟩ := (subject_coverage subject r).mp english
  obtain ⟨_,arg,used⟩ := (directNamed_iff ..).mp mem
  refine ⟨item,(direct_iff ..).mpr ⟨label,?_,used⟩,arg,claim⟩
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  exact List.mem_map.mpr ⟨(r,item),(mem_onPassages ..).mpr ⟨parallel,arg⟩,rfl⟩

theorem local_proof {d : Library} {lang : Version} {s : Ref} {k : Key}
    (label : s ∈ d.names lang k) (witness : witnessed d lang (s,k) = true) :
    ∃ item ∈ direct d lang k s, item.claim := by
  obtain ⟨item,hit,keys⟩ := List.any_eq_true.mp witness
  exact ⟨item,(direct_iff ..).mpr ⟨label,hit,of_decide_eq_true keys⟩,item.proof⟩

def wet (d : Library) (lang : Version) (k : Key) (t : Topic) (s : Ref) :=
  if t ∈ (d.note lang s).waters then direct d lang k s else []

def inStory (d : Library) (lang : Version) (k : Key) (anchor s : Ref) :=
  if anchor ∈ (d.note lang s).anchors s.book then direct d lang k s else []

theorem wet_iff (d : Library) (lang : Version) (k : Key) (t : Topic) (s : Ref) (item : Reading) :
    item ∈ wet d lang k t s ↔ item ∈ direct d lang k s ∧ s ∈ d.waters lang t := by
  rw [wet,d.mem_waters]
  split
  · rename_i h
    exact ⟨fun hit => ⟨hit,((d.mem_names ..).mp ((direct_iff ..).mp hit).1).1,h⟩,
      fun hit => hit.1⟩
  · rename_i h
    simp [h]

theorem inStory_iff (d : Library) (lang : Version) (k : Key) (anchor s : Ref) (item : Reading) :
    item ∈ inStory d lang k anchor s ↔
      item ∈ direct d lang k s ∧ s ∈ d.story lang anchor := by
  rw [inStory,d.mem_story]
  split
  · rename_i h
    have book : s.book = anchor.book := by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      rfl
    exact ⟨fun hit => ⟨hit,((d.mem_names ..).mp ((direct_iff ..).mp hit).1).1,book,h⟩,
      fun hit => hit.1⟩
  · rename_i h
    simp [h]

end Bible.Variants
