import Versions.Index

/-!
A name in another edition may be absent from all of its Douay parallels.
Compare the name indexes verse by verse. Such differences need a separate
proof check, including when the wording of a Douay argument already
mentions the subject. The general title has its own index.
-/
namespace Bible.Variants
open Canon Editions Versions

def inDouay (d : Volume) (k : Key) (s : Ref) : Bool :=
  (lookup (fun _ => d) s).any fun v => decide (k ∈ v.names)

def differences (b : Book) (t : Text) (notes : Notes) (d : Volume) : List (Ref × Key) :=
  (inVolume b t).flatMap fun p =>
    (((annotation notes p.1).names.filter fun k =>
      k.isSubject && !(p.2.douay b).any (inDouay d k)).map (p.1, ·))

theorem volume_iff (corpus : Corpus) (k : Key) (s : Ref) :
    inDouay (corpus s.book) k s = true ↔ s ∈ byName corpus k := by
  rw [mem_byName]
  have eq : lookup (fun _ => corpus s.book) s = lookup corpus s := by
    rcases s with ⟨b,_|c,_|v⟩ <;> rfl
  unfold inDouay
  rw [eq]
  cases lookup corpus s <;> simp [Option.any]

theorem difference_iff (corpus : Corpus) (texts : Collection Version)
    (indexes : Version → Book → Notes) (lang : Version) (b : Book) (s : Ref) (k : Key) :
    (s,k) ∈ differences b (texts lang b) (indexes lang b) (corpus b) ↔
      s.book = b ∧ (∃ l, find texts lang s = some l) ∧
        k ∈ (annotation (indexes lang s.book) s).names ∧ k.isSubject = true ∧
        ¬ ∃ r ∈ toDouay texts lang s, r ∈ byName corpus k := by
  have tests (l : Line) (bb : Book) :
      (l.douay bb).any (inDouay (corpus bb) k) = true ↔
        ∃ r ∈ l.douay bb, r ∈ byName corpus k := by
    rw [List.any_eq_true]
    apply exists_congr
    intro r
    by_cases h : r ∈ l.douay bb
    · have e := volume_iff corpus k r
      rw [same_book l bb r h] at e
      rw [e]
    · simp [h]
  constructor
  · intro hit
    obtain ⟨⟨a,l⟩, member, h⟩ := List.mem_flatMap.mp hit
    obtain ⟨j, hj, pair⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    obtain ⟨book, found⟩ := (mem_lines texts lang b a l).mp member
    obtain ⟨hn, ok⟩ := List.mem_filter.mp hj
    refine ⟨book, ⟨l,found⟩, ?_, (Bool.and_eq_true_iff.mp ok).1, ?_⟩
    · rwa [book]
    · rw [toDouay, found, book]
      simp only [Option.map_some, Option.getD_some, ← tests]
      simpa using (Bool.and_eq_true_iff.mp ok).2
  · rintro ⟨rfl, ⟨l,found⟩, hn, subject, absent⟩
    refine List.mem_flatMap.mpr ⟨(s,l), (mem_lines ..).mpr ⟨rfl,found⟩,
      List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨hn, ?_⟩, rfl⟩⟩
    rw [toDouay, found] at absent
    simp only [Option.map_some, Option.getD_some, ← tests] at absent
    simpa [subject] using absent

end Bible.Variants
