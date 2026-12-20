import Versions.Missing
import Register

/-! The indexes use local addresses. A name can occur in the translation
alone. The proof lookup keeps the Douay address of each direct witness
so that two halves of a split verse cannot supply each other's proof. -/
namespace Bible.Versions
open Canon Editions Register

structure Library where
  texts : Collection Version
  indexes : Version → Book → Notes
  valid : ∀ lang b, validText (library b) b (texts lang b) = true
  checked : ∀ lang b, gaps b (texts lang b) = unpaired lang b
  annotated : ∀ lang b, validNotes b (texts lang b) (indexes lang b) = true
  back : ∀ a z b, returns a z (texts a b) (texts z b) (indexes a b) (indexes z b) b = true

namespace Library
variable (d : Library)

def note (lang : Version) (s : Ref) := annotation (d.indexes lang s.book) s

def parallels (src dst : Version) (s : Ref) : List Ref :=
  if (find d.texts src s).isSome then
    project dst (d.texts dst s.book) (d.indexes src s.book) s
  else []

theorem pair (src dst : Version) (s t : Ref) (h : t ∈ d.parallels src dst s) :
    t.book = s.book ∧ (∃ l, find d.texts src s = some l) ∧
      (∃ m, find d.texts dst t = some m) ∧ s ∈ d.parallels dst src t := by
  unfold parallels at h
  split at h
  · rename_i hl
    obtain ⟨l, found⟩ := Option.isSome_iff_exists.mp hl
    have hl' := (mem_lines d.texts src s.book s l).mpr ⟨rfl, found⟩
    have ok := List.all_eq_true.mp (d.back src dst s.book) (s,l) hl'
    have reverse := List.all_eq_true.mp ok t h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at reverse
    obtain ⟨⟨book, present⟩, pointsBack⟩ := reverse
    change t.book = s.book at book
    have there : (find d.texts dst t).isSome := by
      change (find (fun (_ : Version) _ => d.texts dst s.book) dst t).isSome = true at present
      rw [← book] at present
      rcases t with ⟨b,_|c,_|v⟩ <;> exact present
    refine ⟨book, ⟨l,found⟩, Option.isSome_iff_exists.mp there, ?_⟩
    rw [parallels, ite_eq_left there, book]
    exact pointsBack
  · contradiction

theorem reciprocal (src dst : Version) (s t : Ref) :
    t ∈ d.parallels src dst s ↔ s ∈ d.parallels dst src t :=
  ⟨fun h => (d.pair src dst s t h).2.2.2, fun h => (d.pair dst src t s h).2.2.2⟩

theorem note_valid {lang : Version} {s : Ref} {l : Line}
    (found : find d.texts lang s = some l) :
    (d.note lang s).valid s.book l = true :=
  List.all_eq_true.mp (d.annotated lang s.book) (s,l)
    ((mem_lines d.texts lang s.book s l).mpr ⟨rfl,found⟩)

def search (lang : Version) (test : Note → Bool) : List Ref :=
  Book.all.flatMap fun b =>
    ((lines d.texts lang b).filter fun p => test (d.note lang p.1)).map Prod.fst

theorem mem_search (lang : Version) (test : Note → Bool) (s : Ref) :
    s ∈ d.search lang test ↔
      (∃ l, find d.texts lang s = some l) ∧ test (d.note lang s) = true := by
  constructor
  · intro h
    obtain ⟨b, _, row⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨s,l⟩, hits, rfl⟩ := List.mem_map.mp row
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hits
    exact ⟨⟨l,((mem_lines ..).mp mem).2⟩,ok⟩
  · rintro ⟨⟨l,found⟩,ok⟩
    exact List.mem_flatMap.mpr ⟨s.book, book_complete _, List.mem_map.mpr
      ⟨(s,l), List.mem_filter.mpr ⟨(mem_lines ..).mpr ⟨rfl,found⟩,ok⟩,rfl⟩⟩

def names (lang : Version) (k : Key) :=
  d.search lang fun n => decide (k ∈ n.names)

def waters (lang : Version) (t : Topic) :=
  d.search lang fun n => decide (t ∈ n.waters)

def together (lang : Version) (k : Key) (t : Topic) :=
  d.search lang fun n => decide (k ∈ n.names ∧ t ∈ n.waters)

def story (lang : Version) (anchor : Ref) : List Ref :=
  ((lines d.texts lang anchor.book).filter fun p =>
    decide (anchor ∈ (d.note lang p.1).anchors anchor.book)).map Prod.fst

theorem mem_names (lang : Version) (k : Key) (s : Ref) :
    s ∈ d.names lang k ↔
      (∃ l, find d.texts lang s = some l) ∧ k ∈ (d.note lang s).names := by
  simp [names, mem_search]

theorem mem_waters (lang : Version) (t : Topic) (s : Ref) :
    s ∈ d.waters lang t ↔
      (∃ l, find d.texts lang s = some l) ∧ t ∈ (d.note lang s).waters := by
  simp [waters, mem_search]

theorem same_line (lang : Version) (k : Key) (t : Topic) (s : Ref) :
    s ∈ d.together lang k t ↔ s ∈ d.names lang k ∧ s ∈ d.waters lang t := by
  simp only [together, mem_search, decide_eq_true_eq, mem_names, mem_waters]
  exact ⟨fun ⟨hl,a,b⟩ => ⟨⟨hl,a⟩,hl,b⟩, fun ⟨⟨hl,a⟩,_,b⟩ => ⟨hl,a,b⟩⟩

theorem subject_or_title (lang : Version) (k : Key) (s : Ref) (h : s ∈ d.names lang k) :
    k.isSubject = true ∨ k = .lord := by
  obtain ⟨⟨l,found⟩,mem⟩ := (d.mem_names ..).mp h
  have ok := d.note_valid found
  simp only [Note.valid, Bool.and_eq_true] at ok
  simpa using List.all_eq_true.mp ok.1.1 k mem

theorem mem_story (lang : Version) (anchor s : Ref) :
    s ∈ d.story lang anchor ↔ (∃ l, find d.texts lang s = some l) ∧
      s.book = anchor.book ∧ anchor ∈ (d.note lang s).anchors s.book := by
  constructor
  · intro h
    obtain ⟨⟨s,l⟩, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨present, hit⟩ := List.mem_filter.mp mem
    obtain ⟨book, found⟩ := (mem_lines ..).mp present
    refine ⟨⟨l,found⟩, book, ?_⟩
    change anchor ∈ (d.note lang s).anchors s.book
    rw [book]
    exact of_decide_eq_true hit
  · rintro ⟨⟨l,found⟩,book,hit⟩
    rw [book] at hit
    exact List.mem_map.mpr ⟨(s,l), List.mem_filter.mpr
      ⟨(mem_lines ..).mpr ⟨book,found⟩,decide_eq_true hit⟩,rfl⟩

theorem story_passage (lang : Version) (anchor s : Ref) (h : s ∈ d.story lang anchor) :
    ∃ passage ∈ episodes, passage.head? = some anchor ∧
      ∃ r ∈ toDouay d.texts lang s, r ∈ passage ∧ ∃ item ∈ arguments r, item.claim := by
  obtain ⟨⟨l,found⟩,_,hit⟩ := (d.mem_story ..).mp h
  have ok := d.note_valid found
  simp only [Note.valid, Bool.and_eq_true] at ok
  obtain ⟨passage,hp,opening,r,atLine,hr⟩ :=
    (sharedStory_iff ..).mp (List.all_eq_true.mp ok.2 anchor hit)
  have paired := (mem_toDouay ..).mpr ⟨l,found,atLine⟩
  exact ⟨passage,hp,opening,r,paired,hr,(argument_iff r).mpr
    (target_exists library d.texts lang (d.valid lang) s r paired)⟩

/-- A direct witness concerns the same subject and the same topic at
one and the same Douay address. Native topics can also be independent
of the source wording. -/
def witnesses (lang : Version) (s : Ref) (k : Key) (t : Topic) : List Ref :=
  if k ∈ (d.note lang s).names ∧ t ∈ (d.note lang s).waters then
    (toDouay d.texts lang s).filter fun r => decide (r ∈ atWater library k t)
  else []

theorem direct_witness (lang : Version) (s r : Ref) {k : Key} (hk : k.isSubject = true)
    (t : Topic) :
    r ∈ d.witnesses lang s k t ↔
      s ∈ d.together lang k t ∧ r ∈ toDouay d.texts lang s ∧
        ∃ item, (r,item) ∈ directAtWater k t ∧ item.claim := by
  simp only [witnesses, together, mem_search, decide_eq_true_eq, ← subject_water_coverage hk]
  split
  · rename_i h
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hit,wet⟩
      obtain ⟨l,found,_⟩ := (mem_toDouay ..).mp hit
      exact ⟨⟨⟨l,found⟩,h⟩,hit,wet⟩
    · exact fun h => h.2
  · rename_i h
    simp [h]

end Library
end Bible.Versions
