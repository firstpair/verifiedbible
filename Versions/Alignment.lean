import Versions.Coverage
import Versions.Locations
import Editions.Quotations

/-!
The three translated passages of a quotation are editorial links. Every
one must share both the actual Hebrew verse and at least one of the
Douay verses cited by the proof. A translated sentence never substitutes
for the Hebrew word interval in the Talmud comparison.
-/
namespace Bible.Versions
open Canon Register Citations

inductive Translation where
  | la
  | it
  | ru
  deriving DecidableEq, Repr

def Translation.version : Translation → Version
  | .la => .la
  | .it => .it
  | .ru => .ru

def Places (b : Book) (loc : Locations) : Translation → List Ref
  | .la => points b loc.la
  | .it => points b loc.it
  | .ru => points b loc.ru

def placed (b : Book) := (forBook b).zip (locations b)

def atTranslation (lang : Translation) (s : Ref) : List Citation :=
  ((placed s.book).filter fun p => decide (s ∈ Places s.book p.2 lang)).map Prod.fst

def alignedLine (d : Library) (c : Citation) (lang : Translation) (s : Ref) : Bool :=
  decide (c.text.hebrew ∈ d.parallels lang.version .he s) &&
    c.refs.any fun r => decide (r ∈ Editions.toDouay d.texts lang.version s)

def aligns (d : Library) (b : Book) (c : Citation) (loc : Locations)
    (lang : Translation) : Bool :=
  let refs := Places b loc lang
  !refs.isEmpty && refs.all (alignedLine d c lang)

def verifiedPlaces (d : Library) (b : Book) : Bool :=
  decide ((forBook b).length = (locations b).length) &&
    (placed b).all fun p =>
      aligns d b p.1 p.2 .la && aligns d b p.1 p.2 .it && aligns d b p.1 p.2 .ru

theorem mem_atTranslation (lang : Translation) (s : Ref) (c : Citation) :
    c ∈ atTranslation lang s ↔ ∃ loc, (c,loc) ∈ placed s.book ∧ s ∈ Places s.book loc lang := by
  constructor
  · intro h
    obtain ⟨⟨c,loc⟩,row,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem, hit⟩ := List.mem_filter.mp row
    exact ⟨loc,mem,of_decide_eq_true hit⟩
  · rintro ⟨loc,mem,h⟩
    exact List.mem_map.mpr ⟨(c,loc), List.mem_filter.mpr ⟨mem,decide_eq_true h⟩,rfl⟩

namespace Library
variable {d : Library}

theorem placed_all (ok : ∀ b, verifiedPlaces d b = true) (b : Book) :
    (placed b).map Prod.fst = forBook b := by
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok b)).1
  exact List.map_fst_zip (Nat.le_of_eq eq)

theorem placed_good (ok : ∀ b, verifiedPlaces d b = true) {b : Book} {c : Citation}
    {loc : Locations} (mem : (c,loc) ∈ placed b) (lang : Translation) :
    Places b loc lang ≠ [] ∧
      ∀ s ∈ Places b loc lang, c.text.hebrew ∈ d.parallels lang.version .he s ∧
        ∃ r ∈ c.refs, r ∈ Editions.toDouay d.texts lang.version s := by
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (ok b)).2 (c,loc) mem
  have valid : aligns d b c loc lang = true := by
    simp only [Bool.and_eq_true] at all
    cases lang
    · exact all.1.1
    · exact all.1.2
    · exact all.2
  simpa [aligns, alignedLine, List.all_eq_true, List.any_eq_true] using valid

theorem quotation_iff (ok : ∀ b, verifiedPlaces d b = true)
    (lang : Translation) (c : Citation) :
    c ∈ directory ↔ ∃ s, c ∈ atTranslation lang s := by
  constructor
  · intro hc
    obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp hc
    rw [← placed_all ok b] at mem
    obtain ⟨⟨c,loc⟩, hit,rfl⟩ := List.mem_map.mp mem
    have nonempty := (placed_good ok hit lang).1
    have witness : ∃ s, s ∈ Places b loc lang ∧ s.book = b := by
      have h : ∃ s, s ∈ Places b loc lang := by
        cases e : Places b loc lang with
        | nil => contradiction
        | cons s rest => exact ⟨s,List.mem_cons_self⟩
      obtain ⟨s,hs⟩ := h
      refine ⟨s,hs,?_⟩
      cases lang <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs <;> rfl
    obtain ⟨s,mem,book⟩ := witness
    refine ⟨s,(mem_atTranslation ..).mpr ⟨loc,?_,?_⟩⟩
    · rw [book]
      exact hit
    · rw [book]
      exact mem
  · rintro ⟨s,hs⟩
    obtain ⟨loc,mem,_⟩ := (mem_atTranslation ..).mp hs
    refine List.mem_flatMap.mpr ⟨s.book,book_complete _,?_⟩
    rw [← placed_all ok s.book]
    exact List.mem_map.mpr ⟨(c,loc),mem,rfl⟩

/-- The very same Talmud constant occurs in the Hebrew comparison
and in a reading of the Douay clause reached from the translation. -/
theorem shared_translation (ok : ∀ b, verifiedPlaces d b = true)
    {lang : Translation} {s : Ref} {c : Citation} (h : c ∈ atTranslation lang s) :
    s ∈ d.parallels .he lang.version c.text.hebrew ∧
    (∃ l, Editions.find Editions.texts .he c.text.hebrew = some l ∧
      (l.words.drop c.text.offset).take c.text.length = c.text.sourceWords) ∧
    c.text.checks ∧ 3 ≤ c.text.sourceWords.length ∧
    ∃ r ∈ c.refs, r ∈ Editions.toDouay d.texts lang.version s ∧
      ∃ a ∈ companions c, ∃ link ∈ c.text.imports, ∃ item ∈ arguments r,
        item.name = a.name ∧ link ∈ item.imports ∧
        (r,item) ∈ onPassages (Editions.toDouay d.texts lang.version s) ∧ item.claim := by
  have registered := (quotation_iff ok lang c).mpr ⟨s,h⟩
  obtain ⟨loc,mem,hit⟩ := (mem_atTranslation ..).mp h
  obtain ⟨direct,r,hr,pair⟩ := (placed_good ok mem lang).2 s hit
  obtain ⟨l,found,words,checks,size,a,ha,link,used,each⟩ := Editions.shared_reading registered
  obtain ⟨item,hi,name,imports,claim⟩ := (each r hr).2
  exact ⟨(d.reciprocal ..).mp direct, ⟨l,found,words⟩, checks, size, r, hr, pair,
    a,ha,link,used,item,hi,name,imports,(mem_onPassages ..).mpr ⟨pair,hi⟩,claim⟩

end Library
end Bible.Versions
