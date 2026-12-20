import Maritime.Parallels
import Variants

/-! One interface for the six edition-specific maritime indexes.
An edition can have no text for a particular story. Its focus and its
name lookup are then empty too. -/
namespace Bible.Maritime
open Canon Register Versions

inductive Edition where
  | douay
  | other (lang : Version)
  deriving DecidableEq, Repr

def Edition.all := douay :: Version.all.map other

def Edition.code : Edition → String
  | .douay => "en"
  | .other lang => lang.code

def Selection.passage (e : Selection) : Edition → List Ref
  | .douay => e.refs
  | .other lang => reader.story lang e.anchor

def Selection.selected (e : Selection) : Edition → List Ref
  | .douay => [e.focus]
  | .other lang => e.projection reader lang

def Edition.models (edition : Edition) (r : Ref) :=
  match edition with
  | .douay => arguments r
  | .other lang => Variants.readings reader lang r

def Edition.names (edition : Edition) (key : Key) :=
  match edition with
  | .douay => byName library key
  | .other lang => reader.names lang key

def Edition.direct (edition : Edition) (key : Key) (r : Ref) :=
  match edition with
  | .douay => directAt key r
  | .other lang => Variants.direct reader lang key r

theorem focused {e : Selection} (h : e ∈ questions)
    {edition : Edition} {s : Ref} (hit : s ∈ e.selected edition) :
    s ∈ e.passage edition ∧
      ∃ item ∈ edition.models s, item ∈ arguments e.focus ∧ item.name = e.model ∧ item.claim := by
  cases edition with
  | douay =>
    obtain ⟨_,_,inside,item,mem,name,claim⟩ := question_at h
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨inside,item,mem,mem,name,claim⟩
  | other lang =>
    obtain ⟨site,item,mem,model⟩ :=
      Selection.shared_argument (List.all_eq_true.mp checked e h)
        (show s ∈ e.projection reader lang from hit)
    exact ⟨site,item,List.mem_append_right _ mem,model⟩

theorem has_question {e : Selection} (h : e ∈ questions) (edition : Edition) :
    e.passage edition ≠ [] ↔ e.selected edition ≠ [] := by
  constructor
  · intro available
    cases edition with
    | douay => exact List.cons_ne_nil _ _
    | other lang =>
      exact (covers_iff ..).mp (List.all_eq_true.mp (all_editions lang) e h) available
  · intro present
    obtain ⟨s,site⟩ := List.exists_mem_of_ne_nil _ present
    exact List.ne_nil_of_mem (focused h site).1

def Selection.witnesses (e : Selection) (edition : Edition) (key : Key) :=
  (e.passage edition).flatMap fun r => (edition.direct key r).map (Prod.mk r)

theorem mem_witnesses (e : Selection) (edition : Edition) (key : Key) (r : Ref) (item : Reading) :
    (r,item) ∈ e.witnesses edition key ↔
    r ∈ e.passage edition ∧ item ∈ edition.direct key r := by
  simp only [Selection.witnesses,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨s,site,m,mem,rfl,rfl⟩
    exact ⟨site,mem⟩
  · rintro ⟨site,mem⟩
    exact ⟨r,site,item,mem,rfl,rfl⟩

/-- The catalog key must be in the theorem statement, even where the local
name is missing from the English text or the verse is split. -/
theorem witness_uses_key {e : Selection} {edition : Edition} {key : Key} {r : Ref} {item : Reading}
    (h : (r,item) ∈ e.witnesses edition key) :
    r ∈ e.passage edition ∧ r ∈ edition.names key ∧
    item ∈ edition.models r ∧ key ∈ item.keys ∧ item.claim := by
  obtain ⟨site,mem⟩ := (mem_witnesses ..).mp h
  refine ⟨site,?_⟩
  cases edition with
  | douay =>
    obtain ⟨entry,model,uses⟩ := (directNamed_iff ..).mp ((directAt_iff ..).mp mem)
    exact ⟨entry,model,uses,item.proof⟩
  | other lang =>
    obtain ⟨entry,model,uses⟩ := (Variants.direct_iff ..).mp mem
    exact ⟨entry,model,uses,item.proof⟩

theorem indexed_subject (e : Selection) (edition : Edition) {key : Key}
    (subject : key.isSubject = true) (r : Ref) :
    r ∈ e.passage edition ∧ r ∈ edition.names key ↔
    ∃ item, (r,item) ∈ e.witnesses edition key ∧ item.claim := by
  constructor
  · rintro ⟨site,named⟩
    cases edition with
    | douay =>
      obtain ⟨item,proof,claim⟩ := (subject_coverage subject r).mp named
      exact ⟨item,(mem_witnesses ..).mpr ⟨site,(directAt_iff ..).mpr proof⟩,claim⟩
    | other lang =>
      obtain ⟨item,proof,claim⟩ := (Variants.native_subject subject lang r).mp named
      exact ⟨item,(mem_witnesses ..).mpr ⟨site,proof⟩,claim⟩
  · rintro ⟨item,hit,_⟩
    have witness := witness_uses_key hit
    exact ⟨witness.1,witness.2.1⟩

def withSubject (edition : Edition) (k : Key) :=
  questions.filter fun e => !(e.witnesses edition k).isEmpty

theorem mem_withSubject (edition : Edition) {k : Key} (hk : k.isSubject = true) (e : Selection) :
    e ∈ withSubject edition k ↔
    e ∈ questions ∧ ∃ r ∈ e.passage edition, r ∈ edition.names k := by
  rw [withSubject,List.mem_filter,Bool.not_eq_true', List.isEmpty_eq_false_iff]
  apply and_congr_right
  intro _
  constructor
  · intro hit
    obtain ⟨⟨r,item⟩,mem⟩ := List.exists_mem_of_ne_nil _ hit
    exact ⟨r,(indexed_subject e edition hk r).mpr ⟨item,mem,item.proof⟩⟩
  · rintro ⟨r,site,named⟩
    obtain ⟨item,hit,_⟩ := (indexed_subject e edition hk r).mp ⟨site,named⟩
    exact List.ne_nil_of_mem hit

open Citations

def Edition.quotations (edition : Edition) (r : Ref) : List Citation :=
  match edition with
  | .douay => atDouay r
  | .other .he => atHebrew r
  | .other .el => []
  | .other .la => atTranslation .la r
  | .other .it => atTranslation .it r
  | .other .ru => atTranslation .ru r

def Selection.excerpts (e : Selection) (edition : Edition) :=
  (e.passage edition).flatMap fun r => (edition.quotations r).map (Prod.mk r)

def CompanionAt (edition : Edition) (r : Ref) (c : Citation) : Prop :=
  c.text.checks ∧ ∃ item ∈ edition.models r, ∃ a ∈ companions c,
    item.name = a.name ∧ ∃ link ∈ c.text.imports, link ∈ item.imports ∧ item.claim

theorem translated_companion {lang : Translation} {r : Ref} {c : Citation}
    (h : c ∈ atTranslation lang r) : CompanionAt (.other lang.version) r c := by
  obtain ⟨_,_,ok,_,_,_,_,a,ha,link,hlink,item,_,name,imports,mem,claim⟩ :=
    translation_reading h
  exact ⟨ok,item,List.mem_append_right _ mem,a,ha,name,link,hlink,imports,claim⟩

theorem quotation_companion {edition : Edition} {r : Ref} {c : Citation}
    (h : c ∈ edition.quotations r) : CompanionAt edition r c := by
  cases edition with
  | douay =>
    obtain ⟨registered,hit⟩ := (mem_atDouay ..).mp h
    obtain ⟨_,ok,_,a,ha,link,hlink,each⟩ := shared_proof c registered
    obtain ⟨item,mem,name,imports,claim⟩ := each r hit
    exact ⟨ok,item,mem,a,ha,name,link,hlink,imports,claim⟩
  | other lang =>
    cases lang with
    | el => contradiction
    | la => exact translated_companion (lang := .la) h
    | it => exact translated_companion (lang := .it) h
    | ru => exact translated_companion (lang := .ru) h
    | he =>
      obtain ⟨registered,rfl⟩ := (mem_atHebrew ..).mp h
      obtain ⟨_,_,_,ok,_,a,ha,link,hlink,each⟩ := Editions.shared_reading registered
      obtain ⟨pair,item,mem,name,imports,claim⟩ := each c.first List.mem_cons_self
      have localPair : c.first ∈ Editions.toDouay reader.texts .he c.text.hebrew := by
        rw [← Editions.parallel_iff]
        simpa only [Editions.fromDouay, Editions.lines, Versions.hebrew] using pair
      refine ⟨ok,item,List.mem_append_right _ (List.mem_append_left _ ?_),
        a,ha,name,link,hlink,imports,claim⟩
      exact List.mem_map.mpr ⟨(c.first,item),
        (mem_onPassages ..).mpr ⟨localPair,mem⟩,rfl⟩

/-- Each excerpt in a maritime passage leads to a proof at that address
which uses the same Verified Talmud declaration as the Hebrew check. -/
theorem excerpt_reading {e : Selection} {edition : Edition} {r : Ref} {c : Citation}
    (h : (r,c) ∈ e.excerpts edition) :
    r ∈ e.passage edition ∧ CompanionAt edition r c := by
  obtain ⟨s,site,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨q,quote,pair⟩ := List.mem_map.mp mem
  cases pair
  exact ⟨site,quotation_companion quote⟩

end Bible.Maritime
