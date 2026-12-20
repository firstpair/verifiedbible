import Editions.Passages
import Psalter.Images

/-! Use the precise Hebrew image where only part of a Psalm verse
concerns water. Retain the Douay address on every link. -/
namespace Bible.Editions
open Canon Register

def imageAt (lang : Language) (s r : Ref) : Bool :=
  if lang = .he ∧ s.book = .Psa then
    Psalter.images.any fun a => decide (a.douay = r ∧ s ∈ a.hebrew)
  else true

def topics (lang : Language) (s r : Ref) : List Topic :=
  if imageAt lang s r then ((lookup library r).map Verse.waters).getD [] else []

def waterIndex (lang : Language) : List (Ref × Ref × Topic) :=
  (addresses lang).flatMap fun p => (topics lang p.1 p.2).map fun t => (p.1,p.2,t)

theorem mem_topics (lang : Language) (s r : Ref) (t : Topic) :
    t ∈ topics lang s r ↔ imageAt lang s r = true ∧ r ∈ byWater library t := by
  rw [topics, mem_byWater]
  cases h : lookup library r <;> cases imageAt lang s r <;> simp

theorem mem_waterIndex (lang : Language) (s r : Ref) (t : Topic) :
    (s,r,t) ∈ waterIndex lang ↔ (s,r) ∈ forWater lang t ∧ imageAt lang s r = true := by
  rw [forWater, mem_selected, parallel_iff, ← mem_addresses]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, mem, hit⟩ := List.mem_flatMap.mp h
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp hit
    change (a,b,u) = (s,r,t) at eq
    obtain ⟨rfl, tail⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj tail
    obtain ⟨ok, wet⟩ := (mem_topics ..).mp hu
    exact ⟨⟨mem, wet⟩, ok⟩
  · rintro ⟨⟨mem, wet⟩, ok⟩
    exact List.mem_flatMap.mpr ⟨(s,r), mem, List.mem_map.mpr
      ⟨t, (mem_topics ..).mpr ⟨ok, wet⟩, rfl⟩⟩

theorem water_reading {lang : Language} {s r : Ref} {t : Topic}
    (h : (s,r,t) ∈ waterIndex lang) :
    ∃ item ∈ arguments r, (r,item) ∈ maritime t ∧ item.claim := by
  obtain ⟨⟨a, wet⟩, _⟩ :=
    (mem_waterIndex ..).mp h |>.imp_left (mem_selected lang _ s r).mp
  have hv := target_exists library texts lang (valid lang) s r ((parallel_iff ..).mp a)
  obtain ⟨item, mem, claim⟩ := (argument_iff r).mpr hv
  exact ⟨item, mem, (maritime_iff ..).mpr ⟨wet, mem⟩, claim⟩

theorem water_subject {lang : Language} {s r : Ref} {t : Topic}
    (h : (s,r,t) ∈ waterIndex lang) {key : Key} (hk : key.isSubject = true) :
    (s,r) ∈ forName lang key ↔ ∃ item, (r,item) ∈ directAtWater key t ∧ item.claim := by
  have hw := ((mem_waterIndex ..).mp h).1
  have hp := (mem_selected lang _ s r).mp hw
  constructor
  · intro hn
    exact ((subject_water lang hk t s r).mp ((same_passage ..).mpr ⟨hn,hw⟩)).2
  · intro claim
    exact ((same_passage ..).mp ((subject_water lang hk t s r).mpr
      ⟨(parallel_iff ..).mp hp.1, claim⟩)).1

set_option maxRecDepth 8192 in
theorem storm_at_the_boundary :
    toDouay texts .he ⟨.Psa,50,2⟩ = [⟨.Psa,49,2⟩,⟨.Psa,49,3⟩] ∧
    topics .he ⟨.Psa,50,2⟩ ⟨.Psa,49,3⟩ = [] ∧
    Topic.«Floods & storms» ∈ topics .he ⟨.Psa,50,3⟩ ⟨.Psa,49,3⟩ := by
  decide

end Bible.Editions
