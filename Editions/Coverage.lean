import Editions.Library
import Register

/-! All source verses have a path to a proved reading. Two Hebrew
verses have no separate Douay parallel. Keep their contextual readings
out of the verse correspondence. -/
namespace Bible.Editions
open Canon Register

def unpaired (lang : Language) (b : Book) : List Ref :=
  ((lines texts lang b).filter fun p => decide (p.2.parallels = [])).map Prod.fst

theorem mem_unpaired (lang : Language) (r : Ref) (l : Line)
    (found : find texts lang r = some l) :
    r ∈ unpaired lang r.book ↔ toDouay texts lang r = [] := by
  rw [unpaired, List.mem_map, toDouay, found]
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

theorem exactly_two : ∀ lang b, unpaired lang b = withoutParallel lang b :=
  all_gaps

def contextual : Language → Ref → List (Ref × Reading)
  | .he, ⟨.Gen,49,32⟩ => [(⟨.Gen,49,30⟩, reading% Bible.GenesisEgypt.doubleCave)]
  | .he, ⟨.Sng,1,1⟩ => [(⟨.Sng,1,1⟩, reading% Bible.SongWitnesses.title)]
  | _, _ => []

def argumentsAt (lang : Language) (r : Ref) :=
  onPassages (toDouay texts lang r) ++ contextual lang r

theorem at_parallel (lang : Language) (source target : Ref)
    (h : target ∈ toDouay texts lang source) :
    ∃ item ∈ arguments target, (target, item) ∈ argumentsAt lang source ∧ item.claim := by
  have hv := target_exists library texts lang (valid lang) source target h
  obtain ⟨item, mem, claim⟩ := (argument_iff target).mpr hv
  exact ⟨item, mem, List.mem_append_left _ ((mem_onPassages ..).mpr ⟨h, mem⟩), claim⟩

theorem purchase :
    toDouay texts .he ⟨.Gen,49,32⟩ = [] ∧
    (find texts .he ⟨.Gen,49,32⟩).map Line.consonants =
      some ["מקנה","השדה","והמערה","אשר","בו","מאת","בני","חת"] ∧
    (reading% Bible.GenesisEgypt.doubleCave) ∈ directAt .heth ⟨.Gen,49,30⟩ := by
  refine ⟨by decide, by decide, ?_⟩
  rw [directAt_iff, directNamed_iff, mem_byName]
  exact ⟨⟨_, rfl, by decide⟩, List.mem_cons_self, by decide⟩

theorem heading :
    toDouay texts .he ⟨.Sng,1,1⟩ = [] ∧
    (find texts .he ⟨.Sng,1,1⟩).map Line.consonants = some ["שיר","השירים","אשר","לשלמה"] ∧
    (reading% Bible.SongWitnesses.title) ∈ directAt .solomon ⟨.Sng,1,1⟩ := by
  refine ⟨by decide, by decide, ?_⟩
  rw [directAt_iff, directNamed_iff, mem_byName]
  exact ⟨⟨_, rfl, by decide⟩, List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩

theorem all_sources {lang : Language} {source : Ref} {l : Line}
    (found : find texts lang source = some l) :
    ∃ r item, (r,item) ∈ argumentsAt lang source ∧ item ∈ arguments r ∧ item.claim := by
  cases h : toDouay texts lang source with
  | cons r rs =>
    obtain ⟨item, hi, mem, claim⟩ := at_parallel lang source r (by rw [h]; exact List.mem_cons_self)
    exact ⟨r, item, mem, hi, claim⟩
  | nil =>
    have ex := (mem_unpaired lang source l found).mpr h
    rw [exactly_two] at ex
    rcases source with ⟨b,c,v⟩
    cases lang <;> cases b <;> simp [withoutParallel] at ex
    · obtain ⟨rfl, rfl⟩ := ex
      refine ⟨⟨.Gen,49,30⟩, reading% Bible.GenesisEgypt.doubleCave,
        List.mem_append_right _ List.mem_cons_self, List.mem_cons_self, ?_⟩
      exact Reading.proof _
    · obtain ⟨rfl, rfl⟩ := ex
      refine ⟨⟨.Sng,1,1⟩, reading% Bible.SongWitnesses.title,
        List.mem_append_right _ List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      exact Reading.proof _

end Bible.Editions
