import Versions.Readings

/-! The positions of the local readings coincide exactly with the
independently enumerated Synodal verses without a Douay counterpart. -/
namespace Bible.Versions
open Canon Register

def supplement : List (Ref × Reading) := [
  (⟨.«Gen»,49,32⟩, reading% Bible.Versions.Readings.purchase),
  (⟨.«Jos»,24,34⟩, reading% Bible.Versions.Readings.succession),
  (⟨.«Jos»,24,35⟩, reading% Bible.Versions.Readings.homeward),
  (⟨.«Jos»,24,36⟩, reading% Bible.Versions.Readings.eighteen),
  (⟨.«Tob»,4,1⟩, reading% Bible.Versions.Readings.deposit),
  (⟨.«Tob»,4,6⟩, reading% Bible.Versions.Readings.honest),
  (⟨.«Tob»,5,8⟩, reading% Bible.Versions.Readings.depart),
  (⟨.«Tob»,12,4⟩, reading% Bible.Versions.Readings.assent),
  (⟨.«Tob»,14,15⟩, reading% Bible.Versions.Readings.news),
  (⟨.«Jdt»,1,14⟩, reading% Bible.Versions.Readings.ecbatanaFalls),
  (⟨.«Jdt»,1,15⟩, reading% Bible.Versions.Readings.sameDay),
  (⟨.«Jdt»,1,16⟩, reading% Bible.Versions.Readings.feast),
  (⟨.«Jdt»,2,7⟩, reading% Bible.Versions.Readings.earthAndWater),
  (⟨.«Jdt»,2,8⟩, reading% Bible.Versions.Readings.overflow),
  (⟨.«Jdt»,2,9⟩, reading% Bible.Versions.Readings.scattered),
  (⟨.«Jdt»,2,12⟩, reading% Bible.Versions.Readings.pledge),
  (⟨.«Jdt»,2,13⟩, reading% Bible.Versions.Readings.noDelay),
  (⟨.«Jdt»,4,3⟩, reading% Bible.Versions.Readings.restored),
  (⟨.«Jdt»,6,5⟩, reading% Bible.Versions.Readings.achiorBanned),
  (⟨.«Jdt»,7,6⟩, reading% Bible.Versions.Readings.mounted),
  (⟨.«Jdt»,7,9⟩, reading% Bible.Versions.Readings.hearing),
  (⟨.«Jdt»,7,14⟩, reading% Bible.Versions.Readings.beforeSword),
  (⟨.«Jdt»,7,15⟩, reading% Bible.Versions.Readings.retaliation),
  (⟨.«Jdt»,7,18⟩, reading% Bible.Versions.Readings.deployment),
  (⟨.«Jdt»,7,19⟩, reading% Bible.Versions.Readings.noExit),
  (⟨.«Jdt»,7,22⟩, reading% Bible.Versions.Readings.exhausted),
  (⟨.«Jdt»,7,32⟩, reading% Bible.Versions.Readings.sentHome),
  (⟨.«Jdt»,8,14⟩, reading% Bible.Versions.Readings.limits),
  (⟨.«Jdt»,8,21⟩, reading% Bible.Versions.Readings.fall),
  (⟨.«Jdt»,8,22⟩, reading% Bible.Versions.Readings.reproach),
  (⟨.«Jdt»,8,23⟩, reading% Bible.Versions.Readings.servitude),
  (⟨.«Jdt»,8,29⟩, reading% Bible.Versions.Readings.reputation),
  (⟨.«Jdt»,8,30⟩, reading% Bible.Versions.Readings.binding),
  (⟨.«Jdt»,9,3⟩, reading% Bible.Versions.Readings.stations),
  (⟨.«Jdt»,10,9⟩, reading% Bible.Versions.Readings.gate),
  (⟨.«Jdt»,10,20⟩, reading% Bible.Versions.Readings.tent),
  (⟨.«Jdt»,10,22⟩, reading% Bible.Versions.Readings.lamps),
  (⟨.«Jdt»,11,4⟩, reading% Bible.Versions.Readings.promise),
  (⟨.«Jdt»,11,14⟩, reading% Bible.Versions.Readings.permission),
  (⟨.«Jdt»,14,8⟩, reading% Bible.Versions.Readings.report),
  (⟨.«Jdt»,14,9⟩, reading% Bible.Versions.Readings.acclamation),
  (⟨.«Psa»,151,1⟩, reading% Bible.Versions.Readings.shepherd),
  (⟨.«Psa»,151,2⟩, reading% Bible.Versions.Readings.musician),
  (⟨.«Psa»,151,3⟩, reading% Bible.Versions.Readings.heard),
  (⟨.«Psa»,151,4⟩, reading% Bible.Versions.Readings.called),
  (⟨.«Psa»,151,5⟩, reading% Bible.Versions.Readings.brothers),
  (⟨.«Psa»,151,6⟩, reading% Bible.Versions.Readings.challenge),
  (⟨.«Psa»,151,7⟩, reading% Bible.Versions.Readings.sword),
  (⟨.«Pro»,13,14⟩, reading% Bible.Versions.Readings.twoExamples),
  (⟨.«Sir»,3,19⟩, reading% Bible.Versions.Readings.humility),
  (⟨.«Bar»,6,1⟩, reading% Bible.Versions.Readings.letter)
]

theorem inventory :
    supplement.map Prod.fst = Book.all.flatMap (unpaired .ru) := by decide

theorem no_duplicates : (supplement.map Prod.fst).Nodup := by decide

def additional (lang : Version) (r : Ref) : List Reading :=
  if lang = .ru then
    (supplement.filter fun pair => decide (pair.1 = r)).map Prod.snd
  else []

theorem additional_iff (lang : Version) (r : Ref) (item : Reading) :
    item ∈ additional lang r ↔ lang = .ru ∧ (r,item) ∈ supplement := by
  unfold additional
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h]

theorem local_coverage (r : Ref) :
    (∃ item ∈ additional .ru r, item.claim) ↔ r ∈ unpaired .ru r.book := by
  have scope : ∀ b : Book, ∀ s ∈ unpaired .ru b, s.book = b := by
    intro b
    cases b <;> simp [unpaired, points]
  have addr : r ∈ supplement.map Prod.fst ↔ r ∈ unpaired .ru r.book := by
    rw [inventory]
    constructor
    · intro h
      obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp h
      rw [scope b r mem]
      exact mem
    · exact fun mem => List.mem_flatMap.mpr ⟨r.book, book_complete _, mem⟩
  rw [← addr]
  constructor
  · rintro ⟨item, found, _⟩
    exact List.mem_map.mpr ⟨(r,item),((additional_iff ..).mp found).2,rfl⟩
  · intro h
    obtain ⟨⟨s,item⟩,found,rfl⟩ := List.mem_map.mp h
    exact ⟨item,(additional_iff ..).mpr ⟨rfl,found⟩,item.proof⟩

end Bible.Versions
