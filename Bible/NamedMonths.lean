import Bible.Catalog
import VerifiedTalmud.ShevatTevetCalendar
import VerifiedTalmud.EleventhToFifteenthOfAdarFromAsTheDays

namespace Bible.NamedMonths

/-! Est.2.16 Zec.1.7 Zec.7.1 1Ma.16.14 | chislev tebeth shebat | Where does Tebeth stand between the dates given to Zacharias?
Casleu is ninth. The audience of Esther is in the tenth month, Tebeth. The first vision and Simon’s journey to Jericho each give Sabath as the eleventh. The calendar comparison in Rosh Hashanah orders the months within a single cycle. -/
theorem threeMonths (slot : Catalog.Entry → Nat)
    (ninth : slot Catalog.chislev = 9)
    (tenth : slot Catalog.tebeth = 10)
    (eleventh : slot Catalog.shebat = 11)
    (m : Nat) :
    (slot Catalog.chislev < m ∧ m < slot Catalog.shebat) ↔
    m = slot Catalog.tebeth ∧ slot Catalog.shebat = m + 1 := by
  have next := (Talmud.ShevatTevetCalendar.textualCase (slot Catalog.tebeth) (slot Catalog.shebat)).2 tenth eleventh
  omega

/-! Est.9.1 Est.9.22 | adar | Is the thirteenth of Adar one of the two days supplied by the plural in the reading of Esther?
The reversal in Esther 9:1 is dated to the thirteenth of Adar. The discussion of the later plural supplies the eleventh and twelfth and treats the thirteenth as a day of assembly. The equivalence here is confined to those three dates. -/
theorem thirteenth (date : Catalog.Entry × Nat)
    (reversal : date = (Catalog.adar,13))
    (d : Nat)
    (days : 11 ≤ d ∧ d ≤ 13) :
    Talmud.EleventhToFifteenthOfAdarFromAsTheDays.needsInclusion d = true ↔
    (Catalog.adar,d) ≠ date := by
  obtain ⟨h13,h11,h12⟩ := (Talmud.EleventhToFifteenthOfAdarFromAsTheDays.consequence 0).2
  rw [reversal]
  have cases3 : d = 11 ∨ d = 12 ∨ d = 13 := by omega
  rcases cases3 with rfl | rfl | rfl
  · simp [h11]
  · simp [h12]
  · simp [h13]

end Bible.NamedMonths
