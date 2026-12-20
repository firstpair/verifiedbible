import Bible.Catalog
import Bible.ShipAccounts
import Bible.ShipNames
import VerifiedTalmud.AhijahsCurseAndBalaamsBlessing
import VerifiedTalmud.AhijahsCurseBetterThanBalaamsBlessing
import VerifiedTalmud.AsaLetterLineage

namespace Bible.KingsAtSea

open Talmud

/-! 1Ki.9.26 1Ki.9.27 1Ki.9.28 2Ch.8.17 2Ch.8.18 | ezion-geber edom red-sea elath hiram solomon ophir | Can agreement on the coast or the crews settle the amount brought back from Ophir?
Both accounts put the work of Solomon’s fleet in Edom on the Red Sea, in the vicinity of Asiongaber and Ailath. The same two leaders supply the mariners and the same destination is named. The reports still differ by thirty talents. -/
theorem sameCoast (region coast : Catalog.Entry → Catalog.Entry)
    (kings chronicles : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (yard : region Catalog.«ezion-geber» = Catalog.edom ∧ coast Catalog.«ezion-geber» = Catalog.«red-sea»)
    (port : region Catalog.elath = Catalog.edom ∧ coast Catalog.elath = Catalog.«red-sea»)
    (k : kings Catalog.hiram Catalog.solomon Catalog.ophir = 420)
    (c : chronicles Catalog.hiram Catalog.solomon Catalog.ophir = 450) :
    region Catalog.«ezion-geber» = region Catalog.elath ∧ coast Catalog.«ezion-geber» = coast Catalog.elath ∧ Catalog.ophir ∉ [Catalog.«ezion-geber»,Catalog.elath,Catalog.«red-sea»] ∧ chronicles Catalog.hiram Catalog.solomon Catalog.ophir = kings Catalog.hiram Catalog.solomon Catalog.ophir + 30 := by
  obtain ⟨country,sea⟩ := ShipNames.coastline region coast yard port
  have gap := ShipAccounts.talents kings chronicles k c
  clear k c
  exact ⟨country,sea,ShipNames.goldSource,by omega⟩

/-! 1Ki.10.22 2Ch.9.21 | solomon hiram tarshish | Does a period of three years fix the number of arrivals in an arbitrary interval?
Taking the first observed arrival as year zero, the fourth is nine years later. The period does not supply a calendar year for the first arrival. Translating the schedule by one year preserves every interval. -/
theorem voyageYears (sail : Talmud.Person → Talmud.Person → Catalog.Entry → Nat → Nat)
    (gap : ∀ i, sail Catalog.solomon Catalog.hiram Catalog.tarshish (i+1) = sail Catalog.solomon Catalog.hiram Catalog.tarshish i + 3)
    (start : Nat) :
    let a := sail Catalog.solomon Catalog.hiram Catalog.tarshish
  a (start+3) = a start + 9 ∧ (∀ i, (a (i+1) + 1) - (a i + 1) = 3) ∧ a 0 ≠ a 0 + 1 := by
  dsimp only
  refine ⟨?_,fun i => by have h := gap i; omega,by omega⟩
  rw [show start + 3 = start + 2 + 1 from rfl,gap,show start + 2 = start + 1 + 1 from rfl,gap,gap]

/-! 1Ki.14.2 1Ki.14.15 Pro.27.6 Num.24.5 Num.24.6 | ahijah balaam | What does the comparison of Ahias with Balaam preserve about the reed in water?
Both discussions quote the same six words after the abbreviated divine name. Both identify Ahias and Balaam. One compares the speakers and the other links the reed’s endurance to water and roots. With roots present, the two tests together require the first speaker to be a friend, the second an enemy and the reed to have water. -/
theorem reed (a b water : Bool) :
    (AhijahsCurseAndBalaamsBlessing.inPassage Catalog.ahijah = true ∧ AhijahsCurseBetterThanBalaamsBlessing.inPassage Catalog.balaam = true ∧ (AhijahsCurseAndBalaamsBlessing.words.drop 6).take 6 = ["את","ישראל","כאשר","ינוד","הקנה","במים"] ∧ (AhijahsCurseAndBalaamsBlessing.words.drop 6).take 6 = (AhijahsCurseBetterThanBalaamsBlessing.words.drop 42).take 6 ∧ AhijahsCurseAndBalaamsBlessing.better a b = true ∧ AhijahsCurseBetterThanBalaamsBlessing.reedEndures water true = true) ↔ a = true ∧ b = false ∧ water = true := by
  obtain ⟨w,comparison⟩ := AhijahsCurseAndBalaamsBlessing.consequence a b
  obtain ⟨v,lives,dry⟩ := AhijahsCurseBetterThanBalaamsBlessing.consequence true
  have need : AhijahsCurseBetterThanBalaamsBlessing.reedEndures water true = true ↔ water = true := by
    cases water
    · rw [dry]
    · exact iff_of_true lives rfl
  rw [comparison,need]
  exact ⟨fun h => ⟨h.2.2.2.2.1.1,h.2.2.2.2.1.2,h.2.2.2.2.2⟩,fun h => ⟨w.2.2.2.2.1,v.2.2.2.1,by decide,by decide,⟨h.1,h.2.1⟩,h.2.2⟩⟩

/-! 1Ki.15.18 1Ki.15.19 1Ki.15.20 | ben-hadad tabrimmon hezion chinnereth naphtali asa | Whose named father and grandfather precede the attack on the district of Cenneroth?
Asa’s letter names Benadad, Tabremon and Hezion in succession. The imported discussion marks the recipient as the only role with two successive paternal links. The attack that follows names Cenneroth and the territory of Nephtali. -/
theorem letter (father : Talmud.Person → Talmud.Person)
    (pair : father Catalog.«ben-hadad» = Catalog.tabrimmon ∧ father Catalog.tabrimmon = Catalog.hezion)
    (land : Catalog.Entry → Talmud.Person)
    (district : land Catalog.chinnereth = Catalog.naphtali)
    (x : AsaLetterLineage.Role) :
    (AsaLetterLineage.inPassage Catalog.asa = true ∧ AsaLetterLineage.inPassage Catalog.«ben-hadad» = true ∧ father (father Catalog.«ben-hadad») = Catalog.hezion ∧ land Catalog.chinnereth = Catalog.naphtali ∧ (AsaLetterLineage.parent x).bind AsaLetterLineage.parent = some .grandfather) ↔ x = .recipient := by
  obtain ⟨facts,rule⟩ := AsaLetterLineage.textualCase x
  exact ⟨fun h => rule.mp h.2.2.2.2,fun h => ⟨facts.1,facts.2.1,by rw [pair.1,pair.2],district,rule.mpr h⟩⟩

end Bible.KingsAtSea
