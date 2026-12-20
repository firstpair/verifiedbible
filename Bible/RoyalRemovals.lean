import Bible.Catalog
import VerifiedTalmud.NehushtanLeftForHezekiah
import VerifiedTalmud.TheDustOfRavsGrave
import VerifiedTalmud.AhazManassehAmonAndTheIdol

namespace Bible.RoyalRemovals

/-! 2Ki.18.4 1Ki.15.13 | nehushtan asherah kidron | Does Asa’s removal of the image at the torrent imply that he already broke the bronze serpent?
Asa removes an image by Cedron. In Kings it is Hezekiah who breaks the serpent called Nohestan. The discussion tests survival against the claim that an earlier king destroyed every object of worship. Under the classification of the serpent as an object of worship, that claim is equivalent to its removal. -/
theorem leftStanding (worship : Catalog.Entry → Bool)
    (incense : worship Catalog.nehushtan = true)
    (allRemoved : Bool)
    (earlier : Catalog.Entry → Catalog.Entry)
    (cedron : earlier Catalog.asherah = Catalog.kidron) :
    Talmud.NehushtanLeftForHezekiah.leftStanding (worship Catalog.nehushtan) allRemoved = false ↔
    allRemoved = true ∧ earlier Catalog.asherah = Catalog.kidron := by
  rw [(Talmud.NehushtanLeftForHezekiah.consequence _ _).2,incense,cedron]
  simp

/-! 2Ki.23.4 2Ki.23.6 | asherah kidron | Why does the comparison with grave dust depend on whether the material is still attached?
The vessels and the grove are burned by Cedron. The ashes of the vessels go to Bethel, while the dust of the grove goes to graves. The discussion distinguishes a detached object of worship from earth that is still attached. The comparison holds the worship condition fixed. -/
theorem dustAtCedron (attached : Catalog.Entry → Bool)
    (burned : Catalog.Entry → Catalog.Entry)
    (bank : burned Catalog.asherah = Catalog.kidron) :
    Talmud.TheDustOfRavsGrave.benefitForbidden (attached Catalog.asherah) true = true ↔
    attached Catalog.asherah = false ∧ burned Catalog.asherah = Catalog.kidron := by
  obtain ⟨loose,fixed⟩ := Talmud.TheDustOfRavsGrave.consequence.2
  rw [bank]
  cases attached Catalog.asherah <;> simp [loose,fixed]

/-! 2Ki.21.3 2Ki.21.7 | asherah manasseh-h4519h ahaz amon | Where does the image placed by Manasses fall in the order of the three kings in the discussion?
Kings compares the altars and grove to Achab’s practice, then locates the image in the temple. The discussion assigns the placement under Manasses the middle position in a sequence from Achaz to Amon. -/
theorem placement (installed : Catalog.Entry → Talmud.Person)
    (temple : installed Catalog.asherah = Catalog.«manasseh-h4519h»)
    (n : Nat) :
    n = Talmud.AhazManassehAmonAndTheIdol.placement (installed Catalog.asherah) ↔
    Talmud.AhazManassehAmonAndTheIdol.placement Catalog.ahaz < n ∧
    n < Talmud.AhazManassehAmonAndTheIdol.placement Catalog.amon := by
  obtain ⟨first,middle⟩ := Talmud.AhazManassehAmonAndTheIdol.textualCase.2
  have last := Talmud.AhazManassehAmonAndTheIdol.consequence.2.1
  rw [temple]
  change n = Talmud.AhazManassehAmonAndTheIdol.placement Talmud.Catalog.«menasseh-(king-of-judah)» ↔
    Talmud.AhazManassehAmonAndTheIdol.placement Talmud.Catalog.ahaz < n ∧ n < Talmud.AhazManassehAmonAndTheIdol.placement Talmud.Catalog.amon
  omega

end Bible.RoyalRemovals
