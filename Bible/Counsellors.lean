import Bible.Catalog
import VerifiedTalmud.SevenAdvisers
import VerifiedTalmud.MordecaiIdentifiedAndHonored
import VerifiedTalmud.NothingWorthWhileMordecaiSits

namespace Bible.Counsellors

open Talmud

/-! Est.1.14 Est.1.16 | carshena shethar admatha tarshish-h8659j meres marsena memucan | Do the princes in Esther have the same names in the same order as the seven advisers in Megillah?
Use the seven imported person records in the Douay order. The contextual reading of Rabbi Levi’s paragraph yields exactly that list. The equivalence holds for any proposed list, including a list with a repeated name. -/
theorem seven (names : List Talmud.Person) :
    names = SevenAdvisers.read Talmud.Catalog.«rabbi-levi» SevenAdvisers.paragraph ↔
    names = [Catalog.carshena,Catalog.shethar,Catalog.admatha,Catalog.«tarshish-h8659j»,Catalog.meres,Catalog.marsena,Catalog.memucan] := by
  rw [SevenAdvisers.roster]
  rfl

/-! Est.1.14 Exo.28.20 | tarshish-h8659j | Why does the same word give two hits but only one adviser?
The paragraph about Tharsis quotes the fourth row of precious stones. The identical Hebrew form occurs in that quotation. Compare the context-sensitive count of the adviser with the unfiltered count of the word. -/
theorem gemstone (n : Nat) :
    n = (SevenAdvisers.read Talmud.Catalog.«rabbi-levi» SevenAdvisers.paragraph).count Catalog.«tarshish-h8659j» ↔
    n + 1 = (SevenAdvisers.paragraph.filterMap SevenAdvisers.decode).count Catalog.«tarshish-h8659j» := by
  have counts := SevenAdvisers.naive
  change n = (SevenAdvisers.read Talmud.Catalog.«rabbi-levi» SevenAdvisers.paragraph).count Talmud.Catalog.tarshish ↔ n + 1 = (SevenAdvisers.paragraph.filterMap SevenAdvisers.decode).count Talmud.Catalog.tarshish
  rw [counts.1,counts.2.1]
  omega

/-! Est.1.14 Est.1.16 Est.3.1 | haman memucan | When does Mamuchan, the final adviser, stand for Aman?
Megillah gives a local reading of Mamuchan as Aman. Apply the proposed identification to the last name and recover the exact condition for that reading. The two directory entries remain distinct outside the interpretation. -/
theorem last (interpret : Talmud.Person → Nat) :
    SevenAdvisers.reading interpret SevenAdvisers.opening ↔
    (SevenAdvisers.read Talmud.Catalog.«rabbi-levi» SevenAdvisers.paragraph).getLast?.map interpret = some (interpret Catalog.haman) ∧
    interpret Catalog.memucan = interpret Catalog.haman ∧ ¬ Function.Injective interpret := by
  constructor
  · intro h
    obtain ⟨lastName,collision⟩ := SevenAdvisers.localAlias interpret h
    exact ⟨lastName,h.2,collision⟩
  · rintro ⟨_,eq,_⟩
    exact ⟨SevenAdvisers.lastFirst.2.2,eq⟩

/-! Est.5.9 Est.5.11 Est.5.12 Est.5.13 Est.6.10 Est.6.11 | haman mordecai | Which detail identifies Mardochai and at the same time defeats Aman’s satisfaction?
The commentary asks which Mardochai the king means. Take his people as known and leave his position at the gate open. With the encounter at the gate, the discussion of Aman’s wealth gives the same verdict whatever its extent. -/
theorem gate (atGate wealth : Bool) :
    MordecaiIdentifiedAndHonored.identified true atGate = true ↔
    atGate = true ∧ MordecaiIdentifiedAndHonored.inPassage Catalog.haman = true ∧
    NothingWorthWhileMordecaiSits.inPassage Catalog.mordecai = true ∧ NothingWorthWhileMordecaiSits.satisfied atGate wealth = false := by
  have a := MordecaiIdentifiedAndHonored.textualCase true atGate
  have b := NothingWorthWhileMordecaiSits.textualCase wealth
  constructor
  · intro h
    have eq := (a.2.mp h).2
    exact ⟨eq,a.1.2.1,b.1.1,eq.symm ▸ b.2⟩
  · intro h
    exact a.2.mpr ⟨rfl,h.1⟩

end Bible.Counsellors
