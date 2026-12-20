import Bible.Catalog
import VerifiedTalmud.EntranceToGehennaInJerusalem
import VerifiedTalmud.SevenNamesOfGehenna

namespace Bible.CriesAndNames

/-! Jon.2.2 Jon.2.3 Jon.2.4 | sheol | Which term in Jonah’s cry is also first among the seven names counted in the discussion?
The Hebrew noun in the middle of Jonah’s three-word cry is the first item of the list in Eruvin. The sea case in the other discussion follows from this cry. The equation compares a word and a list entry without treating the fish as the underworld. -/
theorem cryInTheSea (word : Catalog.Entry → String)
    (meaning : word Catalog.sheol = "שאול")
    (n : Nat) :
    n = 7 ↔
    Talmud.SevenNamesOfGehenna.gehennaNames.length = n ∧
    Talmud.SevenNamesOfGehenna.gehennaNames.head? = some (word Catalog.sheol) ∧
    (Talmud.EntranceToGehennaInJerusalem.words.drop 5).take 3 =
      ["מבטן",word Catalog.sheol,"שועתי"] ∧ Talmud.EntranceToGehennaInJerusalem.isEntrance true false = true := by
  have names := Talmud.SevenNamesOfGehenna.textualCase.2
  obtain ⟨⟨_,quote⟩,sea,_⟩ := Talmud.EntranceToGehennaInJerusalem.textualCase
  rw [meaning]
  exact ⟨fun h => ⟨names.trans h.symm,by decide,quote,sea⟩,fun h => h.1.symm.trans names⟩

end Bible.CriesAndNames
