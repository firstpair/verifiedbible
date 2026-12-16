import VerifiedTalmud.FloodGenerationSealed
import VerifiedTalmud.SevenNamesOfInclination
import VerifiedTalmud.EntranceToGehennaInJerusalem
import VerifiedTalmud.SevenNamesOfGehenna

namespace Bible.FloodAndSign
open Talmud

/-! Gen.6.13 | noah | Which offense seals the sentence in the commentary?
Genesis describes the earth as filled with iniquity. The commentary singles out robbery as decisive. Holding robbery fixed while varying other offenses leaves the verdict unchanged in both directions. -/
theorem sealed (a b robbery : Bool) :
    FloodGenerationSealed.sealed a robbery = true ↔ FloodGenerationSealed.sealed b robbery = true :=
  (FloodGenerationSealed.consequence a robbery).2.trans
    (FloodGenerationSealed.consequence b robbery).2.symm

/-! Gen.8.21 | noah moses david | How does the description of human inclination fit the homily’s count?
The homily begins with the divine description in Genesis, then names Moses and David. Treating those as the three examples shown, four further names are needed to reach the stated seven. -/
theorem inclination (rest : Nat) : rest = 4 ↔ 3 + rest = 7 := by
  have count := (SevenNamesOfInclination.consequence 7 3).2 rfl rfl
  constructor
  · intro h
    rw [h, ← count]
  · omega

/-! Jon.2.3 | jonah | Why does the commentary connect Jonah’s cry to an entrance in the sea?
Jonah uses the language of the underworld while at sea. The discussion considers the sea and Jerusalem. With Jerusalem excluded, the sea flag is necessary and sufficient for an entrance in its two-location model. -/
theorem entrance (sea : Bool) : EntranceToGehennaInJerusalem.isEntrance sea false = true ↔ sea = true := by
  have h := EntranceToGehennaInJerusalem.textualCase.2
  cases sea
  · rw [h.2]
  · rw [h.1]

/-! Jon.2.3 | jonah | How does counting descriptions change the list that includes Jonah’s term?
The cited discussion includes Sheol among seven names. Its two additional descriptions account for the entire excess over seven when the broader counting rule is used. -/
theorem names (broad : Bool) :
    SevenNamesOfGehenna.countNames broad = SevenNamesOfGehenna.gehennaNames.length + 2 ↔ broad = true := by
  rw [SevenNamesOfGehenna.textualCase.2]
  have h := SevenNamesOfGehenna.consequence.2
  cases broad
  · rw [h.1]
    decide
  · rw [h.2]
    decide

end Bible.FloodAndSign
