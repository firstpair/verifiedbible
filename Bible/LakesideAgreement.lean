import VerifiedTalmud.HezekiahReadInTiberiasTwice

namespace Bible.LakesideAgreement
open Talmud
open HezekiahReadInTiberiasTwice

/-! Jos.19.35 | rakkath chinnereth | Why did the status of one side matter for the two reading days?
Joshua names Reccath among strong cities. The Talmud identifies it with Tiberias and asks about the side facing the sea. Hold the land walls fixed. In the imported model the sea question raises doubt exactly when the reading schedule covers both days. This is a model of the reported doubt, not a ruling on every coastal town. -/
theorem seaWall (seaQuestion : Bool) :
    doubtful true seaQuestion = true ↔ readingDays (doubtful true seaQuestion) = 2 := by
  have days := HezekiahReadInTiberiasTwice.textualCase.2
  have walls := (HezekiahReadInTiberiasTwice.consequence true).2
  cases seaQuestion
  · rw [walls.2, days.2]; decide
  · rw [walls.1, days.1]; decide

end Bible.LakesideAgreement
