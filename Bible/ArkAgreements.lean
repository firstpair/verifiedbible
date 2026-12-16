import VerifiedTalmud.AbbahuOnAnimalsThatCameByThemselves
import VerifiedTalmud.BlemishedAnimalForAnIdol
import VerifiedTalmud.OneDayOrThirtyDaysAsAYear
import VerifiedTalmud.WhereTheEmbryoIsFormed
import VerifiedTalmud.WineAmongVinegarAndTheCanopy

namespace Bible.ArkAgreements
open Talmud

/-! Gen.6.19 | noah | What distinction does the commentary draw from the creatures taken alive?
Rabbi Elazar applies the requirement to a later question of ritual fitness. Within the imported case of an offering already made, the exemption matches the missing-limb condition. The legal classification belongs to the commentary. -/
theorem whole (missing : Bool) :
    BlemishedAnimalForAnIdol.liable true missing = false ↔ missing = true := by
  have h := (BlemishedAnimalForAnIdol.consequence missing).2
  cases missing
  · rw [h.1]
    decide
  · rw [h.2.1]
    decide

/-! Gen.7.16 | noah | How does Rabbi Abbahu interpret the animals entering?
In his reading their coming of their own accord supplies Noah’s criterion of recognition. Fixing the interpreter lets the check run from the sign to recognition and back. -/
theorem came (alone : Bool) :
    AbbahuOnAnimalsThatCameByThemselves.noahKnew Catalog.«rabbi-abahu» alone = true ↔ alone = true := by
  rw [(AbbahuOnAnimalsThatCameByThemselves.textualCase alone).2]

/-! Gen.7.22 |  | Does the dispute about formation change the commentary’s reading of breath?
The discussion distinguishes two questions. Its codes for formation are 0 and 1. For the breath of life both views return code 2. This equivalence describes the textual classification. -/
theorem breath (formation view : Bool) :
    WhereTheEmbryoIsFormed.origin formation view = 2 ↔ formation = false := by
  cases formation
  · rw [(WhereTheEmbryoIsFormed.consequence view).2]
    decide
  · have h := WhereTheEmbryoIsFormed.textualCase.2
    cases view
    · rw [h.1]
      decide
    · rw [h.2]
      decide

/-! Gen.7.23 |  | When does the canopy in the commentary’s parable come down?
The parable explains the loss of animals alongside people by analogy with a canopy made for a son. The imported model requires both the loss of the son and the exclusive purpose of the canopy. -/
theorem canopy (alive purpose : Bool) :
    purpose = true ∧ alive = false ↔ WineAmongVinegarAndTheCanopy.keepsCanopy alive purpose = false :=
  and_comm.trans (WineAmongVinegarAndTheCanopy.consequence alive purpose).2.symm

/-! Gen.8.13 | noah | Which view counts the first day as a year?
The commentary contrasts the one-day threshold with thirty days. On day one the count therefore identifies the view that uses Rabbi Meir’s threshold. -/
theorem firstDay (meir : Bool) :
    OneDayOrThirtyDaysAsAYear.countsAsYear meir 1 = true ↔ meir = true := by
  cases meir
  · decide
  · rw [OneDayOrThirtyDaysAsAYear.textualCase.2.1]

end Bible.ArkAgreements
