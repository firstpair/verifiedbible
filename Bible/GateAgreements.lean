import Bible.Catalog
import VerifiedTalmud.EzraMagnifiesTheName
import VerifiedTalmud.EzraTenOrdinancesAndTheThreeDays
import VerifiedTalmud.NoSongWhileDrowning
import VerifiedTalmud.TwoLamentationsGlosses

namespace Bible.GateAgreements
open Talmud

/-! Neh.8.1 Neh.8.3 Neh.8.6 | ezra water-gate | When do the two readings of Ezra’s blessing agree?
Rav’s interpretation concerns the explicit Name and Rav Giddel’s concerns the duration of the blessing. Represent each feature by a flag. The two readings give the same verdict exactly when the features match. The speaker at the Water Gate uses the shared Ezra identity. -/
theorem blessing (name duration : Bool) :
    (EzraMagnifiesTheName.inPassage Bible.Catalog.ezra = true ∧
      EzraMagnifiesTheName.reading Talmud.Catalog.rav name duration =
      EzraMagnifiesTheName.reading Talmud.Catalog.«rav-giddel» name duration) ↔
    name = duration := by
  have h := EzraMagnifiesTheName.textualCase name duration
  exact ⟨fun a => Classical.byContradiction fun ne => (h.2.mpr ne) a.2,
    fun eq => ⟨h.1.1,Classical.byContradiction fun ne => h.2.mp ne eq⟩⟩

/-! Neh.8.1 Neh.8.3 Exo.15.22 | ezra water-gate | What interval does the later reading rule exclude?
The people request a reading from Ezra. The later discussion about three days without Torah draws on the wilderness journey. Its threshold is tested for every possible interval here. The assembly itself supplies no schedule. -/
theorem interval (days : Nat) :
    (EzraTenOrdinancesAndTheThreeDays.inPassage Bible.Catalog.ezra = true ∧
      EzraTenOrdinancesAndTheThreeDays.withoutTorahTooLong days = false) ↔ days < 3 := by
  have known := EzraTenOrdinancesAndTheThreeDays.consequence.1.1
  change EzraTenOrdinancesAndTheThreeDays.inPassage Bible.Catalog.ezra = true at known
  simp [known, EzraTenOrdinancesAndTheThreeDays.withoutTorahTooLong]

/-! Neh.13.2 Deu.23.3 Deu.23.4 | balaam moab ammon | Which speaker gives the earlier gloss on the excluded peoples?
Nehemiah recalls the lack of bread and water and the hiring of Balaam. The commentary’s order distinguishes the gloss about admission to the assembly from the later gloss. Selecting the first position recovers the speaker in either direction. -/
theorem welcome (speaker : Talmud.Person) :
    ((TwoLamentationsGlosses.readings.filter fun x => x.2 < 30).map Prod.fst).head? = some speaker ↔
    speaker = Talmud.Catalog.«rabbi-yonatan» := by
  rw [TwoLamentationsGlosses.consequence.2.1]
  simp [eq_comm]

/-! Jdt.5.12 Jdt.5.13 Jdt.9.8 Exo.14.20 | achior-judith judith-douay egypt | Does recounting the drowning later put the singer at the moment of loss?
Achior’s history and Judith’s prayer recall the sea. Apply the Talmud’s restriction on the angels’ song to the time of the event. In that model permission is equivalent to the absence of drowning at the time in question. -/
theorem remembrance (now : Bool) :
    NoSongWhileDrowning.songAllowed now = true ↔ now = false := by
  have h := (NoSongWhileDrowning.textualCase now).2
  cases now <;> simp_all

end Bible.GateAgreements
