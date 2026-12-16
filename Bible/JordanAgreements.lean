import VerifiedTalmud.BeyondTheJordanAndOnward
import VerifiedTalmud.GehaziAndTheNarrowPlace
import VerifiedTalmud.HunaAndTheUnstableHouse
import VerifiedTalmud.NimretzetAndNitztadak
import VerifiedTalmud.PriestlyBlessingInTheHolyTongue
import VerifiedTalmud.SixtyMilFromTheJordan
import VerifiedTalmud.SprinkledWhileUncircumcised
import VerifiedTalmud.ThreeParasangCamp

namespace Bible.JordanAgreements
open Talmud

/-! Gen.32.10 | jordan israel | How does the commentary use Jacob’s sense of unworthiness?
The discussion quotes Jacob when cautioning against counting on another miracle. Its example concerns a visitor who left before a collapse. In the model, extending the visit by exactly the remaining time still excludes the collapse because the end of the interval is open. -/
theorem jacob (arrive leave collapse delay : Nat)
    (order : arrive ≤ leave) (safe : leave < collapse) :
    ¬ HunaAndTheUnstableHouse.exposed arrive (leave + delay) collapse ↔ delay ≤ collapse - leave := by
  rw [(HunaAndTheUnstableHouse.consequence arrive leave collapse delay).2 order safe]
  omega

/-! Num.33.48 Num.33.49 | jordan moses | How do the two measurements of the camp agree?
The verse names the ends of the camp. The commentary supplies a three-parasang side and the model assumes four mil per parasang. With the other side fixed at three, nine square parasangs and a side of twelve mil give the same constraint. -/
theorem camp (side : Nat) : side * 3 = 9 ↔ 4 * side = 12 := by
  constructor
  · intro area
    exact (ThreeParasangCamp.consequence side).2 (by omega)
  · intro length
    exact (ThreeParasangCamp.textualCase side).2 (by omega)

/-! Deu.11.29 Deu.11.30 | jordan | Is simply crossing the Jordan enough for the location described in the commentary?
Rabbi Yehuda reads the expression as across the river and farther on. Once the crossing is granted, the location test turns entirely on the additional distance. -/
theorem beyond (onward : Bool) :
    BeyondTheJordanAndOnward.farSide true onward = true ↔ onward = true := by
  rw [(BeyondTheJordanAndOnward.consequence true onward).2]
  simp

/-! Deu.27.4 Jos.11.15 | jordan moses joshua | What happens to the charge of delay if Joshua fulfilled every command?
The discussion tests a proposed fault against the report that Joshua omitted nothing. In its model, a delay counts against Joshua precisely when the fulfillment premise is absent. Fix a delay and vary that premise. -/
theorem stones (complete : Bool) :
    SixtyMilFromTheJordan.sinOfJoshua complete true = false ↔ complete = true := by
  cases complete
  · decide
  · exact ⟨fun _ => rfl, fun _ => (SixtyMilFromTheJordan.consequence true).2⟩

/-! Deu.27.12 Num.6.23 | jordan moses | Which reading needs the comparison with the blessing at Gerizim?
The Rabbis compare two passages. Rabbi Yehuda derives the language requirement from the wording in Numbers alone. Counting the sources distinguishes their arguments even though both require the same language. -/
theorem blessing (yehuda : Bool) :
    PriestlyBlessingInTheHolyTongue.versesUsed yehuda = 2 ↔ yehuda = false := by
  cases yehuda
  · exact ⟨fun _ => rfl, fun _ => PriestlyBlessingInTheHolyTongue.textualCase.2.1⟩
  · rw [PriestlyBlessingInTheHolyTongue.consequence.2.1]
    decide

/-! Jos.4.19 Jos.5.2 | jordan joshua | How does the date of arrival enter the commentary’s chronology?
The crossing ends on the tenth. In the commentary the travelers’ weariness moves the next observance to the eleventh. The test relates that one-day difference to the stated reason. -/
theorem gilgal (weary : Bool) :
    SprinkledWhileUncircumcised.circumcisedOn weary = 10 + 1 ↔ weary = true := by
  have h := SprinkledWhileUncircumcised.consequence.2
  cases weary
  · rw [h.2]
    decide
  · exact ⟨fun _ => rfl, fun _ => h.1⟩

/-! 1Ki.2.8 | jordan david | What does the commentary’s reading of the word for the curse require?
David recalls both the curse and the meeting at the Jordan. The commentary reads the five Hebrew letters of the adjective as initials. With five letters available, five expansions require skipping none. -/
theorem word (skipped : Nat) :
    NimretzetAndNitztadak.expansion 5 skipped = 5 ↔ skipped = 0 := by
  constructor
  · unfold NimretzetAndNitztadak.expansion
    omega
  · exact (NimretzetAndNitztadak.textualCase 5 skipped).2 rfl

/-! 2Ki.6.1 2Ki.6.2 | jordan elisha gehazi | Why is the disciples’ meeting place suddenly too small?
The disciples propose moving to the Jordan. The commentary connects the shortage of space to students arriving after Gehazi left. With his departure fixed, the model equates the new crowding with their arrival. -/
theorem school (arrivals : Bool) :
    GehaziAndTheNarrowPlace.tooNarrowNow true arrivals = true ↔ arrivals = true := by
  rw [(GehaziAndTheNarrowPlace.consequence arrivals).2]

end Bible.JordanAgreements
