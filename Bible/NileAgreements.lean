import VerifiedTalmud.KingOrWickedAtTheRiverbank

namespace Bible.NileAgreements
open Talmud

/-! Exo.7.15 Exo.7.16 | nile pharaoh moses | Which reading calls for courtesy when Moses meets Pharaoh?
The instruction locates the encounter. The Talmud supplies the alternative readings. Hold both kingship and wickedness fixed. Before the reversal courtesy goes with the first attribution, after it with the other speaker. -/
theorem address (reversed speakerIsLaqish : Bool) :
    KingOrWickedAtTheRiverbank.polite true true
      (KingOrWickedAtTheRiverbank.saysKing reversed speakerIsLaqish) = true ↔
    speakerIsLaqish ≠ reversed := by
  rw [(KingOrWickedAtTheRiverbank.textualCase true _).2]
  obtain ⟨h₁, h₂, h₃⟩ := (KingOrWickedAtTheRiverbank.consequence speakerIsLaqish).2
  cases reversed
  · rw [h₃]; cases speakerIsLaqish <;> decide
  · cases speakerIsLaqish
    · rw [h₂]; decide
    · rw [h₁]; decide

end Bible.NileAgreements
