import VerifiedTalmud.AssyrianListReading
import VerifiedTalmud.HiredRazorBeyondTheRiver
import VerifiedTalmud.SennacheribsVowOfTwoSons
import VerifiedTalmud.ProphecyThatHadAlreadyCome

namespace Bible.EasternAgreements
open Talmud

/-! Ezr.4.10 | osnappar sennacherib euphrates | How does counting an epithet alter the eight-name reading?
Ezra’s description of Asenaphar is part of a discussion about literary designations. The imported count reaches eight only with the final phrase split and the epithet left out. Adding the epithet to that reading raises the count to nine. No identification of the historical kings follows from the count. -/
theorem designations (splitFinal : Bool) :
    AssyrianListReading.count splitFinal true = 9 ↔ splitFinal = true := by
  rw [(AssyrianListReading.epithet splitFinal).2, Nat.succ.injEq,
    (AssyrianListReading.parse splitFinal false).2]
  simp

/-! Isa.7.20 | isaiah euphrates | Why does the cited verse matter for the wording of the interpretation?
The discussion asks whether a particular description may be spoken in the absence of a written precedent. Fix its objectionable character in the imported rule. A refusal of permission then corresponds exactly to the absence of that precedent. -/
theorem wording (written : Bool) : HiredRazorBeyondTheRiver.sayable written true = false ↔ written = false := by
  rw [(HiredRazorBeyondTheRiver.textualCase written).2]

/-! Isa.7.20 | isaiah sennacherib euphrates | Are the two numbers in the narrative attached to the verse interchangeable?
The Talmud narrative associated with the image gives a price in measures and a separate count of sons. The counts are one and two respectively. This distinguishes which number belongs to which description. Isaiah itself gives neither number. -/
theorem twoCounts (price sons n : Nat) (p : price = SennacheribsVowOfTwoSons.seahGround)
    (s : sons = SennacheribsVowOfTwoSons.sonsPromised) :
    price < n ∧ n ≤ sons ↔ n = 2 := by
  have one := (SennacheribsVowOfTwoSons.textualCase price).2 p
  have two := (SennacheribsVowOfTwoSons.consequence sons).2 s
  omega

/-! Ezk.1.1 Ezk.1.2 Ezk.1.3 | ezekiel chebar | Why does the interpretation at the Chebar require an earlier prophetic experience?
The doubled verb in the Hebrew is read as indicating that prophecy had come before. In the imported model, holding the Babylonian setting fixed leaves just that earlier experience as the criterion for prophecy there. The chronology is the commentary’s reading. -/
theorem earlier (prior : Bool) : ProphecyThatHadAlreadyCome.prophecyAbroad prior true = true ↔ prior = true := by
  cases prior
  · rw [ProphecyThatHadAlreadyCome.textualCase.2]
  · rw [ProphecyThatHadAlreadyCome.consequence.2.1]

end Bible.EasternAgreements
