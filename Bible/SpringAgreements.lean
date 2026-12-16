import VerifiedTalmud.LoveAndHatredAtDawn
import VerifiedTalmud.WellSeenInADream
import VerifiedTalmud.NoShareInTheWorldToCome
import VerifiedTalmud.AgainstOnesTeacher
import VerifiedTalmud.PharaohAstrologersWater
import VerifiedTalmud.PharaohsAstrologersAndJeroboam
import VerifiedTalmud.ModestyInTheCave

namespace Bible.SpringAgreements
open Talmud
open Talmud.Catalog

/-! Gen.21.14 Num.22.21 | abraham balaam hagar | Does the common morning departure imply a common motive?
The cited words describe Abraham rising early. The commentary contrasts his motive with Balaam’s, coding love as true and hatred as false. Among these two examples alone, the love code picks out Abraham. Rising early by itself does not supply that interpretation. -/
theorem early (p : Person) (pair : p = abraham ∨ p = balaam) :
    LoveAndHatredAtDawn.motive p = some true ↔ p = abraham := by
  rcases pair with h | h <;> subst p
  · exact iff_of_true LoveAndHatredAtDawn.textualCase.2 rfl
  · rw [LoveAndHatredAtDawn.consequence.2.1]
    decide

/-! Gen.26.18 Gen.26.19 | isaac abraham | In which of the three readings does the well signify life?
Isaac restores the earlier names and his servants find living water. Berakhot distinguishes peace, Torah and life in a dream. Restricting attention to the three named interpreters makes the life reading identify Rava uniquely. -/
theorem living (p : Person) (choices : p = «rabbi-chanina-b-chama» ∨ p = «rabbi-natan-habavli» ∨ p = rava) :
    WellSeenInADream.wellSign p = 3 ↔ p = rava := by
  rcases choices with h | h | h <;> subst p
  · rw [WellSeenInADream.textualCase.2.1]; decide
  · rw [WellSeenInADream.textualCase.2.2]; decide
  · exact iff_of_true WellSeenInADream.consequence.2.1 rfl

/-! Exo.15.26 | moses | What changes when the verse is used as a formula?
The biblical promise concerns obedience. The discussion of the one who whispers this verse over a wound is a separate interpretive application. Holding its other two flags false, that practice alone determines the exclusion flag in this part of the commentary. -/
theorem healer (whisper : Bool) :
    NoShareInTheWorldToCome.excluded false whisper false = true ↔ whisper = true := by
  have casesOnly := (NoShareInTheWorldToCome.consequence false false false).2
  cases whisper
  · rw [casesOnly.2.2.2]
  · rw [casesOnly.2.1]

/-! Num.20.13 Num.21.5 | moses | How does the discussion distinguish quarrelling from complaining?
The water dispute and the next chapter’s complaint are assigned different roles in the sayings about a teacher. Within the pair of attributions, code one selects the quarrel reading and code two selects the complaint. -/
theorem quarrel (p : Person) (pair : p = «rabbi-hama-b-r-hanina» ∨ p = «rabbi-hanina-b-pappa») :
    AgainstOnesTeacher.saying p = some 1 ↔ AgainstOnesTeacher.saying p ≠ some 2 := by
  rcases pair with h | h <;> subst p
  · rw [AgainstOnesTeacher.textualCase.2.2]; decide
  · rw [AgainstOnesTeacher.consequence.2.1]; decide

/-! Exo.1.22 Exo.2.10 Num.20.13 | moses | What remains of the water prediction once the river explanation is excluded?
The narrative describes rescue and the later water dispute. The imported two-alternative interpretation distinguishes the river decree from Meribah. Excluding the river makes the general water flag equivalent to Meribah within that model. -/
theorem water (river meribah : Bool) (rescued : river = false) :
    PharaohAstrologersWater.byWater river meribah = true ↔ meribah = true := by
  constructor
  · exact fun h => (PharaohAstrologersWater.textualCase river meribah).2 ⟨h, rescued⟩
  · intro h; rw [rescued, h]; decide

/-! Exo.1.22 Num.20.13 | moses | Does recognizing water imply correct identification of the episode?
In the second discussion, the observers recognize water but may miss Meribah. With the observation held fixed, absence of the specified error is equivalent to identifying Meribah. The prediction belongs to the commentary. -/
theorem interpretation (recognized : Bool) :
    PharaohsAstrologersAndJeroboam.erred true recognized = false ↔ recognized = true := by
  rw [(PharaohsAstrologersAndJeroboam.textualCase recognized).2]
  cases recognized <;> decide

/-! Isa.43.3 Isa.43.4 | isaiah | What step does the narrative attached to Isaiah’s exchange image require?
The commentary applies the exchange language to a person who gave up his place. Given the initial pressure in its example, the yielding flag is equivalent to getting up. The episode and its flags are supplied by Berakhot, not by Isaiah’s description of nations. -/
theorem exchange (stood : Bool) : ModestyInTheCave.yielded true stood = true ↔ stood = true := by
  rw [(ModestyInTheCave.textualCase stood).2]

end Bible.SpringAgreements
