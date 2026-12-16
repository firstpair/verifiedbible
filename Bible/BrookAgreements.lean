import VerifiedTalmud.FromHisHandMeansHisHand
import VerifiedTalmud.SiseraAndTheKishon
import VerifiedTalmud.TheDustOfRavsGrave
import VerifiedTalmud.AhazManassehAmonAndTheIdol
import VerifiedTalmud.PriestsAndLevitesCarryImpurity

namespace Bible.BrookAgreements
open Talmud

/-! Num.21.26 | arnon sihon | Why does taking territory from a king’s hand admit a reading about possession?
The Hebrew uses hand where the Douay rendering speaks of dominion. In the final rule a nonliteral reading is necessary exactly when the literal reading is unavailable. The earlier provisional rule made no such distinction. -/
theorem territory (literal : Bool) : FromHisHandMeansHisHand.meansActualHand literal true = false ↔ literal = false := by
  rw [(FromHisHandMeansHisHand.consequence literal).2]

/-! Jdg.5.20 Jdg.5.21 | kishon sisera | What completes the Kishon’s guarantee in the interpretation of the song?
The song describes the torrent sweeping people away. The commentary adds their arrival in the sea. The imported rule requires both steps. -/
theorem guarantee (swept sea : Bool) : SiseraAndTheKishon.guaranteePaid swept sea = true ↔ swept = true ∧ sea = true := by
  obtain ⟨yes, no⟩ := (SiseraAndTheKishon.consequence sea).2
  cases swept
  · rw [no]; simp
  · rw [yes]; simp

/-! Jdg.5.20 Jdg.5.21 | kishon sisera | What links the stars to the movement toward the Kishon?
In this reading the heat of the iron explains the descent to cool off. Given the descent of the stars, the interpretation depends precisely on the heating premise. -/
theorem descent (hot : Bool) : SiseraAndTheKishon.wentToKishon true hot = true ↔ hot = true := by
  rw [(SiseraAndTheKishon.textualCase hot).2]

/-! 2Ki.23.6 | kidron | Does the treatment of the object carried to the Kidron extend to attached ground?
The Talmud distinguishes the object from natural ground. Fix the worship premise. Under the imported rule the prohibition holds exactly for the detached case. -/
theorem ground (attached : Bool) : TheDustOfRavsGrave.benefitForbidden attached true = true ↔ attached = false := by
  obtain ⟨a,b⟩ := TheDustOfRavsGrave.consequence.2
  cases attached
  · rw [a]; simp
  · rw [b]; simp

/-! 2Ki.23.12 | kidron | Which locations in the three-king interpretation lie beyond the upper chamber?
The verse mentions the chamber and the courts. The commentary orders three placements. Within that list the two later placements are precisely the ones with index greater than one. -/
theorem placement (p : Nat) (h : p ∈ [AhazManassehAmonAndTheIdol.placement Catalog.ahaz,
      AhazManassehAmonAndTheIdol.placement Catalog.«menasseh-(king-of-judah)»,
      AhazManassehAmonAndTheIdol.placement Catalog.amon]) : 1 < p ↔ p = 2 ∨ p = 3 := by
  obtain ⟨a,m⟩ := AhazManassehAmonAndTheIdol.textualCase.2
  obtain ⟨b,_⟩ := AhazManassehAmonAndTheIdol.consequence.2
  rw [a,m,b] at h
  simp at h
  omega

/-! 2Ch.29.16 | kidron | Why do the priests hand over the material on its way to the Kidron?
Given an impurity to carry, the imported division of work assigns it to a priest precisely where the Levites cannot enter. The verse describes the handover at the entrance. -/
theorem handoff (entry : Bool) : PriestsAndLevitesCarryImpurity.priestCarries entry true = true ↔ entry = false := by
  obtain ⟨a,b⟩ := (PriestsAndLevitesCarryImpurity.consequence true).2
  cases entry
  · rw [a]; simp
  · rw [b]; simp

end Bible.BrookAgreements
