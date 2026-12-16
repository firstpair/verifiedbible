import Bible.Catalog
import VerifiedTalmud.SaulsSonsAndMephibosheth
import VerifiedTalmud.ThreeSignsAndSevenSons
import VerifiedTalmud.MichalTwoAttributions
import VerifiedTalmud.DavidAsksAboutTheConcealed
import VerifiedTalmud.LeviathanFeastAndMarket
import VerifiedTalmud.SixFiresAndTheSmoke

namespace Bible.RoyalAgreements
open Talmud

/-! 2Sa.23.15 2Sa.23.16 2Sa.23.17 1Ch.11.17 1Ch.11.18 1Ch.11.19 | david bethlehem | Does the count of three allow any of the men to be counted twice?
Count each participant at least once. The discussion identifies David and counts the three heroes. Its total is possible exactly when each contributes one to the count. This argument concerns the people in the story, independently of the discussion of concealed goods. -/
theorem three (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (DavidAsksAboutTheConcealed.inPassage Bible.Catalog.david = true ∧ a+b+c = 3) ↔
    (a = 1 ∧ b = 1 ∧ c = 1) := by
  have h := DavidAsksAboutTheConcealed.textualCase a b c
  exact ⟨fun eq => by have := eq.2; omega,
    fun one => ⟨h.1.1,h.2 one.1 one.2.1 one.2.2⟩⟩

/-! 2Ki.6.22 2Ki.6.23 | elisha samaria | Which conditions exclude someone from the later image of the feast?
The discussion cites the great meal in Kings to explain the word for a feast. It then describes a different feast for the righteous scholars. Negating its joint condition gives the two ways to fall outside that description. These conditions do not describe Elisha’s guests. -/
theorem meal (righteous scholar : Bool) :
    LeviathanFeastAndMarket.atTheFeast righteous scholar = false ↔
      righteous = false ∨ scholar = false := by
  have h := (LeviathanFeastAndMarket.textualCase righteous scholar).2
  rw [← Bool.not_eq_true, h]
  cases righteous <;> cases scholar <;> decide

/-! 1Ki.18.32 1Ki.18.33 1Ki.18.34 1Ki.18.35 1Ki.18.38 | elijah carmel-mount | Does the water in the trench require a separate fire for each material?
The discussion names Elijah and counts a class consuming both solids and liquids. Keep the other five classes fixed. The reported six are recovered exactly when the combined class is counted once. -/
theorem trench (combined : Nat) :
    (SixFiresAndTheSmoke.inPassage Bible.Catalog.elijah = true ∧
     SixFiresAndTheSmoke.kindsOfFire 1 1 combined 1 1 1 = 6) ↔ combined = 1 := by
  constructor
  · intro h
    have count := h.2
    unfold SixFiresAndTheSmoke.kindsOfFire at count
    omega
  · rintro rfl
    exact ⟨SixFiresAndTheSmoke.textualCase.1.1,SixFiresAndTheSmoke.textualCase.2⟩

/-! 2Sa.21.7 2Sa.21.8 2Sa.21.10 | mephibosheth mephibosheth-h4648h jonathan saul rizpah | Which Mephibosheth is spared before Rizpah’s vigil?
The first verse names Jonathan’s son, the next names Saul’s son by Rizpah. The first discussion identifies the former and the second identifies the latter. Among those two directory entries only Jonathan’s son satisfies the first identification. -/
theorem names (p : Talmud.Person) :
    (p = Bible.Catalog.mephibosheth ∨ p = Bible.Catalog.«mephibosheth-h4648h») ∧
      SaulsSonsAndMephibosheth.inPassage p = true ∧
      ThreeSignsAndSevenSons.inPassage Bible.Catalog.«mephibosheth-h4648h» = true ↔
      p = Bible.Catalog.mephibosheth := by
  constructor
  · rintro ⟨h,known,_⟩
    rcases h with rfl|rfl
    · rfl
    · exact absurd known (by decide)
  · rintro rfl
    exact ⟨.inl rfl,(SaulsSonsAndMephibosheth.consequence false).1.1,
      ThreeSignsAndSevenSons.consequence.1.2.2.1⟩

/-! 2Sa.21.8 2Sa.21.9 2Sa.21.10 | rizpah michal adriel | Which second count completes the seven in the vigil account?
The discussion adds the two sons of Rizpah to the five attributed to Michal. Keeping the first group fixed, the total reported in Samuel determines the other count uniquely. This arithmetic does not resolve the competing attributions. -/
theorem seven (others : Nat) :
    ThreeSignsAndSevenSons.handedOver 2 others = 7 ↔ others = 5 := by
  constructor
  · unfold ThreeSignsAndSevenSons.handedOver
    omega
  · rintro rfl
    exact ThreeSignsAndSevenSons.consequence.2

/-! 2Sa.21.8 1Sa.25.44 1Sa.18.19 | michal merab palti adriel | Can one exclusive attribution account for both citations about Michal?
The Douay line names Michol and Hadriel. The other citation names Phalti. The Talmud tests uniqueness across the two reports. Restricting the candidates to Adriel and Palti still leaves no unique candidate. This tests the reports together without imposing a rule about marriage over time. -/
theorem attributions (p : Talmud.Person) :
    MichalTwoAttributions.attributed Bible.Catalog.michal p ↔
      (p = Bible.Catalog.adriel ∨ p = Bible.Catalog.palti) ∧
      ¬ (∀ other, MichalTwoAttributions.attributed Bible.Catalog.michal other → other = p) := by
  exact ⟨fun h => ⟨h.2,fun unique => MichalTwoAttributions.conflict.2 ⟨p,h,unique⟩⟩,
    fun h => ⟨rfl,h.1⟩⟩

end Bible.RoyalAgreements
