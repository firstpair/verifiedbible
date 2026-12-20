import Bible.Catalog
import VerifiedTalmud.PharaohAndTheThreeStagesOfTheDecree
import VerifiedTalmud.PharaohsDaughterWashes
import VerifiedTalmud.PharaohAstrologersWater

namespace Bible.NileDecree

open Talmud

/-! Exo.1.15 Exo.1.16 Exo.1.17 Exo.1.22 | pharaoh-h6547i nile | Does repeating the transition word remove a stage from the decree?
The orders to the midwives and the public order at the Nile concern the earlier king. In the discussion in Sotah the final stage extends the decree even to his own people. Comparing the numbered stages with their distinct markers leaves one repetition. -/
theorem stages (decree : Talmud.Person → Catalog.Entry)
    (river : decree Catalog.«pharaoh-h6547i» = Catalog.nile)
    (n : Nat) :
    decree Catalog.«pharaoh-h6547i» = Catalog.nile ∧ PharaohAndTheThreeStagesOfTheDecree.stages.length = n + PharaohAndTheThreeStagesOfTheDecree.stages.eraseDups.length ↔ n = 1 := by
  obtain ⟨a,b,_⟩ := PharaohAndTheThreeStagesOfTheDecree.textualCase.2
  rw [a,b,river]
  simp

/-! Exo.2.3 Exo.2.4 Exo.2.5 Exo.2.6 Isa.4.4 | daughter-of-pharaoh-h6547o nile | What does the reading of the princess’s descent add to washing at the river?
In Exodus the daughter of Pharao comes to wash at the Nile. Sotah quotes Isaiah and reads the washing as renouncing her father’s idols. With that interpretation established for this person, the location remains a separate condition. -/
theorem washing (visit : Talmud.Person → Catalog.Entry) :
    visit Catalog.«daughter-of-pharaoh-h6547o» = Catalog.nile ∧ PharaohsDaughterWashes.renounced Catalog.«daughter-of-pharaoh-h6547o» = true ↔ visit Catalog.«daughter-of-pharaoh-h6547o» = Catalog.nile := by
  exact ⟨And.left,fun h => ⟨h,PharaohsDaughterWashes.textualCase.2.2⟩⟩

/-! Exo.1.22 Exo.2.3 Exo.2.4 Exo.2.5 Exo.2.6 Exo.2.7 Exo.2.8 Exo.2.9 Exo.2.10 Num.20.13 | moses nile | Does rescue from the Nile settle the later question about water?
The astrologers’ interpretation in Sotah offers two explanations. Rescue eliminates the Nile as the fatal water for Moses. In that two-way interpretation, rejecting the other explanation as well is equivalent to rejecting the prediction. -/
theorem twoWaters (lost : Talmud.Person → Catalog.Entry → Bool)
    (rescued : lost Catalog.moses Catalog.nile = false)
    (dispute : Bool) :
    PharaohAstrologersWater.byWater (lost Catalog.moses Catalog.nile) dispute = false ↔ dispute = false := by
  constructor
  · intro h
    cases d : dispute
    · rfl
    · rw [rescued,d] at h
      contradiction
  · intro h
    cases w : PharaohAstrologersWater.byWater (lost Catalog.moses Catalog.nile) dispute
    · rfl
    · have k := (PharaohAstrologersWater.textualCase _ _).2 ⟨w,rescued⟩
      rw [h] at k
      contradiction

/-! Exo.3.7 Exo.3.8 Exo.3.9 Exo.3.10 | israel moses | What follows from the report of the cry and the sending of Moses?
The cry of Israel and the sight of the affliction occur before the commission to Moses. On that sequence the commission comes after each report, whichever of the two is first. -/
theorem heard (cry seen send : Talmud.Person → Nat)
    (before : cry Catalog.israel < send Catalog.moses)
    (also : seen Catalog.israel < send Catalog.moses) :
    max (cry Catalog.israel) (seen Catalog.israel) < send Catalog.moses := by
  omega

/-! Exo.7.19 Exo.7.20 Exo.7.21 Exo.7.22 Exo.7.23 Exo.7.24 Exo.7.25 | egypt pharaoh nile | Does imitation of the sign restore the drinking water?
Pharao turns away. The people in Egypt still dig along the river because the water cannot be drunk. These facts give a counterexample to the idea that reproducing the sign made the water drinkable. The report counts seven full days from the blow. -/
theorem digging (imitate dig : Catalog.Entry → Prop)
    (drink : Catalog.Entry → Prop)
    (leave : Talmud.Person → Prop)
    (copy : imitate Catalog.egypt)
    (turn : leave Catalog.pharaoh)
    (want : ¬ drink Catalog.nile)
    (seek : ¬ drink Catalog.nile → dig Catalog.egypt)
    (strike finish : Catalog.Entry → Nat)
    (week : finish Catalog.nile = strike Catalog.nile + 7) :
    leave Catalog.pharaoh ∧ dig Catalog.egypt ∧ ¬ (imitate Catalog.egypt → drink Catalog.nile) ∧ finish Catalog.nile - strike Catalog.nile = 7 := by
  exact ⟨turn,seek want,fun h => want (h copy),by omega⟩

/-! Exo.12.33 Exo.12.34 Exo.12.35 Exo.12.36 | moses egypt israel | How much of the request to Egypt follows the instruction?
The children of Israel carry out Moses’ instruction. If each requested class was granted, both precious metals and the clothing are included, without requiring that every family received all three. -/
theorem request (request : Talmud.Person → List String)
    (give : Catalog.Entry → Talmud.Person → String → Prop)
    (items : request Catalog.moses = ["silver","gold","clothing"])
    (granted : ∀ x ∈ request Catalog.moses, give Catalog.egypt Catalog.israel x) :
    give Catalog.egypt Catalog.israel "silver" ∧ give Catalog.egypt Catalog.israel "gold" ∧ give Catalog.egypt Catalog.israel "clothing" := by
  rw [items] at granted
  simp at granted
  exact granted

/-! Exo.13.11 Exo.13.12 Exo.13.13 Exo.13.14 Exo.13.15 Exo.13.16 Exo.34.18 | egypt canaan | Does the interval before entry into Chanaan shorten the feast?
The firstborn instruction looks forward to Chanaan. The week of unleavened bread recalls departure from Egypt. The elapsed time between the two places does not enter the length of the festival. -/
theorem memorial (leave enter : Catalog.Entry → Nat)
    (after : leave Catalog.egypt ≤ enter Catalog.canaan)
    (offset : Nat)
    (first last : Nat)
    (a : first = enter Catalog.canaan - leave Catalog.egypt + offset)
    (b : last = first + 6) :
    last + 1 - first = 7 ∧ enter Catalog.canaan - leave Catalog.egypt ≤ first := by
  omega

/-! Exo.17.8 Exo.17.9 Exo.17.10 Exo.17.11 Exo.17.12 Exo.17.13 Exo.17.14 Exo.17.15 Exo.17.16 | amalek | Does the first victory over Amalec end the conflict in the written memorial?
The victory is recorded. Read the closing declaration as extending conflict to the next generation every time it applies. Under this premise no generation is the last. -/
theorem generations (conflict : Catalog.Entry → Nat → Prop)
    (first : conflict Catalog.amalek 0)
    (next : ∀ n, conflict Catalog.amalek n → conflict Catalog.amalek (n+1)) :
    ∀ n, ∃ m, n < m ∧ conflict Catalog.amalek m := by
  have all : ∀ n, conflict Catalog.amalek n := by
      intro n
      induction n with
      | zero => exact first
      | succ n ih => exact next _ ih
  exact fun n => ⟨n+1,by omega,all _⟩

/-! Exo.18.8 Exo.18.9 Exo.18.10 Exo.18.11 Exo.18.12 | jethro moses israel aaron | Does naming Aaron alongside all the elders give a count of the guests?
Jethro offers sacrifices after hearing Moses. The report puts Aaron and the elders of Israel at the meal. The number of distinct guests contributed by those two descriptions increases by one only if Aaron lies outside the elders’ list. -/
theorem meal (hears : Talmud.Person → Talmud.Person → Prop)
    (account : hears Catalog.jethro Catalog.moses)
    (elders : Talmud.Person → List Talmud.Person)
    (distinct : (elders Catalog.israel).Nodup) :
    hears Catalog.jethro Catalog.moses ∧ (List.cons Catalog.aaron (elders Catalog.israel)).Nodup ↔ Catalog.aaron ∉ elders Catalog.israel := by
  simp [account,distinct]

end Bible.NileDecree
