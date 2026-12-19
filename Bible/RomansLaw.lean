import Bible.Catalog

namespace Bible.RomansLaw

/-! Rom.7.1 Rom.7.2 Rom.7.3 |  | What changes the verdict in the illustration of a second union?
Paul assumes an existing marriage and considers a union with another man under two conditions. While the husband lives the bond remains. At his death it is released. With the second union held fixed the stated verdict is equivalent to the first husband still living. The comparison treats just these two cases. -/
theorem marriage (husbandLives bound withAnother calledAdulteress : Prop)
    (life : husbandLives → bound)
    (release : ¬ husbandLives → ¬ bound)
    (verdict : withAnother → (calledAdulteress ↔ bound)) :
    withAnother → (calledAdulteress ↔ husbandLives) := by
  grind

/-! Rom.7.2 Rom.7.3 Rom.7.4 | jesus | Whose death marks the transition in each half of the analogy?
The first example ends a woman’s bond at her husband’s death. The application describes the readers themselves as dead to the law through the body of Jesus. The transferable feature is release. One may accept both implications without a premise identifying the dying parties. -/
theorem analogy (husbandDies womanFree readersFree : Prop)
    (dieThrough belongTo : Talmud.Person → Prop)
    (picture : husbandDies → womanFree)
    (application : dieThrough Catalog.jesus → readersFree)
    (purpose : readersFree → belongTo Catalog.jesus) :
    (husbandDies ∧ dieThrough Catalog.jesus) → womanFree ∧ readersFree ∧ belongTo Catalog.jesus := by
  exact fun h => ⟨picture h.1,application h.2,purpose (application h.2)⟩

/-! Rom.7.4 Rom.7.5 Rom.7.6 | jesus | How can release result in a new kind of service?
The former passions bear fruit to death. The new belonging is to the risen Jesus with fruit for God as the aim. Paul describes release from the former detention together with service in newness of spirit. That gives an instance in which freedom from one bond coexists with a call to serve. -/
theorem fruit (oldPassions fruitToDeath released newService : Prop)
    (belongTo : Talmud.Person → Prop)
    (old : oldPassions → fruitToDeath)
    (change : released ∧ belongTo Catalog.jesus)
    (purpose : released → belongTo Catalog.jesus → newService) :
    (oldPassions → fruitToDeath) ∧ ¬ (released → ¬ newService) := by
  grind

/-! Rom.7.7 Rom.7.8 Exo.20.17 |  | Does learning the name of an offence identify the law with sin?
Paul gives the prohibition of coveting as the way he recognized desire. He distinguishes the command that makes it known from sin that takes occasion by the command. If the command is holy and sin lacks that property, the two can be distinguished even where they occur together. -/
theorem coveting (command sin : Nat)
    (holy teaches exploits : Nat → Prop)
    (prohibition : holy command ∧ teaches command)
    (occasion : ¬ holy sin ∧ exploits sin) : command ≠ sin ∧ ∃ x y, teaches x ∧ exploits y := by
  exact ⟨fun eq => occasion.1 (eq ▸ prohibition.1),_,_,prohibition.2,occasion.2⟩

/-! Rom.7.9 Rom.7.10 Rom.7.11 Rom.7.12 Rom.7.13 |  | Can the command be intended for life and figure in the account of death?
Paul reports the arrival of the command, the revival of sin, deception and death. He still calls the command holy, just and good. On his causal account sin uses the command as an occasion. The good purpose of the command therefore fails to guarantee the absence of death in the reported sequence. -/
theorem occasion (aimsAtLife sinActive deceived died : Prop)
    (aim : aimsAtLife)
    (occasion : sinActive)
    (deceit : sinActive → deceived)
    (result : deceived → died) : died ∧ ¬ (aimsAtLife → ¬ died) := by
  grind

/-! Rom.7.14 Rom.7.15 Rom.7.16 Rom.7.17 |  | Why can an unwanted deed indicate agreement with the law?
The speaker describes doing what he hates while accepting the law as spiritual. In the stated conditional, doing what he does not will indicates assent to the law’s goodness. Acknowledging that goodness and doing the deed therefore coexist in his example. -/
theorem consent (does wills agrees : Prop)
    (reported : does ∧ ¬ wills)
    (test : does → ¬ wills → agrees) : agrees ∧ ¬ (agrees → ¬ does) := by
  grind

/-! Rom.7.18 Rom.7.19 Rom.7.20 Rom.7.21 |  | Do either the desired good or the unwanted evil support identifying will with performance?
The speaker wills a good act he fails to perform and performs an evil act he does not will. The first is a counterexample to sufficiency of willing. The second is a counterexample to necessity. The two witnesses must be different acts. -/
theorem intention (wills does : Nat → Prop)
    (good evil : Nat)
    (first : wills good ∧ ¬ does good)
    (second : does evil ∧ ¬ wills evil) :
    good ≠ evil ∧ ¬ (∀ x, wills x → does x) ∧ ¬ (∀ x, does x → wills x) := by
  exact ⟨fun eq => second.2 (eq ▸ first.1),fun h => first.2 (h _ first.1),fun h => second.2 (h _ second.1)⟩

/-! Rom.7.22 Rom.7.23 Rom.7.24 Rom.7.25 | jesus | Why can delight and captivity be predicated of the same speaker?
The inward man delights in the law of God. A law in the members fights against the law of the mind and takes the speaker captive. The closing distinction of mind and flesh preserves those two descriptions while locating the answer to the cry for deliverance in grace through Jesus. -/
theorem members (delights captive : Nat → Prop)
    (speaker : Nat)
    (deliveranceThrough : Talmud.Person → Prop)
    (mind : delights speaker)
    (members : captive speaker)
    (answer : deliveranceThrough Catalog.jesus) :
    deliveranceThrough Catalog.jesus ∧ ¬ (∀ n, delights n → ¬ captive n) := by
  exact ⟨answer,fun h => h speaker mind members⟩

end Bible.RomansLaw
