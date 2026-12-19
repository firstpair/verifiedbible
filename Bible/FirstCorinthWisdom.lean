import Bible.Catalog

namespace Bible.FirstCorinthWisdom

/-! 1Co.2.1 1Co.2.2 1Co.2.3 1Co.2.4 1Co.2.5 | jesus | What can be ruled out by preaching in weakness?
The subject is Jesus crucified. The speaker places his fear and trembling beside the demonstration of power, then distinguishes the grounds on which faith might stand. On the stated aim, a demonstration accompanying weakness can support faith without support from lofty speech. It does not follow that weakness alone suffices. -/
theorem foundation (preachedCrucified : Talmud.Person → Prop)
    (weak lofty demonstration support restsOnRhetoric : Prop)
    (subject : preachedCrucified Catalog.jesus)
    (condition : weak ∧ ¬ lofty)
    (witness : demonstration)
    (aim : preachedCrucified Catalog.jesus → demonstration → support)
    (dependence : restsOnRhetoric → lofty) :
    weak ∧ support ∧ ¬ restsOnRhetoric ∧ ¬ (support → lofty) := by
  grind

/-! 1Co.2.4 1Co.2.5 1Co.2.6 1Co.2.7 |  | Has Paul excluded all wisdom from his preaching?
He rejects relying on persuasive human wisdom and then says that he does speak wisdom among the mature. His contrast distinguishes the hidden wisdom ordained before the world from the wisdom of the passing rulers. The two predicates cannot be equivalent on the message he describes. -/
theorem senses (divine worldly : Nat → Prop)
    (message : Nat)
    (hiddenWisdom : divine message)
    (denial : ¬ worldly message) : ¬ (∀ m, divine m ↔ worldly m) := by
  exact fun h => denial ((h _).mp hiddenWisdom)

/-! 1Co.2.7 1Co.2.8 |  | How does the crucifixion bear on what the rulers knew?
Paul explicitly supplies the counterfactual about knowledge of the hidden wisdom. Read as a conditional for this argument, it takes the crucifixion as evidence against that knowledge. The conditional alone would not infer knowledge from an absence of crucifixion. -/
theorem rulers (knew crucified : Prop)
    (test : knew → ¬ crucified)
    (act : crucified) : ¬ knew ∧ ¬ (∀ a b : Prop, (a → ¬ b) → ¬ b → a) := by
  exact ⟨fun h => test h act,fun h => h False False (fun a => a.elim) id⟩

/-! 1Co.2.9 1Co.2.10 Isa.64.4 |  | Does the limit placed on sight and hearing also exclude revelation?
What God prepared lies beyond the listed routes of human discovery. The next verse attributes disclosure to the Spirit, who searches even the depths of God. One disclosed item outside those routes refutes the claim that every disclosure comes by one of them. -/
theorem revelation (seen heard conceived revealed : Nat → Prop)
    (prepared : Nat)
    (limit : ¬ seen prepared ∧ ¬ heard prepared ∧ ¬ conceived prepared)
    (given : revealed prepared) : ¬ ∀ x, revealed x → seen x ∨ heard x ∨ conceived x := by
  grind

/-! 1Co.2.10 1Co.2.11 1Co.2.12 |  | What does the comparison with a person’s own spirit distinguish?
Paul moves from a person's inward knowledge to the Spirit’s knowledge of the things of God. He distinguishes the Spirit received for knowing gifts from the spirit of this world. If reception holds of one and is denied of the other, identifying them defeats that contrast. -/
theorem spirits (received showsGifts : Nat → Prop)
    (world divine : Nat)
    (denied : ¬ received world)
    (given : received divine)
    (aim : received divine → showsGifts divine) : world ≠ divine ∧ showsGifts divine := by
  grind

/-! 1Co.2.12 1Co.2.13 1Co.2.14 1Co.2.15 |  | How can the same teaching be spoken and yet unreceived?
The teachers speak of things given by the Spirit. The natural hearer does not receive them, for Paul requires spiritual discernment. Select one item taught in this way. A hearer lacking that discernment suffices to separate public teaching from universal reception. -/
theorem discernment (taught discerns : Nat → Prop)
    (receives : Nat → Nat → Prop)
    (item hearer : Nat)
    (spoken : taught item)
    (need : ∀ n, receives n item → discerns n)
    (natural : ¬ discerns hearer) : ¬ (∀ x, taught x → ∀ n, receives n x) := by
  exact fun all => natural (need _ (all _ spoken _))

/-! 1Co.2.15 1Co.2.16 Isa.40.13 | jesus | Does having the mind of Christ mean teaching the Lord?
The chapter closes with Isaiah's question about instructing the Lord and an affirmation about the mind of Christ. Under the negative answer to the question the two claims together exclude the implication from sharing in the mind of Jesus to instructing him. -/
theorem instruction (hasMind instructs : Talmud.Person → Prop)
    (given : hasMind Catalog.jesus)
    (answer : ¬ instructs Catalog.jesus) : ¬ (∀ p, hasMind p → instructs p) := by
  grind

end Bible.FirstCorinthWisdom
