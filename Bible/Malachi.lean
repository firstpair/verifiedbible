namespace Bible.Malachi

/-! Mal.1.1 Mal.1.2 Mal.1.3 Rom.9.10 Rom.9.11 Rom.9.12 Rom.9.13 | malachi israel esau | Why does the reply about love begin with two brothers?
Malachi contrasts Jacob and Esau despite their shared family. Romans quotes that contrast. If the brothers receive different descriptions, a classification using only their common parentage cannot reproduce both. -/
theorem brothers (Parent : Type) (classify : Parent → Bool) (parent : Parent) :
    ¬(classify parent = true ∧ classify parent = false) := by
  rintro ⟨a,b⟩
  exact Bool.false_ne_true (b.symm.trans a)

/-! Mal.1.3 Mal.1.4 Mal.1.5 | edom israel | Does Edom’s ability to rebuild settle whether the work will last?
Edom speaks of rebuilding and the reply speaks of a subsequent undoing. Even if rebuilding goes ahead, later undoing excludes permanence in the prophet’s account. -/
theorem rebuilding (built undone lasts : Prop) (work : built) (reply : built → undone)
    (loss : undone → ¬lasts) : ¬lasts := by
  exact loss (reply work)

/-! Mal.1.6 Mal.1.7 Mal.1.8 Mal.1.9 Mal.1.10 | malachi | What is the unstated premise in the challenge about a governor?
Malachi asks whether a governor would welcome this offering. To reason from the governor’s refusal to the rejection of the gift at the altar, the argument needs a standard at least as demanding for the altar. -/
theorem governor (altar governor : Prop) (standard : altar → governor)
    (rejected : ¬governor) : ¬altar := by
  exact mt standard rejected

/-! Mal.1.11 Mal.1.12 Mal.1.13 Mal.1.14 |  | What makes the promised gift a case of deception?
The speaker describes someone with a suitable animal who makes a vow and supplies a defective substitute. With the vow made, both availability and substitution are needed to match this particular accusation. -/
theorem substitute (available defective : Bool) :
    (available && true && defective) = true ↔ available = true ∧ defective = true := by
  cases available <;> cases defective <;> decide

/-! Mal.2.1 Mal.2.2 Mal.2.3 Mal.2.4 | levi | What two failures appear together in the warning to the priests?
The warning names refusal to hear and refusal to take the charge to heart. Its combined condition is equivalent to the absence of either response. This does not make either response alone sufficient for faithful service. -/
theorem warning (hears considers : Bool) :
    (hears = false ∧ considers = false) ↔ (hears || considers) = false := by
  cases hears <;> cases considers <;> decide

/-! Mal.2.4 Mal.2.5 Mal.2.6 Mal.2.7 Mal.2.8 Mal.2.9 | levi | What contrast does the covenant with Levi supply?
The model of instruction joins truthful speech with upright conduct. The charge against the priests includes leading others astray. If upright instruction excludes that outcome, the charge contradicts the complete model even if learning is conceded. -/
theorem priest (truth upright misleads : Prop) (standard : upright → ¬misleads)
    (charge : misleads) : ¬(truth ∧ upright) := by
  exact fun h => standard h.2 charge

/-! Mal.2.10 Mal.2.11 Mal.2.12 | judah israel jerusalem | How does the question about a common father support the charge of betrayal?
The appeal to shared creation requires a moral premise linking kinship to faithfulness. Given that premise and the common origin, contempt for a brother conflicts with the duty described. -/
theorem covenant (common faithful contempt : Prop) (origin : common)
    (duty : common → faithful) (incompatible : faithful → ¬contempt) : ¬contempt := by
  exact incompatible (duty origin)

/-! Mal.2.13 Mal.2.14 Mal.2.15 Mal.2.16 |  | Why do tears at the altar leave the complaint unanswered?
When the worshippers ask why the offering is refused, the prophet recalls the marriage covenant. Their tears and the refusal stand together in the passage. Tears alone cannot imply acceptance. -/
theorem tears (wept accepted : Prop) (tears : wept) (refusal : ¬accepted) :
    ¬(wept → accepted) := by
  exact fun inference => refusal (inference tears)

/-! Mal.2.17 Mal.3.1 Mal.3.2 Mal.3.3 Mal.3.4 | levi judah jerusalem | Why does the promised arrival lead to a question about who can stand?
The people ask for judgment. The answer describes a refining process before an acceptable offering. If the refining prepares the priests and their preparation leads to acceptable service, the two stages compose. -/
theorem refining (arrival prepared accepted : Prop) (refinePeople : arrival → prepared)
    (service : prepared → accepted) : arrival → accepted := by
  exact fun a => service (refinePeople a)

/-! Mal.3.1 Mat.11.10 Mrk.1.2 Luk.7.27 | malachi | What order is preserved in the three Gospel citations?
Each citation places the messenger before the one whose way he prepares. If the messenger arrives before the preparation is complete and preparation finishes by the arrival, the messenger precedes that arrival. The comparison isolates the shared sequence. -/
theorem messenger (sent prepared arrival : Nat) (early : sent < prepared)
    (ready : prepared ≤ arrival) : sent < arrival := by
  exact Nat.lt_of_lt_of_le early ready

/-! Mal.3.5 Mal.3.6 Mal.3.7 | israel | How can an unchanged speaker call for change?
The prophet affirms divine constancy while describing a departure by the people and calling them back. Equality of one party’s earlier and later states places no requirement of equality on the other party. -/
theorem constancy (fixed before after : Bool) :
    (fixed,before) ≠ (fixed,after) ↔ before ≠ after := by
  simp

/-! Mal.3.7 Mal.3.8 Mal.3.9 Mal.3.10 Mal.3.11 Mal.3.12 |  | Why does the answer about tithes specify the whole amount?
The question about returning is followed by a complaint about withholding. For a delivery no greater than the amount due, the shortfall is zero exactly when delivery is complete. This arithmetic describes the obligation alone. -/
theorem tithe (due delivered : Nat) (bounded : delivered ≤ due) :
    due - delivered = 0 ↔ delivered = due := by
  omega

/-! Mal.3.13 Mal.3.14 Mal.3.15 Mal.3.16 Mal.3.17 Mal.3.18 |  | Does present prosperity establish that service makes no difference?
The complaint points to present appearances. The reply promises a later distinction. Two groups can share one present outcome while differing in the later assessment. -/
theorem record (now laterA laterB : Bool) :
    (now,laterA) = (now,laterB) ↔ laterA = laterB := by
  simp

/-! Mal.4.1 Mal.4.2 Mal.4.3 |  | How can one day be described through both fire and healing?
The two images are addressed to different groups. Assuming the groups are disjoint, no single person is required by these two descriptions to belong to both. -/
theorem day (Person : Type) (proud reverent : Person → Prop)
    (separate : ∀ p, proud p → ¬reverent p) : ¬∃ p, proud p ∧ reverent p := by
  rintro ⟨p,h,r⟩
  exact separate p h r

/-! Mal.4.4 Mal.4.5 Mal.4.6 Luk.1.17 | moses sinai israel elijah | What part of the two-way reconciliation recurs in Luke?
After recalling the law of Moses and the promise of Elijah, Malachi speaks of parents turning to children and children to parents. Luke repeats the first direction and continues with a different description. With the first direction granted, the remaining requirement for Malachi’s pair is the return movement. -/
theorem hearts (parents children : Bool) :
    (parents = true ∧ (parents && children) = false) ↔
    parents = true ∧ children = false := by
  cases parents <;> cases children <;> decide

end Bible.Malachi
