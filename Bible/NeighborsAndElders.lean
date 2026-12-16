namespace Bible.NeighborsAndElders

/-! Deu.19.4 Deu.19.6 Deu.19.7 Deu.19.10 |  | Why does the journey matter if the person is innocent?
The argument for accessible refuge presupposes that a person free of prior hatred can still face danger on a long journey. Such a case refutes the claim that freedom from guilt by itself guarantees safety. -/
theorem danger {P : Type} (innocent safe : P → Prop)
    (risk : ∃ p, innocent p ∧ ¬ safe p) : ¬ (∀ p, innocent p → safe p) := by
  obtain ⟨p,h,r⟩ := risk
  exact fun claim => r (claim p h)

/-! Deu.19.2 Deu.19.7 Deu.19.8 Deu.19.9 Deu.19.10 |  | What does the second group add?
The instruction begins with three cities. Under the stated conditions of enlargement and observance, adding another three gives six and doubles the original number. -/
theorem cities (initial added : Nat) (expanded observe : Prop)
    (first : initial = 3) (rule : expanded → observe → added = 3)
    (land : expanded) (keep : observe) :
    initial + added = 6 ∧ initial + added = 2 * initial := by
  rw [first,rule land keep]
  decide

/-! Deu.19.4 Deu.19.11 Deu.19.12 |  | Can arrival in the city settle the question of intent?
The earlier case excludes prior hatred. The later case expressly includes it, although the person has also fled. Arrival therefore cannot establish the condition in the earlier case. -/
theorem intent {P : Type} (arrived hated eligible : P → Prop)
    (condition : ∀ p, eligible p → ¬ hated p)
    (later : ∃ p, arrived p ∧ hated p) :
    ¬ (∀ p, arrived p → eligible p) := by
  obtain ⟨p,there,prior⟩ := later
  exact fun claim => condition p (claim p there) prior

/-! Deu.19.15 Deu.19.16 Deu.19.17 Deu.19.18 |  | What can one accusation begin?
An accusation can bring the parties before the judges for inquiry. If establishing the charge requires at least two witnesses, the inquiry may be required even though the testimony of one is insufficient. -/
theorem inquiry (count : Nat) (investigate established : Prop)
    (hear : 0 < count → investigate) (minimum : established → 2 ≤ count)
    (single : count = 1) : investigate ∧ ¬ established := by
  refine ⟨hear (by omega),fun h => ?_⟩
  have := minimum h
  omega

/-! Deu.20.1 Deu.20.3 Deu.20.4 |  | Does the exhortation depend on having greater numbers?
The speaker recalls deliverance from Egypt and appeals to divine presence. If that presence grounds the exhortation, a numerical disadvantage can coexist with a reason for courage. -/
theorem courage (present reason : Prop) (ours theirs : Nat)
    (assurance : present) (ground : present → reason) (fewer : ours < theirs) :
    reason ∧ ¬ (reason → theirs ≤ ours) := by
  have h := ground assurance
  exact ⟨h,fun claim => Nat.not_le_of_gt fewer (claim h)⟩

/-! Deu.20.5 Deu.20.6 Deu.20.7 Deu.20.8 |  | Must the person returning home be afraid?
The chapter gives independent grounds for returning. A newly built house awaiting dedication supplies one even if the builder is unafraid. The vineyard and betrothal supply further instances of unfinished commitments. -/
theorem unfinished (house vineyard marriage fear returnHome : Prop)
    (permission : house ∨ vineyard ∨ marriage ∨ fear → returnHome)
    (building : house) (calm : ¬ fear) :
    returnHome ∧ ¬ (returnHome → fear) := by
  have leave := permission (.inl building)
  exact ⟨leave,fun claim => calm (claim leave)⟩

/-! Deu.20.10 Deu.20.11 Deu.20.12 Deu.20.15 |  | Is an offer of peace the same as its acceptance?
The offer comes first. In the passage about distant cities, acceptance and refusal are incompatible replies. The example of refusal shows why the earlier offer alone cannot establish consent. -/
theorem peace {City : Type} (offered accepted refused : City → Prop)
    (opposed : ∀ c, refused c → ¬ accepted c)
    (caseGiven : ∃ c, offered c ∧ refused c) :
    ¬ (∀ c, offered c → accepted c) := by
  obtain ⟨c,offer,refusal⟩ := caseGiven
  exact fun rule => opposed c refusal (rule c offer)

/-! Deu.21.1 Deu.21.2 Deu.21.3 Deu.21.6 Deu.21.7 Deu.21.8 Deu.21.9 |  | Does the nearest town’s duty imply that its elders caused the death?
The elders have a public duty because their city is nearest. Their declaration denies personal involvement. Under those two premises the duty cannot itself establish personal guilt. -/
theorem elders (nearest duty guilty : Prop) (location : nearest)
    (assignment : nearest → duty) (declaration : ¬ guilty) :
    duty ∧ ¬ (duty → guilty) := by
  have responsible := assignment location
  exact ⟨responsible,fun claim => declaration (claim responsible)⟩

/-! Deu.21.15 Deu.21.16 Deu.21.17 |  | Can parental preference reverse the firstborn share?
In the two-son case the elder receives twice the ordinary portion. With a positive portion, assigning the larger share to the younger son would reverse the required inequality. -/
theorem firstborn (elder younger : Nat) (portion : 0 < younger)
    (doubleShare : elder = 2 * younger) :
    younger < elder ∧ ¬ elder ≤ younger := by
  omega

end Bible.NeighborsAndElders
