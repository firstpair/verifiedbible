namespace Bible.Camp

/-! Num.5.1 Num.5.2 Num.5.3 Num.5.4 | moses | What would count as carrying out the whole command?
The report of compliance follows a list of three categories. Requiring removal for anyone in their union amounts to checking each category separately, even if they overlap. -/
theorem compliance (Person : Type) (skin discharge contact outside : Person → Prop) :
    (∀ p, skin p ∨ discharge p ∨ contact p → outside p) ↔
    (∀ p, skin p → outside p) ∧ (∀ p, discharge p → outside p) ∧ (∀ p, contact p → outside p) := by
  constructor
  · intro h
    exact ⟨fun p s => h p (.inl s), fun p d => h p (.inr (.inl d)), fun p c => h p (.inr (.inr c))⟩
  · rintro ⟨s,d,c⟩ p (a|b|e)
    · exact s p a
    · exact d p b
    · exact c p e

/-! Num.5.5 Num.5.6 Num.5.7 | moses | What does confession leave outstanding?
Given a confession, the monetary terms still require both principal and supplement. Either omission leaves the stated duties incomplete. -/
theorem confession (confessed principal supplement : Prop) (ack : confessed) :
    ¬(confessed ∧ principal ∧ supplement) ↔ ¬principal ∨ ¬supplement := by
  classical
  by_cases p : principal <;> simp [ack,p]

/-! Num.5.7 Num.5.8 |  | When does the priest receive restitution instead of an ordinary recipient?
In the two branches of the passage a recipient is available or no one can receive the payment. The fallback concerns the destination of the debt. The additional sacrifice is a separate obligation. -/
theorem recipient (available ordinary priest : Bool) :
    ((available = true → ordinary = true) ∧ (available = false → priest = true)) ↔
    (if available then ordinary else priest) = true := by
  cases available <;> simp

/-! Num.5.8 Num.5.9 Num.5.10 |  | Does receiving a sacred gift imply a missing heir?
The priest may receive restitution in the absence of an ordinary payee. The next verses name other gifts. A priest receiving firstfruits while a payee exists is consistent with both clauses. -/
theorem sources (payee firstfruits : Bool) :
    ((payee = false ∨ firstfruits = true) ∧ payee = true) ↔
    (payee = true ∧ firstfruits = true) := by
  cases payee <;> simp

def report (jealous witness _act : Bool) := jealous && !witness

/-! Num.5.11 Num.5.12 Num.5.13 Num.5.14 | moses | Can suspicion without a witness decide what happened?
Verse 14 explicitly allows a false suspicion. Compare two accounts with identical jealousy and no witness. The same report is compatible with both truth values of the allegation. -/
theorem uncertainty (jealous witness : Bool) :
    (report jealous witness true = true ∧ report jealous witness false = true) ↔
    (jealous = true ∧ witness = false) := by
  cases jealous <;> cases witness <;> decide

/-! Num.5.15 Num.5.16 Num.5.18 |  | What would violate the two exclusions on the offering?
The passage excludes oil and frankincense separately. Either addition suffices to break the combined restriction, even if the other is absent. -/
theorem exclusions (oil incense : Prop) :
    (¬oil ∧ ¬incense) ↔ ¬(oil ∨ incense) := by
  exact not_or.symm

/-! Num.5.19 Num.5.20 Num.5.21 Num.5.22 |  | Does assenting to a conditional statement assert its premise?
A person can affirm both branches of the oath while the charge is false. In that case only the assurance in the innocent branch is required for the two implications to hold. -/
theorem assent (charge assurance consequence : Prop) (innocent : ¬charge) :
    ((¬charge → assurance) ∧ (charge → consequence)) ↔ assurance := by
  exact ⟨fun h => h.1 innocent, fun a => ⟨fun _ => a, fun c => (innocent c).elim⟩⟩

/-! Num.5.19 Num.5.27 Num.5.28 |  | What does the closing assurance add to the earlier promise?
The earlier clause promises safety. Verse 28 adds children. The stronger promise entails the earlier one, and the converse under the safety premise requires precisely the additional clause. -/
theorem assurance (safe children : Prop) (earlier : safe) :
    (safe → safe ∧ children) ↔ children := by
  exact ⟨fun h => (h earlier).2, fun c s => ⟨s,c⟩⟩

/-! Num.5.14 Num.5.29 Num.5.30 Num.5.31 |  | Can a rule about responsibility be applied on suspicion alone?
Read the conclusion with the wrongdoing condition in verse 29. Under the other stated conditions, assigning responsibility for every possible conclusion requires establishing the wrongdoing. A false suspicion remains possible under verse 14. -/
theorem responsibility (wrongdoing : Prop) :
    (∀ conclusion : Prop, (wrongdoing → conclusion) → conclusion) ↔ wrongdoing := by
  exact ⟨fun h => h wrongdoing id, fun w _ implication => implication w⟩

end Bible.Camp
