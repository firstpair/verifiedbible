namespace Bible.OfferingChoices

/-! Lev.1.3 Lev.1.10 Lev.1.14 |  | Do the requirements for herd and flock settle the bird case?
The first two instructions share a condition on sex and soundness. The third names two kinds of bird. The case split keeps the stated conditions attached to the groups for which they are given. -/
theorem kinds (herd flock bird male sound dove pigeon : Prop)
    (first : herd → male ∧ sound) (second : flock → male ∧ sound)
    (third : bird → dove ∨ pigeon) (casesGiven : herd ∨ flock ∨ bird) :
    ((herd ∨ flock) ∧ male ∧ sound) ∨ (bird ∧ (dove ∨ pigeon)) := by
  rcases casesGiven with h | f | b
  · exact .inl ⟨.inl h,first h⟩
  · exact .inl ⟨.inr f,second f⟩
  · exact .inr ⟨b,third b⟩

/-! Lev.2.1 Lev.2.14 Lev.2.15 Lev.5.11 |  | Does flour always call for oil and frankincense?
The first-fruits instruction calls for both additions. The provision for a person unable to afford birds excludes both. A single preparation cannot meet these two sets of directions at once. -/
theorem additions (first sin oil incense : Prop) (grain : first → oil ∧ incense)
    (exception : sin → ¬ oil ∧ ¬ incense) :
    ¬ (first ∧ sin) ∧ (sin → ¬ (oil ∨ incense)) := by
  constructor
  · rintro ⟨a,b⟩
    exact (exception b).1 (grain a).1
  · intro b choice
    exact choice.elim (exception b).1 (exception b).2

/-! Lev.1.10 Lev.3.1 Lev.3.6 Lev.3.12 |  | Why must the kind of offering be known before applying the rule about sex?
The peace offering permits either sex for herd or flock, including a goat from the flock. Given a female animal accepted under that provision, the male requirement for the burnt offering rules out treating the two eligibility tests as identical. -/
theorem peace {A : Type} (male burnt accepted : A → Prop)
    (condition : ∀ a, burnt a → male a)
    (exampleGiven : ∃ a, accepted a ∧ ¬ male a) :
    ¬ (∀ a, accepted a → burnt a) := by
  obtain ⟨a,h,no⟩ := exampleGiven
  exact fun claim => no (condition a (claim a h))

/-! Lev.4.13 Lev.4.14 Lev.5.3 Lev.5.5 Lev.5.17 |  | Can later recognition matter after an unknowing act?
Both the collective and the individual cases distinguish the earlier lack of awareness from later discovery. In a case where recognition now triggers a duty, the initial ignorance cannot establish permanent exemption. -/
theorem recognition (unaware discovered duty : Prop)
    (earlier : unaware) (later : discovered) (response : discovered → duty) :
    ¬ (unaware → ¬ duty) :=
  fun claim => claim earlier (response later)

/-! Lev.5.6 Lev.5.7 Lev.5.11 |  | What if both of the first two offerings are beyond reach?
The alternatives depend on means. The second test leaves a flour offering available even when neither livestock nor birds can be afforded. The three cases exhaust the two decisions. -/
theorem means (animal birds remedy : Prop) (first : animal → remedy)
    (second : ¬ animal → birds → remedy) (last : ¬ animal → ¬ birds → remedy) :
    remedy := by
  by_cases a : animal
  · exact first a
  by_cases b : birds
  · exact second a b
  · exact last a b

/-! Lev.5.15 Lev.5.16 Lev.6.4 Lev.6.5 |  | How much is restored when the added fifth is measured against the loss?
The two passages name different recipients. For this calculation take the fifth as a fifth of the principal and count in units small enough for an exact division. Five shares of loss become six shares of restitution. -/
theorem restitution (principal extra paid : Nat)
    (fifth : principal = 5 * extra) (full : paid = principal + extra) :
    paid = 6 * extra ∧ (principal > 0 → paid > principal) := by
  omega

/-! Lev.7.12 Lev.7.15 Lev.7.16 Lev.7.17 |  | Which day separates the two time limits?
Number the day of offering as one. The thanksgiving rule permits day one alone. The vow or voluntary offering permits days one and two. Only day two satisfies the longer limit and falls outside the shorter one. -/
theorem days (day : Nat) (positive : 1 ≤ day) :
    (day ≤ 2 ∧ ¬ day ≤ 1) ↔ day = 2 := by
  omega

end Bible.OfferingChoices
