namespace Bible.PeaceOfferings

/-! Lev.6.25 Lev.6.26 Lev.7.1 Lev.7.2 Lev.7.6 Lev.7.7 | aaron | What can be inferred about the place of the two offerings?
Both the sin and the trespass offerings are assigned the place of the burnt offering. Identifying the place in each passage establishes a shared location without identifying the offerings themselves. -/
theorem location (Place : Type) (sin trespass burnt : Place)
    (first : sin = burnt) (second : trespass = burnt) : sin = trespass := by
  exact first.trans second.symm

/-! Lev.7.3 Lev.7.4 Lev.7.5 Lev.7.6 Lev.7.7 |  | How can the altar and priest both receive portions?
The earlier verses name portions for the altar. A later clause allows the priestly meal. If altar portions are excluded from the meal, any part actually assigned to that meal witnesses a distinction between the two allocations. -/
theorem portions (Part : Type) (altar meal : Part → Prop)
    (apart : ∀ p, altar p → ¬meal p) (share : ∃ p, meal p) :
    ∃ p, meal p ∧ ¬altar p := by
  obtain ⟨p,m⟩ := share
  exact ⟨p,m,fun a => apart p a m⟩

/-! Lev.7.7 Lev.7.8 Lev.7.9 Lev.7.10 | aaron | How does an equal division differ from assigning the whole to the officiant?
The text names the officiating priest for several gifts, then speaks of equal shares among Aaron’s sons. In a distribution to at least two recipients, a positive equal share is strictly smaller than the whole. This arithmetic illustrates the distinction without deciding which offerings fall in each class. -/
theorem division (people share : Nat) (many : 2 ≤ people) (positive : 0 < share) :
    share < people * share := by
  have bound := Nat.mul_le_mul_right share many
  omega

/-! Lev.7.11 Lev.7.12 Lev.7.13 Lev.7.14 Lev.2.11 |  | Can leavened bread accompany an offering when leaven is excluded from the altar?
Leviticus 7 includes both kinds of bread and assigns a contribution to the priest. Leviticus 2 excludes leaven from the altar. If all accompanying loaves had to go on the altar, the leavened loaf would contradict the exclusion. -/
theorem accompanying (Loaf : Type) (brought leavened altar : Loaf → Prop)
    (bread : ∃ x, brought x ∧ leavened x) (limit : ∀ x, leavened x → ¬altar x) :
    ¬ ∀ x, brought x → altar x := by
  obtain ⟨x,here,leaven⟩ := bread
  exact fun all => limit x leaven (all x here)

/-! Lev.7.11 Lev.7.12 Lev.7.15 Lev.7.16 Lev.7.17 Lev.7.18 |  | Which occasions allow eating on the following day?
The thanksgiving rule stops before the next morning. Vowed and voluntary peace offerings allow the second day. Neither rule extends to the third day. The two time flags indicate whether the second or third day has begun. The third-day exclusion always takes precedence. -/
theorem window (thanks second third : Bool) :
    ((thanks = true ∧ second = false ∧ third = false) ∨
      (thanks = false ∧ third = false)) ↔
    (third = false ∧ (second = false ∨ thanks = false)) := by
  cases thanks <;> cases second <;> cases third <;> decide

/-! Lev.7.15 Lev.7.16 Lev.7.17 Lev.19.5 Lev.19.6 Lev.19.7 |  | Which day distinguishes the shorter and longer periods?
Count the offering day as one. The two-day period in the parallel passage exceeds the one-day thanksgiving period only on day two. This checks the endpoints of the two schedules. -/
theorem difference (day : Nat) (positive : 1 ≤ day) :
    (day ≤ 2 ∧ ¬day ≤ 1) ↔ day = 2 := by
  omega

/-! Lev.7.15 Lev.7.16 Lev.7.17 Lev.7.18 Lev.7.19 Lev.7.20 Lev.7.21 |  | Does meeting the time limit suffice?
The text separately addresses the meat touching something impure and the ritual status of the person eating. Within these three tests the time condition cannot override either exclusion. This comparison assumes the statuses are known. -/
theorem meal (inTime meatPure eaterPure : Bool) :
    (inTime = true ∧ meatPure = true ∧ eaterPure = true) ↔
    ¬ (inTime = false ∨ meatPure = false ∨ eaterPure = false) := by
  cases inTime <;> cases meatPure <;> cases eaterPure <;> decide

/-! Lev.7.19 Lev.7.20 Lev.7.21 |  | Can two different exclusions explain the same result?
Compare pure meat with an impure eater and impure meat with a pure eater. Exactly one exclusion applies in either case. This does not equate the consequences assigned to the two cases. -/
theorem exclusions (meatPure eaterPure : Bool) :
    ((meatPure = true ∧ eaterPure = false) ∨
      (meatPure = false ∧ eaterPure = true)) ↔ meatPure ≠ eaterPure := by
  cases meatPure <;> cases eaterPure <;> decide

/-! Lev.7.22 Lev.7.23 Lev.7.24 Lev.7.25 | moses | Does permission for work imply permission to eat?
The instruction to Moses supplies a use for the fat of the animal that died. Read with the dietary restriction, this gives a counterexample to identifying every permitted use with permission to eat. -/
theorem use (Fat : Type) (work food : Fat → Prop)
    (caseGiven : ∃ x, work x ∧ ¬food x) : ¬ ∀ x, work x → food x := by
  obtain ⟨x,allowed,excluded⟩ := caseGiven
  exact fun all => excluded (all x allowed)

/-! Lev.7.26 Lev.7.27 Lev.17.13 Lev.17.14 |  | Does the prohibition stop with the three animals listed for fat?
The next clause names birds as well as beasts in its rule about blood. If even one bird falls outside the earlier list, limiting the blood rule to that list misses an expressly included case. -/
theorem birds (Animal : Type) (bird listed covered : Animal → Prop)
    (includes : ∀ x, bird x → covered x) (exampleBird : ∃ x, bird x ∧ ¬listed x) :
    ∃ x, covered x ∧ ¬listed x := by
  obtain ⟨x,b,outside⟩ := exampleBird
  exact ⟨x,includes x b,outside⟩

/-! Lev.7.28 Lev.7.29 Lev.7.30 Lev.7.31 Lev.7.32 Lev.7.33 Lev.7.34 | moses aaron | Does belonging to the priestly family identify the individual share?
The breast is assigned to Aaron and his sons. The right shoulder is assigned to the priest responsible for the service. If a family member did not perform that service, family membership alone cannot single out the recipient. -/
theorem allocation (Priest : Type) (family serves : Priest → Prop)
    (other : ∃ p, family p ∧ ¬serves p) :
    ¬ ∀ p, family p → family p ∧ serves p := by
  obtain ⟨p,f,absent⟩ := other
  exact fun all => absent (all p f).2

/-! Lev.7.34 Lev.7.35 Lev.7.36 Lev.7.37 Lev.7.38 | moses aaron | How can the concluding summary name a single occasion and a continuing grant?
The conclusion locates the command at Sinai and gives the portions to successive generations. Assume an initial grant and the stated continuation to each succeeding generation. The result extends beyond the day on which the service began. -/
theorem grant (receives : Nat → Prop) (initial : receives 0)
    (continues : ∀ n, receives n → receives (n+1)) : ∀ n, receives n := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih => exact continues n ih

end Bible.PeaceOfferings
