namespace Bible.JubileeCycle

-- n counts completed years before the Jubilee, from 0 to 49.
def crops (n : Nat) := n - n / 7
def remaining (n : Nat) := crops 49 - crops n

/-! Lev.25.1 Lev.25.2 Lev.25.3 Lev.25.4 Lev.25.5 Lev.25.8 | moses | How many ordinary harvests fit in seven weeks of years?
The count starts on entering the land. Each full week of years contributes six ordinary harvests and one rest. The model counts one ordinary harvest per working year and excludes spontaneous growth from the count. -/
theorem weeks (weeks : Nat) :
    crops (7 * weeks) = 6 * weeks ∧ crops (7 * 7) = 42 := by
  unfold crops
  omega

/-! Lev.25.3 Lev.25.4 Lev.25.8 Lev.25.15 Lev.25.16 |  | When does one more elapsed year leave the remaining crop count unchanged?
For an uninterrupted cycle of forty-nine years, advancing past a seventh year removes no ordinary harvest. In each other year the remaining count falls by one. -/
theorem step (n : Nat) (before : n < 49) :
    (remaining (n+1) = remaining n ↔ (n+1) % 7 = 0) ∧
    ((n+1) % 7 ≠ 0 → remaining (n+1) + 1 = remaining n) := by
  unfold remaining crops
  omega

/-! Lev.25.8 Lev.25.9 Lev.25.10 Lev.25.11 Lev.25.12 Lev.25.13 |  | How does the Jubilee follow the seventh rest?
The trumpet marks the proclamation on the day of expiation. Number the Jubilee as the year following the seven complete weeks. The forty-ninth year is a rest and the fiftieth adds a second year without an ordinary harvest. This calculation leaves the start of the next cycle open. -/
theorem jubilee (year : Nat) (next : year = 7 * 7 + 1) :
    year = 50 ∧ (year - 1) % 7 = 0 ∧ remaining (year - 2) = 0 := by
  subst year
  decide

/-! Lev.25.5 Lev.25.6 Lev.25.7 Lev.25.11 Lev.25.12 |  | Can the land rest while people and animals still eat?
The restrictions concern ordinary gathering. The text separately permits eating what grows. The two directions are consistent if there is at least one source of food outside the ordinary harvest. -/
theorem food (Food : Type) (ordinary : Food → Prop) :
    (∃ allowed : Food → Prop, (∀ f, ordinary f → ¬allowed f) ∧ ∃ f, allowed f) ↔
    ∃ f, ¬ordinary f := by
  constructor
  · rintro ⟨_,restrict,f,eat⟩
    exact ⟨f,fun h => restrict f h eat⟩
  · intro h
    exact ⟨fun f => ¬ordinary f,fun _ a b => b a,h⟩

/-! Lev.25.14 Lev.25.15 Lev.25.16 Lev.25.17 |  | Why does a longer run of harvests raise the price?
Take a constant positive value per harvest as an illustration of the instruction to count the fruits. With this assumption comparing the prices is equivalent to comparing the harvest counts. No particular unit price is prescribed here. -/
theorem price (rate a b : Nat) (positive : 0 < rate) :
    a * rate < b * rate ↔ a < b := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun ne => Nat.not_le_of_gt h (Nat.mul_le_mul_right rate ne)
  · exact fun h => Nat.mul_lt_mul_of_pos_right h positive

/-! Lev.25.18 Lev.25.19 Lev.25.20 Lev.25.21 Lev.25.22 |  | What answers the question of food during the rest?
The promise of security leads to a question about supplies. Model the sixth-year blessing as three annual rations held at the start of year six. In this illustration the old store covers years six through eight, reaching the threshold of year nine. -/
theorem store (year : Nat) (start : 6 ≤ year) :
    year - 6 < 3 ↔ year < 9 := by
  omega

/-! Lev.25.23 Lev.25.24 Lev.25.25 Lev.25.26 Lev.25.27 Lev.25.28 |  | Can a lack of means turn the field sale into permanent loss?
Assume a willing kinsman redeems the field and a seller with means acts if no kinsman does. If neither route is available, Jubilee still returns the field. The equivalence identifies the cases in which the buyer continues to hold it. -/
theorem field (kin means jubileeArrived : Bool) :
    ¬ (kin = true ∨ (kin = false ∧ means = true) ∨ jubileeArrived = true) ↔
    (kin = false ∧ means = false ∧ jubileeArrived = false) := by
  cases kin <;> cases means <;> cases jubileeArrived <;> decide

/-! Lev.25.25 Lev.25.26 Lev.25.27 Lev.25.28 |  | How is the unused part of a field price recovered?
Under the constant-rate illustration, subtract the value of the harvests already enjoyed from the initial price. The difference equals the value of the remaining harvests. This concerns the accounting step alone. -/
theorem surplus (sold now rate : Nat) (order : sold ≤ now) (bound : now ≤ 49) :
    remaining sold * rate - (crops now - crops sold) * rate = remaining now * rate := by
  rw [← Nat.sub_mul]
  unfold remaining crops
  congr 1
  omega

/-! Lev.25.29 Lev.25.30 Lev.25.31 Lev.25.32 Lev.25.33 Lev.25.34 |  | Which house fails to return at Jubilee after the redemption window closes?
Assume the full year has passed without redemption. A village house returns, and so does a house under the Levite exception. An ordinary walled-city house stays with the buyer. The separate restriction on open ground lies outside these three house cases. -/
theorem house (walled leviteException : Bool) :
    ¬ (walled = false ∨ leviteException = true) ↔
    (walled = true ∧ leviteException = false) := by
  cases walled <;> cases leviteException <;> decide

/-! Lev.25.35 Lev.25.36 Lev.25.37 |  | Does changing the loan from money to food avoid the restriction?
The two clauses prohibit an increase on money and an increase on provisions. Obeying both excludes any case in which either kind of increase is exacted. -/
theorem aid (money foodIncrease : Prop) :
    (¬money ∧ ¬foodIncrease) ↔ ¬ (money ∨ foodIncrease) := by
  exact not_or.symm

/-! Lev.25.38 Lev.25.39 Lev.25.40 Lev.25.41 Lev.25.42 Lev.25.43 Lev.25.55 |  | What shared reason frames the limits on service?
The departure from Egypt is recalled at the start and end of the unit. Assume the chapter’s claim of prior service to God and its stated consequence excluding sale as a bondservant. In that case any proposed arrangement requiring such a sale contradicts the premise. -/
theorem exodus (belongs sale arrangement : Prop) (prior : belongs)
    (limit : belongs → ¬sale) (requiresSale : arrangement → sale) : ¬arrangement := by
  exact fun h => limit prior (requiresSale h)

/-! Lev.25.39 Lev.25.40 Lev.25.44 Lev.25.45 Lev.25.46 |  | Does this chapter give everyone the same release rule?
The passage distinguishes Israelites in poverty from foreigners held in hereditary slavery. Given one person subject to the latter provision and excluded from the former release rule, the rule cannot be universal. The proof records this inequality in the ancient text. -/
theorem unequal (Person : Type) (hereditary released : Person → Prop)
    (exampleCase : ∃ p, hereditary p) (scope : ∀ p, hereditary p → ¬ released p) :
    ¬ ∀ p, released p := by
  obtain ⟨p,h⟩ := exampleCase
  exact fun all => scope p h (all p)

/-! Lev.25.47 Lev.25.48 Lev.25.49 Lev.25.50 Lev.25.51 Lev.25.52 Lev.25.53 |  | Why do the many-year and few-year cases use the same reckoning?
The service calculation counts years of hire. Assume a fixed annual amount and a term divided between completed and remaining years. Subtracting the completed share leaves the same formula for any remaining term. -/
theorem wages (elapsed left annual : Nat) :
    (elapsed + left) * annual - elapsed * annual = left * annual := by
  rw [Nat.add_mul, Nat.add_sub_cancel_left]

/-! Lev.25.47 Lev.25.48 Lev.25.49 Lev.25.54 Lev.25.55 |  | Can the absence of a redeemer postpone release past Jubilee?
For the impoverished Israelite in this passage, release follows either earlier redemption or the Jubilee fallback. By the Jubilee both possibilities lead to departure with the children. -/
theorem family (redeemed jubileeArrived departed children : Prop)
    (early : redeemed → departed ∧ children)
    (fallback : ¬redeemed → jubileeArrived → departed ∧ children)
    (deadline : jubileeArrived) : departed ∧ children := by
  by_cases h : redeemed
  · exact early h
  · exact fallback h deadline

end Bible.JubileeCycle
