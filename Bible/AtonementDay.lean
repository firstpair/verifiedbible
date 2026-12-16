namespace Bible.AtonementDay

/-! Lev.10.1 Lev.10.2 Lev.16.1 Lev.16.2 Lev.16.3 Lev.16.4 Lev.16.12 Lev.16.13 | moses aaron nadab abihu | Why does the warning about entry leave room for Aaron’s service?
The address recalls the deaths of Nadab and Abiu. Aaron’s access is conditional. If entry requires the prescribed offerings, clothing and cloud, failure of any one condition rules out authorized entry. This implication leaves other conditions open. -/
theorem access (entry offerings clothing cloud : Prop)
    (rule : entry → offerings ∧ clothing ∧ cloud) :
    (¬offerings ∨ ¬clothing ∨ ¬cloud) → ¬entry := by
  intro absent enter
  obtain ⟨a,b,c⟩ := rule enter
  exact absent.elim (fun h => h a) (fun h => h.elim (fun j => j b) (fun j => j c))

/-! Lev.16.3 Lev.16.5 Lev.16.6 Lev.16.11 Lev.16.24 | aaron | How does the later reference to two burnt offerings fit the opening list?
Aaron brings one ram and the community supplies another. The two goats belong to a different category. Counting only the rams accounts for both burnt offerings mentioned when Aaron changes clothes. -/
theorem rams (personal communal goats : Nat) (a : personal = 1)
    (b : communal = 1) (c : goats = 2) :
    personal + communal = 2 ∧ personal + communal + goats = 4 := by
  omega

/-! Lev.16.5 Lev.16.7 Lev.16.8 Lev.16.9 Lev.16.10 | aaron | How many ways can the lots assign the two roles?
Label the goats A and B. A true flag means the goat receives the lot for the Lord. The text requires one of each lot. Exactly the two assignments with opposite flags meet this condition. -/
theorem lots (a b : Bool) :
    ((a = true ∧ b = false) ∨ (a = false ∧ b = true)) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-! Lev.16.8 Lev.16.9 Lev.16.10 Lev.16.15 Lev.16.20 Lev.16.21 Lev.16.22 | aaron | Can the goat sent away be the one named in the inner rite?
The lot for the Lord identifies the goat in the inner rite. The opposite lot identifies the live goat. If each goat receives one designation, the two descriptions cannot pick out the same animal. -/
theorem distinct (Goat : Type) (forLord : Goat → Prop) (inner live : Goat)
    (chosen : forLord inner) (other : ¬ forLord live) : inner ≠ live := by
  intro same
  exact other (same ▸ chosen)

/-! Lev.16.6 Lev.16.11 Lev.16.17 | aaron | What does the mention of the whole assembly add to the household?
The earlier formula covers Aaron and his household. The later one includes the congregation. An Israelite outside that household witnesses the wider scope. -/
theorem assembly (Person : Type) (house people : Person → Prop) :
    (∃ p, (house p ∨ people p) ∧ ¬house p) ↔ (∃ p, people p ∧ ¬house p) := by
  constructor
  · rintro ⟨p,either,outside⟩
    exact ⟨p,either.resolve_left outside,outside⟩
  · rintro ⟨p,member,outside⟩
    exact ⟨p,.inr member,outside⟩

/-! Lev.16.12 Lev.16.13 Lev.16.14 Lev.16.15 Lev.16.16 Lev.16.17 Heb.9.7 | aaron | For how long does the exclusion of other people apply?
Leviticus speaks of entry until departure. Treat the interval as including the entry instant and excluding the exit instant. If someone else is present, the time must fall before entry or at or after departure. Hebrews recalls the priest’s solitary access. -/
theorem alone (enter leave now : Nat) (present : Prop)
    (absence : enter ≤ now → now < leave → ¬ present) (other : present) :
    now < enter ∨ leave ≤ now := by
  by_cases h : enter ≤ now
  · exact .inr (Nat.le_of_not_gt fun before => absence h before other)
  · exact .inl (Nat.lt_of_not_ge h)

/-! Lev.16.16 Lev.16.18 Lev.16.19 Lev.16.20 Lev.16.21 Lev.16.33 | aaron | Which three places must be completed before the live goat is presented?
The sanctuary, tent and altar recur in the concluding summary. If their completion is required before the live goat, an unfinished place rules out reaching that stage. -/
theorem places (sanctuary tent altar live : Prop)
    (sequence : live → sanctuary ∧ tent ∧ altar) (incomplete : ¬sanctuary ∨ ¬tent ∨ ¬altar) :
    ¬live := by
  exact access live sanctuary tent altar sequence incomplete

/-! Lev.16.4 Lev.16.23 Lev.16.24 Lev.16.32 | aaron | What happens between the two changes of clothing?
Putting on the linen precedes leaving it in the tent. The washing of verse 24 follows removal and precedes putting on the priest’s own clothes. Hence the opening vesting precedes both later actions. -/
theorem vesting (linen remove wash own : Nat) (a : linen < remove)
    (b : remove < wash) (c : wash < own) : linen < wash ∧ linen < own := by
  omega

/-! Lev.16.23 Lev.16.24 Lev.16.25 Lev.16.26 Lev.16.27 Lev.16.28 | aaron | What common condition appears in both accounts of return to camp?
The person escorting the live goat and the person responsible for the remains have different duties. Each return clause requires both clothing and body to be washed. The comparison concerns those two attendants alone. -/
theorem returnToCamp (escort clothes body : Bool) :
    ((escort = true ∧ clothes = true ∧ body = true) ∨
      (escort = false ∧ body = true ∧ clothes = true)) ↔
    (clothes = true ∧ body = true) := by
  cases escort <;> cases clothes <;> cases body <;> decide

/-! Lev.16.29 Lev.16.30 Lev.16.31 Lev.23.27 Lev.23.28 Lev.25.9 |  | Which date connects the annual rest with the Jubilee proclamation?
Both passages specify the tenth day of the seventh month. The Jubilee proclamation further requires the Jubilee occasion. Every such proclamation falls on the annual observance, while the converse requires the extra condition. -/
theorem calendar (month day : Nat) (jubilee : Prop) :
    ((month = 7 ∧ day = 10) ∧ ¬(jubilee ∧ month = 7 ∧ day = 10)) ↔
    (month = 7 ∧ day = 10 ∧ ¬jubilee) := by
  grind

/-! Lev.16.29 Lev.16.31 |  | Does the rest provision distinguish a native from a resident stranger?
The work restriction expressly includes both groups. It applies to their union exactly when each group is covered on its own. -/
theorem rest (Person : Type) (native stranger abstains : Person → Prop) :
    (∀ p, native p ∨ stranger p → abstains p) ↔
    ((∀ p, native p → abstains p) ∧ (∀ p, stranger p → abstains p)) := by
  exact ⟨fun f => ⟨fun p h => f p (.inl h),fun p h => f p (.inr h)⟩,
    fun ⟨a,b⟩ p h => h.elim (a p) (b p)⟩

/-! Lev.16.4 Lev.16.32 Lev.16.33 Lev.16.34 | aaron moses | Why does the instruction extend beyond Aaron?
The closing command names an anointed successor. Suppose the first priest serves and each appointed successor inherits the same duty. Induction then carries the obligation across every link in such a succession. -/
theorem succession (duty : Nat → Prop) (first : duty 0)
    (successor : ∀ n, duty n → duty (n+1)) : ∀ n, duty n := by
  intro n
  induction n with
  | zero => exact first
  | succ n ih => exact successor n ih

/-! Lev.16.34 Heb.9.7 Heb.9.12 Heb.9.25 Heb.9.26 Heb.10.1 Heb.10.3 Heb.10.12 | jesus | How does Hebrews distinguish once a year from once?
Count annual observances over a run of complete years, with one observance per year. Hebrews contrasts that recurrence with a single offering of Christ. From the second year onward the counts differ. This is a comparison of frequency, not a measure of efficacy. -/
theorem recurring (years : Nat) (started : 1 ≤ years) :
    years * 1 ≠ 1 ↔ years ≥ 2 := by
  omega

end Bible.AtonementDay
