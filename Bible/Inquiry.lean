namespace Bible.Inquiry

def grounds (fulfilled diverts : Bool) := !fulfilled || diverts

/-! Deu.13.1 Deu.13.2 Deu.13.3 Deu.18.20 Deu.18.21 Deu.18.22 |  | What can a prediction establish about the speaker?
Consider a prediction claimed in the Lord’s name. Chapter 18 rejects a failed prediction. Chapter 13 rejects an appeal to other gods even after a fulfilled sign. Escaping both objections leaves the speaker’s authority undecided. -/
theorem objections (fulfilled diverts : Bool) :
    grounds fulfilled diverts = false ↔ fulfilled = true ∧ diverts = false := by
  cases fulfilled <;> cases diverts <;> decide

/-! Deu.13.1 Deu.13.2 Deu.13.3 Deu.18.22 |  | Can the failed-prediction test be reversed?
A claim about a future event can come true even as the speaker urges people to follow other gods. That case refutes the proposed inference that a fulfilled forecast always clears both objections. -/
theorem converse :
    ¬(∀ fulfilled diverts : Bool, fulfilled = true → grounds fulfilled diverts = false) := by
  intro universal
  have contradiction := ((objections true true).mp (universal true true rfl)).2
  contradiction

/-! Deu.13.2 Deu.13.3 Deu.13.4 Deu.13.5 | egypt | Are the two directions about listening inconsistent?
The refusals concern the invitation to other gods. The positive command concerns the voice of the Lord. Someone who follows that command and rejects the invitation cannot be treating both voices alike. -/
theorem voices (Lord invitation : Prop) (follow : Lord) (refuse : ¬invitation) :
    ¬(Lord ↔ invitation) := by
  exact fun same => refuse (same.mp follow)

/-! Deu.13.6 Deu.13.7 Deu.13.8 |  | Does closeness to the speaker supply an exception?
The list extends from family to a beloved friend. A restriction on assent for anyone in either group amounts to applying the restriction to each group, including people who belong to both. -/
theorem relationships (Person : Type) (family friend assent : Person → Prop) :
    (∀ p, family p ∨ friend p → ¬assent p) ↔
    (∀ p, family p → ¬assent p) ∧ (∀ p, friend p → ¬assent p) := by
  constructor
  · intro h
    exact ⟨fun p f => h p (.inl f), fun p f => h p (.inr f)⟩
  · rintro ⟨kin,close⟩ p (f|f)
    · exact kin p f
    · exact close p f

/-! Deu.13.5 Deu.13.9 Deu.13.10 Deu.13.11 | egypt | How does the stated reason differ from the intended effect?
The text looks back to an attempted diversion from the God of the exodus and forward to a hoped-for change in behaviour. Stating a purpose does not prove its success. The counterexample lets the stated ground and the purpose hold while the expected effect fails. -/
theorem purpose :
    ¬(∀ ground aim result : Prop, ground → aim → result) := by
  intro claim
  exact claim True True False trivial trivial

/-! Deu.13.12 Deu.13.13 Deu.13.14 Deu.17.4 |  | Is hearing a report the same as confirming it?
The text distinguishes hearing, inquiry and confirmation. With a report already heard, the evidentiary sequence is incomplete whenever inquiry or confirmation is missing. The parallel in chapter 17 also separates report from investigation. -/
theorem report (investigated confirmed : Bool) :
    (investigated && confirmed) = false ↔ investigated = false ∨ confirmed = false := by
  cases investigated <;> cases confirmed <;> decide

/-! Deu.13.14 Deu.13.15 Deu.13.16 Deu.12.4 |  | Why can one exception matter to a universal statement?
The city passage uses a collective expression. The later discussion of protected writing raises a question about its scope. One item in the collection outside a proposed class is sufficient to refute a claim about every item in that collection. -/
theorem exceptionToAll (Item : Type) (present withinScope : Item → Prop)
    (item : Item) (there : present item) (exceptional : ¬withinScope item) :
    ¬(∀ i, present i → withinScope i) := by
  exact fun all => exceptional (all item there)

/-! Deu.13.16 Deu.13.17 |  | How does the ban on retaining anything apply item by item?
The text says that none of the designated goods may remain in a hand. That is a statement about each such item. Even one retained item would be a counterexample. -/
theorem nothing (Item : Type) (designated retained : Item → Prop) :
    (∀ i, designated i → ¬retained i) ↔ ¬∃ i, designated i ∧ retained i := by
  constructor
  · rintro h ⟨i,d,r⟩
    exact h i d r
  · exact fun h i d r => h ⟨i,d,r⟩

/-! Deu.13.17 Deu.13.18 |  | Does hearing alone exhaust the closing condition?
The closing clause speaks of hearing and keeping the commands. With hearing assumed, the combined requirement still depends on observance. The proof makes no prediction about receiving mercy. -/
theorem hearing (heard kept : Prop) (listened : heard) :
    heard ∧ kept ↔ kept := by
  exact ⟨And.right, fun k => ⟨listened,k⟩⟩

/-! Deu.12.32 Deu.13.1 Deu.13.2 |  | What does the command against addition and subtraction require?
Italian and Hebrew place this instruction at the start of chapter 13. If every observed obligation is commanded and every commanded obligation is observed, the two classes coincide point by point. -/
theorem exactScope (Duty : Type) (commanded observed : Duty → Prop) :
    ((∀ d, observed d → commanded d) ∧ (∀ d, commanded d → observed d)) ↔
    (∀ d, commanded d ↔ observed d) := by
  exact ⟨fun h d => ⟨h.2 d,h.1 d⟩,fun h => ⟨fun d => (h d).mpr,fun d => (h d).mp⟩⟩

/-! Deu.18.1 Deu.18.2 Deu.18.3 Deu.18.4 Deu.18.5 |  | Does the lack of a territorial share exclude support from offerings?
The passage denies a share of the land and separately specifies dues from offerings and produce. Together these premises contradict the claim that support requires a territorial share. -/
theorem livelihood (land support : Prop) (excluded : ¬land) (due : support) :
    ¬(support → land) := by
  exact fun requirement => excluded (requirement due)

/-! Deu.18.6 Deu.18.7 Deu.18.8 |  | Does an equal food portion imply equal total resources?
The visiting Levite receives the common portion in addition to what is due from home. With equal food portions, total amounts agree precisely when the independent inheritances agree. -/
theorem portions (food own other : Nat) :
    food + own = food + other ↔ own = other := by
  exact Nat.add_left_cancel_iff

/-! Deu.18.9 Deu.18.10 Deu.18.11 Deu.18.12 Deu.18.13 Deu.18.14 |  | Can local custom establish permission to imitate it?
The chapter contrasts what the other nations do with what Israel is instructed to do. One practice both customary there and forbidden here defeats a general inference from custom to permission. -/
theorem imitation (Practice : Type) (custom permitted : Practice → Prop)
    (p : Practice) (common : custom p) (excluded : ¬permitted p) :
    ¬(∀ x, custom x → permitted x) := by
  exact fun claim => excluded (claim p common)

/-! Deu.18.15 Deu.18.16 Deu.18.17 Deu.18.18 Deu.18.19 | moses | How does a prophet answer the request made at Horeb?
The people request a mediator. Moses describes words entrusted to the prophet and a duty to hear them. If the prophet transmits every entrusted word and the people hear each transmitted word, they hear every entrusted word. -/
theorem mediator (Word : Type) (entrusted spoken heard : Word → Prop)
    (faithful : ∀ w, entrusted w → spoken w) (listen : ∀ w, spoken w → heard w) :
    ∀ w, entrusted w → heard w := by
  exact fun w given => listen w (faithful w given)

/-! Deu.18.20 Deu.18.21 Deu.18.22 |  | Does checking a prediction settle every issue raised by the preceding verse?
Verse 20 distinguishes unauthorized speech in the Lord’s name from speaking in another name. Neither objection applies only when both are absent. The following question addresses the source of a particular word. -/
theorem authority (unauthorized other : Prop) :
    ¬(unauthorized ∨ other) ↔ ¬unauthorized ∧ ¬other := by
  exact not_or

end Bible.Inquiry
