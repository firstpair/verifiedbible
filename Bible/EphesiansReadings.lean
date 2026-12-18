namespace Bible.EphesiansReadings

/-! Eph.1.1 Eph.1.2 | paul jesus ephesus | Who receives the greeting?
Paul addresses the saints at Ephesus and the faithful in Christ. Both grace and peace belong to the greeting. -/
theorem greeting (Recipient : Type) (addressed grace peace : Recipient → Prop) (wish : ∀ r, addressed r → grace r ∧ peace r) (r : Recipient) (hearer : addressed r) : peace r := by exact (wish r hearer).2

/-! Eph.1.3 Eph.1.4 Eph.1.5 Eph.1.6 | jesus | When is the choice placed?
The choice for holiness and adoption precedes the foundation of the world. Any later blessing therefore follows the choice. -/
theorem beforeCreation (choice foundation blessing : Nat) (early : choice < foundation) (later : foundation ≤ blessing) : choice < blessing := by omega

/-! Eph.1.7 Eph.1.8 Eph.1.9 Eph.1.10 | jesus | What falls within the gathering in Christ?
The purpose disclosed in grace includes things in heaven and on earth. Either description suffices for inclusion. -/
theorem gather (Thing : Type) (heaven earth gathered : Thing → Prop) (above : ∀ x, heaven x → gathered x) (below : ∀ x, earth x → gathered x) (x : Thing) (scope : heaven x ∨ earth x) : gathered x := by exact scope.elim (above x) (below x)

/-! Eph.1.11 Eph.1.12 Eph.1.13 Eph.1.14 | jesus | What follows hearing and believing?
Paul turns from those who hoped first to his hearers. The promised Spirit who seals them is their pledge of inheritance. -/
theorem pledge (heard believed sealedBySpirit pledged : Prop) (signing : heard → believed → sealedBySpirit) (promise : sealedBySpirit → pledged) (h : heard) (b : believed) : pledged := by exact promise (signing h b)

/-! Eph.1.18 Eph.1.19 Eph.1.20 | jesus | Which power does Paul ask them to recognize?
The power at work toward believers is identified with the power that raised Christ. The identification transfers the description without equating believers with Christ. -/
theorem power (Power : Type) (towardBelievers atResurrection : Power) (raisedChrist : Power → Prop) (same : towardBelievers = atResurrection) (event : raisedChrist atResurrection) : raisedChrist towardBelievers := by rw [same]; exact event

/-! Eph.1.21 Eph.1.22 Eph.1.23 | jesus | Is the claim about dominion limited to the present age?
The head of the church is set above every named authority of either age. A future name is no exception. -/
theorem ages (Name : Type) (now future subjectToChrist : Name → Prop) (rule : ∀ n, now n ∨ future n → subjectToChrist n) (n : Name) (later : future n) : subjectToChrist n := by exact rule n (.inr later)

/-! Eph.2.1 Eph.2.2 Eph.2.3 Eph.2.4 Eph.2.5 Eph.2.6 Eph.2.7 | jesus | Did mercy wait for its recipients to be alive already?
The people described as dead in offences are the very people made alive and raised with Christ. The two descriptions concern different moments. -/
theorem mercy (Person : Type) (formerlyDead madeAlive raised : Person → Prop) (p : Person) (past : formerlyDead p) (gift : madeAlive p ∧ raised p) : ∃ x, formerlyDead x ∧ raised x := by exact ⟨p, past, gift.2⟩

/-! Eph.2.8 Eph.2.9 Eph.2.10 | jesus | How do works enter the account of grace?
Works are excluded as the source of salvation and assigned as a purpose of the new creation. Identifying these two roles would contradict the passage. -/
theorem works (source purpose : Prop) (gift : ¬source) (prepared : purpose) : ¬(purpose → source) := by exact fun same => gift (same prepared)

/-! Eph.2.14 Eph.2.15 Eph.2.16 | jesus | What becomes of the two sides of the partition?
Both are reconciled in one body. Following each side to that body gives the same destination. -/
theorem oneBody (Body : Type) (first second common : Body) (left : first = common) (right : second = common) : first = second := by exact left.trans right.symm

/-! Eph.2.20 Eph.2.21 Eph.2.22 | jesus | Where do the readers fit in the building?
Christ is the cornerstone. Those built into the growing temple share in the dwelling of God. -/
theorem dwelling (joined temple dwellingPlace : Prop) (construction : joined → temple) (purpose : temple → dwellingPlace) (readers : joined) : dwellingPlace := by exact purpose (construction readers)

/-! Eph.3.7 Eph.3.8 Eph.3.9 Eph.3.10 Eph.3.11 | paul jesus gentile | Can the least of the saints be entrusted with the mystery?
Paul names himself both least and commissioned to preach to the Gentiles. His example defeats a rule excluding the least from this ministry. -/
theorem minister (Person : Type) (least commissioned : Person → Prop) (paul : Person) (rank : least paul) (gift : commissioned paul) : ¬(∀ p, least p → ¬commissioned p) := by exact fun exclusion => exclusion paul rank gift

/-! Eph.3.12 | jesus | How does Paul describe access through faith?
Faith gives both boldness and access. A claim of faith without access would conflict with this promise. -/
theorem access (faith bold accessGiven : Prop) (promise : faith → bold ∧ accessGiven) (denied : ¬accessGiven) : ¬faith := by exact fun f => denied (promise f).2

/-! Eph.3.18 Eph.3.19 | jesus | Does knowing love imply exhausting it?
Paul prays that the saints know the love of Christ even as it surpasses knowledge. In the requested state, acquaintance does not entail complete comprehension. -/
theorem love (known exhausted : Prop) (prayerGranted : known) (surpasses : ¬exhausted) : ¬(known → exhausted) := by exact fun claim => surpasses (claim prayerGranted)

/-! Eph.3.20 Eph.3.21 | jesus | Does the doxology end with this generation?
Glory is ascribed through every generation. The generation following any chosen one is included. -/
theorem generations (glory : Nat → Prop) (allAges : ∀ n, glory n) (n : Nat) : glory n ∧ glory (n+1) := by exact ⟨allAges n, allAges (n+1)⟩

/-! Eph.4.13 Eph.4.14 Eph.4.15 | jesus | What stands between childhood and the winds of doctrine?
Maturity is meant to prevent being carried by every wind. In this image a single resisted wind suffices to refute universal drift. -/
theorem wind (Wind : Type) (carried : Wind → Prop) (w : Wind) (resisted : ¬carried w) : ¬(∀ gust, carried gust) := by exact fun drift => resisted (drift w)

/-! Eph.4.26 Eph.4.27 | satan | How long may anger be allowed to last?
The instruction gives sunset as a limit and warns against giving the devil an opening. An anger that persists past sunset has missed the limit. -/
theorem sunset (endOfAnger sunsetTime : Nat) (late : sunsetTime < endOfAnger) : ¬(endOfAnger ≤ sunsetTime) := by omega

/-! Eph.4.28 |  | Is ceasing to steal the whole instruction?
The former thief must also work so as to have something to share. Ceasing to steal while refusing work fails the combined instruction. -/
theorem labour (steals works canShare : Prop) (idle : ¬works) : ¬(¬steals ∧ works ∧ canShare) := by exact fun h => idle h.2.1

/-! Eph.4.30 Eph.4.31 |  | Can a person retain malice while putting away every listed vice?
The warning against grieving the Spirit extends to all malice. Removing clamour alone leaves that demand unmet. -/
theorem malice (clamour malice : Prop) (retained : malice) : ¬(¬clamour ∧ ¬malice) := by exact fun h => h.2 retained

/-! Eph.5.3 Eph.5.4 |  | What replaces foolish speech?
Thanksgiving is prescribed alongside the rejection of obscenity and foolish talk. Mere silence would leave the positive instruction unfulfilled. -/
theorem speech (obscene foolish thankful : Prop) (silent : ¬thankful) : ¬(¬obscene ∧ ¬foolish ∧ thankful) := by exact fun h => silent h.2.2

/-! Eph.5.9 Eph.5.10 Eph.5.11 Eph.5.12 |  | What tests a claim to be fruit of the light?
Goodness, justice and truth belong together. Secrecy cannot make an unjust deed pass that test. -/
theorem light (good just trueToWord : Prop) (unjust : ¬just) : ¬(good ∧ just ∧ trueToWord) := by exact fun h => unjust h.2.1

/-! Eph.5.18 Eph.5.19 Eph.5.20 | jesus | How wide is the thanksgiving that accompanies the songs?
The injunction to give thanks always and for all things includes any particular occasion and gift. -/
theorem thanks (Time Gift : Type) (thankful : Time → Gift → Prop) (always : ∀ t g, thankful t g) (t : Time) (a b : Gift) : thankful t a ∧ thankful t b := by exact ⟨always t a, always t b⟩

/-! Eph.5.33 |  | Does the instruction single out one husband?
The direction to love one’s wife as oneself applies to each husband in particular, alongside the direction to the wife. -/
theorem each (Person : Type) (husband loves : Person → Prop) (rule : ∀ p, husband p → loves p) : ¬(∃ p, husband p ∧ ¬loves p) := by rintro ⟨p, h, n⟩; exact n (rule p h)

/-! Eph.6.1 Eph.6.2 Eph.6.3 Eph.6.4 |  | Does the child’s duty release the father from his own?
The promise accompanies honour for parents. Even where the child obeys, provocation by the father violates the instruction to the household. -/
theorem household (obeys provokes instructs : Prop) (provocation : provokes) : ¬(obeys ∧ ¬provokes ∧ instructs) := by exact fun h => h.2.1 provocation

/-! Eph.6.10 Eph.6.11 Eph.6.12 | satan | Is a flesh-and-blood opponent the enemy described here?
The armour is for standing against spiritual wickedness. Paul explicitly excludes flesh and blood from the target of the wrestling. -/
theorem armour (Target : Type) (human opposed : Target → Prop) (exclusion : ∀ t, opposed t → ¬human t) (t : Target) (flesh : human t) : ¬opposed t := by exact fun fight => exclusion t fight flesh

/-! Eph.6.16 Eph.6.17 |  | Which darts fall outside the shield’s stated reach?
The shield of faith can quench every fiery dart. The helmet and sword are named separately. No fiery dart is excluded from the shield’s scope. -/
theorem shield (Dart : Type) (fiery quenchable : Dart → Prop) (shieldOfFaith : ∀ d, fiery d → quenchable d) : ¬(∃ d, fiery d ∧ ¬quenchable d) := by rintro ⟨d, f, n⟩; exact n (shieldOfFaith d f)

/-! Eph.6.21 Eph.6.22 | paul tychicus | Why send Tychicus?
His commission joins news of Paul to comfort for his hearers. A messenger bringing news alone would fulfil only part of it. -/
theorem messenger (Person : Type) (news comfort : Person → Prop) (tychicus : Person) (mission : news tychicus ∧ comfort tychicus) : ∃ p, news p ∧ comfort p := by exact ⟨tychicus, mission⟩

/-! Eph.6.23 Eph.6.24 | jesus | Who falls within the closing wish of grace?
The greeting asks peace and charity with faith for the brethren, and grace for all who love the Lord in incorruption. -/
theorem blessing (Person : Type) (loves included : Person → Prop) (wish : ∀ p, loves p → included p) (p : Person) (outside : ¬included p) : ¬loves p := by exact fun h => outside (wish p h)

end Bible.EphesiansReadings
