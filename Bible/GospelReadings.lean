
namespace Bible.GospelReadings

/-! Mat.20.2 Mat.20.9 Mat.20.10 Mat.20.12 Mat.20.13 Mat.20.14 Mat.20.15 | jesus | Does equal pay for unequal hours imply a shortfall under the agreement?
The first workers agreed to a penny and received the same penny as the last. Their comparison establishes no deficit against their agreed wage. -/
theorem wage (promised early late : Nat) (terms : promised = 1) (last : late = 1)
    (equal : early = late) : ¬ early < promised := by
  omega

/-! Mrk.2.9 Mrk.2.10 Mrk.2.11 Mrk.2.12 | jesus | What connects the visible healing to authority to forgive?
The man rises after the command. Treating the sign as evidence of authority requires the interpretive premise Jesus supplies. -/
theorem rise (command rose authority : Prop) (said : command) (walked : rose)
    (sign : command ∧ rose → authority) : authority :=
  sign ⟨said, walked⟩

/-! Luk.10.33 Luk.10.34 Luk.10.36 Luk.10.37 | jesus | How does the answer about mercy become a direction to act?
The traveler’s mercy identifies the neighbor. The final instruction to imitate the neighbor supplies the step from example to obligation. -/
theorem neighbor {Person : Type} (mercy neighbor imitate : Person → Prop) (traveler : Person)
    (aid : mercy traveler) (answer : ∀ x, mercy x → neighbor x)
    (instruction : ∀ x, neighbor x → imitate x) : imitate traveler :=
  instruction traveler (answer traveler aid)

/-! Jhn.20.14 Jhn.20.15 Jhn.20.16 Jhn.20.18 | jesus | Was seeing Jesus sufficient for Mary to recognize him at once?
She sees him before recognizing him. Her later report does not remove the earlier counterexample. -/
theorem recognition {Moment : Type} (sees knows : Moment → Prop) (t : Moment)
    (saw : sees t) (mistake : ¬ knows t) : ¬ ∀ m, sees m → knows m :=
  fun rule => mistake (rule t saw)

/-! Act.12.13 Act.12.14 Act.12.15 Act.12.16 | peter rhoda | Could Rhoda recognize Peter before opening the gate?
She recognizes the voice and runs inside while the gate remains closed. Opening is therefore unnecessary for this recognition. -/
theorem gate (recognized opened : Prop) (voice : recognized) (closed : ¬ opened) :
    recognized ∧ ¬ (recognized → opened) :=
  ⟨voice, fun need => closed (need voice)⟩

/-! Rom.16.1 Rom.16.2 | paul | What does Paul ask beyond welcoming Phoebe?
The request includes help in whatever matter arises. The model applies the general request to a particular need. -/
theorem welcome {Matter : Type} (needs help : Matter → Prop) (welcome : Prop)
    (request : welcome ∧ ∀ m, needs m → help m) (m : Matter) (need : needs m) : welcome ∧ help m :=
  ⟨request.1, request.2 m need⟩

/-! 1Co.12.17 1Co.12.18 1Co.12.19 1Co.12.20 | paul | Why would a body consisting entirely of eyes lose hearing?
Assume each eye lacks hearing and some member hears. The hearing member witnesses that the body contains more than eyes. -/
theorem body {Part : Type} (eye hears : Part → Prop) (distinct : ∀ p, eye p → ¬ hears p)
    (hearing : ∃ p, hears p) : ∃ p, ¬ eye p := by
  obtain ⟨p, h⟩ := hearing
  exact ⟨p, fun e => distinct p e h⟩

/-! 2Co.8.13 2Co.8.14 2Co.8.15 | paul | When can a surplus meet another household’s need without creating a new shortage?
For a transfer equal to the shortfall, keeping the donor’s reserve is equivalent to having that much above the reserve. -/
theorem balance (available reserve shortfall : Nat) (canGive : shortfall ≤ available) :
    reserve ≤ available - shortfall ↔ reserve + shortfall ≤ available := by
  omega

/-! Gal.6.2 Gal.6.4 Gal.6.5 | paul | Can mutual help coexist with personal responsibility?
Give each person responsibility for their own work and allow either to help both. This concrete relation satisfies both instructions together. -/
theorem burdens (own help : Bool → Bool → Prop) (duty : ∀ x, own x x)
    (aid : ∀ x y, x ≠ y → help x y) : own true true ∧ own false false ∧ help true false ∧ help false true :=
  ⟨duty true, duty false, aid true false (by decide), aid false true (by decide)⟩

/-! Eph.4.25 Eph.4.29 | paul | Does speaking truth exhaust the instruction about speech?
Truthfulness and building up the hearer are separate tests. A truthful utterance that fails the second cannot meet both. -/
theorem speech (truth builds : Prop) (honest : truth) (harm : ¬ builds) : truth ∧ ¬ (truth ∧ builds) :=
  ⟨honest, fun both => harm both.2⟩

/-! Php.2.25 Php.2.29 Php.2.30 | paul | Why include Epaphroditus among those to honor?
Paul asks the community to honor people who undertake such risks in service. The messenger’s case meets both descriptions. -/
theorem risk {Person : Type} (risk service honor : Person → Prop) (p : Person)
    (danger : risk p) (task : service p) (appeal : ∀ x, risk x ∧ service x → honor x) : honor p :=
  appeal p ⟨danger, task⟩

/-! Col.4.7 Col.4.8 Col.4.9 | paul | How much of the joint report can the readers expect?
If the messengers report everything happening here, any particular local event falls within that promise. A joint report does not assign each item to a particular speaker. -/
theorem messengers {Event : Type} (here report : Event → Prop) (promise : ∀ e, here e → report e)
    (a b : Event) (first : here a) (second : here b) : report a ∧ report b :=
  ⟨promise a first, promise b second⟩

/-! 1Th.2.8 1Th.2.9 | paul | How does working night and day serve the aim of avoiding a burden?
Assume the workers cover their needs from earnings and request only the remainder. Under those assumptions the requested contribution vanishes. -/
theorem labor (earnings needs : Nat) (covered : needs ≤ earnings) : needs - earnings = 0 := by
  omega

/-! 1Ti.4.15 1Ti.4.16 |  | Whom does perseverance in teaching concern?
The counsel links perseverance to two beneficiaries. A claim that only the teacher benefits conflicts with the stated consequence. -/
theorem persevere (persist teacher hearers : Prop) (promise : persist → teacher ∧ hearers)
    (continueTeaching : persist) : ¬ (teacher ∧ ¬ hearers) :=
  fun alone => alone.2 (promise continueTeaching).2

/-! 2Ti.4.11 2Ti.4.13 |  | Would bringing the cloak alone fulfill the request?
The letter includes books alongside the cloak and singles out the parchments. Missing books defeats fulfillment even with the cloak in hand. -/
theorem bring (cloak books parchments : Prop) (packed : cloak) (absent : ¬ books) :
    cloak ∧ ¬ (cloak ∧ books ∧ parchments) :=
  ⟨packed, fun all => absent all.2.1⟩

/-! Tit.3.13 Tit.3.14 |  | When is the instruction to supply the travelers met?
Both travelers must lack nothing. A single unmet need for either defeats that joint condition. -/
theorem travel (zenas apollos : Nat) : zenas + apollos = 0 ↔ zenas = 0 ∧ apollos = 0 := by
  omega

/-! Heb.13.2 |  | Is recognizing an angel necessary for offering hospitality to one?
The example of an unwitting host defeats a requirement of prior recognition. -/
theorem guests {Host : Type} (received knew : Host → Prop)
    (exampleHost : ∃ h, received h ∧ ¬ knew h) : ¬ ∀ h, received h → knew h := by
  obtain ⟨h, welcome, unaware⟩ := exampleHost
  exact fun rule => unaware (rule h welcome)

/-! 1Pe.4.10 1Pe.4.11 |  | How does a received gift become a duty of service?
The instruction applies to each gift received. Two gifts therefore generate two applications of stewardship. -/
theorem gifts {Gift : Type} (received serve : Gift → Prop) (charge : ∀ g, received g → serve g)
    (a b : Gift) (both : received a ∧ received b) : serve a ∧ serve b :=
  ⟨charge a both.1, charge b both.2⟩

/-! 2Pe.1.12 2Pe.1.13 2Pe.1.15 |  | Does reminding the readers imply that they are ignorant?
The writer affirms their knowledge while undertaking to remind them. The two claims rule out ignorance as a prerequisite. -/
theorem reminder (know remind : Prop) (established : know) (plan : remind) : ¬ (remind → ¬ know) :=
  fun inference => inference plan established

/-! 1Jn.3.17 1Jn.3.18 |  | What does refusal of help imply in the case described?
Given means and visible need, take practical help as a necessary expression of love. Refusal then defeats the claim of love. -/
theorem action (means need help love : Prop) (can : means) (sees : need)
    (test : love → means → need → help) (closed : ¬ help) : ¬ love :=
  fun claim => closed (test claim can sees)

/-! 2Jn.1.12 |  | Does the end of the letter mean there is nothing more to say?
The writer stops despite having more to communicate, hoping to speak in person. The stopping point cannot establish exhaustion of the subject. -/
theorem letter (stop more : Prop) (ends : stop) (remaining : more) : ¬ (stop → ¬ more) :=
  fun inference => inference ends remaining

/-! Jud.1.22 Jud.1.23 |  | Can the call for mercy be separated from caution in the final case?
The last instruction joins mercy to fear. Reading both as required leaves mercy alone insufficient for that case. -/
theorem mercy (mercy caution : Prop) (kind : mercy) : (mercy ∧ caution) ↔ caution :=
  ⟨And.right, fun careful => ⟨kind, careful⟩⟩

/-! Rev.21.4 Rev.21.5 |  | Which former troubles are excluded by the promise?
The vision excludes death, mourning, crying and pain individually. Any one remaining would contradict the joint promise. -/
theorem renewal (death mourning crying pain : Prop) (promise : ¬ death ∧ ¬ mourning ∧ ¬ crying ∧ ¬ pain) :
    ¬ (death ∨ mourning ∨ crying ∨ pain) := by
  intro remains
  rcases remains with d | m | c | p
  · exact promise.1 d
  · exact promise.2.1 m
  · exact promise.2.2.1 c
  · exact promise.2.2.2 p

end Bible.GospelReadings
