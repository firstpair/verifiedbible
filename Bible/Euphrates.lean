import Bible.Catalog

namespace Bible.Euphrates

/-! Gen.15.18 Exo.23.31 Deu.1.7 Deu.11.24 Jos.1.4 | euphrates abraham moses joshua | Which boundary remains explicit as the descriptions change?
Genesis, Deuteronomy and Joshua name the Euphrates. Exodus uses “the river.” Give the identification of the unnamed endpoint as a separate premise. This permits agreement on one landmark without equating every other boundary. -/
theorem bounds (genesis exodus law joshua : Catalog.Entry)
    (promise : genesis = Catalog.euphrates) (context : exodus = genesis)
    (later : law = Catalog.euphrates) (charge : joshua = law) :
    exodus = joshua ∧ genesis = law :=
  ⟨(context.trans promise).trans (charge.trans later).symm, promise.trans later.symm⟩

/-! Gen.31.21 Jdt.2.14 | euphrates israel mesopotamia | Does crossing the same river imply a common destination?
Jacob heads toward Galaad after crossing “the river.” Judith names the Euphrates and Mesopotamia. If the two crossings are assigned the same river but distinct destinations, no function of the river alone can recover both destinations. -/
theorem passing (first second : Catalog.Entry) (different : first ≠ second) :
    ¬ ∃ dest : Catalog.Entry → Catalog.Entry,
      dest Catalog.euphrates = first ∧ dest Catalog.euphrates = second := by
  rintro ⟨dest, a, b⟩
  exact different (a.symm.trans b)

/-! Gen.36.36 Gen.36.37 1Ch.1.47 1Ch.1.48 | euphrates shaul samlah | How does the parallel list resolve the pronoun before Saul of Rohoboth?
Genesis names Semla in the preceding line and uses a pronoun in the next one. Chronicles repeats his name. Taking the two successions as parallel identifies the predecessor without confusing Saul of Edom with a later king of Israel. -/
theorem succession (earlier later : Talmud.Person → Talmud.Person)
    (parallel : earlier Catalog.shaul = later Catalog.shaul)
    (named : later Catalog.shaul = Catalog.samlah) : earlier Catalog.shaul = Catalog.samlah :=
  parallel.trans named

/-! Num.22.5 Num.22.6 | euphrates balaam | What does the sender assume about Balaam?
The message gives a reason for seeking the speaker by the river. Under the sender’s stated belief that each pronouncement takes effect, an ineffective pronouncement would refute the belief. This records the sender’s reasoning. -/
theorem messengers {Person : Type} (pronounced effective : Person → Prop)
    (exception : ∃ p, pronounced p ∧ ¬ effective p) : ¬ ∀ p, pronounced p → effective p := by
  obtain ⟨p, said, failed⟩ := exception
  exact fun rule => failed (rule p said)

/-! Jos.24.2 Jos.24.3 Jos.24.14 Jos.24.15 Jos.24.16 Jos.24.18 | euphrates joshua abraham mesopotamia | Does the ancestors’ practice determine the people’s choice?
Joshua recalls the gods served beyond the river and then asks the people to choose. If the people keep their stated refusal to serve those gods, they cannot simply repeat every ancestral practice. -/
theorem choice {Practice : Type} (past now : Practice → Prop) (old : Practice)
    (ancestors : past old) (refusal : ¬ now old) : ¬ ∀ p, past p → now p :=
  fun inheritAll => refusal (inheritAll old ancestors)

/-! 2Sa.8.3 2Sa.10.16 1Ch.18.3 1Ch.19.16 | euphrates david | How much of the river identification is supplied by the parallel histories?
Both histories explicitly name the Euphrates in one report. In the other they refer to people beyond the river. On the assumption that each uses the same local reference in both reports, the two unnamed rivers agree. -/
theorem accounts (samuel chronicles : Catalog.Entry)
    (first : samuel = Catalog.euphrates) (second : chronicles = Catalog.euphrates) :
    samuel = chronicles :=
  first.trans second.symm

/-! 1Ki.4.21 1Ki.4.24 2Ch.9.26 | euphrates solomon egypt | What connects Solomon’s authority with the tribute report?
Within the region bounded by the river, take the first description to apply to each kingdom and the second to its king. If sending tribute is included in the first report, a proposed kingdom without tribute falls outside that description. -/
theorem authority {Kingdom : Type} (within subject tribute : Kingdom → Prop)
    (rule : ∀ k, within k → subject k) (report : ∀ k, within k → tribute k) :
    ∀ k, ¬ subject k ∨ ¬ tribute k → ¬ within k :=
  fun k absent inside => absent.elim (fun n => n (rule k inside)) (fun n => n (report k inside))

/-! 1Ch.5.9 | euphrates | Why is the eastward extent mentioned alongside the size of the herds?
Chronicles gives numerous cattle as the reason for the settlement’s extent. If each area has a fixed capacity and the herd exceeds the original capacity, fitting the herd requires a positive addition. The passage supplies no numerical capacity. -/
theorem range (herd old added : Nat) (pressure : old < herd) (fits : herd ≤ old + added) :
    0 < added ∧ herd - old ≤ added := by
  omega

/-! 1Ki.14.15 Isa.27.12 | euphrates isaiah | Do scattering beyond the river and later gathering exclude one another?
The passages use the river in descriptions of dispersal and gathering. Under a reading that orders the two events, absence during the interval can coexist with a return afterward. -/
theorem scattering (left back : Nat) (before : left < back) :
    ∃ t, left ≤ t ∧ t < back ∧ ¬ back ≤ t :=
  ⟨left, Nat.le_refl _, before, Nat.not_le_of_lt before⟩

/-! 2Ki.23.29 2Ch.35.20 Jer.46.2 Jer.46.6 Jer.46.10 | euphrates josiah jeremiah egypt | Does naming the Euphrates settle whether accounts refer to a single occasion?
Kings and Chronicles describe the days of Josias, while Jeremiah dates his account to a reign that follows. Given distinct reigns, a shared river and a common royal name are insufficient to identify the occasions. -/
theorem place {Event Reign : Type} (period : Event → Reign) (place : Event → Catalog.Entry)
    (a b : Event) (first : place a = Catalog.euphrates) (second : place b = Catalog.euphrates)
    (later : period a ≠ period b) : place a = place b ∧ a ≠ b :=
  ⟨first.trans second.symm, fun eq => later (congrArg period eq)⟩

/-! 2Ki.24.7 1Ma.3.32 | euphrates egypt lysias-regent | Does reversing two named limits change which endpoints are included?
One passage starts at the river of Egypt, the other at the Euphrates. Membership in the pair of endpoints is independent of order. This makes no claim that the regions have identical histories. -/
theorem endpoints (egypt x : Catalog.Entry) :
    (x = egypt ∨ x = Catalog.euphrates) ↔ (x = Catalog.euphrates ∨ x = egypt) :=
  or_comm

/-! Psa.71.8 Psa.79.12 Mic.7.12 Zec.9.10 | euphrates micah-h4318k zechariah-h2148v | What do the sea and river images have in common?
The psalms use the landmarks for rule and for a vine, and the prophets use them for movement and dominion. If both limits occur in distinct descriptions, their presence cannot uniquely determine the subject. -/
theorem extent {Subject : Type} (sea river : Subject → Prop) (rule vine : Subject) (apart : rule ≠ vine)
    (king : sea rule ∧ river rule) (branches : sea vine ∧ river vine) :
    ¬ ∃ x, ∀ y, sea y ∧ river y → y = x := by
  rintro ⟨x, unique⟩
  exact apart ((unique _ king).trans (unique _ branches).symm)

/-! Isa.8.6 Isa.8.7 Jer.2.18 | euphrates assyria isaiah jeremiah | What identifies the overflowing river with a political power?
Isaiah explicitly supplies the king of Assyria as the interpretation of the swelling waters. Jeremiah’s question also links river water and Assyria. Reading the image through that identification transfers the predicate to the named referent. -/
theorem overflow {Power : Type} (represented : Power → Prop) (image assyria : Power)
    (gloss : image = assyria) (figure : represented image) : represented assyria :=
  gloss ▸ figure

/-! Isa.11.15 | euphrates isaiah | Why is the ability to cross an additional claim beyond the number of streams?
Isaiah gives seven streams and describes passage in shoes. The number fixes a count. To infer passage from walking through each stream requires a premise about every crossing in the sequence. -/
theorem streams (cross : Fin 7 → Prop) (route : Prop) (stages : route ↔ ∀ i, cross i) :
    (∃ i, ¬ cross i) → ¬ route := by
  rintro ⟨i, blocked⟩ journey
  exact blocked (stages.mp journey i)

/-! Jer.13.4 Jer.13.5 Jer.13.6 Jer.13.7 Jer.13.9 Jer.13.10 Jer.13.11 | euphrates jeremiah jerusalem | What does retrieving the same girdle establish?
The object hidden near the Euphrates is later recovered and found useless. Assuming it was usable at the start, identity of the object does not imply constancy of its condition. The later verses supply the application to pride. -/
theorem girdle {Object : Type} (usable : Object → Nat → Prop) (belt : Object) (a b : Nat)
    (first : usable belt a) (later : ¬ usable belt b) :
    a ≠ b ∧ ¬ ∀ x t u, usable x t → usable x u :=
  ⟨fun e => later (e ▸ first), fun rule => later (rule belt a b first)⟩

/-! Jer.51.61 Jer.51.63 Jer.51.64 | euphrates jeremiah babylon | Why must the reading precede the symbolic action?
The instruction makes finishing the reading a prerequisite to the action at the river. If the reading itself takes time, the action cannot already have been completed when the reading began. -/
theorem reading (start finish action : Nat) (duration : start < finish) (order : finish ≤ action) :
    start < action :=
  Nat.lt_of_lt_of_le duration order

/-! Rev.9.14 Rev.9.15 Rev.16.12 | euphrates | Does the ordinal “sixth” identify one scene at the Euphrates?
The trumpet and vial sequences each have a sixth position. Model an address as a sequence paired with an ordinal. Equal ordinals cannot identify the addresses when the sequences differ. -/
theorem sixth {Series : Type} (trumpet vial : Series) (different : trumpet ≠ vial) :
    ((trumpet, 6) : Series × Nat) ≠ (vial, 6) :=
  fun same => different (congrArg Prod.fst same)

end Bible.Euphrates
