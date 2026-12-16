
namespace Bible.SeaPassages

/-! Act.13.4 Act.13.13 Act.15.37 Act.15.38 Act.15.39 Act.15.40 | paul barnabas | Does a shared destination imply the same traveling company?
On the first mission Paul and Barnabas go to Cyprus. John leaves the company later. After the dispute Barnabas sails to Cyprus with Mark while Paul chooses Silas. Paul’s different participation distinguishes the Cyprus trips. -/
theorem companies {Trip Place : Type} (destination : Trip → Place) (paul : Trip → Prop)
    (first second : Trip) (cyprus : Place) (outward : destination first = cyprus)
    (again : destination second = cyprus) (together : paul first) (apart : ¬ paul second) :
    first ≠ second ∧ destination first = destination second :=
  ⟨fun e => apart (e ▸ together), outward.trans again.symm⟩

/-! Act.13.2 Act.13.3 Act.14.25 Act.14.26 | paul barnabas antioch | What closes the journey to Antioch?
The return brings the travelers to the community that sent them. The completed work is a second fact in the report. A return alone need not establish completion. -/
theorem commission {Port : Type} (start finish antioch : Port) (work : Prop)
    (sent : start = antioch) (back : finish = antioch) (done : work) : start = finish ∧ work :=
  ⟨sent.trans back.symm, done⟩

/-! Act.16.11 Act.20.15 | paul | How many days separate the first and last dated stops in Acts 20:15?
As on the earlier journey to Neapolis, the next day advances the date by one. Chios to Samos and Samos to Miletus give two intervals across three dates. -/
theorem days (chios samos miletus : Nat) (nextDay : samos = chios+1)
    (following : miletus = samos+1) : miletus - chios = 2 ∧ chios < miletus := by
  omega

/-! Act.18.18 Act.20.3 | paul | Does an earlier voyage toward Syria settle the later itinerary?
Paul once sails toward Syria. On the later occasion he plans to sail but resolves to return through Macedonia. Under the assumption that the immediate alternatives are exclusive, the plan does not establish departure. -/
theorem route (previous plan macedonia sail : Prop) (earlier : previous)
    (intent : plan) (change : macedonia) (exclusive : macedonia → ¬ sail) :
    previous ∧ ¬ (plan → sail) :=
  ⟨earlier, fun inference => exclusive change (inference intent)⟩

/-! Act.20.6 | paul | What duration is reported for the crossing and stay together?
Treat the five travel days and seven days in Troas as consecutive durations without overlap. This gives a sum of durations, leaving inclusive calendar dating open. -/
theorem troas (crossing stay : Nat) (sailed : crossing = 5) (remained : stay = 7) :
    crossing + stay = 12 ∧ crossing < stay := by
  omega

/-! Act.20.38 Act.21.5 Act.21.6 | paul | Does accompanying travelers to a ship mean joining the voyage?
One group escorts Paul to the ship. At the later farewell the companions return home while the party sails. The latter group provides the counterexample. -/
theorem farewell {Person : Type} (escorts sails : Person → Prop) (p : Person)
    (walked : escorts p) (returned : ¬ sails p) : ¬ ∀ x, escorts x → sails x :=
  fun all => returned (all p walked)

/-! Act.27.1 Act.27.2 Act.27.4 Act.27.5 Act.27.6 | paul | Can one journey to Italy use two different ships?
The travelers first board a ship of Adrumetum and later transfer to an Alexandrian ship. Different origins distinguish them under a fixed origin for each vessel. -/
theorem transfer {Vessel Port : Type} (origin : Vessel → Port) (first second : Vessel)
    (a b : Port) (outward : origin first = a) (transfer : origin second = b)
    (distinct : a ≠ b) : first ≠ second :=
  fun same => distinct (outward.symm.trans ((congrArg origin same).trans transfer))

/-! Act.27.7 Act.27.8 Act.27.9 Act.27.10 Act.27.11 Act.27.12 | paul | Did a majority in favor of leaving settle whether departure was safe?
The delay makes sailing dangerous in the narrative. The harbor’s limitations lead a majority to favor moving on. That combination refutes majority support as a guarantee of safety. -/
theorem winter (leave stay : Nat) (safe : Prop) (vote : leave > stay)
    (season : ¬ safe) : ¬ (leave > stay → safe) :=
  fun rule => season (rule vote)

/-! Act.27.13 Act.27.14 Act.27.15 | paul | How does the sequence of winds challenge the travelers’ expectation?
They take the gentle south wind as favorable. The later storm defeats a prediction of favorable conditions throughout the trip. -/
theorem weather {Time : Type} (favorable : Time → Prop) (start later : Time)
    (gentle : favorable start) (storm : ¬ favorable later) :
    start ≠ later ∧ ¬ (favorable start → ∀ t, favorable t) :=
  ⟨fun e => storm (e ▸ gentle), fun forecast => storm (forecast gentle later)⟩

/-! Act.27.16 Act.27.17 Act.27.18 Act.27.19 Act.27.38 | paul | What happens to the load across the successive losses?
After the boat is brought aboard, the account records lightening, loss of tackle and later loss of wheat. Assume positive amounts removed and no intervening additions in this accounting model. -/
theorem weight (start cargo tackle wheat rest : Nat)
    (balance : start = cargo + tackle + wheat + rest) (first : 0 < cargo)
    (next : 0 < tackle) (last : 0 < wheat) :
    rest < start - cargo - tackle ∧ start - cargo - tackle < start - cargo ∧ start - cargo < start := by
  omega

/-! Act.27.22 Act.27.23 Act.27.24 Act.27.31 Act.27.44 | paul | Does the promise to everyone aboard make the sailors’ presence irrelevant?
Paul reports a promise of survival and also states a necessary condition for survival. Given a nonempty company, the two premises together imply the condition. The promise concerns the people even if the ship is lost. -/
theorem promise {Person : Type} (aboard survives : Person → Prop) (crew : Prop)
    (company : ∃ p, aboard p) (promise : ∀ p, aboard p → survives p)
    (warning : ¬ crew → ∀ p, aboard p → ¬ survives p) : crew := by
  obtain ⟨p, present⟩ := company
  exact Classical.byContradiction fun absent => warning absent p present (promise p present)

/-! Act.27.27 Act.27.28 Act.27.29 | paul | What did the soundings establish about the approach to land?
The crew suspects land. Twenty and fifteen fathoms establish a decrease of one quarter relative to the first depth. These two observations alone give no further rate of change. -/
theorem depth (first second : Nat) (one : first = 20) (two : second = 15) :
    second < first ∧ 4 * (first - second) = first := by
  omega

/-! Act.27.29 Act.27.30 Act.27.31 Act.27.32 | paul | Was the reason the sailors gave for lowering the boat their actual purpose?
Acts distinguishes an announced purpose involving anchors from an attempt to leave the ship. The episode is a counterexample to identifying announced and intended purposes in every case. -/
theorem pretext {Purpose : Type} (said intended anchors escape : Purpose)
    (account : said = anchors) (motive : intended = escape) (different : anchors ≠ escape) :
    said ≠ intended :=
  fun e => different (account.symm.trans (e.trans motive))

/-! Act.27.39 Act.27.40 Act.27.41 Act.27.44 | paul | Did spotting a shore guarantee the whole ship would reach it intact?
A creek is visible, yet part of the ship breaks up. The people reach land. Their safety and the integrity of the vessel therefore have different truth values in this episode. -/
theorem shore (visible intact safe : Prop) (creek : visible) (broken : ¬ intact)
    (allLanded : safe) : ¬ (visible → intact) ∧ ¬ (safe ↔ intact) :=
  ⟨fun enough => broken (enough creek), fun same => broken (same.mp allLanded)⟩

/-! Act.28.10 Act.28.11 | paul | Did the honors alone constitute the supplies for departure?
The islanders give both honors and provisions. Under a model of needs covered by their gifts, the supplies leave no unmet need even if honors have no material value. -/
theorem provisions (needed given : Nat) (honored : Prop) (respect : honored)
    (provided : needed ≤ given) : honored ∧ needed - given = 0 :=
  ⟨respect, Nat.sub_eq_zero_of_le provided⟩

/-! 2Co.11.25 | paul | Does the night and day in the deep establish a fourth wreck?
Paul counts three wrecks and separately describes time in the deep. A model assigning the interval to one of three wrecks satisfies both reports without adding a fourth. -/
theorem wrecks (count : Nat) (three : count = 3) :
    (∃ index : Nat, 1 ≤ index ∧ index ≤ count) ∧ ¬ 4 ≤ count :=
  ⟨⟨1, by omega, by omega⟩, by omega⟩

/-! 1Ti.1.19 |  | Does the shipwreck image claim that every person who rejects conscience is lost?
The author speaks of some. A two-person example with different outcomes shows why this existential statement alone cannot establish a universal conditional. -/
theorem conscience (reject wreck : Bool → Prop) (both : ∀ p, reject p)
    (loss : wreck true) (other : ¬ wreck false) :
    (∃ p, reject p ∧ wreck p) ∧ ¬ ∀ p, reject p → wreck p :=
  ⟨⟨true, both true, loss⟩, fun all => other (all false (both false))⟩

/-! Rev.8.9 |  | Does the same fraction imply the same number of lost ships and sea creatures?
Assume exact thirds in two finite populations. Equality of the losses then holds precisely when the two original counts are equal. -/
theorem third (ships creatures lost dead : Nat) (fleet : ships = 3 * lost)
    (life : creatures = 3 * dead) : lost = dead ↔ ships = creatures := by
  omega

/-! Rev.18.17 Rev.18.18 Rev.18.19 |  | Why do shipowners lament the city’s fall?
The vision links their enrichment to the city’s trade. If a particular source of earnings depends on that trade, loss of the trade removes that source for every dependent shipowner. Other sources of wealth remain outside the claim. -/
theorem merchants {Owner : Type} (earns : Owner → Prop) (trade : Prop)
    (depend : ∀ p, earns p → trade) (ruin : ¬ trade) : ∀ p, ¬ earns p :=
  fun p income => ruin (depend p income)

end Bible.SeaPassages
