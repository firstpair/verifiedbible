import Bible.Catalog


namespace Bible.Fleets

/-! Gen.49.13 Jdg.5.17 | zebulun asher dan | Does every coastal reference identify the same tribe?
Jacob associates Zabulon with the route of ships. The song also places Aser by the sea and associates Dan with ships. Two distinct coastal tribes already refute uniqueness. -/
theorem coast {Tribe : Type} (coast : Tribe → Prop) (z a : Tribe)
    (different : z ≠ a) (zabulon : coast z) (aser : coast a) :
    ¬ ∀ x y, coast x → coast y → x = y :=
  fun unique => different (unique z a zabulon aser)

/-! Deu.28.68 | israel egypt | Does being offered for sale after the voyage imply that a sale is completed?
The travelers reach Egypt in the warning and are offered for sale there. A sale would require a buyer at that destination. Use the reported lack of buyers to rule out a completed sale within this scene. -/
theorem sale (destination : Talmud.Person → Catalog.Entry)
    (voyage : destination Catalog.israel = Catalog.egypt)
    (offered sold : Talmud.Person → Catalog.Entry → Prop)
    (buys : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (offer : offered Catalog.israel Catalog.egypt)
    (none : ¬ ∃ p, buys p Catalog.israel Catalog.egypt)
    (required : ∀ site, sold Catalog.israel site → ∃ p, buys p Catalog.israel site) :
    offered Catalog.israel (destination Catalog.israel) ∧ ¬ sold Catalog.israel (destination Catalog.israel) := by
  rw [voyage]
  exact ⟨offer,fun sale => none (required _ sale)⟩

/-! 1Ki.5.9 2Ch.2.16 | hiram solomon joppa jerusalem | Which handover connects the sea journey to Jerusalem?
In Kings the place for taking the floats apart is to be designated. Chronicles names Joppe and gives the onward journey to the recipient. The combined delivery plan needs both legs. -/
theorem timber {Place : Type} (sea road : Place → Place → Prop)
    (lebanon joppe city : Place) (floats : sea lebanon joppe) (haul : road joppe city) :
    ∃ port, sea lebanon port ∧ road port city :=
  ⟨joppe, floats, haul⟩

/-! 1Ki.10.11 | hiram | Was gold the only cargo from Ophir?
The account also lists wood and precious stones. Distinguishing the wood from gold suffices to defeat an exclusive cargo list. -/
theorem cargo {Item : Type} (aboard : Item → Prop) (wood gold : Item)
    (loaded : aboard wood) (distinct : wood ≠ gold) : ¬ ∀ item, aboard item → item = gold :=
  fun only => distinct (only wood loaded)

/-! 1Ki.10.22 2Ch.9.21 | solomon hiram | What does one sailing every three years imply for consecutive departures?
Use an uninterrupted three-year cycle as the idealization of both accounts. Two departures separated by a positive number of cycles are at least three years apart. -/
theorem cycle (start i j : Nat) (later : i < j) : start + 3*i + 3 ≤ start + 3*j := by
  omega

/-! 1Ki.9.28 2Ch.8.18 | solomon hiram | Can the two Ophir totals be the same number of talents?
Kings reports 420 talents and Chronicles reports 450. The difference in the reported figures leaves open questions of units, accounting or distinct trips. -/
theorem ophir (kings chronicles : Nat) (k : kings = 420) (c : chronicles = 450) :
    chronicles - kings = 30 ∧ kings ≠ chronicles := by
  omega

/-! 2Ch.20.35 2Ch.20.36 2Ch.20.37 | jehoshaphat | Did building the fleet secure a voyage to Tharsis?
The alliance led to construction. The prophecy and account of the wreck explain why the project failed even with ships built. -/
theorem venture (built broken depart : Prop) (made : built) (wreck : broken)
    (condition : depart → ¬ broken) : built ∧ ¬ depart :=
  ⟨made, fun trip => condition trip wreck⟩

/-! Job.9.25 Job.9.26 Wis.5.10 | job | Can a ship have passed even if its track is gone?
Job compares his passing days with fast ships. Wisdom describes the wake disappearing. The latter supplies a counterexample to a rule requiring present evidence of every past passage. -/
theorem passing {Trip : Type} (passed trace : Trip → Prop) (ship : Trip)
    (gone : passed ship) (vanished : ¬ trace ship) : ¬ ∀ t, passed t → trace t :=
  fun rule => vanished (rule ship gone)

/-! Psa.47.8 Psa.106.23 Psa.106.25 Psa.106.29 Psa.106.30 |  | Does every storm in the psalms end in shipwreck?
One psalm describes ships broken by the wind. In another, merchants experience the storm and reach the haven. The second episode rules out universal loss if reaching harbor excludes loss on that voyage. -/
theorem wind {Trip : Type} (storm lost harbor : Trip → Prop) (t : Trip)
    (waves : storm t) (safe : harbor t) (exclusive : ∀ x, harbor x → ¬ lost x) :
    ¬ ∀ x, storm x → lost x :=
  fun all => exclusive t safe (all t waves)

/-! Pro.23.34 Pro.23.35 |  | Why is the sleeping pilot a warning against trusting one’s own sensations?
The next verse describes a blow that goes unfelt. The example refutes the inference from feeling nothing to being unharmed. -/
theorem pilot (hurt felt : Prop) (struck : hurt) (numb : ¬ felt) : ¬ (¬ felt → ¬ hurt) :=
  fun inference => inference numb struck

/-! Pro.30.18 Pro.30.19 |  | How does the path of a ship fit the saying about three things and a fourth?
The eagle, serpent and ship fill the first three places. The final example adds one to the list of three. The two counts overlap. -/
theorem fourWays (first last : Nat) (three : first = 3) (fourth : last = first + 1) :
    last = 4 ∧ first + last ≠ last := by
  omega

/-! Wis.14.3 Wis.14.4 Wis.14.5 |  | Does a safe passage imply expert sailing?
The author attributes guidance to providence and allows an unskilled person to cross safely. One such possible crossing rules out a universal requirement of expertise. -/
theorem wood {Crossing : Type} (safe skilled : Crossing → Prop)
    (possible : ∃ c, safe c ∧ ¬ skilled c) : ¬ ∀ c, safe c → skilled c := by
  obtain ⟨c, saved, novice⟩ := possible
  exact fun rule => novice (rule c saved)

/-! Sir.33.2 |  | What follows if someone suffers the figurative wreck described here?
Use the verse’s assurance that wisdom excludes this wreck. Its contrapositive applies within the comparison, without making a judgment about actual sailors. -/
theorem wisdom (wise wreck : Prop) (assurance : wise → ¬ wreck) (loss : wreck) : ¬ wise :=
  fun w => assurance w loss

/-! Sir.43.26 Sir.43.27 |  | How can listeners share the sailors’ wonder?
Sailors tell of the dangers. For an audience that hears the report, the verse predicts wonder. This chain requires the report to reach the audience. -/
theorem witness (tell hear wonder : Prop) (sailors : tell)
    (audience : tell → hear) (response : hear → wonder) : wonder :=
  response (audience sailors)

/-! Isa.2.12 Isa.2.16 Isa.2.17 | isaiah | Are the ships of Tharsis exempt from the day described by Isaiah?
The oracle includes the ships in its list. Treating every listed object as subject to judgment excludes an exemption for them. -/
theorem pride {Item : Type} (listed judged : Item → Prop) (ship : Item)
    (named : listed ship) (scope : ∀ x, listed x → judged x) : ¬ (listed ship ∧ ¬ judged ship) :=
  fun exception => exception.2 (scope ship named)

/-! Isa.23.1 Isa.23.14 Ezk.26.18 | tyre | What connects the ships’ lament with the islands’ distress?
The oracles address different listeners. If losing Tyre cuts off departures, the loss explains both the ships’ lament and the islands’ distress. -/
theorem tyre (fallen departures lament distress : Prop) (loss : fallen)
    (port : fallen → ¬ departures) (ships : fallen → lament)
    (islands : ¬ departures → distress) : lament ∧ distress :=
  ⟨ships loss, islands (port loss)⟩

/-! Isa.23.12 | sidon | Does sailing away guarantee rest elsewhere?
The command to cross is paired with a prediction of no rest there. Conditional on making the journey, arrival would be a counterexample to that guarantee. -/
theorem sidon (arrive rest : Prop) (warning : ¬ rest) : arrive → ¬ (arrive → rest) :=
  fun landing guarantee => warning (guarantee landing)

/-! Isa.30.17 Isa.33.23 |  | Does a mast visible in the distance establish readiness to display a flag?
One image uses an isolated mast as a landmark. The other describes a mast with loose tackle and an inability to raise the flag. Mere presence is insufficient in the second image. -/
theorem mast (mast flag : Prop) (standing : mast) (unable : ¬ flag) : ¬ (mast → flag) :=
  fun enough => unable (enough standing)

/-! Isa.60.9 |  | What travels with the returning children?
The oracle places the children and their silver and gold together. Treating the voyage as the transport of wealth alone would omit its named passengers. -/
theorem returning (children silver gold : Prop) (aboard : children ∧ silver ∧ gold) :
    silver ∧ gold ∧ ¬ (silver ∧ gold ∧ ¬ children) :=
  ⟨aboard.2.1, aboard.2.2, fun only => only.2.2 aboard.1⟩

/-! Ezk.27.9 Ezk.27.25 Ezk.27.26 Ezk.27.27 Ezk.27.28 | tyre | What does the loss of Tyre’s cargo leave out of the lament?
The account names both goods and people in the loss. It also makes the pilots’ cry a cause of distress among the fleets. A goods-only reading misses both the human loss and the response. -/
theorem manifest (goods crew cry distress : Prop) (loss : goods ∧ crew)
    (heard : cry) (response : cry → distress) : ¬ (goods ∧ ¬ crew) ∧ distress :=
  ⟨fun only => only.2 loss.2, response heard⟩

/-! Ezk.30.9 |  | What distinguishes the messengers’ purpose from the prediction?
The voyage has the purpose of shaking confidence. The oracle separately predicts dread. The model needs that prediction to infer the outcome from the event. -/
theorem messengers (day purpose fear : Prop) (mission : purpose)
    (oracle : day → fear) (certain : day) : purpose ∧ fear :=
  ⟨mission, oracle certain⟩

/-! Dan.11.30 Dan.11.40 |  | Must the two references to fleets describe one moment?
The narrative puts the return after the galleys arrive and places a later fleet at the appointed time. Under a strict chronological reading the two events are distinct. -/
theorem twoTimes (galleys retreat later : Nat) (first : galleys < retreat)
    (sequence : retreat < later) : galleys ≠ later := by
  omega

/-! Jon.1.3 Jon.1.4 Jon.1.5 Jon.1.6 | jonah joppa tarshish | Could payment of the fare guarantee Jonah an uneventful voyage?
Jonah pays and boards. The storm puts the ship in danger, which is enough to disprove a guarantee of uneventful travel even though he sleeps through the alarm. -/
theorem fare (paid boarded danger : Prop) (fare : paid) (passage : boarded)
    (alarm : danger) : ¬ (paid ∧ boarded → ¬ danger) :=
  fun guarantee => guarantee ⟨fare, passage⟩ alarm

/-! 1Ma.1.18 1Ma.11.1 | antiochus-illustrious | Does the presence of many ships identify the same king?
Antiochus enters Egypt with ships. In the later report the king of Egypt gathers ships. Given their distinct identities, ship ownership cannot uniquely identify a king. -/
theorem twoReports {King : Type} (fleet : King → Prop) (a b : King) (distinct : a ≠ b)
    (first : fleet a) (second : fleet b) : ¬ ∀ x y, fleet x → fleet y → x = y :=
  fun unique => distinct (unique a b first second)

/-! 1Ma.8.25 1Ma.8.26 1Ma.8.27 1Ma.8.28 | rome | Does observing the ship clause on one side suffice for both halves of the treaty?
The treaty repeats its list of excluded contributions when the roles reverse. In the model a bilateral test fails as soon as either side fails its own test. -/
theorem treaty (first second : Prop) : ¬ (first ∧ second) ↔ (first → ¬ second) :=
  ⟨fun h a b => h ⟨a,b⟩, fun h both => h both.1 both.2⟩

/-! 1Ma.15.3 1Ma.15.14 1Ma.15.37 |  | Does a report of no departure at Dora entail that Tryphon never left?
The earlier account describes the closed city. The later report has Tryphon leaving by ship. Assigning the reports to different moments resolves the apparent conflict. -/
theorem dora {Time : Type} (leaves : Time → Prop) (earlier later : Time)
    (closed : ¬ leaves earlier) (departed : leaves later) : earlier ≠ later ∧ ¬ ∀ t, ¬ leaves t :=
  ⟨fun same => closed (same.symm ▸ departed), fun never => never later departed⟩

/-! 2Ma.4.19 2Ma.4.20 |  | Can an earmarked gift establish what the money actually paid for?
The sender names a sacrifice. The carriers redirect the payment to galleys. Distinct purposes make this a counterexample to equating the two accounts. -/
theorem allocation {Use : Type} (intended spent sacrifice ships : Use)
    (plan : intended = sacrifice) (payment : spent = ships) (distinct : sacrifice ≠ ships) :
    intended ≠ spent :=
  fun same => distinct (plan.symm.trans (same.trans payment))

/-! 2Ma.12.6 2Ma.12.8 2Ma.12.9 | joppa jerusalem | Which harbor does the report of light seen from Jerusalem concern?
The narrative moves from Joppe to Jamnia. Assuming distinct locations, the second report cannot be assigned to the first port on the strength of their similar descriptions. -/
theorem harbors {Port : Type} (joppe jamnia reported : Port)
    (different : joppe ≠ jamnia) (second : reported = jamnia) : reported ≠ joppe :=
  fun first => different (first.symm.trans second)

/-! 2Ma.14.1 | machabeus | Is the date of the news enough to date the fleet’s arrival?
Judas learns after three years of a fleet that has arrived. Arrival no later than the report allows both earlier and same-year arrival in this simplified chronology. -/
theorem news (report : Nat) (elapsed : report = 3) :
    (∃ arrival : Nat, arrival < report) ∧ (∃ arrival : Nat, arrival ≤ report ∧ arrival = report) :=
  ⟨⟨2, by omega⟩, ⟨report, Nat.le_refl _, rfl⟩⟩

end Bible.Fleets
