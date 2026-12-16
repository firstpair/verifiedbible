
namespace Bible.RedSea

/-! Exo.10.19 | egypt | How strong is the claim about locusts remaining after the wind?
The text says no locust remained within Egypt’s borders. Given a locust that still exists, presence within those borders would contradict the report. The statement leaves locations elsewhere open. -/
theorem locusts {Creature : Type} (locust egypt : Creature → Prop)
    (none : ¬ ∃ x, locust x ∧ egypt x) : ∀ x, locust x → ¬ egypt x :=
  fun x insect there => none ⟨x, insect, there⟩

/-! Exo.13.17 Exo.13.18 Exo.13.20 | moses pharaoh | Why does a shorter road fail to decide the route?
The narrator cites a risk of turning back. In a choice that first excludes routes carrying this risk, a shorter route can lose to a longer one. The model treats this as a possibility on the nearer road, without predicting a certain return. -/
theorem detour {Road : Type} (length : Road → Nat) (risk eligible : Road → Prop)
    (near desert : Road) (shorter : length near < length desert)
    (concern : risk near) (avoid : ∀ r, eligible r → ¬ risk r) (choice : eligible desert) :
    ¬ eligible near ∧ ∃ a b, length a < length b ∧ ¬ eligible a ∧ eligible b := by
  have rejected := fun h => avoid near h concern
  exact ⟨rejected, near, desert, shorter, rejected, choice⟩

/-! Gen.50.23 Gen.50.24 Exo.13.19 Jos.24.32 | joseph moses | How does an oath connect the departure with the burial?
Joseph asks for his bones to be carried out when the people leave. Moses acts on departure. Joshua records burial at Sichem. Model this as one undertaking whose successive parts may have different agents. -/
theorem oath {Agent : Type} (takes buries : Agent → Prop) (moses people : Agent)
    (departure : takes moses) (arrival : buries people) :
    (∃ a, takes a) ∧ (∃ b, buries b) :=
  ⟨⟨moses, departure⟩, ⟨people, arrival⟩⟩

/-! Exo.13.21 Exo.13.22 |  | How can the two pillars supply continuous guidance?
Suppose each stage is day or night. The two promises of guidance then cover every stage without requiring the same pillar at every hour. -/
theorem pillars {Stage : Type} (day night cloud fire : Stage → Prop)
    (cover : ∀ t, day t ∨ night t) (light : ∀ t, day t → cloud t)
    (dark : ∀ t, night t → fire t) : ∀ t, cloud t ∨ fire t :=
  fun t => (cover t).imp (light t) (dark t)

/-! Exo.14.1 Exo.14.2 Exo.14.3 Exo.14.4 Exo.14.5 Exo.14.6 Exo.14.7 Exo.14.8 Exo.14.9 Exo.14.22 | pharaoh moses | What separates Pharaoh’s interpretation from the narrator’s prediction?
Pharaoh is expected to think the people trapped. The narrative reports pursuit and a later passage through the sea. The reported pursuit can fulfill the prediction even though the belief that there is no exit proves false. -/
theorem prediction (pursued trapped crossed : Prop) (pursuit : pursued) (passage : crossed)
    (noExit : trapped → ¬ crossed) : pursued ∧ ¬ trapped :=
  ⟨pursuit, fun h => noExit h passage⟩

/-! Exo.14.10 Exo.14.11 Exo.14.12 Exo.14.13 Exo.14.14 Exo.14.30 | moses | Which alternative does the complaint in the wilderness leave out?
The people compare continued service with death outside Egypt. Moses promises deliverance. Survival in freedom would fall outside the pair of alternatives offered in the complaint. -/
theorem complaint (service death delivered : Prop) (rescue : delivered)
    (meaning : delivered → ¬ service ∧ ¬ death) : ¬ (service ∨ death) :=
  fun options => options.elim (meaning rescue).1 (meaning rescue).2

/-! Exo.14.13 Exo.14.14 Exo.14.15 Exo.14.16 Exo.14.21 Exo.14.22 | moses | How can the call to stand and watch be followed by an order to advance?
Take the commands as instructions for successive stages. Waiting before the way opens and moving once it opens can both satisfy the instruction appropriate to each stage. -/
theorem movement {Stage : Type} (openWay move : Stage → Prop) (before after : Stage)
    (closed : ¬ openWay before) (dry : openWay after)
    (rule : ∀ t, move t ↔ openWay t) : ¬ move before ∧ move after ∧ before ≠ after :=
  ⟨fun h => closed ((rule before).mp h), (rule after).mpr dry,
    fun same => closed (same.symm ▸ dry)⟩

/-! Exo.14.17 Exo.14.18 Exo.14.23 Exo.14.24 Exo.14.25 | moses | How does the reported speech bear on the earlier prediction of recognition?
The prediction concerns the Egyptians recognizing who acts. Their later speech attributes the change to the Lord. If that attribution counts as recognition, it supplies at least one witness to the prediction. -/
theorem recognition {Speaker : Type} (attributes recognizes : Speaker → Prop)
    (report : ∃ s, attributes s) (criterion : ∀ s, attributes s → recognizes s) :
    ∃ s, recognizes s := by
  obtain ⟨s, words⟩ := report
  exact ⟨s, criterion s words⟩

/-! Exo.14.22 Exo.14.23 Exo.14.26 Exo.14.27 Exo.14.28 Exo.14.29 Heb.11.29 | moses | Does entry into the same sea imply the same outcome?
Hebrews contrasts the two groups in Exodus. Both enter, and only the first crosses safely. The shared route cannot by itself explain the contrast. -/
theorem passage {Group : Type} (entered crossed : Group → Prop) (a b : Group)
    (first : entered a ∧ crossed a) (second : entered b ∧ ¬ crossed b) :
    a ≠ b ∧ ¬ ∀ g h, entered g → entered h → (crossed g ↔ crossed h) :=
  ⟨fun same => second.2 (same ▸ first.2),
    fun uniform => second.2 ((uniform a b first.1 second.1).mp first.2)⟩

/-! Exo.14.30 Exo.14.31 | moses | Does the report of belief identify only one object of trust?
The closing sentence names both the Lord and Moses his servant. A reading limiting the response to one object conflicts with this conjunction. -/
theorem faith {Object : Type} (trusted : Object → Prop) (lord servant : Object)
    (distinct : lord ≠ servant) (people : trusted lord ∧ trusted servant) :
    ¬ ∀ a b, trusted a → trusted b → a = b :=
  fun only => distinct (only lord servant people.1 people.2)

/-! Exo.15.1 Exo.15.2 Exo.15.3 Exo.15.4 Exo.15.5 Exo.15.6 Exo.15.7 Exo.15.8 | moses | What reason does the opening of the song give for singing?
The singers identify their deliverer and recount what happened in the sea. Treating acknowledged deliverance as a reason for praise supplies the step from the narrative to the resolve to sing. -/
theorem praise {Singer : Type} (delivered knows praiseDue : Singer → Prop)
    (people : Singer) (event : delivered people) (acknowledge : knows people)
    (reason : ∀ s, delivered s ∧ knows s → praiseDue s) : praiseDue people :=
  reason people ⟨event, acknowledge⟩

/-! Exo.15.9 Exo.15.10 Exo.15.11 Exo.15.12 |  | What does the contrast between the boast and its sequel establish?
The song quotes a confident prediction before describing the reversal. The contradiction is between the predicted success and the outcome. Reporting the boast does not endorse it. -/
theorem boast (predicted success reversal : Prop) (speech : predicted)
    (outcome : reversal) (conflict : reversal → ¬ success) :
    predicted ∧ ¬ (predicted → success) :=
  ⟨speech, fun reliable => conflict outcome (reliable speech)⟩

/-! Exo.15.13 Exo.15.14 Exo.15.15 Exo.15.16 Exo.15.17 Exo.15.18 |  | Does the song’s request for protection imply that the journey is already complete?
The song recalls deliverance and anticipates arrival. Under a reading with an intervening journey, a time can fall after rescue but before arrival. This distinguishes what has happened from what is still sought. -/
theorem future (rescue now arrival : Nat) (past : rescue ≤ now) (ahead : now < arrival) :
    rescue < arrival ∧ ¬ (rescue ≤ now → arrival ≤ now) := by
  omega

/-! Exo.23.31 Deu.1.1 | moses | Does a location described relative to a boundary establish a crossing?
Exodus names the Red Sea as a boundary. Deuteronomy locates an address opposite the sea. A person may remain at the same point opposite a boundary throughout an interval, which supplies no change of side. -/
theorem boundaries (side : Nat → Bool) (fixed : ∀ t, side t = side 0) :
    ¬ ∃ a b, side a ≠ side b := by
  rintro ⟨a, b, different⟩
  exact different ((fixed a).trans (fixed b).symm)

/-! Num.14.25 Num.21.4 Deu.1.40 Deu.2.1 | moses | Why distinguish the road to the sea from the final destination?
The instruction names the road. The account of the journey describes going around Mount Seir. Two routes can share the same first leg and diverge later, so the first leg alone cannot determine an endpoint. -/
theorem road {Place : Type} (road a b : Place) (distinct : a ≠ b) :
    ¬ ∃ predict : Place → Place, predict road = a ∧ predict road = b := by
  rintro ⟨predict, one, two⟩
  exact distinct (one.symm.trans two)

/-! Num.21.14 Jos.4.23 Jos.4.24 Jos.4.25 | jordan joshua | How is one crossing used to explain another?
Numbers compares a later event to the Red Sea. Joshua explicitly identifies the shared feature of the Red Sea and Jordan crossings as dry passage. The comparison transfers a feature without equating the places. -/
theorem analogy {Place : Type} (dry : Place → Prop) (sea jordan : Place)
    (first : dry sea) (comparison : dry sea → dry jordan) (different : sea ≠ jordan) :
    dry sea ∧ dry jordan ∧ ¬ ∀ x y, dry x → dry y → x = y :=
  ⟨first, comparison first, fun same => different (same sea jordan first (comparison first))⟩

/-! Exo.15.22 Num.33.8 Num.33.9 Num.33.10 Num.33.11 Jdg.11.16 | moses | Does the later encampment beside the Red Sea refer to the original crossing?
Numbers puts Mara and Elim between departure through the sea and a later camp near it. The shorter itinerary in Judges omits intermediate stops. Count elapsed days to Mara and give every later leg at least one day. Under this convention the sea references are at least five days apart. -/
theorem itinerary (crossing mara elim shore desert : Nat) (travel : mara = crossing + 3)
    (palms : mara < elim) (back : elim < shore) (onward : shore < desert) :
    crossing ≠ shore ∧ crossing + 5 ≤ shore ∧ shore < desert := by
  omega

/-! Jos.2.10 Jos.2.11 Jos.24.6 Jos.24.7 | rahab joshua | Can a later hearer respond without witnessing the crossing?
Joshua recounts the departure. Rahab says her community heard about the drying of the sea and was afraid. The inference proceeds from receiving the report to a response and requires no eyewitness premise. -/
theorem witnesses {Person : Type} (hears fears : Person → Prop) (community : Person → Prop)
    (news : ∀ p, community p → hears p) (response : ∀ p, community p → hears p → fears p) :
    ∀ p, community p → fears p :=
  fun p member => response p member (news p member)

/-! Deu.11.4 Neh.9.9 Neh.9.10 Neh.9.11 Psa.105.7 Psa.105.9 Psa.105.22 |  | Does remembering a rescue imply that the rescued people had always trusted?
The retrospective accounts recall rescue. Psalm 105 also recalls resistance by the sea. Together they exclude a requirement of uninterrupted prior trust for every rescue. -/
theorem memory {Group : Type} (rescued resisted : Group → Prop) (g : Group)
    (deliverance : rescued g) (complaint : resisted g) : ¬ ∀ x, rescued x → ¬ resisted x :=
  fun rule => rule g deliverance complaint

/-! Psa.135.13 Psa.135.14 Psa.135.15 |  | Does the refrain apply only to the division of the sea?
The same affirmation accompanies the division, passage and reversal. Reading all three as instances defeats a restriction to the first event. -/
theorem refrain {Event : Type} (refrain : Event → Prop) (split crossing reversal : Event)
    (different : crossing ≠ split) (song : refrain split ∧ refrain crossing ∧ refrain reversal) :
    refrain reversal ∧ ¬ ∀ e, refrain e → e = split :=
  ⟨song.2.2, fun only => different (only crossing song.2.1)⟩

/-! Jdt.5.14 Act.7.36 | moses | Does reaching the far shore mark the last event in the narrative?
Achior continues the account into the desert. Stephen also names a period there after the sea. An event later in the desert provides a counterexample to treating the crossing as the endpoint. -/
theorem desert (sea desert : Nat) (later : sea < desert) (event : Nat → Prop)
    (reported : event desert) : ¬ ∀ t, event t → t ≤ sea :=
  fun last => Nat.not_le_of_lt later (last desert reported)

/-! Jer.49.21 |  | Does hearing the cry at the sea locate its source there?
The verse locates the sound’s reach. A sound heard at two distinct places illustrates why hearing cannot generally identify a unique origin. -/
theorem echo {Place : Type} (heard : Place → Prop) (source sea inland : Place)
    (far : heard sea) (nearby : heard inland) (different : sea ≠ inland) :
    ¬ ∀ p, heard p → p = source :=
  fun locate => different ((locate sea far).trans (locate inland nearby).symm)

/-! 1Ma.4.9 1Ma.4.10 | machabeus | What does recalling the ancestors’ rescue establish for the speaker?
Judas invokes the rescue as a reason to pray and then predicts a response. Deriving that prediction also needs his expressed confidence that the covenant will be remembered. -/
theorem remember (precedent appeal covenant answer : Prop)
    (memory : precedent) (reason : precedent → appeal)
    (confidence : covenant) (expectation : appeal → covenant → answer) :
    appeal ∧ answer :=
  ⟨reason memory, expectation (reason memory) confidence⟩

/-! Wis.10.18 Wis.10.19 Wis.10.20 Wis.10.21 |  | How can the song include people previously unable to speak?
Wisdom is credited with giving speech. An earlier inability and a later ability can coexist in the report because they refer to different moments. -/
theorem voices {Moment : Type} (speaks : Moment → Prop) (before after : Moment)
    (silent : ¬ speaks before) (song : speaks after) :
    before ≠ after ∧ ¬ (¬ speaks before → ¬ speaks after) :=
  ⟨fun same => silent (same.symm ▸ song), fun fixed => fixed silent song⟩

/-! Wis.19.5 Wis.19.6 Wis.19.7 Wis.19.8 Wis.19.9 |  | Which change makes passage on foot possible in the account?
Wisdom describes dry ground where water had been and the nation passing through. The route can be the same even though its condition has changed. A permanent-water premise conflicts with the dry interval. -/
theorem dryLand {Time : Type} (water dry : Time → Prop) (first crossing : Time)
    (before : water first) (path : dry crossing) (exclusive : ∀ t, dry t → ¬ water t) :
    first ≠ crossing ∧ ¬ ∀ t, water t :=
  ⟨fun same => exclusive crossing path (same ▸ before), fun all => exclusive crossing path (all crossing)⟩

/-! 1Co.10.1 1Co.10.2 1Co.10.5 | paul moses | Does the repeated “all” in the crossing establish universal approval later?
Paul includes everyone in the crossing and baptism. Verse five then reports disapproval of many. Even one such person disproves the proposed implication from participation to approval. -/
theorem all {Person : Type} (crossed baptized approved : Person → Prop)
    (all : ∀ p, crossed p ∧ baptized p) (loss : ∃ p, ¬ approved p) :
    ¬ ∀ p, crossed p → baptized p → approved p := by
  obtain ⟨p, rejected⟩ := loss
  exact fun enough => rejected (enough p (all p).1 (all p).2)

end Bible.RedSea
