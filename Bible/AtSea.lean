
namespace Bible.AtSea

/-! Mrk.4.35 Mat.8.26 Mat.8.27 Luk.8.25 | jesus | What prompts the question about who Jesus is?
The journey begins at his invitation. The listeners see both wind and sea obey and ask about his identity. Identifying a unique person would require a further uniqueness premise. -/
theorem question {Person : Type} (wind sea : Person → Prop) (x y : Person)
    (observed : wind x ∧ sea x) (candidate : wind y ∧ sea y)
    (unique : ∀ a b, wind a ∧ sea a → wind b ∧ sea b → a = b) : x = y :=
  unique x y observed candidate

/-! Mat.14.23 Mrk.6.46 Mrk.6.53 Jhn.6.16 Jhn.6.18 | jesus | How do the separate departures fit the shared landing?
The disciples go down to the water while Jesus withdraws to pray. Taking the later shared landing as a separate observation, presence at the end does not imply presence throughout. -/
theorem alone {Time : Type} (together : Time → Prop) (start finish : Time)
    (apart : ¬ together start) (landed : together finish) :
    start ≠ finish ∧ ¬ (together finish → ∀ t, together t) :=
  ⟨fun same => apart (same.symm ▸ landed), fun all => apart (all landed start)⟩

/-! Mat.14.25 Mat.14.26 Mat.14.27 Mat.14.28 Mat.14.29 Jhn.6.20 | jesus peter | Would hearing the command alone settle Peter’s question of identity?
Peter asks for a command if the speaker is Jesus. Even granting the forward implication, inferring identity from the command requires excluding any other speaker who could give it. -/
theorem command {Speaker : Type} (commands : Speaker → Prop) (jesus : Speaker)
    (answer : commands jesus) :
    (∀ s, commands s → s = jesus) ↔ (∀ a b, commands a → commands b → a = b) :=
  ⟨fun test a b x y => (test a x).trans (test b y).symm,
    fun unique s h => unique s jesus h answer⟩

/-! Luk.5.1 Luk.5.4 Luk.5.5 Luk.5.6 | jesus peter | Why does the fruitless night fail to settle the next attempt?
After teaching the crowd Jesus asks Simon to put out again. The unsuccessful night followed by a catch disproves a rule extending failure to every later attempt. -/
theorem again (caught : Nat → Prop) (night next : Nat) (later : night < next)
    (emptyNet : ¬ caught night) (fish : caught next) :
    ¬ ∀ i j, i < j → ¬ caught i → ¬ caught j :=
  fun rule => rule night next later emptyNet fish

/-! Luk.5.8 Luk.5.9 Luk.5.10 | jesus peter | Does Peter’s admission settle his request for Jesus to leave?
Peter gives his sinfulness as a reason for separation. Jesus responds to the astonished fisherman with a future calling. If that calling entails continuing association, Peter’s reason cannot compel permanent separation. -/
theorem call (admission called separate : Prop) (confession : admission)
    (task : called) (association : called → ¬ separate) : ¬ (admission → separate) :=
  fun rule => association task (rule confession)

/-! Jhn.21.4 Jhn.21.5 Jhn.21.6 Jhn.21.7 | jesus peter | How does the report of recognition differ from the earlier sighting?
At first the figure on shore is unknown. After the catch a disciple identifies him to Peter. The two reports require a change in recognition if they concern the same observer. -/
theorem shore {Time : Type} (knows : Time → Prop) (first later : Time)
    (unknown : ¬ knows first) (identified : knows later) : first ≠ later :=
  fun same => unknown (same.symm ▸ identified)

/-! Act.27.1 Act.27.3 | paul sidon | Did custody exclude all contact with friends?
Julius grants Paul leave to visit his friends at Sidon while still responsible for him. This episode defeats an absolute ban inferred from custody alone. -/
theorem sidon (custody permission : Prop) (charge : custody) (leave : permission) :
    ¬ (custody → ¬ permission) :=
  fun ban => ban charge leave

/-! Act.27.20 Act.27.21 Act.27.22 Act.27.25 Act.27.26 | paul | Does Paul’s encouragement depend on denying the earlier loss?
Paul acknowledges harm already suffered. He then expects both survival and arrival on an island. His assurance about the future is compatible with the reported past damage. -/
theorem hope (damage believe survive island : Prop) (past : damage)
    (trust : believe) (content : believe → survive ∧ island) :
    (survive ∧ island) ∧ ¬ (survive → ¬ damage) :=
  ⟨content trust, fun rule => rule (content trust).1 past⟩

/-! Act.27.33 Act.27.34 Act.27.35 Act.27.36 | paul | What changes between Paul’s appeal to eat and the group’s meal?
Paul gives thanks and begins eating. The account reports both renewed courage and eating among the others. It establishes that the appeal was followed by both responses, leaving causal attribution open. -/
theorem meal (appeal firstBite courage meal : Nat) (first : appeal < firstBite)
    (next : firstBite < courage) (also : firstBite < meal) :
    appeal < courage ∧ appeal < meal := by
  omega

/-! Act.27.42 Act.27.43 Act.27.44 | paul | Did the soldiers’ proposal determine the prisoners’ fate?
The centurion overrules the proposal and all reach land. Applying the universal report to the passengers in custody includes them among the survivors. -/
theorem prisoners {Person : Type} (passenger prisoner safe : Person → Prop)
    (aboard : ∀ x, prisoner x → passenger x) (everyone : ∀ x, passenger x → safe x) :
    ∀ p, prisoner p → safe p :=
  fun p held => everyone p (aboard p held)

end Bible.AtSea
