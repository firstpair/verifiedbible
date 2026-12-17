namespace Bible.Consecration

/-! Lev.8.25 Lev.8.26 Lev.8.27 Lev.8.28 Lev.8.29 |  | Did Moses keep everything that was lifted up?
The wafer passes through the priests’ hands to the altar. Moses receives the breast as his portion. If what is burned cannot be retained, the wafer alone disproves a rule assigning every elevated item to Moses. -/
theorem wafer {Item : Type} (lifted altar kept : Item → Prop) (bread : Item)
    (raised : lifted bread) (burned : altar bread)
    (exclusive : ∀ x, altar x → ¬ kept x) : ¬ ∀ x, lifted x → kept x :=
  fun all => exclusive bread burned (all bread raised)

/-! Lev.8.31 Lev.8.32 |  | What happens to the part of the meal that nobody eats?
Take a portion set out for the meal. If it was neither eaten nor consumed by fire, the instruction about leftovers went unfulfilled. -/
theorem leftover (eaten burned : Prop) (rule : ¬ eaten → burned)
    (intact : ¬ burned) : eaten := by
  exact Classical.byContradiction fun left =>
    intact (rule left)

/-! Lev.8.33 Lev.8.34 Lev.8.35 Lev.9.1 |  | Could the eighth-day summons fall within the seven days of confinement?
Count the first day as day one. Any day in the seven-day interval precedes the summons, including the last day of the vigil. -/
theorem vigil (day : Nat) (withinVigil : 1 ≤ day ∧ day ≤ 7) : day < 8 := by
  omega

/-! Lev.9.4 Lev.9.5 Lev.9.6 Lev.9.7 Lev.9.23 Lev.9.24 |  | Does bringing everything to the door finish the command?
The supplies arrive before Aaron approaches the altar. If fulfillment requires both delivery and service, delivery alone leaves the service outstanding. Moses attaches the promise to doing what was commanded. -/
theorem service (delivery service glory : Prop) (brought : delivery)
    (promise : delivery ∧ service → glory) :
    (delivery ∧ service ↔ service) ∧ (service → glory) :=
  ⟨⟨And.right, fun done => ⟨brought, done⟩⟩, fun done => promise ⟨brought, done⟩⟩

/-! Lev.9.24 Lev.10.1 Lev.10.2 |  | Can the appearance of fire alone establish approval?
Fire comes out in both episodes. The second follows an offering the brothers had no command to make. That episode defeats any inference from fire alone to authorization. -/
theorem strangeFire {Event : Type} (fire authorized : Event → Prop)
    (second : Event) (seen : fire second) (uncommanded : ¬ authorized second) :
    ¬ ∀ e, fire e → authorized e :=
  fun test => uncommanded (test second seen)

/-! Lev.10.6 Lev.10.7 |  | What does obedience require of the anointed mourners?
The oil on them is the reason Moses gives for the restriction. Their compliance rules out departure. The warning gives a consequence of leaving but does not promise immunity to anyone who stays. -/
theorem remain (anointed obey leave die : Prop) (oil : anointed) (compliance : obey)
    (charge : anointed → obey → ¬ leave) (warning : anointed → leave → die) :
    ¬ leave ∧ (¬ die → ¬ leave) :=
  ⟨charge oil compliance, fun alive exit => alive (warning oil exit)⟩

/-! Lev.10.14 Lev.10.15 |  | Do all the elevated portions belong to the family?
The shoulder and breast are assigned to the household. The fat goes to the altar. The shared act of elevation cannot determine who receives a portion. -/
theorem portions {Item : Type} (raised household : Item → Prop) (shoulder fat : Item)
    (s : raised shoulder ∧ household shoulder) (f : raised fat ∧ ¬ household fat) :
    shoulder ≠ fat ∧ ¬ (∀ x, raised x → household x) := by
  constructor
  · intro same
    subst shoulder
    exact f.2 s.2
  · exact fun rule => f.2 (rule fat f.1)

/-! Lev.11.3 Lev.11.4 Lev.11.7 Lev.11.8 |  | Why do the camel and swine fail different parts of the test?
The camel lacks the divided hoof and the swine lacks rumination. Each counterexample rules out a different shortcut to the two-part test. -/
theorem beasts {Animal : Type} (split chews : Animal → Prop) (camel pig : Animal)
    (c : chews camel ∧ ¬ split camel) (p : split pig ∧ ¬ chews pig) :
    (¬ ∀ x, chews x → split x) ∧ (¬ ∀ x, split x → chews x) :=
  ⟨fun rule => c.2 (rule camel c.1), fun rule => p.2 (rule pig p.1)⟩

/-! Lev.11.9 Lev.11.10 Lev.11.11 Lev.11.12 |  | What would disqualify a creature of river or sea?
The same two features matter in either habitat. Failure of the combined test means that at least one feature is absent. Missing both is unnecessary. -/
theorem waters (fins scales : Prop) : ¬ (fins ∧ scales) ↔ ¬ fins ∨ ¬ scales := by
  constructor
  · intro fail
    by_cases f : fins
    · exact Or.inr (fun s => fail ⟨f,s⟩)
    · exact Or.inl f
  · rintro (missing | missing) both
    · exact missing both.1
    · exact missing both.2

/-! Lev.11.32 Lev.11.33 Lev.11.34 Lev.11.35 Lev.11.36 |  | Does every contact call for destruction?
Compare an oven that must be destroyed with a cistern whose water remains clean. Even when a person touching the carcass becomes unclean, that person’s status cannot be transferred to the water. -/
theorem cistern (ovenContact breakOven touch personUnclean waterUnclean : Prop)
    (oven : ovenContact) (destroy : ovenContact → breakOven)
    (contact : touch) (person : touch → personUnclean) (spring : ¬ waterUnclean) :
    breakOven ∧ ¬ (personUnclean → waterUnclean) :=
  ⟨destroy oven, fun transfer => spring (transfer (person contact))⟩

/-! Lev.11.37 Lev.11.38 |  | Why does the order of wetting and contact matter for seed?
Hold contact with the carcass fixed. In the two cases described, seed remains clean if dry and becomes unclean if water has already been poured on it. -/
theorem seed (wetBefore unclean : Prop) (dry : ¬ wetBefore → ¬ unclean)
    (wet : wetBefore → unclean) : unclean ↔ wetBefore := by
  constructor
  · intro affected
    exact Classical.byContradiction fun noWater =>
      dry noWater affected
  · exact wet

/-! Lev.11.43 Lev.11.44 Lev.11.45 |  | How does the memory of Egypt enter the instruction about creeping things?
The speaker identifies himself as the God who brought Israel out. His holiness grounds a call to holiness, which here includes avoiding defilement. The conclusion concerns an obligation, leaving actual compliance open. -/
theorem holiness (redeemer holy called avoid : Prop) (egypt : redeemer)
    (divine : holy) (appeal : redeemer → holy → called)
    (application : called → avoid) : called ∧ avoid :=
  ⟨appeal egypt divine, application (appeal egypt divine)⟩

end Bible.Consecration
