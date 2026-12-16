namespace Bible.James

/-! Jas.1.1 Jas.1.2 Jas.1.3 Jas.1.4 | james-g2385i | Why can the scattered community welcome trials?
James addresses the twelve tribes together. The model separates testing, the patience it produces, and the further demand that patience finish its work. -/
theorem endurance {Person : Type} (tested patient persevere mature : Person → Prop)
    (trial : ∀ x, tested x → patient x)
    (finish : ∀ x, patient x → persevere x → mature x) :
    ¬ ∃ x, tested x ∧ persevere x ∧ ¬ mature x := by
  rintro ⟨x, t, p, missing⟩
  exact missing (finish x (trial x t) p)

/-! Jas.1.5 Jas.1.6 Jas.1.7 Jas.1.8 | james-g2385i | What does the wave image rule out?
The warning concerns an expectation of receiving. Even if a wavering petitioner has no warrant for that expectation, this does not imply that a gift is impossible. -/
theorem wave (wavers expects : Prop) (warning : wavers → ¬ expects) (w : wavers) :
    ¬ expects ∧ ¬ (∀ gift : Prop, (¬ expects → ¬ gift)) := by
  have no := warning w
  exact ⟨no, fun claim => claim True no trivial⟩

/-! Jas.1.9 Jas.1.10 Jas.1.11 |  | What does the flower show about wealth?
The sequence of heat, withering and loss of beauty supplies an analogy. The final step transferring the result to wealth is stated separately. -/
theorem flower (heat dry faded wealthLasts : Prop) (sun : heat → dry)
    (grass : dry → faded) (comparison : faded → ¬ wealthLasts) :
    wealthLasts → ¬ heat := fun lasts h => comparison (grass (sun h)) lasts

/-! Jas.1.12 Jas.1.13 Jas.1.14 Jas.1.15 Jas.1.16 |  | Does the beginning of temptation already entail its outcome?
Distinguish endurance in a trial from the account of desire. Even with desire and a consequent sin, the rule about completed sin leaves a case in which completion and death are both absent. -/
theorem stages (desire sin : Prop) (conceived : desire) (birth : desire → sin) :
    ∃ completed death : Prop, sin ∧ (sin → completed → death) ∧ ¬ death := by
  exact ⟨False, False, birth conceived, fun _ c => c, id⟩

/-! Jas.1.13 Jas.1.14 Jas.1.17 Jas.1.18 |  | Can the origin of good gifts be used to attribute temptation to God?
Keep the two claims separate. If every good gift comes from above and temptation is excluded from that source, it cannot be classified as one of those gifts. -/
theorem source {Event : Type} (good above temptation : Event → Prop)
    (gifts : ∀ x, good x → above x) (exclude : ∀ x, temptation x → ¬ above x) :
    ∀ x, temptation x → ¬ good x := fun x t g => exclude x t (gifts x g)

/-! Jas.1.19 Jas.1.20 Jas.1.21 |  | Why does James counsel slowness to anger?
If anger cannot produce the justice sought, any means that does produce it must differ from anger. The advice about listening supplies an alternative. -/
theorem anger {Means : Type} (anger : Means) (worksJustice : Means → Prop)
    (fails : ¬ worksJustice anger) : ∀ m, worksJustice m → m ≠ anger := by
  rintro m h rfl
  exact fails h

/-! Jas.1.22 Jas.1.23 Jas.1.24 Jas.1.25 |  | What distinguishes the two people looking into the mirror?
For a hearer, divide the cases by action. The positive case also requires perseverance. Hearing alone cannot rule out self-deception. -/
theorem mirror (hear act persist deceived blessed : Prop) (heard : hear)
    (forget : hear → ¬ act → deceived) (keep : hear → persist → act → blessed)
    (continued : persist) : deceived ∨ blessed := by
  by_cases h : act
  · exact .inr (keep heard continued h)
  · exact .inl (forget heard h)

/-! Jas.1.26 Jas.1.27 |  | Does care for the vulnerable cancel the warning about speech?
A claim to religion together with uncontrolled speech triggers the warning, even when both forms of care named next are present. -/
theorem bridle (claim unbridled vain visits unstained : Prop)
    (warning : claim → unbridled → vain) (professes : claim) (sincere : ¬ vain) :
    visits ∧ unstained → ¬ unbridled := fun _ h => sincere (warning professes h)

inductive Seat where
  | prominent | standing | footstool
  deriving DecidableEq

/-! Jas.2.1 Jas.2.2 Jas.2.3 Jas.2.4 | jesus | Which seating choices expose unequal treatment?
Hold the prominent place offered to the rich visitor fixed. In the three choices described, either alternative offered to the poor visitor assigns a different place. -/
theorem seating (poor : Seat) :
    poor ≠ .prominent ↔ poor = .standing ∨ poor = .footstool := by
  cases poor <;> decide

/-! Jas.2.5 Jas.2.6 Jas.2.7 |  | Can poverty exclude someone from being an heir?
A single poor heir refutes an exclusion based on wealth. This does not generalize the charges against the oppressors to every rich person. -/
theorem poorHeir {Person : Type} (poor heir : Person → Prop)
    (chosen : ∃ p, poor p ∧ heir p) : ¬ ∀ p, poor p → ¬ heir p := by
  obtain ⟨p, low, inherits⟩ := chosen
  exact fun exclude => exclude p low inherits

/-! Jas.2.8 Jas.2.9 Jas.2.10 Jas.2.11 |  | Does one breach mean every command was broken?
Transgressing the law requires a breach somewhere. James’s example supplies one breach and one observance, so guilt under the law can coexist with keeping a particular command. -/
theorem oneBreach {Law : Type} (broken : Law → Prop) (first second : Law)
    (kept : ¬ broken first) (breach : broken second) :
    (∃ c, broken c) ∧ ¬ (∀ c, broken c) ∧ first ≠ second := by
  refine ⟨⟨second, breach⟩, fun all => kept (all first), ?_⟩
  intro h
  exact kept (h ▸ breach)

/-! Jas.2.12 Jas.2.13 |  | What follows from the warning about merciless judgment?
Read the warning as an implication. Escaping such judgment rules out withholding mercy. The converse would require an additional premise. -/
theorem mercy (withheld strict : Prop) (warning : withheld → strict) (spared : ¬ strict) :
    ¬ withheld := fun h => spared (warning h)

structure Help where
  greeting : Bool
  clothing : Bool
  food : Bool

def supplied (h : Help) := h.clothing && h.food

/-! Jas.2.14 Jas.2.15 Jas.2.16 Jas.2.17 |  | Can a greeting supply food and clothing?
A visitor lacks both necessities. Changing only the greeting leaves exactly the same unmet needs, and supplying just one item leaves the other outstanding. -/
theorem greeting (h : Help) :
    supplied {h with greeting := !h.greeting} = supplied h ∧
    (supplied h = false ↔ h.clothing = false ∨ h.food = false) := by
  rcases h with ⟨g,c,f⟩
  cases g <;> cases c <;> cases f <;> decide

/-! Jas.2.18 Jas.2.19 Jas.2.20 |  | Why is the example of the demons a counterexample?
The inference being tested goes from assent to a faith expressed in action. A witness with assent but without the required action defeats that universal inference. -/
theorem assent {Agent : Type} (believes acts : Agent → Prop)
    (witness : ∃ d, believes d ∧ ¬ acts d) :
    ¬ ∀ d, believes d → acts d := by
  obtain ⟨d,h,n⟩ := witness
  exact fun rule => n (rule d h)

/-! Jas.2.21 Jas.2.22 Jas.2.23 Jas.2.24 Gen.15.6 Gen.22.9 | abraham isaac | How does James connect the altar with the earlier statement about belief?
Treat the crediting of belief and the completion of faith through action as distinct claims. Derive both for Abraham from the two episodes under James’s interpretive premises. -/
theorem abraham (believes offers credited perfected : Prop)
    (earlier : believes → credited) (cooperation : believes → offers → perfected)
    (altar : offers) : believes → credited ∧ perfected :=
  fun faith => ⟨earlier faith, cooperation faith altar⟩

/-! Jas.2.25 Jas.2.26 Jos.2.1 Jos.2.15 Jos.2.16 | rahab | What does Rahab’s example add to the analogy?
Receiving the messengers and sending them out by another route provide an instance of works. This rules out the missing-works premise of the analogy without reversing the analogy. -/
theorem rahab (receive redirect works : Prop)
    (instanceOfWork : receive ∧ redirect → works)
    (welcome : receive) (route : redirect) :
    works ∧ ¬ (∀ dead : Prop, (¬ works → dead) → ¬ dead) ∧
    ¬ (∀ dead : Prop, (¬ works → dead) → dead) := by
  have act := instanceOfWork ⟨welcome,route⟩
  exact ⟨act, fun h => h True (fun _ => trivial) trivial, fun h => h False (fun n => n act)⟩

end Bible.James
