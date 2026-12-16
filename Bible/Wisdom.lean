namespace Bible.Wisdom

/-! Job.2.10 | job | Can Job consistently accept the good alone?
Job’s question supplies the symmetry principle. Receiving good is a fact of the story and the duty to accept adversity is the conclusion of that principle. -/
theorem adversity (receives accepts : Prop) (received : receives)
    (symmetry : receives → accepts) : ¬(receives ∧ ¬accepts) :=
  fun h => h.2 (symmetry received)

/-! Psa.93.9 |  | What do the paired questions about the ear and eye presuppose?
Take as a premise that the maker of each faculty possesses that capacity. The argument applies this general premise twice. -/
theorem maker {α : Type} (ear eye : α) (made has : α → Prop)
    (principle : ∀ x, made x → has x) (a : made ear) (b : made eye) :
    has ear ∧ has eye := ⟨principle ear a,principle eye b⟩

/-! Pro.26.20 |  | What can be inferred while the quarrel continues?
Take the proverb as a conditional within its example. Its force as a generalization about human conduct remains an interpretive question. -/
theorem quarrel (gossip continues : Prop) (cessation : ¬gossip → ¬continues)
    (still : continues) : gossip := by
  by_cases h : gossip
  · exact h
  · exact False.elim (cessation h still)

/-! Ecc.4.9 Ecc.4.10 |  | What advantage can a companion supply in a fall?
Assume the companion responds and that in solitude no helper is present. Contrast the two outcomes for the same fall. -/
theorem companion (fall supported aloneSupported : Prop) (falls : fall)
    (pair : fall → supported) (alone : fall → ¬aloneSupported) :
    supported ∧ ¬aloneSupported := ⟨pair falls,alone falls⟩

/-! Sng.8.7 |  | Can either water or flood extinguish love in the poem’s comparison?
Separate the two images. Each is excluded, so their disjunction is excluded as well. -/
theorem waters (quench drown : Prop) (water : ¬quench) (flood : ¬drown) :
    ¬(quench ∨ drown) := fun h => h.elim water flood

/-! Wis.13.3 Wis.13.4 |  | How does the argument pass from beauty to the maker?
Represent the comparison by an ordered scale. Greater beauty is the text’s premise, with admiration represented by a lower bound. -/
theorem beauty (work maker threshold : Nat) (admire : threshold ≤ work)
    (greater : work < maker) : threshold < maker := by omega

/-! Sir.28.2 Sir.28.3 Sir.28.4 |  | What tension does the appeal to forgiveness expose?
Read the question as imposing reciprocity on someone asking for mercy. Persistent resentment conflicts with that requirement. -/
theorem mercy (asks forgives holds : Prop) (reciprocity : asks → forgives)
    (resentment : holds → ¬forgives) (still : holds) : ¬asks :=
  fun request => resentment still (reciprocity request)

/-! Isa.55.10 Isa.55.11 | isaiah | What makes the rain an image of a word accomplishing its purpose?
Use the analogy as a premise transferring fruitfulness to fulfilment. Its theological validity is outside the deduction. -/
theorem rain (soaks growth accomplishes : Prop) (water : soaks)
    (seed : soaks → growth) (comparison : growth → accomplishes) :
    accomplishes := comparison (seed water)

/-! Jer.18.7 Jer.18.8 | jeremiah | Is an announced disaster unconditional?
Within the announced case, repentance averts the outcome. The two conditions cannot coexist with the disaster under that premise. -/
theorem repentance (turn disaster : Prop) (avert : turn → ¬disaster) :
    ¬(turn ∧ disaster) := fun h => avert h.1 h.2

/-! Lam.3.22 Lam.3.23 |  | How does the speaker explain survival?
Preserve the stated direction from continuing compassion to preservation. Survival alone is not used to infer its cause. -/
theorem compassion (fails consumed : Prop) (continues : ¬fails)
    (preserved : ¬fails → ¬consumed) : ¬(fails ∨ consumed) :=
  fun h => h.elim continues (preserved continues)

/-! Bar.3.34 Bar.3.35 | baruch | Does a summoned star remain unanswered in this image?
Quantify over the stars of the passage, all of which answer the call. -/
theorem stars {Star : Type} (called answered : Star → Prop)
    (response : ∀ s, called s → answered s) :
    ¬∃ s, called s ∧ ¬answered s := by
  rintro ⟨s,h,k⟩
  exact k (response s h)

/-! Ezk.18.20 | ezekiel | Does the father’s guilt force guilt upon a son?
The model assigns responsibility by one’s own conduct. Two different fathers therefore leave the same son’s responsibility unchanged. -/
theorem individual (liable : Bool → Bool → Prop)
    (rule : ∀ father son, liable father son ↔ son = true) (son : Bool) :
    liable true son ↔ liable false son := (rule true son).trans (rule false son).symm

/-! Dan.3.17 Dan.3.18 | daniel | Does the companions’ refusal depend on rescue?
Both possible outcomes leave their refusal in place. The Boolean distinguishes the two cases without asserting either outcome. -/
theorem refusal (rescue : Bool) (worship : Bool → Prop)
    (yes : ¬worship true) (no : ¬worship false) : ¬worship rescue := by
  cases rescue
  · exact no
  · exact yes

/-! Hos.6.6 Mat.9.13 | hosea jesus | Does the preference for mercy permit the opposite strict preference?
Represent the ordering used in the quotation numerically. No total rejection of sacrifice follows from this comparison. -/
theorem preference (mercy sacrifice : Nat) (priority : sacrifice < mercy) :
    ¬mercy < sacrifice := by omega

/-! Jol.2.12 Jol.2.13 | joel-h3100t | Can an outward sign suffice for the inward turning?
Assume genuine return requires a change of heart. Torn garments can coexist with an unchanged heart. -/
theorem return_of_heart (garments heart genuine : Prop) (need : genuine → heart)
    (display : garments) (unchanged : ¬heart) : garments ∧ ¬genuine :=
  ⟨display,fun h => unchanged (need h)⟩

/-! Amo.3.3 | amos | Can two walk together without agreement?
Interpret the rhetorical question as a necessary condition and express its contrapositive. -/
theorem together (walk agree : Prop) (condition : walk → agree) :
    ¬agree → ¬walk := fun no walking => no (condition walking)

/-! Oba.1.15 | obadiah-h5662r | What does equal treatment imply for comparisons?
If each return equals its corresponding deed on a common scale, their ordering is preserved. -/
theorem measure (a b aReturn bReturn : Nat)
    (x : aReturn = a) (y : bReturn = b) : aReturn < bReturn ↔ a < b := by omega

/-! Mic.6.8 | micah-h4318k | Can two requirements replace the third?
Treat justice, mercy and humility as individually necessary. The first two cannot compensate for an absent third. -/
theorem three_duties (justice mercy humility : Prop) (missing : ¬humility) :
    ¬(justice ∧ mercy ∧ humility) := fun h => missing h.2.2

/-! Nam.1.7 | nahum-h5151 | Could someone hoping in the Lord be unknown to him?
Assume the universal assurance in the verse. Exclude a counterexample among its subjects. -/
theorem refuge {α : Type} (trust known : α → Prop) (promise : ∀ p, trust p → known p) :
    ¬∃ p, trust p ∧ ¬known p := by
  rintro ⟨p,h,n⟩
  exact n (promise p h)

/-! Hab.2.3 | habakkuk | Does delay past the present exclude arrival at the appointed time?
Choose an appointed day later than today as a witness. -/
theorem delay (today due : Nat) (later : today < due) :
    ∃ arrival, today < arrival ∧ arrival ≤ due := ⟨due,later,Nat.le_refl due⟩

/-! Zep.2.3 | zephaniah-h6846h | Does possible shelter guarantee shelter in every outcome?
The verse speaks of a possibility. A two-outcome model distinguishes possibility from certainty. -/
theorem shelter : ∃ safe : Bool → Prop, (∃ b, safe b) ∧ ¬∀ b, safe b := by
  refine ⟨fun b => b = true, ⟨true,rfl⟩, ?_⟩
  intro h
  exact Bool.false_ne_true (h false)

/-! Hag.1.6 | haggai | Does abundant sowing guarantee abundant harvest?
Use the reported crop as a counterexample to that unrestricted rule. -/
theorem harvest {α : Type} (muchSown muchReaped : α → Prop) (crop : α)
    (sown : muchSown crop) (little : ¬muchReaped crop) :
    ¬∀ c, muchSown c → muchReaped c := fun h => little (h crop sown)

/-! Zec.7.5 Zec.7.6 | zechariah-h2148v | What do the two questions say about intention?
Model the rebuke with an exclusive choice of purpose. The act of fasting is kept separate from its motive. -/
theorem motive (fast forSelf forGod : Prop) (observed : fast)
    (own : forSelf) (exclusive : forSelf → ¬forGod) : ¬(fast → forGod) :=
  fun claim => exclusive own (claim observed)

/-! Mal.1.6 | malachi | Why are two duties of respect invoked?
Fatherhood and mastery supply different duties. Having both roles invokes both applications of the rule. -/
theorem respect (father master honour fear : Prop) (f : father) (m : master)
    (child : father → honour) (servant : master → fear) :
    honour ∧ fear := ⟨child f,servant m⟩

end Bible.Wisdom
