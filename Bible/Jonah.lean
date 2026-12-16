
namespace Bible.Jonah

/-! Jon.1.1 Jon.1.2 Jon.1.3 Jon.3.1 Jon.3.2 Jon.3.3 | jonah nineveh tarshish | What changes between the two commissions?
Both instructions name Nineveh. Jonah first chooses a ship bound for Tharsis and later goes to Nineveh. Measuring compliance by the intended destination distinguishes the responses even when the destination commanded stays fixed. -/
theorem direction {City : Type} (nineveh tharsis first second : City)
    (different : tharsis ≠ nineveh) (flight : first = tharsis) (visit : second = nineveh) :
    first ≠ nineveh ∧ second = nineveh ∧ first ≠ second :=
  ⟨fun e => different (flight.symm.trans e), visit,
    fun e => different (flight.symm.trans (e.trans visit))⟩

/-! Jon.2.1 Jon.2.2 Jon.2.3 Jon.2.4 Jon.2.6 Jon.2.8 | jonah | Does being surrounded by water put Jonah’s prayer beyond hearing?
He describes the depths around him and reports a hearing from there. His own account gives a witness against a universal rule that physical distance prevents a prayer being heard. -/
theorem prayer {Prayer : Type} (inDeep heard : Prayer → Prop) (cry : Prayer)
    (depth : inDeep cry) (answer : heard cry) : ¬ ∀ p, inDeep p → ¬ heard p :=
  fun rule => rule cry depth answer

/-! Jon.2.5 Jon.2.7 Jon.2.8 | jonah | Can present exclusion coexist with hope of seeing the temple again?
Separate being cast out now from the expectation of return. A later sighting would contradict permanent exclusion while leaving the report of present exclusion intact. The later sighting enters here as the content of hope. -/
theorem temple (sees : Nat → Prop) (now : Nat) (excluded : ¬ sees now)
    (hope : ∃ later, now < later ∧ sees later) :
    ¬ sees now ∧ ¬ ∀ t, now ≤ t → ¬ sees t := by
  obtain ⟨t, future, sight⟩ := hope
  exact ⟨excluded, fun forever => forever t (Nat.le_of_lt future) sight⟩

/-! Jon.2.9 Jon.2.10 Jon.2.11 | jonah | Does deliverance on shore establish that Jonah has already paid every vow?
The prayer contrasts empty reliance with promised payment. The next scene reports the fish releasing Jonah. Two possible records can agree about release and the promise yet differ about whether payment has occurred. -/
theorem vows {Record : Type} (released pledged paid : Record → Prop) (a b : Record)
    (first : released a ∧ pledged a ∧ paid a)
    (second : released b ∧ pledged b ∧ ¬ paid b) :
    ¬ (∀ r, released r → pledged r → paid r) ∧ ¬ (∀ r, released r → pledged r → ¬ paid r) :=
  ⟨fun yes => second.2.2 (yes b second.1 second.2.1),
    fun no => no a first.1 first.2.1 first.2.2⟩

/-! Jon.3.3 Jon.3.4 | jonah nineveh | Must the proclamation await a complete traversal of Nineveh?
The account describes a city of three days’ journey, a proclamation after one day’s entry and a warning of forty days. At the stated pace the proclamation begins two travel days short of a full traversal. The warning has its own duration. -/
theorem intervals (traverse entry warning : Nat) (city : traverse = 3)
    (began : entry = 1) (announced : warning = 40) :
    entry < traverse ∧ traverse - entry = 2 ∧ traverse < warning := by
  omega

/-! Jon.3.5 Jon.3.6 Jon.3.7 Jon.3.8 Jon.3.9 Jon.3.10 | nineveh | Which part of the decree is singled out in the report of mercy?
The decree includes fasting, sackcloth and turning from evil. The narrator reports a change of conduct. If outward observance is possible without that change, the outward signs alone cannot establish full compliance. -/
theorem response {City : Type} (fast cloth turn : City → Prop) (n : City)
    (response : fast n ∧ cloth n ∧ turn n)
    (countercase : ∃ c, fast c ∧ cloth c ∧ ¬ turn c) :
    turn n ∧ ¬ ∀ c, fast c → cloth c → turn c := by
  obtain ⟨c, f, s, unchanged⟩ := countercase
  exact ⟨response.2.2, fun infer => unchanged (infer c f s)⟩

/-! Jon.3.4 Jon.3.8 Jon.3.9 Jon.3.10 Jon.4.1 Jon.4.2 | jonah nineveh | How can a threatened destruction and a reprieve fit a conditional reading?
Read the warning as applying if the city persists. With that premise and the reported reprieve, persistence is ruled out. The king’s question leaves the converse open. The model makes no general promise that every city that turns will be spared. -/
theorem warning (persists destroyed : Prop) (warning : persists → destroyed)
    (reprieve : ¬ destroyed) : ¬ persists ∧
    ¬ (∀ p d : Prop, (p → d) → ¬ p → ¬ d) := by
  refine ⟨fun h => reprieve (warning h), ?_⟩
  intro converse
  exact converse False True (fun _ => True.intro) id True.intro

/-! Jon.4.1 Jon.4.2 Jon.4.3 Jon.4.4 Jon.4.9 | jonah | Does the strength of Jonah’s anger establish that it is justified?
The question about justification follows an outburst and is repeated over the ivy. Jonah’s own assertion supplies a judgment. Without a rule connecting intensity to justification, a contrary judgment is logically possible. -/
theorem anger {Judgment : Type} (angry claims justified : Judgment → Prop) (a b : Judgment)
    (sameAnger : angry a ∧ angry b) (sameClaim : claims a ∧ claims b)
    (dispute : justified a ∧ ¬ justified b) :
    (¬ ∀ j, angry j → claims j → justified j) ∧ (¬ ∀ j, angry j → claims j → ¬ justified j) :=
  ⟨fun yes => dispute.2 (yes b sameAnger.2 sameClaim.2),
    fun no => no a sameAnger.1 sameClaim.1 dispute.1⟩

/-! Jon.4.5 Jon.4.6 Jon.4.7 Jon.4.8 | jonah | Why distinguish the booth from the ivy?
Jonah builds a booth and later receives shade from a plant. Withering removes the plant’s shade. It does not imply the disappearance of the booth. The model assumes the booth continues to stand. -/
theorem shade (booth ivy : Nat → Prop) (a b : Nat) (stays : booth a ∧ booth b)
    (growth : ivy a) (withered : ¬ ivy b) :
    a ≠ b ∧ ¬ (∀ t, booth t → ivy t) :=
  ⟨fun same => withered (same ▸ growth), fun always => withered (always b stays.2)⟩

/-! Jon.4.9 Jon.4.10 Jon.4.11 | jonah nineveh | How does Jonah’s concern for the ivy support the final appeal for Nineveh?
Jonah defends concern for a plant he did not grow. The question sets beside it more than 120,000 people and many animals. Use a minimum threshold for justified concern. The value premise ranks the city at least as high as the plant given the people and animals at stake. The population count alone cannot supply that premise. -/
theorem ivy (ivy city threshold residents : Nat) (animals : Prop)
    (grief : threshold ≤ ivy) (many : 120000 < residents) (livestock : animals)
    (comparison : 120000 < residents → animals → ivy ≤ city) :
    threshold ≤ city ∧ ¬ (threshold ≤ ivy ∧ city < threshold) := by
  have priority := comparison many livestock
  omega

/-! Mat.12.39 Mat.12.40 Luk.11.29 Luk.11.30 | jonah jesus | Does an exception in the refusal of signs guarantee that there is a sign?
Restricting every sign to Jonah’s sign gives uniqueness. Luke’s positive comparison supplies existence. Together they make receiving a sign equivalent to receiving the one specified. -/
theorem onlySign {Sign : Type} (given : Sign → Prop) (jonah : Sign)
    (only : ∀ s, given s → s = jonah) (affirmed : given jonah) :
    ∀ s, given s ↔ s = jonah :=
  fun s => ⟨only s, fun e => e.symm ▸ affirmed⟩

/-! Mat.12.41 Luk.11.31 Luk.11.32 | jonah nineveh solomon jesus | How do the queen and the people of Nineveh serve as witnesses?
The queen traveled to hear Solomon. Nineveh responded to Jonah. Each comparison uses the premise that greater opportunity brings at least as great a responsibility to respond. The actions being compared remain distinct. -/
theorem witnesses {Case : Type} (respond greater duty : Case → Prop) (queen city : Case)
    (heard : respond queen) (turned : respond city) (opportunities : greater queen ∧ greater city)
    (principle : ∀ c, respond c → greater c → duty c) : duty queen ∧ duty city :=
  ⟨principle queen heard opportunities.1, principle city turned opportunities.2⟩

end Bible.Jonah
