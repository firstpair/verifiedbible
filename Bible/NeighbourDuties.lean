namespace Bible.NeighbourDuties

/-! Deu.22.1 Deu.22.2 Deu.22.3 |  | When does the finder keep the item temporarily?
The text gives two reasons to bring the property home. Its owner may be far away or unknown. In the two-branch model immediate return is possible exactly when the owner is both known and nearby. -/
theorem custody (known nearby : Bool) :
    (known = false ∨ nearby = false) ↔ ¬ (known = true ∧ nearby = true) := by
  cases known <;> cases nearby <;> decide

/-! Deu.22.1 Deu.22.2 Deu.22.3 |  | Does the list of animals and clothing exhaust the duty?
The final phrase extends the instruction to every lost possession of a neighbour. If even one lost item falls outside the named examples, a rule confined to the list misses a case. -/
theorem general (Item : Type) (lost named : Item → Prop) :
    ¬ (∀ x, lost x → named x) ↔ ∃ x, lost x ∧ ¬named x := by
  simp

/-! Deu.22.1 Deu.22.4 Exo.23.4 Exo.23.5 |  | Can personal hostility cancel both duties?
Exodus names an enemy’s straying animal and an animal belonging to someone who hates the passerby. Suppose both the duty to return and the duty to assist hold in those cases. A rule exempting every enemy would contradict either example. -/
theorem enemy (enemy stray fallen restore help : Prop) (e : enemy)
    (returns : enemy → stray → restore) (assists : enemy → fallen → help)
    (encounter : stray ∨ fallen) : ¬ (¬restore ∧ ¬help) := by
  intro exemptions
  exact encounter.elim (fun h => exemptions.1 (returns e h))
    (fun h => exemptions.2 (assists e h))

/-! Deu.22.5 Deu.22.11 Deu.22.12 |  | Does a garment’s composition answer every question about it?
The chapter separately addresses the use of apparel, the materials woven together and the fringes. Treat the three tests as distinct. If two garments agree on material but differ in their combined assessment, at least one of the other tests must differ. -/
theorem garment (useA useB cloth fringeA fringeB : Prop)
    (diff : ¬ ((useA ∧ cloth ∧ fringeA) ↔ (useB ∧ cloth ∧ fringeB))) :
    ¬ (useA ↔ useB) ∨ ¬ (fringeA ↔ fringeB) := by
  grind

/-! Deu.22.6 Deu.22.7 |  | What changes when a nest contains eggs instead of young birds?
For a chance encounter with the mother sitting on the nest, either eggs or young birds are mentioned. Holding the mother’s presence fixed, replacing one by the other leaves the instruction unchanged. -/
theorem nestContents (sitting eggs young : Bool) :
    (sitting = true ∧ (eggs = true ∨ young = true)) ↔
    ((sitting = true ∧ young = true) ∨ (sitting = true ∧ eggs = true)) := by
  cases sitting <;> cases eggs <;> cases young <;> decide

/-! Deu.22.8 |  | Does the roof duty wait for an injury?
The building of the house supplies the occasion for the command. The possibility of a fall explains the rule. Under that reading an obligation triggered only by a past injury misses an uninjured household building a new house. -/
theorem roof (building injury duty : Prop) (newHouse : building)
    (rule : building → duty) (noAccident : ¬injury) : ¬ (duty → injury) := by
  exact fun waits => noAccident (waits (rule newHouse))

/-! Deu.22.9 Deu.22.10 Deu.22.11 |  | What common form joins the three mixture clauses?
The vineyard, plough and garment name three distinct combinations. In the plough case the ox and donkey form the specified pair together. Excluding the pair does not logically exclude either animal alone. -/
theorem plough (ox donkey : Bool) :
    ¬ (ox = true ∧ donkey = true) ↔ (ox = false ∨ donkey = false) := by
  cases ox <;> cases donkey <;> decide

/-! Deu.22.13 Deu.22.14 Deu.22.15 Deu.22.16 Deu.22.17 Deu.22.18 Deu.22.19 Deu.22.20 Deu.22.21 |  | Why distinguish an accusation from the outcome of the hearing?
The accusation is present before the parents address the elders. The text then separates a discredited allegation from the case in which it is established. If an accusation can be discredited, its existence alone cannot establish it. -/
theorem accusation (Case : Type) (accused discredited established : Case → Prop)
    (hearing : ∃ c, accused c ∧ discredited c) (exclusive : ∀ c, discredited c → ¬established c) :
    ¬ ∀ c, accused c → established c := by
  obtain ⟨c,a,d⟩ := hearing
  exact fun automatic => exclusive c d (automatic c a)

/-! Deu.22.19 Deu.22.28 Deu.22.29 |  | How do the two amounts in the chapter compare?
The historical text names one hundred shekels in the defamation passage and fifty in the later case. Both passages also restrict dismissal. The arithmetic compares the named sums alone and makes no judgment about the relative harm. -/
theorem amounts (first second : Nat) (a : first = 100) (b : second = 50) :
    first = 2 * second ∧ first - second = second := by
  omega

/-! Deu.22.22 Deu.22.23 Deu.22.24 Deu.22.25 Deu.22.26 Deu.22.27 |  | Why can the joint judgment of an earlier case not be transferred to the victim in the field?
The field passage explicitly absolves the victim and compares the assault to an attack on another person. A proposed inference assigning guilt to both contradicts that explicit exclusion. The proof draws no inference about consent from place or silence. -/
theorem victim (manGuilty victimGuilty : Prop) (cleared : ¬ victimGuilty) :
    ¬ (manGuilty ∧ victimGuilty) := by
  exact fun joint => cleared joint.2

/-! Deu.22.25 Deu.22.26 Deu.22.27 |  | Can the absence of help show that nobody cried out?
Verse 27 supplies a counterexample. The victim cried out and nobody was there to help. The inference from lack of rescue to lack of a cry therefore fails even within this passage. -/
theorem unheard (cried helped : Prop) (cry : cried) (alone : ¬helped) :
    ¬ (¬helped → ¬cried) := by
  exact fun infer => infer alone cry

/-! Deu.22.30 Deu.23.1 Deu.23.2 |  | Which verses follow the chapter break in the five editions?
The final English verse moves to the start of chapter 23 in Italian and Hebrew. The next two verses therefore move forward by one position within that chapter. Shifting both addresses preserves their distance and their order. -/
theorem numbering (a b : Nat) (before : a < b) :
    a + 1 < b + 1 ∧ (b + 1) - (a + 1) = b - a := by
  omega

end Bible.NeighbourDuties
