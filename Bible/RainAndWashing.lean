import Bible.RedSea

namespace Bible.RainAndWashing

/-! Rom.12.20 | paul | Does the instruction about thirst depend on friendship?
The rule explicitly covers an enemy. For a thirsty enemy the proposed restriction to friends fails, assuming those categories are disjoint. -/
theorem drink (enemy thirsty friend offer : Prop) (e : enemy) (t : thirsty)
    (apart : enemy → ¬ friend) (duty : enemy ∧ thirsty → offer) :
    offer ∧ ¬ (offer → friend) := by
  have give := duty ⟨e,t⟩
  exact ⟨give, fun h => apart e (h give)⟩

/-! 1Co.4.11 2Co.11.25 2Co.11.26 2Co.11.27 | paul | Does repeated mention of hunger and thirst count distinct occasions?
Both letters describe deprivation. The reports alone allow an overlapping episode or two different ones. The explicit count of shipwrecks supplies no count for thirst. -/
theorem reports : ∃ thirsty : Bool → Prop,
    (∃ a b, thirsty a ∧ thirsty b ∧ a = b) ∧
    (∃ a b, thirsty a ∧ thirsty b ∧ a ≠ b) :=
  ⟨fun _ => True, ⟨true, true, trivial, trivial, rfl⟩, ⟨true, false, trivial, trivial, by decide⟩⟩

/-! 1Co.6.11 | paul jesus | Does the description of the past apply to everyone addressed as washed?
Some and all have different scopes. Two hearers can share the washing and differ in the earlier description. -/
theorem washed : ∃ prior washed : Bool → Prop,
    (∃ x, prior x) ∧ (∀ x, washed x) ∧ ¬ ∀ x, washed x → prior x :=
  ⟨fun x => x = true, fun _ => True, ⟨true,rfl⟩, fun _ => trivial,
    fun h => Bool.noConfusion (h false trivial)⟩

/-! 1Co.10.1 1Co.10.2 1Co.10.3 1Co.10.4 1Co.10.5 | moses paul jesus | Does adding the common meal and drink change the conclusion at the sea?
Reuse the crossing argument. Since everyone also shares the food and drink in the account, those two extra conditions cannot exclude the counterexample. -/
theorem rock {P : Type} (crossed baptized ate drank approved : P → Prop)
    (passage : ∀ x, crossed x ∧ baptized x) (meal : ∀ x, ate x ∧ drank x)
    (loss : ∃ x, ¬ approved x) :
    ¬ ∀ x, crossed x → baptized x → ate x → drank x → approved x := by
  intro enough
  apply RedSea.all crossed baptized approved passage loss
  exact fun x c b => enough x c b (meal x).1 (meal x).2

/-! 1Ti.5.9 1Ti.5.10 | timothy paul | Does the mention of washing feet replace the age requirement?
The list places service alongside a separate minimum age of sixty. Given that minimum, even an example of service cannot by itself establish eligibility below sixty. -/
theorem feet (age : Nat) (washed chosen : Prop) (limit : chosen → 60 ≤ age)
    (service : washed) (young : age < 60) : ¬ (washed → chosen) :=
  fun h => (Nat.not_le_of_lt young) (limit (h service))

/-! Tit.3.5 Tit.3.6 Tit.3.7 | titus jesus | What is the stated end of renewal?
Read the steps from mercy through renewal and justification to the hope of inheritance as an argument about the recipients. Make the middle link explicit. -/
theorem renewal (mercy renewed justified hope : Prop)
    (laver : mercy → renewed) (grace : mercy → renewed → justified)
    (inheritance : justified → hope) : mercy → renewed ∧ hope :=
  fun m => ⟨laver m, inheritance (grace m (laver m))⟩

/-! Heb.6.7 Heb.6.8 |  | What distinguishes the two plots after the rain?
Read the comparison as two plots receiving rain. If one yields a useful crop and the other thorns, their different assessments rule out rain alone as a sufficient condition for blessing. -/
theorem plots {Field : Type} (rain crop thorns blessed : Field → Prop) (a b : Field)
    (first : rain a ∧ crop a) (second : rain b ∧ thorns b)
    (fruit : ∀ x, rain x → crop x → blessed x) (briers : ∀ x, thorns x → ¬ blessed x) :
    blessed a ∧ a ≠ b ∧ ¬ ∀ x, rain x → blessed x := by
  have good := fruit a first.1 first.2
  have bad := briers b second.2
  exact ⟨good, fun eq => bad (eq ▸ good), fun h => bad (h b second.1)⟩

/-! Heb.9.9 Heb.9.10 Heb.10.22 | jesus | Why distinguish outward observance from conscience?
Assuming a participant who performs the outward washing without a perfected conscience, a universal rule inferring inward perfection from the rite has a counterexample. -/
theorem conscience {P : Type} (washed perfected : P → Prop)
    (limit : ∃ p, washed p ∧ ¬ perfected p) : ¬ ∀ p, washed p → perfected p := by
  obtain ⟨p, rite, lack⟩ := limit
  exact fun h => lack (h p rite)

/-! 2Pe.2.22 | peter | What inference does the proverb about the sow challenge?
In the proverb a washing occurs and the animal later returns to the mire. This rules out the claim that every washing prevents every subsequent return. -/
theorem mire (washed returned : Nat → Prop) (a b : Nat) (order : a < b)
    (clean : washed a) (mud : returned b) :
    ¬ ∀ i j, washed i → i < j → ¬ returned j := fun h => h a b clean order mud

end Bible.RainAndWashing
