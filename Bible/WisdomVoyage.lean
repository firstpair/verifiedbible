import Bible.ArkAndShore

namespace Bible.WisdomVoyage

/-! Wis.2.3 Wis.5.9 Wis.5.10 Wis.5.11 |  | Is a vanished trace evidence that nothing passed?
The speakers compare life with a dispersing cloud. Later a ship and bird leave no visible trail. A crossing followed by disappearance is a counterexample to identifying a missing trail with an absent traveler. -/
theorem trail (passed trace : Prop) (voyage : passed) (gone : ¬ trace) :
    ¬ (¬ trace → ¬ passed) := fun infer => infer gone voyage

/-! Wis.4.3 Wis.4.4 |  | Does temporary flourishing establish a firm root?
In the image of shoots shaken by wind the author allows a branch to flourish for a time without taking firm root. That concession is enough to defeat a proposed inference from visible growth to stability. -/
theorem shoots (branch root : Prop) (growth : branch) (shallow : ¬ root) :
    ¬ (branch → root) := fun infer => shallow (infer growth)

/-! Wis.5.15 Wis.5.23 Wis.5.24 |  | Does the repeated wind image give the two comparisons the same subject?
The first wind disperses dust in an image of hope. The later storm accompanies hail, sea and rivers in a description of judgment. Breaking the text into its lists leaves wind as their common term. -/
theorem storm :
    let first := ["dust","wind","froth","storm"]
    let later := ["hail","sea","rivers","wind","whirlwind"]
    first.filter (fun t => later.contains t) = ["wind"] := by decide

/-! Wis.7.20 Wis.13.1 Wis.13.2 Wis.13.3 Wis.13.4 Wis.13.5 |  | How does the passage move from the power of wind and water to a claim about their maker?
Knowing the force of the winds is one item in the earlier catalogue. The later argument adds a premise of superiority. Under that premise the maker must exceed any lower bound on the power of a created thing. The inequality is a representation of the comparison. -/
theorem greater (observed maker lower : Nat) (effect : lower ≤ observed)
    (premise : observed < maker) : lower < maker := Nat.lt_of_le_of_lt effect premise

/-! Wis.10.4 Wis.14.5 Wis.14.6 Wis.14.7 Wis.14.8 Gen.7.23 | noah | Why can wood be praised in the account of the flood and condemned in the next sentence?
Read the wood carrying the just as Noah’s vessel. Apply the earlier argument about the blessing, then use the contrary judgment on the idol to distinguish the objects. A common material alone cannot transfer the conclusion. -/
theorem objects {Object : Type} (serves blessed : Object → Prop) (ark idol : Object)
    (saves : serves ark) (rule : ∀ x, serves x → blessed x) (curse : ¬ blessed idol) :
    ark ≠ idol ∧ ¬ (∀ x, blessed x) := by
  obtain ⟨good, limited⟩ := Bible.ArkAndShore.wood serves blessed ark idol saves rule curse
  exact ⟨fun same => curse (same ▸ good), limited⟩

/-! Wis.11.4 Wis.11.5 Wis.11.6 Wis.11.7 Wis.11.8 Wis.11.9 Wis.11.15 | moses | How can water appear on both sides of the comparison?
The account pairs thirst and water from the rock with the loss of water from a river. Assigning benefit to one group and its absence to the other rules out a single verdict determined by the element alone. -/
theorem thirst {Group : Type} (a b : Group) (helped : Group → Prop)
    (abundance : helped a) (loss : ¬ helped b) :
    a ≠ b ∧ ¬ ∃ verdict : Prop, ∀ g, helped g ↔ verdict := by
  refine ⟨fun same => loss (same ▸ abundance), ?_⟩
  rintro ⟨verdict, rule⟩
  exact loss ((rule b).mpr ((rule a).mp abundance))

/-! Wis.11.23 Sir.18.8 |  | Do the two drops stand for the same thing?
Wisdom compares the world with morning dew. Sirach compares a human lifetime with a drop of sea water. If an image can represent both the world and a lifetime, it need not determine a unique subject. -/
theorem drops {Subject : Type} (world lifetime : Subject) (different : world ≠ lifetime)
    (compared : Subject → Prop) (dew : compared world) (sea : compared lifetime) :
    ¬ (∀ a b, compared a → compared b → a = b) :=
  fun unique => different (unique world lifetime dew sea)

/-! Wis.14.1 Wis.14.2 Wis.14.3 Wis.14.4 Wis.14.5 |  | Does the rescue of an unskilled sailor exclude the shipwright’s skill?
The text distinguishes the skill that fashioned the ship from the experience of the passenger. In the case envisaged in verse four, a voyage can be safe even if the person at sea lacks that art. -/
theorem crafts (built sailed safe : Prop) (craft : built) (novice : ¬ sailed) (arrival : safe) :
    built ∧ ¬ (safe → sailed) ∧ ¬ (¬ sailed → ¬ built) :=
  ⟨craft, fun rule => novice (rule arrival), fun rule => rule novice craft⟩

/-! Wis.16.16 Wis.16.17 Wis.16.18 Wis.16.19 Wis.19.17 Wis.19.18 Wis.19.19 |  | Does the narrative require the same behavior at the same time?
The author explicitly contrasts one time and another, then compares changes in the elements with changing notes. The example of fire in water gives two different reported effects. In a model with one effect at each time, those reports require different times. -/
theorem elements (strong : Nat → Prop) (first later : Nat)
    (weak : ¬ strong first) (force : strong later) : first ≠ later :=
  fun same => weak (same.symm ▸ force)

/-! Wis.16.22 Wis.16.23 Wis.16.27 Wis.16.28 Wis.16.29 Wis.19.20 |  | Why is the melting at sunrise remarkable in the poem?
The narrative juxtaposes resistance to fire with melting under a sunbeam. Under the usual ordering of those two sources, the poem rules out a model in which melting follows only the strength of the source. The concluding image of hope draws on the reversal. -/
theorem dawn (sun fire : Nat) (melts : Nat → Prop) (weaker : sun ≤ fire)
    (morning : melts sun) (endured : ¬ melts fire) :
    ¬ (∀ a b, a ≤ b → melts a → melts b) :=
  fun monotone => endured (monotone sun fire weaker morning)

/-! Wis.17.17 Wis.17.18 Wis.17.19 |  | Does the description of fear identify the sound that caused it?
The alternatives include a whistling wind, birds and falling water. If each of the sounds can prompt fear, the common consequence follows from their disjunction. The inference requires no selection of one particular sound. -/
theorem sounds (wind birds water fear : Prop) (w : wind → fear) (b : birds → fear)
    (f : water → fear) (heard : wind ∨ birds ∨ water) : fear :=
  heard.elim w (fun rest => rest.elim b f)

/-! Wis.18.5 Wis.11.15 Exo.2.3 Exo.2.5 Exo.2.10 | moses | What does the survival of one child establish?
The retrospective account leaves the child unnamed. Read with the river account of Moses, that one survival is enough to refute the claim that the purpose described at the start was fulfilled for every child. -/
theorem child {Child : Type} (moses : Child) (survived : Child → Prop)
    (saved : survived moses) : ¬ (∀ child, ¬ survived child) := fun all => all moses saved

/-! Wis.19.10 Wis.19.11 Wis.19.12 Num.11.31 |  | Is the appearance of quail a second request?
The recollection distinguishes the request for food from the arrival of the birds from the sea. With one request and one response and the request earlier, counting the response as the same event would erase that order. -/
theorem quail (request arrival : Nat) (prior : request < arrival) :
    request ≠ arrival ∧ 1 ≤ arrival - request := by omega

end Bible.WisdomVoyage
