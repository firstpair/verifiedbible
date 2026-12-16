import Bible.Catalog

namespace Bible.Fishing

/-! Gen.1.26 Gen.9.2 Psa.8.8 Psa.8.9 | noah | Can dominion in these lists be limited to land animals?
Fish appear explicitly among the creatures placed under human dominion. A single fish outside the land category refutes a restriction to land animals. The model does not equate dominion with permission for any particular act. -/
theorem scope {Creature : Type} (subject land : Creature → Prop) (fish : Creature)
    (included : subject fish) (water : ¬ land fish) : ¬ ∀ c, subject c → land c :=
  fun rule => water (rule _ included)

/-! Exo.7.18 Exo.7.21 Psa.104.29 Wis.19.10 | moses | Which part of the prediction does the psalm recall?
Exodus predicts and reports the death of fish and loss of drinking water. The psalm recalls the fish. Wisdom contrasts fish with frogs. If a report of both effects counts as fulfillment, agreement on the fish alone still leaves the drinking-water condition to be checked. -/
theorem river (fish drink : Prop) (psalm : fish) : (fish ∧ drink) ↔ drink :=
  ⟨And.right, fun h => ⟨psalm, h⟩⟩

/-! Deu.4.16 Deu.4.17 Deu.4.18 | moses | Does the prohibition stop at the land and the air?
The listed likenesses extend to fish below the waters. A rule covering all listed images also covers an image of a fish, regardless of whether it depicts a land animal. -/
theorem images {Image : Type} (listed permitted : Image → Prop) (fish : Image)
    (water : listed fish) (ban : ∀ x, listed x → ¬ permitted x) : ¬ permitted fish :=
  ban _ water

/-! 1Ki.4.33 Job.12.7 Job.12.8 Job.12.9 | solomon job | How do the fish function as witnesses in Job?
Kings names fish among subjects of Solomon’s discourse. Job reverses the direction of speech, inviting the listener to learn from the creatures. If each such witness points to the maker, fish furnish a witness from outside the land. -/
theorem testimony {Creature : Type} (speaks aquatic pointsToMaker : Creature → Prop)
    (fish : Creature) (voice : speaks fish) (water : aquatic fish)
    (reading : ∀ c, speaks c → pointsToMaker c) : ∃ c, aquatic c ∧ pointsToMaker c :=
  ⟨fish, water, reading _ voice⟩

/-! 2Ch.33.14 Neh.3.3 Neh.12.38 Zep.1.10 | fish-gate jerusalem nehemiah | What does the repeated name Fish Gate locate?
Read the boundary, work report, procession and cry as referring to the same gate in Jerusalem. A common location follows from the identifications. The reports need not describe the same event. -/
theorem gate (wall repair route cry : Catalog.Entry)
    (a : wall = Catalog.«fish-gate») (b : repair = Catalog.«fish-gate»)
    (c : route = Catalog.«fish-gate») (d : cry = Catalog.«fish-gate») :
    wall = repair ∧ repair = route ∧ route = cry :=
  ⟨a.trans b.symm, b.trans c.symm, c.trans d.symm⟩

/-! Tob.6.5 Tob.6.19 Tob.11.4 Tob.11.8 Tob.11.13 | tobias-younger tobias-elder raphael | Do the two later episodes refer to one reserved part?
Raphael’s instructions name the liver in one episode and gall in the other. Under the distinction of those two parts, the narrative cannot assign them a single identity. This concerns the plot only. -/
theorem kept {Part : Type} (first later liver gall : Part) (a : first = liver)
    (b : later = gall) (distinct : liver ≠ gall) : first ≠ later :=
  fun h => distinct (a.symm.trans (h.trans b))

/-! Job.7.12 | job | What premise would make Job’s question an objection to his confinement?
Job asks whether he is a sea or a whale. Ruling both out challenges the treatment only if that treatment is reserved for such cases. Given his experience, the exclusivity premise is what fails. -/
theorem sea (sea whale confined : Prop) (a : ¬ sea) (b : ¬ whale) (experience : confined) :
    ¬ (confined → sea ∨ whale) :=
  fun rule => (rule experience).elim a b

/-! Job.3.8 Job.40.20 Job.40.26 Psa.73.14 Psa.103.26 | job leviathan | Why distinguish the agents in the descriptions of Leviathan?
The psalms speak of divine power over the dragon. Read Job’s later questions as denying human mastery. Even with the same creature in view, the two claims can hold because their subjects differ. Calling on the creature in the earlier lament need not imply mastery. -/
theorem dragon {Agent : Type} (master : Agent → Catalog.Entry → Prop) (human maker : Agent)
    (job : ¬ master human Catalog.leviathan) (psalm : master maker Catalog.leviathan) :
    human ≠ maker ∧ ¬ ∀ a, master a Catalog.leviathan :=
  ⟨fun e => job (e.symm ▸ psalm), fun all => job (all human)⟩

/-! Ecc.9.12 |  | What feature of the fish and bird comparisons supports the warning about time?
The danger arrives before the creature anticipates it. On the same reading of human surprise, a warning that arrives at or after the event cannot count as advance knowledge. -/
theorem surprise (event warning : Nat) (sudden : event ≤ warning) : ¬ warning < event := by
  omega

/-! Sng.7.4 | heshbon | Does the simile require the eyes and pools to be identical?
The verse places the pools at Hesebon and uses them to describe eyes. Assuming a location predicate distinguishing the images, the simile supplies a case of resemblance between distinct things. -/
theorem pools {Image : Type} (like : Image → Image → Prop) (atGate : Image → Prop)
    (eyes pools : Image) (comparison : like eyes pools) (place : atGate pools)
    (different : ¬ atGate eyes) : ∃ a b, like a b ∧ a ≠ b :=
  ⟨eyes, pools, comparison, fun h => different (h.symm ▸ place)⟩

/-! Isa.19.8 Isa.19.9 Isa.19.10 | isaiah | What links the fishermen and the makers of pools?
The oracle describes loss among fishers, textile workers and pool makers. Under the stated reading that drying water disrupts both fishing and fish pools, continued success of either would challenge that common explanation. The model does not assume the same mechanism for flax. -/
theorem livelihood (dry fishLoss poolLoss : Prop) (river : dry → fishLoss) (pools : dry → poolLoss) :
    ¬ fishLoss ∨ ¬ poolLoss → ¬ dry :=
  fun spared h => spared.elim (fun n => n (river h)) (fun n => n (pools h))

/-! Isa.50.2 | isaiah | How does the image of dry rivers answer the question about deliverance?
The passage uses power over the waters to challenge a claim of inability. The inference needs a comparison of powers. Make that premise explicit, so that the absence of an answer to the call cannot by itself establish inability. -/
theorem power (rivers deliver : Prop) (drying : rivers) (comparison : rivers → deliver) : ¬ ¬ deliver :=
  fun doubt => doubt (comparison drying)

/-! Jer.16.16 | jeremiah | Does the second metaphor displace the first?
Jeremiah puts the hunters after the fishers. A strict order on the two appearances excludes both simultaneity and the reverse order. -/
theorem sequence (fishers hunters : Nat) (later : fishers < hunters) : fishers ≠ hunters ∧ ¬ hunters < fishers := by
  omega

/-! Ezk.29.4 Ezk.29.5 Ezk.32.2 Ezk.32.3 | ezekiel | How far does the first river image extend beyond the ruler?
Ezekiel compares the ruler with a river creature. The first image explicitly extends the creature’s displacement to the fish attached to it. The later net image need not repeat that detail for the first comparison to include dependents. -/
theorem riverKing {Fish : Type} (attached displaced : Fish → Prop) (removed : Prop)
    (follows : ∀ f, attached f → removed → displaced f) (event : removed) :
    ∀ f, ¬ displaced f → ¬ attached f :=
  fun f remains clings => remains (follows f clings event)

/-! Ezk.38.20 Dan.3.79 Zep.1.3 | ezekiel daniel | Which creatures share the scope of all three addresses?
Fish are included among those that tremble, aquatic creatures are called to praise, and fish appear again in the gathering. The common class supports three descriptions without identifying their occasions. -/
theorem lists {Creature : Type} (fish aquatic shake called gathered : Creature → Prop)
    (water : ∀ c, fish c → aquatic c) (quake : ∀ c, fish c → shake c)
    (praise : ∀ c, aquatic c → called c) (collect : ∀ c, fish c → gathered c) :
    ∀ c, fish c → shake c ∧ called c ∧ gathered c :=
  fun c h => ⟨quake c h, praise c (water c h), collect c h⟩

/-! Hab.1.14 Hab.1.15 Hab.1.16 Hab.1.17 | habakkuk | How does the catch become a reason to honor the net?
The prophet describes the captor attributing prosperity to the net and consequently honoring it. The conclusion records the captor’s response. No premise establishes that the response is justified. -/
theorem net (catchMade gain honors justified : Prop) (profit : catchMade → gain)
    (reaction : gain → honors) (success : catchMade) (critique : ¬ justified) :
    honors ∧ ¬ (honors → justified) := by
  have response := reaction (profit success)
  exact ⟨response, fun rule => critique (rule response)⟩

/-! Mat.7.9 Mat.7.10 Mat.7.11 Luk.11.11 | jesus | Which step takes the two examples of parental giving to the greater claim?
Rejecting a stone or serpent as a substitute does not by itself supply a good gift. State separately that parents give good gifts and that the greater giver meets that standard. -/
theorem gifts (stone serpent parent greater : Prop) (bread : ¬ stone) (fish : ¬ serpent)
    (giving : ¬ stone ∧ ¬ serpent → parent) (comparison : parent → greater) : greater :=
  comparison (giving ⟨bread, fish⟩)

/-! Mat.13.47 Mat.13.48 Mat.13.49 Mat.13.50 | jesus | Is entry into the net sufficient for retention?
The net gathers different kinds before the shore sorting. Model retention as gathering plus acceptance. A rejected member of the catch disproves automatic retention, and every retained member passes the test. -/
theorem sorting {Fish : Type} (caught accepted kept : Fish → Prop)
    (sort : ∀ f, kept f ↔ caught f ∧ accepted f) (bad : ∃ f, caught f ∧ ¬ accepted f) :
    (¬ ∀ f, caught f → kept f) ∧ ∀ f, kept f → accepted f := by
  obtain ⟨f, c, n⟩ := bad
  exact ⟨fun rule => n ((sort f).mp (rule f c)).2, fun x h => ((sort x).mp h).2⟩

/-! Luk.9.12 Luk.9.13 Luk.9.14 Luk.9.15 Luk.9.16 Luk.9.17 | jesus | What can be counted from the instruction to seat them by fifties?
Luke gives an approximate attendance. For any attendance, if the last company has at most fifty and all earlier ones are full, the number of companies is the unique integer between the two capacity bounds. -/
theorem companies (guests a b : Nat) (aFull : guests ≤ 50 * a) (aLast : 50 * a < guests + 50)
    (bFull : guests ≤ 50 * b) (bLast : 50 * b < guests + 50) : a = b := by
  omega

/-! Luk.24.41 Luk.24.42 Luk.24.43 | jesus | What does eating before the witnesses supply beyond the offer of food?
The report adds consumption and a remainder to the offer of fish. If portions taken and portions returned are disjoint, the offering exceeds what was eaten. No exact number of portions is asserted. -/
theorem meal (offered eaten returned : Nat) (balance : offered = eaten + returned)
    (remains : 0 < returned) : eaten < offered := by
  omega

/-! 1Co.15.39 | paul | How much of Paul’s list is needed to exclude a single kind of flesh?
Paul distinguishes humans, beasts, birds and fish. Two different kinds already refute a claim that every creature has the same kind. -/
theorem flesh {Creature Kind : Type} (kind : Creature → Kind) (person fish : Creature)
    (distinct : kind person ≠ kind fish) : ¬ ∃ k, ∀ c, kind c = k := by
  rintro ⟨k, all⟩
  exact distinct ((all person).trans (all fish).symm)

end Bible.Fishing
