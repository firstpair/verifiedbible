namespace Bible.Habakkuk

/-! Hab.1.1 Hab.1.2 Hab.1.3 Hab.1.4 | habakkuk | Why does the complaint move from violence to distorted judgment?
The speaker sees the wicked surrounding the just and the law failing to reach its end. Model the two links separately. If obstruction prevents a fair hearing and a fair judgment requires one, obstruction excludes a fair judgment. -/
theorem judgment (obstruct hearing just : Prop) (pressure : obstruct → ¬ hearing)
    (requiresHearing : just → hearing) : obstruct → ¬ just :=
  fun h j => pressure h (requiresHearing j)

/-! Hab.1.5 Hab.1.6 Hab.1.7 Hab.1.8 Hab.1.9 Hab.1.10 Hab.1.11 | habakkuk | Does success make the Chaldeans the final authority on their own conduct?
The unexpected answer describes a swift advance and rulers treating their own power as decisive. The closing charge of fault supplies a counterexample to the idea that prevailing establishes innocence. -/
theorem power {Nation : Type} (prevails guilty : Nation → Prop) (c : Nation)
    (success : prevails c) (fault : guilty c) : ¬ ∀ n, prevails n → ¬ guilty n :=
  fun rule => rule c success fault

/-! Hab.1.12 Hab.1.13 | habakkuk | How can a people in need of correction be more just than its conqueror?
Separate comparison with another people from reaching the standard. A people below the standard can outrank its conqueror, in which case the conqueror falls below that standard as well. -/
theorem correction (conqueror people standard : Nat)
    (comparative : conqueror < people) (shortfall : people < standard) :
    conqueror < standard ∧ ¬ (conqueror < people → standard ≤ people) :=
  ⟨Nat.lt_trans comparative shortfall, fun h => Nat.not_le_of_gt shortfall (h comparative)⟩

/-! Hab.1.14 Hab.1.15 Hab.1.16 Hab.1.17 | habakkuk | Does catching fish entitle the net to worship?
The conqueror treats people as fish and credits the net for a rich catch. Even if the catch depends on that net, a separate premise would have to connect usefulness and worship. If one rejects the net’s worthiness, the very same catch defeats any universal rule making a useful instrument worthy of worship. -/
theorem net {Tool : Type} (used worthy : Tool → Prop) (net : Tool)
    (catchFish : Prop) (caught : catchFish) (need : catchFish → used net)
    (reject : ¬ worthy net) : used net ∧ ¬ (∀ t, used t → worthy t) :=
  ⟨need caught, fun rule => reject (rule net (need caught))⟩

/-! Hab.2.1 Hab.2.2 Hab.2.3 | habakkuk | When is waiting still compatible with fulfillment at the appointed time?
The prophet takes his watch and receives a vision to write plainly. Distinguish the current day from the appointed day. Fulfillment exactly on the appointed day can still be in the future for the watcher. -/
theorem watch (now appointed arrives : Nat) (wait : now < appointed) (onTime : arrives = appointed) :
    now < arrives ∧ ¬ appointed < arrives := by
  omega

/-! Hab.2.4 Hab.2.5 | habakkuk | Can adding another nation satisfy an appetite described as boundless?
The contrast with the just person leads into the proud person’s hunger for peoples. If for every current holding a larger one is still desired, there can be no holding beyond which desire stops. -/
theorem appetite (desired : Nat → Prop) (more : ∀ n, ∃ m, n < m ∧ desired m) :
    ¬ ∃ limit, ∀ m, desired m → m ≤ limit := by
  rintro ⟨limit, cap⟩
  obtain ⟨m, greater, wanted⟩ := more limit
  exact Nat.not_le_of_gt greater (cap m wanted)

/-! Hab.2.6 Hab.2.7 Hab.2.8 | habakkuk | What makes the taunt a reversal?
The plundered peoples are to take spoil from the one who plundered them. If any of those peoples remain, the original taker becomes the object of the same relation. -/
theorem repayment {People : Type} (takes : People → People → Prop) (king : People)
    (remains : People → Prop) (survivor : ∃ p, takes king p ∧ remains p)
    (turn : ∀ p, takes king p → remains p → takes p king) :
    ∃ p, takes king p ∧ takes p king := by
  obtain ⟨p, h, r⟩ := survivor
  exact ⟨p,h,turn p h r⟩

/-! Hab.2.9 Hab.2.10 Hab.2.11 | habakkuk | Can the house itself undermine a plan to hide wrongdoing?
The builder seeks a high refuge. The stone cries out and the timber answers. Treat a speaking stone within the house as a witness. Testimony from within defeats the claim that no witness can reach inside. -/
theorem stone {Part : Type} (inside speaks : Part → Prop) (stone : Part)
    (wall : inside stone) (cry : speaks stone) : ¬ ∀ p, inside p → ¬ speaks p :=
  fun claim => claim stone wall cry

/-! Hab.2.12 Hab.2.13 Hab.2.14 | habakkuk | How much of the earth does the image of water covering the sea include?
The poem sets labor spent in vain beside a different prospect for the whole earth. Read the water image as complete coverage. On that reading every district within the stated domain shares in the knowledge. -/
theorem sea {Place : Type} (earth district knows : Place → Prop)
    (part : ∀ p, district p → earth p) (filled : ∀ p, earth p → knows p) :
    ∀ p, district p → knows p :=
  fun p h => filled p (part p h)

/-! Hab.2.15 Hab.2.16 Hab.2.17 | habakkuk | Why does the cup return to its giver?
The person who shamed a neighbor is told to drink in turn. The return of shame assumes the principle of repayment stated in the oracle. Damage to Lebanon gives a further charge. -/
theorem cup (shames damage repaid : Prop) (sentence : shames ∨ damage → repaid)
    (first : shames) : repaid :=
  sentence (.inl first)

/-! Hab.2.18 Hab.2.19 Hab.2.20 | habakkuk | Why does an instruction to the carved figure leave the maker without an answer?
The maker addresses wood and stone while the text describes the figure as without breath. If spoken instruction needs breath, commanding the image to speak cannot supply the missing condition. -/
theorem image (breath teaches : Prop) (silent : ¬ breath) (needs : teaches → breath) :
    ¬ teaches :=
  fun h => silent (needs h)

/-! Hab.3.1 Hab.3.2 Hab.3.3 Hab.3.4 Hab.3.5 Hab.3.6 Hab.3.7 | habakkuk | Does fear prevent an appeal for mercy?
The prayer opens with trembling and a petition for mercy. Mountains and tents shake as the vision unfolds. The praying speaker exemplifies fear and petition together. -/
theorem trembling {Person : Type} (fears petitions : Person → Prop) (speaker : Person)
    (heard : fears speaker) (asks : petitions speaker) :
    ¬ ∀ p, fears p → ¬ petitions p :=
  fun rule => rule speaker heard asks

/-! Hab.3.8 Hab.3.9 Hab.3.10 Hab.3.11 Hab.3.12 Hab.3.13 Hab.3.14 Hab.3.15 | habakkuk | Are the rivers the target because the path goes through the sea?
The questions name rivers and sea. The prayer then identifies a purpose of saving the people and describes a way through water. If a passage can serve rescue without anger at the water, a route alone cannot identify the target. -/
theorem passage {Event : Type} (crosses rescues targetsWater : Event → Prop) (e : Event)
    (way : crosses e) (purpose : rescues e) (distinct : rescues e → ¬ targetsWater e) :
    ¬ ∀ x, crosses x → targetsWater x :=
  fun rule => distinct purpose (rule e way)

/-! Hab.3.16 Hab.3.17 Hab.3.18 Hab.3.19 | habakkuk | Which losses does the final resolve allow?
The poem enumerates crop failures and empty folds, then affirms joy. In the described case both produce and livestock can be absent. Even their disjunction therefore fails as a necessary condition for joy. -/
theorem joy (produce livestock rejoices : Prop) (fields : ¬ produce) (folds : ¬ livestock)
    (resolve : rejoices) : ¬ (rejoices → produce ∨ livestock) :=
  fun rule => (rule resolve).elim fields folds
end Bible.Habakkuk
