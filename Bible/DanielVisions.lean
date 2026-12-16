import Bible.Catalog

namespace Bible.DanielVisions

inductive Beast where
  | lion | bear | leopard | fourth
  deriving DecidableEq

def fromSea : List Beast := [.lion,.bear,.leopard,.fourth]

/-! Dan.7.1 Dan.7.2 Dan.7.3 Dan.7.4 Dan.7.5 Dan.7.6 Dan.7.7 Dan.7.8 Dan.7.15 Dan.7.16 Dan.7.17 Dan.7.18 Dan.7.19 Dan.7.23 | daniel belshazzar | Does the interpretation count the horns as additional beasts from the sea?
The four winds stir the sea. Count each beast once in order of appearance. The fourth has horns, but the interpretation gives the beasts and horns different roles. -/
theorem sea  : fromSea.Nodup ∧ fromSea.length = 4 ∧ fromSea[1]? = some .bear ∧ fromSea[3]? = some .fourth := by
  decide

/-! Dan.7.7 Dan.7.8 Dan.7.19 Dan.7.20 Dan.7.21 Dan.7.22 Dan.7.23 Dan.7.24 | daniel | How many of the original ten horns remain when the newcomer displaces three?
Count the surviving original horns separately from the newcomer. The resulting eight include the new horn. This arithmetic makes no identification of historical rulers. -/
theorem horns (original remain : Nat) (ten : original = 10) (removed : remain + 3 = original) :
    remain = 7 ∧ remain + 1 = 8 := by
  omega

/-! Dan.7.9 Dan.7.10 Dan.7.11 Dan.7.12 Dan.7.13 Dan.7.14 Dan.7.18 Dan.7.21 Dan.7.22 Dan.7.25 Dan.7.26 Dan.7.27 Dan.7.28 | daniel | Does loss of dominion entail an immediate end to life?
The vision distinguishes the ending of power from the extension of life. If life continues beyond the end of rule, there is a time at which the creature lives without ruling. The final grant of dominion has a different duration. -/
theorem power (endRule endLife : Nat) (longer : endRule < endLife) :
    ∃ t, endRule ≤ t ∧ t < endLife := by
  exact ⟨endRule, Nat.le_refl _,longer⟩

/-! Dan.8.1 Dan.8.2 Dan.8.3 Dan.8.4 Dan.8.15 Dan.8.16 Dan.8.17 Dan.8.18 Dan.8.19 Dan.10.1 Dan.10.2 Dan.10.3 Dan.10.4 Dan.10.5 Dan.10.6 Dan.12.5 Dan.12.6 Dan.12.7 | daniel ulai susa elam gabriel tigris | Are the two named settings enough to identify every river in the visions?
The first scene places Daniel by the Ulai near Susa. A later scene names the Tigris. The final scene mentions two banks. Distinct named settings show that simply saying river does not uniquely select one of them. -/
theorem banks  : Catalog.ulai ≠ Catalog.tigris ∧ [Catalog.ulai,Catalog.tigris].length = 2 := by
  decide

/-! Dan.8.3 Dan.8.4 Dan.8.5 Dan.8.6 Dan.8.7 Dan.8.8 Dan.8.20 Dan.8.21 Dan.8.22 | daniel greece media persia | What is the net change when four horns replace a single horn?
The interpretation distinguishes the first king from the four successors. Replace exactly one entry by four. The other entries, if any, remain unchanged. -/
theorem succession (others : Nat) : (others + 4) - (others + 1) = 3 ∧ others + 4 ≠ others + 1 := by
  omega

/-! Dan.8.9 Dan.8.10 Dan.8.11 Dan.8.12 Dan.8.13 Dan.8.14 Dan.8.23 Dan.8.24 Dan.8.25 Dan.8.26 | daniel | What endpoint follows from the Douay count of 2,300 days?
The answer concerns a span to the cleansing of the sanctuary. Use elapsed days and an unspecified starting point. An inclusive count would require another convention. No modern date is supplied. -/
theorem interval (start finish : Nat) : finish - start = 2300 ↔ finish = start + 2300 := by
  omega

/-! Dan.8.15 Dan.8.16 Dan.8.17 Dan.8.18 Dan.8.19 Dan.8.26 Dan.8.27 | gabriel daniel ulai | Does receiving an explanation mean every difficulty is resolved?
Gabriel is charged with explaining the vision. Daniel still reports perplexity afterward. Receiving an interpretation and understanding everything are therefore separate claims. -/
theorem understand (explained understood : Prop) (message : explained) (puzzled : ¬ understood) :
    ¬ (explained → understood) := by
  exact fun implies => puzzled (implies message)

/-! Dan.9.1 Dan.9.2 Dan.9.3 Dan.9.4 Dan.9.24 Dan.9.25 Dan.9.26 Dan.9.27 | jeremiah jerusalem daniel gabriel | Why must seventy years and seventy weeks retain their units?
Daniel begins from Jeremiah’s seventy years. The response counts seventy weeks. Treat a week as seven units without deciding how those units relate to years. Seven weeks plus sixty-two leave one week, and the full count has 490 units. -/
theorem years (remaining : Nat) : 7 + 62 + remaining = 70 ↔ remaining = 1 ∧ (7 + 62 + remaining) * 7 = 490 := by
  omega

/-! Dan.9.4 Dan.9.5 Dan.9.6 Dan.9.7 Dan.9.8 Dan.9.9 Dan.9.10 Dan.9.11 Dan.9.12 Dan.9.13 Dan.9.14 Dan.9.15 Dan.9.16 Dan.9.17 Dan.9.18 Dan.9.19 | daniel jerusalem moses | Does Daniel offer righteousness as the basis for his petition?
Separate the confession of failure from the appeal to mercy. A petition made on the second ground can proceed after the first ground has been disclaimed. -/
theorem grounds (mercy merit : Prop) (disclaimed : ¬ merit) : (merit ∨ mercy) ↔ mercy := by
  exact ⟨fun reasons => reasons.resolve_left disclaimed, Or.inr⟩

/-! Dan.9.20 Dan.9.21 Dan.9.22 Dan.9.23 Dan.10.10 Dan.10.11 Dan.10.12 Dan.10.13 Dan.10.14 Dan.10.20 Dan.10.21 | gabriel daniel michael | Is the time a request was heard necessarily the time a message arrived?
The messenger distinguishes being heard on the first day from a delay of twenty-one days. Given a positive delay the two events cannot be assigned the same time. The earlier account likewise distinguishes the prayer and the arrival of Gabriel. -/
theorem message (heard arrives delay : Nat) (timeline : arrives = heard + delay) :
    arrives = heard ↔ delay = 0 := by
  omega

/-! Dan.10.4 Dan.10.5 Dan.10.6 Dan.10.7 Dan.10.8 Dan.10.9 Dan.10.10 Dan.10.11 Dan.10.15 Dan.10.16 Dan.10.17 Dan.10.18 Dan.10.19 | daniel tigris | Does the companions’ fear mean they saw the vision?
Daniel reports fear in the companions while explicitly denying that they saw the vision. Their response provides a case where seeing cannot be inferred from fear. -/
theorem companions (fear saw : Prop) (fled : fear) (unseen : ¬ saw) : ¬ (fear → saw) := by
  exact fun infer => unseen (infer fled)

/-! Dan.11.1 Dan.11.2 Dan.11.3 Dan.11.4 Dan.11.5 | persia greece | Does division toward four winds imply succession by the ruler’s descendants?
The text distinguishes the number of directions from descent. A partition in which each recipient is outside the family rules out a descendant among those recipients regardless of the number of regions. -/
theorem partition {P : Type} (recipient heir : P → Prop) (outside : ∀ p, recipient p → ¬ heir p) :
    ¬ ∃ p, recipient p ∧ heir p := by
  rintro ⟨p,r,h⟩; exact outside p r h

/-! Dan.11.5 Dan.11.6 Dan.11.7 Dan.11.8 Dan.11.9 Dan.11.10 Dan.11.11 Dan.11.12 Dan.11.13 Dan.11.16 Dan.11.17 Dan.11.18 Dan.11.19 | daniel | Does an early success guarantee permanent superiority?
The narrative alternates advantage between rulers and describes returns to their own lands. One later reversal after an earlier success is enough to rule out permanence. -/
theorem outcomes (prevails : Nat → Prop) (early later : Nat) (order : early < later)
    (first : prevails early) (loss : ¬ prevails later) :
    (∃ t, prevails t) ∧ ¬ (∀ t, early ≤ t → prevails t) := by
  exact ⟨⟨early,first⟩,fun h => loss (h later (Nat.le_of_lt order))⟩

/-! Dan.11.14 Dan.11.15 Dan.11.16 Dan.11.17 Dan.11.20 Dan.11.21 Dan.11.22 Dan.11.23 Dan.11.24 | daniel | Is possession of royal power proof that it was formally conferred?
The account separates possession by intrigue from an acknowledged grant of rank. A ruler who acquires power without the described grant refutes that implication. -/
theorem status (possesses conferred : Prop) (p : possesses) (noGrant : ¬ conferred) :
    ¬ (possesses → conferred) := by
  exact fun sufficient => noGrant (sufficient p)

/-! Dan.11.25 Dan.11.26 Dan.11.27 Dan.11.28 | daniel | Do two speakers at one table guarantee even one truthful account?
The two kings speak falsely. Under the reading that neither tells the truth, the number of speakers cannot ensure at least one truthful speaker. -/
theorem table (north south : Prop) : (¬ north ∧ ¬ south) ↔ ¬ (north ∨ south) := by
  exact ⟨fun h v => v.elim h.1 h.2, fun h => ⟨fun n => h (.inl n),fun s => h (.inr s)⟩⟩

/-! Dan.11.29 Dan.11.30 Dan.11.31 Dan.11.32 Dan.11.40 | daniel cyprus | What changes between the two visits to the south?
The text explicitly distinguishes the return from the first visit and introduces galleys. A later report names a large fleet. Shared maritime imagery cannot identify events already distinguished by their order. -/
theorem ships (first next fleet : Nat) (a : first < next) (b : next < fleet) :
    first ≠ next ∧ next ≠ fleet ∧ first ≠ fleet := by
  omega

/-! Dan.11.32 Dan.11.33 Dan.11.34 Dan.11.35 Dan.12.3 Dan.12.10 | daniel | Can those who instruct others also stumble?
The report attributes teaching to the wise and says some of them fall. A single such teacher contradicts an unrestricted rule that teaching excludes stumbling. -/
theorem teachers {P : Type} (wise teaches falls : P → Prop) (instruction : ∀ x, wise x → teaches x)
    (someFall : ∃ x, wise x ∧ falls x) : ¬ ∀ x, teaches x → ¬ falls x := by
  obtain ⟨x,w,f⟩ := someFall; exact fun rule => rule x (instruction x w) f

/-! Dan.11.36 Dan.11.37 Dan.11.38 Dan.11.39 Dan.11.40 Dan.11.41 Dan.11.42 Dan.11.43 Dan.11.44 Dan.11.45 | edom moab ammon | Why can the statement about many lands leave exceptions?
The passage names Edom, Moab and the children of Ammon as exceptions. A single exception suffices to distinguish many from all. The catalog check preserves the three identities separately. -/
theorem limit (included : Catalog.Entry → Prop) (exception : ¬ included Catalog.edom) :
    ¬ (∀ x, included x) ∧ [Catalog.edom,Catalog.moab,Catalog.ammon].Nodup := by
  exact ⟨fun h => exception (h _), by decide⟩

/-! Dan.12.1 Dan.12.2 Dan.12.3 Dan.12.4 | daniel michael | Does the description of deliverance imply that everyone is recorded?
The promise concerns those found in the book. If someone were not delivered, the universal implication would rule out finding that person in the book. The implication itself does not establish that everyone is listed. -/
theorem record {P : Type} (listed saved : P → Prop) (promise : ∀ p, listed p → saved p) :
    ∀ p, ¬ saved p → ¬ listed p := by
  exact fun p lost entry => lost (promise p entry)

/-! Dan.12.5 Dan.12.6 Dan.12.7 Dan.12.8 Dan.12.9 | daniel | How many positions does the scene at the river distinguish?
Two others stand on opposite banks while the man clothed in linen is over the waters. Under the stated distinction of positions, the three cannot collapse into a pair. -/
theorem banksAndWater {Place : Type} (left right over : Place) (a : left ≠ right) (b : left ≠ over) (c : right ≠ over) :
    [left,right,over].Nodup := by
  simp [a,b,c]

/-! Dan.12.8 Dan.12.9 Dan.12.10 Dan.12.11 Dan.12.12 Dan.12.13 | daniel | How much longer is the second wait if both counts share a starting day?
The passage gives 1,290 and 1,335 days. Compute their difference under a common origin. The theorem leaves both the origin and its interpretation unspecified. -/
theorem waiting (origin first last : Nat) (a : first = origin + 1290) (b : last = origin + 1335) :
    last - first = 45 ∧ first < last := by
  omega

end Bible.DanielVisions
