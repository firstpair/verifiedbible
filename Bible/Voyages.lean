namespace Bible.Voyages

/-! Gen.6.15 Gen.6.16 | noah | What follows from the dimensions of the ark?
Use rectangular decks extending the full length and breadth. This gives a geometric model of floor area, independent of any conversion from cubits. -/
theorem ark_decks (length width height decks : Nat)
    (l : length = 300) (w : width = 50) (h : height = 30) (d : decks = 3) :
    length = 6 * width ∧ length = 10 * height ∧ decks * length * width = 45000 := by
  subst_vars
  decide

/-! Gen.8.8 Gen.8.9 Gen.8.10 Gen.8.11 Gen.8.12 | noah | What could the first return of the dove establish?
Assume a dove with a resting place stays out. A return then rules out a resting place. The later nonreturn alone does not establish that every field is dry. -/
theorem dove (rest returns : Prop) (stay : rest → ¬returns) (back : returns) : ¬rest :=
  fun place => stay place back

/-! Gen.8.10 Gen.8.12 | noah | How long separate the first and last flights?
Each waiting interval is seven days. No calendar date for the first release is needed. -/
theorem flights (first second third : Nat) (h : second = first + 7)
    (k : third = second + 7) : third - first = 14 := by omega

/-! Exo.2.3 Exo.2.4 Exo.2.7 Exo.2.8 | moses | Why can the watcher arrange for a nurse?
Model the sister’s offer as contingent on permission and her ability to find a nurse. The passage does not give her name here. -/
theorem nurse (consent canFind summoned : Prop) (permission : consent)
    (ability : canFind) (offer : consent ∧ canFind → summoned) : summoned :=
  offer ⟨permission,ability⟩

/-! Jos.4.2 Jos.4.3 Jos.4.8 | joshua jordan | How many stones reach the lodging place?
Each of twelve representatives takes one stone. The second set placed in the riverbed is outside this count. -/
theorem stones (reps each : Nat) (r : reps = 12) (s : each = 1) : reps * each = 12 := by
  rw [r,s]

/-! Jon.1.11 Jon.1.12 Jon.1.13 Jon.1.15 | jonah | Would a successful attempt to row back have changed the sailors’ options?
The sailors want calm or safe landfall. Assume Jonah’s prediction and the reported failure of rowing. Under these premises his proposed course suffices, without claiming it was the only course. -/
theorem sailors (overboard calm land : Prop) (prediction : overboard → calm)
    (failed : ¬land) : (calm ∨ land ↔ calm) ∧ (overboard → calm ∨ land) :=
  ⟨⟨fun h => h.resolve_right failed, Or.inl⟩, fun h => Or.inl (prediction h)⟩

/-! Jon.2.1 Mat.12.40 | jonah jesus | What is compared in the sign of Jonah?
The comparison carries over the counts of days and nights without interpreting those counts as a number of hours. -/
theorem sign (days nights otherDays otherNights : Nat) (d : days = 3) (n : nights = 3)
    (analogy : otherDays = days ∧ otherNights = nights) :
    otherDays = 3 ∧ otherNights = 3 := by omega

/-! Luk.5.6 Luk.5.7 | peter | When is the second boat needed?
A single boat cannot carry the catch. Under the additional assumption of sufficient combined capacity, the excess fits the partner’s boat. -/
theorem partners (fish first second : Nat) (overflow : first < fish) :
    fish ≤ first + second ↔ 0 < fish - first ∧ fish - first ≤ second := by omega

/-! Jhn.21.11 | peter jesus | Does the catch force the net to tear?
Model a tearing threshold as the first load that breaks the net. The intact net supplies a lower bound, not an exact capacity. -/
theorem net (threshold : Nat) (intact : ¬threshold ≤ 153) : 154 ≤ threshold := by omega

/-! Act.27.28 | paul | What did the second sounding tell the crew?
The two reported depths are in fathoms. No distance between observations is assumed. -/
theorem sounding (early late : Nat) (a : early = 20) (b : late = 15) :
    late < early ∧ early - late = 5 := by omega

/-! Act.27.22 Act.27.31 | paul | Are the promise and the warning compatible?
Read the warning as a necessary condition. Combining it with the promised survival entails that the sailors remain. -/
theorem crew (saved stay : Prop) (warning : ¬stay → ¬saved) (promise : saved) :
    stay := by
  by_cases h : stay
  · exact h
  · exact False.elim (warning h promise)

/-! Act.27.37 Act.27.43 Act.27.44 | paul | How many reach land on pieces of the ship?
Divide the 276 passengers and crew into disjoint groups by how they reach land. The text does not count the swimmers separately. -/
theorem survivors (swimmers boards : Nat) (total : swimmers + boards = 276) :
    boards = 276 - swimmers ∧ swimmers ≤ 276 := by omega

/-! Act.27.43 Act.27.44 | paul | Do both ways of reaching shore cover everyone?
Model each individual separately. Swimming and using debris may overlap in this version. -/
theorem ashore {α : Type} (swims boards safe : α → Prop)
    (routes : ∀ x, swims x ∨ boards x) (a : ∀ x, swims x → safe x)
    (b : ∀ x, boards x → safe x) : ∀ x, safe x :=
  fun x => (routes x).elim (a x) (b x)

end Bible.Voyages
