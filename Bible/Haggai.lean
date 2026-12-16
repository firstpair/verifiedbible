namespace Bible.Haggai

/-! Hag.1.1 Hag.1.2 Hag.1.3 Hag.1.4 | haggai darius zerubbabel joshua-h3091j | How do the finished private houses challenge the excuse about timing?
The people say the time to build the house has not come. The prophet points to their own homes. These undermine a general claim that building must wait. Applying the comparison to the temple requires the further premise that its priority is at least as high. -/
theorem priority (homes temple : Prop) (ready : homes) (order : homes → temple) :
    temple ∧ ¬ (homes ∧ ¬ temple) :=
  ⟨order ready, fun h => h.2 (order h.1)⟩

/-! Hag.1.5 Hag.1.6 | haggai | What does putting wages in a bag with holes illustrate?
The appeal to consider their ways lists work followed by insufficient returns. Model the bag by an initial wage and a positive leak no greater than the wage. The amount retained is strictly smaller. -/
theorem purse (wage leak : Nat) (positive : 0 < leak) (bounded : leak ≤ wage) :
    wage - leak < wage := by
  omega

/-! Hag.1.7 Hag.1.8 Hag.1.9 Hag.1.10 Hag.1.11 | haggai | How does the explanation connect the neglected house to the poor harvest?
The command to rebuild comes with an explanation of disappointing returns. Take the two links as premises of this particular oracle. The neglected house is given as a reason for withheld dew, and the drought extends to the crops. -/
theorem drought (neglect withheld poor : Prop) (reason : neglect → withheld)
    (effect : withheld → poor) : neglect → poor :=
  fun h => effect (reason h)

/-! Hag.1.12 Hag.1.13 Hag.1.14 | haggai zerubbabel joshua-h3091j | How far does the response to the message extend?
Zerubbabel, the high priest and the remnant appear both among those who hear and among those stirred to work. Here the remnant is represented collectively. Each of the three named parties belongs to both lists. -/
theorem response {Party : Type} (hear stirred : Party → Prop) (z j r : Party)
    (listen : hear z ∧ hear j ∧ hear r) (move : stirred z ∧ stirred j ∧ stirred r) :
    ∀ x, x = z ∨ x = j ∨ x = r → hear x ∧ stirred x := by
  intro x h
  rcases h with rfl | rfl | rfl
  · exact ⟨listen.1, move.1⟩
  · exact ⟨listen.2.1, move.2.1⟩
  · exact ⟨listen.2.2, move.2.2⟩

/-! Hag.1.1 Hag.2.1 Hag.2.2 Hag.2.3 Hag.2.4 | haggai darius zerubbabel joshua-h3091j | How long after the first message does the work begin?
Both dates are in the sixth month of the second year of Darius. Day one to day twenty-four gives twenty-three elapsed days. The question about former glory belongs to a later message in month seven. -/
theorem dates (first work : Nat) (message : first = 1) (start : work = 24) :
    work - first = 23 ∧ work - first + 1 = 24 := by
  omega

/-! Hag.2.4 Hag.2.5 Hag.2.6 | haggai zerubbabel joshua-h3091j | Does the disappointing comparison with the first house cancel the call to work?
The appeal to courage invokes the covenant and continuing presence. Treat that assurance as the reason to go on. A poor impression of the present house can then coexist with a reason to work. -/
theorem courage (disappointed presence work : Prop) (sight : disappointed)
    (pledge : presence) (reason : presence → work) : disappointed ∧ work :=
  ⟨sight, reason pledge⟩

/-! Hag.2.7 Hag.2.8 Hag.2.9 Hag.2.10 | haggai | Does a greater future glory require a better appearance already?
The shaking of sea, land and nations precedes the promise of glory and peace. Measure the present and promised condition against the first house. If the present falls short and the promised glory exceeds the first, the promised change must exceed the entire present gap. -/
theorem glory (present first later : Nat) (less : present < first) (greater : first < later) :
    first - present < later - present := by
  omega

/-! Hag.2.11 Hag.2.12 Hag.2.13 Hag.2.14 Hag.2.15 | haggai | Why can the priests answer the two questions differently?
The first question describes contact through a fold of clothing. The second describes direct contact with an unclean person. Both the property and the route change. The two answers cannot support a rule assigning one verdict to every contact. -/
theorem contact {Case : Type} (transfers : Case → Prop) (fold direct : Case)
    (first : ¬ transfers fold) (second : transfers direct) :
    fold ≠ direct ∧ ¬ ∀ a b, transfers a ↔ transfers b :=
  ⟨fun h => first (h.symm ▸ second), fun all => first ((all direct fold).mp second)⟩

/-! Hag.2.16 Hag.2.17 Hag.2.18 | haggai | Which return fell further below expectation in proportion?
A heap expected to yield twenty gave ten. The press expected to yield fifty gave twenty. Compare shares of the respective expectations by cross multiplication, since bushels and vessels are different units. The missing shares are fifty and sixty percent. -/
theorem yieldLoss (heap press : Nat) (grain : heap = 10) (wine : press = 20) :
    (20 - heap) * 100 = 50 * 20 ∧ (50 - press) * 100 = 60 * 50 ∧
    (20 - heap) * 50 < (50 - press) * 20 := by
  omega

/-! Hag.2.19 Hag.2.20 | haggai | Why can the blessing be announced before fruit appears?
The speaker singles out a day and asks about the seed and the trees. The absence of fruit on that day is compatible with a later yield. A promised future harvest therefore requires a different time from the barren observation. -/
theorem seed (fruit : Nat → Prop) (day : Nat) (bare : ¬ fruit day)
    (hope : ∃ t, day ≤ t ∧ fruit t) : ∃ t, day < t ∧ fruit t := by
  obtain ⟨t, bound, yieldNow⟩ := hope
  exact ⟨t, Nat.lt_of_le_of_ne bound (fun h => bare (h.symm ▸ yieldNow)), yieldNow⟩

/-! Hag.2.21 Hag.2.22 Hag.2.23 Hag.2.24 | haggai zerubbabel | What does choosing Zerubbabel add to the announcement about kingdoms?
The second message on the same day pairs an upheaval of thrones with the choice of one servant as a signet. The collapse of political power alone cannot establish which servant was chosen. The positive designation supplies that witness. -/
theorem signet {Servant : Type} (chosen : Servant → Prop) (z : Servant) (upheaval : Prop)
    (shake : upheaval) (choice : chosen z) : upheaval ∧ ∃ s, chosen s :=
  ⟨shake, z, choice⟩

/-! Hag.2.9 Hag.2.10 Hag.2.17 Hag.2.20 | haggai | Does ownership of the silver imply that each harvest meets expectations?
The declaration about silver and gold coexists with a remembered shortfall at the press. A claim about ownership cannot by itself guarantee every earlier yield. The promise of blessing marks a new starting point. -/
theorem shortfall (owner : Prop) (declared : owner) (yieldAt : Nat → Nat) (earlier : Nat)
    (press : yieldAt earlier = 20) : ¬ (owner → ∀ t, 50 ≤ yieldAt t) := by
  intro guarantee
  have bound := guarantee declared earlier
  omega
end Bible.Haggai
