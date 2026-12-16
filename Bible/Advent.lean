namespace Bible.Advent

/-! Luk.1.18 Luk.1.20 Luk.1.22 | zechariah gabriel | Can the crowd learn anything while Zachary is silent?
Gabriel predicts loss of speech. At the door Zachary makes signs. Counting a sign as a form of communication leaves that channel open even when the spoken channel is closed. This says nothing about how much the crowd understands. -/
theorem doorway (speech signs : Prop) (silence : ¬ speech) :
    (speech ∨ signs) ↔ signs :=
  ⟨fun h => h.resolve_left silence, Or.inr⟩

/-! Luk.1.24 Luk.1.25 Luk.1.36 | elizabeth gabriel | Can five completed months put Elizabeth in her sixth month?
Count the current month from one. On the assumption that five months have ended and a sixth has begun, the two ways of counting agree. The model leaves the precise day open. -/
theorem months (completed : Nat) :
    completed = 5 ↔ completed + 1 = 6 := by omega

/-! Luk.1.34 Luk.1.36 Luk.1.37 Luk.1.38 | mary gabriel elizabeth | How does Elizabeth’s case answer an objection from impossibility?
Gabriel points to a relative called barren who has conceived. If both descriptions hold of Elizabeth, they refute the universal claim that no one so described conceives. Mary’s own case needs the angel’s further message. -/
theorem exampleOfElizabeth (Person : Type) (calledBarren conceived : Person → Prop)
    (relative : Person) (label : calledBarren relative) (news : conceived relative) :
    ¬ (∀ p, calledBarren p → ¬ conceived p) :=
  fun h => h relative label news

/-! Luk.1.40 Luk.1.41 Luk.1.44 | elizabeth mary john | Which sequence does Elizabeth repeat?
Luke relates the greeting and the leap. Elizabeth describes the same sequence and adds joy. Projecting her account onto the two events preserves their order. The account allows the two events to fall in the same time interval. -/
theorem greeting (heard leapt : Nat) (joy : Prop) (account : heard ≤ leapt ∧ joy) :
    ¬ leapt < heard :=
  Nat.not_lt_of_ge account.1

/-! Luk.1.52 Luk.1.53 1Sa.2.5 | mary hannah | What would contradict the two halves of Mary’s image of hunger?
Mary pairs the hungry filled with good things and the rich sent away empty. Hannah also sings of hunger and plenty reversed. Test each part of Mary’s pair separately. Either failure defeats the whole description. -/
theorem hunger (hungryFilled richEmpty : Bool) :
    (hungryFilled = true ∧ richEmpty = true) ↔
      ¬ (hungryFilled = false ∨ richEmpty = false) := by
  cases hungryFilled <;> cases richEmpty <;> decide

/-! Luk.1.13 Luk.1.59 Luk.1.60 Luk.1.61 Luk.1.63 | john elizabeth zechariah gabriel | Do the parents agree on a name outside the family precedent?
Take the angel’s instruction as the point of comparison. If both parents use the instructed name and the relatives say it is absent from the family list, the written name agrees with the spoken name and falls outside that list. -/
theorem writingTable (given spoken writtenName : String) (familyNames : List String)
    (mother : spoken = given) (father : writtenName = given) (objection : given ∉ familyNames) :
    writtenName = spoken ∧ writtenName ∉ familyNames := by
  rw [mother, father]
  exact ⟨rfl, objection⟩

/-! Luk.1.67 Luk.1.76 Luk.1.77 | john zechariah | Can a forerunner arrive after the one whose way he prepares?
Read going before as a strict order between the start of the two missions. This excludes a simultaneous or later start for the forerunner without fixing an interval. -/
theorem before (preparation arrival : Nat) :
    preparation < arrival ↔ ¬ arrival ≤ preparation := by omega

/-! Mat.1.19 Mat.1.20 Mat.1.24 Mat.1.25 | joseph-g2501g mary jesus | Did Joseph carry out his first plan?
Joseph considers a private dismissal, then takes Mary into his home after the dream. If the two choices exclude one another at that decision, intention alone cannot imply execution. -/
theorem changeOfPlan (planned dismissed received : Prop) (intent : planned)
    (action : received) (exclusive : dismissed → ¬ received) :
    ¬ (planned → dismissed) :=
  fun h => exclusive (h intent) action

/-! Luk.2.7 Luk.2.12 Luk.2.16 | jesus mary joseph-g2501g bethlehem | Does finding a child in a manger establish every detail of the sign?
The announced sign combines wrapping and a manger. Verse 16 mentions the manger. Once that detail is given, matching the complete sign still depends on the wrapping. Verse 7 supplies it earlier in the story. -/
theorem manger (wrapped inManger : Prop) (found : inManger) :
    (wrapped ∧ inManger) ↔ wrapped :=
  ⟨And.left, fun h => ⟨h, found⟩⟩

/-! Lev.12.8 Luk.2.22 Luk.2.24 | mary jesus | Would one bird of each kind match either pair?
The bird alternatives in Leviticus and Luke each give a pair of one kind. Count only the birds in that pair. Requiring two in total and excluding mixed pairs reproduces the two options. -/
theorem offering (doves pigeons : Nat) :
    ((doves = 2 ∧ pigeons = 0) ∨ (doves = 0 ∧ pigeons = 2)) ↔
      doves + pigeons = 2 ∧ (doves = 0 ∨ pigeons = 0) := by omega

/-! Luk.2.26 Luk.2.28 Luk.2.29 Luk.2.30 | simeon-g4826g jesus | Does the promise to Simeon give a date of death?
Take the promise as the condition that sight precedes death. For every time of sight there are at least two distinct later times satisfying that condition. Neither is a proposed historical date. -/
theorem simeon (sight : Nat) :
    ∃ a b : Nat, sight < a ∧ sight < b ∧ a ≠ b :=
  ⟨sight + 1, sight + 2, by omega⟩

/-! Luk.2.36 Luk.2.38 | anna jesus | Does Anna’s audience include every visitor by necessity?
Luke specifies those awaiting redemption. If that group omits a visitor, an audience consisting exactly of those waiting satisfies the report while omitting that visitor. -/
theorem audience (Visitor : Type) (waiting : Visitor → Prop)
    (other : Visitor) (outside : ¬ waiting other) :
    ∃ told : Visitor → Prop, (∀ v, waiting v → told v) ∧ ¬ told other :=
  ⟨waiting, fun _ h => h, outside⟩

/-! Jhn.1.35 Jhn.1.37 Jhn.1.40 Jhn.1.41 Jhn.1.42 | andrew peter jesus john | Does naming Andrew identify the other disciple?
John identifies Andrew as one of two. With two distinct candidates besides Andrew, either could occupy the other place on that information alone. The symbols stand for candidates without assigning a historical identity. -/
theorem twoDisciples (Person : Type) (andrew x y : Person)
    (hx : andrew ≠ x) (hy : andrew ≠ y) (different : x ≠ y) :
    ∃ p q : Person × Person, p.1 = andrew ∧ q.1 = andrew ∧
      p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ p ≠ q :=
  ⟨(andrew,x),(andrew,y),rfl,rfl,hx,hy,fun h => different (congrArg Prod.snd h)⟩

/-! Jhn.1.6 Jhn.1.7 Jhn.1.8 Jhn.1.9 | john | Can every witness to the light be identified with the light?
The prologue gives John both a positive role and a negative identification. Together they supply a counterexample to identifying every witness with the object of testimony. -/
theorem witness (Person : Type) (testifies isLight : Person → Prop)
    (john : Person) (sent : testifies john) (distinction : ¬ isLight john) :
    ¬ (∀ p, testifies p → isLight p) :=
  fun all => distinction (all john sent)

/-! Mic.5.2 Mat.2.6 | bethlehem | Can Bethlehem be small and still prominent?
Micah calls Bethlehem little. Matthew’s speakers deny it the lowest rank among the princes. If smallness and prominence are separate measures, the same place can score below a peer on size and above it on rank. This is a possible reading of the comparison. -/
theorem bethlehem :
    ∃ town peer : Nat × Nat, town.1 < peer.1 ∧ peer.2 < town.2 :=
  ⟨(1,2),(2,1),by decide⟩

/-! Mat.2.8 Mat.2.11 Mat.2.12 | herod-g2264g jesus | Was the condition in Herod’s request met?
Herod asks the visitors to report back when they find the child. They find him and receive a warning against returning. Given the encounter, fulfilling the request requires the report. A command alone supplies no proof of obedience. -/
theorem report (found reported : Prop) (encounter : found) :
    (found → reported) ↔ reported :=
  ⟨fun h => h encounter, fun h _ => h⟩

end Bible.Advent
