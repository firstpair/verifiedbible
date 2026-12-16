namespace Bible.Zephaniah

/-! Zep.1.1 Zep.1.2 Zep.1.3 | zephaniah-h6846h | How far does the opening list reach?
Human beings, beasts, birds and fish are all named. In particular the mention of fish blocks an interpretation that confines the list to creatures living on land. -/
theorem fish {Creature : Type} (named onLand : Creature → Prop) (fish : Creature)
    (sea : ¬ onLand fish) (included : named fish) : ¬ ∀ x, named x → onLand x :=
  fun only => sea (only fish included)

/-! Zep.1.4 Zep.1.5 Zep.1.6 | zephaniah-h6846h jerusalem | Does taking an oath by the Lord establish exclusive loyalty?
The warning includes those who swear by the Lord and also by another. An example of both defeats the inference from the first oath alone to undivided allegiance. -/
theorem loyalty {Person : Type} (oath rival : Person → Prop)
    (divided : ∃ p, oath p ∧ rival p) : ¬ ∀ p, oath p → ¬ rival p := by
  obtain ⟨p,o,r⟩ := divided
  exact fun rule => rule p o r

/-! Zep.1.7 Zep.1.8 Zep.1.9 Zep.1.10 Zep.1.11 | zephaniah-h6846h fish-gate jerusalem | Is the warning limited to the court?
The day of visitation names princes and the royal household. The cries at the Fish Gate and the lament over traders extend the scene. Any named trader outside the court is enough to disprove a restriction to the court. -/
theorem gate {Person : Type} (court warned : Person → Prop) (trader : Person)
    (outside : ¬ court trader) (lament : warned trader) : ¬ ∀ p, warned p → court p :=
  fun only => outside (only trader lament)

/-! Zep.1.12 Zep.1.13 | zephaniah-h6846h jerusalem | What challenges the claim that nothing will happen?
Those settled in complacency deny intervention for good or ill. The search with lamps and the announced loss of their homes challenge the second half. One adverse outcome suffices against the double denial. -/
theorem lamps (benefit harm loss : Prop) (house : loss) (effect : loss → harm) :
    ¬ (¬ benefit ∧ ¬ harm) :=
  fun claim => claim.2 (effect house)

/-! Zep.1.14 Zep.1.15 Zep.1.16 Zep.1.17 Zep.1.18 | zephaniah-h6846h | Why can one kind of treasure not make up for the other?
The description of distress ends by excluding rescue through silver and through gold. Any plan that depends entirely on one or the other then lacks a route to deliverance. -/
theorem wealth (silver gold plan : Prop) (s : ¬ silver) (g : ¬ gold)
    (needs : plan → silver ∨ gold) : ¬ plan :=
  fun h => (needs h).elim s g

/-! Zep.2.1 Zep.2.2 Zep.2.3 | zephaniah-h6846h | How does the word “before” constrain the appeal to gather and seek?
The summons urges a response before the day arrives. If gathering comes first and seeking follows before that day, the gathering must precede the day as well. The timing alone leaves the question of shelter open. -/
theorem beforeDay (gather seek day : Nat) (first : gather ≤ seek) (urgent : seek < day) :
    gather < day :=
  Nat.lt_of_le_of_lt first urgent

/-! Zep.2.4 Zep.2.5 Zep.2.6 Zep.2.7 | zephaniah-h6846h | How can the same shore be deserted and later used by shepherds?
The coastal towns are threatened with desertion. The seacoast is then pictured with folds and a remnant resting there. Take a fold in use as evidence of occupancy. These descriptions need different occasions if they concern the same shore. -/
theorem coast (occupied folds : Nat → Prop) (a b : Nat)
    (empty : ¬ occupied a) (flocks : folds b) (use : ∀ t, folds t → occupied t) :
    a ≠ b :=
  fun same => empty (same.symm ▸ use b flocks)

/-! Zep.2.8 Zep.2.9 Zep.2.10 Zep.2.11 | zephaniah-h6846h | Do the insults supply evidence of the pride named in the sentence?
Moab and Ammon are accused of boasting against a people and its boundaries. If each insult is evidence of pride and that pride incurs the announced judgment, the same reasoning applies to both. -/
theorem insults {Nation : Type} (insult proud judged : Nation → Prop) (a b : Nation)
    (charge : insult a ∧ insult b) (sign : ∀ n, insult n → proud n)
    (sentence : ∀ n, proud n → judged n) : judged a ∧ judged b :=
  ⟨sentence a (sign a charge.1), sentence b (sign b charge.2)⟩

/-! Zep.2.12 Zep.2.13 Zep.2.14 Zep.2.15 | zephaniah-h6846h nineveh assyria | Can Nineveh’s confidence guarantee continued habitation?
The oracle moves from the south to Assyria in the north. Nineveh claims unrivaled security, yet its buildings are pictured sheltering animals after the city empties. Confidence alone cannot exclude the ruin described. -/
theorem nineveh (confident ruined : Prop) (boast : confident) (desert : ruined) :
    ¬ (confident → ¬ ruined) :=
  fun rule => rule boast desert

/-! Zep.3.1 Zep.3.2 Zep.3.3 Zep.3.4 Zep.3.5 | zephaniah-h6846h | How can the city contain injustice and a just presence?
The prophet distinguishes the conduct of officials from the justice of the Lord in their midst. Opposite verdicts on the two subjects require distinct subjects under one test of justice. -/
theorem city {Agent : Type} (just : Agent → Prop) (judge lordOfCity : Agent)
    (corrupt : ¬ just judge) (right : just lordOfCity) : judge ≠ lordOfCity :=
  fun same => corrupt (same.symm ▸ right)

/-! Zep.3.6 Zep.3.7 Zep.3.8 | zephaniah-h6846h | Does a warning given for correction guarantee reform?
The speaker expects the city to learn from deserted streets elsewhere. The report of continued corruption defeats a rule making the intended effect automatic. -/
theorem correction (warned persists changed : Prop) (exampleSeen : warned)
    (continues : persists) (conflict : persists → ¬ changed) : ¬ (warned → changed) :=
  fun rule => conflict continues (rule exampleSeen)

/-! Zep.3.9 Zep.3.10 | zephaniah-h6846h | Can worshippers beyond the rivers join a common invocation?
A shared form of address is promised, followed by an offering from beyond the rivers of Ethiopia. A participant from there disproves any restriction of the common call to the near side. -/
theorem rivers {Person : Type} (far calls : Person → Prop) (p : Person)
    (beyond : far p) (joins : calls p) : ¬ ∀ x, calls x → ¬ far x :=
  fun only => only p joins beyond

/-! Zep.3.11 Zep.3.12 Zep.3.13 | zephaniah-h6846h | Does avoiding an outright lie exhaust the description of the remnant?
The promise joins absence of wrongdoing, lies and deceit. A hypothetical speaker who avoids a literal falsehood yet deceives passes only the narrower speech test. -/
theorem speech (wrong lies deceives : Prop) (literal : ¬ lies) (misleads : deceives) :
    ¬ lies ∧ ¬ (¬ wrong ∧ ¬ lies ∧ ¬ deceives) :=
  ⟨literal, fun whole => whole.2.2 misleads⟩

/-! Zep.3.14 Zep.3.15 Zep.3.16 Zep.3.17 | zephaniah-h6846h jerusalem | Why is Jerusalem invited to stop fearing?
The poem names judgment removed and enemies turned away before the exhortation. Under the stated two-ground reading both sources of fear are gone, even though the appeal to rejoice still calls for a response. -/
theorem fear (sentence enemies : Prop) (lifted : ¬ sentence) (gone : ¬ enemies) :
    ¬ (sentence ∨ enemies) :=
  fun h => h.elim lifted gone

/-! Zep.3.18 Zep.3.19 Zep.3.20 | zephaniah-h6846h | Who is included in the gathering at the close?
The promise expressly includes the displaced and the lame. If every gathered member shares the promised restoration, a person once cast out can share it too. -/
theorem gathering {Person : Type} (castOut gathered restored : Person → Prop)
    (returning : ∀ p, castOut p → gathered p) (promise : ∀ p, gathered p → restored p) :
    ∀ p, castOut p → restored p :=
  fun p h => promise p (returning p h)
end Bible.Zephaniah
