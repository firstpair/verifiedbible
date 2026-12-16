
namespace Bible.Covenant

/-! Gen.6.5 Gen.6.13 Gen.8.21 | noah | Does the recurring description of the heart by itself predict another flood?
Before the flood the narrator describes evil thoughts. Afterward the inclination is still acknowledged alongside a promise against repetition. A rule predicting destruction from inclination alone fails in that second setting. -/
theorem inclination {Time : Type} (inclined repeatFlood : Time → Prop) (before after : Time)
    (earlier : inclined before) (later : inclined after) (promise : ¬ repeatFlood after) :
    inclined before ∧ ¬ ∀ t, inclined t → repeatFlood t :=
  ⟨earlier, fun rule => promise (rule after later)⟩

/-! Gen.9.8 Gen.9.9 Gen.9.10 Gen.9.11 | noah | Can the covenant be confined to the people present when it was announced?
The address includes descendants as well as those who came out of the ark. Assuming at least one future descendant, a restriction to those present contradicts the promised scope. -/
theorem generations {Person : Type} (present descendant included : Person → Prop)
    (scope : ∀ p, present p ∨ descendant p → included p)
    (future : ∃ p, descendant p ∧ ¬ present p) : ¬ ∀ p, included p → present p := by
  obtain ⟨p, child, absent⟩ := future
  exact fun restriction => absent (restriction p (scope p (.inr child)))

/-! Gen.9.13 Gen.9.14 Gen.9.15 Gen.9.16 Gen.9.17 | noah | How does the bow connect the clouds to remembrance?
For the occasions described, the bow appears in the clouds and is seen. The sign leads to remembrance of the covenant. Chaining these implications makes no claim that the promise lapses between appearances. -/
theorem bow {Occasion : Type} (cloud sign seen remembered : Occasion → Prop)
    (appears : ∀ t, cloud t → sign t) (visible : ∀ t, sign t → seen t)
    (remember : ∀ t, seen t → remembered t) : ∀ t, cloud t → sign t ∧ remembered t :=
  fun t c => ⟨appears t c, remember t (visible t (appears t c))⟩

/-! Mat.24.37 Mat.24.38 Mat.24.39 Luk.17.26 Luk.17.27 | noah jesus | What does the comparison with Noah transfer to the later occasion?
The model transfers the feature of surprise while ordinary life continues. It leaves dates and duration outside the analogy. Two events can share that feature while occurring at different times. -/
theorem surprise {Event : Type} (unexpected : Event → Prop) (date : Event → Nat)
    (flood coming : Event) (past : unexpected flood)
    (comparison : unexpected flood → unexpected coming) (later : date flood < date coming) :
    unexpected coming ∧ ¬ ∀ a b, unexpected a → unexpected b → date a = date b :=
  ⟨comparison past, fun same => Nat.ne_of_lt later (same flood coming past (comparison past))⟩

end Bible.Covenant
