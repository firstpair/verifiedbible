import Bible.Catalog

namespace Bible.FirstCorinthCharity

/-! 1Co.13.1 1Co.13.2 1Co.13.3 |  | Do the opening examples all make the same negative claim?
The first compares eloquent speech without charity to noise. The second says that even the speaker with extraordinary gifts is nothing without it. The third denies personal profit from giving everything. With all three hypothetical achievements and the shared absence, all three consequences apply. No converse identifying charity from any one achievement is supplied. -/
theorem threeLimits (tongues gifts sacrifice charity noise nothing profit : Prop)
    (first : tongues → ¬ charity → noise)
    (second : gifts → ¬ charity → nothing)
    (third : sacrifice → ¬ charity → ¬ profit) :
    tongues ∧ gifts ∧ sacrifice ∧ ¬ charity → noise ∧ nothing ∧ ¬ profit := by
  rintro ⟨t,g,s,c⟩
  exact ⟨first t c,second g c,third s c⟩

/-! 1Co.13.4 1Co.13.5 1Co.13.6 |  | Why can a single contrary trait defeat a claim even when kindness is present?
The passage describes charity by several positive and negative traits together. Select patience, kindness, absence of envy and self-seeking, and rejoicing with truth rather than in wrongdoing. The conjunction leaves no exception for envy or wrongdoing on the strength of kindness alone. -/
theorem tests (charity patient kind envies selfSeeking delightsInWrong delightsInTruth : Prop)
    (traits : charity → patient ∧ kind ∧ ¬ envies ∧ ¬ selfSeeking ∧ ¬ delightsInWrong ∧ delightsInTruth) :
    kind ∧ (envies ∨ selfSeeking ∨ delightsInWrong) → ¬ charity := by
  grind

/-! 1Co.13.7 1Co.13.8 |  | Can the cessation of a gift be applied to charity by identifying their durations?
The four repeated universal expressions lead into the claim that charity never fails. Tongues and prophecy, by contrast, have an end. For a gift that ceases at some time, its period of operation cannot be identical with that of unfailing charity. -/
theorem endurance (charity gift : Nat → Prop)
    (endures : ∀ t, charity t)
    (ceases : ∃ t, ¬ gift t) : ¬ ∀ t, charity t ↔ gift t := by
  obtain ⟨t,stop⟩ := ceases
  exact fun h => stop ((h t).mp (endures t))

/-! 1Co.13.8 1Co.13.9 1Co.13.10 |  | What does the present partial character of prophecy imply about completion?
Knowledge and prophecy are spoken of as partial. The coming of completion removes what is partial. So long as either partial form remains in the stated sense, completion on these terms cannot already have occurred. Nothing in this inference gives a date. -/
theorem completion (partialKnowledge partialProphecy complete : Prop)
    (transition : complete → ¬ partialKnowledge ∧ ¬ partialProphecy) :
    partialKnowledge ∨ partialProphecy → ¬ complete := by
  grind

/-! 1Co.13.11 1Co.13.12 |  | What is common to the illustrations of growing up and seeing face to face?
Speech, understanding and thought as a child give way to adulthood. The glass and the face-to-face encounter mark another change from partial to fuller knowledge. In each pair the earlier condition holds at the first stage and is set aside at the second. This distinguishes the stages without identifying the two illustrations with each other. -/
theorem stages (childlike inPart : Nat → Prop)
    (young adult now later : Nat)
    (first : childlike young ∧ ¬ childlike adult)
    (second : inPart now ∧ ¬ inPart later) : young ≠ adult ∧ now ≠ later := by
  grind

/-! 1Co.13.13 |  | What can be ordered from the final comparison alone?
Faith, hope and charity remain. Reading “greatest” strictly puts charity above the other two, but the verse supplies no ordering between faith and hope. Two assignments preserve the first comparisons while reversing the remaining pair. -/
theorem greatest :
    ∃ faith hope charity : Nat, faith < charity ∧ hope < charity ∧ faith < hope ∧ (∃ f h, f < charity ∧ h < charity ∧ h < f) := by
  exact ⟨1,2,3,by decide,by decide,by decide,2,1,by decide,by decide,by decide⟩

end Bible.FirstCorinthCharity
