import Bible.Catalog

namespace Bible.FirstCorinthOrder

/-! 1Co.14.20 1Co.14.21 1Co.14.22 1Co.14.23 Isa.28.11 Isa.28.12 |  | Does calling something a sign to unbelievers guarantee that they will heed it?
Paul recalls the other tongue in Isaiah alongside the people's refusal to hear. He then imagines visitors to a meeting in which all speak in tongues concluding that the speakers are mad. The earlier refusal supplies a counterexample to identifying a sign's intended audience with a guaranteed favorable response. -/
theorem sign (addressed heeds : Nat → Prop)
    (people : Nat)
    (word : addressed people)
    (refusal : ¬ heeds people) : ¬ ∀ n, addressed n → heeds n := by
  exact fun rule => refusal (rule _ word)

/-! 1Co.14.22 1Co.14.23 1Co.14.24 1Co.14.25 |  | Does the description of prophecy as for believers exclude an effect on a visitor?
The next scene explicitly brings an unbelieving or unlearned visitor into a meeting in which all prophesy. Exposure of the heart leads the visitor to worship and acknowledge God's presence. The visitor at entry and the same visitor at the end must be considered at different times. -/
theorem visitor (believesAtEntry hears exposed worships acknowledges : Prop)
    (visitor : ¬ believesAtEntry ∧ hears)
    (report : hears → exposed)
    (effect : exposed → worships ∧ acknowledges) :
    worships ∧ acknowledges ∧ ¬ (worships → believesAtEntry) := by
  grind

/-! 1Co.14.26 1Co.14.27 1Co.14.28 1Co.14.39 |  | Do limits on public tongues amount to a ban on every use?
After the list of contributions Paul limits public speakers to two or three in turn with interpretation. In the absence of an interpreter he calls for silence in church while allowing speech to oneself and God. The model counts public speakers only. It permits a positive example when the stated condition is met. -/
theorem interpretation (allowed : Nat → Bool → Prop)
    (rule : ∀ n i, allowed n i ↔ n = 0 ∨ ((n = 2 ∨ n = 3) ∧ i = true)) :
    allowed 2 true ∧ (∀ n, allowed n false → n = 0) ∧ (∀ n i, allowed n i → n ≤ 3) := by
  refine ⟨(rule _ _).mpr (.inr ⟨.inl rfl,rfl⟩),?_,?_⟩
  · intro n h
    have := (rule n false).mp h
    grind
  · intro n i h
    have := (rule n i).mp h
    grind

/-! 1Co.14.27 1Co.14.28 1Co.14.29 1Co.14.30 1Co.14.31 |  | What total follows if both groups take their full turns?
Read the separate directions about tongues and prophets as allocating two or three speaking turns to each group in a meeting with both. This gives four through six such turns. A person interpreting or weighing what is said is not added to that count, and the calculation is about turns rather than distinct people. -/
theorem speakers (tongues prophets : Nat)
    (first : tongues = 2 ∨ tongues = 3)
    (second : prophets = 2 ∨ prophets = 3) :
    4 ≤ tongues + prophets ∧ tongues + prophets ≤ 6 ∧ (tongues + prophets = 6 ↔ tongues = 3 ∧ prophets = 3) := by
  omega

/-! 1Co.14.29 1Co.14.30 1Co.14.31 1Co.14.32 1Co.14.33 |  | What does yielding the floor achieve when another receives a revelation?
Paul directs the first prophet to be silent when another receives a disclosure and says the prophets can speak one by one. Take the first interval to end when the next begins, or sooner. No instant belongs to both speaking intervals under that convention. -/
theorem turns (firstStart firstEnd nextStart nextEnd : Nat)
    (yielded : firstEnd ≤ nextStart) :
    ¬ ∃ t, firstStart ≤ t ∧ t < firstEnd ∧ nextStart ≤ t ∧ t < nextEnd := by
  rintro ⟨t,_,h,k,_⟩
  omega

/-! 1Co.14.34 1Co.14.35 1Co.11.5 |  | What scope question arises when the two instructions about speech are compared?
These verses direct questions to husbands at home and call for silence in the churches. Chapter 11 discusses a woman praying or prophesying. Treating the earlier description as permission for an instance and the later prohibition as covering that very instance would conflict. The conditional test leaves the scope and force of each passage open. -/
theorem settings (described permitted forbidden : Nat → Prop)
    (separate : ∀ act, forbidden act → ¬ permitted act)
    (reading : ∃ act, described act ∧ permitted act) :
    ¬ ∀ act, described act → forbidden act := by
  obtain ⟨a,d,p⟩ := reading
  exact fun broad => separate _ (broad _ d) p

/-! 1Co.14.36 1Co.14.37 1Co.14.38 |  | What test applies to a claimant to prophetic standing?
Paul asks whether the word came from or reached the readers alone. He calls for a person claiming to be spiritual or a prophet to recognize the instruction as the Lord's command. On the wording of verse 38 in this edition, failure of recognition also has a consequence for being known. A claim on its own cannot remove that condition. -/
theorem recognition (claims recognizes known : Prop)
    (claim : claims)
    (failure : ¬ recognizes)
    (response : ¬ recognizes → ¬ known) : ¬ known ∧ ¬ (claims → known) := by
  grind

/-! 1Co.14.39 1Co.14.40 |  | Can encouragement and order stand together?
The closing pair urges prophecy, forbids a blanket exclusion of tongues and requires orderly conduct. A simple schedule with different times for the two types of contribution witnesses the compatibility of permitting both with an order of speech. -/
theorem conclusion :
    ∃ prophecy tongues : Nat, 0 < prophecy ∧ 0 < tongues ∧ prophecy < tongues ∧ prophecy ≠ tongues := by
  exact ⟨1,2,by decide,by decide,by decide,by decide⟩

end Bible.FirstCorinthOrder
