import Bible.Catalog

namespace Bible.JohnTemple

/-! Jhn.8.1 Jhn.8.2 Jhn.8.3 Jhn.8.4 Jhn.8.5 Jhn.8.6 | jesus olives-mount pharisee woman-in-temple moses | Whose purpose does the narrator give when the woman is brought into the temple?
Jesus returns to teach after going to the mount of Olives. The scribes and Pharisees present the woman and appeal to Moses. The narrator says they want an accusation against the teacher. A person placed before the teacher and a person targeted by the test occupy different roles. -/
theorem test (went : Talmud.Person → Catalog.Entry → Prop)
    (brings : Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (cites targets : Catalog.Entry → Talmud.Person → Prop)
    (night : went Catalog.jesus Catalog.«olives-mount»)
    (scene : brings Catalog.pharisee Catalog.«woman-in-temple» Catalog.jesus)
    (question : cites Catalog.pharisee Catalog.moses)
    (purpose : targets Catalog.pharisee Catalog.jesus) :
    went Catalog.jesus Catalog.«olives-mount» ∧ cites Catalog.pharisee Catalog.moses ∧ ∃ p q, brings Catalog.pharisee p q ∧ targets Catalog.pharisee q ∧ p ≠ q := by
  exact ⟨night,question,_,_,scene,purpose,by decide⟩

/-! Jhn.8.6 Jhn.8.7 Jhn.8.8 Jhn.8.9 | woman-in-temple jesus | Can leaving one by one identify a person qualified to throw the first stone?
Between two acts of writing Jesus puts a condition on the first throw. The account describes departures beginning with the eldest. If a first throw requires an accuser still present, the departure of every accuser suffices to rule it out. This inference needs no inventory of anyone’s sins or of the words written. -/
theorem firstStone (accuses throws : Talmud.Person → Talmud.Person → Prop)
    (present : Talmud.Person → Prop)
    (condition : ∀ p, throws p Catalog.«woman-in-temple» → accuses p Catalog.«woman-in-temple» ∧ present p)
    (exit : ∀ p, accuses p Catalog.«woman-in-temple» → ¬ present p)
    (leftAlone : present Catalog.jesus) :
    present Catalog.jesus ∧ ¬ ∃ p, throws p Catalog.«woman-in-temple» := by
  grind

/-! Jhn.8.9 Jhn.8.10 Jhn.8.11 | woman-in-temple jesus | How do the two answers about condemnation differ?
The woman reports that no accuser has condemned her. Jesus then states his own decision and gives a direction about her future conduct. The instruction can be given by one who declines to condemn. It does not turn the earlier question into a finding about every past action. -/
theorem answer (condemns directs : Talmud.Person → Talmud.Person → Prop)
    (remains : Talmud.Person → Prop)
    (report : ¬ ∃ p, remains p ∧ condemns p Catalog.«woman-in-temple»)
    (answer : ¬ condemns Catalog.jesus Catalog.«woman-in-temple»)
    (instruction : directs Catalog.jesus Catalog.«woman-in-temple») :
    (¬ ∃ p, remains p ∧ condemns p Catalog.«woman-in-temple») ∧ ¬ ∀ p, directs p Catalog.«woman-in-temple» → condemns p Catalog.«woman-in-temple» := by
  exact ⟨report,fun h => answer (h _ instruction)⟩

/-! Jhn.8.12 Jhn.8.13 Jhn.8.14 Jhn.8.15 Jhn.8.16 | pharisee jesus | What objection follows the promise about walking in the light?
Jesus says that the follower will have the light of life and avoid darkness. The Pharisees challenge the standing of self-testimony. His reply concerns knowledge of origin and destination and the presence of his sender. The conditional about following still has two distinct consequences. -/
theorem light (challenges : Catalog.Entry → Talmud.Person → Prop)
    (follows : Talmud.Person → Prop)
    (dark light : Prop)
    (objection : challenges Catalog.pharisee Catalog.jesus)
    (promise : follows Catalog.jesus → ¬ dark ∧ light) :
    challenges Catalog.pharisee Catalog.jesus ∧ (dark ∨ ¬ light → ¬ follows Catalog.jesus) := by
  grind

/-! Jhn.8.16 Jhn.8.17 Jhn.8.18 Jhn.8.19 Jhn.8.20 | jesus corban corban-gift | What does the appeal to two witnesses add at the treasury?
The speaker names himself and his sender. The question about the Father is answered in terms of knowing the speaker. The final notice locates the speech in the treasury and reports no arrest. Here the treasury has its place key, distinct from the designation of a gift. -/
theorem treasury (speaks : Talmud.Person → Catalog.Entry → Prop)
    (own sender knowSpeaker knowFather : Prop)
    (scene : speaks Catalog.jesus Catalog.corban)
    (pair : own ∧ sender)
    (reply : knowSpeaker → knowFather) :
    ∃ site, speaks Catalog.jesus site ∧ site ≠ Catalog.«corban-gift» ∧ own ∧ sender ∧ (¬ knowFather → ¬ knowSpeaker) := by
  exact ⟨_,scene,by decide,pair.1,pair.2,by grind⟩

/-! Jhn.8.21 Jhn.8.22 Jhn.8.23 Jhn.8.24 | judah jesus | Is the conjecture about suicide the condition Jesus gives for dying in sin?
The Jews offer a conjecture about a destination they cannot reach. Jesus answers with a distinction about origin and an explicit warning about disbelief. Under that warning an escape from the stated outcome requires belief. The conjecture need play no part in the inference. -/
theorem direction (asks : Talmud.Person → Talmud.Person → Prop)
    (believes diesInSin : Prop)
    (question : asks Catalog.judah Catalog.jesus)
    (warning : ¬ believes → diesInSin) :
    asks Catalog.judah Catalog.jesus ∧ (¬ diesInSin → believes) := by
  grind

/-! Jhn.8.25 Jhn.8.26 Jhn.8.27 Jhn.8.28 Jhn.8.29 Jhn.8.30 | jesus | What does the promised recognition after lifting up include?
The hearers ask who the speaker is and fail to understand his reference to the Father. Jesus links the lifting up with recognizing who he is and that he does nothing of himself. Many believe as he speaks. A promise of later recognition does not require the first believers to wait for that event. -/
theorem recognition (says : Talmud.Person → Prop)
    (lifted knows independent : Prop)
    (answer : says Catalog.jesus)
    (word : lifted → knows ∧ ¬ independent) :
    says Catalog.jesus ∧ (independent ∨ ¬ knows → ¬ lifted) := by
  grind

/-! Jhn.8.30 Jhn.8.31 Jhn.8.32 Jhn.8.33 Jhn.8.34 Jhn.8.35 Jhn.8.36 | jesus judah abraham | What condition connects the initial believers to the promise of freedom?
Jesus addresses Jews who believed him and speaks of remaining in his word. The sequence runs through discipleship and knowledge of truth to freedom. The objection appeals to Abraham’s seed. The reply describes service to sin, the servant’s limited tenure and the freedom conferred by the Son. The chain can be stated without a premise about human ownership. -/
theorem disciples (addresses claims : Talmud.Person → Talmud.Person → Prop)
    (stays disciple truth free : Prop)
    (audience : addresses Catalog.jesus Catalog.judah)
    (ancestry : claims Catalog.judah Catalog.abraham)
    (word : stays → disciple)
    (learn : disciple → truth)
    (promise : truth → free) :
    addresses Catalog.jesus Catalog.judah ∧ claims Catalog.judah Catalog.abraham ∧ (¬ free → ¬ stays) := by
  grind

/-! Jhn.8.37 Jhn.8.38 Jhn.8.39 Jhn.8.40 | abraham jesus | Does conceding descent from Abraham settle the question about his works?
Jesus acknowledges the descent his hearers claim. Their intention to kill one who has spoken the truth is contrasted with the conduct of Abraham. Under the proposed test of imitation, descent without those works cannot establish the second sense of sonship. -/
theorem seed (descends imitates : Talmud.Person → Prop)
    (seeksDeath : Talmud.Person → Prop)
    (admission : descends Catalog.abraham)
    (charge : seeksDeath Catalog.jesus)
    (contrast : seeksDeath Catalog.jesus → ¬ imitates Catalog.abraham) :
    ∃ p, descends p ∧ ¬ imitates p := by
  exact ⟨_,admission,contrast charge⟩

/-! Jhn.8.41 Jhn.8.42 Jhn.8.43 Jhn.8.44 Jhn.8.45 Jhn.8.46 Jhn.8.47 | jesus | How are the claim about paternity and the question about hearing tested?
The speakers claim God as Father. Jesus points to the absence of love and the failure to hear, and contrasts truth with lying and murder. The two tests may be applied independently. Under both implications, a failure on either side is sufficient to challenge the claim. -/
theorem hears (loves : Talmud.Person → Prop)
    (ofGod hears : Prop)
    (first : ofGod → loves Catalog.jesus)
    (second : ofGod → hears) : (¬ loves Catalog.jesus ∨ ¬ hears) → ¬ ofGod := by
  grind

/-! Jhn.8.48 Jhn.8.49 Jhn.8.50 Jhn.8.51 | judah jesus samaria | Does the reply address the two parts of the accusation in the same way?
The Jews call Jesus a Samaritan and say he has a devil. He explicitly denies having a devil, speaks of honouring the Father and adds a promise about keeping his word. The denial defeats the joint charge even without a decision on the geographical epithet. The Samaria key locates the word used in an accusation. -/
theorem insult (calls : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (fromPlace : Talmud.Person → Catalog.Entry → Prop)
    (possessed : Talmud.Person → Prop)
    (charge : calls Catalog.judah Catalog.jesus Catalog.samaria)
    (denial : ¬ possessed Catalog.jesus) :
    calls Catalog.judah Catalog.jesus Catalog.samaria ∧ ¬ (fromPlace Catalog.jesus Catalog.samaria ∧ possessed Catalog.jesus) := by
  grind

/-! Jhn.8.51 Jhn.8.52 Jhn.8.53 Jhn.8.54 Jhn.8.55 | judah abraham jesus | Where would the appeal to Abraham’s death conflict with the promise?
The Jews cite the deaths of Abraham and the prophets and ask about greatness. Jesus distinguishes self-glorification from the Father’s act and speaks of keeping the word. To obtain a contradiction about Abraham one must both count him as a keeper and identify the death observed with the death excluded by the promise. -/
theorem death (cites : Talmud.Person → Talmud.Person → Prop)
    (keeps dies excludedDeath : Talmud.Person → Prop)
    (objection : cites Catalog.judah Catalog.abraham ∧ dies Catalog.abraham)
    (reply : keeps Catalog.jesus)
    (promise : ∀ p, keeps p → ¬ excludedDeath p) :
    cites Catalog.judah Catalog.abraham ∧ keeps Catalog.jesus ∧ ¬ (keeps Catalog.abraham ∧ (dies Catalog.abraham → excludedDeath Catalog.abraham)) := by
  exact ⟨objection.1,reply,fun h => promise _ h.1 (h.2 objection.2)⟩

/-! Jhn.8.56 Jhn.8.57 Jhn.8.58 Jhn.8.59 | abraham jesus judah | What reversal occurs in the question about being under fifty?
Jesus says that Abraham rejoiced to see his day. The Jews ask whether Jesus has seen Abraham, referring to his age. The question reverses the direction and changes the object. The reply about being before Abraham leads to the taking up of stones. The ordered pairs of persons in report and question differ even before interpreting the temporal claim. -/
theorem seeing (seesDay asksIfSeen : Talmud.Person → Talmud.Person → Prop)
    (asks : Talmud.Person → Prop)
    (report : seesDay Catalog.abraham Catalog.jesus)
    (question : asks Catalog.judah ∧ asksIfSeen Catalog.jesus Catalog.abraham) :
    asks Catalog.judah ∧ ∃ a b, seesDay a b ∧ asksIfSeen b a ∧ (a,b) ≠ (b,a) := by
  exact ⟨question.1,_,_,report,question.2,by decide⟩

end Bible.JohnTemple
