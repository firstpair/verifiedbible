namespace Bible.Romans

/-! Rom.8.1 Rom.8.2 | paul jesus | What connects release from the law of death with freedom from condemnation?
The bridge concerns people walking as described in verse 1. The release in verse 2 is read as representative of that group. -/
theorem release (inChrist walks freed condemned : Prop)
    (deliver : inChrist → walks → freed) (effect : freed → ¬ condemned)
    (person : inChrist ∧ walks) : ¬ condemned :=
  effect (deliver person.1 person.2)

/-! Rom.8.3 Rom.8.4 | paul jesus | Does the law’s weakness preclude its purpose being fulfilled?
Distinguish what the law can do unaided from what God enables. Verse 4 supplies a purpose, so the conclusion concerns possibility. -/
theorem purpose (unaided sent possible : Prop) (weak : ¬ unaided)
    (gift : sent) (enables : sent → possible) : ¬ (possible → unaided) :=
  fun necessary => weak (necessary (enables gift))

/-! Rom.8.5 Rom.8.6 Rom.8.7 Rom.8.8 | paul | What follows from each of the two orientations?
The premise that pleasing God requires willingness to submit makes explicit the transition from verse 7 to verse 8. Life and peace are kept together. -/
theorem orientations (flesh spirit bodily spiritual submits pleases life peace : Prop)
    (a : flesh → bodily) (b : spirit → spiritual) (hostile : bodily → ¬ submits)
    (requiresSubmission : pleases → submits) (fruit : spiritual → life ∧ peace) :
    (flesh → ¬ pleases) ∧ (spirit → life ∧ peace) :=
  ⟨fun f p => hostile (a f) (requiresSubmission p), fun s => fruit (b s)⟩

/-! Rom.8.9 Rom.8.11 | paul jesus | Which consequences share the premise of indwelling?
The Spirit in the two verses is identified explicitly. The last clause of verse 9 gives a necessary condition for belonging. -/
theorem indwelling (dwells inSpirit flesh belongs raised : Prop)
    (orientation : dwells → inSpirit ∧ ¬ flesh) (absence : ¬ dwells → ¬ belongs)
    (promise : dwells → raised) (member : belongs) : inSpirit ∧ ¬ flesh ∧ raised := by
  have h : dwells := Classical.byContradiction (fun no => absence no member)
  exact ⟨(orientation h).1, (orientation h).2, promise h⟩

/-! Rom.8.10 Rom.8.11 | paul jesus | Does present mortality contradict the promise of future life?
The two predicates refer to different times. Their coexistence rules out the proposed inference from present death to permanent death. -/
theorem times (present deadNow aliveLater : Prop) (here : present)
    (mortal : present → deadNow) (promise : present → aliveLater) :
    ¬ (deadNow → ¬ aliveLater) :=
  fun permanent => permanent (mortal here) (promise here)

/-! Rom.8.12 Rom.8.13 | paul | Why reject an obligation to follow the flesh?
The practical premise is that a duty to live this way would be compatible with the promised life. Death here excludes that life. -/
theorem debt (duty follows dies lives : Prop) (fatal : follows → dies)
    (exclusive : dies → ¬ lives) (compatible : duty → follows ∧ lives) : ¬ duty :=
  fun d => exclusive (fatal (compatible d).1) (compatible d).2

/-! Rom.8.14 Rom.8.15 Rom.8.16 Rom.8.17 | paul jesus | Where does suffering enter the inheritance argument?
Paul offers guidance and testimony as routes to recognizing sonship. The suffering condition is attached to shared glory. -/
theorem heirs (led witness child heir suffers glory : Prop)
    (guidance : led → child) (testimony : witness → child)
    (inheritance : child → heir) (together : child → suffers → glory)
    (evidence : led ∨ witness) : heir ∧ (suffers → glory) := by
  have son := evidence.elim guidance testimony
  exact ⟨inheritance son, together son⟩

/-! Rom.8.18 Rom.8.19 Rom.8.20 Rom.8.21 Rom.8.22 Rom.8.23 | paul | Can groaning coexist with expectation of deliverance?
Treat creation and those awaiting adoption as two witnesses to present suffering with a future object of hope. No numerical scale for glory is assumed. -/
theorem waiting {α : Type} (groans expects : α → Prop) (creation faithful : α)
    (world : groans creation ∧ expects creation)
    (people : groans faithful ∧ expects faithful) :
    ¬ (∀ x, groans x → ¬ expects x) ∧ (expects creation ∧ expects faithful) :=
  ⟨fun excludes => excludes creation world.1 world.2, world.2, people.2⟩

/-! Rom.8.24 Rom.8.25 | paul | Why does hoping imply patient waiting?
Apply the exclusion of sight to the same object for which one hopes. -/
theorem patience (seen hope patient : Prop) (sight : seen → ¬ hope)
    (waitFor : hope → ¬ seen → patient) (h : hope) : ¬ seen ∧ patient := by
  have unseen : ¬ seen := fun s => sight s h
  exact ⟨unseen, waitFor h unseen⟩

/-! Rom.8.26 Rom.8.27 | paul | Does ignorance of how to pray prevent the request being known?
The one praying and the one searching hearts have distinct knowledge. Intercession supplies the intervening step. -/
theorem intercession (knowHow asked known : Prop) (weakness : ¬ knowHow)
    (help : asked) (search : asked → known) : ¬ (known → knowHow) :=
  fun required => weakness (required (search help))

/-! Rom.8.28 Rom.8.29 Rom.8.30 | paul jesus | What follows along the chain from foreknowledge to glory?
The same individual is followed throughout. Love is supplied separately for verse 28. No converse of any link is assumed. -/
theorem chain {α : Type} (foreknown marked called justified glorified loves good : α → Prop)
    (a : ∀ x, foreknown x → marked x) (b : ∀ x, marked x → called x)
    (c : ∀ x, called x → justified x) (d : ∀ x, justified x → glorified x)
    (e : ∀ x, loves x → called x → good x) (p : α) (f : foreknown p) (l : loves p) :
    good p ∧ glorified p := by
  have call := b p (a p f)
  exact ⟨e p l call, d p (c p call)⟩

/-! Rom.8.31 Rom.8.32 | paul jesus | What is the force of the greater gift?
The comparison assumes that giving the Son entails willingness to give each lesser gift in the scope of the promise. -/
theorem gifts {α : Type} (son : Prop) (promised given : α → Prop)
    (greater : son) (comparison : son → ∀ x, promised x → given x) :
    ¬ ∃ x, promised x ∧ ¬ given x := by
  rintro ⟨x, h, no⟩
  exact no (comparison greater x h)

/-! Rom.8.33 Rom.8.34 | paul jesus | Can an accusation secure condemnation under the two stated defenses?
Distinguish making an accusation from prevailing. The closing premise expresses the authority attributed to justification and intercession together. -/
theorem defense (justified intercedes prevails : Prop) (j : justified) (i : intercedes)
    (success : prevails → ¬ justified ∨ ¬ intercedes) : ¬ prevails :=
  fun p => (success p).elim (fun h => h j) (fun h => h i)

/-! Rom.8.35 Rom.8.36 Rom.8.37 Rom.8.38 Rom.8.39 | paul jesus | How does the final catch-all extend the list of adversities?
The closing phrase covers every remaining creature in the domain. Victory means that the trial fails to separate, even where suffering occurs. -/
theorem separation {α : Type} (listed other separates : α → Prop)
    (scope : ∀ x, listed x ∨ other x) (victory : ∀ x, listed x → ¬ separates x)
    (rest : ∀ x, other x → ¬ separates x) : ¬ ∃ x, separates x := by
  rintro ⟨x, h⟩
  exact ((scope x).elim (victory x) (rest x)) h

end Bible.Romans
