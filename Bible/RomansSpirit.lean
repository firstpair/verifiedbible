import Bible.Catalog
import Bible.Romans

namespace Bible.RomansSpirit

/-! Rom.8.1 Rom.8.2 Rom.8.33 Rom.8.34 | jesus | How do the two defenses against condemnation fit together?
The opening invokes release in Jesus. The later questions invoke justification and his intercession. Applying the chapter’s two arguments to a single hearer gives two routes to the same negative conclusion. Either route suffices when its own conditions hold. -/
theorem twoDefences (inPerson intercedes : Talmud.Person → Prop)
    (walks freed condemned justified : Prop)
    (deliver : inPerson Catalog.jesus → walks → freed)
    (effect : freed → ¬ condemned)
    (success : condemned → ¬ justified ∨ ¬ intercedes Catalog.jesus) :
    (inPerson Catalog.jesus ∧ walks) ∨ (justified ∧ intercedes Catalog.jesus) → ¬ condemned := by
  rintro (person | ⟨j,i⟩)
  · exact Romans.release _ _ _ _ deliver effect person
  · exact Romans.defense _ _ _ j i success

/-! Rom.8.9 Rom.8.10 Rom.8.11 | jesus | Which premise allows the promise about the body to apply to a person who belongs to Jesus?
The absence clause rules out belonging without the Spirit of Christ. Identifying the indwelling in that clause with that of the Spirit of the one who raised Jesus makes the connection explicit. Given present mortality, future life need not be excluded. The model applies both conclusions of the earlier reading to the same person. -/
theorem life (belongs raisedFromDead dwellingOf : Talmud.Person → Prop)
    (spiritual flesh mortal future : Prop)
    (member : belongs Catalog.jesus)
    (absence : ¬ dwellingOf Catalog.jesus → ¬ belongs Catalog.jesus)
    (orientation : dwellingOf Catalog.jesus → spiritual ∧ ¬ flesh)
    (resurrection : raisedFromDead Catalog.jesus)
    (promise : raisedFromDead Catalog.jesus → dwellingOf Catalog.jesus → future)
    (now : mortal) : spiritual ∧ ¬ flesh ∧ mortal ∧ future := by
  obtain ⟨s,f,r⟩ := Romans.indwelling _ _ _ _ _ orientation absence (promise resurrection) member
  exact ⟨s,f,now,r⟩

/-! Rom.8.14 Rom.8.15 Rom.8.16 Rom.8.17 Rom.8.18 | jesus | What does the expectation of glory add to the evidence of adoption?
Either guidance or testimony supports sonship. The chapter’s inheritance argument keeps the condition about suffering with Jesus attached to glory. Adding that condition obtains both inheritance and shared glory. No numerical value for present sufferings is needed. -/
theorem jointHeirs (led witness child heir : Prop)
    (suffersWith gloryWith : Talmud.Person → Prop)
    (guidance : led → child)
    (testimony : witness → child)
    (inheritance : child → heir)
    (together : child → suffersWith Catalog.jesus → gloryWith Catalog.jesus)
    (evidence : led ∨ witness)
    (trial : suffersWith Catalog.jesus) : heir ∧ gloryWith Catalog.jesus := by
  obtain ⟨h,conditional⟩ := Romans.heirs _ _ _ _ _ _ guidance testimony inheritance together evidence
  exact ⟨h,conditional trial⟩

/-! Rom.8.35 Rom.8.36 Rom.8.37 Rom.8.38 Rom.8.39 Psa.43.22 | jesus | How can the sheep in the psalm suffer and still fit the assurance in Romans?
Paul cites the image of people counted as sheep for slaughter among the trials that cannot separate them from love in Jesus. The chapter’s argument covers the named trials and remaining creatures. Taking the suffering in the citation as a witness therefore gives an actual trial without separation. -/
theorem sheep (listed other endured : Nat → Prop)
    (separatesFrom : Nat → Talmud.Person → Prop)
    (slaughter : Nat)
    (psalm : endured slaughter)
    (scope : ∀ t, listed t ∨ other t)
    (listedTrials : ∀ t, listed t → ¬ separatesFrom t Catalog.jesus)
    (others : ∀ t, other t → ¬ separatesFrom t Catalog.jesus) :
    ∃ t, endured t ∧ ¬ separatesFrom t Catalog.jesus := by
  have none := Romans.separation listed other (fun t => separatesFrom t Catalog.jesus) scope listedTrials others
  exact ⟨_,psalm,fun h => none ⟨slaughter,h⟩⟩

end Bible.RomansSpirit
