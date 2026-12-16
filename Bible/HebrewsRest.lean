namespace Bible.HebrewsRest

/-! Heb.1.8 Heb.1.9 | jesus | What reasons does the quotation give for anointing?
The address to the Son joins love of justice and hatred of iniquity. Apply its explanation to both traits together, leaving open whether either alone suffices. -/
theorem anoint (love hate anointed : Prop) (reason : love ∧ hate → anointed)
    (l : love) (h : hate) : anointed := by exact reason ⟨l,h⟩

/-! Heb.2.1 Heb.2.2 Heb.2.3 Heb.2.4 | jesus | What makes the warning about neglect an argument from the lesser to the greater?
The earlier message carried consequences. Hebrews treats the later announcement as at least as binding and describes its confirmation. State the comparison explicitly before ruling out escape in the case of neglect. -/
theorem greater (earlier confirmed binding neglect escape : Prop)
    (record : earlier) (witness : confirmed)
    (comparison : earlier ∧ confirmed → binding) (warning : binding ∧ neglect → ¬ escape) :
    escape → ¬ neglect := by
  exact fun e n => warning ⟨comparison ⟨record,witness⟩,n⟩ e

/-! Heb.2.14 Heb.2.15 Heb.2.16 Heb.2.17 Heb.2.18 | jesus | How does sharing the human condition enter the account of priesthood?
The passage ties shared flesh and blood to likeness and describes the experience of suffering as a ground for helping others. The model keeps the priestly purpose distinct from the capacity to help. -/
theorem likeness (shares likeOthers priestlyAim suffered helps : Prop)
    (solidarity : shares → likeOthers) (purpose : likeOthers → priestlyAim)
    (experience : suffered → helps) : shares ∧ suffered → priestlyAim ∧ helps := by
  exact fun h => ⟨purpose (solidarity h.1),experience h.2⟩

/-! Heb.3.1 Heb.3.5 Heb.3.6 Heb.3.14 | jesus moses | How do the two appeals to perseverance fit together?
Moses is described as a servant and Christ as Son. The letter attaches conditions both to belonging to the house and to sharing in Christ. Preserve both formulations without assuming that the two conditions mean exactly the same thing. -/
theorem confidence (hope firm house share : Prop) (a : hope → house)
    (b : firm → share) : (hope ∧ firm → house ∧ share) ∧ (¬ house → ¬ hope) := by
  exact ⟨fun h => ⟨a h.1,b h.2⟩,fun n h => n (a h)⟩

/-! Heb.3.7 Heb.3.8 Heb.3.12 Heb.3.13 Heb.3.15 |  | Does hearing the warning imply obedience?
The recurring appeal to heed the voice today asks hearers to resist hardening. Hearing and being under an obligation can coincide with failure to obey. -/
theorem today : ∃ hear duty hard : Prop, (hear → duty) ∧ hear ∧ hard := by
  exact ⟨True,True,True,id,True.intro,True.intro⟩

/-! Heb.3.11 Heb.3.16 Heb.3.17 Heb.3.18 Heb.3.19 Heb.4.3 Heb.4.5 |  | Why read the unfinished oath formula as exclusion from rest?
The later question identifies those barred by the oath, and the conclusion attributes their failure to unbelief. In the case described, hearing the message therefore fails as a sufficient condition for entry. -/
theorem oath (heard unbelief enters : Prop) (h : heard) (u : unbelief)
    (exclusion : unbelief → ¬ enters) : ¬ (heard → enters) := by
  exact fun all => exclusion u (all h)

/-! Heb.4.1 Heb.4.2 Heb.4.6 Heb.4.11 |  | Can the promise remain open after the first hearers failed to enter?
The letter says that some remain to enter. If the earlier group did not enter, a witness to the remaining promise must lie outside that group. This gives a reason to distinguish the promise from its reception. -/
theorem remaining {Person : Type} (first enters : Person → Prop)
    (promise : ∃ p, enters p) (failed : ∀ p, first p → ¬ enters p) :
    ∃ p, enters p ∧ ¬ first p := by
  obtain ⟨p,h⟩ := promise
  exact ⟨p,h,fun f => failed p f h⟩

/-! Heb.4.7 Heb.4.8 Heb.4.9 Heb.4.10 | joshua david | Why does a later “today” matter for Joshua’s rest?
The Douay name Jesus in verse 8 refers here to Joshua. The argument supposes that final rest under Joshua would exclude a later invitation. David’s later invitation contradicts that supposition. A separate premise connects the continuing invitation to the promised rest. -/
theorem laterDay (finalRest later remains : Prop)
    (test : finalRest → ¬ later) (invitation : later)
    (interpretation : later → remains) : ¬ finalRest ∧ remains := by
  exact ⟨fun f => test f invitation,interpretation invitation⟩

/-! Heb.4.14 Heb.4.15 Heb.4.16 | jesus | How do the two exhortations relate to the high priest?
The passage calls for holding fast in view of the high priest’s passage through the heavens. It appeals to his sympathy as grounds for approaching confidently. The conclusions concern what is urged. -/
theorem approach (priest sympathy hold approachBoldly : Prop)
    (a : priest → hold) (b : priest ∧ sympathy → approachBoldly)
    (p : priest) (s : sympathy) : hold ∧ approachBoldly := by
  exact ⟨a p,b ⟨p,s⟩⟩

/-! Heb.5.1 Heb.5.2 Heb.5.3 |  | What two consequences follow from the human priest’s own weakness?
The text connects weakness to compassion and to the need to offer for himself as well as for others. Apply both consequences to the same priest. -/
theorem weakness (frail compassion own others : Prop)
    (capacity : frail → compassion) (duty : frail → own ∧ others) (f : frail) :
    compassion ∧ own ∧ others := by exact ⟨capacity f,duty f⟩

/-! Heb.5.11 Heb.5.12 Heb.5.13 Heb.5.14 |  | Does time spent learning establish readiness to teach?
The writer contrasts the time already available with a renewed need for elementary instruction. Under the stated assessment of readiness, this audience supplies a counterexample to elapsed time alone. -/
theorem learners (elapsed needsBasics ready : Prop) (time : elapsed)
    (report : needsBasics) (test : needsBasics → ¬ ready) :
    ¬ (elapsed → ready) := by exact fun h => test report (h time)

/-! Heb.6.12 Heb.6.13 Heb.6.14 Heb.6.15 Heb.6.16 Heb.6.17 Heb.6.18 Heb.6.19 Gen.22.16 Gen.22.17 | abraham | Why does the ordinary appeal to a greater witness change in Abraham’s case?
Genesis records the oath by oneself and the promise of blessing. Hebrews explains the contrast with human practice by excluding a greater witness. Given the letter’s alternatives, that exclusion forces the self-oath. Its role in confirming the promise supplies the next step toward the image of hope. -/
theorem witness {Person : Type} (speaker : Person) (greater : Person → Person → Prop)
    (swearsBy : Person → Prop) (assurance : Prop)
    (choice : swearsBy speaker ∨ ∃ p, greater p speaker ∧ swearsBy p)
    (noneGreater : ∀ p, ¬ greater p speaker)
    (confirmation : swearsBy speaker → assurance) :
    swearsBy speaker ∧ assurance := by
  have self : swearsBy speaker := by
    rcases choice with s | ⟨p,g,_⟩
    · exact s
    · exact False.elim (noneGreater p g)
  exact ⟨self,confirmation self⟩

/-! Heb.7.15 Heb.7.16 Heb.7.17 Heb.7.18 Heb.7.19 | melchizedek jesus | What is replaced and what permits the approach?
The passage contrasts the weakness of the former command with a better hope. Treat the reason for setting the command aside and the means of drawing near as distinct claims. -/
theorem change (weak aside better near : Prop)
    (reason : weak → aside) (access : better → near) :
    weak ∧ better → aside ∧ near := by exact fun h => ⟨reason h.1,access h.2⟩

/-! Heb.7.20 Heb.7.21 Heb.7.22 | jesus | Can a single rule about appointment by oath describe both cases?
The comparison supplies one appointment with an oath and an earlier appointment without one. These witnesses rule out either uniform account. -/
theorem appointments {Person : Type} (oath : Person → Prop) (a b : Person)
    (newer : oath a) (earlier : ¬ oath b) :
    a ≠ b ∧ ¬ (∀ p, oath p) ∧ ¬ (∀ p, ¬ oath p) := by
  exact ⟨fun eq => earlier (eq ▸ newer), fun h => earlier (h b), fun h => h a newer⟩

/-! Heb.7.23 Heb.7.24 Heb.7.25 | jesus | What makes a successor necessary in the comparison?
Death prevents the earlier priests from continuing. The contrast with continued intercession depends on the permanence ascribed to Jesus. The model separates that permanence from the interruption of an earlier office. -/
theorem succession (dies interrupted remains intercedes : Prop)
    (limit : dies → interrupted) (continuity : remains → intercedes)
    (d : dies) (r : remains) : interrupted ∧ intercedes := by
  exact ⟨limit d,continuity r⟩

end Bible.HebrewsRest
