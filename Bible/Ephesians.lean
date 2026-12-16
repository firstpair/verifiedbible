namespace Bible.Ephesians

/-! Eph.1.15 Eph.1.16 Eph.1.17 | paul jesus | Does the report of faith and love end the need for prayer?
Paul gives thanks for what he has heard and still asks for wisdom. The two responses to the report rule out treating thanksgiving as the end of intercession. -/
theorem thanksgiving (report thanks asks : Prop) (heard : report)
    (response : report → thanks ∧ asks) : thanks ∧ ¬ (thanks → ¬ asks) := by
  obtain ⟨t,a⟩ := response heard
  exact ⟨t,fun endPrayer => endPrayer t a⟩

/-! Eph.2.11 Eph.2.12 Eph.2.13 Eph.2.17 Eph.2.18 Eph.2.19 | paul jesus | How can those once far away now belong to the household?
Both groups have access through one Spirit. Paul draws a conclusion about present citizenship without erasing the earlier description of alienation. Keep the earlier and later statuses separate. -/
theorem household (onceFar near access citizen outsider : Prop)
    (past : onceFar) (brought : onceFar → near) (entry : near → access)
    (recognition : access → citizen) (status : citizen → ¬ outsider) :
    onceFar ∧ citizen ∧ ¬ outsider := by
  have c := recognition (entry (brought past))
  exact ⟨past,c,status c⟩

/-! Eph.3.1 Eph.3.2 Eph.3.3 Eph.3.4 Eph.3.5 Eph.3.6 | paul jesus | What can readers learn about the Gentiles from Paul’s account?
Grant the stated condition about hearing of the commission and the act of reading. The account describes joint inheritance, membership and participation. Knowing one of these claims alone is not used to derive the others. -/
theorem readers (heard readText understands heirs members partners : Prop)
    (account : heard ∧ readText → understands)
    (content : understands → heirs ∧ members ∧ partners) (h : heard) :
    readText → heirs ∧ partners := by
  intro r
  obtain ⟨a,_,b⟩ := content (account ⟨h,r⟩)
  exact ⟨a,b⟩

/-! Eph.3.13 Eph.3.14 Eph.3.15 Eph.3.16 Eph.3.17 | paul jesus | Does the request for courage guarantee that nobody will faint?
Paul asks his readers to take courage in his imprisonment and prays for inner strength. Two requests can both be made without a report of their fulfilment. -/
theorem courage : ∃ appeal prayer fulfilled : Prop, appeal ∧ prayer ∧ ¬ fulfilled := by
  exact ⟨True,True,False,True.intro,True.intro,id⟩

/-! Eph.4.1 Eph.4.2 Eph.4.3 | paul | Can conduct fit the calling while abandoning the effort to keep peace?
Paul specifies patience with one another and diligence for unity. Under those requirements, failure in either respect defeats the claim of worthy conduct. -/
theorem calling (worthy patient diligent : Prop) (marks : worthy → patient ∧ diligent) :
    ¬ patient ∨ ¬ diligent → ¬ worthy := by
  exact fun h w => h.elim (fun n => n (marks w).1) (fun n => n (marks w).2)

/-! Eph.4.7 Eph.4.8 Eph.4.9 Eph.4.10 Psa.67.19 | paul jesus | Does ascent alone imply a prior descent?
Paul reads the person ascending as the very one who first descended. This interpretive premise supplies the order. The psalm speaks of receiving gifts where the letter speaks of giving them, so the proof does not equate those actions. -/
theorem ascent {Person : Type} (ascends descends : Person → Nat → Prop)
    (reading : ∀ p t, ascends p t → ∃ s, s < t ∧ descends p s)
    (p : Person) (t : Nat) (up : ascends p t) :
    0 < t ∧ ∃ s, descends p s ∧ ascends p t ∧ s < t := by
  obtain ⟨s,prior,d⟩ := reading p t up
  exact ⟨by omega,s,d,up,prior⟩

/-! Eph.4.11 Eph.4.12 Eph.4.13 Eph.4.14 Eph.4.15 Eph.4.16 | paul jesus | What would being swept along by every wind show about maturity?
The image describes instability under changing teaching. Model maturity as excluding that instability. Being tossed then counts against maturity, but mere stillness does not prove growth. -/
theorem winds (mature tossed : Prop) (aim : mature → ¬ tossed) :
    (tossed → ¬ mature) ∧ (∃ grown drifting : Prop, (grown → ¬ drifting) ∧ ¬ drifting ∧ ¬ grown) := by
  exact ⟨fun t m => aim m t,False,False,fun _ => id,id,id⟩

/-! Eph.4.17 Eph.4.18 Eph.4.19 | paul | How does the letter connect hardness with estrangement?
The description traces ignorance to hardness and alienation to ignorance. Following the chain also shows what the absence of alienation would rule out under these premises. -/
theorem estrangement (hard ignorant alienated : Prop) (cause : hard → ignorant)
    (effect : ignorant → alienated) :
    (hard → alienated) ∧ (¬ alienated → ¬ hard) := by
  exact ⟨fun h => effect (cause h),fun n h => n (effect (cause h))⟩

/-! Eph.4.20 Eph.4.21 Eph.4.22 Eph.4.23 Eph.4.24 | paul jesus | Does putting off the old life exhaust the teaching?
Under the condition that the readers heard and were taught, the instruction includes both removal and renewal. Retaining only the first instruction loses the call to put on the new life. -/
theorem renewal (heard taught remove renew putOn : Prop)
    (lesson : heard ∧ taught → remove ∧ renew ∧ putOn) (h : heard) :
    taught → remove ∧ putOn := by
  intro t
  have result := lesson ⟨h,t⟩
  exact ⟨result.1,result.2.2⟩

/-! Eph.4.32 Eph.5.1 Eph.5.2 | paul jesus | Which examples give content to the call to imitate?
The preceding appeal invokes forgiveness. The following appeal invokes Christ’s love. A reading that drops either fails to retain both examples. -/
theorem imitation (imitate forgive love : Prop) (before : imitate → forgive)
    (after : imitate → love) : imitate → forgive ∧ love := by
  exact fun i => ⟨before i,after i⟩

/-! Eph.5.5 Eph.5.6 Eph.5.7 Eph.5.8 Eph.5.11 | paul | Can persuasive assurances remove the warning against participation?
The warning rests on the conduct in question. Even if someone offers empty reassurances, the stated ground for refusing participation remains. -/
theorem warning (conduct judgment avoid assurances : Prop) (risk : conduct → judgment)
    (response : judgment → avoid) : conduct ∧ assurances → avoid := by
  exact fun h => response (risk h.1)

/-! Eph.5.13 Eph.5.14 | paul jesus | What does the summons to awaken promise?
Apply the promise to the combined response of waking and arising. If illumination is absent, that combination cannot hold under the conditional. -/
theorem awake (wake rise light : Prop) (promise : wake ∧ rise → light) :
    ¬ light → wake → ¬ rise := by exact fun n w r => n (promise ⟨w,r⟩)

/-! Eph.5.15 Eph.5.16 Eph.5.17 | paul | What does careful use of time require in these days?
The description of the days motivates care. Read the two instructions about opportunity and understanding as requirements of that care, without inferring that the readers already fulfil them. -/
theorem time (evil care useTime discern : Prop) (reason : evil → care)
    (duties : care → useTime ∧ discern) : evil → useTime ∧ discern := by
  exact fun e => duties (reason e)

/-! Eph.5.21 Eph.5.22 Eph.5.23 Eph.5.24 Eph.5.25 | paul jesus | Which parts of the comparison address different people?
The letter invokes the church’s relation to Christ in the instruction to wives and Christ’s self-giving in the instruction to husbands. State each analogy separately. Neither instruction licenses inferring that its recipient has complied. -/
theorem comparison (churchResponds christGives wivesDuty husbandsDuty : Prop)
    (first : churchResponds → wivesDuty) (second : christGives → husbandsDuty) :
    churchResponds ∧ christGives → wivesDuty ∧ husbandsDuty := by
  exact fun h => ⟨first h.1,second h.2⟩

/-! Eph.5.28 Eph.5.29 Eph.5.30 Eph.5.31 Eph.5.32 Gen.2.24 | paul jesus | How does the one-flesh citation support care?
The letter applies the image of one flesh to the instruction to care for a spouse as for oneself. Keep the application to marriage distinct from the further reading about Christ and the church. -/
theorem oneFlesh (joined oneBody care members churchReading : Prop)
    (citation : joined → oneBody) (application : oneBody → care)
    (further : members → churchReading) : (joined → care) ∧ (members → churchReading) := by
  exact ⟨fun j => application (citation j),further⟩

/-! Eph.6.5 Eph.6.6 Eph.6.7 Eph.6.8 Eph.6.9 | paul | Does social status restrict the stated rule of recompense?
The text explicitly covers both bond and free. Apply the corresponding branch to each person. The conclusion concerns recompense and makes no claim about the legitimacy of the social arrangement. -/
theorem recompense {Person : Type} (bond free good receives : Person → Prop)
    (a : ∀ p, bond p → good p → receives p) (b : ∀ p, free p → good p → receives p) :
    ∀ p, bond p ∨ free p → good p → receives p := by
  exact fun p h => h.elim (a p) (b p)

/-! Eph.6.13 Eph.6.14 Eph.6.15 | paul | Which virtues belong together in the appeal to stand?
Paul’s metaphor names truth, justice and readiness for the gospel of peace. Under that description, truth without justice fails the combined requirement. -/
theorem standFirm (ready truth justice peace : Prop)
    (description : ready → truth ∧ justice ∧ peace) : truth ∧ ¬ justice → ¬ ready := by
  exact fun h r => h.2 (description r).2.1

/-! Eph.6.18 Eph.6.19 Eph.6.20 | paul | Do chains end the role of ambassador?
Paul describes himself as both bound and commissioned and asks for bold speech. The two reported facts refute an inference from confinement to the end of his commission. -/
theorem ambassador (bound commissioned : Prop) (chains : bound) (office : commissioned) :
    ¬ (bound → ¬ commissioned) := by exact fun h => h chains office

end Bible.Ephesians
