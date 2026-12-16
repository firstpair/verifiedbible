namespace Bible.Thessalonica

/-! 1Th.1.7 1Th.1.8 | paul | Why does the letter say there is no need to repeat the news?
The account moves from two named regions to every place in view. Given that reach, a place in the audience still needing the first report would contradict the claim. -/
theorem report (Place : Type) (audience heard : Place → Prop)
    (spread : ∀ p, audience p → heard p) : ¬ ∃ p, audience p ∧ ¬ heard p := by
  rintro ⟨p,a,h⟩
  exact h (spread p a)

/-! 1Th.2.7 2Th.3.8 2Th.3.9 | paul | Does working without support imply the absence of a right to it?
The letters distinguish a possible claim on the community from the decision to work and set an example. Keeping the right while declining support refutes the inference from nonuse to lack of entitlement. -/
theorem support (entitled used : Prop) (right : entitled) (choice : ¬ used) :
    ¬ (¬ used → ¬ entitled) := by exact fun h => h choice right

/-! 1Th.2.13 1Th.4.1 1Th.4.6 1Th.4.8 | paul | Why does the warning extend beyond the messenger?
The audience received the teaching as coming from God. The practical instructions include fair dealing. If rejecting this instruction rejects its source, refusing the rule about a brother cannot be dismissed as disagreement only with its bearer. -/
theorem authority (rejectRule rejectTeaching rejectSource : Prop)
    (part : rejectRule → rejectTeaching) (origin : rejectTeaching → rejectSource) :
    rejectRule → rejectSource := by exact fun h => origin (part h)

/-! 1Th.3.5 1Th.3.6 1Th.3.7 1Th.3.8 | paul timothy | How does Timothy’s news answer the worry about wasted labor?
The inquiry begins with uncertainty. Timothy reports faith and love. Grant the letter’s link between continued faith and consolation. Consolation can then coexist with the distress the writers still report. -/
theorem news (faith love comfort distress : Prop) (message : faith ∧ love)
    (relief : faith → comfort) (hardship : distress) : comfort ∧ distress := by
  exact ⟨relief message.1,hardship⟩

/-! 1Th.4.12 1Th.4.13 1Th.4.14 1Th.4.15 1Th.4.16 1Th.4.17 | paul | Can the living precede those who have died?
The reassurance concerning those asleep includes an ordering claim. The dead rise first, then both groups gather together. Count rising and gathering separately. A common meeting is consistent with a prior resurrection. -/
theorem gathering (rise deadMeet livingMeet : Nat) (first : rise < deadMeet)
    (together : livingMeet = deadMeet) : rise < livingMeet ∧ ¬ livingMeet < deadMeet := by omega

/-! 1Th.5.6 1Th.5.10 | paul | Does the call to watch make the promise depend on wakefulness?
The exhortation urges vigilance. The later purpose clause expressly includes both waking and sleeping. For this two-case reading, either premise gives the same promised end. -/
theorem wake (awake life : Prop) (a : awake → life) (b : ¬ awake → life) : life := by
  by_cases h : awake
  · exact a h
  · exact b h

/-! 2Th.1.3 2Th.1.4 | paul | Does praise for endurance require an end to persecution?
Thanksgiving concerns growing faith and mutual charity. The further commendation rests on endurance amid continuing trials. In the situation described, commendation and trials occur together. -/
theorem praise (faith charity endured trials : Prop) (thanks : faith ∧ charity)
    (report : endured ∧ trials) : (faith ∧ charity ∧ endured) ∧ trials := by
  exact ⟨⟨thanks.1,thanks.2,report.1⟩,report.2⟩

/-! 2Th.1.10 2Th.1.11 | paul | Why can the audience be included among those who believed?
The writers explicitly say the testimony was believed among the recipients. Any promise made to every believer therefore applies to them. The prayer for their calling follows that inclusion. -/
theorem audience (Person : Type) (heardBelieved included : Person → Prop)
    (promise : ∀ p, heardBelieved p → included p) (p : Person) (response : heardBelieved p) :
    included p := by exact promise p response

/-! 2Th.2.2 2Th.2.3 2Th.2.4 | paul | Can a report by itself establish that the day has arrived?
The warning makes revolt and revelation prior conditions. If either is absent, the proposed conclusion fails even if a report has circulated. The argument does not establish a date from the two conditions alone. -/
theorem day (arrived revolt revealed : Prop) (prior : arrived → revolt ∧ revealed)
    (missing : ¬ revolt ∨ ¬ revealed) : ¬ arrived := by
  intro h
  exact missing.elim (fun a => a (prior h).1) (fun b => b (prior h).2)

/-! 2Th.2.10 2Th.2.11 | paul | Which step connects refusal with believing a lie?
The letter puts the operation of error between the refusal to receive truth and belief in falsehood. Read the sequence in that direction. No converse about the cause of every mistake is assumed. -/
theorem sequence (refusal error belief : Prop) (a : refusal → error) (b : error → belief) :
    refusal → belief := by exact fun h => b (a h)

/-! 2Th.2.14 | paul | Does a teaching have to arrive by both speech and letter?
The charge applies to what the community learned by either means. Holding everything in their union is equivalent to holding each class, even if the two classes overlap. -/
theorem tradition (Teaching : Type) (spoken written hold : Teaching → Prop) :
    (∀ t, spoken t ∨ written t → hold t) ↔
    (∀ t, spoken t → hold t) ∧ (∀ t, written t → hold t) := by
  exact ⟨fun h => ⟨fun t s => h t (.inl s),fun t w => h t (.inr w)⟩,
    fun h t a => a.elim (h.1 t) (h.2 t)⟩

/-! 2Th.3.8 2Th.3.9 2Th.3.10 | paul | Is lack of work the same as unwillingness to work?
The example of labor leads to a rule whose premise is unwillingness. A willing person unable to work is a counterexample to substituting mere absence of work for refusal. -/
theorem willingness : ∃ willing able works : Prop,
    willing ∧ ¬ able ∧ (works → able) ∧ ¬ works ∧ ¬ (¬ works → ¬ willing) := by
  exact ⟨True,False,False,trivial,id,id,id,fun h => h id trivial⟩

/-! 2Th.3.14 2Th.3.15 | paul | Does withdrawing company entail treating someone as an enemy?
The instructions combine distance with correction as a brother. Applied together to the same case, they exclude an inference from distance to hostility. -/
theorem brother (disobeys distance enemy : Prop) (caseGiven : disobeys)
    (instruction : disobeys → distance ∧ ¬ enemy) : ¬ (distance → enemy) := by
  exact fun h => (instruction caseGiven).2 (h (instruction caseGiven).1)

end Bible.Thessalonica
