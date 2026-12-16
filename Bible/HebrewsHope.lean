namespace Bible.HebrewsHope

/-! Heb.8.1 Heb.8.3 | jesus | Why must there be something to offer?
The general description of the high priest’s office requires an offering. Apply it to the high priest just introduced. This determines existence without identifying the offering. -/
theorem offering {Person Gift : Type} (priest : Person → Prop) (offers : Person → Gift → Prop)
    (office : ∀ p, priest p → ∃ g, offers p g) (p : Person) (h : priest p) :
    ∃ gift, offers p gift := by exact office p h

/-! Heb.8.7 Heb.8.8 Heb.8.9 Heb.8.12 Heb.8.13 Jer.31.31 Jer.31.32 Jer.31.34 |  | What follows from announcing a second covenant?
Hebrews argues that a faultless first arrangement would have left no occasion to seek another. It quotes the announcement of a new covenant, with mercy promised after an earlier breach. The promise of mercy is preserved separately from the inference about the first arrangement. -/
theorem second (faultless sought mercy : Prop) (test : faultless → ¬ sought)
    (announcement : sought ∧ mercy) : ¬ faultless ∧ mercy := by
  exact ⟨fun f => test f announcement.1,announcement.2⟩

/-! Heb.9.15 Heb.9.16 Heb.9.17 | jesus | What does the testament analogy require?
In the analogy as presented, a testament lacks force while its maker lives. Its taking effect therefore excludes continued life in the case described. This is a reading of the argument in Hebrews. -/
theorem testament (living effective : Prop) (rule : living → ¬ effective)
    (active : effective) : ¬ living := by exact fun l => rule l active

/-! Heb.9.23 Heb.9.24 | jesus | Does a requirement for the copies settle what is needed for the originals?
The letter assigns different requirements to copies and heavenly things. Given its further identification of the place entered, the stronger requirement applies even if the first has been met. -/
theorem originals (heavenly firstMet betterRequired : Prop)
    (distinction : heavenly → betterRequired) (place : heavenly) :
    firstMet → betterRequired := by exact fun _ => distinction place

/-! Heb.10.1 Heb.10.2 Heb.10.3 Heb.10.4 |  | How does repetition count against complete cleansing?
The text argues that definitive cleansing would end consciousness of sin and so end repeated offerings. The annual reminder supplies evidence against that intermediate condition. -/
theorem repetition (clean clear ended : Prop)
    (once : clean → clear) (cease : clear → ended) (again : ¬ ended) :
    ¬ clear ∧ ¬ clean := by
  have reminder : ¬ clear := fun c => again (cease c)
  exact ⟨reminder,fun h => reminder (once h)⟩

/-! Heb.10.5 Heb.10.6 Heb.10.7 Heb.10.8 Heb.10.9 Heb.10.10 | jesus | Which step connects the quotation to a change of order?
The quotation contrasts former offerings with coming to do God’s will. The author interprets this as setting aside the first to establish the second. Make that reading a premise before drawing the conclusion. -/
theorem order (formerRejected willing firstRemoved nextEstablished : Prop)
    (quotation : formerRejected ∧ willing)
    (reading : formerRejected ∧ willing → firstRemoved ∧ nextEstablished) :
    nextEstablished ∧ firstRemoved := by exact (reading quotation).symm

/-! Heb.10.26 Heb.10.27 |  | How much of the warning rests on prior knowledge?
The warning couples deliberate wrongdoing with having received knowledge. If a sacrifice remains under that conditional, the conjunction cannot hold. This does not isolate either premise as the one that fails. -/
theorem deliberate (knows wilful remains : Prop)
    (warning : wilful ∧ knows → ¬ remains) (r : remains) :
    ¬ (knows ∧ wilful) := by exact fun h => warning h.symm r

/-! Heb.10.35 Heb.10.36 Heb.10.38 Heb.10.39 |  | How does the warning about withdrawal support perseverance?
Confidence is commended in view of its reward. Withdrawal and divine pleasure are presented as incompatible. Under that warning the latter rules out withdrawal, while the promise of reward retains its own condition. -/
theorem confidence (hold reward withdraw pleases : Prop)
    (encourage : hold → reward) (warning : withdraw → ¬ pleases) :
    hold ∧ pleases → reward ∧ ¬ withdraw := by
  exact fun h => ⟨encourage h.1,fun w => warning w h.2⟩

/-! Heb.11.5 Heb.11.6 Gen.5.24 | enoch | How does the testimony about Enoch support the inference to faith?
The testimony that Enoch pleased God precedes his translation. The next verse excludes pleasing God without faith. Use that exclusion with the testimony and keep the explanation for his absence separate. -/
theorem enoch (pleased faith translated found : Prop)
    (testimony : pleased) (necessary : ¬ faith → ¬ pleased)
    (taken : translated) (absence : translated → ¬ found) :
    ¬ ¬ faith ∧ ¬ found := by
  exact ⟨fun n => necessary n testimony,absence taken⟩

/-! Heb.11.13 Heb.11.14 Heb.11.15 Heb.11.16 | abraham | Does an opportunity to return prove a desire to return?
The conditional about the former homeland points from longing to opportunity. The text identifies a different country as the object of desire. Having time to return is compatible with preferring that other country. -/
theorem homeland : ∃ former time better : Prop,
    (former → time) ∧ time ∧ better ∧ ¬ former := by
  exact ⟨False,True,True,fun _ => True.intro,True.intro,True.intro,id⟩

/-! Heb.11.23 Exo.2.2 | moses | What duration does the retelling preserve?
Both accounts give three months for the concealment of Moses. Agreement on that duration leaves the letter’s additional account of the parents’ attitude as a distinct claim. -/
theorem months (exodus hebrews : Nat) (a : exodus = 3) (b : hebrews = 3) :
    exodus = hebrews ∧ 0 < hebrews := by omega

/-! Heb.12.1 Heb.12.2 Heb.12.12 Heb.12.13 | jesus | Why does endurance include help for the weak?
The witnesses motivate the appeal to run with patience. The later instructions call for strengthening what is weak and making paths straight. Preserve these duties alongside personal endurance. -/
theorem race (witnesses endure strengthen straight : Prop)
    (appeal : witnesses → endure) (care : endure → strengthen ∧ straight)
    (w : witnesses) : endure ∧ straight := by
  have e := appeal w
  exact ⟨e,(care e).2⟩

/-! Heb.12.15 Heb.12.16 Heb.12.17 Gen.25.33 Gen.25.34 | esau | Why can a single exchange matter to a warning about lasting loss?
The example joins the sale for one meal to a later unsuccessful attempt to obtain the blessing. A later desire alone cannot guarantee recovery in the face of that example. -/
theorem esau (sold desired recovered : Prop) (trade : sold)
    (later : desired ∧ ¬ recovered) : sold ∧ ¬ (desired → recovered) := by
  exact ⟨trade,fun h => later.2 (h later.1)⟩

/-! Heb.12.18 Heb.12.19 Heb.12.20 Heb.12.21 |  | How broad is the restriction at the mountain?
The passage treats even an animal as subject to the boundary. If a creature is covered whenever it touches the mountain, exemption under that premise rules out contact in the animal case. -/
theorem boundary (animal contact covered : Prop) (rule : animal ∧ contact → covered)
    (a : animal) : ¬ covered → ¬ contact := by exact fun n c => n (rule ⟨a,c⟩)

/-! Heb.12.25 Heb.12.26 Heb.12.27 Heb.12.28 |  | What additional premise carries the warning from earth to heaven?
The earlier consequence alone cannot establish the later warning. Supply the author’s comparison of responsibility explicitly. The appeal to grateful service rests on the further claim about an enduring kingdom. -/
theorem warning (earthlyAccountable refuse escape kingdom serve : Prop)
    (earlier : earthlyAccountable) (comparison : earthlyAccountable → refuse → ¬ escape)
    (gratitude : kingdom → serve) : (escape → ¬ refuse) ∧ (kingdom → serve) := by
  exact ⟨fun e r => comparison earlier r e,gratitude⟩

/-! Heb.13.3 |  | Must a reader be imprisoned to remember prisoners?
The appeal to shared bodily vulnerability extends concern to readers outside prison. Apply it to a reader who is free while preserving the distinction between the reader and the prisoner. -/
theorem remember (free vulnerable duty : Prop) (shared : vulnerable)
    (appeal : vulnerable → duty) (f : free) : free ∧ duty := by exact ⟨f,appeal shared⟩

/-! Heb.13.5 Heb.13.6 Heb.13.15 Heb.13.16 | jesus | Does spoken praise exhaust the response?
Confidence in help answers fear. The later appeal to offer praise also calls for generosity. Under both duties a response lacking generosity falls short even if praise is present. -/
theorem response (help fear adequate praise share : Prop)
    (assurance : help → ¬ fear) (duties : adequate → praise ∧ share) :
    help ∧ ¬ share → ¬ fear ∧ ¬ adequate := by
  exact fun h => ⟨assurance h.1,fun a => h.2 (duties a).2⟩

/-! Heb.13.23 | timothy | Does Timothy’s release guarantee a joint visit?
The report of release is unconditional. The prospect of visiting together depends on his coming soon. A delayed arrival and no joint visit are compatible with both statements. -/
theorem visit : ∃ released soon together : Prop,
    released ∧ (soon → together) ∧ ¬ together := by
  exact ⟨True,False,False,True.intro,id,id⟩

end Bible.HebrewsHope
