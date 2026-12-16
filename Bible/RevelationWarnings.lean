namespace Bible.RevelationWarnings

/-! Rev.1.7 | jesus | Does the particular mention of those who pierced him limit the scope of the vision?
The wording includes every eye and then singles out a group. Apply the universal statement both inside and outside the named group. -/
theorem eyes {Person : Type} (pierced sees : Person → Prop) (all : ∀ p, sees p)
    (p : Person) : (pierced p → sees p) ∧ (¬ pierced p → sees p) := by
  exact ⟨fun _ => all p,fun _ => all p⟩

/-! Rev.1.19 |  | Would a record confined to what is present fulfil the entire instruction?
The command includes things seen, present matters and what is to come. Omitting the last category fails the combined requirement even if the present is recorded. -/
theorem record (seen present future complete : Prop)
    (scope : complete → seen ∧ present ∧ future) :
    present ∧ ¬ future → ¬ complete := by exact fun h c => h.2 (scope c).2.2

/-! Rev.2.1 Rev.2.4 Rev.2.5 | ephesus | Does the warning about the lampstand announce unconditional removal?
The complaint concerns abandoned love. Under the warning, failure to repent brings removal. Keeping the lampstand therefore rules out continued refusal under this condition. Repentance alone is not asserted to settle every outcome. -/
theorem lamp (repent removed : Prop) (warning : ¬ repent → removed) :
    ¬ removed → ¬ ¬ repent := by exact fun kept refusal => kept (warning refusal)

/-! Rev.2.12 Rev.2.14 Rev.2.15 Rev.2.16 | pergamum balaam balak | Does the accusation at Pergamum apply to every member?
The address names people holding the teaching associated with Balaam. The community receives the summons to repent. A warning to the whole community and the presence of some adherents can coexist with a nonadherent. -/
theorem adherents : ∃ holds warned : Bool → Prop,
    (∃ p, holds p) ∧ (∀ p, warned p) ∧ ¬ (∀ p, holds p) := by
  exact ⟨fun p => p = true,fun _ => True,⟨true,rfl⟩,fun _ => True.intro,
    fun h => Bool.noConfusion (h false)⟩

/-! Rev.2.18 Rev.2.20 Rev.2.21 Rev.2.22 | thyatira jezabel-thyatira | Does the teacher’s refusal decide the response of her associates?
The passage distinguishes the figure called Jezabel from those who join her. The warning about their conduct includes their own condition of repentance. Apply it to a participant without identifying that participant’s will with hers. -/
theorem associates (participates repents trouble : Prop)
    (warning : participates ∧ ¬ repents → trouble) (p : participates) :
    ¬ trouble → ¬ ¬ repents := by exact fun n r => n (warning ⟨p,r⟩)

/-! Rev.3.1 Rev.3.4 | sardis | Can a verdict about Sardis be transferred to everyone there?
The few with unstained garments are witnesses against the universal claim that all are stained. Apply the promise of walking in white to a member of that same group. -/
theorem garments {Person : Type} (stained white : Person → Prop)
    (few : ∃ p, ¬ stained p) (promise : ∀ p, ¬ stained p → white p) :
    (∃ p, white p) ∧ ¬ (∀ p, stained p) := by
  obtain ⟨p,h⟩ := few
  exact ⟨⟨p,promise p h⟩,fun all => h (all p)⟩

/-! Rev.3.7 Rev.3.8 Rev.3.10 | philadelphia | Does little strength preclude the open door?
The address reports little strength together with fidelity. The open door and the promise of keeping the community through trial have separately stated grounds. -/
theorem door (little kept loyal openDoor protectedFromTrial : Prop)
    (facts : little ∧ kept ∧ loyal) (gift : little ∧ kept ∧ loyal → openDoor)
    (promise : kept → protectedFromTrial) :
    openDoor ∧ protectedFromTrial ∧ ¬ (little → ¬ openDoor) := by
  exact ⟨gift facts,promise facts.2.1,fun h => h facts.1 (gift facts)⟩

/-! Rev.3.14 Rev.3.16 Rev.3.17 Rev.3.19 | laodicea | Does the claim of wealth answer the rebuke?
The speaker contrasts the claim of self-sufficiency with need and rebukes lukewarmness. Love can itself motivate rebuke, so a rebuke need not imply its absence. -/
theorem rebuke (claimsWealth needy lukewarm corrected loved : Prop)
    (report : claimsWealth ∧ needy ∧ lukewarm)
    (response : lukewarm → corrected) (care : loved → corrected) :
    ¬ (claimsWealth → ¬ needy) ∧ corrected ∧ (loved → corrected) := by
  exact ⟨fun h => h report.1 report.2.1,response report.2.2,care⟩

/-! Rev.3.20 | laodicea | Which responses accompany the invitation to dine?
The promise joins hearing and opening. Given hearing, opening supplies the other premise for entry and the shared meal. -/
theorem supper (hears opens enters dines : Prop)
    (promise : hears ∧ opens → enters ∧ dines) (h : hears) :
    (opens → dines) ∧ (¬ enters → ¬ opens) := by
  exact ⟨fun o => (promise ⟨h,o⟩).2,fun n o => n (promise ⟨h,o⟩).1⟩

/-! Rev.4.11 Rev.5.4 Rev.5.5 Rev.5.9 |  | How can an unsuccessful search be followed by a song of worthiness?
The first song invokes creation. The second invokes redemption in explaining worthiness to open the book. The later witness refutes a timeless denial of worthiness, while leaving the earlier unsuccessful search intact. -/
theorem songs (creates praise noneFound redeemed worthy : Prop)
    (first : creates → praise) (second : redeemed → worthy)
    (report : creates ∧ noneFound ∧ redeemed) :
    praise ∧ noneFound ∧ ¬ (noneFound → ¬ worthy) := by
  exact ⟨first report.1,report.2.1,fun h => h report.2.1 (second report.2.2)⟩

/-! Rev.7.13 Rev.7.14 Rev.7.15 |  | Who serves before the throne?
The elder identifies the people in white and then explains their service. Follow a single witness from the identification through both parts of the description. -/
theorem throne {Person : Type} (white washed serves sheltered : Person → Prop)
    (answer : ∀ p, white p → washed p) (reason : ∀ p, washed p → serves p ∧ sheltered p)
    (crowd : ∃ p, white p) : ∃ p, white p ∧ serves p ∧ sheltered p := by
  obtain ⟨p,w⟩ := crowd
  exact ⟨p,w,reason p (answer p w)⟩

/-! Rev.8.12 |  | Does adding a third of the day to a third of the night give two thirds of the whole?
Take a common unit and durations divisible into thirds. The sum of the two dark intervals is one third of the combined duration even when day and night have different lengths. -/
theorem thirds (day night darkDay darkNight : Nat)
    (d : day = 3 * darkDay) (n : night = 3 * darkNight) :
    day + night = 3 * (darkDay + darkNight) := by omega

/-! Rev.11.1 Rev.11.2 |  | Does the instruction to measure include the outer court?
The command expressly excludes the court assigned to the nations. An instruction to measure every area would contradict that exception. -/
theorem court {Area : Type} (measure : Area → Prop) (outer : Area)
    (exclude : ¬ measure outer) : ¬ (∀ a, measure a) := by exact fun h => exclude (h outer)

/-! Rev.11.9 Rev.11.10 Rev.11.11 |  | Does the celebration establish a permanent end to the witnesses’ testimony?
The inhabitants celebrate the fall of the two prophets. The later report that the witnesses stand again rebuts an inference from celebration to their permanent absence. -/
theorem witnesses (celebrate stand : Prop) (joy : celebrate) (later : stand) :
    ¬ (celebrate → ¬ stand) := by exact fun h => h joy later

/-! Rev.11.17 Rev.12.10 |  | Are the two heavenly announcements supported by the same stated reason?
The elders thank God for taking power and reigning. The later voice points to the expulsion of the accuser. Apply each explanation to its own announcement. -/
theorem announcements (reigns thanks expelled proclamation : Prop)
    (a : reigns → thanks) (b : expelled → proclamation) :
    reigns ∧ expelled → thanks ∧ proclamation := by exact fun h => ⟨a h.1,b h.2⟩

/-! Rev.13.9 Rev.13.13 Rev.13.14 |  | Does a visible sign guarantee reliable guidance?
The summons to listen is followed by an account of signs used to deceive. That example defeats a rule treating every visible sign as protection against deception. -/
theorem signs (visible deceives : Prop) (sign : visible) (effect : deceives) :
    ¬ (visible → ¬ deceives) := by exact fun h => h sign effect

/-! Rev.14.9 Rev.14.10 |  | Does the warning distinguish the hand from the forehead?
Worship and receipt of the mark are joined in the warning. With worship fixed, either location supplies the location premise. -/
theorem mark (worship hand forehead consequence : Prop)
    (warning : worship ∧ (forehead ∨ hand) → consequence) (w : worship) :
    (hand → consequence) ∧ (forehead → consequence) := by
  exact ⟨fun h => warning ⟨w,.inr h⟩,fun f => warning ⟨w,.inl f⟩⟩

/-! Rev.14.15 Rev.14.16 Rev.14.18 Rev.14.19 |  | What repeats across the two harvest scenes?
The ripeness of the field motivates the first call. Ripe grapes motivate the second. Both calls follow when both conditions hold, without making one crop evidence for the other. -/
theorem harvest (grain grapes reap gather : Prop)
    (a : grain → reap) (b : grapes → gather) :
    grain ∧ grapes → reap ∧ gather := by exact fun h => ⟨a h.1,b h.2⟩

/-! Rev.16.11 Rev.16.21 |  | Does suffering by itself guarantee repentance?
The first report explicitly combines pain with refusal to repent. The account of hail adds another occasion for blasphemy. Use only the first report to refute the proposed guarantee. -/
theorem pain (suffer repent hail blaspheme : Prop)
    (caseGiven : suffer ∧ ¬ repent) (response : hail → blaspheme) (storm : hail) :
    ¬ (suffer → repent) ∧ blaspheme := by
  exact ⟨fun h => caseGiven.2 (h caseGiven.1),response storm⟩

/-! Rev.16.15 |  | What belongs to the blessing on vigilance?
The saying joins watching and keeping one’s garments. Given vigilance, the remaining condition suffices for applying the blessing. The saying does not classify every other case. -/
theorem watch (awake keeps blessed : Prop) (promise : awake ∧ keeps → blessed)
    (a : awake) : ¬ blessed → ¬ keeps := by exact fun n k => n (promise ⟨a,k⟩)

/-! Rev.17.14 |  | What is given as the reason for the Lamb’s victory?
The text appeals to lordship and kingship. It also describes the followers as called, chosen and faithful. Preserve that description separately from the stated ground of victory. -/
theorem victory (lord king wins called chosen faithful : Prop)
    (reason : lord ∧ king → wins) (titles : lord ∧ king)
    (company : called ∧ chosen ∧ faithful) : wins ∧ chosen ∧ faithful := by
  exact ⟨reason titles,company.2⟩

/-! Rev.18.2 Rev.18.3 Rev.18.7 Rev.18.8 Rev.18.9 Rev.18.10 Rev.18.11 Rev.18.17 Rev.18.19 | babylon | Does prosperity before the city falls guarantee immunity from grief?
The city boasts that she will never see sorrow. The announcement of mourning and the subsequent laments of merchants and seafarers show why earlier wealth cannot support that guarantee. Distinguish the city’s mourning from the traders’ grief. -/
theorem prosperity (wealth mourn merchantLoss sailorsGrieve : Prop)
    (earlier : wealth) (judgment : mourn) (reports : merchantLoss ∧ sailorsGrieve) :
    ¬ (wealth → ¬ mourn) ∧ merchantLoss ∧ sailorsGrieve := by
  exact ⟨fun h => h earlier judgment,reports⟩

/-! Rev.18.17 Rev.18.18 Rev.18.19 | babylon | Can we add the shipmasters and the people who work at sea as disjoint groups?
The lament names shipmasters, mariners and people employed at sea. Nothing in the enumeration requires the roles to be exclusive. A model in which the same worker is also a shipmaster disproves the inference to separate groups. -/
theorem crew : ∃ master sailor works : Bool → Prop,
    (∃ p, master p) ∧ (∃ p, sailor p) ∧ (∀ p, master p ∨ sailor p → works p) ∧
    ¬ (∀ p, master p → ¬ works p) := by
  exact ⟨fun p => p = true,fun p => p = false,fun _ => True,⟨true,rfl⟩,⟨false,rfl⟩,
    fun _ _ => True.intro,fun separate => separate true rfl True.intro⟩

/-! Rev.22.18 Rev.22.19 |  | Do addition and removal carry interchangeable consequences?
The closing warning assigns plagues to adding and loss of a share to taking away. If both alterations occur, both conclusions follow. A single alteration supplies only its own premise. -/
theorem alterations (adds removes plagues loses : Prop)
    (a : adds → plagues) (b : removes → loses) :
    (adds ∧ removes → plagues ∧ loses) ∧ (¬ loses → ¬ removes) := by
  exact ⟨fun h => ⟨a h.1,b h.2⟩,fun n r => n (b r)⟩

/-! Rev.18.9 Rev.18.10 Rev.18.15 Rev.18.16 Rev.18.17 Rev.18.18 Rev.18.19 | babylon | Must three laments about one hour describe three successive hours?
Kings, merchants and seafarers each lament the same city. Give each voice a one-hour interval with the same beginning and end. In that model the elapsed time is one hour, so repetition alone cannot establish a three-hour sequence. -/
theorem laments : ∃ start finish : Fin 3 → Nat,
    (∀ i, finish i = start i + 1) ∧ finish 2 - start 0 ≠ 3 := by
  exact ⟨fun _ => 0,fun _ => 1,fun _ => rfl,by decide⟩

end Bible.RevelationWarnings
