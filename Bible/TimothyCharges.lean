import Bible.Catalog

namespace Bible.TimothyCharges

-- Where Paul’s companions had gone (2 Timothy 4:9–12).
def scattered : List (String × String) :=
  [("Demas", "Thessalonica"), ("Crescens", "Galatia"), ("Titus", "Dalmatia"), ("Tychicus", "Ephesus")]

-- The four uses of inspired scripture (2 Timothy 3:16).
def uses : List String := ["to teach", "to reprove", "to correct", "to instruct in justice"]

/-! 1Ti.1.1 1Ti.1.2 1Ti.1.3 1Ti.1.4 1Ti.1.5 1Ti.1.6 1Ti.1.7 | paul jesus macedonia timothy ephesus | What connects Timothy’s stay in Ephesus with Paul’s journey to Macedonia?
Paul writes as an apostle of Jesus. He asked Timothy to remain at Ephesus when he went to Macedonia. The end of the charge combines charity with a pure heart, a good conscience and sincere faith. Mere debate provides no substitute for that combination. -/
theorem endOfCommandment (apostle : Talmud.Person → Talmud.Person → Prop)
    (goes remainAsked : Talmud.Person → Catalog.Entry → Prop)
    (sender : apostle Catalog.paul Catalog.jesus)
    (journey : goes Catalog.paul Catalog.macedonia)
    (task : goes Catalog.paul Catalog.macedonia → remainAsked Catalog.timothy Catalog.ephesus)
    (charity pure good sincere aim : Prop)
    (purpose : aim → charity ∧ pure ∧ good ∧ sincere) :
    apostle Catalog.paul Catalog.jesus ∧ remainAsked Catalog.timothy Catalog.ephesus ∧ (¬sincere → ¬aim) := by
  exact ⟨sender,task journey,fun f h => f (purpose h).2.2.2⟩

/-! 1Ti.1.8 1Ti.1.9 1Ti.1.10 1Ti.1.11 |  | Does the list of offences put a limit on the scope of the final clause?
The passage includes particular offences and then anything else contrary to sound doctrine. That last condition covers a case outside the examples. It makes an exclusive reading of the examples fail as soon as such a case is given. -/
theorem forUnjust (listed contrary covered : Nat → Prop)
    (scope : ∀ p, listed p ∨ contrary p → covered p) :
    ∀ p, contrary p → ¬listed p → ¬∀ q, covered q → listed q := by
  exact fun p c out only => out (only p (scope p (.inr c)))

/-! 1Ti.1.1 1Ti.1.12 1Ti.1.13 1Ti.1.14 1Ti.1.15 1Ti.1.16 1Ti.1.17 | paul jesus | Why does Paul present his earlier persecution alongside the mercy he received?
Paul describes himself as a former persecutor shown mercy and appointed to service by Jesus. He gives this as an example of patience for later believers. One such example suffices to refute a universal exclusion from ministry on the basis of a former act. -/
theorem chief (persecuted mercy : Talmud.Person → Prop)
    (commissioned : Talmud.Person → Talmud.Person → Prop)
    (past : persecuted Catalog.paul)
    (forgiven : mercy Catalog.paul)
    (call : commissioned Catalog.jesus Catalog.paul) :
    (∃ p, persecuted p ∧ mercy p ∧ commissioned Catalog.jesus p) ∧
    ¬∀ p, persecuted p → ¬commissioned Catalog.jesus p := by
  exact ⟨⟨Catalog.paul,past,forgiven,call⟩,fun all => all _ past call⟩

/-! 1Ti.1.18 1Ti.1.19 1Ti.1.20 | timothy hymenaeus alexander satan | Who illustrates the shipwreck of faith against which Timothy is warned?
The charge concerns faith and a good conscience. Hymeneus and Alexander are named among those who made shipwreck. The proof distinguishes two people subjected to discipline and preserves its corrective purpose. The image describes a loss of faith without reporting a vessel lost at sea. -/
theorem shipwreck (charge shipwreck : Talmud.Person → Prop)
    (deliveredTo : Talmud.Person → Catalog.Entry → Prop)
    (aimToTeach : Talmud.Person → Prop)
    (address : charge Catalog.timothy)
    (examples : ∀ p ∈ [Catalog.hymenaeus,Catalog.alexander], shipwreck p ∧ deliveredTo p Catalog.satan)
    (purpose : ∀ p, deliveredTo p Catalog.satan → aimToTeach p) :
    charge Catalog.timothy ∧ ∃ p q, p ≠ q ∧ shipwreck p ∧ shipwreck q ∧ aimToTeach p ∧ aimToTeach q := by
  obtain ⟨h,a⟩ := examples Catalog.hymenaeus (by decide)
  obtain ⟨k,b⟩ := examples Catalog.alexander (by decide)
  exact ⟨address,Catalog.hymenaeus,Catalog.alexander,by decide,h,k,purpose _ a,purpose _ b⟩

/-! 1Ti.2.1 1Ti.2.2 1Ti.2.3 1Ti.2.4 1Ti.2.5 1Ti.2.6 1Ti.2.7 | jesus gentile | How does prayer for all include rulers alongside the claim of one mediator?
Everyone is included in the request, so rulers are included. Jesus is identified as the one mediator, and the writer calls himself a teacher of the Gentiles. Teaching and mediating have different roles in these statements. -/
theorem oneMediator (person ruler prayer : Nat → Prop)
    (kings : ∀ p, ruler p → person p)
    (all : ∀ p, person p → prayer p)
    (mediator : Talmud.Person → Prop)
    (one : mediator Catalog.jesus ∧ ∀ p, mediator p → p = Catalog.jesus)
    (teacherOf : Catalog.Entry → Prop)
    (commission : teacherOf Catalog.gentile) :
    (∀ p, ruler p → prayer p) ∧ teacherOf Catalog.gentile ∧ (∀ a b, mediator a → mediator b → a = b) := by
  exact ⟨fun p r => all _ (kings _ r),commission,fun a b x y => (one.2 a x).trans (one.2 b y).symm⟩

/-! 1Ti.2.8 1Ti.2.9 1Ti.2.10 1Ti.2.11 1Ti.2.12 1Ti.2.13 1Ti.2.14 1Ti.2.15 | adam eve | What order does the letter invoke for the formation of Adam and Eve?
The author places Adam first, then Eve, and distinguishes the two in the account of deception. A strict formation order excludes simultaneity. The ordering alone supplies no further rule about teaching. -/
theorem first (formed : Talmud.Person → Nat)
    (deceived : Talmud.Person → Prop)
    (sequence : formed Catalog.adam < formed Catalog.eve)
    (contrast : ¬deceived Catalog.adam ∧ deceived Catalog.eve) :
    formed Catalog.adam ≠ formed Catalog.eve ∧ (∃ p q, deceived p ∧ ¬deceived q ∧ p ≠ q) := by
  exact ⟨Nat.ne_of_lt sequence,Catalog.eve,Catalog.adam,contrast.2,contrast.1,fun e => contrast.1 (e ▸ contrast.2)⟩

/-! 1Ti.3.1 1Ti.3.2 1Ti.3.3 1Ti.3.4 1Ti.3.5 1Ti.3.6 1Ti.3.7 |  | Does a good reputation by itself meet the qualifications of an overseer?
The passage requires a good report from outsiders, care of one’s household and freedom from the risk it associates with a novice. A qualifying candidate must satisfy all three. Even a widely respected novice fails one condition. -/
theorem neophyte (eligible respected manages novice : Nat → Prop)
    (rule : ∀ n, eligible n → respected n ∧ manages n ∧ ¬novice n) :
    (∀ n, novice n → ¬eligible n) ∧ (∀ n, eligible n → manages n ∧ respected n) := by
  exact ⟨fun n h a => (rule n a).2.2 h,fun n a => ⟨(rule n a).2.1,(rule n a).1⟩⟩

/-! 1Ti.3.8 1Ti.3.9 1Ti.3.10 1Ti.3.11 1Ti.3.12 1Ti.3.13 | jesus | What sequence is required before a deacon’s service, and what follows good service?
A prior examination and blamelessness precede the ministry. Those who serve well are promised standing and confidence in the faith in Jesus. The later promise concerns the quality of the service, so passing the test alone does not establish its conclusion. -/
theorem proved (exam service : Nat → Nat)
    (blameless serves well degree : Nat → Prop)
    (confidence : Nat → Talmud.Person → Prop)
    (entry : ∀ p, serves p → exam p < service p ∧ blameless p)
    (promise : ∀ p, serves p → well p → degree p ∧ confidence p Catalog.jesus) :
    ∀ p, serves p → well p → exam p < service p ∧ blameless p ∧ degree p ∧ confidence p Catalog.jesus := by
  exact fun p s w => ⟨(entry p s).1,(entry p s).2,promise p s w⟩

/-! 1Ti.3.14 1Ti.3.15 1Ti.3.16 | gentile | Does the possibility of delay cancel the purpose of the letter?
The writer hopes to come soon and writes so that Timothy may know how to conduct himself should there be a delay. The confession includes preaching among the Gentiles. The conditional about delay does not assert that the visit was delayed. -/
theorem pillar (delay instructed : Prop)
    (preachedAmong : Catalog.Entry → Prop)
    (confession : preachedAmong Catalog.gentile)
    (purpose : delay → instructed) :
    preachedAmong Catalog.gentile ∧ (¬instructed → ¬delay) ∧ (∃ d : Prop, (d → instructed) ∧ ¬d) := by
  exact ⟨confession,fun no h => no (purpose h),False,False.elim,id⟩

/-! 1Ti.4.1 1Ti.4.2 1Ti.4.3 1Ti.4.4 1Ti.4.5 |  | Can a rule of blanket rejection coexist with the stated principle of thanksgiving?
The passage calls God’s creation good and refuses to exclude what is received with thanksgiving. If any such food exists, rejecting every created food would contradict the principle. This reasoning uses the stated condition on reception. -/
theorem good (created thankful reject : Nat → Prop)
    (exampleOf : ∃ f, created f ∧ thankful f)
    (principle : ∀ f, created f → thankful f → ¬reject f) :
    ¬∀ f, created f → reject f := by
  obtain ⟨f,c,t⟩ := exampleOf
  exact fun ban => principle f c t (ban f c)

/-! 1Ti.4.6 1Ti.4.7 1Ti.4.8 1Ti.4.9 1Ti.4.10 1Ti.4.11 | jesus | In what sense does godliness reach beyond bodily exercise?
The comparison assigns some profit to physical exercise and attributes a promise for both present and future life to godliness. Both horizons therefore belong to the teaching proposed by a good minister of Jesus. -/
theorem godliness (ministerOf : Talmud.Person → Talmud.Person → Prop)
    (teaches : Talmud.Person → String → Prop)
    (promised : String → Prop)
    (times : ∀ t ∈ ["present","future"], promised t)
    (charge : ∀ p, ministerOf p Catalog.jesus → ∀ t, promised t → teaches p t) :
    ∀ p, ministerOf p Catalog.jesus → teaches p "present" ∧ teaches p "future" := by
  exact fun p m => ⟨charge p m _ (times _ (by decide)),charge p m _ (times _ (by decide))⟩

/-! 1Ti.1.2 1Ti.4.12 1Ti.4.13 1Ti.4.14 1Ti.4.15 1Ti.4.16 | timothy | What would a missing example in one area mean for the charge given to Timothy?
The five areas include speech and conduct alongside charity, faith and chastity. Fulfilling the command to be an example in all five requires the last three just as much as the first two. Age is absent from the list of areas. -/
theorem example_ (models : Talmud.Person → String → Prop)
    (complete : Prop)
    (charge : complete ↔ ∀ x ∈ ["word","conduct","charity","faith","chastity"], models Catalog.timothy x) :
    (complete → models Catalog.timothy "word" ∧ models Catalog.timothy "conduct") ∧
    (¬models Catalog.timothy "charity" → ¬complete) := by
  exact ⟨fun h => ⟨charge.mp h _ (by decide),charge.mp h _ (by decide)⟩,
    fun no h => no (charge.mp h _ (by decide))⟩

/-! 1Ti.5.1 1Ti.5.2 1Ti.5.3 1Ti.5.4 1Ti.5.5 1Ti.5.6 1Ti.5.7 1Ti.5.8 |  | What does the saying about one’s own household imply for someone who has kept the faith?
The letter directs attention to relatives of widows and stresses care within the household. Failure to care is described as denial of the faith. In classical logic someone who has avoided that denial has avoided the stated failure of care. -/
theorem family (cares denies : Nat → Prop)
    (warning : ∀ p, ¬cares p → denies p) :
    ∀ p, ¬denies p → cares p := by
  exact fun p h => Classical.byContradiction (fun no => h (warning _ no))

/-! 1Ti.5.9 1Ti.5.10 1Ti.5.11 1Ti.5.12 1Ti.5.13 1Ti.5.14 1Ti.5.15 1Ti.5.16 | jesus satan | Does the age requirement alone settle enrollment of a widow?
The letter gives sixty as a lower bound and also calls for testimony to good works. The passage mentions Christ in its warning about the pledge and Satan in the account of turning aside. These are distinct from the conditions for entering the list. -/
theorem sixty (age : Nat → Nat)
    (chosen works : Nat → Prop)
    (eligibility : ∀ w, chosen w → 60 ≤ age w ∧ works w)
    (pledge : Talmud.Person → Prop)
    (turning : Catalog.Entry → Prop)
    (warning : pledge Catalog.jesus ∧ turning Catalog.satan) :
    pledge Catalog.jesus ∧ turning Catalog.satan ∧
    (∀ w, age w < 60 ∨ ¬works w → ¬chosen w) ∧
    (∃ years : Nat, ∃ evidence : Prop, 60 ≤ years ∧ ¬(60 ≤ years ∧ evidence)) := by
  refine ⟨warning.1,warning.2,?_,60,False,Nat.le_refl _,fun h => h.2⟩
  intro w h c
  exact h.elim (fun low => Nat.not_lt.mpr (eligibility w c).1 low) (fun no => no (eligibility w c).2)

/-! 1Ti.5.17 1Ti.5.18 1Ti.5.19 1Ti.5.20 1Ti.5.21 | jesus | Can a single witness meet the rule for receiving an accusation against a priest?
The charge before Jesus requires witnesses and impartiality. Two or three witnesses both meet a lower bound of two. One falls short. The proof does not turn the count into a finding on the accusation. -/
theorem witnesses (chargeBefore : Talmud.Person → Prop)
    (given : chargeBefore Catalog.jesus)
    (receive impartial : Nat → Prop)
    (witnesses : Nat → Nat)
    (rule : chargeBefore Catalog.jesus → ∀ c, receive c → 2 ≤ witnesses c ∧ impartial c) :
    (∀ c, witnesses c = 1 → ¬receive c) ∧ (∀ c, receive c → impartial c) := by
  refine ⟨?_,fun c h => (rule given _ h).2⟩
  intro c one r
  have two := (rule given c r).1
  omega

/-! 1Ti.1.2 1Ti.5.22 1Ti.5.23 1Ti.5.24 1Ti.5.25 | timothy | What is the difference between adding a little wine and excluding water altogether?
The personal instruction to Timothy rules out water alone and mentions a little wine. A model with positive amounts of both meets that description. The illustration assigns no dosage and derives no general rule of treatment. -/
theorem littleWine (adviceTo : Talmud.Person → Prop)
    (address : adviceTo Catalog.timothy) :
    adviceTo Catalog.timothy ∧ ∀ water : Nat, 0 < water →
    ∃ wine : Nat, 0 < wine ∧ ¬(0 < water ∧ wine = 0) ∧ ¬(water = 0) := by
  refine ⟨address,?_⟩
  intro water h
  exact ⟨1,by decide,fun only => Nat.noConfusion only.2,Nat.ne_of_gt h⟩

/-! 1Ti.6.1 1Ti.6.2 1Ti.6.3 1Ti.6.4 1Ti.6.5 | jesus | Which combination does the writer connect to pride and disputes over words?
The passage considers teaching otherwise together with refusal of the sound words of Jesus. The warning then connects pride with disputes and envy. The stated rule does not diagnose a person merely for asking a question. -/
theorem proud (otherTeaching proud quarrels envy : Nat → Prop)
    (accepts : Nat → Talmud.Person → Prop)
    (warning : ∀ p, otherTeaching p → ¬accepts p Catalog.jesus → proud p ∧ quarrels p)
    (fruit : ∀ p, quarrels p → envy p) :
    ∀ p, otherTeaching p → ¬accepts p Catalog.jesus → proud p ∧ envy p := by
  intro p h r
  obtain ⟨a,b⟩ := warning p h r
  exact ⟨a,fruit _ b⟩

/-! 1Ti.6.6 1Ti.6.7 1Ti.6.8 1Ti.6.9 1Ti.6.10 |  | Can the amount accumulated change the balance between what is brought in and taken out?
The limits are stated at birth and death. Even positive holdings in between do not change either endpoint. This leaves room for the separate warning about the desire for money and the image of drowning in destruction. -/
theorem nothing (birth now death : Nat)
    (holdings : Nat → Nat)
    (start : holdings birth = 0)
    (finish : holdings death = 0)
    (someNow : 0 < holdings now) :
    holdings birth = holdings death ∧ holdings death < holdings now ∧ birth ≠ now := by
  exact ⟨start.trans finish.symm,by omega,fun h => by rw [h] at start; omega⟩

/-! 1Ti.6.11 1Ti.6.12 1Ti.6.13 1Ti.6.14 1Ti.6.15 1Ti.6.16 | jesus pilate | What does the charge place between the confession before Pilate and the coming of Jesus?
The letter invokes Jesus’ testimony before Pontius Pilate and calls for the commandment to be kept until the coming. On a time line, every point in the interval from the charge to the coming falls after the testimony. The opening list gives six objects of pursuit. -/
theorem pursue (testimony : Talmud.Person → Talmud.Person → Nat)
    (appearing : Talmud.Person → Nat)
    (charge : Nat)
    (before : testimony Catalog.jesus Catalog.pilate < charge)
    (keepDue : Nat → Prop)
    (duty : ∀ t, charge ≤ t → t < appearing Catalog.jesus → keepDue t) :
    ["justice","godliness","faith","charity","patience","mildness"].length = 6 ∧
    ∀ t, charge ≤ t → t < appearing Catalog.jesus → testimony Catalog.jesus Catalog.pilate < t ∧ keepDue t := by
  exact ⟨rfl,fun t a b => ⟨Nat.lt_of_lt_of_le before a,duty t a b⟩⟩

/-! 1Ti.6.17 1Ti.6.18 1Ti.6.19 1Ti.6.20 1Ti.6.21 | timothy | What must Timothy charge beyond restraint of pride?
The instruction includes positive duties of good works and generosity alongside the warning against pride and misplaced trust. Giving one warning can leave those duties unaddressed. Timothy also receives the instruction to guard what was entrusted. -/
theorem rich (charges guards : Talmud.Person → Prop)
    (warns callsToGive : Prop)
    (duty : charges Catalog.timothy → warns ∧ callsToGive)
    (trust : guards Catalog.timothy) :
    guards Catalog.timothy ∧ (warns ∧ ¬ callsToGive → ¬ charges Catalog.timothy) := by
  grind

/-! 2Ti.1.1 2Ti.1.2 2Ti.1.3 2Ti.1.4 2Ti.1.5 | paul jesus timothy eunice lois father-of-eunice | What does the letter itself say about the family in which Paul recalls sincere faith?
Paul, an apostle of Jesus, writes to Timothy. He recalls faith in Lois, Timothy’s grandmother, in his mother Eunice and in Timothy. The directory also supplies an unnamed father of Eunice. The two-generation kinship calculation is conditional on those extra directory relations. The faith list makes no claim about the grandfather. -/
theorem lineage (apostle writes parent : Talmud.Person → Talmud.Person → Prop)
    (opening : apostle Catalog.paul Catalog.jesus ∧ writes Catalog.paul Catalog.timothy)
    (mother : parent Catalog.eunice Catalog.timothy)
    (directory : parent Catalog.lois Catalog.eunice ∧ parent Catalog.«father-of-eunice» Catalog.eunice)
    (faith : List Talmud.Person)
    (remembrance : faith = [Catalog.lois,Catalog.eunice,Catalog.timothy]) :
    apostle Catalog.paul Catalog.jesus ∧ writes Catalog.paul Catalog.timothy ∧
    (∃ p, parent Catalog.lois p ∧ parent Catalog.«father-of-eunice» p ∧ parent p Catalog.timothy) ∧
    faith.Nodup ∧ Catalog.«father-of-eunice» ∉ faith := by
  rw [remembrance]
  exact ⟨opening.1,opening.2,⟨Catalog.eunice,directory.1,directory.2,mother⟩,by decide,by decide⟩

/-! 2Ti.1.6 2Ti.1.7 2Ti.1.8 2Ti.1.9 2Ti.1.10 2Ti.1.11 2Ti.1.12 | jesus gentile | What difference is drawn between the time of grace and its manifestation?
The grace given in Jesus is placed before the times of the world. Its manifestation through the gospel comes later. The author identifies his present commission as teaching the Gentiles. A later commission can therefore concern a gift that precedes it. -/
theorem spirit (gift manifestation : Talmud.Person → Nat)
    (world appointed : Nat)
    (teaches : Catalog.Entry → Nat → Prop)
    (before : gift Catalog.jesus < world)
    (later : world ≤ manifestation Catalog.jesus)
    (commission : manifestation Catalog.jesus ≤ appointed ∧ teaches Catalog.gentile appointed) :
    gift Catalog.jesus < manifestation Catalog.jesus ∧ ∃ t, gift Catalog.jesus < t ∧ teaches Catalog.gentile t := by
  exact ⟨by omega,appointed,by omega,commission.2⟩

/-! 2Ti.1.13 2Ti.1.14 2Ti.1.15 2Ti.1.16 2Ti.1.17 2Ti.1.18 | jesus phygelus hermogenes asia onesiphorus rome ephesus | What distinguishes the conduct of Onesiphorus from the departures in Asia?
The appeal to keep sound words in Jesus is followed by Phigellus and Hermogenes as examples of turning away. In contrast Onesiphorus searched in Rome and had served at Ephesus. The two places describe actions of one supporter. -/
theorem onesiphorus (holdIn : Talmud.Person → Prop)
    (departed sought served : Talmud.Person → Catalog.Entry → Prop)
    (charge : holdIn Catalog.jesus)
    (asia : ∀ p ∈ [Catalog.phygelus,Catalog.hermogenes], departed p Catalog.asia)
    (rome : sought Catalog.onesiphorus Catalog.rome)
    (ephesus : served Catalog.onesiphorus Catalog.ephesus) :
    holdIn Catalog.jesus ∧ departed Catalog.phygelus Catalog.asia ∧ departed Catalog.hermogenes Catalog.asia ∧
    ∃ p, sought p Catalog.rome ∧ served p Catalog.ephesus ∧ Catalog.rome ≠ Catalog.ephesus := by
  exact ⟨charge,asia _ (by decide),asia _ (by decide),Catalog.onesiphorus,rome,ephesus,by decide⟩

/-! 2Ti.2.1 2Ti.2.2 2Ti.2.3 2Ti.2.4 2Ti.2.5 2Ti.2.6 2Ti.2.7 | jesus | Which requirements distinguish the soldier, the athlete and the farmer?
The soldier of Jesus must avoid entanglements, the competitor must strive according to the rules to be crowned, and the husbandman who labours has the first claim to the fruits. Compliance with one condition does not supply the other two. The conjunction below collects the three applications. -/
theorem figures (soldierOf : Talmud.Person → Prop)
    (entangled crowned followsRules labours firstShare : Prop)
    (soldier : soldierOf Catalog.jesus → ¬entangled)
    (athlete : crowned → followsRules)
    (farmer : labours → firstShare) :
    soldierOf Catalog.jesus → ¬followsRules → labours → ¬entangled ∧ ¬crowned ∧ firstShare := by
  exact fun s bad h => ⟨soldier s,fun c => bad (athlete c),farmer h⟩

/-! 2Ti.2.8 2Ti.2.9 2Ti.2.10 2Ti.2.11 2Ti.2.12 2Ti.2.13 | jesus david | Can the writer’s chains establish that the word itself is bound?
Jesus is presented as risen and descended from David. The writer reports his own imprisonment while insisting the word remains unbound. The two simultaneous reports disprove an inference from the restraint of a messenger to the restraint of the message. -/
theorem faithful (descended : Talmud.Person → Talmud.Person → Prop)
    (risen : Talmud.Person → Prop)
    (messengerBound wordBound : Prop)
    (gospel : descended Catalog.jesus Catalog.david ∧ risen Catalog.jesus)
    (chains : messengerBound)
    (free : ¬wordBound) :
    risen Catalog.jesus ∧ descended Catalog.jesus Catalog.david ∧ ¬(messengerBound → wordBound) := by
  exact ⟨gospel.2,gospel.1,fun rule => free (rule chains)⟩

/-! 2Ti.2.14 2Ti.2.15 2Ti.2.16 2Ti.2.17 2Ti.2.18 2Ti.2.19 | hymenaeus philetus | What claim is shared by the two speakers, and how extensive is the reported harm?
Hymeneus and Philetus say the resurrection has already happened. The text describes the faith of some being overturned. A model with one affected hearer and one unaffected hearer shows the limit of the existential report. -/
theorem canker (saysPast : Talmud.Person → Prop)
    (report : ∀ p ∈ [Catalog.hymenaeus,Catalog.philetus], saysPast p) :
    saysPast Catalog.hymenaeus ∧ saysPast Catalog.philetus ∧
    ∃ harmed : Bool → Prop, (∃ p, harmed p) ∧ ¬∀ p, harmed p := by
  exact ⟨report _ (by decide),report _ (by decide),fun p => p = true,⟨true,rfl⟩,fun h => Bool.noConfusion (h false)⟩

/-! 2Ti.2.20 2Ti.2.21 2Ti.2.22 2Ti.2.23 2Ti.2.24 2Ti.2.25 2Ti.2.26 |  | What condition is used to describe readiness for every good work?
The house contains vessels of four materials, and the text also distinguishes honour and dishonour. Its application links cleansing to being ready for every good work. Failure of readiness for one such work contradicts that consequence. -/
theorem vessels (clean honoured : Nat → Prop)
    (good : Nat → Prop)
    (ready : Nat → Nat → Prop)
    (image : ∀ p, clean p → honoured p ∧ ∀ w, good w → ready p w) :
    ∀ p w, good w → ¬ready p w → ¬clean p := by
  exact fun p w g no h => no ((image p h).2 _ g)

/-! 2Ti.3.1 2Ti.3.2 2Ti.3.3 2Ti.3.4 2Ti.3.5 2Ti.3.6 2Ti.3.7 2Ti.3.8 2Ti.3.9 | jannes jambres moses | What is shared by the paired opponents of Moses in the analogy?
Jannes and Mambres are named as resisting Moses. They furnish the comparison for those described as resisting the truth. This proves there are two distinct figures in the example and keeps the later group separate from the named pair. -/
theorem jannes (resists : Talmud.Person → Talmud.Person → Prop)
    (comparison : ∀ p ∈ [Catalog.jannes,Catalog.jambres], resists p Catalog.moses)
    (opposesTruth exposed : Nat → Prop)
    (warning : ∀ p, opposesTruth p → exposed p) :
    (∃ a b, a ≠ b ∧ resists a Catalog.moses ∧ resists b Catalog.moses) ∧
    (∀ p, ¬exposed p → ¬opposesTruth p) := by
  exact ⟨⟨Catalog.jannes,Catalog.jambres,by decide,comparison _ (by decide),comparison _ (by decide)⟩,
    fun p h o => h (warning p o)⟩

/-! 2Ti.3.10 2Ti.3.11 2Ti.3.12 2Ti.3.13 | antioch-g0490h iconium lystra jesus | Which three places are recalled in the report of deliverance?
Antioch here is the Pisidian city, followed by Iconium and Lystra. Paul reports deliverance from all the persecutions he recalls. His further warning about living in Christ means that such deliverance does not imply a future absence of persecution. -/
theorem persecution (afflicted delivered : Catalog.Entry → Prop)
    (course : ∀ r ∈ [Catalog.«antioch-g0490h»,Catalog.iconium,Catalog.lystra], afflicted r)
    (all : ∀ r ∈ [Catalog.«antioch-g0490h»,Catalog.iconium,Catalog.lystra], afflicted r → delivered r)
    (godlyIn : Nat → Talmud.Person → Prop)
    (persecuted : Nat → Prop)
    (warning : ∀ p, godlyIn p Catalog.jesus → persecuted p) :
    delivered Catalog.«antioch-g0490h» ∧ delivered Catalog.iconium ∧ delivered Catalog.lystra ∧
    (∀ p, ¬persecuted p → ¬godlyIn p Catalog.jesus) := by
  have d := fun r h => all r h (course r h)
  exact ⟨d _ (by decide),d _ (by decide),d _ (by decide),fun p no g => no (warning p g)⟩

/-! 2Ti.3.14 2Ti.3.15 2Ti.3.16 2Ti.3.17 | jesus | Does instruction alone cover the four uses listed for inspired scripture?
The preceding verse links wisdom for salvation with faith in Jesus. The next lists teaching, reproof, correction and instruction in justice. A reading that omits correction fails to account for all four even when it includes instruction. -/
theorem fourUses (faithIn : Talmud.Person → Prop)
    (accepted : String → Prop)
    (basis : faithIn Catalog.jesus) :
    faithIn Catalog.jesus ∧ uses.length = 4 ∧ (¬accepted "to correct" → ¬∀ x ∈ uses, accepted x) := by
  exact ⟨basis,rfl,fun gap all => gap (all _ (by decide))⟩

/-! 2Ti.4.1 2Ti.4.2 2Ti.4.3 2Ti.4.4 2Ti.4.5 | jesus | Which possible season is outside the charge to preach?
The exhortation invokes Jesus as judge. Its paired expressions cover both a favourable and an unfavourable season. Encoding favour as a Boolean gives universal coverage, including the time when listeners refuse sound teaching. -/
theorem seasons (judge : Talmud.Person → Prop)
    (preachDue : Bool → Prop)
    (appeal : judge Catalog.jesus)
    (charge : judge Catalog.jesus → preachDue true ∧ preachDue false) :
    (∀ season, preachDue season) ∧ ¬∃ season, ¬preachDue season := by
  have all : ∀ season, preachDue season := by
    intro s
    cases s with
    | false => exact (charge appeal).2
    | true => exact (charge appeal).1
  exact ⟨all,fun ⟨s,h⟩ => h (all s)⟩

/-! 2Ti.1.1 2Ti.4.6 2Ti.4.7 2Ti.4.8 | paul | Is the crown described as reserved for the writer alone?
The author recalls fighting the fight, completing the course and keeping faith. He extends the expectation of the crown to everyone who loves the coming. If there is another such person the promise cannot be exclusive to Paul. -/
theorem done (lovesComing crown : Talmud.Person → Prop)
    (reserved : crown Catalog.paul)
    (extension : ∀ p, lovesComing p → crown p) :
    ∀ p, p ≠ Catalog.paul → lovesComing p → crown Catalog.paul ∧ crown p ∧ ¬∀ q, crown q → q = Catalog.paul := by
  exact fun p ne h => ⟨reserved,extension p h,fun only => ne (only p (extension p h))⟩

/-! 2Ti.4.8 2Ti.4.9 2Ti.4.10 2Ti.4.11 2Ti.4.12 2Ti.4.13 2Ti.4.14 2Ti.4.15 | demas thessalonica crescens galatia titus dalmatia tychicus ephesus luke mark carpus troas alexander-smith | How do the four journeys, the person still present and the requests fit together?
Demas, Crescens, Titus and Tychicus are each paired with a different destination. Luke remains, Mark is requested, and Carpus is associated with the cloak at Troas. The reference to Alexander describes harm. The directory keeps the coppersmith separate from the Alexander mentioned with Hymeneus because the first letter gives no occupation. -/
theorem onlyLuke (moves : List (Talmud.Person × Catalog.Entry))
    (record : moves = [(Catalog.demas,Catalog.thessalonica),(Catalog.crescens,Catalog.galatia),(Catalog.titus,Catalog.dalmatia),(Catalog.tychicus,Catalog.ephesus)])
    (present requested harmed : Talmud.Person → Prop)
    (alone : ∀ p, present p ↔ p = Catalog.luke)
    (bring : requested Catalog.mark)
    (cloakAt : Talmud.Person → Catalog.Entry → Prop)
    (cloak : cloakAt Catalog.carpus Catalog.troas)
    (warning : harmed Catalog.«alexander-smith») :
    moves.length = scattered.length ∧ (moves.map Prod.snd).Nodup ∧
    present Catalog.luke ∧ ¬present Catalog.mark ∧ requested Catalog.mark ∧ cloakAt Catalog.carpus Catalog.troas ∧ harmed Catalog.«alexander-smith» := by
  rw [record]
  exact ⟨rfl,by decide,(alone _).mpr rfl,fun h => (by decide : Catalog.mark ≠ Catalog.luke) ((alone _).mp h),bring,cloak,warning⟩

/-! 2Ti.4.16 2Ti.4.17 2Ti.4.18 | gentile | Did the absence of a human defender foreclose the preaching to the Gentiles?
The writer describes being deserted at his first defence and credits the Lord with standing by him. Strength to proclaim the message to the Gentiles is thus described in a case without human support. That case rules out the necessity of a human supporter for this outcome. -/
theorem stoodBy (stoodBy : Talmud.Person → Prop)
    (strength : Prop)
    (proclaimTo : Catalog.Entry → Prop)
    (deserted : ∀ p, ¬stoodBy p)
    (help : strength)
    (purpose : strength → proclaimTo Catalog.gentile) :
    proclaimTo Catalog.gentile ∧ ¬(proclaimTo Catalog.gentile → ∃ p, stoodBy p) := by
  refine ⟨purpose help,?_⟩
  intro rule
  obtain ⟨p,h⟩ := rule (purpose help)
  exact deserted p h

/-! 2Ti.4.19 2Ti.4.20 2Ti.4.21 2Ti.4.22 | erastus corinth trophimus miletus priscilla aquila onesiphorus eubulus pudens linus claudia jesus | Which greetings go in opposite directions, and where did the two companions stay?
Prisca, Aquila and the household of Onesiphorus are to be greeted. Eubulus, Pudens, Linus and Claudia send greetings. Erastus and the sick Trophimus are associated with Corinth and Miletus respectively. The blessing invokes Jesus. A household here is indexed by its head. -/
theorem left (place : Talmud.Person → Catalog.Entry)
    (sick salute household sends blessing : Talmud.Person → Prop)
    (first : place Catalog.erastus = Catalog.corinth)
    (second : place Catalog.trophimus = Catalog.miletus ∧ sick Catalog.trophimus)
    (outgoing : salute Catalog.priscilla ∧ salute Catalog.aquila ∧ household Catalog.onesiphorus)
    (incoming : ∀ p ∈ [Catalog.eubulus,Catalog.pudens,Catalog.linus,Catalog.claudia], sends p)
    (close : blessing Catalog.jesus) :
    place Catalog.erastus ≠ place Catalog.trophimus ∧ sick Catalog.trophimus ∧
    (salute Catalog.priscilla ∧ salute Catalog.aquila ∧ household Catalog.onesiphorus) ∧
    sends Catalog.eubulus ∧ sends Catalog.pudens ∧ sends Catalog.linus ∧ sends Catalog.claudia ∧ blessing Catalog.jesus := by
  rw [first,second.1]
  exact ⟨by decide,second.2,outgoing,incoming _ (by decide),incoming _ (by decide),incoming _ (by decide),incoming _ (by decide),close⟩

end Bible.TimothyCharges
