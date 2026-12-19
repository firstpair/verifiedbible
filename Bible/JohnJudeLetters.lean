import Bible.Catalog

namespace Bible.JohnJudeLetters

-- Jude’s three examples of judgment (Jude 5–7) and three ways of error (Jude 11).
def judgments : List String := ["the people saved out of Egypt", "the angels", "Sodom and Gomorrha"]
def ways : List String := ["Cain", "Balaam", "Core"]

/-! 3Jn.1.1 3Jn.1.2 3Jn.1.3 3Jn.1.4 | gaius-g1050j | Does any reported joy exceed hearing that Gaius walks in truth?
The brethren testify to Gaius’s walk. The ancient describes hearing of his children in the truth as unsurpassed. If this report is one of those occasions, adding any proposed rival to the comparison leaves its maximum unchanged. A tie remains possible. -/
theorem noGreater (report : Talmud.Person → Nat)
    (children other : Nat)
    (testimony : report Catalog.«gaius-g1050j» = children)
    (bound : other ≤ children) :
    max other (report Catalog.«gaius-g1050j») = report Catalog.«gaius-g1050j» ∧
    ¬report Catalog.«gaius-g1050j» < other := by
  rw [testimony]
  exact ⟨by omega,Nat.not_lt.mpr bound⟩

/-! 3Jn.1.1 3Jn.1.5 3Jn.1.6 3Jn.1.7 3Jn.1.8 | gentile gaius-g1050j | Can the travellers have received nothing from the Gentiles and still have help on their way?
The letter reports their refusal of aid from one source and urges hospitality from the addressee. With a positive contribution from Gaius this gives positive total support. The letter describes that act of reception as cooperation in the truth. -/
theorem fellowHelpers (fromGroup : Catalog.Entry → Nat)
    (fromHost : Talmud.Person → Nat)
    (noneTaken : fromGroup Catalog.gentile = 0)
    (helper : Talmud.Person → Prop)
    (receive : ∀ p, 0 < fromHost p → helper p) :
    0 < fromHost Catalog.«gaius-g1050j» →
    0 < fromGroup Catalog.gentile + fromHost Catalog.«gaius-g1050j» ∧ helper Catalog.«gaius-g1050j» := by
  intro support
  rw [noneTaken,Nat.zero_add]
  exact ⟨support,receive _ support⟩

/-! 3Jn.1.9 3Jn.1.10 | diotrephes | What additional action is charged against Diotrephes beyond his own refusal of hospitality?
The writer says Diotrephes refuses the brethren himself and expels those who receive them. Thus a host who received the brethren is distinct from Diotrephes and falls under the second charge. -/
theorem diotrephes (receives : Talmud.Person → Prop)
    (expels : Talmud.Person → Talmud.Person → Prop)
    (refusal : ¬receives Catalog.diotrephes)
    (action : ∀ host, receives host → expels Catalog.diotrephes host) :
    ∀ host, receives host → host ≠ Catalog.diotrephes ∧ expels Catalog.diotrephes host := by
  intro host h
  exact ⟨fun e => refusal (e ▸ h),action host h⟩

/-! 3Jn.1.11 3Jn.1.12 | demetrius-john | Which testimony about Demetrius survives if the writer’s own witness is set aside?
Verse eleven gives a rule about doing good. Verse twelve places three descriptions of testimony side by side. Removing the writer’s testimony leaves the general report and that of the truth itself. This count concerns descriptions, without assuming independent witnesses. -/
theorem ofGod (testimony : Talmud.Person → List String)
    (report : testimony Catalog.«demetrius-john» = ["all","truth","writer"])
    (doesGood ofGod : Talmud.Person → Prop)
    (rule : ∀ p, doesGood p → ofGod p) :
    (testimony Catalog.«demetrius-john»).erase "writer" = ["all","truth"] ∧
    (¬ofGod Catalog.«demetrius-john» → ¬doesGood Catalog.«demetrius-john») := by
  rw [report]
  exact ⟨by decide,fun absent action => absent (rule _ action)⟩

/-! 3Jn.1.13 3Jn.1.14 |  | Does deferring the remaining matters prevent a personal greeting in this letter?
The request to greet friends by name appears in the present message. The other matters are reserved for a hoped-for meeting. Keeping the two subjects distinct does not assert that the meeting occurred. -/
theorem mouthToMouth (writes defers : String → Prop)
    (sent : writes "greet the friends by name")
    (other : defers "remaining matters")
    (held : ∀ s, defers s → ¬writes s) :
    ∃ now later, writes now ∧ defers later ∧ now ≠ later := by
  refine ⟨_,_,sent,other,?_⟩
  intro same
  exact held _ other (same ▸ sent)

/-! 2Jn.1.1 2Jn.1.2 2Jn.1.3 | jesus | Does the greeting extend to the children as well as the lady Elect?
The greeting to the lady and her children includes grace, mercy and peace from the Father and Jesus Christ. A child in the addressed household is included. The argument leaves the interpretation of “Elect” open. -/
theorem elect (child : Nat → Prop)
    (lady : Nat)
    (blessing : Talmud.Person → Nat → String → Prop)
    (greeting : ∀ p, p = lady ∨ child p → ∀ gift ∈ ["grace","mercy","peace"], blessing Catalog.jesus p gift) :
    blessing Catalog.jesus lady "peace" ∧ ∀ c, child c →
    blessing Catalog.jesus c "grace" ∧ blessing Catalog.jesus c "mercy" ∧ blessing Catalog.jesus c "peace" := by
  refine ⟨greeting _ (.inl rfl) _ (by decide),?_⟩
  intro c hc
  have all := greeting c (.inr hc)
  exact ⟨all _ (by decide),all _ (by decide),all _ (by decide)⟩

/-! 2Jn.1.4 2Jn.1.5 2Jn.1.6 |  | Can a command be urged again without originating at the time of the letter?
The letter renews the appeal to love one another. Its readers have heard the command from the beginning. A later appeal is compatible with an earlier hearing, and its date cannot be the date of first hearing. -/
theorem notNew (first heard appeal : Nat)
    (beginning : first ≤ heard)
    (already : heard < appeal)
    (command : Nat → String)
    (before : command heard = "love one another")
    (now : command appeal = "love one another") :
    command appeal = command heard ∧ first ≠ appeal ∧ 0 < appeal - first := by
  exact ⟨now.trans before.symm,by omega,by omega⟩

/-! 2Jn.1.7 2Jn.1.8 2Jn.1.9 | jesus | How does possession of the Father bear on the warning about revolt?
Verse nine attaches possession of the Father and the Son to continuing in Christ’s teaching. Its warning concerns one who revolts and fails to continue. Under those two implications a reader who lacks the Father cannot be among those continuing. -/
theorem hathNot (continues : Talmud.Person → Prop)
    (revolts hasFather hasSon : Prop)
    (assurance : continues Catalog.jesus → hasFather ∧ hasSon)
    (loss : revolts ∧ ¬continues Catalog.jesus → ¬hasFather) :
    (¬hasFather → ¬continues Catalog.jesus) ∧ (revolts → hasFather → continues Catalog.jesus) := by
  constructor
  · exact fun absent h => absent (assurance h).1
  · intro leaves present
    apply Classical.byContradiction
    intro missing
    exact loss ⟨leaves,missing⟩ present

/-! 2Jn.1.10 2Jn.1.11 |  | What does the warning about a greeting imply for one who refuses to share in the visitor’s works?
The condition is a visitor who fails to bring the teaching. In that setting saying God speed is treated as participation. Refusing participation rules out the greeting. The condition matters to the inference. -/
theorem godspeed (comes teaches greets shares : Prop)
    (warning : comes → ¬teaches → greets → shares) :
    comes → ¬shares → (greets → teaches) ∧ (¬teaches → ¬greets) := by
  intro visit apart
  constructor
  · intro salute
    apply Classical.byContradiction
    intro lacks
    exact apart (warning visit lacks salute)
  · exact fun lacks salute => apart (warning visit lacks salute)

/-! 2Jn.1.12 2Jn.1.13 |  | What remains for a meeting when the sister’s children have already sent greetings?
The closing greeting is sent in writing. The writer hopes to speak in person for the sake of fuller joy. If the rest is deferred until such a meeting, the existing greeting supplies an example of a message conveyed before it. -/
theorem faceToFace (meeting written : Nat)
    (earlier : written < meeting)
    (greet discuss : Nat → Prop)
    (salute : greet written)
    (reserve : ∀ t, discuss t → meeting ≤ t) :
    ∃ t, greet t ∧ ¬discuss t ∧ t < meeting := by
  exact ⟨written,salute,fun h => Nat.not_le.mpr earlier (reserve _ h),earlier⟩

/-! Phm.1.1 Phm.1.2 Phm.1.3 | paul timothy philemon apphia archippus jesus | Which people are named before the household church in the greeting?
Paul and Timothy introduce the letter. Three people receive it by name and the church in the house is addressed collectively. Appia and Archippus therefore share the greeting even though the appeal later uses the singular. -/
theorem addressees (senders readers : List Talmud.Person)
    (first : senders = [Catalog.paul,Catalog.timothy])
    (next : readers = [Catalog.philemon,Catalog.apphia,Catalog.archippus])
    (prisonerOf : Talmud.Person → Talmud.Person → Prop)
    (bound : prisonerOf Catalog.paul Catalog.jesus)
    (salute : Talmud.Person → Prop)
    (grace : ∀ p ∈ readers, salute p) :
    senders.filter (fun p => readers.contains p) = [] ∧ readers.length + 1 = 4 ∧
    prisonerOf Catalog.paul Catalog.jesus ∧ salute Catalog.apphia ∧ salute Catalog.archippus := by
  rw [first,next]
  exact ⟨by decide,rfl,bound,grace _ (by rw [next]; decide),grace _ (by rw [next]; decide)⟩

/-! Phm.1.1 Phm.1.4 Phm.1.5 Phm.1.6 Phm.1.7 | philemon jesus | What grounds the thanks and consolation reported to Philemon?
The writer hears of faith in Jesus and of charity toward the saints. Their refreshment explains his joy. The two grounds support both thanksgiving and consolation in the reading below. -/
theorem refreshed (faith : Talmud.Person → Talmud.Person → Prop)
    (refreshes thanks joy : Talmud.Person → Prop)
    (heard : faith Catalog.philemon Catalog.jesus)
    (work : refreshes Catalog.philemon)
    (prayer : ∀ p, faith p Catalog.jesus → refreshes p → thanks p)
    (comfort : ∀ p, refreshes p → joy p) :
    ∃ p, faith p Catalog.jesus ∧ thanks p ∧ joy p := by
  exact ⟨Catalog.philemon,heard,prayer _ heard work,comfort _ work⟩

/-! Phm.1.1 Phm.1.8 Phm.1.9 Phm.1.10 Phm.1.11 Phm.1.12 | paul jesus philemon onesimus | What change in Onesimus does Paul invoke in asking for his reception?
Paul’s authority to command in Christ is distinct from the request he actually makes. The earlier description of Onesimus is reversed with respect to Philemon and his present service benefits Paul as well. -/
theorem beseech (mayCommand : Talmud.Person → Talmud.Person → Prop)
    (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (before now : Talmud.Person → Talmud.Person → Prop)
    (authority : mayCommand Catalog.paul Catalog.jesus)
    (appeal : asks Catalog.paul Catalog.philemon Catalog.onesimus)
    (past : ¬before Catalog.onesimus Catalog.philemon)
    (present : ∀ p ∈ [Catalog.paul,Catalog.philemon], now Catalog.onesimus p) :
    mayCommand Catalog.paul Catalog.jesus ∧ asks Catalog.paul Catalog.philemon Catalog.onesimus ∧
    now Catalog.onesimus Catalog.paul ∧ now Catalog.onesimus Catalog.philemon ∧ before ≠ now := by
  refine ⟨authority,appeal,present _ (by decide),present _ (by decide),?_⟩
  intro same
  rw [same] at past
  exact past (present _ (by decide))

/-! Phm.1.1 Phm.1.9 Phm.1.10 Phm.1.11 Phm.1.12 Phm.1.13 Phm.1.14 Phm.1.15 Phm.1.16 | paul onesimus philemon | Does Paul’s wish to retain Onesimus override Philemon’s consent?
Paul wants Onesimus to minister to him, yet rules out acting without counsel. On this reading a wish can be present while actual retention is barred. The appeal to receive a brother goes beyond the proposed service. -/
theorem brother (desires keeps consulted brother : Talmud.Person → Talmud.Person → Prop)
    (wish : desires Catalog.paul Catalog.onesimus)
    (condition : keeps Catalog.paul Catalog.onesimus → consulted Catalog.paul Catalog.philemon)
    (appeal : brother Catalog.philemon Catalog.onesimus) :
    ¬consulted Catalog.paul Catalog.philemon → desires Catalog.paul Catalog.onesimus ∧
    ¬keeps Catalog.paul Catalog.onesimus ∧ brother Catalog.philemon Catalog.onesimus := by
  exact fun without => ⟨wish,fun h => without (condition h),appeal⟩

/-! Phm.1.1 Phm.1.10 Phm.1.17 Phm.1.18 Phm.1.19 Phm.1.20 Phm.1.21 | paul philemon onesimus jesus | What would remain of a debt charged to Paul if he carried out his promise in full?
The letter puts any liability of Onesimus on Paul’s account. Repayment is a promise. Under full payment the balance would be zero. No amount, actual payment or reduction for Philemon’s personal obligation is assumed. -/
theorem account (debt pledge : Talmud.Person → Talmud.Person → Nat)
    (paid : Nat)
    (charge : pledge Catalog.paul Catalog.philemon = debt Catalog.onesimus Catalog.philemon)
    (limit : paid ≤ pledge Catalog.paul Catalog.philemon)
    (refresh : Talmud.Person → Talmud.Person → Prop)
    (request : refresh Catalog.philemon Catalog.jesus) :
    refresh Catalog.philemon Catalog.jesus ∧
    (debt Catalog.onesimus Catalog.philemon - paid = 0 ↔ paid = pledge Catalog.paul Catalog.philemon) ∧
    (debt Catalog.onesimus Catalog.philemon = 0 → paid = 0) := by
  exact ⟨request,by omega,by omega⟩

/-! Phm.1.22 Phm.1.23 Phm.1.24 Phm.1.25 | epaphras jesus mark aristarchus demas luke | Which of the five senders is identified as a fellow prisoner?
After the request for lodging, Epaphras greets as a fellow prisoner in Jesus. Mark, Aristarchus, Demas and Luke follow as fellow workers. Erasing the first name from the five leaves exactly the four in the second description. -/
theorem greetings (fellowPrisonerIn : Talmud.Person → Talmud.Person → Prop)
    (first : fellowPrisonerIn Catalog.epaphras Catalog.jesus) :
    let workers := [Catalog.mark,Catalog.aristarchus,Catalog.demas,Catalog.luke]
  let senders := Catalog.epaphras :: workers
  senders.Nodup ∧ senders.length = 5 ∧ senders.erase Catalog.epaphras = workers ∧ fellowPrisonerIn Catalog.epaphras Catalog.jesus := by
  exact ⟨by decide,rfl,by decide,first⟩

/-! Jud.1.1 Jud.1.2 Jud.1.3 Jud.1.4 | jude jesus james-g2385i | Which obligation does Jude draw from the intrusion described in his opening?
Jude identifies himself as servant of Jesus and brother of James. The warning concerns entrants who deny Jesus. On the stated reasoning their presence calls for an appeal to defend the faith already delivered. -/
theorem once (serves brother : Talmud.Person → Talmud.Person → Prop)
    (writer : serves Catalog.jude Catalog.jesus)
    (family : brother Catalog.jude Catalog.«james-g2385i»)
    (entered : Nat → Prop)
    (denies : Nat → Talmud.Person → Prop)
    (calls : Talmud.Person → Prop)
    (intrusion : ∃ p, entered p ∧ denies p Catalog.jesus)
    (reason : ∀ p, entered p → denies p Catalog.jesus → calls Catalog.jude) :
    ∃ writer, serves writer Catalog.jesus ∧ brother writer Catalog.«james-g2385i» ∧ calls writer := by
  obtain ⟨p,h,d⟩ := intrusion
  exact ⟨Catalog.jude,writer,family,reason p h d⟩

/-! Jud.1.5 Jud.1.6 Jud.1.7 | jesus egypt sodom gomorrah | Does rescue from Egypt exclude a later judgment in the examples of Jude?
The first example in the Douay text names Jesus. The later unbelief of some among those rescued refutes an inference to permanent immunity. The angels and the cities of Sodom and Gomorrha occupy the next two positions in the list. -/
theorem three (rescued : Talmud.Person → Catalog.Entry → Nat → Prop)
    (judged : Nat → Prop)
    (someLost : ∃ p, rescued Catalog.jesus Catalog.egypt p ∧ judged p)
    (cities : List Catalog.Entry)
    (examples : cities = [Catalog.sodom,Catalog.gomorrah]) :
    judgments.length = 3 ∧ cities.length = 2 ∧
    ¬∀ p, rescued Catalog.jesus Catalog.egypt p → ¬judged p := by
  obtain ⟨p,save,lost⟩ := someLost
  rw [examples]
  exact ⟨rfl,rfl,fun rule => rule p save lost⟩

/-! Jud.1.8 Jud.1.9 Jud.1.10 | michael satan moses | Does disputing about the body of Moses entail a railing judgment?
Michael disputes with the devil and leaves the rebuke to the Lord. This is a counterexample to treating every dispute as an instance of railing speech. -/
theorem michael (disputes : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (rails : Talmud.Person → Catalog.Entry → Prop)
    (body : disputes Catalog.michael Catalog.satan Catalog.moses)
    (restraint : ¬rails Catalog.michael Catalog.satan) :
    ¬∀ a b c, disputes a b c → rails a b := by
  exact fun general => restraint (general _ _ _ body)

/-! Jud.1.11 Jud.1.12 Jud.1.13 | cain balaam korah | Which of the three examples is associated with reward and which with contradiction?
Cain, Balaam and Core are aligned with the way, the error for reward and the contradiction. In the images that follow, movement is compatible with a lack of water. A wind-driven cloud supplies the example before the raging waves of the sea. -/
theorem threeWays (figures : List Talmud.Person)
    (parallel : figures = [Catalog.cain,Catalog.balaam,Catalog.korah])
    (driven wet : String → Prop)
    (wind : driven "clouds")
    (empty : ¬wet "clouds") :
    let rows := ways.zip figures
    rows[1]? = some ("Balaam",Catalog.balaam) ∧ rows.getLast? = some ("Core",Catalog.korah) ∧
    ¬∀ thing, driven thing → wet thing := by
  rw [parallel]
  exact ⟨by decide,by decide,fun law => empty (law _ wind)⟩

/-! Gen.4.17 Gen.5.3 Gen.5.6 Gen.5.9 Gen.5.12 Gen.5.15 Gen.5.18 Jud.1.14 Jud.1.15 Jud.1.16 | seth adam enosh kenan mahalalel jared enoch enoch-h2585g cain | How does counting from Adam place Enoch seventh?
The six father links in Genesis 5 run through Seth, Enos, Cainan, Malaleel and Jared. Counting Adam himself gives the ordinal used by Jude. The line distinguishes this Enoch from the son of Cain. -/
theorem seventh (father : Talmud.Person → Talmud.Person)
    (a : father Catalog.seth = Catalog.adam)
    (b : father Catalog.enosh = Catalog.seth)
    (c : father Catalog.kenan = Catalog.enosh)
    (d : father Catalog.mahalalel = Catalog.kenan)
    (e : father Catalog.jared = Catalog.mahalalel)
    (f : father Catalog.enoch = Catalog.jared)
    (other : father Catalog.«enoch-h2585g» = Catalog.cain) :
    father (father (father (father (father (father Catalog.enoch))))) = Catalog.adam ∧
    [Catalog.adam,Catalog.seth,Catalog.enosh,Catalog.kenan,Catalog.mahalalel,Catalog.jared,Catalog.enoch].idxOf Catalog.enoch + 1 = 7 ∧
    father Catalog.enoch ≠ father Catalog.«enoch-h2585g» := by
  rw [f,e,d,c,b,a,other]
  decide

/-! Jud.1.17 Jud.1.18 Jud.1.19 | jesus | Which features of the present description echo the apostles’ warning?
The letter asks its readers to recall an earlier warning by the apostles of Jesus. The two descriptions share pursuit of one’s own desires. Separation and absence of the Spirit are explicit in the later description. -/
theorem mockers (warning : Talmud.Person → List String)
    (earlier : warning Catalog.jesus = ["mockery","own desires"])
    (later : List String)
    (now : later = ["own desires","separation","without the Spirit"]) :
    (warning Catalog.jesus).filter (fun x => later.contains x) = ["own desires"] ∧
    "separation" ∈ later ∧ "without the Spirit" ∉ warning Catalog.jesus := by
  rw [earlier,now]
  decide

/-! Jud.1.20 Jud.1.21 Jud.1.22 Jud.1.23 | jesus | Do the three pastoral responses reduce to the single instruction to reprove?
The appeal to await the mercy of Jesus is followed by different responses. Reproof, rescue from fire and mercy in fear are distinguished. The last two remain when reproof is taken out. This division follows the wording of the Douay edition. -/
theorem threeWaysOfMercy (waitFor : Talmud.Person → Prop)
    (mercy : waitFor Catalog.jesus)
    (actions : List String)
    (directions : actions = ["reprove","pull out of the fire","show mercy in fear"]) :
    waitFor Catalog.jesus ∧ actions.erase "reprove" = ["pull out of the fire","show mercy in fear"] ∧
    ¬∀ a ∈ actions, a = "reprove" := by
  rw [directions]
  exact ⟨mercy,by decide,by simp⟩

/-! Jud.1.24 Jud.1.25 | jesus | How do the four terms of praise extend beyond the present?
The doxology gives glory, magnificence, empire and power through Jesus. Applying the three time descriptions to each of the four terms gives twelve pairings, including power before all ages and glory for all ages. -/
theorem doxology (through : Talmud.Person → List String)
    (honours : through Catalog.jesus = ["glory","magnificence","empire","power"])
    (times : List String)
    (scope : times = ["before all ages","now","for all ages"]) :
    let pairs := (through Catalog.jesus).flatMap fun word => times.map fun t => (word,t)
    pairs.length = 12 ∧ ("power","before all ages") ∈ pairs ∧ ("glory","for all ages") ∈ pairs := by
  rw [honours,scope]
  decide

end Bible.JohnJudeLetters
