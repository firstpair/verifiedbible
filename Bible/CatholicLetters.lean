import Bible.Catalog

namespace Bible.CatholicLetters

-- The ladder of virtues added to faith (2 Peter 1:5–7).
def ladder : List String :=
  ["faith", "virtue", "knowledge", "abstinence", "patience", "godliness", "love of brotherhood", "charity"]

-- The three witnesses in heaven and on earth (1 John 5:7–8).
def inHeaven : List String := ["the Father", "the Word", "the Holy Ghost"]
def onEarth : List String := ["the spirit", "the water", "the blood"]

/-! 2Pe.1.1 2Pe.1.2 2Pe.1.3 2Pe.1.4 | peter jesus | How does Peter connect the recipients’ faith with participation in the divine nature?
Peter addresses those who share his faith in Jesus. For anyone in that audience the promises give participation as their aim, together with escape from corruption. This describes the purpose of the promises without inferring that every recipient has already attained it. -/
theorem partakers (apostle shares : Talmud.Person → Talmud.Person → Prop)
    (servant : apostle Catalog.peter Catalog.jesus)
    (audience promised escape participation : Talmud.Person → Prop)
    (greeting : ∀ p, audience p → shares p Catalog.peter)
    (gift : ∀ p, apostle Catalog.peter Catalog.jesus → shares p Catalog.peter → promised p)
    (aim : ∀ p, promised p → escape p ∧ participation p) :
    ∀ p, audience p → shares p Catalog.peter ∧ escape p ∧ participation p := by
  intro p h
  have s := greeting p h
  exact ⟨s,aim p (gift p servant s)⟩

/-! 2Pe.1.5 2Pe.1.6 2Pe.1.7 2Pe.1.8 2Pe.1.9 | jesus | Which virtues connect faith to charity, and what would barrenness imply?
The eight terms run from faith to charity, with love of brotherhood just before charity. Abundance in all eight is sufficient for fruitfulness in the knowledge of Jesus. Failure of that result excludes abundance in the entire sequence. -/
theorem rungs (abounds : String → Prop)
    (fruitful : Talmud.Person → Prop)
    (effect : (∀ v ∈ ladder, abounds v) → fruitful Catalog.jesus) :
    ladder.length = 8 ∧ ladder.head? = some "faith" ∧
    ladder.drop 6 = ["love of brotherhood","charity"] ∧
    (¬fruitful Catalog.jesus → ¬∀ v ∈ ladder, abounds v) := by
  exact ⟨rfl,rfl,rfl,fun no all => no (effect all)⟩

/-! 2Pe.1.10 2Pe.1.11 2Pe.1.12 2Pe.1.13 2Pe.1.14 2Pe.1.15 | jesus | Why does the author seek a way to remind readers after his death?
The call to diligence comes with an assurance of entrance into the kingdom of Jesus. The author describes his approaching death as a reason for leaving reminders. A later remembrance can concern the very instruction received during his life. -/
theorem sure (exhort death later : Nat)
    (before : exhort < death)
    (after : death < later)
    (remembered : Nat → Nat → Prop)
    (provision : remembered later exhort)
    (diligent : Prop)
    (kingdom : Talmud.Person → Prop)
    (assurance : diligent → kingdom Catalog.jesus) :
    ∃ a b, a < death ∧ death < b ∧ a < b ∧ remembered b a ∧ (¬kingdom Catalog.jesus → ¬diligent) := by
  exact ⟨exhort,later,before,after,Nat.lt_trans before after,provision,fun no d => no (assurance d)⟩

/-! 2Pe.1.16 2Pe.1.17 2Pe.1.18 | jesus | What makes the account of the mountain a claim to firsthand testimony?
The witnesses report both seeing Jesus’ greatness and hearing the voice in his presence. A single witness in that company has both kinds of evidence. This records the form of the testimony and makes no independent historical finding. -/
theorem holyMount (there : Nat → Prop)
    (saw heard : Nat → Talmud.Person → Prop)
    (company : ∃ n, there n)
    (eyes : ∀ n, there n → saw n Catalog.jesus)
    (ears : ∀ n, there n → heard n Catalog.jesus) :
    (∃ n, saw n Catalog.jesus ∧ heard n Catalog.jesus) ∧ ¬∀ n, there n → ¬heard n Catalog.jesus := by
  obtain ⟨n,t⟩ := company
  exact ⟨⟨n,eyes n t,ears n t⟩,fun all => all n t (ears n t)⟩

/-! 2Pe.1.19 2Pe.1.20 2Pe.1.21 |  | What kind of account of the origin of prophecy does the passage exclude?
The comparison with a lamp invites attention. The argument about origin contrasts human initiative with speaking under inspiration. An account giving human will as the source of every prophecy conflicts with even one instance of the stated pattern. -/
theorem notByMan (prophecy byWill inspired : Nat → Prop)
    (instanceOf : ∃ n, prophecy n)
    (origin : ∀ n, prophecy n → inspired n ∧ ¬byWill n) :
    ∃ n, prophecy n ∧ inspired n ∧ ¬byWill n ∧ ¬(∀ p, prophecy p → byWill p) := by
  obtain ⟨n,h⟩ := instanceOf
  obtain ⟨i,w⟩ := origin n h
  exact ⟨n,h,i,w,fun all => w (all n h)⟩

/-! 2Pe.2.1 2Pe.2.2 2Pe.2.3 |  | Does attracting followers remove the danger described for false teachers?
Teachers who deny the one who bought them are said to bring destruction on themselves. The warning also says they attract followers. These premises give an instance where popularity accompanies the threatened judgment. -/
theorem denying (teacher denies judged followed : Nat → Prop)
    (report : ∃ n, teacher n ∧ followed n)
    (denial : ∀ n, teacher n → denies n)
    (warning : ∀ n, denies n → judged n) :
    ¬∀ n, followed n → ¬judged n := by
  obtain ⟨n,t,f⟩ := report
  exact fun safe => safe n f (warning n (denial n t))

/-! 1Pe.3.20 2Pe.2.4 2Pe.2.5 2Pe.2.6 2Pe.2.7 2Pe.2.8 2Pe.2.9 2Pe.2.10 | noah sodom gomorrah lot | How do the flood and the two ruined cities illustrate rescue amid judgment?
Noe is numbered eighth, leaving seven companions. Lot’s deliverance is set beside the overthrow of Sodom and Gomorrha. In both examples a named person is preserved amid a catastrophe. The conclusion keeps the fate of each city separate from that of the person. -/
theorem eighth (companions : Nat)
    (eighth : companions + 1 = 8)
    (preserved : Talmud.Person → Prop)
    (overthrown : Catalog.Entry → Prop)
    (flood : preserved Catalog.noah)
    (cities : ∀ city ∈ [Catalog.sodom,Catalog.gomorrah], overthrown city)
    (rescue : preserved Catalog.lot) :
    companions = 7 ∧ (∀ p ∈ [Catalog.noah,Catalog.lot], preserved p) ∧
    overthrown Catalog.sodom ∧ overthrown Catalog.gomorrah := by
  refine ⟨by omega, ?_,cities _ (by decide),cities _ (by decide)⟩
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact flood
  · exact rescue

/-! Num.22.5 Num.22.28 Num.22.29 Num.22.30 2Pe.2.11 2Pe.2.12 2Pe.2.13 2Pe.2.14 2Pe.2.15 2Pe.2.16 | balaam beor | Whose folly does the speaking beast check in the account of unjust gain?
The letter identifies Balaam by his father Bosor, called Beor in the directory. The prophet who loved the wages of injustice is also the one checked by the animal. The example provides a rebuked prophet even though the latter ordinarily has the gift of speech. -/
theorem dumbBeast (son : Talmud.Person → Talmud.Person → Prop)
    (prophet greedy checkedByBeast : Talmud.Person → Prop)
    (identity : son Catalog.balaam Catalog.beor)
    (wages : greedy Catalog.balaam)
    (rebuke : prophet Catalog.balaam ∧ checkedByBeast Catalog.balaam) :
    (∃ p, son p Catalog.beor ∧ greedy p ∧ checkedByBeast p) ∧
    ¬∀ p, prophet p → ¬checkedByBeast p := by
  exact ⟨⟨Catalog.balaam,identity,wages,rebuke.2⟩,fun rule => rule _ rebuke.1 rebuke.2⟩

/-! 2Pe.2.17 2Pe.2.18 2Pe.2.19 2Pe.2.20 2Pe.2.21 2Pe.2.22 | jesus | What changes when someone who escaped the world’s pollutions is overcome again?
After the image of waterless fountains comes a warning about promises of freedom. Knowing Jesus is associated with escape. Renewed defeat brings enslavement, with the final condition worse than the first. The comparison assumes an actual return to captivity. -/
theorem returned (escapeThrough : Nat → Talmud.Person → Prop)
    (overcome slave worse : Nat → Prop)
    (bond : ∀ p, overcome p → slave p)
    (lastState : ∀ p, escapeThrough p Catalog.jesus → overcome p → worse p) :
    ∀ p, escapeThrough p Catalog.jesus → overcome p → slave p ∧ worse p := by
  exact fun p e h => ⟨bond p h,lastState p e h⟩

/-! 2Pe.3.1 2Pe.3.2 2Pe.3.3 2Pe.3.4 2Pe.3.5 2Pe.3.6 2Pe.3.7 |  | What answer does the flood give to the claim that everything continues unchanged?
The world formed through water is described as perishing by inundation. That single change contradicts the universal premise of the scoffers. The separate statement about fire places a further judgment after the present. -/
theorem waterThenFire (creation flood now fire : Nat)
    (past : creation < flood ∧ flood < now)
    (future : now < fire)
    (changed : Nat → Prop)
    (overflow : changed flood) :
    (¬∀ t, creation < t → t < now → ¬changed t) ∧ flood < fire := by
  exact ⟨fun constant => constant flood past.1 past.2 overflow,Nat.lt_trans past.2 future⟩

/-! 2Pe.3.8 2Pe.3.9 2Pe.3.10 |  | Does the comparison of a day and a thousand years fix a date for the coming?
The simile is given in both directions. A relation comparing a day and a thousand years can hold while two proposed times of arrival differ. This shows the limit of the simile taken by itself. It supplies no conversion rule or timetable. -/
theorem thousand (asLongAs : String → String → Prop)
    (simile : asLongAs "day" "thousand years" ∧ asLongAs "thousand years" "day")
    (now : Nat) :
    ∃ a b : Nat, now < a ∧ now < b ∧ a ≠ b ∧
    asLongAs "day" "thousand years" ∧ asLongAs "thousand years" "day" := by
  exact ⟨now+1,now+2,by omega,by omega,by omega,simile⟩

/-! 2Pe.3.11 2Pe.3.12 2Pe.3.13 |  | How is the pair of promised habitations linked with the appeal to holy conduct?
The passage speaks of dissolution, calls for holy conduct, and looks for new heavens and a new earth where justice dwells. The two expectations can be stated together with the obligation without assigning a date. -/
theorem newHeavens (dissolution holyConductDue : Prop)
    (expected just : String → Prop)
    (appeal : dissolution → holyConductDue)
    (change : dissolution)
    (promise : ∀ x ∈ ["new heavens","new earth"], expected x ∧ just x) :
    holyConductDue ∧ expected "new heavens" ∧ expected "new earth" ∧ just "new earth" := by
  exact ⟨appeal change,(promise _ (by decide)).1,promise _ (by decide)⟩

/-! 2Pe.3.14 2Pe.3.15 2Pe.3.16 2Pe.3.17 2Pe.3.18 | paul jesus | Does the remark about Paul’s letters say every passage is difficult?
The writer singles out some hard sayings and warns about their distortion before urging growth in knowledge of Jesus. A single difficult passage rules out universal ease. It cannot establish universal difficulty, as a two-passage example shows. -/
theorem hard (wrote : Talmud.Person → Nat → Prop)
    (hardToRead : Nat → Prop)
    (report : ∃ n, wrote Catalog.paul n ∧ hardToRead n)
    (growInKnowledge : Talmud.Person → Prop)
    (closing : growInKnowledge Catalog.jesus) :
    (¬∀ n, wrote Catalog.paul n → ¬hardToRead n) ∧ growInKnowledge Catalog.jesus ∧
    (∃ d : Bool → Prop, (∃ i, d i) ∧ (∃ j, ¬d j)) := by
  obtain ⟨n,w,h⟩ := report
  exact ⟨fun easy => easy n w h,closing,fun i => i = true,⟨true,rfl⟩,⟨false,by decide⟩⟩

/-! 1Jn.1.1 1Jn.1.2 1Jn.1.3 1Jn.1.4 | jesus | Which experiences ground the declaration made for the sake of fellowship?
Hearing and seeing reappear in the declaration after the opening list adds looking upon and handling. The announced purpose is fellowship with the witnesses and with Jesus. The inference preserves the distinction between an experience and an aim. -/
theorem senses (experienced : String → Prop)
    (experience : ∀ mode ∈ ["heard","seen","looked upon","handled"], experienced mode)
    (declared : Prop)
    (fellowshipWith : Talmud.Person → Prop)
    (witness : experienced "heard" → experienced "seen" → declared)
    (aim : declared → fellowshipWith Catalog.jesus) :
    experienced "handled" ∧ declared ∧ fellowshipWith Catalog.jesus := by
  have d := witness (experience _ (by decide)) (experience _ (by decide))
  exact ⟨experience _ (by decide),d,aim d⟩

/-! 1Jn.1.5 1Jn.1.6 1Jn.1.7 | jesus | How does the passage distinguish claiming fellowship from walking in the light?
The combination of a claim and a walk in darkness is called a lie. A walk in the light leads to fellowship and cleansing through Jesus. A truthful claim therefore excludes the walk in darkness under the first rule. -/
theorem light (claim dark lie light fellowship : Prop)
    (cleansedBy : Talmud.Person → Prop)
    (falseClaim : claim → dark → lie)
    (promise : light → fellowship ∧ cleansedBy Catalog.jesus) :
    (claim → ¬lie → ¬dark) ∧ (light → cleansedBy Catalog.jesus ∧ fellowship) := by
  exact ⟨fun c honest d => honest (falseClaim c d),fun l => ⟨(promise l).2,(promise l).1⟩⟩

/-! 1Jn.1.8 1Jn.1.9 1Jn.1.10 |  | Which two attitudes toward sin lead to different consequences?
A claim of sinlessness brings self-deception. Confession is followed by forgiveness and cleansing. Honesty therefore excludes the first claim, while confession provides both results of the promise. -/
theorem confess (claimsNone selfDeceived confesses forgiven clean : Prop)
    (denial : claimsNone → selfDeceived)
    (promise : confesses → forgiven ∧ clean) :
    ¬selfDeceived → confesses → ¬claimsNone ∧ clean ∧ forgiven := by
  exact fun honest c => ⟨fun d => honest (denial d),(promise c).2,(promise c).1⟩

/-! 1Jn.2.1 1Jn.2.2 1Jn.2.3 1Jn.2.4 1Jn.2.5 1Jn.2.6 | jesus | What does a truthful claim to know him require, even when an advocate is available?
The passage provides for advocacy by Jesus in the event of sin. It also calls a claim to knowledge a lie when the commandments are disregarded. Both statements apply without making advocacy a license to disregard them. -/
theorem keep (advocate : Talmud.Person → Prop)
    (sin claim keeps lies : Prop)
    (help : sin → advocate Catalog.jesus)
    (test : claim → ¬keeps → lies) :
    sin → claim → ¬lies → advocate Catalog.jesus ∧ keeps := by
  exact fun s c h => ⟨help s,Classical.byContradiction (fun k => h (test c k))⟩

/-! 1Jn.2.7 1Jn.2.8 1Jn.2.9 1Jn.2.10 1Jn.2.11 |  | Can someone love a brother and walk in hatred of that brother under these tests?
Love is associated with remaining in the light, hatred with darkness and blindness. If light and darkness exclude each other in this image, the two states cannot hold together in the same case. -/
theorem lightOrDark (love hate light dark blind : Prop)
    (positive : love → light)
    (negative : hate → dark ∧ blind)
    (opposed : light → ¬dark) :
    ¬(love ∧ hate) ∧ (¬blind → ¬hate) := by
  exact ⟨fun h => opposed (positive h.1) (negative h.2).1,fun sees h => sees (negative h).2⟩

/-! 1Jn.2.12 1Jn.2.13 1Jn.2.14 |  | Do all five editions repeat the address to the fathers?
Count little children and babes in one group. In English, Italian and Latin the fathers are addressed once. Greek and Russian address them again before the last word to the young men. Removing that one address recovers the shorter sequence. The count concerns forms of address, without counting individual recipients. -/
theorem threeAges (shorter longer : List String)
    (west : shorter = ["children","fathers","young men","children","young men"])
    (east : longer = ["children","fathers","young men","children","fathers","young men"]) :
    shorter.length = 5 ∧ longer.length = 6 ∧ longer.eraseIdx 4 = shorter ∧
    shorter.count "fathers" = 1 ∧ longer.count "fathers" = 2 := by
  rw [west,east]; decide

/-! 1Jn.2.15 1Jn.2.16 1Jn.2.17 |  | What does the contrast between passing away and abiding say about the three desires?
The desires of the flesh, the eyes and the pride of life belong to a passing order. The person doing God’s will abides. With passing and abiding taken as opposite outcomes, none of the three can share that person’s outcome. -/
theorem three (outcome : String → String)
    (world : ∀ x ∈ ["flesh","eyes","pride of life"], outcome x = "passes")
    (doer : outcome "one who does the will" = "abides") :
    ∀ x ∈ ["flesh","eyes","pride of life"], outcome x ≠ outcome "one who does the will" := by
  intro x h
  rw [world x h,doer]; decide

/-! 1Jn.2.18 1Jn.2.19 1Jn.2.20 1Jn.2.21 1Jn.2.22 1Jn.2.23 | jesus | How do departure and denial function as separate tests?
The argument from departure assumes that those belonging to the company would have remained. A second test links denial of Jesus as Christ to denial of the Son and hence to lacking the Father. The tests have distinct premises. -/
theorem antichrist (belongs stays deniesSon hasFather : Prop)
    (deniesChrist : Talmud.Person → Prop)
    (continuance : belongs → stays)
    (denial : deniesChrist Catalog.jesus → deniesSon)
    (loss : deniesSon → ¬hasFather) :
    (¬stays → ¬belongs) ∧ (hasFather → ¬deniesChrist Catalog.jesus) := by
  exact ⟨fun went b => went (continuance b),fun h d => loss (denial d) h⟩

/-! 1Jn.2.24 1Jn.2.25 1Jn.2.26 1Jn.2.27 1Jn.2.28 1Jn.2.29 |  | How does keeping the original message lead to confidence at the appearing?
The antecedent is that the message heard from the beginning remains. The promised consequence is abiding in both the Son and the Father. Taking confidence as the purpose of abiding in the Son gives a further consequence in this model. -/
theorem abide (message son father confidence : Prop)
    (promise : message → son ∧ father)
    (aim : son → confidence) :
    (message → father ∧ confidence) ∧ (¬confidence → ¬message) := by
  exact ⟨fun h => ⟨(promise h).2,aim (promise h).1⟩,fun no h => no (aim (promise h).1)⟩

/-! 1Jn.3.1 1Jn.3.2 1Jn.3.3 |  | What is present and what still awaits the manifestation?
The writer affirms present sonship while the future likeness has yet to appear. Seeing is the stated reason for likeness at the manifestation. A present hope can motivate purification before the vision occurs. -/
theorem seeAsHeIs (now appearing : Nat)
    (later : now < appearing)
    (child hope purifies sees likeHim : Nat → Prop)
    (present : child now ∧ hope now)
    (effect : ∀ t, hope t → purifies t)
    (vision : sees appearing)
    (reason : ∀ t, sees t → likeHim t) :
    ∃ t, now < t ∧ child now ∧ purifies now ∧ sees t ∧ likeHim t := by
  exact ⟨appearing,later,present.1,effect _ present.2,vision,reason _ vision⟩

/-! 1Jn.3.4 1Jn.3.5 1Jn.3.6 1Jn.3.7 1Jn.3.8 1Jn.3.9 1Jn.3.10 |  | What do the tests of conduct exclude in the passage about birth from God?
The passage links divine birth with refraining from sin and excludes both injustice and failure to love. Under these tests any of the three failures defeats a claim to satisfy all the conditions. The statement applies the predicates within this passage. -/
theorem born (born sins just loves : Prop)
    (seed : born → ¬sins)
    (justice : ¬just → ¬born)
    (brother : ¬loves → ¬born) :
    sins ∨ ¬just ∨ ¬loves → ¬born := by
  intro h b
  rcases h with s | j | l
  · exact seed b s
  · exact justice j b
  · exact brother l b

/-! Gen.4.8 1Jn.3.11 1Jn.3.12 1Jn.3.13 1Jn.3.14 1Jn.3.15 | cain | What connects the example of Cain with the warning about hatred?
Cain is named as the killer of his brother. The text also calls hatred of a brother murder and excludes abiding life from murderers. Both paths lead to the same exclusion without identifying every act of hatred with Cain’s historical act. -/
theorem passed (killedBro hatesBro murderer life : Talmud.Person → Prop)
    (exampleOf : killedBro Catalog.cain)
    (deed : ∀ p, killedBro p → murderer p)
    (warning : ∀ p, hatesBro p → murderer p)
    (exclusion : ∀ p, murderer p → ¬life p) :
    ¬life Catalog.cain ∧ ∀ p, life p → ¬hatesBro p := by
  exact ⟨exclusion _ (deed _ exampleOf),fun p lives h => exclusion _ (warning p h) lives⟩

/-! 1Jn.3.16 1Jn.3.17 1Jn.3.18 |  | Which circumstances make a refusal of help incompatible with charity in this example?
The person has means, sees a brother’s need and closes his heart. Reading the rhetorical question as excluding abiding charity in that case shows why a verbal assurance alone cannot excuse the refusal. -/
theorem inDeed (means seesNeed closed charity : Prop)
    (question : means → seesNeed → closed → ¬charity) :
    charity → means → seesNeed → ¬closed := by
  exact fun h m n c => question m n c h

/-! 1Jn.3.19 1Jn.3.20 1Jn.3.21 1Jn.3.22 1Jn.3.23 1Jn.3.24 | jesus | Can a claim of obedience be separated from either part of the commandment?
The two parts are faith in the name of Jesus and love for one another. The passage connects keeping the commandments with mutual abiding. The case of an unaccusing heart yields confidence by a separate premise. -/
theorem greater (believesIn : Talmud.Person → Prop)
    (obeys loves accuses confidence abides : Prop)
    (command : obeys → believesIn Catalog.jesus ∧ loves)
    (promise : obeys → abides)
    (heart : ¬accuses → confidence) :
    obeys → ¬accuses → believesIn Catalog.jesus ∧ loves ∧ abides ∧ confidence := by
  exact fun o a => ⟨(command o).1,(command o).2,promise o,heart a⟩

/-! 1Jn.4.1 1Jn.4.2 1Jn.4.3 1Jn.4.4 1Jn.4.5 1Jn.4.6 | jesus | Can the same spirit pass the confession test and dissolve Jesus in the Douay wording?
The test affirms the spirit that confesses Jesus come in the flesh and excludes the spirit described as dissolving Jesus. Applying both implications to a single spirit makes the two descriptions incompatible under this test. -/
theorem tried (confessesFlesh dissolves : Nat → Talmud.Person → Prop)
    (ofGod : Nat → Prop)
    (accept : ∀ s, confessesFlesh s Catalog.jesus → ofGod s)
    (reject : ∀ s, dissolves s Catalog.jesus → ¬ofGod s) :
    ∀ s, confessesFlesh s Catalog.jesus → ¬dissolves s Catalog.jesus := by
  exact fun s c d => reject s d (accept s c)

/-! 1Jn.4.7 1Jn.4.8 1Jn.4.9 1Jn.4.10 1Jn.4.11 1Jn.4.12 |  | What relation between loving and knowing God follows from the two sayings?
The passage gives knowledge as a consequence of love and denies knowledge where love is absent. In classical logic these two directions give an equivalence for those predicates. Birth from God follows from the positive saying as well. -/
theorem charity (loves born knows : Nat → Prop)
    (positive : ∀ p, loves p → born p ∧ knows p)
    (negative : ∀ p, ¬loves p → ¬knows p) :
    ∀ p, (loves p ↔ knows p) ∧ (knows p → born p) := by
  intro p
  have rev : knows p → loves p := fun k => Classical.byContradiction (fun h => negative p h k)
  exact ⟨⟨fun l => (positive p l).2,rev⟩,fun k => (positive p (rev k)).1⟩

/-! 1Jn.4.13 1Jn.4.14 1Jn.4.15 1Jn.4.16 1Jn.4.17 1Jn.4.18 | jesus | If fear remains, what conclusion about perfection in charity is licensed?
The letter connects confession of Jesus with mutual abiding. It attributes the expulsion of fear specifically to perfect charity. The stated condition allows fear to rule out perfection without using it to deny a confession or mutual abiding. -/
theorem castsOut (confessesSon : Talmud.Person → Prop)
    (abides perfect fear : Prop)
    (confession : confessesSon Catalog.jesus → abides)
    (expulsion : perfect → ¬fear) :
    confessesSon Catalog.jesus → fear → abides ∧ ¬perfect := by
  exact fun c f => ⟨confession c,fun p => expulsion p f⟩

/-! 1Jn.4.19 1Jn.4.20 1Jn.4.21 |  | What inconsistency does the passage find between a profession of love and hatred of a brother?
God’s love comes first. The argument then appeals to the visible brother as a test of a profession concerning the unseen God. If the profession is truthful, hatred of the brother is excluded. -/
theorem first (divine human : Nat)
    (before : divine < human)
    (professes hates lies : Prop)
    (test : professes → hates → lies) :
    divine ≠ human ∧ (professes → ¬lies → ¬hates) := by
  exact ⟨Nat.ne_of_lt before,fun p truthful h => truthful (test p h)⟩

/-! 1Jn.5.1 1Jn.5.2 1Jn.5.3 1Jn.5.4 1Jn.5.5 | jesus | How do the sayings about belief, birth and overcoming fit together?
The first description concerns belief that Jesus is the Christ. Birth from God then leads to overcoming the world. Reading the final question as identifying the victor yields the further description of faith in Jesus as Son. -/
theorem victory (believesChrist believesSon : Nat → Talmud.Person → Prop)
    (born victorious : Nat → Prop)
    (newBirth : ∀ p, believesChrist p Catalog.jesus → born p)
    (overcomes : ∀ p, born p → victorious p)
    (question : ∀ p, victorious p → believesSon p Catalog.jesus) :
    ∀ p, believesChrist p Catalog.jesus → victorious p ∧ believesSon p Catalog.jesus := by
  intro p h
  have v := overcomes p (newBirth p h)
  exact ⟨v,question p v⟩

/-! 1Jn.5.6 1Jn.5.7 1Jn.5.8 | jesus | Why can the account of Jesus’ coming by water and blood in this edition exclude water alone?
The Douay lists three witnesses in heaven and three on earth. Water and blood occur in the earthly list. The preceding sentence attributes both to Jesus, ruling out an account in which the second is absent. The lists are counted as written in this edition. -/
theorem witnesses (cameBy : Talmud.Person → String → Prop)
    (coming : ∀ x ∈ ["the water","the blood"], cameBy Catalog.jesus x) :
    inHeaven.length = 3 ∧ onEarth.length = 3 ∧ "the water" ∈ onEarth ∧
    "the blood" ∈ onEarth ∧ ¬(cameBy Catalog.jesus "the water" ∧ ¬cameBy Catalog.jesus "the blood") := by
  exact ⟨rfl,rfl,by decide,by decide,fun h => h.2 (coming _ (by decide))⟩

/-! 1Jn.5.9 1Jn.5.10 1Jn.5.11 1Jn.5.12 1Jn.5.13 |  | What follows from combining the positive and negative statements about having the Son?
Having the Son suffices for having life. Lacking the Son excludes having life. Classical contraposition of the second rule supplies the converse to the first for the same person. -/
theorem hasLife (hasSon hasLife : Nat → Prop)
    (gift : ∀ p, hasSon p → hasLife p)
    (absence : ∀ p, ¬hasSon p → ¬hasLife p) :
    ∀ p, hasSon p ↔ hasLife p := by
  exact fun p => ⟨gift p,fun h => Classical.byContradiction (fun a => absence p a h)⟩

/-! 1Jn.5.14 1Jn.5.15 1Jn.5.16 1Jn.5.17 |  | What is the scope of the instruction to ask for a brother who sins?
The instruction expressly concerns a sin that is not unto death. The writer withholds the instruction in the other case. A pair of models shows why withholding an instruction by itself proves neither a prohibition nor an instruction in that case. -/
theorem notAll (covered : Bool → Prop)
    (scope : ∀ d, covered d ↔ d = false) :
    covered false ∧ ¬covered true ∧
    ∀ choice : Bool, ∃ asks : Bool → Bool, (∀ d, covered d → asks d = true) ∧ asks true = choice := by
  refine ⟨(scope false).mpr rfl,fun h => Bool.noConfusion ((scope true).mp h),?_⟩
  intro choice
  refine ⟨fun d => if d then choice else true,?_,rfl⟩
  intro d h
  rw [(scope d).mp h]; rfl

/-! 1Jn.5.5 1Jn.5.6 1Jn.5.18 1Jn.5.19 1Jn.5.20 1Jn.5.21 | jesus | How does the close connect the coming of the Son, understanding and the warning about idols?
The name index takes the Son here to be Jesus, as identified earlier in the chapter. His coming brings understanding directed toward knowledge of the true God. The final warning asks the readers to guard themselves. It does not report that they have already done so. -/
theorem idols (son came givesUnderstanding : Talmud.Person → Prop)
    (identified : son Catalog.jesus)
    (arrival : ∀ p, son p → came p)
    (gift : ∀ p, son p → came p → givesUnderstanding p)
    (canKnowTrueGod guardCommand : Prop)
    (purpose : ∀ p, givesUnderstanding p → canKnowTrueGod)
    (warning : guardCommand) :
    came Catalog.jesus ∧ givesUnderstanding Catalog.jesus ∧ canKnowTrueGod ∧ guardCommand := by
  have c := arrival _ identified
  have u := gift _ identified c
  exact ⟨c,u,purpose _ u,warning⟩

end Bible.CatholicLetters
