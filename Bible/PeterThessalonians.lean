import Bible.Catalog

namespace Bible.PeterThessalonians

-- The provinces of the dispersion (1 Peter 1:1).
def provinces : List String := ["Pontus", "Galatia", "Cappadocia", "Asia", "Bithynia"]

-- The short commands at the end of 1 Thessalonians (5:16–22).
def commands : List String :=
  ["always rejoice", "pray without ceasing", "in all things give thanks", "extinguish not the spirit",
   "despise not prophecies", "prove all things", "hold fast that which is good",
   "refrain from all appearance of evil"]

/-! 1Pe.1.1 1Pe.1.2 1Pe.1.3 1Pe.1.4 1Pe.1.5 | pontus galatia cappadocia asia bithynia peter jesus | Do the first and last provinces receive the same greeting from Peter?
Peter introduces himself as an apostle of Jesus. There are five different provinces of dispersion. Taking the greeting to cover that list gives both Pontus and Bithynia as recipients without counting the number of strangers in either. -/
theorem dispersed (regions : List Catalog.Entry)
    (listOf : regions = [Catalog.pontus,Catalog.galatia,Catalog.cappadocia,Catalog.asia,Catalog.bithynia])
    (apostle : Talmud.Person → Talmud.Person → Prop)
    (greets : Talmud.Person → Catalog.Entry → Prop)
    (office : apostle Catalog.peter Catalog.jesus)
    (opening : ∀ p, apostle p Catalog.jesus → ∀ r ∈ regions, greets p r) :
    regions.Nodup ∧ regions.length = provinces.length ∧
    greets Catalog.peter Catalog.pontus ∧ greets Catalog.peter Catalog.bithynia := by
  rw [listOf] at opening ⊢
  exact ⟨by decide,rfl,opening _ office _ (by decide),opening _ office _ (by decide)⟩

/-! 1Pe.1.6 1Pe.1.7 1Pe.1.8 1Pe.1.9 | jesus | Does present belief in Jesus require present sight in this description?
The readers are described as loving and believing in someone they have not seen. Even a single reader described that way defeats the proposed requirement. The comparison with gold gives a separate ordering of value in the trial. -/
theorem trial (believes sees loves : Nat → Talmud.Person → Prop)
    (report : ∃ p, believes p Catalog.jesus ∧ loves p Catalog.jesus ∧ ¬sees p Catalog.jesus)
    (faith gold : Nat)
    (trial : gold < faith) :
    (¬∀ p, believes p Catalog.jesus → sees p Catalog.jesus) ∧ (∃ p, loves p Catalog.jesus) ∧ faith ≠ gold := by
  obtain ⟨p,b,l,s⟩ := report
  exact ⟨fun all => s (all _ b),⟨p,l⟩,Nat.ne_of_gt trial⟩

/-! 1Pe.1.10 1Pe.1.11 1Pe.1.12 | jesus | What order did the prophets seek to understand?
The prophecy concerns suffering in Christ followed by glory. Its service is directed to the readers who now hear it. A later glory cannot be the earlier suffering under that ordering. -/
theorem notThemselves (suffering glory : Talmud.Person → Nat)
    (heard servesReaders : Prop)
    (sequence : suffering Catalog.jesus < glory Catalog.jesus)
    (purpose : servesReaders)
    (news : heard) :
    servesReaders ∧ heard ∧ ¬glory Catalog.jesus ≤ suffering Catalog.jesus := by
  exact ⟨purpose,news,Nat.not_le.mpr sequence⟩

/-! 1Pe.1.13 1Pe.1.14 1Pe.1.15 1Pe.1.16 1Pe.1.17 | jesus | Is any area of conduct exempted by the call to holiness?
Hope in the revelation of Jesus accompanies an appeal to holiness in every manner of life. If all conduct of the obedient is subject to that call, even one exempted action would contradict its scope. -/
theorem holy (hopeIn : Talmud.Person → Prop)
    (conduct holyDue : Nat → Prop)
    (obedient : Prop)
    (charge : obedient → hopeIn Catalog.jesus ∧ ∀ a, conduct a → holyDue a) :
    obedient → hopeIn Catalog.jesus ∧ ¬∃ a, conduct a ∧ ¬holyDue a := by
  intro h
  refine ⟨(charge h).1,?_⟩
  rintro ⟨a,c,no⟩
  exact no ((charge h).2 a c)

/-! 1Pe.1.18 1Pe.1.19 1Pe.1.20 1Pe.1.21 | jesus | Can either precious metal serve as the stated price of redemption?
The writer excludes gold and silver, and attributes redemption to the blood of Jesus. He places foreknowledge before the world’s foundation and manifestation in the last times. These premises yield both the exclusion and the order. -/
theorem notGold (metal : String → Prop)
    (blood : Talmud.Person → Prop)
    (price : blood Catalog.jesus)
    (exclusion : ∀ x ∈ ["gold","silver"], ¬metal x)
    (foreknown creation manifest : Nat)
    (order : foreknown < creation ∧ creation ≤ manifest) :
    blood Catalog.jesus ∧ ¬(metal "gold" ∨ metal "silver") ∧ foreknown < manifest := by
  exact ⟨price,fun choice => choice.elim (exclusion _ (by decide)) (exclusion _ (by decide)),
    Nat.lt_of_lt_of_le order.1 order.2⟩

/-! 1Pe.1.22 1Pe.1.23 1Pe.1.24 1Pe.1.25 |  | What remains after both the grass and its flower are gone?
Read endurance of the preached word as holding at every time, with a point after which the grass has withered and another after which its flower has fallen. At the later point both are gone while the word remains. -/
theorem endures (grass flower word : Nat → Prop)
    (wilt fall : Nat)
    (fades : ∀ t, wilt ≤ t → ¬grass t)
    (drops : ∀ t, fall ≤ t → ¬flower t)
    (enduring : ∀ t, word t) :
    ∃ t, ¬grass t ∧ ¬flower t ∧ word t := by
  exact ⟨max wilt fall,fades _ (Nat.le_max_left _ _),drops _ (Nat.le_max_right _ _),enduring _⟩

/-! 1Pe.2.1 1Pe.2.2 1Pe.2.3 |  | How does the description of the milk relate to the vices laid aside?
Guile appears in the list to discard and in the description of the desired milk as free from guile. Retaining it is incompatible with performing the whole injunction even if all four other vices have been renounced. -/
theorem milk (retained : String → Prop)
    (seeksPureMilk obeys : Prop)
    (charge : obeys → seeksPureMilk ∧ ∀ v ∈ ["malice","guile","dissimulation","envy","detraction"], ¬retained v) :
    (obeys → seeksPureMilk) ∧ (retained "guile" → ¬obeys) := by
  exact ⟨fun h => (charge h).1,fun g h => (charge h).2 _ (by decide) g⟩

/-! 1Pe.2.4 1Pe.2.5 1Pe.2.6 1Pe.2.7 1Pe.2.8 | jesus jerusalem | Does rejection by the builders rule out election as the cornerstone in Sion?
The cited stone is located in Sion, indexed here under Jerusalem. The reading identifies the living stone with Jesus. Applying the rejection and election descriptions to that one stone supplies a counterexample to an inference from human rejection to divine rejection. -/
theorem stone (setIn : Talmud.Person → Catalog.Entry → Prop)
    (rejected chosen : Talmud.Person → Prop)
    (corner : setIn Catalog.jesus Catalog.jerusalem)
    (builders : rejected Catalog.jesus)
    (selection : chosen Catalog.jesus) :
    ∃ p, setIn p Catalog.jerusalem ∧ rejected p ∧ chosen p ∧ ¬∀ q, rejected q → ¬chosen q := by
  exact ⟨Catalog.jesus,corner,builders,selection,fun rule => rule _ builders selection⟩

/-! 1Pe.2.9 1Pe.2.10 |  | What changes for the people given the four descriptions?
Chosen generation, kingly priesthood, holy nation and purchased people all describe one audience. They have now received mercy and are called a people. Neither description held at the former time in this contrast. -/
theorem fourNames (titles : List String)
    (names : titles = ["chosen generation","kingly priesthood","holy nation","purchased people"])
    (thenTime now : Nat)
    (people mercy : Nat → Prop)
    (formerly : ¬people thenTime ∧ ¬mercy thenTime)
    (present : people now ∧ mercy now) :
    titles.length = 4 ∧ thenTime ≠ now ∧ (people now ∧ ¬people thenTime) ∧ (mercy now ∧ ¬mercy thenTime) := by
  refine ⟨by rw [names]; rfl,?_,⟨present.1,formerly.1⟩,present.2,formerly.2⟩
  intro e
  exact formerly.1 (e.symm ▸ present.1)

/-! 1Pe.2.11 1Pe.2.12 1Pe.2.13 1Pe.2.14 1Pe.2.15 1Pe.2.16 1Pe.2.17 | gentile | How does the last command about honour relate to the first?
The passage urges good conduct among the Gentiles. The closing four commands include honour for everyone and specifically for the king. If the king is among the people in view, the universal command already includes him. The other two commands concern love and fear. -/
theorem four (conductAmong : Catalog.Entry → Prop)
    (person honour : Nat → Prop)
    (king : Nat)
    (human : person king)
    (loveBrotherhood fearGod : Prop)
    (charge : conductAmong Catalog.gentile ∧ (∀ p, person p → honour p) ∧ loveBrotherhood ∧ fearGod) :
    conductAmong Catalog.gentile ∧ honour king ∧ loveBrotherhood ∧ fearGod := by
  exact ⟨charge.1,charge.2.1 _ human,charge.2.2⟩

/-! 1Pe.2.18 1Pe.2.19 1Pe.2.20 1Pe.2.21 1Pe.2.22 1Pe.2.23 1Pe.2.24 1Pe.2.25 | jesus | Which features of Jesus’ response to suffering serve as an example in the passage?
The text distinguishes suffering while doing good from suffering for wrongdoing. Its example is Jesus enduring abuse without returning it and suffering without threats. That example excludes both forms of retaliation despite the provocation. -/
theorem thankworthy (reviled suffered retaliated threatened : Talmud.Person → Prop)
    (report : reviled Catalog.jesus ∧ suffered Catalog.jesus)
    (answer : reviled Catalog.jesus → ¬retaliated Catalog.jesus)
    (restraint : suffered Catalog.jesus → ¬threatened Catalog.jesus) :
    suffered Catalog.jesus ∧ ¬(retaliated Catalog.jesus ∨ threatened Catalog.jesus) := by
  exact ⟨report.2,fun r => r.elim (answer report.1) (restraint report.2)⟩

/-! 1Pe.3.1 1Pe.3.2 1Pe.3.3 1Pe.3.4 1Pe.3.5 1Pe.3.6 1Pe.3.7 | sarah abraham | How is Sarah’s example connected to the recipients without requiring genealogy?
The letter recalls Sara obeying Abraham. It describes her daughters in terms of doing good without fear. That description can be applied to a reader on those two grounds. The following charge to husbands calls for honour to co-heirs. -/
theorem hidden (obeyed : Talmud.Person → Talmud.Person → Prop)
    (model : obeyed Catalog.sarah Catalog.abraham)
    (good afraid : Nat → Prop)
    (calledDaughter : Nat → Talmud.Person → Prop)
    (appeal : obeyed Catalog.sarah Catalog.abraham → ∀ p, good p → ¬afraid p → calledDaughter p Catalog.sarah) :
    ∀ p, good p → ¬calledDaughter p Catalog.sarah → afraid p := by
  exact fun p g h => Classical.byContradiction (fun no => h (appeal model p g no))

/-! 1Pe.3.8 1Pe.3.9 1Pe.3.10 1Pe.3.11 1Pe.3.12 |  | Can a reply that returns abuse fulfill the instruction about blessing?
The call to bless excludes railing in return. The accompanying appeal to seek peace also requires restraint of the tongue. A reply of retaliation therefore defeats compliance even when it uses the language of blessing. -/
theorem blessing (complies blesses retaliates seeksPeace : Prop)
    (charge : complies → blesses ∧ ¬retaliates ∧ seeksPeace) :
    (complies → blesses ∧ seeksPeace) ∧ (retaliates → ¬complies) := by
  exact ⟨fun c => ⟨(charge c).1,(charge c).2.2⟩,fun r c => (charge c).2.1 r⟩

/-! 1Pe.3.13 1Pe.3.14 1Pe.3.15 1Pe.3.16 1Pe.3.17 | jesus | Is an answer to only a favoured questioner enough for the charge about hope?
The Douay instruction names Christ and extends readiness to every person asking for a reason. The answer is to be given with modesty and fear. Excluding one questioner makes that universal requirement fail. -/
theorem ready (honoured : Talmud.Person → Prop)
    (asks ready modest : Nat → Prop)
    (obeys : Prop)
    (charge : obeys → honoured Catalog.jesus ∧ ∀ p, asks p → ready p ∧ modest p) :
    (obeys → honoured Catalog.jesus) ∧ (∀ p, asks p → ¬ready p → ¬obeys) := by
  exact ⟨fun h => (charge h).1,fun p a no h => no ((charge h).2 _ a).1⟩

/-! 1Pe.3.18 1Pe.3.19 1Pe.3.20 1Pe.3.21 1Pe.3.22 | noah jesus | What does the comparison to the ark carry into the discussion of baptism?
Eight lives including Noe are counted in the ark, so seven are his companions. The parallel points to baptism in connection with conscience and the resurrection of Jesus. The description excludes a washing confined to bodily dirt. The number of people in the ark gives no count of the baptized. -/
theorem eight (aboard : Talmud.Person → Nat)
    (others : Nat)
    (ark : aboard Catalog.noah = 8)
    (includesNoah : aboard Catalog.noah = others + 1)
    (baptism bodilyOnly conscience : Prop)
    (resurrection : Talmud.Person → Prop)
    (parallel : baptism → ¬bodilyOnly ∧ conscience ∧ resurrection Catalog.jesus) :
    others = 7 ∧ (baptism → resurrection Catalog.jesus ∧ conscience) ∧ (bodilyOnly → ¬baptism) := by
  exact ⟨by omega,fun b => ⟨(parallel b).2.2,(parallel b).2.1⟩,fun d b => (parallel b).1 d⟩

/-! 1Pe.4.1 1Pe.4.2 1Pe.4.3 1Pe.4.4 1Pe.4.5 1Pe.4.6 | gentile jesus | How is the remainder of a life distinguished from its past?
The appeal starts from Jesus’ suffering. It contrasts practices associated here with the former way of life among Gentiles with the call to live the time left according to God’s will. A break in conduct need not erase the earlier conduct. -/
theorem rest (suffered : Talmud.Person → Prop)
    (formerWay : Catalog.Entry → Nat → Prop)
    (willOfGod : Nat → Prop)
    (before now : Nat)
    (past : formerWay Catalog.gentile before)
    (exampleOf : suffered Catalog.jesus)
    (appeal : suffered Catalog.jesus → willOfGod now ∧ ¬formerWay Catalog.gentile now) :
    willOfGod now ∧ formerWay Catalog.gentile before ∧ before ≠ now := by
  obtain ⟨w,h⟩ := appeal exampleOf
  exact ⟨w,past,fun e => h (e ▸ past)⟩

/-! 1Pe.4.7 1Pe.4.8 1Pe.4.9 1Pe.4.10 1Pe.4.11 | jesus | How do speaking and serving share a purpose while differing in their instructions?
The passage describes different gifts held in stewardship. Speech is measured by God’s words and service by the power supplied. Both are directed to the honour of God through Jesus. Either ministry can therefore be considered under the same purpose. -/
theorem covers (speaks serves words strength : Nat → Prop)
    (aim : Nat → Talmud.Person → Prop)
    (utterance : ∀ n, speaks n → words n ∧ aim n Catalog.jesus)
    (service : ∀ n, serves n → strength n ∧ aim n Catalog.jesus) :
    ∀ n, speaks n ∨ serves n → aim n Catalog.jesus ∧ (words n ∨ strength n) := by
  intro n h
  rcases h with a | b
  · exact ⟨(utterance _ a).2,.inl (utterance _ a).1⟩
  · exact ⟨(service _ b).2,.inr (service _ b).1⟩

/-! 1Pe.4.12 1Pe.4.13 1Pe.4.14 1Pe.4.15 1Pe.4.16 1Pe.4.17 1Pe.4.18 1Pe.4.19 | jesus christians-nt | What difference does the reason for suffering make to the exhortation?
The passage distinguishes reproach for the name of Christ from punishment for misconduct. It directs those suffering as Christians to glorify God without shame. The group name in verse 16 has its own entry, while the personal name occurs in verses 13 and 14. -/
theorem scarcely (reproach : Nat → Talmud.Person → Prop)
    (suffersAs : Nat → Catalog.Entry → Prop)
    (blessed glorify ashamed : Nat → Prop)
    (promise : ∀ n, reproach n Catalog.jesus → blessed n)
    (charge : ∀ n, suffersAs n Catalog.«christians-nt» → glorify n ∧ ¬ashamed n) :
    ∀ n, reproach n Catalog.jesus → suffersAs n Catalog.«christians-nt» → blessed n ∧ glorify n ∧ ¬ashamed n := by
  exact fun n r c => ⟨promise _ r,charge _ c⟩

/-! 1Pe.5.1 1Pe.5.2 1Pe.5.3 1Pe.5.4 | jesus | How does the appeal to the elders test a claim to be a model shepherd?
The writer introduces himself as a witness to the sufferings of Jesus. The charge concerns willing care free of greed and domination. Under that description, compulsion and domination each disqualify a proposed example. -/
theorem willingly (witness : Talmud.Person → Prop)
    (testimony : witness Catalog.jesus)
    (model forced greedy dominates : Nat → Prop)
    (charge : witness Catalog.jesus → ∀ p, model p → ¬forced p ∧ ¬greedy p ∧ ¬dominates p) :
    ∀ p, forced p ∨ dominates p → ¬model p := by
  intro p h m
  obtain ⟨f,_,d⟩ := charge testimony _ m
  exact h.elim f d

/-! 1Pe.5.5 1Pe.5.6 1Pe.5.7 1Pe.5.8 1Pe.5.9 |  | Why does shared suffering matter in the call to resist?
The appeal to watchfulness invokes the adversary compared to a lion. The writer reminds readers that their brothers elsewhere suffer too. A sufferer elsewhere is enough to contradict a claim that the local group alone faces affliction. -/
theorem resist (localGroup afflicted : Nat → Prop)
    (elsewhere : ∃ n, ¬localGroup n ∧ afflicted n)
    (watch resist : Prop)
    (charge : watch ∧ resist) :
    watch ∧ resist ∧ ¬∀ n, afflicted n → localGroup n := by
  obtain ⟨n,outside,h⟩ := elsewhere
  exact ⟨charge.1,charge.2,fun only => outside (only n h)⟩

/-! 1Pe.5.10 1Pe.5.11 1Pe.5.12 1Pe.5.13 1Pe.5.14 | silas babylon mark jesus | What roles do Sylvanus, Mark and the church in Babylon have in the closing words?
The letter is written through Sylvanus. Mark and the church in Babylon send greetings, and the blessing names Jesus. The distinction between intermediary and individual greeter does not require a decision about the geographical interpretation of Babylon. -/
theorem sylvanus (through greets blessingIn : Talmud.Person → Prop)
    (churchGreets : Catalog.Entry → Prop)
    (writing : through Catalog.silas)
    (salutation : churchGreets Catalog.babylon ∧ greets Catalog.mark)
    (peace : blessingIn Catalog.jesus) :
    ∃ p q, p ≠ q ∧ through p ∧ greets q ∧ churchGreets Catalog.babylon ∧ blessingIn Catalog.jesus := by
  exact ⟨Catalog.silas,Catalog.mark,by decide,writing,salutation.2,salutation.1,peace⟩

/-! 1Th.1.1 1Th.1.2 1Th.1.3 1Th.1.4 1Th.1.5 | paul silas timothy thessalonica jesus | What links the three writers to the three objects of remembrance?
Paul, Sylvanus and Timothy write together to Thessalonica. Their thanksgiving recalls the work of faith, the labour of love and the endurance of hope in Jesus. A joint remembrance attributes the whole triad to each writer without distributing the virtues among them. -/
theorem triad (senders : List Talmud.Person)
    (address : senders = [Catalog.paul,Catalog.silas,Catalog.timothy])
    (recalls : Talmud.Person → Catalog.Entry → String → Prop)
    (hopeIn : Catalog.Entry → Talmud.Person → Prop)
    (hope : hopeIn Catalog.thessalonica Catalog.jesus)
    (thanks : ∀ p ∈ senders, ∀ x ∈ ["faith","love","hope"], recalls p Catalog.thessalonica x) :
    senders.Nodup ∧ hopeIn Catalog.thessalonica Catalog.jesus ∧ ∀ p ∈ senders,
    recalls p Catalog.thessalonica "faith" ∧ recalls p Catalog.thessalonica "love" ∧ recalls p Catalog.thessalonica "hope" := by
  exact ⟨by rw [address]; decide,hope,fun p h => ⟨thanks p h _ (by decide),thanks p h _ (by decide),thanks p h _ (by decide)⟩⟩

/-! 1Th.1.6 1Th.1.7 1Th.1.8 1Th.1.9 1Th.1.10 | macedonia achaia jesus | How far does the example extend in the two named regions?
The readers are called an example to believers in Macedonia and Achaia. The report goes further, describing the spread of their faith elsewhere and their waiting for Jesus. These two regions supply distinct witnesses without setting an outer limit. -/
theorem pattern (exampleIn : Catalog.Entry → Prop)
    (await : Talmud.Person → Prop)
    (model : ∀ r ∈ [Catalog.macedonia,Catalog.achaia], exampleIn r)
    (hope : await Catalog.jesus) :
    await Catalog.jesus ∧ ∃ a b, a ≠ b ∧ exampleIn a ∧ exampleIn b := by
  exact ⟨hope,Catalog.macedonia,Catalog.achaia,by decide,model _ (by decide),model _ (by decide)⟩

/-! 1Th.2.1 1Th.2.2 1Th.2.3 1Th.2.4 1Th.2.5 1Th.2.6 1Th.2.7 1Th.2.8 | philippi jesus | Did an apostolic right to support entail exercising it?
After ill treatment at Philippi, the writers spoke boldly. They distinguish the weight they could have carried as apostles of Christ from their actual gentleness. The comparison to a nurse illustrates the way they chose to act. -/
theorem gentle (sufferedAt : Catalog.Entry → Prop)
    (apostlesOf : Talmud.Person → Prop)
    (bold entitled imposed gentle : Prop)
    (past : sufferedAt Catalog.philippi)
    (response : sufferedAt Catalog.philippi → bold)
    (office : apostlesOf Catalog.jesus)
    (right : apostlesOf Catalog.jesus → entitled)
    (conduct : gentle ∧ ¬imposed) :
    bold ∧ gentle ∧ entitled ∧ ¬(entitled → imposed) := by
  exact ⟨response past,conduct.1,right office,fun rule => conduct.2 (rule (right office))⟩

/-! 1Th.2.9 1Th.2.10 1Th.2.11 1Th.2.12 |  | What is the intended scope of the labour by night and day?
The writers explain that their work was meant to avoid being a burden on anyone while they preached. They also describe addressing each hearer individually. Applying the two universal descriptions to one hearer connects personal attention with the stated aim of self-support. -/
theorem notChargeable (hearer advised aimNoBurden : Nat → Prop)
    (father : ∀ p, hearer p → advised p)
    (labour : ∀ p, hearer p → aimNoBurden p) :
    ¬∃ p, hearer p ∧ (¬advised p ∨ ¬aimNoBurden p) := by
  rintro ⟨p,h,bad⟩
  exact bad.elim (fun no => no (father p h)) (fun no => no (labour p h))

/-! 1Th.2.13 1Th.2.14 1Th.2.15 1Th.2.16 | judea jesus judah gentile | What is the point of comparison between the readers and the churches in Judea?
The writers compare experiences of opposition. They identify the churches in Judea with Jesus and describe particular opponents who hindered speech to Gentiles. The proof keeps the accusation within the reported episode. The group reference supplies no premise about every member of a people. -/
theorem wordOfGod (church : Catalog.Entry → Talmud.Person → Prop)
    (localSuffering parallel : Prop)
    (report : Talmud.Person → Catalog.Entry → Prop)
    (caseInJudea : church Catalog.judea Catalog.jesus)
    (obstruction : report Catalog.judah Catalog.gentile)
    (readers : localSuffering)
    (comparison : church Catalog.judea Catalog.jesus → localSuffering → parallel) :
    parallel ∧ (∃ group, report group Catalog.gentile) ∧ church Catalog.judea Catalog.jesus := by
  exact ⟨comparison caseInJudea readers,⟨Catalog.judah,obstruction⟩,caseInJudea⟩

/-! 1Th.2.17 1Th.2.18 1Th.2.19 1Th.2.20 | paul satan jesus | What does Paul’s repeated wish to return establish about the separation?
Paul describes trying once and again, and names Satan as a hindrance. Counting this as at least two attempts leaves room for unsuccessful attempts. The separation in person coexists with hope for the readers at the coming of Jesus. -/
theorem onceAgain (attempts : Talmud.Person → Nat)
    (first second : Nat)
    (one : 1 ≤ first)
    (again : first < second)
    (record : second ≤ attempts Catalog.paul)
    (hindered : Catalog.Entry → Talmud.Person → Prop)
    (barrier : hindered Catalog.satan Catalog.paul)
    (hopeAt : Talmud.Person → Prop)
    (joy : hopeAt Catalog.jesus) :
    2 ≤ attempts Catalog.paul ∧ hindered Catalog.satan Catalog.paul ∧ hopeAt Catalog.jesus := by
  exact ⟨by omega,barrier,joy⟩

/-! 1Th.3.1 1Th.3.2 1Th.3.3 1Th.3.4 1Th.3.5 | athens timothy jesus | What is the relationship between remaining in Athens and sending Timothy?
The writers accept remaining alone in Athens and send Timothy, a minister of the gospel of Jesus, to establish the readers in faith. Identifying the person sent with the minister gives one witness to the two roles. -/
theorem timothy (aloneAt : Catalog.Entry → Prop)
    (sent confirms : Talmud.Person → Prop)
    (ministers : Talmud.Person → Talmud.Person → Prop)
    (decision : aloneAt Catalog.athens ∧ sent Catalog.timothy)
    (office : ministers Catalog.timothy Catalog.jesus)
    (mission : ∀ p, sent p → ministers p Catalog.jesus → confirms p) :
    aloneAt Catalog.athens ∧ ∃ p, sent p ∧ ministers p Catalog.jesus ∧ confirms p := by
  exact ⟨decision.1,Catalog.timothy,decision.2,office,mission _ decision.2 office⟩

/-! 1Th.3.6 1Th.3.7 1Th.3.8 1Th.3.9 1Th.3.10 | timothy | What is gained from Timothy’s report during affliction?
Timothy reports faith and charity, and the writers describe comfort amid their troubles. They also condition their renewed life on the readers standing firm. The model keeps that last implication conditional. -/
theorem live (reportsFaith reportsCharity : Talmud.Person → Prop)
    (comfort steadfast live : Prop)
    (report : reportsFaith Catalog.timothy ∧ reportsCharity Catalog.timothy)
    (relief : reportsFaith Catalog.timothy → comfort)
    (condition : steadfast → live) :
    comfort ∧ reportsCharity Catalog.timothy ∧ (¬live → ¬steadfast) := by
  exact ⟨relief report.1,report.2,fun no h => no (condition h)⟩

/-! 1Th.3.11 1Th.3.12 1Th.3.13 | jesus | Whom does the prayer for abundant love include?
The petition concerns love both within the community and toward all people at the approach of Jesus. The second scope includes outsiders. When every person is either inside or outside, the two restricted petitions together recover the universal one. -/
theorem multiply (inside loveAsked : Nat → Prop)
    (comingOf : Talmud.Person → Prop)
    (occasion : comingOf Catalog.jesus) :
    comingOf Catalog.jesus ∧ ((∀ p, loveAsked p) ↔
    (∀ p, inside p → loveAsked p) ∧ (∀ p, ¬inside p → loveAsked p)) := by
  refine ⟨occasion,fun h => ⟨fun p _ => h p,fun p _ => h p⟩,?_⟩
  exact fun h p => (Classical.em (inside p)).elim (h.1 p) (h.2 p)

/-! 1Th.4.1 1Th.4.2 1Th.4.3 1Th.4.4 1Th.4.5 1Th.4.6 1Th.4.7 1Th.4.8 | jesus gentile | Can someone obey these precepts while defrauding a brother in business?
The passage presents the instruction in the name of Jesus and includes both chastity and fair dealing. It also invokes a contrast with Gentiles who do not know God. The test of compliance concerns the addressees and depends on their conduct. -/
theorem sanctification (chargeIn : Talmud.Person → Prop)
    (comparison : Catalog.Entry → Prop)
    (sourceOf : chargeIn Catalog.jesus ∧ comparison Catalog.gentile)
    (obeys abstains defrauds : Nat → Prop)
    (law : chargeIn Catalog.jesus → ∀ p, obeys p → abstains p ∧ ¬defrauds p) :
    comparison Catalog.gentile ∧ (∀ p, defrauds p → ¬obeys p) ∧ (∀ p, obeys p → abstains p) := by
  exact ⟨sourceOf.2,fun p d h => (law sourceOf.1 p h).2 d,fun p h => (law sourceOf.1 p h).1⟩

/-! 1Th.4.9 1Th.4.10 1Th.4.11 | macedonia | Why is the request to grow in love compatible with the report about Macedonia?
The letter describes love already shown to every brother in Macedonia. It also asks for increase. A model with positive care for everyone and a greater degree afterward satisfies both descriptions without adding a new recipient. -/
theorem noNeed (inRegion : Nat → Catalog.Entry → Prop)
    (care : Nat → Nat)
    (present : ∀ p, inRegion p Catalog.macedonia → 0 < care p) :
    ∃ later : Nat → Nat, ∀ p, inRegion p Catalog.macedonia → 0 < care p ∧ care p < later p := by
  exact ⟨fun p => care p + 1,fun p h => ⟨present p h,Nat.lt_succ_self _⟩⟩

/-! 1Th.4.12 1Th.4.13 1Th.4.14 1Th.4.15 1Th.4.16 1Th.4.17 | jesus | What comes first and what happens together at the coming of Jesus?
The dead in Christ rise first. The survivors are then caught up together with them. The first comparison concerns rising and gathering. The second concerns the same gathering of both groups. No length of delay between events is specified. -/
theorem order (coming rise livingGather risenGather : Talmud.Person → Nat)
    (announcement : coming Catalog.jesus ≤ rise Catalog.jesus)
    (first : rise Catalog.jesus < livingGather Catalog.jesus)
    (together : livingGather Catalog.jesus = risenGather Catalog.jesus) :
    coming Catalog.jesus < risenGather Catalog.jesus ∧
    ¬livingGather Catalog.jesus ≤ rise Catalog.jesus ∧ ¬livingGather Catalog.jesus < risenGather Catalog.jesus := by
  omega

/-! 1Th.5.1 1Th.5.2 1Th.5.3 1Th.5.4 1Th.5.5 1Th.5.6 1Th.5.7 |  | Does the announcement of peace and safety guarantee an interval free from danger?
The thief image and the comparison to labour describe an unexpected event. A single occasion of sudden destruction at the announcement of safety disproves a guarantee based on the words alone. -/
theorem thief (saysPeace sudden escape : Nat → Prop)
    (scene : ∃ t, saysPeace t ∧ sudden t)
    (inescapable : ∀ t, sudden t → ¬escape t) :
    ¬∀ t, saysPeace t → escape t := by
  obtain ⟨t,h,s⟩ := scene
  exact fun rule => inescapable t s (rule t h)

/-! 1Th.5.8 1Th.5.9 1Th.5.10 1Th.5.11 | jesus | How do the three virtues correspond to the two pieces of armour?
Faith and charity share the breastplate. The hope of salvation through Jesus has the role of helmet. Assigning those descriptions to the same map separates hope from either of the other two and accounts for the common armour of faith and charity. -/
theorem armour (armour : String → String)
    (salvationBy : Talmud.Person → Prop)
    (ground : salvationBy Catalog.jesus)
    (breast : ∀ x ∈ ["faith","charity"], armour x = "breastplate")
    (headgear : salvationBy Catalog.jesus → armour "hope" = "helmet") :
    armour "faith" = armour "charity" ∧ armour "hope" ≠ armour "faith" := by
  rw [breast _ (by decide),breast "charity" (by decide),headgear ground]; decide

/-! 1Th.5.12 1Th.5.13 1Th.5.14 1Th.5.15 |  | How do the instructions change if someone belongs to two of the named groups?
The unquiet are to be rebuked, the fainthearted comforted and the weak supported. The general rule of patience applies to everyone. If one person needs both comfort and support, the list permits both responses along with patience. -/
theorem three (unquiet faint weak rebuke comfort support patient : Nat → Prop)
    (correction : ∀ p, unquiet p → rebuke p)
    (consolation : ∀ p, faint p → comfort p)
    (help : ∀ p, weak p → support p)
    (all : ∀ p, patient p) :
    ∀ p, (unquiet p → rebuke p ∧ patient p) ∧ (faint p → weak p → comfort p ∧ support p ∧ patient p) := by
  exact fun p => ⟨fun h => ⟨correction p h,all p⟩,fun f w => ⟨consolation p f,help p w,all p⟩⟩

/-! 1Th.5.16 1Th.5.17 1Th.5.18 1Th.5.19 1Th.5.20 1Th.5.21 1Th.5.22 | jesus | How many instructions are given in the seven verses from rejoicing to avoiding evil?
Verse 21 gives two imperatives, to prove all things and to hold fast what is good. Counting both gives eight in seven verses. Gratitude is linked with the will of God in Jesus. Observing the command to test alone cannot replace the call to retain the good. -/
theorem seven (observes : String → Prop)
    (willIn : Talmud.Person → Prop)
    (thanks : observes "in all things give thanks" → willIn Catalog.jesus) :
    commands.length = 8 ∧ commands.drop 5 = ["prove all things","hold fast that which is good","refrain from all appearance of evil"] ∧
    ((∀ x ∈ commands, observes x) → willIn Catalog.jesus ∧ observes "hold fast that which is good") := by
  exact ⟨rfl,rfl,fun h => ⟨thanks (h _ (by decide)),h _ (by decide)⟩⟩

/-! 1Th.5.23 1Th.5.24 1Th.5.25 1Th.5.26 1Th.5.27 1Th.5.28 | jesus | Does preserving only two parts satisfy the prayer for the whole person?
Paul asks for preservation of spirit, soul and body at the coming of Jesus. All three belong to the description of the whole. A case with spirit and soul preserved but body missing fails that conjunction. -/
theorem whole (comingOf : Talmud.Person → Prop)
    (spirit soul body : Prop)
    (occasion : comingOf Catalog.jesus) :
    comingOf Catalog.jesus ∧ (spirit ∧ soul → ((spirit ∧ soul ∧ body) ↔ body)) := by
  grind

end Bible.PeterThessalonians
