import Bible.Catalog

namespace Bible.ColossiansPhilippians

-- Paul’s credentials in the flesh (Philippians 3:5–6).
def credentials : List String :=
  ["circumcised the eighth day", "of the stock of Israel", "of the tribe of Benjamin", "a Hebrew of the Hebrews",
   "according to the law, a Pharisee", "according to zeal, persecuting the church", "according to the justice of the law, conversing without blame"]

-- The household rules in Colossians 3:18–4:1.
def household : List (String × String) :=
  [("wives", "be subject"), ("husbands", "love"), ("children", "obey"), ("fathers", "provoke not"),
   ("servants", "obey"), ("masters", "do what is just")]

/-! Col.1.1 Col.1.2 Col.1.3 Col.1.4 Col.1.5 Col.1.6 Col.1.7 Col.1.8 | paul timothy epaphras jesus colossae | What role connects Epaphras with both the Colossians and the writers?
Paul and Timothy address the community at Colossa. Epaphras is described as a minister of Jesus from whom the readers learned and as the source of news about their love. Thus the same person carries teaching one way and a report the other way. -/
theorem epaphras (senders : List Talmud.Person)
    (address : senders = [Catalog.paul,Catalog.timothy])
    (ministers tells : Talmud.Person → Talmud.Person → Prop)
    (taught : Talmud.Person → Catalog.Entry → Prop)
    (service : ministers Catalog.epaphras Catalog.jesus)
    (lesson : taught Catalog.epaphras Catalog.colossae)
    (report : ∀ p ∈ senders, tells Catalog.epaphras p) :
    ∃ p, ministers p Catalog.jesus ∧ taught p Catalog.colossae ∧ tells p Catalog.paul ∧ tells p Catalog.timothy := by
  rw [address] at report
  exact ⟨Catalog.epaphras,service,lesson,report _ (by decide),report _ (by decide)⟩

/-! Col.1.9 Col.1.10 Col.1.11 Col.1.12 Col.1.13 Col.1.14 |  | How does deliverance from darkness relate to entry into the kingdom?
The prayer for knowledge gives way to thanksgiving for deliverance and transfer into the kingdom of the Son. The same beneficiaries receive redemption and forgiveness. Their former condition therefore cannot describe the whole result of the transfer. -/
theorem translated (formerlyDark nowDark kingdom forgiven : Prop)
    (before : formerlyDark)
    (transfer : ¬nowDark ∧ kingdom)
    (redemption : kingdom → forgiven) :
    formerlyDark ∧ forgiven ∧ ¬(formerlyDark → nowDark) := by
  exact ⟨before,redemption transfer.2,fun unchanged => transfer.1 (unchanged before)⟩

/-! Col.1.15 Col.1.16 Col.1.17 Col.1.18 Col.1.19 Col.1.20 |  | How do the pairings in the creation passage delimit its scope?
Heaven and earth, visible and invisible, are two divisions of the things described as created through the Son. Under an exhaustive division into visible and invisible, the two restricted statements are equivalent to the unqualified statement over the chosen domain. -/
theorem beforeAll (visible createdThroughSon : Nat → Prop) :
    (∀ x, createdThroughSon x) ↔
    (∀ x, visible x → createdThroughSon x) ∧ (∀ x, ¬visible x → createdThroughSon x) := by
  exact ⟨fun h => ⟨fun x _ => h x,fun x _ => h x⟩,
    fun h x => (Classical.em (visible x)).elim (h.1 x) (h.2 x)⟩

/-! Col.1.21 Col.1.22 Col.1.23 | paul | How does the condition of perseverance qualify the prospect of presentation without blame?
Paul identifies himself as a minister of the gospel. The formerly estranged readers are addressed as reconciled. Taking perseverance as the condition stated for their presentation yields a conditional conclusion while leaving actual perseverance open. -/
theorem ifContinue (minister : Talmud.Person → Prop)
    (letter : minister Catalog.paul)
    (reconciled continues presented : Prop)
    (now : reconciled)
    (prospect : reconciled → continues → presented) :
    minister Catalog.paul ∧ (continues → presented) ∧ (¬presented → ¬continues) := by
  exact ⟨letter,prospect now,fun no c => no (prospect now c)⟩

/-! Col.1.24 Col.1.25 Col.1.26 Col.1.27 Col.1.28 Col.1.29 | gentile jesus | Does the stated aim of teaching exclude anyone among the Gentiles?
The mystery is said to be made known among the Gentiles. The following line repeats every person in connection with admonition, teaching and the aim of presentation in Jesus. On this scope, excluding even one member would fail the repeated description. -/
theorem mystery (knownAmong : Catalog.Entry → Prop)
    (revealed : knownAmong Catalog.gentile)
    (admonish teach : Nat → Prop)
    (aimIn : Nat → Talmud.Person → Prop)
    (preaching : ∀ p, admonish p ∧ teach p ∧ aimIn p Catalog.jesus) :
    knownAmong Catalog.gentile ∧ ¬∃ p, ¬teach p ∨ ¬aimIn p Catalog.jesus := by
  refine ⟨revealed,?_⟩
  rintro ⟨p,h⟩
  exact h.elim (fun no => no (preaching p).2.1) (fun no => no (preaching p).2.2)

/-! Col.2.1 Col.2.2 Col.2.3 Col.2.4 Col.2.5 Col.2.6 Col.2.7 | laodicea jesus | Does bodily absence exclude the concern Paul describes for Laodicea?
The writer names the recipients in Laodicea and includes those who have never seen him. The account of absence in body and presence in spirit illustrates the difference. His instruction to walk in Jesus is linked to having received him. -/
theorem treasures (careFor : Catalog.Entry → Prop)
    (region : careFor Catalog.laodicea)
    (bodily spiritual : Prop)
    (apart : ¬bodily ∧ spiritual)
    (received walkIn : Talmud.Person → Prop)
    (charge : received Catalog.jesus → walkIn Catalog.jesus) :
    careFor Catalog.laodicea ∧ ¬(spiritual → bodily) ∧ (¬walkIn Catalog.jesus → ¬received Catalog.jesus) := by
  exact ⟨region,fun together => apart.1 (together apart.2),fun no h => no (charge h)⟩

/-! Col.2.8 Col.2.9 Col.2.10 Col.2.11 Col.2.12 Col.2.13 Col.2.14 Col.2.15 | jesus | What remains of an accusation after the described cancellation?
The baptism passage links burial with Jesus to rising through faith. It then speaks of forgiveness and of the adverse decree removed at the cross. When every adverse item is erased and erased items no longer stand, no adverse item can remain in force. -/
theorem blotted (buriedWith raisedWith : Talmud.Person → Prop)
    (faith : Prop)
    (union : buriedWith Catalog.jesus ∧ (faith → raisedWith Catalog.jesus))
    (against erased stands : Nat → Prop)
    (cancel : ∀ x, against x → erased x)
    (removed : ∀ x, erased x → ¬stands x) :
    (faith → buriedWith Catalog.jesus ∧ raisedWith Catalog.jesus) ∧ ¬∃ x, against x ∧ stands x := by
  refine ⟨fun f => ⟨union.1,union.2 f⟩,?_⟩
  rintro ⟨x,h,s⟩
  exact removed _ (cancel x h) s

/-! Col.2.16 Col.2.17 Col.2.18 Col.2.19 | jesus | Which calendar and dietary matters are included in the warning against judgment?
The warning lists food, drink, a festival, a new moon and sabbaths. It calls such things a shadow and locates the body in Christ. A rule applied to every item must include both the dietary and the calendar examples. -/
theorem shadow (bodyOf : Talmud.Person → Prop)
    (substance : bodyOf Catalog.jesus)
    (judge : String → Prop)
    (charge : bodyOf Catalog.jesus → ∀ x ∈ ["food","drink","festival","new moon","sabbaths"], ¬judge x) :
    ¬(judge "drink" ∨ judge "new moon" ∨ judge "sabbaths") := by
  rintro (h | h | h)
  · exact charge substance _ (by decide) h
  · exact charge substance _ (by decide) h
  · exact charge substance _ (by decide) h

/-! Col.2.20 Col.2.21 Col.2.22 Col.2.23 | jesus | Why is the appeal of the three prohibitions questioned?
The items prohibited by touch, taste or handling are said to perish in use. Reading the question as a challenge to continued subjection after death with Jesus, compliance with that challenge and continued subjection cannot both hold. The three verbs share the same stated limitation. -/
theorem precepts (diedWith : Talmud.Person → Prop)
    (subject : Prop)
    (appeal : diedWith Catalog.jesus → ¬subject)
    (perishes : String → Prop)
    (objects : ∀ v ∈ ["touch","taste","handle"], perishes v) :
    (subject → ¬diedWith Catalog.jesus) ∧ perishes "touch" ∧ perishes "taste" ∧ perishes "handle" := by
  exact ⟨fun s d => appeal d s,objects _ (by decide),objects _ (by decide),objects _ (by decide)⟩

/-! Col.3.1 Col.3.2 Col.3.3 Col.3.4 | jesus | How does the passage distinguish a present hidden life from a future appearance?
The appeal to seek what is above is addressed to those raised with Jesus. Their life is now described as hidden. Their appearing in glory is linked to his appearance. A presently hidden life can have that future prospect. -/
theorem above (raisedWith appearsWith : Talmud.Person → Prop)
    (seekAbove hidden : Prop)
    (appears : Talmud.Person → Prop)
    (appeal : raisedWith Catalog.jesus → seekAbove)
    (now : hidden)
    (promise : appears Catalog.jesus → appearsWith Catalog.jesus) :
    raisedWith Catalog.jesus → hidden ∧ seekAbove ∧ (¬appearsWith Catalog.jesus → ¬appears Catalog.jesus) := by
  exact fun r => ⟨now,appeal r,fun no h => no (promise h)⟩

/-! Col.3.5 Col.3.6 Col.3.7 Col.3.8 Col.3.9 Col.3.10 Col.3.11 | jesus gentile judah scythians | Do any of the group names in the passage supply an exception to the description of renewal?
The English line names Gentile, Jew and Scythian among its contrasts. The directory uses Judah as the reference for the collective name Jew. Taking Christ in all to apply to the renewed, nobody in any of these groups can furnish a renewed person excluded by group alone. -/
theorem noDistinction (renewed : Nat → Prop)
    (inGroup : Nat → Sum Talmud.Person Catalog.Entry → Prop)
    (inPerson : Talmud.Person → Nat → Prop)
    (all : ∀ p, renewed p → inPerson Catalog.jesus p) :
    ¬∃ p, renewed p ∧ (inGroup p (.inr Catalog.gentile) ∨ inGroup p (.inl Catalog.judah) ∨
    inGroup p (.inr Catalog.scythians)) ∧ ¬inPerson Catalog.jesus p := by
  rintro ⟨p,h,_,no⟩
  exact no (all p h)

/-! Col.3.12 Col.3.13 Col.3.14 Col.3.15 Col.3.16 Col.3.17 | jesus | Does the final direction about acting in Jesus’ name also apply to speech?
After the description of charity as the bond of perfection comes an instruction covering word and work. Splitting this into two universal claims preserves the application to an act that can be classified both ways. -/
theorem bond (word work : Nat → Prop)
    (inName : Nat → Talmud.Person → Prop) :
    (∀ a, word a ∨ work a → inName a Catalog.jesus) ↔
    (∀ a, word a → inName a Catalog.jesus) ∧ (∀ a, work a → inName a Catalog.jesus) := by
  exact ⟨fun h => ⟨fun a w => h a (.inl w),fun a w => h a (.inr w)⟩,
    fun h a w => w.elim (h.1 a) (h.2 a)⟩

/-! Col.3.18 Col.3.19 Col.3.20 Col.3.21 Col.3.22 Col.3.23 Col.3.24 Col.3.25 Col.4.1 | jesus | Where does the sixth household address occur?
The first five addresses end with servants, who are told to serve Christ. The sixth, to masters, falls at the opening of the next chapter. The full roll adds a duty of justice that a list stopping at the boundary would miss. -/
theorem six (serve : Talmud.Person → Prop)
    (servants : serve Catalog.jesus)
    (duty : String → String → Prop)
    (rules : ∀ pair ∈ household, duty pair.1 pair.2) :
    household.length = 6 ∧ household.drop 5 = [("masters","do what is just")] ∧
    serve Catalog.jesus ∧ duty "masters" "do what is just" ∧ ("masters","do what is just") ∉ household.take 5 := by
  exact ⟨rfl,rfl,servants,rules ("masters","do what is just") (by decide),by decide⟩

/-! Col.4.1 Col.4.2 Col.4.3 Col.4.4 Col.4.5 Col.4.6 | jesus | How does the prayer for an opening to speak relate to the closing instruction on speech?
The request concerns the opportunity to declare the mystery of Jesus despite imprisonment. The readers are then told to answer each person with grace. Under this instruction a single person excluded from gracious speech would defeat its stated scope. -/
theorem salt (openingFor : Talmud.Person → Prop)
    (petition : openingFor Catalog.jesus)
    (answerDue graceful : Nat → Prop)
    (charge : ∀ p, answerDue p ∧ graceful p) :
    openingFor Catalog.jesus ∧ ¬∃ p, answerDue p ∧ ¬graceful p := by
  exact ⟨petition,fun ⟨p,_,no⟩ => no (charge p).2⟩

/-! Col.1.1 Col.4.7 Col.4.8 Col.4.9 Col.4.10 Col.4.11 | tychicus onesimus aristarchus mark justus-g2459h barnabas father-of-barnabas jesus | Who brings news, and which Jesus is named among the helpers?
Tychicus and Onesimus are to bring news. Aristarchus, Mark and Jesus called Justus are the three helpers here. Mark is called a cousin of Barnabas. The unnamed father comes from the directory relationship to Barnabas. Neither that entry nor Jesus Christ is a fourth person in the named three. -/
theorem helpers (news helpers : List Talmud.Person)
    (mission : news = [Catalog.tychicus,Catalog.onesimus])
    (comfort : helpers = [Catalog.aristarchus,Catalog.mark,Catalog.«justus-g2459h»])
    (cousin parent : Talmud.Person → Talmud.Person → Prop)
    (relative : cousin Catalog.mark Catalog.barnabas)
    (directory : parent Catalog.«father-of-barnabas» Catalog.barnabas) :
    news.length = 2 ∧ helpers.length = 3 ∧ (news ++ helpers).Nodup ∧
    Catalog.«justus-g2459h» ∈ helpers ∧ Catalog.jesus ∉ helpers ∧ Catalog.«father-of-barnabas» ∉ helpers ∧
    ∃ p, cousin Catalog.mark p ∧ parent Catalog.«father-of-barnabas» p := by
  rw [mission,comfort]
  exact ⟨rfl,rfl,by decide,by decide,by decide,by decide,Catalog.barnabas,relative,directory⟩

/-! Col.1.2 Col.4.12 Col.4.13 Col.4.14 Col.4.15 Col.4.16 Col.4.17 Col.4.18 | epaphras jesus colossae laodicea hierapolis luke demas nympha archippus paul | How are the two readings of the letters and the closing greetings related?
Epaphras serves Jesus and labours for the readers, Laodicea and Hierapolis. Luke and Demas send greetings. Nymphas is to be greeted and Archippus reminded of his ministry. Paul asks for reading in both directions between Colossa and Laodicea. The model describes the instruction without identifying the second letter. -/
theorem exchange (serves : Talmud.Person → Talmud.Person → Prop)
    (labours : Talmud.Person → Catalog.Entry → Prop)
    (service : serves Catalog.epaphras Catalog.jesus ∧ ∀ r ∈ [Catalog.colossae,Catalog.laodicea,Catalog.hierapolis], labours Catalog.epaphras r)
    (greets greeted reminded signs : Talmud.Person → Prop)
    (closing : greets Catalog.luke ∧ greets Catalog.demas ∧ greeted Catalog.nympha ∧ reminded Catalog.archippus ∧ signs Catalog.paul)
    (readHere : Prop)
    (readFrom : Catalog.Entry → Catalog.Entry → Prop)
    (exchange : readHere → readFrom Catalog.colossae Catalog.laodicea ∧ readFrom Catalog.laodicea Catalog.colossae) :
    serves Catalog.epaphras Catalog.jesus ∧ labours Catalog.epaphras Catalog.hierapolis ∧ labours Catalog.epaphras Catalog.laodicea ∧
    (greets Catalog.luke ∧ greets Catalog.demas ∧ greeted Catalog.nympha ∧ reminded Catalog.archippus ∧ signs Catalog.paul) ∧
    (readHere → ∃ a b, a ≠ b ∧ readFrom a b ∧ readFrom b a) := by
  exact ⟨service.1,service.2 _ (by decide),service.2 _ (by decide),closing,
    fun h => ⟨Catalog.colossae,Catalog.laodicea,by decide,exchange h⟩⟩

/-! Php.1.1 Php.1.2 Php.1.3 Php.1.4 Php.1.5 Php.1.6 Php.1.7 Php.1.8 | paul timothy philippi jesus | What time span is covered by the writers’ confidence for Philippi?
Paul and Timothy address the whole community in Jesus. Participation in the gospel spans the first day to the present. The writers express confidence in completion by the day of Jesus. The future completion is expressed as confidence and the earlier participation as a report. -/
theorem perfect (address : Talmud.Person → Catalog.Entry → Prop)
    (letter : ∀ p ∈ [Catalog.paul,Catalog.timothy], address p Catalog.philippi)
    (first now : Nat)
    (dayOf : Talmud.Person → Nat)
    (time : first ≤ now ∧ now ≤ dayOf Catalog.jesus)
    (participation expectCompletion : Catalog.Entry → Nat → Prop)
    (past : ∀ t, first ≤ t → t ≤ now → participation Catalog.philippi t)
    (hope : expectCompletion Catalog.philippi (dayOf Catalog.jesus)) :
    address Catalog.paul Catalog.philippi ∧ address Catalog.timothy Catalog.philippi ∧ participation Catalog.philippi first ∧
    participation Catalog.philippi now ∧ ∃ t, first ≤ t ∧ expectCompletion Catalog.philippi t := by
  exact ⟨letter _ (by decide),letter _ (by decide),past first (Nat.le_refl _) time.1,past now time.1 (Nat.le_refl _),
    dayOf Catalog.jesus,Nat.le_trans time.1 time.2,hope⟩

/-! Php.1.9 Php.1.10 Php.1.11 | jesus | What is the point of asking that charity increase in knowledge and discernment?
The prayer gives discernment of better things as an aim of growth in charity. It goes on to seek sincerity and fruit through Jesus. The proof composes the stated purposes without treating the prayer as a report of attainment. -/
theorem abound (growth discernment sincere : Prop)
    (fruitThrough : Talmud.Person → Prop)
    (first : growth → discernment)
    (further : discernment → sincere ∧ fruitThrough Catalog.jesus) :
    (growth → sincere ∧ fruitThrough Catalog.jesus) ∧ (¬sincere → ¬growth) := by
  exact ⟨fun g => further (first g),fun no h => no (further (first h)).1⟩

/-! Php.1.12 Php.1.13 Php.1.14 Php.1.15 Php.1.16 Php.1.17 Php.1.18 | jesus | Does the writer’s rejoicing depend on all preachers having a single motive?
Some preach Christ from charity and others from contention. Their motives differ but either kind of proclamation supplies the stated occasion for joy. Nothing in this inference endorses the contentious motive. -/
theorem furthered (motive : Nat → String)
    (preaches : Nat → Talmud.Person → Prop)
    (joy : Prop)
    (charity : ∃ p, motive p = "charity" ∧ preaches p Catalog.jesus)
    (envy : ∃ p, motive p = "contention" ∧ preaches p Catalog.jesus)
    (reason : (∃ p, preaches p Catalog.jesus) → joy) :
    joy ∧ ∃ p q, preaches p Catalog.jesus ∧ preaches q Catalog.jesus ∧ motive p ≠ motive q := by
  obtain ⟨p,a,h⟩ := charity
  obtain ⟨q,b,k⟩ := envy
  exact ⟨reason ⟨p,h⟩,p,q,h,k,by rw [a,b]; decide⟩

/-! Php.1.19 Php.1.20 Php.1.21 Php.1.22 Php.1.23 Php.1.24 Php.1.25 Php.1.26 | jesus | How does the writer’s expectation apply to both alternatives before him?
He weighs departure to be with Christ against remaining for the benefit of his readers. Under his expectation, either life or death magnifies Jesus. The common end does not decide which alternative he will experience. -/
theorem straitened (life death : Prop)
    (honour : Talmud.Person → Prop)
    (byLife : life → honour Catalog.jesus)
    (byDeath : death → honour Catalog.jesus)
    (choice : life ∨ death) :
    honour Catalog.jesus ∧ (¬life → death) ∧ (¬death → life) := by
  exact ⟨choice.elim byLife byDeath,fun h => choice.resolve_left h,fun h => choice.resolve_right h⟩

/-! Php.1.27 Php.1.28 Php.1.29 Php.1.30 | jesus | What two things are presented as granted to the Philippians for Christ?
Believing in Christ and suffering for him are both named. Removing one would make a description of the grant incomplete. No general inference from belief to suffering in every setting is needed. -/
theorem given (granted : String → Talmud.Person → Prop)
    (gift : ∀ x ∈ ["believe","suffer"], granted x Catalog.jesus) :
    granted "believe" Catalog.jesus ∧ granted "suffer" Catalog.jesus ∧ ¬(granted "believe" Catalog.jesus ∧ ¬granted "suffer" Catalog.jesus) := by
  exact ⟨gift _ (by decide),gift _ (by decide),fun h => h.2 (gift _ (by decide))⟩

/-! Php.2.1 Php.2.2 Php.2.3 Php.2.4 | jesus | How does the call to consider others apply to two members of the community?
The appeal to unity in Jesus asks each person to attend to the interests of others. A rule ranging over all distinct pairs applies in both directions, allowing mutual care. It imposes no ranking of the people themselves. -/
theorem humility (unityIn : Talmud.Person → Prop)
    (attends : Nat → Nat → Prop)
    (appeal : unityIn Catalog.jesus → ∀ i j, i ≠ j → attends i j) :
    unityIn Catalog.jesus → ∀ i j, i ≠ j → attends i j ∧ attends j i := by
  exact fun u i j d => ⟨appeal u i j d,appeal u j i (Ne.symm d)⟩

/-! Php.2.5 Php.2.6 Php.2.7 Php.2.8 Php.2.9 Php.2.10 Php.2.11 | jesus | What order connects service, the cross and exaltation in the passage about Jesus?
The account moves from taking the form of a servant through obedience unto death on the cross to exaltation. Its response extends to heaven, earth and under the earth. Counting the three spheres leaves no one of them outside the stated call. -/
theorem descent (servant cross exalted : Talmud.Person → Nat)
    (descent : servant Catalog.jesus < cross Catalog.jesus)
    (after : cross Catalog.jesus < exalted Catalog.jesus)
    (bowTo : String → Talmud.Person → Prop)
    (response : ∀ r ∈ ["heaven","earth","under the earth"], bowTo r Catalog.jesus) :
    servant Catalog.jesus < exalted Catalog.jesus ∧ bowTo "heaven" Catalog.jesus ∧ bowTo "earth" Catalog.jesus ∧ bowTo "under the earth" Catalog.jesus := by
  exact ⟨Nat.lt_trans descent after,response _ (by decide),response _ (by decide),response _ (by decide)⟩

/-! Php.2.12 Php.2.13 Php.2.14 Php.2.15 Php.2.16 Php.2.17 Php.2.18 | jesus | Does obedience depend on the writer’s physical presence?
The writer reports obedience even in his absence, describes God at work in willing and acting, and looks to the day of Christ. An instance of obedience during absence defeats the requirement that the writer always be present. -/
theorem works (present obey : Nat → Prop)
    (dayOf : Talmud.Person → Nat)
    (report : ∃ t, t < dayOf Catalog.jesus ∧ ¬present t ∧ obey t) :
    ¬∀ t, t < dayOf Catalog.jesus → obey t → present t := by
  obtain ⟨t,future,a,h⟩ := report
  exact fun necessary => a (necessary t future h)

/-! Php.2.19 Php.2.20 Php.2.21 Php.2.22 Php.2.23 Php.2.24 | jesus timothy | What distinguishes a plan to send Timothy from an unconditional departure date?
The writer hopes in Jesus to send Timothy after learning his own situation. The message attests Timothy’s earlier service. If that news still lies ahead, the planned departure lies ahead as well, with its precise day undetermined. -/
theorem timothy (now news : Nat)
    (planned : Talmud.Person → Nat)
    (hopeIn served : Talmud.Person → Prop)
    (hope : hopeIn Catalog.jesus)
    (record : served Catalog.timothy)
    (timing : news ≤ planned Catalog.timothy) :
    served Catalog.timothy ∧ hopeIn Catalog.jesus ∧ (now < news → now < planned Catalog.timothy) := by
  exact ⟨record,hope,fun later => Nat.lt_of_lt_of_le later timing⟩

/-! Php.1.1 Php.2.25 Php.2.26 Php.2.27 Php.2.28 Php.2.29 Php.2.30 | epaphroditus jesus paul | Why does the writer speak of mercy to two people in the illness of Epaphroditus?
The messenger nearly died in service to Jesus. Paul describes mercy to him and to himself, explaining that he was spared an additional sorrow. The two recipients and the single illness can thus be counted separately. -/
theorem mercy (nearDeath mercy sparedSorrow : Talmud.Person → Prop)
    (service : Talmud.Person → Talmud.Person → Prop)
    (danger : nearDeath Catalog.epaphroditus ∧ service Catalog.epaphroditus Catalog.jesus)
    (recipients : ∀ p ∈ [Catalog.epaphroditus,Catalog.paul], mercy p)
    (effect : mercy Catalog.paul → sparedSorrow Catalog.paul) :
    nearDeath Catalog.epaphroditus ∧ service Catalog.epaphroditus Catalog.jesus ∧ sparedSorrow Catalog.paul ∧
    ∃ p q, p ≠ q ∧ mercy p ∧ mercy q := by
  exact ⟨danger.1,danger.2,effect (recipients _ (by decide)),Catalog.epaphroditus,Catalog.paul,by decide,recipients _ (by decide),recipients _ (by decide)⟩

/-! Php.1.1 Php.3.1 Php.3.2 Php.3.3 Php.3.4 Php.3.5 Php.3.6 | paul israel tribe-benjamin benjamin hebrews pharisee jesus | How are lineage, community and practice distinguished in the seven credentials?
Paul speaks of Israel, the tribe named for Benjamin, the Hebrews and his standing as a Pharisee. These are different kinds of description. The text places the seven credentials alongside glorying in Jesus. The directory distinguishes the tribe from its ancestor. -/
theorem seven (stock : Talmud.Person → Talmud.Person → Prop)
    (member : Talmud.Person → Catalog.Entry → Prop)
    (namedFor : Catalog.Entry → Talmud.Person → Prop)
    (ancestry : stock Catalog.paul Catalog.israel)
    (tribe : namedFor Catalog.«tribe-benjamin» Catalog.benjamin)
    (claims : ∀ g ∈ [Catalog.«tribe-benjamin»,Catalog.hebrews,Catalog.pharisee], member Catalog.paul g)
    (gloriesIn : Talmud.Person → Talmud.Person → Prop)
    (contrast : gloriesIn Catalog.paul Catalog.jesus) :
    credentials.length = 7 ∧ stock Catalog.paul Catalog.israel ∧ gloriesIn Catalog.paul Catalog.jesus ∧
    (∃ g, namedFor g Catalog.benjamin ∧ member Catalog.paul g) ∧ member Catalog.paul Catalog.hebrews ∧ member Catalog.paul Catalog.pharisee := by
  exact ⟨rfl,ancestry,contrast,⟨Catalog.«tribe-benjamin»,tribe,claims _ (by decide)⟩,claims _ (by decide),claims _ (by decide)⟩

/-! Php.3.7 Php.3.8 Php.3.9 Php.3.10 Php.3.11 | jesus | What change of valuation is asserted about earlier gains?
The same things previously regarded as gains are counted as losses for the sake of Jesus. If at least one earlier gain is given, the change excludes a valuation unchanged on every item. -/
theorem loss (former current : Nat → String)
    (forSakeOf : Talmud.Person → Nat → Prop)
    (someGain : ∃ x, former x = "gain")
    (newValue : ∀ x, former x = "gain" → current x = "loss" ∧ forSakeOf Catalog.jesus x) :
    ∃ x, forSakeOf Catalog.jesus x ∧ current x ≠ former x := by
  obtain ⟨x,g⟩ := someGain
  obtain ⟨l,c⟩ := newValue x g
  exact ⟨x,c,by rw [l,g]; decide⟩

/-! Php.1.1 Php.3.12 Php.3.13 Php.3.14 Php.3.15 Php.3.16 | paul jesus | Is pursuit of the prize here a claim to have attained it already?
Paul explicitly denies present attainment while describing his pursuit of the calling in Jesus. That pair refutes the rule that every participant in the pursuit has already reached the goal. -/
theorem press (pursues : Talmud.Person → Talmud.Person → Prop)
    (attained : Talmud.Person → Prop)
    (course : pursues Catalog.paul Catalog.jesus)
    (unfinished : ¬attained Catalog.paul) :
    (∃ p, pursues p Catalog.jesus) ∧ ¬∀ p, pursues p Catalog.jesus → attained p := by
  exact ⟨⟨Catalog.paul,course⟩,fun rule => unfinished (rule _ course)⟩

/-! Php.3.17 Php.3.18 Php.3.19 Php.3.20 Php.3.21 | jesus | What is expected of the saviour awaited from heaven?
The awaited person is Jesus. The text attributes to him power to subject all things and describes transformation of the lowly body into conformity with his glorious body. Restricting the general power to this case supplies the condition for the expected transformation. -/
theorem heaven (awaited : Talmud.Person → Prop)
    (canSubject : Talmud.Person → String → Prop)
    (reform : Talmud.Person → Prop)
    (hope : awaited Catalog.jesus)
    (power : ∀ x, canSubject Catalog.jesus x)
    (promise : canSubject Catalog.jesus "body" → reform Catalog.jesus) :
    ∃ p, awaited p ∧ canSubject p "body" ∧ reform p := by
  exact ⟨Catalog.jesus,hope,power _,promise (power _)⟩

/-! Php.4.1 Php.4.2 Php.4.3 Php.4.4 Php.4.5 Php.4.6 Php.4.7 | euodia syntyche clement jesus | To whom is agreement urged, and who else is named among the workers?
Evodia and Syntyche receive the same appeal. Clement is named among the workers, and the peace of God is described as guarding hearts and minds in Jesus. Clement’s presence in the list of workers does not put him in the named pair. -/
theorem peace (addressed : List Talmud.Person)
    (pair : addressed = [Catalog.euodia,Catalog.syntyche])
    (laboured : Talmud.Person → Prop)
    (company : laboured Catalog.clement)
    (guardsIn : Talmud.Person → Prop)
    (hope : guardsIn Catalog.jesus) :
    addressed.Nodup ∧ addressed.length = 2 ∧ Catalog.clement ∉ addressed ∧ laboured Catalog.clement ∧ guardsIn Catalog.jesus := by
  rw [pair]
  exact ⟨by decide,rfl,by decide,company,hope⟩

/-! Php.4.8 Php.4.9 |  | What distinction is made between the things to consider and the things to do?
A list of qualities directs thought. Learning, receiving, hearing and seeing the writer’s example direct practice. The model tests each instruction on its own terms, with seeing and hearing sufficient to apply the latter in a particular case. -/
theorem think (thinkOn : String → Prop)
    (seen heard doIt : Nat → Prop)
    (thought : ∀ q ∈ ["true","modest","just","holy","lovely","of good fame"], thinkOn q)
    (practice : ∀ a, seen a ∧ heard a → doIt a) :
    thinkOn "just" ∧ thinkOn "lovely" ∧ ∀ a, seen a → ¬doIt a → ¬heard a := by
  exact ⟨thought _ (by decide),thought _ (by decide),fun a s no h => no (practice _ ⟨s,h⟩)⟩

/-! Php.4.10 Php.4.11 Php.4.12 Php.4.13 Php.4.14 |  | Does learned contentment require abundance?
The writer describes being instructed in both fullness and hunger, abundance and need. Contentment in both conditions supplies a counterexample to the claim that abundance is necessary, while leaving room for gratitude for the help received. -/
theorem content (content : String → Prop)
    (learned : ∀ state ∈ ["abundance","need"], content state) :
    content "abundance" ∧ ¬∀ s, content s → s = "abundance" := by
  exact ⟨learned _ (by decide),fun all => (by decide : "need" ≠ "abundance") (all "need" (learned _ (by decide)))⟩

/-! Php.4.15 Php.4.16 Php.4.17 Php.4.18 Php.4.19 Php.4.20 | macedonia philippi thessalonica epaphroditus jesus | Which church supported the writer on leaving Macedonia, and how often at Thessalonica?
The writer singles out Philippi in giving and receiving after his departure. Once and again at Thessalonica implies at least two gifts. The closing receipt names Epaphroditus and the promise names Jesus. The count leaves the messenger of each earlier gift open. -/
theorem onceAgain (departure : Catalog.Entry → Prop)
    (left : departure Catalog.macedonia)
    (shared : Catalog.Entry → Prop)
    (only : departure Catalog.macedonia → ∀ r, shared r ↔ r = Catalog.philippi)
    (sent : Catalog.Entry → Catalog.Entry → Nat)
    (again : 1 < sent Catalog.philippi Catalog.thessalonica)
    (receipt supplies : Talmud.Person → Prop)
    (closing : receipt Catalog.epaphroditus ∧ supplies Catalog.jesus) :
    shared Catalog.philippi ∧ (∀ a b, shared a → shared b → a = b) ∧
    2 ≤ sent Catalog.philippi Catalog.thessalonica ∧ receipt Catalog.epaphroditus ∧ supplies Catalog.jesus := by
  exact ⟨(only left _).mpr rfl,fun a b x y => ((only left a).mp x).trans ((only left b).mp y).symm,again,closing⟩

/-! Php.4.21 Php.4.22 Php.4.23 | jesus caesar | How does the greeting distinguish a household within the larger company?
Paul addresses every saint in Jesus. Among the saints sending greetings he singles out those of Caesar’s household. Distinguishing the title from a personal name lets a member of the household belong to the larger company without identifying a particular emperor. -/
theorem caesar (saintIn : Nat → Talmud.Person → Prop)
    (ofHouse : Nat → Catalog.Entry → Prop)
    (greets : Nat → Prop)
    (group : ∃ n, saintIn n Catalog.jesus ∧ ofHouse n Catalog.caesar)
    (all : ∀ n, saintIn n Catalog.jesus → greets n) :
    ∃ n, ofHouse n Catalog.caesar ∧ greets n := by
  obtain ⟨n,h,f⟩ := group
  exact ⟨n,f,all n h⟩

end Bible.ColossiansPhilippians
