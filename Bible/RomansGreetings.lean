import Bible.Catalog

namespace Bible.RomansGreetings

/-! Rom.16.1 Rom.16.2 | phoebe cenchreae paul | How does the commendation of Phebe go beyond a request for welcome?
Paul identifies Phebe with the church at Cenchrae. He asks his readers to receive her and to assist in whatever business she needs. Her help to him supplies a personal instance of the support he recalls. The church location gives no itinerary for a voyage. -/
theorem phebe (serves : Talmud.Person → Catalog.Entry → Prop)
    (helped : Talmud.Person → Talmud.Person → Prop)
    (welcome : Talmud.Person → Prop)
    (needs assist : Talmud.Person → Nat → Prop)
    (standing : serves Catalog.phoebe Catalog.cenchreae)
    (past : helped Catalog.phoebe Catalog.paul)
    (request : welcome Catalog.phoebe ∧ ∀ task, needs Catalog.phoebe task → assist Catalog.phoebe task) :
    ∃ p, serves p Catalog.cenchreae ∧ helped p Catalog.paul ∧ welcome p ∧ ¬ ∃ task, needs p task ∧ ¬ assist p task := by
  refine ⟨_,standing,past,request.1,?_⟩
  rintro ⟨task,h,no⟩
  exact no (request.2 task h)

/-! Rom.16.3 Rom.16.4 Rom.16.5 | priscilla jesus aquila gentile | Which two helpers are included in the thanks of the churches?
Prisca and Aquila are named as helpers in Jesus who risked their lives for Paul. The churches of the Gentiles join in thanks. The greeting continues to the church in the couple’s house. Counting the two hosts separately preserves a single shared location. -/
theorem hosts (helpersIn : Talmud.Person → Talmud.Person → Prop)
    (thanks : Catalog.Entry → Talmud.Person → Prop)
    (house : Talmud.Person → Nat)
    (first : helpersIn Catalog.priscilla Catalog.jesus ∧ helpersIn Catalog.aquila Catalog.jesus)
    (grateful : thanks Catalog.gentile Catalog.priscilla ∧ thanks Catalog.gentile Catalog.aquila)
    (location : house Catalog.priscilla = house Catalog.aquila) :
    ∃ h, house Catalog.priscilla = h ∧ house Catalog.aquila = h ∧ helpersIn Catalog.priscilla Catalog.jesus ∧ helpersIn Catalog.aquila Catalog.jesus ∧ thanks Catalog.gentile Catalog.priscilla ∧ thanks Catalog.gentile Catalog.aquila := by
  exact ⟨_,location,rfl,first.1,first.2,grateful⟩

/-! Rom.16.5 | epaenetus jesus asia achaia | Which part of the greeting to Epenetus varies with the edition?
The English, Italian and Latin readings place the firstfruits in Asia. The Greek and Russian readings have Achaia. The greeting and its relation to Christ identify the same person in both readings. Treating the regional fields as interchangeable would collapse two distinct directory places. -/
theorem region (west east : Talmud.Person → Talmud.Person → Catalog.Entry)
    (first : west Catalog.epaenetus Catalog.jesus = Catalog.asia)
    (second : east Catalog.epaenetus Catalog.jesus = Catalog.achaia) :
    west Catalog.epaenetus Catalog.jesus ≠ east Catalog.epaenetus Catalog.jesus := by
  rw [first,second]
  decide

/-! Rom.16.6 Rom.16.7 | mary-g3137m andronicus jesus paul junia | What does the greeting to the two fellow prisoners say about their timing?
Mary is commended for labour. Andronicus and Junias are described together as kinsmen and fellow prisoners and as being in Christ before Paul. Their common priority leaves their order relative to each other unspecified. Junia is the directory heading used for Junias. -/
theorem before (laboured : Talmud.Person → Prop)
    (joined : Talmud.Person → Talmud.Person → Nat)
    (report : laboured Catalog.«mary-g3137m»)
    (first : joined Catalog.andronicus Catalog.jesus < joined Catalog.paul Catalog.jesus)
    (second : joined Catalog.junia Catalog.jesus < joined Catalog.paul Catalog.jesus) :
    laboured Catalog.«mary-g3137m» ∧ max (joined Catalog.andronicus Catalog.jesus) (joined Catalog.junia Catalog.jesus) < joined Catalog.paul Catalog.jesus := by
  exact ⟨report,by omega⟩

/-! Rom.16.8 Rom.16.9 Rom.16.10 | ampliatus stachys urbanus jesus apelles | How are four successive greetings distinguished?
Ampliatus and Stachys are both called beloved. Between them Paul names Urbanus as a helper in Jesus, and he follows them with Apelles as approved in Christ. The repeated endearment supplies two distinct bearers without merging the descriptions of the other two. -/
theorem descriptions (beloved : Talmud.Person → Prop)
    (helps approved : Talmud.Person → Talmud.Person → Prop)
    (pair : beloved Catalog.ampliatus ∧ beloved Catalog.stachys)
    (work : helps Catalog.urbanus Catalog.jesus)
    (tested : approved Catalog.apelles Catalog.jesus) :
    helps Catalog.urbanus Catalog.jesus ∧ approved Catalog.apelles Catalog.jesus ∧ ∃ p q, p ≠ q ∧ beloved p ∧ beloved q := by
  exact ⟨work,tested,Catalog.ampliatus,Catalog.stachys,by decide,pair⟩

/-! Rom.16.10 Rom.16.11 | house-aristobulus aristobulus herodion house-narcissus narcissus | Does greeting a household name its head as the person greeted?
The passage addresses people of Aristobulus’ household, then Herodian, then those of Narcissus’ household who are in the Lord. The two household keys retain the names by which the groups are identified. Herodian receives a separate personal greeting. No premise here says either household head was present. -/
theorem houses (owner : Catalog.Entry → Talmud.Person)
    (named : Talmud.Person → Prop)
    (byHouse : Catalog.Entry → Prop)
    (first : owner Catalog.«house-aristobulus» = Catalog.aristobulus ∧ byHouse Catalog.«house-aristobulus»)
    (middle : named Catalog.herodion)
    (last : owner Catalog.«house-narcissus» = Catalog.narcissus ∧ byHouse Catalog.«house-narcissus») :
    named Catalog.herodion ∧ byHouse Catalog.«house-aristobulus» ∧ byHouse Catalog.«house-narcissus» ∧ owner Catalog.«house-aristobulus» ≠ owner Catalog.«house-narcissus» := by
  refine ⟨middle,first.2,last.2,?_⟩
  rw [first.1,last.1]
  decide

/-! Rom.16.12 | tryphaena tryphosa persis | Which three people are commended for labour in the same verse?
Tryphaena and Tryphosa are named together. Persis is singled out as beloved and as having laboured much. Taking that stronger description to imply labour gives one common predicate for the three, without assigning the same amount to all. -/
theorem labour (labours much : Talmud.Person → Prop)
    (pair : labours Catalog.tryphaena ∧ labours Catalog.tryphosa)
    (third : much Catalog.persis)
    (implication : ∀ p, much p → labours p) :
    labours Catalog.tryphaena ∧ labours Catalog.tryphosa ∧ labours Catalog.persis ∧ [Catalog.tryphaena,Catalog.tryphosa,Catalog.persis].Nodup := by
  exact ⟨pair.1,pair.2,implication _ third,by decide⟩

/-! Rom.16.13 Mrk.15.21 | mother-rufus-rome rufus-g4504h paul rufus | Does the phrase about Rufus’ mother require two women?
The wording connects one mother with Rufus and says that Paul calls her his own too. The model keeps motherhood of Rufus and Paul’s expression of kinship as distinct predicates on one woman. The entry for Rufus here is separate from the name in Mark, leaving the historical identification open. -/
theorem rufus (motherOf calledMotherBy : Talmud.Person → Talmud.Person → Prop)
    (family : motherOf Catalog.«mother-rufus-rome» Catalog.«rufus-g4504h»)
    (greeting : calledMotherBy Catalog.«mother-rufus-rome» Catalog.paul) :
    Catalog.«rufus-g4504h» ≠ Catalog.rufus ∧ ∃ p, motherOf p Catalog.«rufus-g4504h» ∧ calledMotherBy p Catalog.paul := by
  exact ⟨by decide,_,family,greeting⟩

def brethren := [Catalog.asyncritus,Catalog.phlegon,Catalog.hermas,Catalog.patrobas,Catalog.hermes]

def saints := [Catalog.philologus,Catalog.julia,Catalog.nereus,Catalog.«sister-nereus»,Catalog.olympas]

/-! Rom.16.14 Rom.16.15 | sister-nereus nereus asyncritus phlegon hermas patrobas hermes philologus julia olympas | How many individuals are specified before each wider company is included?
The first group lists five people, with Hermas and Hermes in separate positions. The next group names four people and includes the sister of Nereus. Each group then widens to companions whose number is not given. The ten individual keys count the two lists before those additions. -/
theorem companions (sibling : Talmud.Person → Talmud.Person → Prop)
    (relationship : sibling Catalog.«sister-nereus» Catalog.nereus) :
    brethren = [Catalog.asyncritus,Catalog.phlegon,Catalog.hermas,Catalog.patrobas,Catalog.hermes] ∧ saints = [Catalog.philologus,Catalog.julia,Catalog.nereus,Catalog.«sister-nereus»,Catalog.olympas] ∧ brethren.length = saints.length ∧ (brethren ++ saints).length = 10 ∧ (brethren ++ saints).Nodup ∧ sibling Catalog.«sister-nereus» Catalog.nereus := by
  exact ⟨rfl,rfl,rfl,rfl,by decide,relationship⟩

def greeted := [Catalog.priscilla,Catalog.aquila,Catalog.epaenetus,Catalog.«mary-g3137m»,Catalog.andronicus,Catalog.junia,
   Catalog.ampliatus,Catalog.urbanus,Catalog.stachys,Catalog.apelles,Catalog.herodion,Catalog.tryphaena,Catalog.tryphosa,
   Catalog.persis,Catalog.«rufus-g4504h»,Catalog.«mother-rufus-rome»] ++ brethren ++ saints

/-! Rom.16.3 Rom.16.4 Rom.16.5 Rom.16.6 Rom.16.7 Rom.16.8 Rom.16.9 Rom.16.10 Rom.16.11 Rom.16.12 Rom.16.13 Rom.16.14 Rom.16.15 Rom.16.16 | jesus aristobulus narcissus phoebe mother-rufus-rome sister-nereus aquila priscilla gentile achaia asia epaenetus mary-g3137m andronicus junia ampliatus stachys urbanus apelles herodion house-aristobulus house-narcissus persis tryphaena tryphosa rufus-g4504h asyncritus hermas hermes patrobas phlegon julia nereus olympas philologus | How many distinct individual entries are addressed in the greetings?
Count each individually specified addressee, omitting the unnamed companies and the two heads whose names identify households. The result is twenty-six people, twenty-four with personal names and two identified by relationship. The commendation of Phebe comes before these greetings. The churches of Christ greet collectively. -/
theorem individuals (churchesOf : Talmud.Person → Prop)
    (send : churchesOf Catalog.jesus) :
    greeted.length = 26 ∧ greeted.Nodup ∧ Catalog.aristobulus ∉ greeted ∧ Catalog.narcissus ∉ greeted ∧ Catalog.phoebe ∉ greeted ∧ ((greeted.erase Catalog.«mother-rufus-rome»).erase Catalog.«sister-nereus»).length = 24 ∧ churchesOf Catalog.jesus := by
  exact ⟨rfl,by decide,by decide,by decide,by decide,by decide,send⟩

/-! Rom.16.16 Rom.16.17 Rom.16.18 Rom.16.19 Rom.16.20 | jesus satan | Does the appeal to mutual greeting remove the warning about divisions?
Paul passes from greetings to a warning about divisive teachers, distinguishing their attractive speech from service of Jesus. He rejoices at the readers’ obedience and still asks for discernment. The closing wish concerning Satan and blessing of grace do not license an inference from pleasant speech to faithful service. -/
theorem discernment (pleasant divisive : Nat → Prop)
    (serves : Nat → Talmud.Person → Prop)
    (wishAgainst : Catalog.Entry → Prop)
    (danger : ∃ n, divisive n ∧ pleasant n)
    (limit : ∀ n, divisive n → ¬ serves n Catalog.jesus)
    (wish : wishAgainst Catalog.satan) :
    wishAgainst Catalog.satan ∧ ¬ (∀ n, pleasant n → serves n Catalog.jesus) := by
  obtain ⟨n,d,p⟩ := danger
  exact ⟨wish,fun h => limit n d (h n p)⟩

def senders := [Catalog.timothy,Catalog.lucius,Catalog.jason,Catalog.sopater,Catalog.tertius,Catalog.gaius,Catalog.erastus,Catalog.quartus]

/-! Rom.16.21 Rom.16.22 Rom.16.23 Rom.16.3 Rom.16.4 Rom.16.5 Rom.16.6 Rom.16.7 Rom.16.8 Rom.16.9 Rom.16.10 Rom.16.11 Rom.16.12 Rom.16.13 Rom.16.14 Rom.16.15 Rom.16.16 | timothy lucius jason sopater tertius gaius erastus quartus | How does the direction of greeting change after the warning?
Timothy, Lucius, Jason and Sosipater send greetings. Tertius interposes his own greeting. Caius, Erastus and Quartus complete the individual list. The count omits the collective church. It uses the directory headings Sopater and Gaius for Sosipater and Caius. None of the eight keys occurs in the earlier list of individual recipients. -/
theorem greetingFrom :
    senders = [Catalog.timothy,Catalog.lucius,Catalog.jason,Catalog.sopater,Catalog.tertius,Catalog.gaius,Catalog.erastus,Catalog.quartus] ∧ senders.length = 8 ∧ senders.Nodup ∧ senders.filter (fun p => greeted.contains p) = [] := by
  exact ⟨rfl,rfl,by decide,by decide⟩

/-! Rom.16.21 Act.20.4 | sopater timothy | Which comparison depends on a directory identification?
Timothy appears under the same name in the travelling party and the greeting. The names Sopater and Sosipater differ in print. STEP groups them. Using that convention gives two common keys. Removing the disputed one leaves Timothy. The calculation cannot establish the historical identity independently. -/
theorem sosipater :
    ([Catalog.sopater,Catalog.timothy].filter (fun p => senders.contains p)) = [Catalog.sopater,Catalog.timothy] ∧ ([Catalog.sopater,Catalog.timothy].erase Catalog.sopater).filter (fun p => senders.contains p) = [Catalog.timothy] := by
  decide

/-! Rom.16.21 Rom.16.22 Rom.16.23 Rom.1.1 | paul tertius gaius erastus | How does Tertius distinguish the role of writer from the opening voice?
Paul names himself at the beginning. Tertius says in his own greeting that he wrote the epistle. The following greeting names a host and a city treasurer. The four distinct keys make it possible to record the roles independently. Calling Tertius the scribe does not settle how the letter was composed. -/
theorem scribe (opens writes hosts treasurer : Talmud.Person → Prop)
    (first : opens Catalog.paul)
    (second : writes Catalog.tertius)
    (last : hosts Catalog.gaius ∧ treasurer Catalog.erastus) :
    [Catalog.paul,Catalog.tertius,Catalog.gaius,Catalog.erastus].Nodup ∧ opens Catalog.paul ∧ writes Catalog.tertius ∧ hosts Catalog.gaius ∧ treasurer Catalog.erastus := by
  exact ⟨by decide,first,second,last⟩

/-! Rom.16.20 Rom.16.24 Rom.16.25 Rom.16.26 Rom.16.27 | jesus | What connects the two blessings and the concluding doxology?
The grace of Jesus is invoked before and after the senders’ greetings. In the English order the final lines speak of preaching Jesus, of a mystery once hidden and now manifested among the nations, and of glory through Jesus. Earlier concealment and present disclosure require distinct times. The Russian edition places the three lines after chapter 14. -/
theorem close (blessing : Nat → Talmud.Person → Prop)
    (preaches through : Talmud.Person → Prop)
    (disclosed : Nat → Prop)
    (thenTime now : Nat)
    (pair : blessing 20 Catalog.jesus ∧ blessing 24 Catalog.jesus)
    (change : ¬ disclosed thenTime ∧ disclosed now)
    (close : preaches Catalog.jesus ∧ through Catalog.jesus) :
    thenTime ≠ now ∧ ∃ p, blessing 20 p ∧ blessing 24 p ∧ preaches p ∧ through p := by
  exact ⟨fun eq => change.1 (eq.symm ▸ change.2),_,pair.1,pair.2,close⟩

end Bible.RomansGreetings
