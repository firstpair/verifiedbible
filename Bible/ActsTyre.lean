import Bible.Catalog
import Bible.ActsSeven

namespace Bible.ActsTyre

/-! Act.20.38 Act.21.1 Act.21.2 Act.21.3 | cos rhodes patara phoenicia syria cyprus tyre | Where does the ship bound for Phenice unload?
After the farewell the route names Coos, Rhodes and Patara. There the party finds a ship crossing to Phenice. Cyprus is sighted and left to the left as they sail into Syria. The cargo is due to be unloaded at Tyre. The two regions, island in sight and unloading port play distinct roles in this report. -/
theorem unloading (boundFor sailedInto inSight unloadAt : Catalog.Entry)
    (legs : List Catalog.Entry)
    (first : legs = [Catalog.cos,Catalog.rhodes,Catalog.patara])
    (regions : boundFor = Catalog.phoenicia ∧ sailedInto = Catalog.syria)
    (island : inSight = Catalog.cyprus)
    (cargo : unloadAt = Catalog.tyre) :
    legs.getLast? = some Catalog.patara ∧ boundFor = Catalog.phoenicia ∧ sailedInto = Catalog.syria ∧ inSight ≠ unloadAt ∧ unloadAt ∉ legs := by
  rw [first,island,cargo]
  exact ⟨rfl,regions.1,regions.2,by decide,by decide⟩

/-! Act.21.3 Act.21.4 Act.21.5 Act.21.6 Act.21.7 | paul jerusalem tyre acco | Do all those who kneel on the shore make the voyage to Ptolemais?
The disciples at Tyre warn Paul about Jerusalem. At the end of seven days they accompany the party with wives and children. After prayer and farewell on the shore the travellers board and the others go home. The voyage by sea ends at Ptolemais, with a stay of one day. The two stays differ by six days. -/
theorem shore (warnedAbout : Talmud.Person → Catalog.Entry → Prop)
    (days : Catalog.Entry → Nat)
    (pray embark goHome : Bool → Prop)
    (counsel : warnedAbout Catalog.paul Catalog.jerusalem)
    (stays : days Catalog.tyre = 7 ∧ days Catalog.acco = 1)
    (travellers : pray true ∧ embark true)
    (families : pray false ∧ goHome false ∧ ¬ embark false) :
    warnedAbout Catalog.paul Catalog.jerusalem ∧ days Catalog.tyre = days Catalog.acco + 6 ∧ (∃ g, pray g ∧ embark g) ∧ (∃ g, pray g ∧ goHome g ∧ ¬ embark g) := by
  exact ⟨counsel,by omega,⟨true,travellers⟩,false,families⟩

/-! Act.21.8 Act.21.9 Act.6.5 Act.1.13 | paul philip caesarea daughters-philip philip-g5376g | How does the visit at Caesarea identify Philip and his daughters?
Paul’s party stays with Philip the evangelist, one of the seven. His four daughters prophesy. Using the actual list from Acts 6, the host belongs to that list and the Philip in the list of apostles has a different key. The number four refers to his daughters. -/
theorem evangelist (host : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (children : Talmud.Person → Catalog.Entry)
    (count : Catalog.Entry → Nat)
    (visit : host Catalog.paul = Catalog.philip ∧ home Catalog.philip = Catalog.caesarea)
    (family : children Catalog.philip = Catalog.«daughters-philip» ∧ count Catalog.«daughters-philip» = 4) :
    host Catalog.paul ∈ ActsSeven.seven ∧ Catalog.«philip-g5376g» ∉ ActsSeven.seven ∧ home (host Catalog.paul) = Catalog.caesarea ∧ count (children (host Catalog.paul)) = 4 := by
  rw [visit.1,family.1]
  exact ⟨by decide,by decide,visit.2,family.2⟩

/-! Act.21.10 Act.21.11 | agabus judea paul judah jerusalem gentile | Whose hands does Agabus bind and whose binding does he predict?
Agabus arrives from Judea, takes Paul’s girdle and binds his own hands and feet. His words concern the owner of the girdle. They name the Jews in Jerusalem and delivery into Gentile hands. The subject in the sign and the subject in the prediction differ. -/
theorem girdle (origin : Talmud.Person → Catalog.Entry)
    (owner boundNow boundLater : Talmud.Person)
    (foretoldBy : Talmud.Person → Talmud.Person → Prop)
    (place deliveredTo : Catalog.Entry)
    (visit : origin Catalog.agabus = Catalog.judea)
    (sign : owner = Catalog.paul ∧ boundNow = Catalog.agabus)
    (prediction : boundLater = owner ∧ foretoldBy boundLater Catalog.judah)
    (whereTo : place = Catalog.jerusalem ∧ deliveredTo = Catalog.gentile) :
    origin Catalog.agabus = Catalog.judea ∧ boundNow ≠ boundLater ∧ foretoldBy Catalog.paul Catalog.judah ∧ place = Catalog.jerusalem ∧ deliveredTo = Catalog.gentile := by
  obtain ⟨rfl,h⟩ := prediction
  rw [sign.1] at h ⊢
  rw [sign.2]
  exact ⟨visit,by decide,h,whereTo⟩

/-! Act.21.12 Act.21.13 Act.21.14 Act.21.15 Act.21.16 Act.21.17 | paul jerusalem jesus caesarea mnason cyprus | Does the warning stop the journey to Jerusalem?
The companions and the local believers urge Paul to stay. He declares his readiness to be bound or die at Jerusalem for the name of Jesus. They cease trying to persuade him. Disciples of Caesarea accompany the party with Mnason of Cyprus, their prospective host. The brethren receive them in Jerusalem. The advice and the eventual arrival concern the same city. -/
theorem unpersuaded (discouraged reaches : Talmud.Person → Catalog.Entry → Prop)
    (readyFor : Talmud.Person → Talmud.Person → Prop)
    (origin : Talmud.Person → Catalog.Entry)
    (escortsFrom : Catalog.Entry → Prop)
    (appeal : discouraged Catalog.paul Catalog.jerusalem)
    (resolve : readyFor Catalog.paul Catalog.jesus)
    (company : escortsFrom Catalog.caesarea ∧ origin Catalog.mnason = Catalog.cyprus)
    (arrival : reaches Catalog.paul Catalog.jerusalem) :
    readyFor Catalog.paul Catalog.jesus ∧ escortsFrom Catalog.caesarea ∧ origin Catalog.mnason = Catalog.cyprus ∧ ¬ ∀ p c, discouraged p c → ¬ reaches p c := by
  grind

/-! Act.21.18 Act.21.19 Act.21.20 Act.21.21 Act.21.22 | paul james-g2385i gentile judah moses | What distinction does the meeting with James make between two reports?
Paul describes to James and the elders his ministry among the Gentiles. They glorify God and describe many Jewish believers zealous for the law. They also report what those believers have heard about teaching Jews among the Gentiles to depart from Moses. Evidence of Gentile ministry does not by itself settle the content of the reported charge. -/
theorem reports (meets allegedAgainst : Talmud.Person → Talmud.Person → Prop)
    (worksAmong : Talmud.Person → Catalog.Entry → Prop)
    (zealousAmong : Talmud.Person → Prop)
    (visit : meets Catalog.paul Catalog.«james-g2385i»)
    (account : worksAmong Catalog.paul Catalog.gentile)
    (response : zealousAmong Catalog.judah)
    (rumour : allegedAgainst Catalog.paul Catalog.moses) :
    zealousAmong Catalog.judah ∧ ∃ p, meets p Catalog.«james-g2385i» ∧ worksAmong p Catalog.gentile ∧ allegedAgainst p Catalog.moses := by
  exact ⟨response,Catalog.paul,visit,account,rumour⟩

/-! Act.21.23 Act.21.24 Act.21.25 Act.21.26 | paul gentile | Does the proposal add a fifth original vow holder?
Four men already have a vow. Paul is asked to purify himself with them and bear the expense. He takes them into the procedure the next day. The instruction concerning Gentile believers is recalled separately. Counting Paul as an additional participant yields five participating, while the stated earlier group remains four. -/
theorem fourVows (joins : Talmud.Person → Prop)
    (separateLetter : Catalog.Entry → Prop)
    (vows participants : Nat)
    (before : vows = 4)
    (action : joins Catalog.paul)
    (company : joins Catalog.paul → participants = vows + 1)
    (scope : separateLetter Catalog.gentile) :
    separateLetter Catalog.gentile ∧ participants = 5 ∧ vows ≠ participants := by
  have h := company action
  exact ⟨scope,by omega,by omega⟩

/-! Act.21.27 Act.21.28 Act.21.29 Act.21.30 | judah asia israel paul gentile trophimus ephesus | What did the accusers actually see concerning Trophimus?
Jews from Asia address the men of Israel and accuse Paul of bringing Gentiles into the temple. The narrator reports seeing Trophimus of Ephesus with Paul in the city and supposing an entry into the temple. Paul himself is dragged out. The observation and the supposition can be recorded without treating the entry of Trophimus as observed. -/
theorem supposition (fromRegion : Talmud.Person → Catalog.Entry → Prop)
    (appeal : Talmud.Person → Talmud.Person → Prop)
    (charge : Talmud.Person → Catalog.Entry → Prop)
    (sawInCity supposesEntry : Talmud.Person → Talmud.Person → Prop)
    (source : fromRegion Catalog.judah Catalog.asia ∧ appeal Catalog.judah Catalog.israel)
    (accusation : charge Catalog.paul Catalog.gentile)
    (origin : fromRegion Catalog.trophimus Catalog.ephesus)
    (seen : sawInCity Catalog.paul Catalog.trophimus)
    (inferred : supposesEntry Catalog.paul Catalog.trophimus) :
    fromRegion Catalog.judah Catalog.asia ∧ appeal Catalog.judah Catalog.israel ∧ charge Catalog.paul Catalog.gentile ∧ ∃ p, fromRegion p Catalog.ephesus ∧ sawInCity Catalog.paul p ∧ supposesEntry Catalog.paul p := by
  exact ⟨source.1,source.2,accusation,Catalog.trophimus,origin,seen,inferred⟩

/-! Act.21.31 Act.21.32 Act.21.33 Act.21.34 Act.21.35 Act.21.36 Act.23.26 | lysias jerusalem paul | Is an agreed charge available when the tribune orders custody?
News of the confusion at Jerusalem reaches the tribune, identified by the later letter as Claudius Lysias. He interrupts the beating, orders two chains and asks what Paul has done. The crowd gives conflicting answers. The soldiers carry Paul up the steps. Custody here precedes certainty about the charge. -/
theorem custody (warnedAt : Talmud.Person → Catalog.Entry → Prop)
    (binds knowsCharge : Talmud.Person → Talmud.Person → Prop)
    (chains : Talmud.Person → Nat)
    (message : warnedAt Catalog.lysias Catalog.jerusalem)
    (order : binds Catalog.lysias Catalog.paul ∧ chains Catalog.paul = 2)
    (noise : ¬ knowsCharge Catalog.lysias Catalog.paul) :
    warnedAt Catalog.lysias Catalog.jerusalem ∧ chains Catalog.paul = 2 ∧ ¬ ∀ a b, binds a b → knowsCharge a b := by
  grind

/-! Act.21.37 Act.21.38 Act.21.39 Act.21.40 | lysias paul greek egyptian-tribune egypt tarsus cilicia judah hebrew | Which identity is proposed by the tribune and which does Paul give?
Lysias asks about Greek and whether Paul is the Egyptian associated with four thousand men. Paul identifies himself as a Jew of Tarsus in Cilicia. Granted leave he addresses the crowd in the Hebrew tongue. The Egyptian is an identity proposed in a question. The switch of languages and the named city must be recorded separately. -/
theorem languages (askedOf : Talmud.Person → Talmud.Person → Catalog.Entry)
    (addresses : Talmud.Person → Catalog.Entry)
    (origin : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (peopleOf : Talmud.Person → Talmud.Person → Prop)
    (question : askedOf Catalog.lysias Catalog.paul = Catalog.greek ∧ origin Catalog.«egyptian-tribune» = Catalog.egypt)
    (reply : origin Catalog.paul = Catalog.tarsus ∧ region Catalog.tarsus = Catalog.cilicia ∧ peopleOf Catalog.paul Catalog.judah)
    (crowd : addresses Catalog.paul = Catalog.hebrew) :
    askedOf Catalog.lysias Catalog.paul ≠ addresses Catalog.paul ∧ origin Catalog.«egyptian-tribune» ≠ origin Catalog.paul ∧ region (origin Catalog.paul) = Catalog.cilicia ∧ peopleOf Catalog.paul Catalog.judah := by
  rw [question.1,question.2,crowd,reply.1]
  exact ⟨by decide,by decide,reply.2⟩

end Bible.ActsTyre
