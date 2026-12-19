import Bible.Catalog

namespace Bible.ActsEphesus

/-! Act.19.1 Act.19.2 Act.19.3 Act.19.4 Act.19.5 Act.19.6 Act.19.7 | apollos corinth paul ephesus john jesus | Does the reference to John’s baptism identify Apollo as one of this group?
While Apollo is at Corinth Paul finds disciples at Ephesus. They know John’s baptism. Paul explains John’s direction to believe in Jesus. Baptism in the Lord Jesus’ name precedes the laying on of hands, tongues and prophecy. The description of about twelve men is approximate. The simultaneous places exclude Apollo from this group under a single location assignment. -/
theorem instruction (location : Talmud.Person → Catalog.Entry)
    (pointsTo : Talmud.Person → Talmud.Person)
    (group : Talmud.Person → Prop)
    (about : Nat → Nat → Prop)
    (men rite hands : Nat)
    (places : location Catalog.apollos = Catalog.corinth ∧ location Catalog.paul = Catalog.ephesus)
    (audience : ∀ p, group p → location p = location Catalog.paul)
    (message : pointsTo Catalog.john = Catalog.jesus)
    (sequence : rite < hands)
    (number : about men 12) :
    pointsTo Catalog.john = Catalog.jesus ∧ rite < hands ∧ about men 12 ∧ ¬ group Catalog.apollos := by
  refine ⟨message,sequence,number,?_⟩
  intro h
  have eq := audience _ h
  rw [places.1,places.2] at eq
  exact (by decide : Catalog.corinth ≠ Catalog.ephesus) eq

/-! Act.19.8 Act.19.9 Act.19.10 | tyrannus asia judah gentile | How do the periods of teaching compare?
Three months in the synagogue precede daily argument in the school of Tyrannus. The latter continues two years and the word reaches Jews and Gentiles throughout Asia. Taking a year as twelve months, the second period is eight times the first. The comparison concerns the stated periods of teaching. -/
theorem school (schoolYears : Talmud.Person → Nat)
    (synagogueMonths : Nat)
    (heardIn byGroup : Catalog.Entry → Prop)
    (byPeopleOf : Talmud.Person → Prop)
    (earlier : synagogueMonths = 3)
    (later : schoolYears Catalog.tyrannus = 2)
    (report : heardIn Catalog.asia ∧ byPeopleOf Catalog.judah ∧ byGroup Catalog.gentile) :
    12 * schoolYears Catalog.tyrannus = 8 * synagogueMonths ∧ heardIn Catalog.asia ∧ byPeopleOf Catalog.judah ∧ byGroup Catalog.gentile := by
  exact ⟨by omega,report⟩

/-! Act.19.11 Act.19.12 Act.19.13 Act.19.14 Act.19.15 Act.19.16 | sons-sceva sceva judah jesus paul | Does using the names in Paul’s preaching guarantee the same result?
After extraordinary works through Paul the narrative reports an attempt by travelling Jewish exorcists. Seven sons of Sceva invoke Jesus whom Paul preaches. The reply recognizes Jesus and Paul but challenges those speaking, who flee wounded. Naming a person whom the respondent knows is insufficient for success. -/
theorem names (sonsOf : Catalog.Entry → Talmud.Person)
    (count : Catalog.Entry → Nat)
    (among : Talmud.Person → Talmud.Person → Prop)
    (invokes : Catalog.Entry → Talmud.Person → Prop)
    (knows : Talmud.Person → Prop)
    (succeeds : Catalog.Entry → Prop)
    (family : sonsOf Catalog.«sons-sceva» = Catalog.sceva ∧ count Catalog.«sons-sceva» = 7 ∧ among Catalog.sceva Catalog.judah)
    (attempt : invokes Catalog.«sons-sceva» Catalog.jesus)
    (reply : knows Catalog.jesus ∧ knows Catalog.paul)
    (failure : ¬ succeeds Catalog.«sons-sceva») :
    sonsOf Catalog.«sons-sceva» = Catalog.sceva ∧ count Catalog.«sons-sceva» = 7 ∧ among Catalog.sceva Catalog.judah ∧ knows Catalog.paul ∧ ¬ ∀ g p, invokes g p → knows p → succeeds g := by
  exact ⟨family.1,family.2.1,family.2.2,reply.2,fun h => failure (h _ _ attempt reply.1)⟩

/-! Act.19.17 Act.19.18 Act.19.19 Act.19.20 | ephesus judah gentile jesus | Does the price of the books give the number of owners?
Jews and Gentiles at Ephesus hear of the incident and the name of Jesus is magnified. Believers confess and books are burned as the word grows. The stated fifty thousand pieces of silver are their combined price. Even under equal contributions two different positive numbers of owners fit that valuation. -/
theorem valuation (knownAt among : Catalog.Entry → Prop)
    (peopleOf honoured : Talmud.Person → Prop)
    (total : Nat)
    (report : knownAt Catalog.ephesus ∧ peopleOf Catalog.judah ∧ among Catalog.gentile)
    (name : honoured Catalog.jesus)
    (value : total = 50000) :
    knownAt Catalog.ephesus ∧ peopleOf Catalog.judah ∧ among Catalog.gentile ∧ honoured Catalog.jesus ∧ ∃ m n a b : Nat, m ≠ n ∧ 0 < m ∧ 0 < n ∧ m * a = total ∧ n * b = total := by
  rw [value]
  exact ⟨report.1,report.2.1,report.2.2,name,50,100,1000,500,by decide⟩

/-! Act.19.21 Act.19.22 | paul macedonia achaia jerusalem rome timothy erastus asia | Which part of the itinerary is already under way?
Paul envisages Macedonia and Achaia before Jerusalem and then Rome. Timothy and Erastus are dispatched to Macedonia while Paul remains in Asia for a time. The assistants’ immediate destination matches the first part of his plan. It differs from his present location. -/
theorem plans (sentTo stays : Talmud.Person → Catalog.Entry)
    (planned : Talmud.Person → List Catalog.Entry)
    (future : planned Catalog.paul = [Catalog.macedonia,Catalog.achaia,Catalog.jerusalem,Catalog.rome])
    (now : sentTo Catalog.timothy = Catalog.macedonia ∧ sentTo Catalog.erastus = Catalog.macedonia ∧ stays Catalog.paul = Catalog.asia) :
    (planned Catalog.paul).head? = some (sentTo Catalog.timothy) ∧ sentTo Catalog.timothy = sentTo Catalog.erastus ∧ sentTo Catalog.erastus ≠ stays Catalog.paul := by
  rw [future,now.1,now.2.1,now.2.2]
  exact ⟨rfl,rfl,by decide⟩

/-! Act.19.23 Act.19.24 Act.19.25 Act.19.26 Act.19.27 Act.19.28 | demetrius artemis paul ephesus asia | What two losses does Demetrius predict from the success of Paul’s teaching?
Demetrius makes silver shrines of Diana. He tells the craftsmen that Paul has persuaded many in Ephesus and across Asia that handmade objects are no gods. He fears both loss of standing for the trade and loss of honour for the temple. The craftsmen’s cry names the goddess. The argument concerns risks, without asserting that either loss has occurred. -/
theorem craft (worksFor : Talmud.Person → Catalog.Entry → Prop)
    (persuades : Talmud.Person → Catalog.Entry → Prop)
    (riskToTrade riskToTemple : Prop)
    (work : worksFor Catalog.demetrius Catalog.artemis)
    (reach : persuades Catalog.paul Catalog.ephesus ∧ persuades Catalog.paul Catalog.asia)
    (claim : persuades Catalog.paul Catalog.asia → riskToTrade ∧ riskToTemple) :
    worksFor Catalog.demetrius Catalog.artemis ∧ persuades Catalog.paul Catalog.ephesus ∧ riskToTrade ∧ riskToTemple := by
  exact ⟨work,reach.1,claim reach.2⟩

/-! Act.19.29 Act.19.30 Act.19.31 Act.19.32 | gaius-g1050g macedonia paul aristarchus asia | Does travelling with Paul imply sharing his location during the uproar?
Gaius and Aristarchus of Macedonia are dragged into the theatre. Paul wishes to enter. The disciples prevent him and friends among the rulers of Asia urge caution. Most of the assembly do not know why it meets. The two companions inside and the man kept outside give a counterexample to identical whereabouts. -/
theorem theatre (fromRegion advisedFrom : Talmud.Person → Catalog.Entry → Prop)
    (companion : Talmud.Person → Talmud.Person → Prop)
    (inside : Talmud.Person → Prop)
    (one : fromRegion Catalog.«gaius-g1050g» Catalog.macedonia ∧ companion Catalog.«gaius-g1050g» Catalog.paul ∧ inside Catalog.«gaius-g1050g»)
    (two : fromRegion Catalog.aristarchus Catalog.macedonia ∧ companion Catalog.aristarchus Catalog.paul ∧ inside Catalog.aristarchus)
    (friends : advisedFrom Catalog.paul Catalog.asia ∧ ¬ inside Catalog.paul) :
    fromRegion Catalog.«gaius-g1050g» Catalog.macedonia ∧ fromRegion Catalog.aristarchus Catalog.macedonia ∧ advisedFrom Catalog.paul Catalog.asia ∧ ¬ ∀ p q, companion p q → inside p → inside q := by
  exact ⟨one.1,two.1,friends.1,fun h => friends.2 (h _ _ two.2.1 two.2.2)⟩

/-! Act.19.32 Act.19.33 Act.19.34 Act.19.35 | alexander-g0223i judah ephesus artemis zeus | Does a common chant establish a common understanding of the gathering?
Alexander is pushed forward and signals for silence. Recognizing him as a Jew, the people cry out about Diana of the Ephesians for about two hours. The clerk then appeals to the standing of Ephesus, naming Diana and Jupiter’s offspring. Agreement in the chant is consistent with earlier confusion about the meeting. -/
theorem chant (putForwardBy : Talmud.Person → Talmud.Person → Prop)
    (acclaims invokes : Catalog.Entry → Catalog.Entry → Prop)
    (duration : Nat)
    (about : Nat → Nat → Prop)
    (confusion : Prop)
    (scene : putForwardBy Catalog.«alexander-g0223i» Catalog.judah)
    (shout : acclaims Catalog.ephesus Catalog.artemis ∧ about duration 2)
    (speech : invokes Catalog.ephesus Catalog.zeus)
    (earlier : confusion) :
    putForwardBy Catalog.«alexander-g0223i» Catalog.judah ∧ invokes Catalog.ephesus Catalog.zeus ∧ about duration 2 ∧ ¬ (acclaims Catalog.ephesus Catalog.artemis → ¬ confusion) := by
  grind

/-! Act.19.35 Act.19.36 Act.19.37 Act.19.38 Act.19.39 Act.19.40 | demetrius | How does the clerk separate two kinds of complaint?
The clerk urges calm and rejects the allegations of sacrilege and blasphemy against those brought in. If Demetrius and the craftsmen have a case against someone they may use the courts. Other matters belong to a lawful assembly. The present gathering risks a charge of disorder and is dismissed. Neither branch requires continuing this gathering. -/
theorem assembly (personal other court lawful : Talmud.Person → Prop)
    (dismissed : Prop)
    (division : personal Catalog.demetrius ∨ other Catalog.demetrius)
    (first : ∀ p, personal p → court p)
    (second : ∀ p, other p → lawful p)
    (outcome : dismissed) :
    dismissed ∧ (court Catalog.demetrius ∨ lawful Catalog.demetrius) := by
  grind

end Bible.ActsEphesus
