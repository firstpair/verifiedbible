import Bible.Catalog

namespace Bible.ActsCorinth

/-! Act.18.1 Act.18.2 Act.18.3 | paul athens aquila italy priscilla pontus claudius judah rome corinth | How do the paths of Paul and the couple converge in Corinth?
Paul comes from Athens. Aquila was born in Pontus and came from Italy with Priscilla after Claudius ordered the Jews to leave Rome. They share Paul’s trade of tentmaking. Birthplace, recent origin, city under the order and place of work therefore occupy distinct fields. -/
theorem tentmakers (born cameFrom worksAt : Talmud.Person → Catalog.Entry)
    (trade : Talmud.Person → String)
    (expels : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (travel : cameFrom Catalog.paul = Catalog.athens ∧ cameFrom Catalog.aquila = Catalog.italy ∧ cameFrom Catalog.priscilla = Catalog.italy)
    (origin : born Catalog.aquila = Catalog.pontus)
    (decree : expels Catalog.claudius Catalog.judah Catalog.rome)
    (work : worksAt Catalog.paul = Catalog.corinth ∧ worksAt Catalog.aquila = worksAt Catalog.paul ∧ trade Catalog.paul = trade Catalog.aquila) :
    expels Catalog.claudius Catalog.judah Catalog.rome ∧ cameFrom Catalog.priscilla = cameFrom Catalog.aquila ∧ cameFrom Catalog.paul ≠ cameFrom Catalog.aquila ∧ [born Catalog.aquila,cameFrom Catalog.aquila,Catalog.rome,worksAt Catalog.aquila].Nodup ∧ trade Catalog.paul = trade Catalog.aquila := by
  rw [travel.1,travel.2.1,travel.2.2,origin,work.2.1,work.1]
  exact ⟨decree,rfl,by decide,by decide,work.2.2⟩

/-! Act.18.4 Act.18.5 Act.18.6 | paul judah greeks-nt silas macedonia timothy jesus gentile | Does the later opposition mean Paul only ever addressed Gentiles in Corinth?
Paul reasons each sabbath in the synagogue with Jews and Greeks in the name of Jesus. Silas and Timothy come from Macedonia. Paul testifies that Jesus is the Christ. Opposition leads to his announcement that he will go to the Gentiles. That announcement has a time and does not erase the earlier mixed audience. -/
theorem synagogue (heardByPeopleOf testifies : Talmud.Person → Talmud.Person → Prop)
    (heardBy turnsTo : Talmud.Person → Catalog.Entry → Prop)
    (comesFrom : Talmud.Person → Catalog.Entry)
    (audience : heardByPeopleOf Catalog.paul Catalog.judah ∧ heardBy Catalog.paul Catalog.«greeks-nt»)
    (party : comesFrom Catalog.silas = Catalog.macedonia ∧ comesFrom Catalog.timothy = Catalog.macedonia)
    (word : testifies Catalog.paul Catalog.jesus)
    (change : turnsTo Catalog.paul Catalog.gentile) :
    comesFrom Catalog.silas = comesFrom Catalog.timothy ∧ heardBy Catalog.paul Catalog.«greeks-nt» ∧ testifies Catalog.paul Catalog.jesus ∧ ¬ ∀ p, turnsTo p Catalog.gentile → ¬ heardByPeopleOf p Catalog.judah := by
  grind

/-! Act.18.7 Act.18.8 Act.18.9 Act.18.10 Act.18.11 1Co.1.14 | justus corinth crispus paul | Which Corinthian is identified by the house and which by baptism?
Titus Justus has a house adjoining the synagogue. Crispus is its ruler, who believes with his household. Paul names Crispus among those he baptized in First Corinthians. The night vision encourages Paul to speak and he remains a year and six months. The host and the named recipient of baptism have different keys. -/
theorem neighbours (neighbour ruler : Talmud.Person → Catalog.Entry → Prop)
    (baptizedBy : Talmud.Person → Talmud.Person → Prop)
    (years months : Nat)
    (house : neighbour Catalog.justus Catalog.corinth)
    (office : ruler Catalog.crispus Catalog.corinth)
    (letter : baptizedBy Catalog.crispus Catalog.paul)
    (duration : years = 1 ∧ months = 6) :
    neighbour Catalog.justus Catalog.corinth ∧ ruler Catalog.crispus Catalog.corinth ∧ baptizedBy Catalog.crispus Catalog.paul ∧ Catalog.justus ≠ Catalog.crispus ∧ years * 12 + months = 18 := by
  exact ⟨house,office,letter,by decide,by omega⟩

/-! Act.18.12 Act.18.13 Act.18.14 Act.18.15 Act.18.16 Act.18.17 | gallio achaia paul judah sosthenes | Is Gallio’s dismissal a judgement on the law under dispute?
The Jews bring Paul before Gallio in Achaia. He distinguishes a wrong or serious offence from disputes over words, names and their law and declines the latter. He drives them away and takes no notice of the beating of Sosthenes. His rule of refusal gives a decision about hearing this dispute without adjudicating the contested teaching. -/
theorem dismissed (governs : Talmud.Person → Catalog.Entry → Prop)
    (broughtByPeopleOf ignores : Talmud.Person → Talmud.Person → Prop)
    (namesOnly judges : Talmud.Person → Prop)
    (whereAt : governs Catalog.gallio Catalog.achaia)
    (charge : broughtByPeopleOf Catalog.paul Catalog.judah)
    (classification : namesOnly Catalog.paul)
    (reply : ∀ p, namesOnly p → ¬ judges p)
    (endEvent : ignores Catalog.gallio Catalog.sosthenes) :
    governs Catalog.gallio Catalog.achaia ∧ broughtByPeopleOf Catalog.paul Catalog.judah ∧ ¬ judges Catalog.paul ∧ ignores Catalog.gallio Catalog.sosthenes := by
  exact ⟨whereAt,charge,reply _ classification,endEvent⟩

/-! Act.18.18 Act.18.19 Act.18.20 Act.18.21 Act.18.22 | paul syria cenchreae priscilla ephesus aquila judah caesarea jerusalem antioch | How does the intermediate stop divide the company sailing toward Syria?
Paul sails with Priscilla and Aquila. Cenchrae is named with the vow and the shaving. The pair stay at Ephesus while Paul speaks with Jews there, declines a longer stay and promises a return if God wills. The English itinerary then names Caesarea, Jerusalem and Antioch. The destination of the sailing and the city at which the pair stay are different entries. -/
theorem ports (sailsTo staysAt : Talmud.Person → Catalog.Entry)
    (placeOfVow : Catalog.Entry)
    (speaksWithPeopleOf : Talmud.Person → Talmud.Person → Prop)
    (voyage : sailsTo Catalog.paul = Catalog.syria ∧ placeOfVow = Catalog.cenchreae)
    (pair : staysAt Catalog.priscilla = Catalog.ephesus ∧ staysAt Catalog.aquila = Catalog.ephesus)
    (talk : speaksWithPeopleOf Catalog.paul Catalog.judah) :
    let after := [Catalog.caesarea,Catalog.jerusalem,Catalog.antioch]
  sailsTo Catalog.paul ≠ staysAt Catalog.priscilla ∧ staysAt Catalog.aquila = staysAt Catalog.priscilla ∧ speaksWithPeopleOf Catalog.paul Catalog.judah ∧ (placeOfVow :: staysAt Catalog.aquila :: after).Nodup := by
  rw [voyage.1,voyage.2,pair.1,pair.2]
  exact ⟨by decide,rfl,talk,by decide⟩

/-! Act.18.22 Act.18.23 Act.18.24 Act.18.25 | paul galatia phrygia apollos judah alexandria ephesus jesus john | What is known about Apollo before he meets the couple at Ephesus?
After Antioch Paul travels through Galatia and Phrygia. Apollo, a Jew born at Alexandria, arrives at Ephesus. He knows the scriptures and teaches about Jesus while knowing only John’s baptism. The two statements about his knowledge have different objects. -/
theorem twoRoutes (passes : Talmud.Person → Catalog.Entry → Prop)
    (born arrives : Talmud.Person → Catalog.Entry)
    (among teachesAbout onlyBaptismOf : Talmud.Person → Talmud.Person → Prop)
    (trip : passes Catalog.paul Catalog.galatia ∧ passes Catalog.paul Catalog.phrygia)
    (identity : among Catalog.apollos Catalog.judah ∧ born Catalog.apollos = Catalog.alexandria ∧ arrives Catalog.apollos = Catalog.ephesus)
    (instruction : teachesAbout Catalog.apollos Catalog.jesus ∧ onlyBaptismOf Catalog.apollos Catalog.john) :
    passes Catalog.paul Catalog.galatia ∧ passes Catalog.paul Catalog.phrygia ∧ ∃ p, among p Catalog.judah ∧ born p = Catalog.alexandria ∧ arrives p = Catalog.ephesus ∧ teachesAbout p Catalog.jesus ∧ onlyBaptismOf p Catalog.john := by
  exact ⟨trip.1,trip.2,Catalog.apollos,identity.1,identity.2.1,identity.2.2,instruction⟩

/-! Act.18.26 Act.18.27 Act.18.28 | priscilla apollos aquila achaia judah jesus | Does public instruction rule out receiving a fuller explanation in private?
Priscilla and Aquila hear Apollo speaking boldly, take him aside and explain the way more fully. A letter accompanies his move to Achaia, where he assists believers and argues from scripture before the Jews that Jesus is the Christ. The recipient of the couple’s instruction is himself a public teacher. -/
theorem furtherTeaching (explainsTo teachesAmong showsChrist : Talmud.Person → Talmud.Person → Prop)
    (helpsIn : Talmud.Person → Catalog.Entry → Prop)
    (pair : explainsTo Catalog.priscilla Catalog.apollos ∧ explainsTo Catalog.aquila Catalog.apollos)
    (work : helpsIn Catalog.apollos Catalog.achaia ∧ teachesAmong Catalog.apollos Catalog.judah ∧ showsChrist Catalog.apollos Catalog.jesus) :
    ∃ p, explainsTo Catalog.priscilla p ∧ explainsTo Catalog.aquila p ∧ helpsIn p Catalog.achaia ∧ teachesAmong p Catalog.judah ∧ showsChrist p Catalog.jesus := by
  exact ⟨Catalog.apollos,pair.1,pair.2,work⟩

end Bible.ActsCorinth
