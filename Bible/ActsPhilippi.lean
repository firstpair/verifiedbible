import Bible.Catalog

namespace Bible.ActsPhilippi

/-! Act.16.1 Act.16.2 Act.16.3 2Ti.1.2 2Ti.1.5 | derbe lystra timothy eunice father-of-timothy judah gentile iconium paul | Where does the name of Timothy’s mother come from?
Acts introduces Timothy in the account of Derbe and Lystra. It calls his believing mother Jewish and his father a Gentile. The letter addressed to Timothy supplies the name Eunice. The father’s directory key identifies a role. It supplies no personal name. Paul’s decision to take Timothy follows testimony at Lystra and Iconium. -/
theorem family (visits commends : Catalog.Entry → Prop)
    (mother father : Talmud.Person → Talmud.Person)
    (ofPeople takes : Talmud.Person → Talmud.Person → Prop)
    (belongs : Talmud.Person → Catalog.Entry → Prop)
    (route : visits Catalog.derbe ∧ visits Catalog.lystra)
    (kin : mother Catalog.timothy = Catalog.eunice ∧ father Catalog.timothy = Catalog.«father-of-timothy»)
    (parents : ofPeople (mother Catalog.timothy) Catalog.judah ∧ belongs (father Catalog.timothy) Catalog.gentile)
    (testimony : commends Catalog.lystra ∧ commends Catalog.iconium)
    (mission : takes Catalog.paul Catalog.timothy) :
    visits Catalog.derbe ∧ visits Catalog.lystra ∧ ofPeople Catalog.eunice Catalog.judah ∧ belongs Catalog.«father-of-timothy» Catalog.gentile ∧ commends Catalog.lystra ∧ commends Catalog.iconium ∧ takes Catalog.paul Catalog.timothy := by
  grind

/-! Act.16.3 Act.16.4 Act.16.5 Act.15.19 Act.15.20 Gal.2.3 | paul timothy judah father-of-timothy gentile jerusalem titus | Is the circumcision of one companion a new universal requirement?
Paul circumcises Timothy because the Jews there know his father is a Gentile. The travellers deliver the decisions made in Jerusalem and the churches grow. Galatians supplies a counterexample to universal compulsion among companions. Titus, a Gentile, was with Paul without being compelled. -/
theorem individual (does : Talmud.Person → Talmud.Person → Prop)
    (knownFather : Talmud.Person → Catalog.Entry → Prop)
    (among : Talmud.Person → Prop)
    (decisionFrom : Catalog.Entry → Prop)
    (choice : does Catalog.paul Catalog.timothy)
    (reason : among Catalog.judah ∧ knownFather Catalog.«father-of-timothy» Catalog.gentile)
    (decree : decisionFrom Catalog.jerusalem)
    (travelsWith compelled : Talmud.Person → Prop)
    (contrast : travelsWith Catalog.titus ∧ ¬ compelled Catalog.titus) :
    among Catalog.judah ∧ knownFather Catalog.«father-of-timothy» Catalog.gentile ∧ decisionFrom Catalog.jerusalem ∧ does Catalog.paul Catalog.timothy ∧ ¬ ∀ p, travelsWith p → compelled p := by
  exact ⟨reason.1,reason.2,decree,choice,fun h => contrast.2 (h _ contrast.1)⟩

/-! Act.16.6 Act.16.7 Act.16.8 | phrygia galatia asia bithynia jesus mysia troas | What is prevented on the two parts of the route to Troas?
After Phrygia and Galatia the prohibition concerns speaking in Asia. By Mysia the attempted movement is into Bithynia and the Spirit of Jesus does not permit it. They pass through Mysia and go down to Troas. A prohibition on speech and a prevented entry are separate constraints. -/
theorem diversion (passed speaks attempts enters : Catalog.Entry → Prop)
    (prevents : Talmud.Person → Catalog.Entry → Prop)
    (first : passed Catalog.phrygia ∧ passed Catalog.galatia)
    (limit : ¬ speaks Catalog.asia)
    (attempt : attempts Catalog.bithynia ∧ prevents Catalog.jesus Catalog.bithynia)
    (rule : ∀ r, prevents Catalog.jesus r → ¬ enters r)
    (next : passed Catalog.mysia ∧ enters Catalog.troas) :
    passed Catalog.phrygia ∧ passed Catalog.galatia ∧ ¬ speaks Catalog.asia ∧ passed Catalog.mysia ∧ enters Catalog.troas ∧ ¬ ∀ p, attempts p → enters p := by
  grind

/-! Act.16.9 Act.16.10 Act.16.11 Act.16.12 | man-macedonia paul macedonia philippi rome neapolis samothrace troas | How is the destination of the night appeal connected to the sea route?
A man of Macedonia asks Paul to cross and help. The party takes this as a call to preach there. They sail from Troas to Samothracia, reach Neapolis the next day and continue to Philippi. Macedonia is the region containing the colony. The directory link to Rome identifies its civic connection, without adding Rome to the route. -/
theorem crossing (asks : Talmud.Person → Talmud.Person → Catalog.Entry)
    (region colonyOf : Catalog.Entry → Catalog.Entry)
    (day : Catalog.Entry → Nat)
    (vision : asks Catalog.«man-macedonia» Catalog.paul = Catalog.macedonia)
    (arrival : region Catalog.philippi = Catalog.macedonia ∧ colonyOf Catalog.philippi = Catalog.rome)
    (days : day Catalog.neapolis = day Catalog.samothrace + 1) :
    let route := [Catalog.troas,Catalog.samothrace,Catalog.neapolis,Catalog.philippi]
  asks Catalog.«man-macedonia» Catalog.paul = region Catalog.philippi ∧ day Catalog.samothrace < day Catalog.neapolis ∧ colonyOf Catalog.philippi ∉ route ∧ route.Nodup := by
  rw [arrival.2]
  exact ⟨vision.trans arrival.1.symm,by omega,by decide,by decide⟩

/-! Act.16.12 Act.16.13 Act.16.14 Act.16.15 | lydia thyatira philippi paul | Which place identifies Lydia’s origin and which the meeting by the river?
On the sabbath outside the gate at Philippi the party sits by a river and speaks to women. Lydia, the seller of purple from Thyatira, attends to Paul’s words. Following the baptism of her household she offers lodging. The river locates the conversation. The verses do not give the river a name or expressly locate the baptism in it. -/
theorem riverside (origin heardAt : Talmud.Person → Catalog.Entry)
    (listensTo : Talmud.Person → Talmud.Person → Prop)
    (householdBaptized offersLodging : Talmud.Person → Prop)
    (places : origin Catalog.lydia = Catalog.thyatira ∧ heardAt Catalog.lydia = Catalog.philippi)
    (hearing : listensTo Catalog.lydia Catalog.paul)
    (home : householdBaptized Catalog.lydia ∧ offersLodging Catalog.lydia) :
    origin Catalog.lydia ≠ heardAt Catalog.lydia ∧ ∃ p, listensTo p Catalog.paul ∧ householdBaptized p ∧ offersLodging p := by
  rw [places.1,places.2]
  exact ⟨by decide,Catalog.lydia,hearing,home⟩

/-! Act.16.16 Act.16.17 Act.16.18 Act.16.19 | girl-philippi paul jesus silas | Whose loss prompts the seizure of Paul and Silas?
A girl follows Paul and his companions for many days. At Paul’s command in the name of Jesus the spirit leaves her that hour. Seeing their hope of gain gone, her masters seize Paul and Silas. The person from whom the spirit departs and the two men seized have three distinct keys. -/
theorem gain (follows invokes : Talmud.Person → Talmud.Person → Prop)
    (freed seized : Talmud.Person → Prop)
    (days : follows Catalog.«girl-philippi» Catalog.paul)
    (command : invokes Catalog.paul Catalog.jesus)
    (result : freed Catalog.«girl-philippi»)
    (arrest : seized Catalog.paul ∧ seized Catalog.silas) :
    follows Catalog.«girl-philippi» Catalog.paul ∧ invokes Catalog.paul Catalog.jesus ∧ freed Catalog.«girl-philippi» ∧ seized Catalog.paul ∧ seized Catalog.silas ∧ [Catalog.«girl-philippi»,Catalog.paul,Catalog.silas].Nodup := by
  exact ⟨days,command,result,arrest.1,arrest.2,by decide⟩

/-! Act.16.19 Act.16.20 Act.16.21 Act.16.22 Act.16.23 Act.16.24 Act.16.37 Act.16.38 | paul judah gaoler-philippi silas romans rome | Can the charge of being Jews exclude the claim of Roman citizenship?
The masters call the men Jews and appeal to Roman practice. After the beating and confinement in the inner prison, Paul states that they are Romans. The directory distinguishes the people from the city of Rome. The passage supplies a case in which being called a Jew and claiming Roman citizenship coexist. -/
theorem identities (identifiedWith confines : Talmud.Person → Talmud.Person → Prop)
    (claims : Talmud.Person → Catalog.Entry → Prop)
    (city : Catalog.Entry → Catalog.Entry)
    (charge : identifiedWith Catalog.paul Catalog.judah)
    (guard : confines Catalog.«gaoler-philippi» Catalog.paul ∧ confines Catalog.«gaoler-philippi» Catalog.silas)
    (status : claims Catalog.paul Catalog.romans ∧ city Catalog.romans = Catalog.rome) :
    confines Catalog.«gaoler-philippi» Catalog.paul ∧ confines Catalog.«gaoler-philippi» Catalog.silas ∧ city Catalog.romans = Catalog.rome ∧ ¬ ∀ p, identifiedWith p Catalog.judah → ¬ claims p Catalog.romans := by
  grind

/-! Act.16.25 Act.16.26 Act.16.27 Act.16.28 Act.16.29 | paul silas gaoler-philippi | Which step in the gaoler’s inference does Paul dispute?
Paul and Silas are heard praying at midnight. After the earthquake the doors open and the bonds come loose. The gaoler supposes the prisoners have fled. Paul calls out that all are present. Even for the prisoners who had been singing, open doors and loosened bonds are consistent with remaining inside. -/
theorem doors (prays present loose : Talmud.Person → Prop)
    (thinksGone : Talmud.Person → Prop)
    (doors : Prop)
    (midnight : prays Catalog.paul ∧ prays Catalog.silas)
    (quake : doors ∧ ∀ p, prays p → loose p)
    (belief : thinksGone Catalog.«gaoler-philippi»)
    (reply : ∀ p, prays p → present p) :
    thinksGone Catalog.«gaoler-philippi» ∧ present Catalog.silas ∧ ¬ ∀ p, doors → loose p → ¬ present p := by
  exact ⟨belief,reply _ midnight.2,fun h => h Catalog.paul quake.1 (quake.2 _ midnight.1) (reply _ midnight.1)⟩

/-! Act.16.29 Act.16.30 Act.16.31 Act.16.32 | gaoler-philippi paul silas jesus | To whom do the two speakers address the word after the question?
The gaoler falls before Paul and Silas and asks what he must do to be saved. The reply names belief in the Lord Jesus and mentions his house. The next verse explicitly extends the preaching to everyone there. The scope of the preaching follows independently of how each hearer responds. -/
theorem household (asks believesIn : Talmud.Person → Talmud.Person → Prop)
    (ofHouse : Talmud.Person → Talmud.Person → Prop)
    (hears saved : Talmud.Person → Prop)
    (question : asks Catalog.«gaoler-philippi» Catalog.paul ∧ asks Catalog.«gaoler-philippi» Catalog.silas)
    (reply : believesIn Catalog.«gaoler-philippi» Catalog.jesus → saved Catalog.«gaoler-philippi»)
    (audience : hears Catalog.«gaoler-philippi» ∧ ∀ p, ofHouse Catalog.«gaoler-philippi» p → hears p) :
    asks Catalog.«gaoler-philippi» Catalog.paul ∧ asks Catalog.«gaoler-philippi» Catalog.silas ∧ (believesIn Catalog.«gaoler-philippi» Catalog.jesus → saved Catalog.«gaoler-philippi») ∧ ¬ ∃ p, ofHouse Catalog.«gaoler-philippi» p ∧ ¬ hears p := by
  grind

/-! Act.16.30 Act.16.31 Act.16.32 Act.16.33 Act.16.34 Act.16.14 Act.16.15 | gaoler-philippi paul silas lydia | Why does the account require two directions of care in the same hour?
The gaoler washes the prisoners’ stripes. He and his household then receive baptism. He brings the speakers home and sets the table. Lydia too had offered hospitality after her household’s baptism. Both households combine baptism and hospitality. The washing of wounds has its own agent and recipients. -/
theorem washing (washes : Talmud.Person → Talmud.Person → Prop)
    (householdBaptized hosts : Talmud.Person → Prop)
    (wounds : washes Catalog.«gaoler-philippi» Catalog.paul ∧ washes Catalog.«gaoler-philippi» Catalog.silas)
    (night : householdBaptized Catalog.«gaoler-philippi» ∧ hosts Catalog.«gaoler-philippi»)
    (earlier : householdBaptized Catalog.lydia ∧ hosts Catalog.lydia) :
    washes Catalog.«gaoler-philippi» Catalog.paul ∧ washes Catalog.«gaoler-philippi» Catalog.silas ∧ ∃ a b, a ≠ b ∧ (householdBaptized a ∧ hosts a) ∧ (householdBaptized b ∧ hosts b) := by
  exact ⟨wounds.1,wounds.2,Catalog.«gaoler-philippi»,Catalog.lydia,by decide,night,earlier⟩

/-! Act.16.35 Act.16.36 Act.16.37 Act.16.38 Act.16.39 Act.16.40 | gaoler-philippi paul romans rome lydia | Is the first instruction to leave the same as the departure that occurs?
The gaoler relays the order to go in peace. Paul objects to a private dismissal after public beating of uncondemned Roman citizens. The magistrates come in person. On leaving prison the men visit Lydia’s house and encourage the brethren before leaving the city. The end of detention thus precedes the end of the visit to Philippi. -/
theorem departure (relays : Talmud.Person → Talmud.Person → Prop)
    (claims : Talmud.Person → Catalog.Entry)
    (city : Catalog.Entry → Catalog.Entry)
    (release visit leaveCity : Talmud.Person → Nat)
    (message : relays Catalog.«gaoler-philippi» Catalog.paul)
    (citizenship : claims Catalog.paul = Catalog.romans ∧ city Catalog.romans = Catalog.rome)
    (events : release Catalog.paul < visit Catalog.lydia ∧ visit Catalog.lydia < leaveCity Catalog.paul) :
    relays Catalog.«gaoler-philippi» Catalog.paul ∧ city (claims Catalog.paul) = Catalog.rome ∧ release Catalog.paul < leaveCity Catalog.paul := by
  rw [citizenship.1]
  exact ⟨message,citizenship.2,by omega⟩

end Bible.ActsPhilippi
