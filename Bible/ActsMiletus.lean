import Bible.Catalog

namespace Bible.ActsMiletus

/-! Act.20.1 Act.20.2 Act.20.3 | paul macedonia greece syria judah | What changes between the intended sailing and the resolution in Greece?
After the tumult Paul leaves for Macedonia, exhorts the brethren and reaches Greece. At the end of three months he is about to sail to Syria. A plot among the Jews prompts a resolution to go back through Macedonia. Macedonia recurs as a region in the revised plan. The intended Syrian sailing is not recorded here as completed. -/
theorem returnDecision (went plansVia intendsSea : Talmud.Person → Catalog.Entry → Prop)
    (months : Catalog.Entry → Nat)
    (plotAmong : Talmud.Person → Prop)
    (outward : went Catalog.paul Catalog.macedonia ∧ went Catalog.paul Catalog.greece)
    (duration : months Catalog.greece = 3)
    (before : intendsSea Catalog.paul Catalog.syria)
    (cause : plotAmong Catalog.judah)
    (afterward : plansVia Catalog.paul Catalog.macedonia) :
    went Catalog.paul Catalog.greece ∧ months Catalog.greece = 3 ∧ plotAmong Catalog.judah ∧ intendsSea Catalog.paul Catalog.syria ∧ ∃ r, r ≠ Catalog.syria ∧ went Catalog.paul r ∧ plansVia Catalog.paul r := by
  exact ⟨outward.2,duration,cause,before,Catalog.macedonia,by decide,outward.1,afterward⟩

def ahead := [Catalog.sopater,Catalog.aristarchus,Catalog.secundus,Catalog.«gaius-g1050h»,Catalog.timothy,Catalog.tychicus,Catalog.trophimus]

/-! Act.20.4 Act.20.5 Act.20.6 | sopater pyrrhus berea aristarchus thessalonica secundus gaius-g1050h derbe tychicus asia trophimus troas timothy | Which names in the advance party count as travellers?
Sopater of Berea is identified by his father Pyrrhus. Aristarchus and Secundus are Thessalonians, Gaius is of Derbe, and Tychicus and Trophimus are of Asia. With Timothy these are seven people going ahead to Troas. Counting the father would add an eighth name but no eighth traveller to this list. -/
theorem advance (father : Talmud.Person → Talmud.Person)
    (fromRegion waits : Talmud.Person → Catalog.Entry)
    (kin : father Catalog.sopater = Catalog.pyrrhus)
    (one : fromRegion Catalog.sopater = Catalog.berea)
    (pair : fromRegion Catalog.aristarchus = Catalog.thessalonica ∧ fromRegion Catalog.secundus = Catalog.thessalonica)
    (another : fromRegion Catalog.«gaius-g1050h» = Catalog.derbe)
    (last : fromRegion Catalog.tychicus = Catalog.asia ∧ fromRegion Catalog.trophimus = Catalog.asia)
    (meeting : ∀ p ∈ ahead, waits p = Catalog.troas) :
    ahead.Nodup ∧ ahead.length = 7 ∧ father Catalog.sopater ∉ ahead ∧ fromRegion Catalog.sopater = Catalog.berea ∧ fromRegion Catalog.aristarchus = fromRegion Catalog.secundus ∧ fromRegion Catalog.«gaius-g1050h» = Catalog.derbe ∧ fromRegion Catalog.tychicus = fromRegion Catalog.trophimus ∧ waits Catalog.timothy = Catalog.troas := by
  rw [kin]
  exact ⟨by decide,rfl,by decide,one,pair.1.trans pair.2.symm,another,last.1.trans last.2.symm,meeting _ (by decide)⟩

/-! Act.20.5 Act.20.6 Act.20.7 | philippi troas paul | How does the stay in Troas compare to the voyage from Philippi?
The party sails after the days of unleavened bread and takes five days to reach Troas. The stay is seven days, including the gathering before Paul’s intended departure. On the stated counts the stay exceeds the sailing time by two days. The calculation requires no conversion to a modern calendar. -/
theorem stay (daysTo : Catalog.Entry → Catalog.Entry → Nat)
    (daysAt : Catalog.Entry → Nat)
    (plansToLeave : Talmud.Person → Catalog.Entry → Prop)
    (voyage : daysTo Catalog.philippi Catalog.troas = 5)
    (stay : daysAt Catalog.troas = 7)
    (plan : plansToLeave Catalog.paul Catalog.troas) :
    plansToLeave Catalog.paul Catalog.troas ∧ daysAt Catalog.troas = daysTo Catalog.philippi Catalog.troas + 2 := by
  exact ⟨plan,by omega⟩

/-! Act.20.7 Act.20.8 Act.20.9 Act.20.10 Act.20.11 Act.20.12 | eutychus paul | Which observations fall on opposite sides of Paul’s descent?
The gathering continues to midnight in a lighted upper room. Eutychus falls from the third loft and is taken up dead. Paul descends, embraces him and speaks of life. After the breaking of bread and conversation until daybreak the youth is brought alive. The reports are separated in time and need no simultaneous assignment of contrary predicates. -/
theorem fall (takenUp broughtAlive : Talmud.Person → Nat)
    (descends speaksUntil : Talmud.Person → Nat)
    (first : takenUp Catalog.eutychus < descends Catalog.paul)
    (afterward : descends Catalog.paul < speaksUntil Catalog.paul ∧ speaksUntil Catalog.paul ≤ broughtAlive Catalog.eutychus) :
    takenUp Catalog.eutychus < broughtAlive Catalog.eutychus ∧ descends Catalog.paul < broughtAlive Catalog.eutychus := by
  omega

/-! Act.20.13 Act.20.14 Act.20.15 | assos paul mitylene | Where does Paul join the ship and what is the next common stop?
The party embarks for Assos. Paul chooses the land route and is taken aboard at Assos as arranged. The ship then reaches Mitylene. Taking him aboard is the boundary between the separate approaches and the shared onward voyage. It is distinct from Mitylene. -/
theorem transfer (byLand boards next : Talmud.Person → Catalog.Entry)
    (ship : Catalog.Entry)
    (order : ship = Catalog.assos ∧ byLand Catalog.paul = Catalog.assos)
    (pickup : boards Catalog.paul = ship)
    (onward : next Catalog.paul = Catalog.mitylene) :
    byLand Catalog.paul = boards Catalog.paul ∧ boards Catalog.paul ≠ next Catalog.paul := by
  rw [pickup,onward,order.1,order.2]
  exact ⟨rfl,by decide⟩

def shortRoute := [Catalog.mitylene,Catalog.chios,Catalog.samos,Catalog.miletus]

def longerRoute := [Catalog.mitylene,Catalog.chios,Catalog.samos,Catalog.trogyllium,Catalog.miletus]

/-! Act.20.14 Act.20.15 Act.20.16 | paul mitylene chios samos miletus trogyllium | Does the extra name between Samos and Miletus change the sequence of common landmarks?
After Mitylene the route takes the travellers opposite Chios, then to Samos and Miletus. Russian and Greek add Trogyllium after Samos. Removing just that point gives the English, Latin and Italian sequence. Chios marks a position opposite the island. Inclusion as a landmark makes no claim of landing. -/
theorem additionalStop (party : Talmud.Person → Prop)
    (present : party Catalog.paul) :
    party Catalog.paul ∧ shortRoute = [Catalog.mitylene,Catalog.chios,Catalog.samos,Catalog.miletus] ∧ longerRoute.erase Catalog.trogyllium = shortRoute ∧ longerRoute.length = shortRoute.length + 1 ∧ longerRoute.Nodup := by
  exact ⟨present,rfl,by decide,rfl,by decide⟩

/-! Act.20.16 Act.20.17 Act.20.18 | paul ephesus asia jerusalem miletus elders-ephesus | How can Paul pass Ephesus yet speak to its elders?
Paul wishes to avoid delay in Asia and reach Jerusalem for Pentecost if possible. From Miletus he sends to Ephesus for the elders. They come to him. The city to which a message is sent and the place where the elders hear him are distinct. -/
theorem elders (bypasses hopesFor sendsFrom : Talmud.Person → Catalog.Entry → Prop)
    (home meetsAt : Catalog.Entry → Catalog.Entry)
    (avoidDelayIn : Catalog.Entry → Prop)
    (constraint : bypasses Catalog.paul Catalog.ephesus ∧ avoidDelayIn Catalog.asia ∧ hopesFor Catalog.paul Catalog.jerusalem)
    (invitation : sendsFrom Catalog.paul Catalog.miletus ∧ home Catalog.«elders-ephesus» = Catalog.ephesus)
    (response : meetsAt Catalog.«elders-ephesus» = Catalog.miletus) :
    avoidDelayIn Catalog.asia ∧ hopesFor Catalog.paul Catalog.jerusalem ∧ bypasses Catalog.paul (home Catalog.«elders-ephesus») ∧ sendsFrom Catalog.paul (meetsAt Catalog.«elders-ephesus») ∧ home Catalog.«elders-ephesus» ≠ meetsAt Catalog.«elders-ephesus» := by
  rw [invitation.2,response]
  exact ⟨constraint.2.1,constraint.2.2,constraint.1,invitation.1,by decide⟩

/-! Act.20.18 Act.20.19 Act.20.20 Act.20.21 | asia judah gentile jesus | Which contrasts structure the account of teaching in Asia?
Paul recalls service with tears and trials from plots among the Jews. He describes public teaching and teaching from house to house, testifying to Jews and Gentiles about repentance and faith in Jesus. Two settings and two audiences are affirmed. The passage need not be read as a count of four separate events. -/
theorem twoAudiences (inRegion addressGroup : Catalog.Entry → Prop)
    (addressPeopleOf faithIn : Talmud.Person → Prop)
    (inPublic inHomes : Prop)
    (area : inRegion Catalog.asia)
    (places : inPublic ∧ inHomes)
    (listeners : addressPeopleOf Catalog.judah ∧ addressGroup Catalog.gentile)
    (message : faithIn Catalog.jesus) :
    inRegion Catalog.asia ∧ faithIn Catalog.jesus ∧ ¬ (inPublic → ¬ inHomes) ∧ ¬ (addressPeopleOf Catalog.judah → ¬ addressGroup Catalog.gentile) := by
  grind

/-! Act.20.22 Act.20.23 Act.20.24 | jerusalem jesus | Can an expected danger coexist with ignorance of the details?
Paul is bound for Jerusalem without knowing all that will befall him. He does report repeated warnings of bonds and afflictions. He values finishing the ministry received from Jesus. If knowing every event would settle the details, the warning alone cannot count as complete knowledge. -/
theorem partialKnowledge (warned knowsDetails : Catalog.Entry → Prop)
    (ministryFrom : Talmud.Person → Prop)
    (destination : warned Catalog.jerusalem ∧ ¬ knowsDetails Catalog.jerusalem)
    (source : ministryFrom Catalog.jesus) :
    ministryFrom Catalog.jesus ∧ ¬ ∀ c, warned c → knowsDetails c := by
  grind

/-! Act.20.25 Act.20.26 Act.20.27 Act.20.28 | elders-ephesus | Does the speaker’s account of his own conduct exhaust the duty of the elders?
After predicting separation Paul appeals to his declaration of the whole counsel of God. He then charges the elders to attend both to themselves and to the whole flock. Meeting just one of these duties cannot satisfy that two-part charge. -/
theorem charge (wholeCounsel : Prop)
    (self flock fulfilled : Catalog.Entry → Prop)
    (witness : wholeCounsel)
    (charge : fulfilled Catalog.«elders-ephesus» → self Catalog.«elders-ephesus» ∧ flock Catalog.«elders-ephesus») :
    wholeCounsel ∧ (¬ self Catalog.«elders-ephesus» ∨ ¬ flock Catalog.«elders-ephesus» → ¬ fulfilled Catalog.«elders-ephesus») := by
  grind

/-! Act.20.29 Act.20.30 Act.20.31 Act.20.32 |  | Why would a watch against outsiders alone miss one warning?
Paul expects wolves to enter after his departure and also men from among the hearers to draw disciples away. He recalls three years of warning by night and day and commends them to the word of grace. A policy that recognizes a threat only if it comes from outside fails on the second source. -/
theorem watch (insider threatens : Nat → Prop)
    (years : Nat)
    (duration : years = 3)
    (external : ∃ p, ¬ insider p ∧ threatens p)
    (internalRisk : ∃ p, insider p ∧ threatens p) :
    years = 3 ∧ ¬ (∀ p, threatens p → ¬ insider p) ∧ ¬ (∀ p, threatens p → insider p) := by
  grind

/-! Act.20.33 Act.20.34 Act.20.35 | paul jesus | What does the use of Paul’s own hands illustrate?
He disclaims coveting silver, gold and apparel. His work supplies needs of companions as well as his own. He calls for support of the weak and ascribes to Jesus the preference for giving over receiving. Supplying both kinds of needs excludes a rule limiting the work to personal provision. -/
theorem hands (suppliedSelf suppliedOthers : Talmud.Person → Prop)
    (attributesTo : Talmud.Person → Talmud.Person → Prop)
    (labour : suppliedSelf Catalog.paul ∧ suppliedOthers Catalog.paul)
    (saying : attributesTo Catalog.paul Catalog.jesus) :
    attributesTo Catalog.paul Catalog.jesus ∧ ¬ ∀ p, suppliedSelf p → ¬ suppliedOthers p := by
  grind

/-! Act.20.25 Act.20.36 Act.20.37 Act.20.38 | elders-ephesus paul | Where does the farewell place the elders in relation to the ship?
The elders join Paul in prayer, weep and embrace him, especially grieved by the prospect of seeing him no more. They escort him to the ship. An escort to the ship alone supplies no inference that the elders embarked. Both a farewell and an escort are consistent with their staying ashore. -/
theorem farewell (praysWith escorts grievesOver : Catalog.Entry → Talmud.Person → Prop)
    (joins : Catalog.Entry → Prop)
    (prayer : praysWith Catalog.«elders-ephesus» Catalog.paul)
    (grief : grievesOver Catalog.«elders-ephesus» Catalog.paul)
    (walk : escorts Catalog.«elders-ephesus» Catalog.paul)
    (shore : ¬ joins Catalog.«elders-ephesus») :
    praysWith Catalog.«elders-ephesus» Catalog.paul ∧ grievesOver Catalog.«elders-ephesus» Catalog.paul ∧ ¬ ∀ g, escorts g Catalog.paul → joins g := by
  grind

end Bible.ActsMiletus
