import Bible.Catalog
import Bible.HebrewsHope
import Bible.HebrewsWitnesses

namespace Bible.HebrewsFaith

/-! Heb.11.5 Heb.11.6 Gen.5.24 | enoch | What does the testimony about Enoch imply when joined to the next verse?
Hebrews says Enoch pleased God before being taken. With pleasing God impossible without faith, his case gives more than absence from view. Classical reasoning supplies faith from the impossibility of its absence. The reference in Genesis is to the man who walked with God. -/
theorem taken (pleased faith translated found : Talmud.Person → Prop)
    (testimony : pleased Catalog.enoch)
    (necessary : ∀ p, ¬faith p → ¬pleased p)
    (taken : translated Catalog.enoch)
    (absence : ∀ p, translated p → ¬found p) : faith Catalog.enoch ∧ ¬found Catalog.enoch := by
  obtain ⟨nn,f⟩ := HebrewsHope.enoch _ _ _ _ testimony (necessary _) taken (absence _)
  exact ⟨Classical.byContradiction nn,f⟩

/-! Heb.11.8 Heb.11.9 Heb.11.10 Heb.11.11 Heb.11.12 Gen.12.1 Gen.12.2 Gen.12.3 Gen.12.4 Gen.21.1 Gen.21.2 Gen.21.3 | abraham isaac israel sarah | Does the list of coheirs require Abraham to have known his destination when he set out?
The writer describes obedience without knowing the destination and names Isaac and Jacob as coheirs. The following account says Sara judged the promiser faithful. These features coexist with the original lack of knowledge. Jacob has the shared identity Israel. -/
theorem coheirs (obeys knows trusts : Talmud.Person → Prop)
    (coheir : Talmud.Person → Talmud.Person → Prop)
    (departure : obeys Catalog.abraham ∧ ¬knows Catalog.abraham)
    (heirs : ∀ p ∈ [Catalog.isaac,Catalog.israel], coheir p Catalog.abraham)
    (faith : trusts Catalog.sarah) :
    (¬∀ p, obeys p → knows p) ∧ coheir Catalog.isaac Catalog.abraham ∧ coheir Catalog.israel Catalog.abraham ∧ trusts Catalog.sarah := by
  exact ⟨HebrewsWitnesses.journey obeys knows departure.1 departure.2,heirs _ (by decide),heirs _ (by decide),faith⟩

/-! Heb.11.17 Heb.11.18 Heb.11.19 Gen.21.12 Gen.22.9 Gen.22.10 Gen.22.11 Gen.22.12 Gen.22.13 | abraham isaac | How does the writer reconcile Abraham’s test with the promise through Isaac?
The account joins the promise, the offering and Abraham’s reasoning that God could raise the dead. Under the premise that an irreversible loss rules out restoration, the stated possibility rules out an irreversible loss. This does not require a premise that Isaac died. -/
theorem promisedLine (offered promiseVia : Talmud.Person → Talmud.Person → Prop)
    (trial : offered Catalog.abraham Catalog.isaac)
    (lineage : promiseVia Catalog.abraham Catalog.isaac)
    (canRaise irreversible : Talmud.Person → Prop)
    (reason : canRaise Catalog.isaac)
    (finality : irreversible Catalog.isaac → ¬canRaise Catalog.isaac) :
    ∃ p, offered Catalog.abraham p ∧ promiseVia Catalog.abraham p ∧ ¬irreversible p := by
  exact ⟨Catalog.isaac,trial,lineage,HebrewsWitnesses.trial _ _ reason finality⟩

/-! Heb.11.20 Heb.11.21 Heb.11.22 Gen.48.8 Gen.48.9 Gen.48.10 Gen.48.11 Gen.48.12 Gen.48.13 Gen.48.14 Gen.48.15 Gen.48.16 Gen.48.17 Gen.48.18 Gen.48.19 Gen.48.20 Gen.50.23 Gen.50.24 Gen.50.25 | ephraim joseph manasseh israel | Whose sons receive the blessing, and who gives the instruction about bones?
Jacob blesses the sons of Joseph. Joseph later speaks about the exodus and gives instructions concerning his bones. The Genesis account names two sons. Applying the rule to both sons and keeping their father as the speaker distinguishes the generations. -/
theorem grandsons (sonOf blesses : Talmud.Person → Talmud.Person → Prop)
    (family : sonOf Catalog.ephraim Catalog.joseph ∧ sonOf Catalog.manasseh Catalog.joseph)
    (each : ∀ p, sonOf p Catalog.joseph → blesses Catalog.israel p)
    (mentionsDeparture ordersBones : Talmud.Person → Prop)
    (lastWords : mentionsDeparture Catalog.joseph ∧ ordersBones Catalog.joseph) :
    (∃ a b, a ≠ b ∧ blesses Catalog.israel a ∧ blesses Catalog.israel b) ∧ mentionsDeparture Catalog.joseph ∧ ordersBones Catalog.joseph := by
  exact ⟨⟨Catalog.ephraim,Catalog.manasseh,by decide,each _ family.1,each _ family.2⟩,lastWords⟩

/-! Heb.11.23 Heb.11.24 Heb.11.25 Heb.11.26 Heb.11.27 Exo.2.1 Exo.2.2 Exo.2.3 Exo.2.4 Exo.2.5 Exo.2.6 Exo.2.7 Exo.2.8 Exo.2.9 Exo.2.10 | moses pharaoh-h6547i egypt jesus | How do the accounts of the child Moses agree, and how does Hebrews describe his later choice?
Both reports give three months of concealment. The later refusal concerns status as son of Pharao’s daughter. Hebrews describes a choice of the reproach of Christ above the treasures of Egypt. The numerical model orders the alternatives without putting a price on either. -/
theorem threeMonths (exodus hebrews : Talmud.Person → Nat)
    (first : exodus Catalog.moses = 3)
    (second : hebrews Catalog.moses = 3)
    (refusesHouse : Talmud.Person → Talmud.Person → Prop)
    (royal : refusesHouse Catalog.moses Catalog.«pharaoh-h6547i»)
    (treasure : Catalog.Entry → Nat)
    (reproach : Talmud.Person → Nat)
    (choice : treasure Catalog.egypt < reproach Catalog.jesus) :
    (exodus Catalog.moses = hebrews Catalog.moses ∧ 0 < hebrews Catalog.moses) ∧
    refusesHouse Catalog.moses Catalog.«pharaoh-h6547i» ∧ ¬reproach Catalog.jesus ≤ treasure Catalog.egypt := by
  exact ⟨HebrewsHope.months _ _ first second,royal,HebrewsWitnesses.choice _ _ choice⟩

/-! Heb.11.29 Heb.11.30 Heb.11.31 Jos.6.3 Jos.6.4 Jos.6.5 Jos.6.14 Jos.6.15 Jos.6.16 Jos.6.17 Jos.6.24 Jos.6.25 | jericho rahab | How do seven days around Jericho relate to the number of circuits in Joshua?
Hebrews counts days and singles out Rahab’s reception of the spies. Joshua assigns one circuit to each of the first six days and seven to the last. This gives thirteen circuits in seven days. The exemption for Rahab belongs to the same account of the city’s fall. -/
theorem sevenDays (days circuits : Catalog.Entry → Nat)
    (weekly : days Catalog.jericho = 7)
    (route : circuits Catalog.jericho = (days Catalog.jericho - 1) * 1 + 7)
    (received spared : Talmud.Person → Prop)
    (welcome : received Catalog.rahab)
    (exemption : received Catalog.rahab → spared Catalog.rahab) :
    circuits Catalog.jericho = 13 ∧ days Catalog.jericho < circuits Catalog.jericho ∧ spared Catalog.rahab := by
  exact ⟨by omega,by omega,exemption welcome⟩

/-! Heb.12.1 Heb.12.2 Heb.12.3 Heb.12.12 Heb.12.13 | jesus | What connection does the exhortation make between looking to Jesus and helping others?
The appeal to run with endurance directs attention to Jesus, who endured the cross. Later it calls for strengthening weak hands and making paths straight. Taking these as duties of the runner yields both personal endurance and care for the weak. -/
theorem running (lookTo enduredCross : Talmud.Person → Prop)
    (exampleOf : enduredCross Catalog.jesus)
    (attention : lookTo Catalog.jesus)
    (endure strengthen straight : Prop)
    (appeal : lookTo Catalog.jesus → endure)
    (care : endure → strengthen ∧ straight) :
    enduredCross Catalog.jesus ∧ endure ∧ strengthen ∧ straight := by
  have result := HebrewsHope.race _ _ _ _ appeal care attention
  exact ⟨exampleOf,result.1,(care result.1).1,result.2⟩

/-! Heb.12.16 Heb.12.17 Gen.25.29 Gen.25.30 Gen.25.31 Gen.25.32 Gen.25.33 Gen.25.34 Gen.27.34 Gen.27.35 Gen.27.36 Gen.27.37 Gen.27.38 | esau | How are the earlier transaction and the later tears of Esau related?
The writer recalls the sale of the birthright for one meal. He then mentions seeking a blessing with tears. Treating the later request and the earlier sale separately shows why the request cannot establish recovery of what had been lost. -/
theorem mealAndBlessing (sold desired recovered : Talmud.Person → Prop)
    (trade : sold Catalog.esau)
    (later : desired Catalog.esau ∧ ¬recovered Catalog.esau) :
    sold Catalog.esau ∧ ¬(desired Catalog.esau → recovered Catalog.esau) := by
  exact HebrewsHope.esau _ _ _ trade later

/-! Heb.12.18 Heb.12.19 Heb.12.20 Heb.12.21 Heb.12.22 Heb.12.23 Heb.12.24 | moses jerusalem | How does the passage distinguish what terrified Moses from the destination of the readers?
Hebrews recalls Moses trembling before the terrifying scene. It addresses the readers as having come to Sion and the heavenly Jerusalem. If approaching the latter excludes approaching the former as described, the two descriptions have different objects within this contrast. -/
theorem mountAndCity (mount city : Nat)
    (frightenedBy : Talmud.Person → Nat → Prop)
    (named : Nat → Catalog.Entry → Prop)
    (approached : Nat → Prop)
    (testimony : frightenedBy Catalog.moses mount)
    (destination : named city Catalog.jerusalem)
    (contrast : ¬approached mount ∧ approached city) :
    ∃ a b, frightenedBy Catalog.moses a ∧ named b Catalog.jerusalem ∧ approached b ∧ a ≠ b := by
  exact ⟨mount,city,testimony,destination,contrast.2,fun h => contrast.1 (h.symm ▸ contrast.2)⟩

/-! Heb.13.7 Heb.13.8 Heb.13.9 | jesus | How does the claim about Jesus relate the three time descriptions?
The text speaks of yesterday, today and permanence into the future. If yesterday agrees with today and every future time agrees with today, yesterday agrees with every such time. The argument uses equality transitively, leaving the aspect in which sameness is asserted as a parameter. -/
theorem unchanged (aspect : Talmud.Person → Nat → Nat)
    (yesterday today : Nat)
    (before : aspect Catalog.jesus yesterday = aspect Catalog.jesus today)
    (after : ∀ t, today < t → aspect Catalog.jesus t = aspect Catalog.jesus today) :
    ∀ t, today < t → aspect Catalog.jesus yesterday = aspect Catalog.jesus t := by
  exact fun t h => before.trans (after t h).symm

/-! Heb.13.10 Heb.13.11 Heb.13.12 Heb.13.13 Heb.13.14 Lev.16.27 | holy-place jesus | What feature joins the disposition of the sacrificial bodies to suffering outside the gate?
The blood enters the sanctuary while the bodies are burned outside the camp. Hebrews compares that location with Jesus suffering outside the gate. The common feature is the outside position. The two boundaries are not identified. -/
theorem outside (bloodTo : Catalog.Entry → Prop)
    (service : bloodTo Catalog.«holy-place»)
    (bodyOutside : String → Prop)
    (ritual : bloodTo Catalog.«holy-place» → bodyOutside "camp")
    (sufferedOutside : Talmud.Person → String → Prop)
    (passion : sufferedOutside Catalog.jesus "gate") :
    ∃ a b, a ≠ b ∧ bodyOutside a ∧ sufferedOutside Catalog.jesus b := by
  exact ⟨"camp","gate",by decide,ritual service,passion⟩

/-! Heb.13.20 Heb.13.21 | jesus | What two purposes are brought together in the closing prayer?
The prayer names Jesus as the great shepherd brought back from the dead. It asks for equipment to do God’s will and for what is pleasing to be worked in the recipients through Jesus. Taking the blessing as a petition keeps the stated purposes separate from the recipients’ actual conduct. -/
theorem benediction (shepherd raised through : Talmud.Person → Prop)
    (premise : shepherd Catalog.jesus ∧ raised Catalog.jesus)
    (asksToEquip asksToPlease : Prop)
    (prayer : raised Catalog.jesus → asksToEquip ∧ asksToPlease ∧ through Catalog.jesus) :
    ∃ p, shepherd p ∧ raised p ∧ through p ∧ asksToEquip ∧ asksToPlease := by
  obtain ⟨a,b,t⟩ := prayer premise.2
  exact ⟨Catalog.jesus,premise.1,premise.2,t,a,b⟩

/-! Heb.13.22 Heb.13.23 Heb.13.24 Heb.13.25 | italy timothy | Does the release of Timothy by itself promise a joint visit?
The closing news reports his release. The joint visit depends on a speedy arrival. A model with release but no speedy arrival and no visit shows why the report alone is insufficient. The greeting is from people of Italy and supplies no date of arrival. -/
theorem released (greetingsFrom : Catalog.Entry → Prop)
    (salute : greetingsFrom Catalog.italy) :
    greetingsFrom Catalog.italy ∧ ∃ (released soon together : Talmud.Person → Prop),
    released Catalog.timothy ∧ (soon Catalog.timothy → together Catalog.timothy) ∧ ¬together Catalog.timothy := by
  obtain ⟨r,s,t,h⟩ := HebrewsHope.visit
  exact ⟨salute,fun _ => r,fun _ => s,fun _ => t,h⟩

end Bible.HebrewsFaith
