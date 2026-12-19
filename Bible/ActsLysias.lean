import Bible.Catalog

namespace Bible.ActsLysias

/-! Act.23.1 Act.23.2 Act.23.3 Act.23.4 Act.23.5 Exo.22.28 | ananias-g0367i paul | What distinction is needed in Paul’s response about the high priest?
Ananias orders a blow after Paul speaks of conscience. Paul challenges the consistency of judging according to law and ordering a blow contrary to it. Confronted about reviling the high priest, he disclaims knowing the office and cites the prohibition about the ruler. Holding an office and being recognized by Paul as holding it are distinct claims. -/
theorem judge (commands recognizedBy : Talmud.Person → Talmud.Person → Prop)
    (priest : Talmud.Person → Prop)
    (blow : commands Catalog.«ananias-g0367i» Catalog.paul)
    (office : priest Catalog.«ananias-g0367i»)
    (reply : ¬ recognizedBy Catalog.«ananias-g0367i» Catalog.paul) :
    commands Catalog.«ananias-g0367i» Catalog.paul ∧ ¬ ∀ p, priest p → recognizedBy p Catalog.paul := by
  grind

/-! Act.23.6 Act.23.7 Act.23.8 Act.23.9 Act.23.10 | paul pharisee sadducee lysias | Which belief alone suffices to show the council divided?
Paul identifies himself as a Pharisee and speaks of resurrection. The Sadducees deny resurrection, angel and spirit. Some Pharisees raise the possibility of a spirit or angel speaking. The tribune intervenes as the dispute threatens Paul. The opposed positions on resurrection suffice without deciding how to count the items called “both.” -/
theorem division (belongs : Talmud.Person → Catalog.Entry → Prop)
    (affirms : Catalog.Entry → Prop)
    (removes : Talmud.Person → Talmud.Person → Prop)
    (claim : belongs Catalog.paul Catalog.pharisee)
    (one : affirms Catalog.pharisee)
    (other : ¬ affirms Catalog.sadducee)
    (order : removes Catalog.lysias Catalog.paul) :
    belongs Catalog.paul Catalog.pharisee ∧ removes Catalog.lysias Catalog.paul ∧ ¬ (affirms Catalog.pharisee ↔ affirms Catalog.sadducee) := by
  exact ⟨claim,order,fun h => other (h.mp one)⟩

/-! Act.23.10 Act.23.11 Act.19.21 | paul rome jerusalem | What connects the night message to Paul’s earlier plan?
After removal from the council Paul is encouraged to testify also at Rome as he has testified at Jerusalem. The earlier plan named both places in that order. Testimony already given and a future charge can be separated while the destination remains the same as the plan. -/
theorem alsoRome (past charged intended : Talmud.Person → Catalog.Entry)
    (earlier : intended Catalog.paul = Catalog.rome)
    (comparison : past Catalog.paul = Catalog.jerusalem ∧ charged Catalog.paul = Catalog.rome) :
    charged Catalog.paul = intended Catalog.paul ∧ past Catalog.paul ≠ charged Catalog.paul := by
  rw [earlier,comparison.1,comparison.2]
  exact ⟨rfl,by decide⟩

/-! Act.23.12 Act.23.13 Act.23.14 Act.23.15 Act.23.20 Act.23.21 | paul lysias judah | How precise is the count of the conspirators?
Some of the Jews bind themselves to take no food or drink before killing Paul. They propose that the council ask the tribune for a further inquiry, planning an ambush on the way. The report to the tribune repeats “more than forty.” This implies at least forty-one and leaves larger values possible. -/
theorem lowerBound (against requestTo among : Talmud.Person → Prop)
    (number : Nat)
    (purpose : against Catalog.paul ∧ requestTo Catalog.lysias ∧ among Catalog.judah)
    (report : 40 < number) :
    against Catalog.paul ∧ requestTo Catalog.lysias ∧ among Catalog.judah ∧ 41 ≤ number ∧ ¬ ∀ n : Nat, 40 < n → n = 41 := by
  exact ⟨purpose.1,purpose.2.1,purpose.2.2,by omega,fun h => (by decide : 42 ≠ 41) (h 42 (by decide))⟩

/-! Act.23.16 Act.23.17 Act.23.18 Act.23.19 | nephew-paul sister-paul paul lysias | Which two family links identify the young messenger?
Paul’s sister’s son hears of the plot and tells Paul. A centurion conducts him to the tribune, who takes him aside. Neither the young man nor his mother is named. Following the mother and sister links identifies the same messenger who speaks first to Paul and then to Lysias. -/
theorem relative (mother sister : Talmud.Person → Talmud.Person)
    (informs ledTo : Talmud.Person → Talmud.Person → Prop)
    (family : mother Catalog.«nephew-paul» = Catalog.«sister-paul» ∧ sister Catalog.paul = Catalog.«sister-paul»)
    (first : informs Catalog.«nephew-paul» Catalog.paul)
    (second : ledTo Catalog.«nephew-paul» Catalog.lysias) :
    ∃ p, mother p = sister Catalog.paul ∧ informs p Catalog.paul ∧ ledTo p Catalog.lysias := by
  exact ⟨Catalog.«nephew-paul»,family.1.trans family.2.symm,first,second⟩

/-! Act.23.19 Act.23.20 Act.23.21 Act.23.22 | paul judah nephew-paul lysias | Why does the tribune’s demand for silence come after the warning?
In private the young man describes a request from the Jews for Paul to appear before the council and warns the tribune against the promised inquiry. Lysias sends him away with instructions to tell no one that he disclosed the plan. The secrecy instruction concerns subsequent disclosure. It cannot be a denial that he already told Lysias. -/
theorem privateWarning (warns ordersSilence : Talmud.Person → Talmud.Person → Nat)
    (about requestAmong : Talmud.Person → Prop)
    (content : about Catalog.paul ∧ requestAmong Catalog.judah)
    (timing : warns Catalog.«nephew-paul» Catalog.lysias < ordersSilence Catalog.lysias Catalog.«nephew-paul») :
    about Catalog.paul ∧ requestAmong Catalog.judah ∧ ¬ ordersSilence Catalog.lysias Catalog.«nephew-paul» ≤ warns Catalog.«nephew-paul» Catalog.lysias := by
  exact ⟨content.1,content.2,by omega⟩

/-! Act.23.23 Act.23.24 Act.23.25 Act.23.31 Act.23.32 Act.23.33 | paul felix caesarea judah | How many are specified in the three categories of the order for Caesarea?
Two centurions receive the order for two hundred soldiers, seventy horsemen and two hundred spearmen, with mounts for Paul to reach Felix. The English parenthesis explains a fear of seizure by the Jews. The three listed categories total 470. The order does not say to add the centurions to these categories. The seventy horsemen form a smaller contingent for the onward stage. -/
theorem escort (soldiers horsemen spearmen : Nat)
    (toGovernor : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (fearAmong : Talmud.Person → Prop)
    (orders : soldiers = 200 ∧ horsemen = 70 ∧ spearmen = 200)
    (transfer : toGovernor Catalog.paul Catalog.felix Catalog.caesarea)
    (fear : fearAmong Catalog.judah) :
    toGovernor Catalog.paul Catalog.felix Catalog.caesarea ∧ fearAmong Catalog.judah ∧ soldiers + horsemen + spearmen = 470 ∧ horsemen < soldiers + horsemen + spearmen := by
  exact ⟨transfer,fear,by omega,by omega⟩

/-! Act.23.25 Act.23.26 Act.23.27 Act.23.28 Act.23.29 Act.23.30 Act.21.31 Act.21.32 Act.21.33 Act.22.25 Act.22.26 Act.22.27 Act.22.28 Act.22.29 | lysias felix judah paul rome | How does the letter’s summary compare with the earlier sequence of events?
Lysias writes to Felix about rescuing a Roman from the Jews, consulting the council, finding no charge deserving death or bonds and learning of an ambush. The letter mentions citizenship in the sentence about rescue. In the narration the rescue and binding precede the exchange about citizenship. The summary cannot establish an earlier date for that exchange. -/
theorem letterOrder (writesTo : Talmud.Person → Talmud.Person → Prop)
    (mentionsPeople : Talmud.Person → Prop)
    (citizenOf : Talmud.Person → Catalog.Entry)
    (rescue binding inquiry : Talmud.Person → Nat)
    (greeting : writesTo Catalog.lysias Catalog.felix)
    (summary : mentionsPeople Catalog.judah ∧ citizenOf Catalog.paul = Catalog.rome)
    (earlier : rescue Catalog.paul ≤ binding Catalog.paul ∧ binding Catalog.paul < inquiry Catalog.paul) :
    writesTo Catalog.lysias Catalog.felix ∧ mentionsPeople Catalog.judah ∧ citizenOf Catalog.paul = Catalog.rome ∧ ¬ inquiry Catalog.paul ≤ rescue Catalog.paul := by
  exact ⟨greeting,summary.1,summary.2,by omega⟩

/-! Act.23.26 Act.23.31 Act.23.32 Act.23.33 Act.23.34 Act.23.35 | paul antipatris caesarea cilicia felix herod-g2264g | Which questions are settled at Caesarea and which hearing is postponed?
Paul reaches Antipatris by night. The horsemen continue to Caesarea with the letter and the prisoner. The governor ascertains the province of Cilicia and waits for the accusers before hearing the case. Herod’s name belongs to the judgement hall in which Paul is kept. The governor receiving him is Felix. -/
theorem handover (stage destination province : Talmud.Person → Catalog.Entry)
    (receives : Talmud.Person → Talmud.Person → Prop)
    (hallOf : Talmud.Person → Prop)
    (trip : stage Catalog.paul = Catalog.antipatris ∧ destination Catalog.paul = Catalog.caesarea)
    (question : province Catalog.paul = Catalog.cilicia)
    (custody : receives Catalog.felix Catalog.paul ∧ hallOf Catalog.«herod-g2264g») :
    [stage Catalog.paul,destination Catalog.paul,province Catalog.paul].Nodup ∧ receives Catalog.felix Catalog.paul ∧ hallOf Catalog.«herod-g2264g» ∧ Catalog.felix ≠ Catalog.«herod-g2264g» := by
  rw [trip.1,trip.2,question]
  exact ⟨by decide,custody.1,custody.2,by decide⟩

end Bible.ActsLysias
