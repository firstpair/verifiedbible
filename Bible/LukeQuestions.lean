import Bible.Catalog

namespace Bible.LukeQuestions

/-! Luk.20.1 Luk.20.2 Luk.20.3 Luk.20.4 Luk.20.5 Luk.20.6 Luk.20.7 Luk.20.8 | jesus john | Which costs lead the questioners to withhold an answer about John’s baptism?
Jesus asks about the source of John’s baptism in response to a challenge about authority. An answer from heaven invites a challenge about unbelief. An answer from men risks the crowd’s reaction. Avoiding both costs rules out both offered answers, while leaving the underlying question of origin unresolved. -/
theorem baptism (asksAbout : Talmud.Person → Talmud.Person → Prop)
    (heaven men challenged attacked : Prop)
    (question : asksAbout Catalog.jesus Catalog.john)
    (first : heaven → challenged)
    (second : men → attacked) :
    asksAbout Catalog.jesus Catalog.john ∧ (¬ challenged ∧ ¬ attacked → ¬ (heaven ∨ men)) := by
  grind

/-! Luk.20.9 Luk.20.10 Luk.20.11 Luk.20.12 Luk.20.13 Luk.20.14 Luk.20.15 Luk.20.16 |  | What breaks the owner’s expectation after three unsuccessful missions?
The first two servants return empty and the third is wounded and cast out. The owner then sends his son, expecting respect. The tenants identify him as heir and kill him in hope of the inheritance. The stated outcome gives the vineyard to others. Identification of the heir has not caused respect for him. -/
theorem heir (recognized respected killed inherit : Prop)
    (know : recognized)
    (action : killed)
    (incompatible : killed → ¬ respected)
    (outcome : ¬ inherit) : ¬ (recognized → respected) ∧ ¬ (killed → inherit) := by
  grind

/-! Luk.20.17 Luk.20.18 Luk.20.19 Luk.20.20 Psa.117.22 |  | How can the rejected stone become a warning to the hearers?
The quoted stone rejected by builders becomes the head of the corner. Falling on the stone and having it fall on someone are then distinguished by their effects. The authorities recognize the aim of the parable and turn to surveillance because of the people. Rejection does not eliminate either danger. -/
theorem corner (rejected chief fallOn fallsOn broken crushed : Prop)
    (stone : rejected ∧ chief)
    (first : fallOn → broken)
    (second : fallsOn → crushed) :
    ¬ (rejected → ¬ chief) ∧ (¬ broken ∧ ¬ crushed → ¬ (fallOn ∨ fallsOn)) := by
  grind

/-! Luk.20.19 Luk.20.20 Luk.20.21 Luk.20.22 Luk.20.23 Luk.20.24 Luk.20.25 Luk.20.26 | tiberius | What is established by the answer about the image and inscription?
The spies seek grounds to deliver Jesus to the governor. The question concerns tribute to Caesar. A penny is identified by the emperor’s image and inscription. With the directory’s identification of Caesar as Tiberius, a rule concerning what bears his mark applies to this penny. The answer separately reserves what belongs to God. -/
theorem penny (image inscription : Nat → Talmud.Person)
    (due : Nat → Talmud.Person → Prop)
    (penny : Nat)
    (marks : image penny = Catalog.tiberius ∧ inscription penny = Catalog.tiberius)
    (rule : ∀ c p, image c = p → inscription c = p → due c p) :
    ∃ c, due c Catalog.tiberius ∧ image c = inscription c := by
  exact ⟨penny,rule _ _ marks.1 marks.2,marks.1.trans marks.2.symm⟩

/-! Luk.20.27 Luk.20.28 Luk.20.29 Luk.20.30 Luk.20.31 Luk.20.32 Luk.20.33 Deu.25.5 Deu.25.6 | sadducee moses | How many transitions between husbands are described by the Sadducees’ example?
The Sadducees appeal to Moses’ instruction about a brother dying childless. In their example the first marriage is followed by six others. Seven brothers and the woman then account for eight deaths. The first marriage is distinct from the six changes of husband. -/
theorem brothers (appeal : Catalog.Entry → Talmud.Person → Prop)
    (source : appeal Catalog.sadducee Catalog.moses)
    (brothers changes deaths : Nat)
    (seven : brothers = 7)
    (wives : 1 + changes = brothers)
    (last : deaths = brothers + 1) :
    appeal Catalog.sadducee Catalog.moses ∧ changes = 6 ∧ deaths = 8 := by
  exact ⟨source,by omega,by omega⟩

/-! Luk.20.29 Luk.20.30 Luk.20.31 Luk.20.32 Luk.20.33 Luk.20.34 Luk.20.35 Luk.20.36 | jesus | What premise of the question about one wife and seven brothers does Jesus reject?
The question moves from seven marriages in sequence to choosing a husband at the resurrection. Jesus denies marriage in the order being asked about. Under that premise there is no candidate to choose even if all seven were once husbands. The question’s presupposition fails before uniqueness arises. -/
theorem whose (answers : Talmud.Person → Prop)
    (former thenHusband : Fin 7 → Prop)
    (reply : answers Catalog.jesus)
    (story : ∀ i, former i)
    (newOrder : ∀ i, ¬ thenHusband i) :
    answers Catalog.jesus ∧ (∃ i, former i) ∧ ¬ ∃ i, former i ∧ thenHusband i := by
  exact ⟨reply,⟨0,story 0⟩,fun ⟨i,_,h⟩ => newOrder i h⟩

/-! Luk.20.37 Luk.20.38 Luk.20.39 Luk.20.40 Exo.3.6 | moses abraham isaac israel | How does the appeal to Moses at the bush apply to each patriarch?
Moses names the God of Abraham, Isaac and Jacob. The answer applies the rule that those of whom he is God live to him. The three names give three instances. The following approval by some scribes is separate from the inference. -/
theorem bush (names : Talmud.Person → Talmud.Person → Prop)
    (livesToGod : Talmud.Person → Prop)
    (bush : names Catalog.moses Catalog.abraham ∧ names Catalog.moses Catalog.isaac ∧ names Catalog.moses Catalog.israel)
    (rule : ∀ p, names Catalog.moses p → livesToGod p) :
    livesToGod Catalog.abraham ∧ livesToGod Catalog.isaac ∧ livesToGod Catalog.israel := by
  exact ⟨rule _ bush.1,rule _ bush.2.1,rule _ bush.2.2⟩

/-! Luk.20.41 Luk.20.42 Luk.20.43 Luk.20.44 Psa.109.1 | jesus david | What relation must an account of David’s son accommodate in the Psalm?
The question grants the description of Christ as David’s son and cites David addressing him as Lord. In the reading put forward these two predicates apply to the same person. A premise excluding all descendants from that address would contradict the two descriptions together. -/
theorem david (descends addressesLord : Talmud.Person → Talmud.Person → Prop)
    (claim : descends Catalog.jesus Catalog.david)
    (psalm : addressesLord Catalog.david Catalog.jesus) :
    ¬ ∀ p, descends p Catalog.david → ¬ addressesLord Catalog.david p := by
  grind

/-! Luk.20.45 Luk.20.46 Luk.20.47 Luk.21.1 Luk.21.2 Luk.21.3 Luk.21.4 | widow-treasury corban | How is a widow’s position reversed across the chapter division?
The warning speaks of scribes consuming widows’ houses while making long prayers. In the next scene a poor widow herself gives at the treasury. Both descriptions concern widows. Nothing requires the giver to be one of the particular people harmed. A second, distinct victim is consistent with the gift. -/
theorem widows (gives : Talmud.Person → Catalog.Entry → Nat)
    (offering : gives Catalog.«widow-treasury» Catalog.corban = 2)
    (another : Talmud.Person)
    (different : another ≠ Catalog.«widow-treasury») :
    gives Catalog.«widow-treasury» Catalog.corban = 2 ∧ ∃ harmed : Talmud.Person → Prop, harmed another ∧ ¬ harmed Catalog.«widow-treasury» := by
  exact ⟨offering,fun p => another = p,rfl,different⟩

/-! Luk.21.1 Luk.21.2 Luk.21.3 Luk.21.4 | widow-treasury corban | What does the comparison with abundance say about the widow’s remaining means?
The poor widow puts two mites into the treasury. Her gift equals her whole living. For a donor giving only from surplus with anything retained, the balance left after giving is greater than hers, even if that donor gives a larger absolute amount. -/
theorem all (gift : Talmud.Person → Catalog.Entry → Nat)
    (means : Talmud.Person → Nat)
    (mites : gift Catalog.«widow-treasury» Catalog.corban = 2)
    (allSheHad : means Catalog.«widow-treasury» = 2) :
    ∀ p, gift p Catalog.corban < means p → means Catalog.«widow-treasury» - gift Catalog.«widow-treasury» Catalog.corban < means p - gift p Catalog.corban := by
  intro p hp
  omega

/-! Luk.21.5 Luk.21.6 Luk.21.7 Luk.21.8 Luk.21.9 Luk.21.10 Luk.21.11 |  | Does news of wars fix the immediate end asked about by the observers of the temple?
Admiration of the temple leads to a prediction of its ruin and questions about time and signs. The warning distinguishes early reports of conflict from the end and discourages following claimants. On any timeline with intervening events, news of war alone cannot date the end to the instant of the report. -/
theorem signs (news conflict finalDay : Nat)
    (order : news ≤ conflict ∧ conflict < finalDay) : news < finalDay ∧ news ≠ finalDay := by
  omega

/-! Luk.21.10 Luk.21.11 Luk.21.12 Luk.21.13 Luk.21.14 Luk.21.15 |  | What role is assigned to the hearings before kings and governors?
Before the described signs there will be seizures and hearings. These are made occasions of testimony, with a promise of speech and wisdom against opposition. The argument treats the promised help as applying in the hearing, without requiring advance preparation of the defence. -/
theorem testimony (hearing testimony aided : Nat → Prop)
    (occasion : ∀ i, hearing i → testimony i)
    (word : ∀ i, testimony i → aided i) : ∀ i, ¬ aided i → ¬ hearing i := by
  exact fun i n h => n (word i (occasion i h))

/-! Luk.21.16 Luk.21.17 Luk.21.18 Luk.21.19 |  | Why can the promise about a hair of the head not simply mean immunity from death in the same sense?
The warning explicitly includes some being put to death and the promise extends to all addressed. Construing preservation as excluding that death in every case would conflict with the warning. The concluding appeal to patience leaves room to distinguish the two claims. -/
theorem patience (killed preserved : Nat → Prop)
    (someDie : ∃ i, killed i)
    (promise : ∀ i, preserved i) : ¬ ∀ i, preserved i → ¬ killed i := by
  grind

/-! Luk.21.20 Luk.21.21 Luk.21.22 Luk.21.23 Luk.21.24 | jerusalem judea gentile | How do the instructions at the siege distinguish people inside the city from people outside?
Surrounding armies signal desolation near Jerusalem. People in Judea are to flee to the mountains. Those inside are to leave and those in the countryside are to stay out. The subsequent description of Gentile occupation supplies a time limit but gives no numbered date here. -/
theorem siege (surrounded : Catalog.Entry → Prop)
    (occupy : Catalog.Entry → Catalog.Entry → Prop)
    (flee : Catalog.Entry → Prop)
    (inside exitTown enterTown : Nat → Prop)
    (sign : surrounded Catalog.jerusalem)
    (region : surrounded Catalog.jerusalem → flee Catalog.judea)
    (rule : ∀ i, (inside i → exitTown i) ∧ (¬ inside i → ¬ enterTown i))
    (later : occupy Catalog.gentile Catalog.jerusalem) :
    flee Catalog.judea ∧ occupy Catalog.gentile Catalog.jerusalem ∧ ∀ i, ¬ exitTown i → ¬ enterTown i := by
  exact ⟨region sign,later,by grind⟩

/-! Luk.21.25 Luk.21.26 Luk.21.27 Luk.21.28 |  | How can the same beginning prompt fear and an invitation to lift up one’s head?
Distress is associated with the roar of the sea and waves as signs appear above. Some wither in fear. The disciples are told to look up because redemption draws near. The two responses can be assigned to different audiences at the same onset. The passage supplies no sailing route. -/
theorem waves (roar distress lookUp near : Prop)
    (onset : roar)
    (nations : roar → distress)
    (promise : roar → near)
    (instruction : near → lookUp) : distress ∧ near ∧ lookUp := by
  exact ⟨nations onset,promise onset,instruction (promise onset)⟩

/-! Luk.21.29 Luk.21.30 Luk.21.31 Luk.21.32 Luk.21.33 |  | What kind of time information is obtained from the trees?
The fig tree and other trees signal summer’s approach. The comparison speaks of nearness on seeing the events. A bounded interval can convey nearness without selecting a unique day. The saying about the endurance of the words does not give an interval length. -/
theorem figTree (limit : Nat)
    (room : 2 ≤ limit) : ∃ a b : Nat, 0 < a ∧ a < b ∧ b ≤ limit := by
  exact ⟨1,2,by decide,by decide,room⟩

/-! Luk.21.34 Luk.21.35 Luk.21.36 Luk.21.37 Luk.21.38 | olives-mount | How is the demand for vigilance set beside a repeated daily schedule?
The warning covers distraction by excess and ordinary cares. It calls for continual watching and prayer. The closing scene returns to daytime teaching, nights on Olivet and people arriving early to hear again. A regular nightly destination does not specify the hour of the unexpected day. -/
theorem watch (night : Nat → Catalog.Entry)
    (teaches hearers : Nat → Prop)
    (habit : ∀ d, teaches d ∧ night d = Catalog.«olives-mount»)
    (morning : ∀ d, hearers (d+1)) :
    ∀ d, night d = Catalog.«olives-mount» ∧ teaches (d+1) ∧ hearers (d+1) := by
  exact fun d => ⟨(habit d).2,(habit _).1,morning d⟩

end Bible.LukeQuestions
