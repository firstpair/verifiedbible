import Bible.Catalog

namespace Bible.JeremiahYoke

/-! Jer.26.1 Jer.26.2 Jer.26.3 Jer.26.4 Jer.26.5 Jer.26.6 | jehoiakim josiah judah shiloh | Why does the instruction to omit no word matter to the warning about Silo?
In the opening of Joakim’s reign in Juda, the warning includes an opportunity to turn. Reciting only the consequence as unconditional would erase a distinction in the commission. A model of repentance without the threatened outcome satisfies the conditional. -/
theorem court (son rules : Talmud.Person → Talmud.Person → Prop)
    (date : son Catalog.jehoiakim Catalog.josiah ∧ rules Catalog.jehoiakim Catalog.judah) :
    rules Catalog.jehoiakim Catalog.judah ∧ son Catalog.jehoiakim Catalog.josiah ∧ ∃ hears : Prop, ∃ likePlace : Catalog.Entry → Prop, (¬ hears → likePlace Catalog.shiloh) ∧ ¬ likePlace Catalog.shiloh := by
  exact ⟨date.2,date.1,True,fun _ => False,fun h => h trivial,id⟩

/-! Jer.26.7 Jer.26.8 Jer.26.9 Jer.26.10 Jer.26.11 | judah jeremiah shiloh new-gate | Does hearing the comparison to Silo determine the verdict at the new gate?
The priests, prophets and people hear Jeremias. Proceedings move before the princes of Juda at the new gate. Repeating the testimony to the judges preserves the charge but supplies no implication from hearing to the death penalty. -/
theorem hearing (hears : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (sits : Talmud.Person → Catalog.Entry → Prop)
    (condemns : Talmud.Person → Talmud.Person → Prop)
    (report : hears Catalog.judah Catalog.jeremiah Catalog.shiloh)
    (venue : sits Catalog.judah Catalog.«new-gate») :
    ¬ condemns Catalog.judah Catalog.jeremiah → sits Catalog.judah Catalog.«new-gate» ∧ ¬ (∀ x, hears x Catalog.jeremiah Catalog.shiloh → condemns x Catalog.jeremiah) := by
  grind

/-! Jer.26.12 Jer.26.13 Jer.26.14 Jer.26.15 Jer.26.16 | jeremiah | Does acknowledging the judges’ power amount to accepting the justice of execution?
Jeremias places himself in their hands and warns that killing him will incur innocent blood. Princes and people conclude that he does not deserve death. Power to carry out an act and liability for it are compatible. -/
theorem authority (canKill kills incurs deserves : Talmud.Person → Prop)
    (hands : canKill Catalog.jeremiah)
    (warning : kills Catalog.jeremiah → incurs Catalog.jeremiah)
    (verdict : ¬ deserves Catalog.jeremiah) :
    ¬ (∀ x, canKill x → deserves x) ∧ (¬ incurs Catalog.jeremiah → ¬ kills Catalog.jeremiah) := by
  grind

/-! Jer.26.17 Jer.26.18 Jer.26.19 | micah-h4318k moresheth hezekiah jerusalem judah | How does the case of Micheas count against a mandatory sentence?
The elders identify the prophet of Morasthi, his warning against Jerusalem and his audience under Ezechias of Juda. A king who heard such a warning without executing the speaker supplies a counterexample, independently of the present verdict. -/
theorem precedent (fromTown warns : Talmud.Person → Catalog.Entry → Prop)
    (under kills reigns : Talmud.Person → Talmud.Person → Prop)
    (origin : fromTown Catalog.«micah-h4318k» Catalog.moresheth)
    (work : under Catalog.«micah-h4318k» Catalog.hezekiah ∧ warns Catalog.«micah-h4318k» Catalog.jerusalem)
    (king : reigns Catalog.hezekiah Catalog.judah)
    (response : ¬ kills Catalog.hezekiah Catalog.«micah-h4318k») :
    ∃ p, fromTown p Catalog.moresheth ∧ ¬ (∀ k, reigns k Catalog.judah → under p k → warns p Catalog.jerusalem → kills k p) := by
  exact ⟨Catalog.«micah-h4318k»,origin,fun h => response (h _ king work.1 work.2)⟩

/-! Jer.26.20 Jer.26.21 Jer.26.22 Jer.26.23 Jer.26.24 | uriah-h0223b jeremiah jehoiakim shemaiah-h8098x kiriath-jearim egypt elnathan achbor ahikam shaphan | Why can similar preaching fail to predict the same outcome for two prophets?
Urias son of Semei from Cariathiarim speaks like Jeremias, flees to Egypt and is brought back by the mission of Elnathan son of Achobor. Joakim has him killed. Ahicam son of Saphan protects Jeremias. The opposed outcomes distinguish the speakers independently of the wording. -/
theorem twoOutcomes (says : Talmud.Person → String)
    (executed : Talmud.Person → Prop)
    (similar : says Catalog.«uriah-h0223b» = says Catalog.jeremiah)
    (contrast : executed Catalog.«uriah-h0223b» ∧ ¬ executed Catalog.jeremiah) :
    let pursuit := (Catalog.jehoiakim,Catalog.«uriah-h0223b»,Catalog.«shemaiah-h8098x»,Catalog.«kiriath-jearim»,Catalog.egypt,Catalog.elnathan,Catalog.achbor)
  let protection := (Catalog.ahikam,Catalog.shaphan,Catalog.jeremiah)
  says pursuit.2.1 = says protection.2.2 ∧ executed pursuit.2.1 ∧ ¬ executed protection.2.2 ∧ pursuit.2.1 ≠ protection.2.2 := by
  dsimp
  grind

/-! Jer.27.1 Jer.27.2 Jer.27.3 Jer.27.4 | jeremiah jehoiakim josiah judah jerusalem zedekiah | Why separate the king in the heading from the one receiving the messengers?
The Douay heading names Joakim son of Josias. The ambassadors in Jerusalem come to Sedecias of Juda. Attaching both details to the instructions of Jeremias need not assign the two roles to one directory key. -/
theorem captions :
    let heading := (Catalog.jeremiah,Catalog.jehoiakim,Catalog.josiah,Catalog.judah)
  let arrival := (Catalog.jerusalem,Catalog.zedekiah,Catalog.judah)
  heading.2.2.2 = arrival.2.2 ∧ heading.2.1.slug ≠ arrival.2.1.slug := by
  decide

/-! Jer.27.3 Jer.27.4 Jer.27.5 Jer.27.6 | edom moab ammon tyre sidon israel nebuchadnezzar babylon | How many foreign courts are reached by the instructions carried out of Jerusalem?
Edom, Moab and Ammon are followed by Tyre and Sidon. The message from the God of Israel assigns their lands to Nabuchodonosor of Babylon. The coastal pair lies in the scope of the same assignment as the inland three. -/
theorem envoys (assigned : Talmud.Person → Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (word : ∀ c ∈ [Catalog.edom,Catalog.moab,Catalog.ammon,Catalog.tyre,Catalog.sidon], assigned Catalog.israel c Catalog.nebuchadnezzar Catalog.babylon) :
    [Catalog.edom,Catalog.moab,Catalog.ammon,Catalog.tyre,Catalog.sidon].length = 5 ∧ assigned Catalog.israel Catalog.tyre Catalog.nebuchadnezzar Catalog.babylon ∧ assigned Catalog.israel Catalog.sidon Catalog.nebuchadnezzar Catalog.babylon := by
  exact ⟨rfl,word _ (by simp),word _ (by simp)⟩

/-! Jer.27.6 Jer.27.7 Jer.27.8 | nebuchadnezzar | How many successions are expressed by the king, his son and his son’s son?
The service imposed under Nabuchodonosor reaches a third generation before the appointed time of the land. Two applications of a successor operation reach the last person described. No length of a reign is specified. -/
theorem generations (son : Talmud.Person → Talmud.Person)
    (nation : Catalog.Entry)
    (serves : Catalog.Entry → Talmud.Person → Prop) :
    let s := son Catalog.nebuchadnezzar
  let line := [Catalog.nebuchadnezzar,s,son s]
  line.length = 3 ∧ (∀ x ∈ line, serves nation x) ↔ serves nation Catalog.nebuchadnezzar ∧ serves nation s ∧ serves nation (son s) := by
  simp

/-! Jer.27.8 Jer.27.9 Jer.27.10 Jer.27.11 | nebuchadnezzar babylon | Why does the advice promising freedom threaten tenure in the land?
The warning against listening to diviners contrasts removal with permission to remain under the yoke of Babylon. Whoever seeks both exemption from service and safety from the penalty runs against the condition imposed by Nabuchodonosor’s commission. -/
theorem stay (serves : Nat → Talmud.Person → Catalog.Entry → Prop)
    (punished stays : Nat → Prop)
    (penalty : ∀ n, ¬ serves n Catalog.nebuchadnezzar Catalog.babylon → punished n)
    (permission : ∀ n, serves n Catalog.nebuchadnezzar Catalog.babylon → stays n) :
    ∀ n, ¬ punished n → stays n := by
  grind

/-! Jer.27.12 Jer.27.13 Jer.27.14 Jer.27.15 | zedekiah babylon judah | Who is included when the international instruction is repeated to the king?
Sedecias and his people in Juda are addressed together about serving Babylon. If the promise requires both parties to submit, a failure to obtain its conclusion rules out at least one of the two acts without identifying which failed. -/
theorem neck (serves : Talmud.Person → Catalog.Entry → Prop)
    (lives : Talmud.Person → Prop)
    (offer : serves Catalog.zedekiah Catalog.babylon ∧ serves Catalog.judah Catalog.babylon → lives Catalog.judah) :
    ¬ lives Catalog.judah → ¬ serves Catalog.zedekiah Catalog.babylon ∨ ¬ serves Catalog.judah Catalog.babylon := by
  grind

/-! Jer.27.16 Jer.27.17 Jer.27.18 | jerusalem judah babylon | What test is proposed for those predicting an early return of the vessels?
The priests hear competing claims about objects already in Babylon. A prophet truly entrusted with the word is challenged to plead for the objects left in Jerusalem and Juda. Failure to plead defeats the joint credentials independently of the date predicted. -/
theorem vessels (knows prophet : Nat → Prop)
    (pleads : Nat → Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (test : ∀ p, prophet p ∧ knows p → pleads p Catalog.jerusalem Catalog.judah Catalog.babylon) :
    ∀ p, ¬ pleads p Catalog.jerusalem Catalog.judah Catalog.babylon → ¬ prophet p ∨ ¬ knows p := by
  grind

/-! Jer.27.19 Jer.27.20 Jer.27.21 Jer.27.22 | nebuchadnezzar jehoiachin jerusalem molten-sea jehoiakim judah israel babylon | Why should the temple Sea be absent from a list of objects taken with Jechonias?
At the removal of Jechonias son of Joakim and the leaders of Juda, Nabuchodonosor left the Sea with the pillars and bases in Jerusalem. The later word of Israel’s God announces removal to Babylon. The first inventory cannot describe both stages. -/
theorem remainingSea (leaves : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (son reigns : Talmud.Person → Talmud.Person → Prop)
    (taken : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat → Prop)
    (early later : Nat)
    (record : leaves Catalog.nebuchadnezzar Catalog.jehoiachin Catalog.jerusalem Catalog.«molten-sea»)
    (title : son Catalog.jehoiachin Catalog.jehoiakim ∧ reigns Catalog.jehoiachin Catalog.judah)
    (first : ¬ taken Catalog.israel Catalog.«molten-sea» Catalog.babylon early)
    (word : taken Catalog.israel Catalog.«molten-sea» Catalog.babylon later) :
    leaves Catalog.nebuchadnezzar Catalog.jehoiachin Catalog.jerusalem Catalog.«molten-sea» ∧ son Catalog.jehoiachin Catalog.jehoiakim ∧ reigns Catalog.jehoiachin Catalog.judah ∧ early ≠ later := by
  grind

/-! Jer.28.1 Jer.28.2 Jer.28.3 Jer.28.4 | hananiah-h2608a azzur-h5809h gibeon zedekiah judah israel babylon nebuchadnezzar jehoiachin jehoiakim | How should the prediction of Hananias be distinguished from a report of fulfilment?
In the fifth month of Sedecias’s fourth year in Juda, Hananias son of Azur of Gabaon invokes the God of Israel. He forecasts the return of Jechonias son of Joakim and the vessels taken by Nabuchodonosor to Babylon. A record of that forecast has a two-year term without asserting a return date as fact. -/
theorem forecast :
    let speaker := (Catalog.«hananiah-h2608a»,Catalog.«azzur-h5809h»,Catalog.gibeon)
  let date := (Catalog.zedekiah,Catalog.judah,4,5)
  let claim := (Catalog.israel,Catalog.babylon,Catalog.nebuchadnezzar,Catalog.jehoiachin,Catalog.jehoiakim,2)
  let report := (speaker,date,claim)
  report.1.1 = Catalog.«hananiah-h2608a» ∧ report.2.1.2.2 = (4,5) ∧ report.2.2.2.2.2.2.2 = 2 := by
  exact ⟨rfl,rfl,rfl⟩

/-! Jer.28.5 Jer.28.6 Jer.28.7 Jer.28.8 Jer.28.9 | jeremiah babylon hananiah-h2608a | Is the Amen of Jeremias already a finding that the peace prophet has been sent?
Jeremias wishes the promise of Hananias fulfilled. The stated test looks to what actually happens. Wishing for the return from Babylon can coexist with withholding recognition pending fulfilment. -/
theorem amen :
    ∃ wishes : Talmud.Person → Catalog.Entry → Prop, ∃ fulfilled known : Talmud.Person → Prop, wishes Catalog.jeremiah Catalog.babylon ∧ (fulfilled Catalog.«hananiah-h2608a» → known Catalog.«hananiah-h2608a») ∧ ¬ known Catalog.«hananiah-h2608a» := by
  exact ⟨fun _ _ => True,fun _ => False,fun _ => False,trivial,id,id⟩

/-! Jer.28.10 Jer.28.11 Jer.28.12 Jer.28.13 Jer.28.14 | hananiah-h2608a jeremiah israel nebuchadnezzar babylon | What does the second message do to the interpretation of the broken chain?
Hananias breaks the object on Jeremias’s neck as a sign of release from Nabuchodonosor. The word of Israel’s God speaks of iron replacing wood and service to Babylon continuing. Breaking the token cannot imply the end of service. -/
theorem iron (breaks : Talmud.Person → Talmud.Person → Prop)
    (imposes : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (service : Prop)
    (sign : breaks Catalog.«hananiah-h2608a» Catalog.jeremiah)
    (iron : imposes Catalog.israel Catalog.nebuchadnezzar Catalog.babylon)
    (effect : imposes Catalog.israel Catalog.nebuchadnezzar Catalog.babylon → service) :
    ¬ (breaks Catalog.«hananiah-h2608a» Catalog.jeremiah → ¬ service) := by
  grind

/-! Jer.28.1 Jer.28.15 Jer.28.16 Jer.28.17 | jeremiah hananiah-h2608a | How long after the fifth-month speech is the seventh-month notice?
Jeremias’s reply predicts death in the same year. The two numbered months of Hananias’s speech and death differ by two. Their numbers alone give no exact count of days elapsed. -/
theorem months (speech death : Talmud.Person → Nat)
    (reply : Talmud.Person → Talmud.Person → Prop)
    (word : reply Catalog.jeremiah Catalog.«hananiah-h2608a»)
    (before : speech Catalog.«hananiah-h2608a» = 5)
    (after : death Catalog.«hananiah-h2608a» = 7) :
    reply Catalog.jeremiah Catalog.«hananiah-h2608a» ∧ death Catalog.«hananiah-h2608a» - speech Catalog.«hananiah-h2608a» = 2 := by
  grind

/-! Jer.29.1 Jer.29.2 Jer.29.3 Jer.29.4 | jerusalem babylon jehoiachin judah elasah-h0501j shaphan gemariah-h1587g hilkiah jeremiah israel zedekiah nebuchadnezzar | Which people carried the letter and which kings framed its route?
Jeremias writes after the departure of Jechonias. Elasa son of Saphan and Gamarias son of Helcias are sent by Sedecias of Juda to Nabuchodonosor. The address from Israel’s God reaches the exiles along the route from Jerusalem to Babylon. The carriers and their fathers remain ordered pairs. -/
theorem letter :
    let route := (Catalog.jerusalem,Catalog.babylon)
  let after := (Catalog.jehoiachin,Catalog.judah)
  let envoys := [(Catalog.«elasah-h0501j»,Catalog.shaphan),(Catalog.«gemariah-h1587g»,Catalog.hilkiah)]
  let letter := (Catalog.jeremiah,Catalog.israel,after,route,(Catalog.zedekiah,Catalog.nebuchadnezzar),envoys)
  letter.2.2.2.1 = route ∧ letter.2.2.2.2.2.map Prod.fst = [Catalog.«elasah-h0501j»,Catalog.«gemariah-h1587g»] := by
  exact ⟨rfl,rfl⟩

/-! Jer.29.4 Jer.29.5 Jer.29.6 Jer.29.7 | jerusalem babylon israel | Why should those carried away pray for the city holding them?
Families are to build, plant and multiply during exile. The peace of Israel’s deportees is tied to the peace of Babylon, the city reached from Jerusalem. Given the stated dependence, failure of their peace rules out the sufficient condition. -/
theorem city (peace : Catalog.Entry → Prop)
    (well : Talmud.Person → Prop)
    (fromTo : Catalog.Entry → Catalog.Entry → Prop)
    (exile : fromTo Catalog.jerusalem Catalog.babylon)
    (stake : peace Catalog.babylon → well Catalog.israel) :
    fromTo Catalog.jerusalem Catalog.babylon ∧ (¬ well Catalog.israel → ¬ peace Catalog.babylon) := by
  grind

/-! Jer.29.8 Jer.29.9 Jer.29.10 Jer.28.1 Jer.28.2 Jer.28.3 | israel babylon hananiah-h2608a | Can the letter’s seventy years and the report of two years designate one deadline?
The letter warns Israel against uncommissioned dreams and gives a seventy-year horizon for Babylon. Hananias spoke of two. If a common endpoint is proposed for these counts, their beginnings must differ by sixty-eight years. The calculation leaves the actual starting dates open. -/
theorem horizons (start : Catalog.Entry → Nat)
    (claim : Talmud.Person → Nat)
    (warned : Talmud.Person → Prop)
    (letter : warned Catalog.israel) :
    warned Catalog.israel ∧ (start Catalog.babylon + 70 = claim Catalog.«hananiah-h2608a» + 2 ↔ claim Catalog.«hananiah-h2608a» = start Catalog.babylon + 68) := by
  exact ⟨letter,by omega⟩

/-! Jer.29.11 Jer.29.12 Jer.29.13 Jer.29.14 |  | Which failure of a search could challenge the promise?
Plans of peace, hearing prayer and renewed gathering accompany a condition on finding. A search with the whole heart followed by failure would contradict that condition. Mere failure without knowing the quality of the search does not establish a broken promise. -/
theorem seeking (seeks whole finds : Nat → Prop)
    (promise : ∀ x, seeks x ∧ whole x → finds x) : ∀ x, seeks x → ¬ finds x → ¬ whole x := by
  grind

/-! Jer.29.15 Jer.29.16 Jer.29.17 Jer.29.18 Jer.29.19 Jer.29.20 | david jerusalem babylon | Whose fate is described in the middle of the letter to the exiles?
The speakers in Babylon are told of the occupier of David’s throne and others who stayed behind. Then the address explicitly returns to those carried from Jerusalem. A letter can describe people outside its destination group. -/
theorem audience (carried : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (onThrone : Talmud.Person → Nat → Prop)
    (king : Nat)
    (office : onThrone Catalog.david king)
    (stayed : ¬ carried Catalog.jerusalem Catalog.babylon king) :
    ¬ ∀ i, onThrone Catalog.david i → carried Catalog.jerusalem Catalog.babylon i := by
  grind

/-! Jer.29.21 Jer.29.22 Jer.29.23 | israel judah babylon nebuchadnezzar ahab-h0256h kolaiah zedekiah-h6667k maaseiah-h4641y zedekiah | Who is named in the curse and who is named to identify them?
The word of Israel’s God delivers Achab son of Colias and Sedecias son of Maasias to Nabuchodonosor. The captives of Juda in Babylon cite the sons in the curse. The projection to accused persons must not select their fathers or the king of Juda. -/
theorem fathers :
    let audience := (Catalog.israel,Catalog.judah,Catalog.babylon,Catalog.nebuchadnezzar)
  let accused := [(Catalog.«ahab-h0256h»,Catalog.kolaiah),(Catalog.«zedekiah-h6667k»,Catalog.«maaseiah-h4641y»)]
  audience.2.2.1 = Catalog.babylon ∧ accused.map Prod.fst = [Catalog.«ahab-h0256h»,Catalog.«zedekiah-h6667k»] ∧ Catalog.zedekiah ∉ accused.map Prod.fst ∧ Catalog.kolaiah ∉ accused.map Prod.fst ∧ Catalog.«maaseiah-h4641y» ∉ accused.map Prod.fst := by
  decide

/-! Jer.29.24 Jer.29.25 Jer.29.26 Jer.29.27 Jer.29.28 Jer.29.29 | shemaiah-h8098y nehelamite zephaniah maaseiah jehoiada-h3077j israel jerusalem jeremiah babylon anathoth | How does the complaint about the prophet of Anathoth reach him?
Semeias the Nehelamite writes to Jerusalem about the letter sent to Babylon. He appeals to Sophonias son of Maasias, who succeeded Joiada. Sophonias reads the complaint to Jeremias. Following these two directed events brings the message to its subject. -/
theorem counterLetter (writes reads : Talmud.Person → Talmud.Person → Prop)
    (origin : Talmud.Person → Catalog.Entry → Prop)
    (kin replaces : Talmud.Person → Talmud.Person → Prop)
    (concerns : Talmud.Person → Catalog.Entry → Prop)
    (send : origin Catalog.«shemaiah-h8098y» Catalog.nehelamite ∧ writes Catalog.«shemaiah-h8098y» Catalog.zephaniah)
    (office : kin Catalog.zephaniah Catalog.maaseiah ∧ replaces Catalog.zephaniah Catalog.«jehoiada-h3077j»)
    (setting : concerns Catalog.israel Catalog.jerusalem ∧ concerns Catalog.jeremiah Catalog.babylon ∧ origin Catalog.jeremiah Catalog.anathoth)
    (heard : reads Catalog.zephaniah Catalog.jeremiah) :
    origin Catalog.«shemaiah-h8098y» Catalog.nehelamite ∧ concerns Catalog.israel Catalog.jerusalem ∧ concerns Catalog.jeremiah Catalog.babylon ∧ origin Catalog.jeremiah Catalog.anathoth ∧ ∃ p, writes Catalog.«shemaiah-h8098y» p ∧ kin p Catalog.maaseiah ∧ replaces p Catalog.«jehoiada-h3077j» ∧ reads p Catalog.jeremiah := by
  exact ⟨send.1,setting.1,setting.2.1,setting.2.2,Catalog.zephaniah,send.2,office.1,office.2,heard⟩

/-! Jer.29.30 Jer.29.31 Jer.29.32 | jeremiah shemaiah-h8098y nehelamite | What is the difference between being the subject of a word and being its commissioned bearer?
Jeremias receives the answer concerning Semeias the Nehelamite. Its charge denies that Semeias was sent. The route to the exiles therefore has distinct messenger and subject fields. -/
theorem withoutCommission (sent : Talmud.Person → Prop)
    (about : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (word : sent Catalog.jeremiah ∧ about Catalog.jeremiah Catalog.«shemaiah-h8098y» Catalog.nehelamite)
    (charge : ¬ sent Catalog.«shemaiah-h8098y») :
    about Catalog.jeremiah Catalog.«shemaiah-h8098y» Catalog.nehelamite ∧ Catalog.jeremiah ≠ Catalog.«shemaiah-h8098y» := by
  grind

/-! Jer.30.1 Jer.30.2 Jer.30.3 Jer.30.4 | jeremiah israel judah | What scope would be lost if the book preserved only the promise to one house?
Jeremias must write all the words given to him. Both Israel and Juda are named in the promise of return. An exhaustive record includes a word given for either house, even if the other house is absent from that particular address. -/
theorem book (word : Talmud.Person → Nat → Prop)
    (writes : Talmud.Person → Nat → Prop)
    (allWords : ∀ p n, word p n → writes Catalog.jeremiah n) :
    ∀ n, word Catalog.israel n ∨ word Catalog.judah n → writes Catalog.jeremiah n := by
  grind

/-! Jer.30.5 Jer.30.6 Jer.30.7 Jer.30.8 Jer.30.9 Jer.30.10 Jer.30.11 | israel david | What is promised to Jacob on a day expressly called unprecedented trouble?
The cry of fear comes before the breaking of the foreign yoke and service of David their king. Salvation out of trouble and measured correction can occur together. They defeat the inference from rescue to exemption from discipline. -/
theorem trouble (troubled saved corrected : Talmud.Person → Prop)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (day : troubled Catalog.israel ∧ saved Catalog.israel)
    (afterward : serves Catalog.israel Catalog.david ∧ corrected Catalog.israel) :
    serves Catalog.israel Catalog.david ∧ ¬ (∀ p, troubled p ∧ saved p → ¬ corrected p) := by
  grind

/-! Jer.30.12 Jer.30.13 Jer.30.14 Jer.30.15 Jer.30.16 Jer.30.17 | jerusalem | How can the wound called incurable be followed by a promise of healing?
No one seeks Sion or supplies medicines at the time of abandonment. The later promise to close the scar cannot be represented by extending that present absence of remedy to every future moment. -/
theorem scar (healed : Catalog.Entry → Nat → Prop)
    (abandoned restored : Nat)
    (wound : ¬ healed Catalog.jerusalem abandoned)
    (scar : healed Catalog.jerusalem restored) :
    abandoned ≠ restored ∧ ¬ ∀ n, ¬ healed Catalog.jerusalem n := by
  grind

/-! Jer.30.18 Jer.30.19 Jer.30.20 Jer.30.21 Jer.30.22 | israel | Why does the promise of a leader from within preclude an empty restored assembly?
The tents of Jacob and the city are restored. The people increase, their assembly endures and the ruler comes from them. An internal leader alone witnesses nonemptiness independently of the size of the increase. -/
theorem community (member leads : Talmud.Person → Nat → Prop)
    (native : ∃ x, member Catalog.israel x ∧ leads Catalog.israel x) :
    ¬ (∀ x, ¬ member Catalog.israel x) ∧ ∃ x, leads Catalog.israel x := by
  grind

end Bible.JeremiahYoke
