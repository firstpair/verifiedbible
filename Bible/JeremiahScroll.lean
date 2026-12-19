import Bible.Catalog

namespace Bible.JeremiahScroll

/-! Jer.34.1 Jer.34.2 Jer.34.3 Jer.34.4 Jer.34.5 Jer.34.6 | nebuchadnezzar babylon jerusalem jeremiah israel zedekiah judah | Why does the warning of capture to Sedecias leave room for a death in peace?
Nabuchodonosor of Babylon attacks Jerusalem. Jeremias brings the king of Juda a word in the name of Israel’s God predicting personal capture and exile while denying a death by sword. The object of the first prediction is also the subject of the denial. -/
theorem sword (attacks : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (speaks : Talmud.Person → Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (taken : Talmud.Person → Catalog.Entry → Prop)
    (sword : Talmud.Person → Prop)
    (siege : attacks Catalog.nebuchadnezzar Catalog.babylon Catalog.jerusalem)
    (word : speaks Catalog.jeremiah Catalog.israel Catalog.zedekiah Catalog.judah)
    (terms : taken Catalog.zedekiah Catalog.babylon ∧ ¬ sword Catalog.zedekiah) :
    attacks Catalog.nebuchadnezzar Catalog.babylon Catalog.jerusalem ∧ speaks Catalog.jeremiah Catalog.israel Catalog.zedekiah Catalog.judah ∧ ¬ (∀ k, taken k Catalog.babylon → sword k) := by
  grind

/-! Jer.34.6 Jer.34.7 | judah lachish azekah babylon jerusalem | Which fortified places besides the capital are named as still resisting?
The message is delivered to Sedecias in Jerusalem. The army of Babylon fights also against the remaining fenced cities of Juda. Lachis and Azecha give two distinct entries in that class independently of Jerusalem’s status. -/
theorem fortresses (remaining : Talmud.Person → Catalog.Entry → Prop)
    (fights : Catalog.Entry → Catalog.Entry → Prop)
    (named : remaining Catalog.judah Catalog.lachish ∧ remaining Catalog.judah Catalog.azekah)
    (city : fights Catalog.babylon Catalog.jerusalem)
    (allTowns : ∀ c, remaining Catalog.judah c → fights Catalog.babylon c) :
    fights Catalog.babylon Catalog.jerusalem ∧ fights Catalog.babylon Catalog.lachish ∧ fights Catalog.babylon Catalog.azekah ∧ Catalog.lachish ≠ Catalog.azekah := by
  exact ⟨city,allTowns _ named.1,allTowns _ named.2,by decide⟩

/-! Jer.34.8 Jer.34.9 Jer.34.10 Jer.34.11 Jer.34.12 | jeremiah zedekiah jerusalem judah hebrews | Which event turns an initial act of obedience into a breach?
After the proclamation of Sedecias in Jerusalem, the word comes to Jeremias. Hebrew men and women of Juda are released and then forced back into service. One re-enslavement defeats a claim that liberty continued after the proclamation. -/
theorem liberty (message : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (brother : Talmud.Person → Catalog.Entry → Nat → Prop)
    (free : Nat → Nat → Prop)
    (x a b : Nat)
    (word : message Catalog.jeremiah Catalog.zedekiah Catalog.jerusalem)
    (person : brother Catalog.judah Catalog.hebrews x)
    (reversal : free x a ∧ a < b ∧ ¬ free x b) :
    message Catalog.jeremiah Catalog.zedekiah Catalog.jerusalem ∧ ¬ (∀ i t, brother Catalog.judah Catalog.hebrews i → a ≤ t → free i t) := by
  grind

/-! Jer.34.13 Jer.34.14 Jer.34.15 Jer.34.16 | israel egypt hebrews | How do the six years of service relate to entry into a seventh year?
The covenant with Israel on coming out of Egypt calls for the release of a Hebrew brother after six years served. Numbering the first service year one, the next ordinal after six complete years is seven. Returning the person to service would extend the original period. -/
theorem sixYears (fromLand : Talmud.Person → Catalog.Entry → Prop)
    (served : Catalog.Entry → Nat)
    (exodus : fromLand Catalog.israel Catalog.egypt)
    (term : served Catalog.hebrews = 6) :
    fromLand Catalog.israel Catalog.egypt ∧ served Catalog.hebrews + 1 = 7 ∧ ∀ n, 0 < n → served Catalog.hebrews + n > 6 := by
  grind

/-! Jer.34.17 Jer.34.18 Jer.34.19 Jer.34.20 | judah jerusalem | What does passage between the parts of the calf establish?
Officials of Juda and Jerusalem figure among those who passed between the pieces. Those transgressing the covenant are delivered to enemies in the reversal of the proclamation of liberty. Participation in the rite alone cannot be a guarantee of immunity. -/
theorem halves (passed breaks handed : String → Prop)
    (ritual : passed Catalog.judah.slug ∧ passed Catalog.jerusalem.slug)
    (sentence : ∀ x, passed x → breaks x → handed x) :
    breaks Catalog.judah.slug ∨ breaks Catalog.jerusalem.slug → ¬ (∀ x, passed x → ¬ handed x) := by
  grind

/-! Jer.34.21 Jer.34.22 | babylon zedekiah judah | Is the withdrawal of the army equivalent to deliverance from it?
The adversary to whom Sedecias and the princes of Juda are to be handed over is the army of Babylon that has already gone away. An order to return distinguishes a temporary absence from permanent departure. -/
theorem withdrawal (gone back : Catalog.Entry → Nat)
    (falls : Talmud.Person → Nat)
    (order : gone Catalog.babylon < back Catalog.babylon)
    (capture : back Catalog.babylon ≤ falls Catalog.zedekiah ∧ back Catalog.babylon ≤ falls Catalog.judah) :
    gone Catalog.babylon < falls Catalog.zedekiah ∧ gone Catalog.babylon < falls Catalog.judah := by
  omega

/-! Jer.35.1 Jer.35.2 Jer.35.3 | jeremiah rechab jehoiakim josiah judah jaazaniah-h2970g jeremiah-h3414n habazziniah | Which Jeremias leads the family into the house and which is named in its genealogy?
In the reign of Joakim son of Josias in Juda, the prophet summons the house of Rechab. Within it Jezonias is son of another Jeremias, son of Habsanias. The two name keys have different positions and distinct identifiers. -/
theorem twoJeremiahs :
    let mission := (Catalog.jeremiah,Catalog.rechab,(Catalog.jehoiakim,Catalog.josiah,Catalog.judah))
  let line := [Catalog.«jaazaniah-h2970g»,Catalog.«jeremiah-h3414n»,Catalog.habazziniah]
  line[1]? = some Catalog.«jeremiah-h3414n» ∧ mission.1 ∉ line ∧ mission.1.slug ≠ Catalog.«jeremiah-h3414n».slug := by
  decide

/-! Jer.35.4 Jer.35.5 | maaseiah-h4641z shallum-h7967s hanan-h2605o igdaliah rechab | How do the two patronymics locate the chamber where the wine is offered?
The sons of Hanan son of Jegedelias have the upper chamber. The room below belongs to Maasias son of Sellum. The house of Rechab is brought into the first room. A strictly lower floor excludes the second as the meeting place. -/
theorem rooms (floor : Talmud.Person → Talmud.Person → Nat)
    (meets : Talmud.Person → Nat)
    (above : floor Catalog.«maaseiah-h4641z» Catalog.«shallum-h7967s» < floor Catalog.«hanan-h2605o» Catalog.igdaliah)
    (room : meets Catalog.rechab = floor Catalog.«hanan-h2605o» Catalog.igdaliah) :
    meets Catalog.rechab ≠ floor Catalog.«maaseiah-h4641z» Catalog.«shallum-h7967s» := by
  omega

/-! Jer.35.6 Jer.35.7 Jer.35.8 Jer.35.9 Jer.35.10 | jonadab rechab | What is included in the family’s report of obedience beyond refusing one cup?
Jonadab son of Rechab enjoins a way of life spanning generations. The household reports abstention by adults and children, tent dwelling and absence of vineyards. A child belonging to the household falls under more than the single test in the chamber. -/
theorem tents (son : Talmud.Person → Talmud.Person → Prop)
    (house : Talmud.Person → Nat → Prop)
    (wine vineyard tent : Nat → Prop)
    (line : son Catalog.jonadab Catalog.rechab)
    (answer : ∀ i, house Catalog.jonadab i → ¬ wine i ∧ ¬ vineyard i ∧ tent i) :
    son Catalog.jonadab Catalog.rechab ∧ ¬ ∃ i, house Catalog.jonadab i ∧ (wine i ∨ vineyard i ∨ ¬ tent i) := by
  grind

/-! Jer.35.10 Jer.35.11 | nebuchadnezzar babylon chaldea syria jerusalem | Does entering Jerusalem for refuge require that the family built a house there?
They explain the move by the advance of Nabuchodonosor of Babylon and fear of the Chaldean and Syrian forces. Entering the city and building there are different acts. The report of refuge is consistent with continued abstention from building. -/
theorem refuge (advance : Talmud.Person → Catalog.Entry → Prop)
    (fears enters builds : Catalog.Entry → Prop)
    (danger : advance Catalog.nebuchadnezzar Catalog.babylon ∧ fears Catalog.chaldea ∧ fears Catalog.syria)
    (refuge : enters Catalog.jerusalem ∧ ¬ builds Catalog.jerusalem) :
    advance Catalog.nebuchadnezzar Catalog.babylon ∧ fears Catalog.chaldea ∧ fears Catalog.syria ∧ ¬ (∀ c, enters c → builds c) := by
  grind

/-! Jer.35.12 Jer.35.13 Jer.35.14 Jer.35.15 Jer.35.16 Jer.35.17 | jeremiah judah jerusalem rechab jonadab israel | What comparison is the prophet instructed to make in Juda and Jerusalem?
Jeremias contrasts the descendants’ fidelity to Jonadab son of Rechab with the failure of his audience to hear repeated messages in the name of Israel’s God. The first family’s response supplies a positive case of heeding a command across generations. -/
theorem contrast (speaks : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (heeds : Talmud.Person → Talmud.Person → Prop)
    (task : speaks Catalog.jeremiah Catalog.judah Catalog.jerusalem)
    (family : heeds Catalog.rechab Catalog.jonadab)
    (charge : ¬ heeds Catalog.judah Catalog.israel) :
    speaks Catalog.jeremiah Catalog.judah Catalog.jerusalem ∧ ∃ a b c d, heeds a b ∧ ¬ heeds c d := by
  exact ⟨task,Catalog.rechab,Catalog.jonadab,Catalog.judah,Catalog.israel,family,charge⟩

/-! Jer.35.18 Jer.35.19 | jeremiah israel jonadab rechab | Does the promise to the house of Rechab require one undying descendant?
Jeremias speaks in Israel’s name of a man from the line of Jonadab standing at every time. The order of the quantifiers allows a succession. Let each numbered descendant serve only at the time of the same number. -/
theorem successive (declares : Talmud.Person → Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (message : declares Catalog.jeremiah Catalog.israel Catalog.jonadab Catalog.rechab) :
    declares Catalog.jeremiah Catalog.israel Catalog.jonadab Catalog.rechab ∧ ∃ stands : Nat → Nat → Prop, (∀ t, ∃ p, stands p t) ∧ ¬ ∃ p, ∀ t, stands p t := by
  refine ⟨message,fun p t => p = t,fun t => ⟨t,rfl⟩,?_⟩
  rintro ⟨p,h⟩
  have := h (p+1)
  omega

/-! Jer.36.1 Jer.36.2 Jer.36.3 Jer.36.4 | jehoiakim josiah baruch neriah jeremiah israel judah | How far back must the roll written in Joakim’s fourth year reach?
Jeremias is to include all the words spoken since Josias concerning Israel, Juda and the nations. Baruch son of Nerias writes from dictation. Under that commission a qualifying word from the earlier reign must survive the change of king. -/
theorem dictation (son : Talmud.Person → Talmud.Person → Prop)
    (word : Talmud.Person → Talmud.Person → Talmud.Person → Nat → Prop)
    (writes : Talmud.Person → Talmud.Person → Nat → Prop)
    (line : son Catalog.jehoiakim Catalog.josiah ∧ son Catalog.baruch Catalog.neriah)
    (command : ∀ p i, word Catalog.jeremiah Catalog.josiah p i → writes Catalog.baruch Catalog.jehoiakim i) :
    son Catalog.jehoiakim Catalog.josiah ∧ son Catalog.baruch Catalog.neriah ∧ ∀ i, word Catalog.jeremiah Catalog.josiah Catalog.israel i ∨ word Catalog.jeremiah Catalog.josiah Catalog.judah i → writes Catalog.baruch Catalog.jehoiakim i := by
  grind

/-! Jer.36.4 Jer.36.5 Jer.36.6 Jer.36.7 Jer.36.8 | jeremiah baruch neriah judah | Does the confinement of Jeremias prevent a public hearing of his words?
Jeremias cannot enter. The scroll taken down by Baruch son of Nerias can be read to Juda by Baruch instead. Thus identifying the speaker of the words with the person required to enter would wrongly rule out the reported reading. -/
theorem reader (canEnter : Talmud.Person → Prop)
    (readsFor : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (barred : ¬ canEnter Catalog.jeremiah)
    (substitute : son Catalog.baruch Catalog.neriah ∧ canEnter Catalog.baruch ∧ readsFor Catalog.baruch Catalog.jeremiah Catalog.judah) :
    ∃ r, son r Catalog.neriah ∧ canEnter r ∧ readsFor r Catalog.jeremiah Catalog.judah ∧ r ≠ Catalog.jeremiah := by
  grind

/-! Jer.36.9 Jer.36.10 Jer.36.11 | jehoiakim josiah judah jerusalem baruch jeremiah new-gate micaiah-h4321h gemariah shaphan | How does the public reading reach the next hearer?
In the ninth month of Joakim son of Josias’s fifth year a fast draws Juda to Jerusalem. The reading of Jeremias by Baruch is at the new gate in the chamber of Gamarias. The hearer Micheas is the chamber owner’s son. Here the family chain reaches Saphan in two steps. -/
theorem fast (father : Talmud.Person → Talmud.Person)
    (reads : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (gathers : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (date : father Catalog.jehoiakim = Catalog.josiah ∧ gathers Catalog.jehoiakim Catalog.judah Catalog.jerusalem)
    (event : reads Catalog.baruch Catalog.jeremiah Catalog.«new-gate»)
    (line : father Catalog.«micaiah-h4321h» = Catalog.gemariah ∧ father Catalog.gemariah = Catalog.shaphan) :
    father Catalog.jehoiakim = Catalog.josiah ∧ gathers Catalog.jehoiakim Catalog.judah Catalog.jerusalem ∧ reads Catalog.baruch Catalog.jeremiah Catalog.«new-gate» ∧ father (father Catalog.«micaiah-h4321h») = Catalog.shaphan := by
  grind

/-! Jer.36.11 Jer.36.12 Jer.36.13 Jer.36.25 | micaiah-h4321h baruch elishama-h0476l delaiah-h1806k shemaiah-h8098z elnathan achbor gemariah shaphan zedekiah-h6667l hananiah-h2608m | Which men present for the report later oppose burning the scroll?
Micheas recounts the reading by Baruch in the secretary’s chamber. Of the named officials, Dalaias, Elnathan and Gamarias are later named as pleading with the king. Filtering the earlier list preserves its order, which differs from the order of the plea. -/
theorem officers :
    let report := (Catalog.«micaiah-h4321h»,Catalog.baruch,Catalog.«elishama-h0476l»)
  let officials := [(Catalog.«delaiah-h1806k»,Catalog.«shemaiah-h8098z»),(Catalog.elnathan,Catalog.achbor),(Catalog.gemariah,Catalog.shaphan),(Catalog.«zedekiah-h6667l»,Catalog.«hananiah-h2608m»)]
  let plea := [Catalog.elnathan.slug,Catalog.«delaiah-h1806k».slug,Catalog.gemariah.slug]
  report.2.2 = Catalog.«elishama-h0476l» ∧ (officials.map Prod.fst).filter (fun p => plea.contains p.slug) = [Catalog.«delaiah-h1806k»,Catalog.elnathan,Catalog.gemariah] := by
  decide

/-! Jer.36.14 Jer.36.15 Jer.36.16 | jehudi nethaniah-h5418j shelemiah-h8018k cushi baruch neriah | What separates the messenger’s genealogy from that of the reader he fetches?
Judi descends through Nathanias and Selemias from Chusi. He summons Baruch son of Nerias. The second reading before the princes is by Baruch. Reversing the summons would make the wrong man its recipient. -/
theorem summons :
    let message := ([Catalog.jehudi,Catalog.«nethaniah-h5418j»,Catalog.«shelemiah-h8018k»,Catalog.cushi],[Catalog.baruch,Catalog.neriah])
  message.1.head? = some Catalog.jehudi ∧ message.2.head? = some Catalog.baruch ∧ message.1.head? ≠ message.2.head? := by
  decide

/-! Jer.36.17 Jer.36.18 Jer.36.19 Jer.36.20 Jer.36.21 | baruch jeremiah jehudi elishama-h0476l | Who can deliver the original when the scribe and prophet are told to hide?
Baruch explains that he used ink as Jeremias dictated. Their hiding is followed by retrieval of the deposited roll from Elisama’s chamber by Judi. The retrieval chain can therefore be complete even if neither author is present at court. -/
theorem custodian (hidden : Talmud.Person → Prop)
    (retrieves : Talmud.Person → Talmud.Person → Prop)
    (advice : hidden Catalog.baruch ∧ hidden Catalog.jeremiah)
    (order : retrieves Catalog.jehudi Catalog.«elishama-h0476l») :
    hidden Catalog.baruch ∧ hidden Catalog.jeremiah ∧ ∃ p, retrieves p Catalog.«elishama-h0476l» ∧ p ≠ Catalog.baruch ∧ p ≠ Catalog.jeremiah := by
  exact ⟨advice.1,advice.2,Catalog.jehudi,order,by decide,by decide⟩

/-! Jer.36.21 Jer.36.22 Jer.36.23 Jer.36.24 Jer.36.25 | jehudi | What numerical information about the cutting is supplied by three or four pages?
Judi reads from the retrieved roll in the winter house. The fire consumes it despite the officials’ plea. For any number of complete sections read in groups of three or four, the count lies between those multiples. No exact number of sections follows. -/
theorem knife (pages : Talmud.Person → Nat)
    (threes fours : Nat)
    (count : pages Catalog.jehudi = 3*threes + 4*fours) :
    3*(threes+fours) ≤ pages Catalog.jehudi ∧ pages Catalog.jehudi ≤ 4*(threes+fours) := by
  omega

/-! Jer.36.26 | jerahmeel-h3396i hammelech seraiah-h8304m azriel-h5837i shelemiah-h8018l abdeel baruch jeremiah | Which two people were sought by three officers?
Jeremiel, Saraias and Selemias are named with their fathers. The order concerns Baruch and Jeremias. The account reports them hidden. The names in the officer column and the targets are disjoint in the directory. -/
theorem warrant :
    let agents := [(Catalog.«jerahmeel-h3396i»,Catalog.hammelech),(Catalog.«seraiah-h8304m»,Catalog.«azriel-h5837i»),(Catalog.«shelemiah-h8018l»,Catalog.abdeel)]
  let sought := [Catalog.baruch,Catalog.jeremiah]
  agents.length = 3 ∧ sought.length = 2 ∧ (agents.map Prod.fst).all (fun p => !(sought.map (fun q => q.slug)).contains p.slug) = true := by
  decide

/-! Jer.36.27 Jer.36.28 Jer.36.29 Jer.36.30 Jer.36.31 | jehoiakim babylon jeremiah baruch judah david jerusalem | What remains in the new instruction after the king objects to the Babylonian warning?
Jeremias and Baruch must restore the earlier words. Joakim of Juda had objected to the king of Babylon coming. Adding judgment on David’s throne and on Jerusalem cannot erase an earlier item if each former word is copied. -/
theorem ashes (copies : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (opposes : Talmud.Person → Catalog.Entry → Prop)
    (judgment : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (objection : opposes Catalog.jehoiakim Catalog.babylon)
    (restore : ∀ c, opposes Catalog.jehoiakim c → copies Catalog.jeremiah Catalog.baruch c)
    (added : judgment Catalog.judah Catalog.david Catalog.jerusalem) :
    copies Catalog.jeremiah Catalog.baruch Catalog.babylon ∧ judgment Catalog.judah Catalog.david Catalog.jerusalem := by
  grind

/-! Jer.36.27 Jer.36.28 Jer.36.32 | jehoiakim judah jeremiah baruch neriah | Can restoration be complete if the new roll is longer?
Joakim king of Juda has burned the roll. Baruch son of Nerias takes dictation from Jeremias again. Under a model placing the additional words after the old ones, the original can be recovered as an initial segment and the length still grows. -/
theorem longer (burns : Talmud.Person → Talmud.Person → Prop)
    (dictates : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (event : burns Catalog.jehoiakim Catalog.judah ∧ dictates Catalog.jeremiah Catalog.baruch Catalog.neriah)
    (old more : List String)
    (added : 0 < more.length) :
    burns Catalog.jehoiakim Catalog.judah ∧ dictates Catalog.jeremiah Catalog.baruch Catalog.neriah ∧ (old ++ more).take old.length = old ∧ old.length < (old ++ more).length := by
  simp [event.1,event.2,added]

/-! Jer.37.1 Jer.37.2 Jer.37.3 | nebuchadnezzar babylon judah jehoiachin jehoiakim zedekiah josiah jehucal shelemiah zephaniah maaseiah jeremiah | Who succeeds whom, and who is asked to pray?
Nabuchodonosor of Babylon sets Sedecias son of Josias over Juda in place of Jechonias son of Joakim. The new king sends Juchal and Sophonias to Jeremias. The request for prayer does not reverse the earlier statement of disobedience. -/
theorem succession :
    let appointment := (Catalog.nebuchadnezzar,Catalog.babylon,Catalog.judah,(Catalog.jehoiachin,Catalog.jehoiakim),(Catalog.zedekiah,Catalog.josiah))
  let mission := (Catalog.zedekiah,[(Catalog.jehucal,Catalog.shelemiah),(Catalog.zephaniah,Catalog.maaseiah)],Catalog.jeremiah)
  appointment.2.2.2.2.1 = mission.1 ∧ mission.2.1.length = 2 ∧ mission.2.2 ≠ mission.1 := by
  decide

/-! Jer.37.4 Jer.37.5 Jer.37.6 Jer.37.7 | jeremiah chaldea jerusalem israel judah hophra egypt | What changes after the arrival of the Egyptian army?
While Jeremias still walks free the Chaldeans withdraw from Jerusalem on hearing of Pharaoh’s force. The reply to Juda in the name of Israel’s God sends Pharaoh back to Egypt and predicts a return of the besiegers. Their earlier absence cannot be permanent. -/
theorem relief (free : Talmud.Person → Prop)
    (present : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (returns : Talmud.Person → Catalog.Entry → Prop)
    (reply : Talmud.Person → Talmud.Person → Prop)
    (now later : Nat)
    (pause : free Catalog.jeremiah ∧ ¬ present Catalog.chaldea Catalog.jerusalem now)
    (word : reply Catalog.israel Catalog.judah ∧ returns Catalog.hophra Catalog.egypt)
    (renewed : present Catalog.chaldea Catalog.jerusalem later) :
    free Catalog.jeremiah ∧ reply Catalog.israel Catalog.judah ∧ returns Catalog.hophra Catalog.egypt ∧ now ≠ later := by
  grind

/-! Jer.37.8 Jer.37.9 Jer.37.10 | chaldea hophra jerusalem | Does defeating the main force suffice to remove the danger of fire?
The warning contemplates even wounded Chaldeans rising from tents. The temporary withdrawal because of Pharaoh does not answer that case. Under the warning, one survivor with the stipulated capacity is enough to defeat the safety inference. -/
theorem wounded (withdraws : Catalog.Entry → Talmud.Person → Prop)
    (wounded : Catalog.Entry → Nat → Prop)
    (burns : Catalog.Entry → Prop)
    (pause : withdraws Catalog.chaldea Catalog.hophra)
    (threat : ∀ x, wounded Catalog.chaldea x → burns Catalog.jerusalem) :
     (∃ x, wounded Catalog.chaldea x) → ¬ (withdraws Catalog.chaldea Catalog.hophra → ¬ burns Catalog.jerusalem) := by
  grind

/-! Jer.37.11 Jer.37.12 Jer.37.13 | irijah shelemiah-h8018n hananiah-h2608n jeremiah jerusalem benjamin benjamin-gate chaldea | Why can an arrest at the gate leave the destination disputed?
Jeremias departs Jerusalem for Benjamin. Jerias son of Selemias son of Hananias accuses him at the Benjamin gate of departing for the Chaldeans. Keeping the accusation and itinerary in separate fields records the denial faithfully. -/
theorem gate (father : Talmud.Person → Talmud.Person)
    (route : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (accuses : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (deserts : Talmud.Person → Catalog.Entry → Prop)
    (line : father Catalog.irijah = Catalog.«shelemiah-h8018n» ∧ father Catalog.«shelemiah-h8018n» = Catalog.«hananiah-h2608n»)
    (journey : route Catalog.jeremiah Catalog.jerusalem Catalog.benjamin)
    (claim : accuses Catalog.irijah Catalog.jeremiah Catalog.«benjamin-gate» Catalog.chaldea)
    (reply : ¬ deserts Catalog.jeremiah Catalog.chaldea) :
    father (father Catalog.irijah) = Catalog.«hananiah-h2608n» ∧ route Catalog.jeremiah Catalog.jerusalem Catalog.benjamin ∧ ¬ (∀ a p g c, accuses a p g c → deserts p c) := by
  grind

/-! Jer.37.14 Jer.37.15 Jer.37.16 Jer.37.17 Jer.37.18 Jer.37.19 | jeremiah jonathan-h3083n zedekiah babylon | Which part of the prediction does the private audience leave unchanged?
After many days in Jonathan’s house Jeremias answers Sedecias in secret. The announced delivery to Babylon conflicts with the earlier prophets’ assurance, even as the prisoner asks not to go back. The two claims cannot both be right about that destination. -/
theorem secret (heldBy asks : Talmud.Person → Talmud.Person → Prop)
    (fallsTo : Talmud.Person → Catalog.Entry → Prop)
    (record : heldBy Catalog.jeremiah Catalog.«jonathan-h3083n» ∧ asks Catalog.zedekiah Catalog.jeremiah)
    (reply : fallsTo Catalog.zedekiah Catalog.babylon) :
    heldBy Catalog.jeremiah Catalog.«jonathan-h3083n» ∧ asks Catalog.zedekiah Catalog.jeremiah ∧ ¬ (∀ k, ¬ fallsTo k Catalog.babylon) := by
  grind

/-! Jer.37.19 Jer.37.20 | zedekiah jeremiah | How far does the daily bread order extend?
Sedecias transfers Jeremias to the prison entrance. One piece per day is ordered until the city’s bread is exhausted. In a model where this is the only withdrawal, serving one on each of the first days cannot exceed the initial stock. Other claimants can shorten that time. -/
theorem ration (orders : Talmud.Person → Talmud.Person → Prop)
    (stock days left : Nat)
    (decree : orders Catalog.zedekiah Catalog.jeremiah)
    (account : days + left = stock) :
    orders Catalog.zedekiah Catalog.jeremiah ∧ days ≤ stock ∧ (left = 0 ↔ days = stock) := by
  grind

end Bible.JeremiahScroll
