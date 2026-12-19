import Bible.Catalog

namespace Bible.EzekielGlory

/-! Ezk.8.1 Ezk.8.2 Ezk.8.3 Ezk.8.4 Ezk.8.5 Ezk.8.6 | judah israel jerusalem | Must the elders seated with the prophet have accompanied him to Jerusalem?
The elders of Juda are seated in his house on the fifth day of the sixth month of year six. A fiery figure and the spirit introduce Jerusalem in a vision. Israel’s glory is seen by the northern gate with its jealous image. Distinguishing a meeting from a vision leaves no necessary journey by the elders. -/
theorem vision (meeting : Talmud.Person → Prop)
    (sees : Talmud.Person → Catalog.Entry → Prop)
    (elders : meeting Catalog.judah)
    (glory : sees Catalog.israel Catalog.jerusalem) :
    ∃ travel : Talmud.Person → Catalog.Entry → Prop, meeting Catalog.judah ∧ sees Catalog.israel Catalog.jerusalem ∧ ¬ travel Catalog.judah Catalog.jerusalem := by
  exact ⟨fun _ _ => False,elders,glory,id⟩

/-! Ezk.8.7 Ezk.8.8 Ezk.8.9 Ezk.8.10 Ezk.8.11 Ezk.8.12 | jaazaniah-h2970h israel shaphan-h8227g | Is the private room beyond observation just because the images are behind a wall?
A hole leads to a door. Behind it the prophet sees Israel’s images and the censers of the elders, including Jezonias son of Saaphan. One identified participant seen in the room refutes any assertion that all its human activity is hidden from every witness. -/
theorem incense (elder son : Talmud.Person → Talmud.Person → Prop)
    (seen : Talmud.Person → Prop)
    (among : elder Catalog.«jaazaniah-h2970h» Catalog.israel)
    (family : son Catalog.«jaazaniah-h2970h» Catalog.«shaphan-h8227g»)
    (observed : seen Catalog.«jaazaniah-h2970h») :
    ∃ p, son p Catalog.«shaphan-h8227g» ∧ elder p Catalog.israel ∧ seen p := by
  exact ⟨_,family,among,observed⟩

/-! Ezk.8.13 Ezk.8.14 Ezk.8.15 Ezk.8.16 | tammuz | Which act is shown between the incense and the worship facing east?
Repeated turns lead first to the northern gate, where women mourn Adonis, indexed with Tammuz, then to the inner court, where about twenty-five face east with their backs to the temple. The sequence is exact even with an approximate number at the last station. -/
theorem courts (incense sunrise : Nat)
    (mourning : Catalog.Entry → Nat)
    (gate : incense < mourning Catalog.tammuz)
    (innerCourt : mourning Catalog.tammuz < sunrise) :
    incense + 2 ≤ sunrise ∧ mourning Catalog.tammuz ∈ List.range sunrise := by
  simp only [List.mem_range]
  omega

/-! Ezk.8.16 Ezk.8.17 Ezk.8.18 | judah | Does raising the volume of the later appeal cancel the verdict on Juda?
The inner court scene leads to an indictment of the land’s iniquity, renewed provocation and the branch. A loud cry is explicitly considered and denied a hearing. Once that conditional is in force, no instance of loudness guarantees a hearing. -/
theorem appeal (loud heard : Talmud.Person → Nat → Prop)
    (response : ∀ t, loud Catalog.judah t → ¬ heard Catalog.judah t)
    (cries : ∃ t, loud Catalog.judah t) :
    ¬ ∀ t, loud Catalog.judah t → heard Catalog.judah t := by
  grind

/-! Ezk.9.1 Ezk.9.2 Ezk.9.3 Ezk.9.4 Ezk.9.5 Ezk.9.6 | israel jerusalem thau-mark | Why does a mark placed before the visitation matter at the sanctuary itself?
Six armed men arrive from the northern gate. At the threshold the God of Israel sends the linen-clad writer through Jerusalem ahead of the others. Marking the mourners with Thau and sparing everyone marked compose into an exemption even where the judgement begins. -/
theorem thau (mourns : Catalog.Entry → Nat → Prop)
    (bears : Catalog.Entry → Nat → Prop)
    (touched : Nat → Prop)
    (sent : Talmud.Person → Catalog.Entry → Prop)
    (commission : sent Catalog.israel Catalog.jerusalem)
    (writer : ∀ p, mourns Catalog.jerusalem p → bears Catalog.«thau-mark» p)
    (order : ∀ p, bears Catalog.«thau-mark» p → ¬ touched p) :
    sent Catalog.israel Catalog.jerusalem ∧ ¬ ∃ p, mourns Catalog.jerusalem p ∧ touched p := by
  grind

/-! Ezk.9.7 Ezk.9.8 Ezk.9.9 Ezk.9.10 Ezk.9.11 | israel judah jerusalem | Does the writer’s report by itself settle the question about a remnant?
The courts are filled and the prophet asks about Israel’s remnant in Jerusalem. The reply names the wrong of Israel and Juda. The writer reports obedience. Execution of a universal marking order alone cannot establish that someone qualified to be marked. -/
theorem report (wrong : Talmud.Person → Prop)
    (reply : wrong Catalog.israel ∧ wrong Catalog.judah) :
    wrong Catalog.judah ∧ wrong Catalog.israel ∧ ∃ mourns marked : Catalog.Entry → Nat → Prop, (∀ p, mourns Catalog.jerusalem p → marked Catalog.jerusalem p) ∧ ¬ ∃ p, marked Catalog.jerusalem p := by
  exact ⟨reply.2,reply.1,fun _ _ => False,fun _ _ => False,by simp⟩

/-! Ezk.10.1 Ezk.10.2 Ezk.10.3 Ezk.10.4 Ezk.10.5 Ezk.10.6 Ezk.10.7 Ezk.10.8 |  | Where does the transfer of fire fall within the renewed vision of the throne?
Above the cherubim is the sapphire likeness. The order concerning the coals precedes the approach to the wheel. With cloud in the court, glory at the threshold and wings audible outside, a cherub’s hand passes fire to the man in linen. His departure follows receipt. The order to scatter it is distinct from the observed transfer. -/
theorem coals (command approach transfer departure : Nat)
    (events : command < approach ∧ approach < transfer ∧ transfer < departure) :
    command + 3 ≤ departure ∧ approach < departure := by
  omega

/-! Ezk.10.9 Ezk.10.10 Ezk.10.11 Ezk.10.12 Ezk.10.13 Ezk.10.14 Ezk.1.10 |  | Are the four written face labels identical in the two visions?
Four like wheels and the four directions accompany an enumeration beginning with cherub, then man, lion and eagle. The earlier series included ox. The two lists have three labels in common. This comparison concerns words and leaves the recognition of the creatures to the following verses. -/
theorem faces :
    let first := ["man","lion","ox","eagle"]
  let here := ["cherub","man","lion","eagle"]
  first.filter here.contains = ["man","lion","eagle"] ∧ first.length = here.length ∧ "ox" ∉ here := by
  decide

/-! Ezk.10.15 Ezk.10.16 Ezk.10.17 Ezk.10.20 Ezk.10.21 Ezk.10.22 | israel chebar | What can be transferred from the living creatures at Chobar once the prophet recognizes them?
The prophet identifies the cherubim under the God of Israel with the living creatures at Chobar. Their four wings and faces, straight motion and the accompanying rise of the wheels can consequently be predicated of the same subject despite the change in vocabulary. -/
theorem recognized (subject : Talmud.Person → Catalog.Entry → Nat)
    (cherubim : Nat)
    (faces wings : Nat → Nat)
    (rises followed : Nat → Prop)
    (identity : subject Catalog.israel Catalog.chebar = cherubim)
    (form : faces cherubim = 4 ∧ wings cherubim = 4)
    (motion : rises cherubim → followed cherubim) :
    let x := subject Catalog.israel Catalog.chebar
  faces x + wings x = 8 ∧ (rises x → followed x) := by
  grind

/-! Ezk.10.18 Ezk.10.19 Ezk.10.20 Ezk.9.3 | chebar israel | Does the glory stop at the threshold on its way to the eastern gate?
The glory of the God of Israel leaves the cherub for the threshold, moves from it to above the cherubim, and accompanies them to the east gate. The account then recalls Chobar. The threshold is an intermediate position in this itinerary, with two transitions still to come. -/
theorem eastGate (path : Talmud.Person → List String)
    (remembered : Catalog.Entry → Prop)
    (river : remembered Catalog.chebar)
    (route : path Catalog.israel = ["cherub","threshold","above cherubim","east gate"]) :
    remembered Catalog.chebar ∧ (path Catalog.israel).drop 2 = ["above cherubim","east gate"] := by
  rw [route]
  exact ⟨river,rfl⟩

/-! Ezk.8.11 Ezk.11.1 Ezk.11.2 Ezk.11.3 Ezk.11.4 | jaazaniah-h2970h shaphan-h8227g jaazaniah azzur pelatiah benaiah-h1141r | How do the two men called Jezonias differ in the record of the vision?
The incense scene identifies a son of Saaphan. The twenty-five at the eastern gate include a son of Azur and Pheltias son of Banaias. The latter group offers the counsel about building and the caldron. Comparing directory keys for both generations separates all three recorded pairs. -/
theorem twoJezonias :
    let incense := (Catalog.«jaazaniah-h2970h».slug,Catalog.«shaphan-h8227g».slug)
  let gate := [(Catalog.jaazaniah.slug,Catalog.azzur.slug),(Catalog.pelatiah.slug,Catalog.«benaiah-h1141r».slug)]
  incense.1 ∉ gate.map Prod.fst ∧ incense.2 ∉ gate.map Prod.snd ∧ (gate.map Prod.fst).Nodup := by
  decide

/-! Ezk.11.3 Ezk.11.4 Ezk.11.5 Ezk.11.6 Ezk.11.7 | israel | Who actually remains as the flesh in the caldron image?
The reply to Israel’s leaders takes over the image in their counsel and applies it to people slain in the city. The living speakers are to be taken out. If the flesh stays inside and the speakers leave, none of those speakers can keep the place they claimed in the image. -/
theorem caldron (leaders : Talmud.Person → Nat → Prop)
    (inside flesh : Nat → Prop)
    (expel : ∀ p, leaders Catalog.israel p → ¬ inside p)
    (image : ∀ p, flesh p → inside p) : ¬ ∃ p, leaders Catalog.israel p ∧ flesh p := by
  grind

/-! Ezk.11.8 Ezk.11.9 Ezk.11.10 Ezk.11.11 Ezk.11.12 | israel | What becomes of the proposed security of the city?
Fear of the sword is answered with sword, expulsion and delivery to strangers. Judgement at the borders of Israel is repeated with the failure to keep the ordinances. The journey to judgement requires passing beyond the protection claimed for the city. -/
theorem border (departure handover : Nat)
    (judgement : Talmud.Person → Nat)
    (sequenceOfEvents : departure < handover ∧ handover ≤ judgement Catalog.israel) :
    departure < judgement Catalog.israel ∧ judgement Catalog.israel - departure ≥ 1 := by
  omega

/-! Ezk.11.13 Ezk.11.14 Ezk.11.15 Ezk.11.16 Ezk.11.17 | pelatiah benaiah-h1141r jerusalem israel gentile | Does Pheltias’s death settle the question of the whole remnant?
The death of Pheltias son of Banaias prompts the question. People in Jerusalem claim the inheritance, yet a sanctuary among the Gentiles and a return to Israel are promised to the scattered. Given a returning survivor, the named death cannot establish the destruction of all. -/
theorem remnant (son : Talmud.Person → Talmud.Person → Prop)
    (dead : Talmud.Person → Prop)
    (excluded : Catalog.Entry → Talmud.Person → Prop)
    (returns : Catalog.Entry → Talmud.Person → Prop)
    (loss : son Catalog.pelatiah Catalog.«benaiah-h1141r» ∧ dead Catalog.pelatiah)
    (claim : excluded Catalog.jerusalem Catalog.israel)
    (promise : returns Catalog.gentile Catalog.israel)
    (living : returns Catalog.gentile Catalog.israel → ∃ p, ¬ dead p) :
    excluded Catalog.jerusalem Catalog.israel ∧ ∃ p, p ≠ Catalog.pelatiah ∧ ¬ dead p ∧ son Catalog.pelatiah Catalog.«benaiah-h1141r» := by
  grind

/-! Ezk.11.18 Ezk.11.19 Ezk.11.20 Ezk.11.21 |  | Which condition distinguishes the two paths described on return?
Removing abominations and receiving a new heart direct the people toward obedience and belonging. A heart following abominations meets recompense. If the two orientations exclude one another, the change of heart suffices to rule out the latter orientation. Physical presence alone supplies no such premise. -/
theorem heart (renewed obedient attached belongs repaid : Prop)
    (gift : renewed → obedient)
    (covenant : obedient → belongs)
    (incompatible : obedient → ¬ attached)
    (sentence : attached → repaid) :
     (renewed → belongs ∧ ¬ attached) ∧ (attached → repaid ∧ ¬ renewed) := by
  grind

/-! Ezk.11.22 Ezk.11.23 Ezk.11.24 Ezk.11.25 | israel chaldea | Which movement closes the vision and which precedes the report to the captives?
The glory of the God of Israel goes from the city to the mountain east of it. The spirit brings the prophet to the captives in Chaldea. The vision ends and he reports its words. Ordering the events keeps the two destinations distinct. -/
theorem returnVision (mountain : Talmud.Person → Nat)
    (returnTo : Catalog.Entry → Nat)
    (close report : Nat)
    (events : mountain Catalog.israel < returnTo Catalog.chaldea ∧ returnTo Catalog.chaldea ≤ close ∧ close < report) :
    mountain Catalog.israel + 2 ≤ report ∧ returnTo Catalog.chaldea < report := by
  omega

/-! Ezk.12.1 Ezk.12.2 Ezk.12.3 Ezk.12.4 Ezk.12.5 Ezk.12.6 Ezk.12.7 | israel | Why can the sign be performed before their eyes while the prophet himself cannot see the ground?
A rebellious house with eyes and ears watches baggage brought out by day and a passage through the wall by night. The covered face belongs to the bearer. The audience and bearer occupy different places in the relation of seeing. -/
theorem baggage (watches : Talmud.Person → Nat → Prop)
    (seesGround : Nat → Prop)
    (sign : ∃ t, watches Catalog.israel t ∧ ¬ seesGround t) :
    ¬ ∀ t, watches Catalog.israel t → seesGround t := by
  grind

/-! Ezk.12.8 Ezk.12.9 Ezk.12.10 Ezk.12.11 Ezk.12.12 Ezk.12.13 | israel jerusalem babylon chaldea | How can a prince be brought to Babylon without seeing it?
The question from Israel about the sign is answered in terms of the prince in Jerusalem. His covered face precedes capture in the net and arrival in Babylon in the land of the Chaldeans. Being present and seeing are separately predicated, so arrival supplies a counterexample to the claim that all arrivals involve sight. -/
theorem prince (asks : Talmud.Person → Prop)
    (fromCity arrived saw : Catalog.Entry → Prop)
    (within : Catalog.Entry → Catalog.Entry → Prop)
    (sign : asks Catalog.israel ∧ fromCity Catalog.jerusalem)
    (captivity : within Catalog.babylon Catalog.chaldea ∧ arrived Catalog.babylon ∧ ¬ saw Catalog.babylon) :
    asks Catalog.israel ∧ fromCity Catalog.jerusalem ∧ ∃ city, within city Catalog.chaldea ∧ arrived city ∧ ¬ saw city := by
  exact ⟨sign.1,sign.2,_,captivity⟩

/-! Ezk.12.14 Ezk.12.15 Ezk.12.16 |  | Why are a few preserved when the company is scattered?
Guards and troops are dispersed and pursued. A few escape sword, famine and pestilence to tell the nations of the abominations. Retaining one such witness is enough to show that dispersal does not silence the account everywhere. -/
theorem witnesses (spared : Nat → Prop)
    (tells : Nat → Nat → Prop)
    (few : ∃ p, spared p)
    (purpose : ∀ p, spared p → ∃ country, tells p country) :
    ∃ country p, spared p ∧ tells p country := by
  obtain ⟨p,h⟩ := few
  obtain ⟨c,k⟩ := purpose p h
  exact ⟨c,p,h,k⟩

/-! Ezk.12.17 Ezk.12.18 Ezk.12.19 Ezk.12.20 | jerusalem israel | How does the sign of anxious drinking relate the inhabited city to later desolation?
The prophet’s troubled bread and water anticipate the same distress for Jerusalem in the land of Israel. The cities are described as inhabited now and desolate later. If the population subsequently vanishes, at least one resident present at the sign is missing then. -/
theorem water (city : Catalog.Entry → Talmud.Person → Prop)
    (drinks remains : Catalog.Entry → Nat → Prop)
    (place : city Catalog.jerusalem Catalog.israel)
    (present : ∃ p, drinks Catalog.jerusalem p)
    (waste : ∀ p, ¬ remains Catalog.jerusalem p) :
    city Catalog.jerusalem Catalog.israel ∧ ∃ p, drinks Catalog.jerusalem p ∧ ¬ remains Catalog.jerusalem p := by
  grind

/-! Ezk.12.21 Ezk.12.22 Ezk.12.23 Ezk.12.24 Ezk.12.25 Ezk.12.26 Ezk.12.27 Ezk.12.28 | israel | How does a single fulfilment within the hearers’ days answer two objections in Israel?
One proverb says every vision fails, another removes the vision to distant times. A word fulfilled within the specified generation contradicts both universal objections. The argument uses the upper bound on its date as well as actual fulfilment. -/
theorem delay (promise : Talmud.Person → Nat → Prop)
    (fulfilled : Nat → Nat → Prop)
    (limit : Nat)
    (word : ∃ v d, promise Catalog.israel v ∧ fulfilled v d ∧ d ≤ limit) :
    ¬ (∀ v d, promise Catalog.israel v → ¬ fulfilled v d) ∧ ¬ (∀ v d, promise Catalog.israel v → fulfilled v d → limit < d) := by
  grind

end Bible.EzekielGlory
