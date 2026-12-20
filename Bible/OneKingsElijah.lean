import Bible.Catalog

namespace Bible.OneKingsElijah

-- What passed before Elias on Horeb, and where the Lord was (19:11–12).
def passing : List (String × Bool) :=
  [("a great and strong wind", false), ("an earthquake", false), ("a fire", false), ("the whistling of a gentle air", true)]

/-! 1Ki.17.1 1Ki.17.2 1Ki.17.3 1Ki.17.4 1Ki.17.5 1Ki.17.6 1Ki.17.7 | elijah tishbe gilead ahab israel cherith jordan | Who fed Elias at the torrent?
Elias of Thesbe in Galaad announces the drought to Achab. At Carith opposite the Jordan he drinks from the torrent. Ravens bring bread and meat twice a day. The brook then dries up. -/
theorem ravens (fromPlace : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (warns : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (drinksAt : Talmud.Person → Catalog.Entry)
    (opposite : Catalog.Entry → Catalog.Entry)
    (food : Talmud.Person → Bool → List String)
    (dry : Catalog.Entry → Prop)
    (origin : fromPlace Catalog.elijah = (Catalog.tishbe,Catalog.gilead))
    (warning : warns Catalog.elijah Catalog.ahab Catalog.israel)
    (brook : drinksAt Catalog.elijah = Catalog.cherith ∧ opposite Catalog.cherith = Catalog.jordan)
    (ravens : ∀ morning, food Catalog.elijah morning = ["bread","meat"])
    (later : dry Catalog.cherith) :
    (∃ p, fromPlace p = (Catalog.tishbe,Catalog.gilead) ∧ warns p Catalog.ahab Catalog.israel ∧ opposite (drinksAt p) = Catalog.jordan ∧ dry (drinksAt p)) ∧ (food Catalog.elijah true ++ food Catalog.elijah false).length = 4 := by
  rw [ravens,ravens]
  exact ⟨⟨_,origin,warning,by rw [brook.1,brook.2],by rw [brook.1]; exact later⟩,rfl⟩

/-! 1Ki.17.8 1Ki.17.9 1Ki.17.10 1Ki.17.11 1Ki.17.12 | elijah zarephath widow-zarephath sidon | What had the widow left?
At the gate of Sarephta of Sidon, Elias meets the widow. She has a handful of meal, a little oil and two sticks, but no loaf. The ingredients are distinct from bread already made. -/
theorem handful (sent home : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (goods : Talmud.Person → List String)
    (sticks : Talmud.Person → Nat)
    (order : sent Catalog.elijah = Catalog.zarephath)
    (resident : home Catalog.«widow-zarephath» = Catalog.zarephath ∧ region Catalog.zarephath = Catalog.sidon)
    (stock : goods Catalog.«widow-zarephath» = ["meal","oil"] ∧ sticks Catalog.«widow-zarephath» = 2) :
    sent Catalog.elijah = home Catalog.«widow-zarephath» ∧ region (sent Catalog.elijah) = Catalog.sidon ∧ "bread" ∉ goods Catalog.«widow-zarephath» ∧ (goods Catalog.«widow-zarephath»).length = sticks Catalog.«widow-zarephath» := by
  rw [order,resident.1,resident.2,stock.1,stock.2]
  decide

/-! 1Ki.17.13 1Ki.17.14 1Ki.17.15 1Ki.17.16 | elijah israel | Did the meal waste?
The promise voiced by Elias concerns the persistence of meal and oil until rain returns. It requires no constant quantity in the jar, only that the supplies last. -/
theorem wasted (speaks : Talmud.Person → Talmud.Person → Prop)
    (meal oil : Nat → Nat)
    (rain : Nat)
    (word : speaks Catalog.elijah Catalog.israel)
    (promise : speaks Catalog.elijah Catalog.israel → ∀ day < rain, 0 < meal day ∧ 0 < oil day) :
    ¬ ∃ day < rain, meal day = 0 ∨ oil day = 0 := by
  rintro ⟨day,d,h⟩
  obtain ⟨m,o⟩ := promise word day d
  omega

/-! 1Ki.17.17 1Ki.17.18 1Ki.17.19 1Ki.17.20 1Ki.17.21 | widow-zarephath elijah | How did Elias pray over the child?
The son of the widow falls ill. Elias takes him upstairs and stretches himself upon the child three times. The three actions concern one and the same child. -/
theorem threeTimes (son : Talmud.Person → Nat)
    (prays : Talmud.Person → List Nat)
    (child : Nat)
    (boy : son Catalog.«widow-zarephath» = child)
    (acts : prays Catalog.elijah = [child,child,child]) :
    (prays Catalog.elijah).length = 3 ∧ ∀ p ∈ prays Catalog.elijah, p = son Catalog.«widow-zarephath» := by
  rw [acts,boy]
  simp

/-! 1Ki.17.22 1Ki.17.23 1Ki.17.24 | widow-zarephath elijah | What did the widow then know?
Elias returns the living child to his mother. She takes his restoration as grounds to recognize the truth of the word of the Lord in the prophet’s mouth. -/
theorem knew (sonAlive : Talmud.Person → Prop)
    (returns trusts : Talmud.Person → Talmud.Person → Prop)
    (life : sonAlive Catalog.«widow-zarephath»)
    (given : returns Catalog.elijah Catalog.«widow-zarephath»)
    (response : ∀ p, returns Catalog.elijah p → sonAlive p → trusts p Catalog.elijah) :
    ∃ p, returns Catalog.elijah p ∧ trusts p Catalog.elijah := by
  exact ⟨_,given,response _ given life⟩

/-! 1Ki.18.1 1Ki.18.2 1Ki.18.3 1Ki.18.4 1Ki.18.5 1Ki.18.6 | obadiah jezebel samaria ahab elijah | Whom did Abdias hide?
During the famine at Samaria Abdias hides a hundred prophets from Jezabel, fifty to a cave, feeding them bread and water. Achab and Abdias divide the search for pasture when Elias is sent to Achab. -/
theorem hundred (hides : Talmud.Person → Talmud.Person → List Nat)
    (search : Catalog.Entry → List Talmud.Person)
    (sent : Talmud.Person → Talmud.Person → Prop)
    (safe : hides Catalog.obadiah Catalog.jezebel = [50,50])
    (land : search Catalog.samaria = [Catalog.ahab,Catalog.obadiah])
    (command : sent Catalog.elijah Catalog.ahab) :
    (hides Catalog.obadiah Catalog.jezebel).sum = 100 ∧ (hides Catalog.obadiah Catalog.jezebel).length = 2 ∧ Catalog.obadiah ∈ search Catalog.samaria ∧ sent Catalog.elijah Catalog.ahab := by
  rw [safe,land]
  exact ⟨rfl,rfl,by decide,command⟩

/-! 1Ki.18.7 1Ki.18.8 1Ki.18.9 1Ki.18.10 1Ki.18.11 1Ki.18.12 1Ki.18.13 1Ki.18.14 1Ki.18.15 1Ki.18.16 | obadiah jezebel elijah ahab | Why did Abdias fear to say “Elias is here”?
Abdias fears that the spirit may carry Elias away before Achab arrives. He recalls his protection of the prophets against Jezabel. Elias swears to present himself to Achab that day, addressing the specific fear of an empty summons. -/
theorem fear (hid : Talmud.Person → Talmud.Person → Prop)
    (appears : Talmud.Person → Talmud.Person → Prop)
    (empty : Talmud.Person → Prop)
    (past : hid Catalog.obadiah Catalog.jezebel)
    (meaning : empty Catalog.obadiah → ¬ appears Catalog.elijah Catalog.ahab)
    (meeting : appears Catalog.elijah Catalog.ahab) :
    hid Catalog.obadiah Catalog.jezebel ∧ ¬ empty Catalog.obadiah := by
  grind

/-! 1Ki.18.17 1Ki.18.18 1Ki.18.19 1Ki.18.20 | elijah ahab israel carmel-mount baal asherah jezebel | Who troubled Israel?
Elias asks Achab to assemble Israel at Carmel. The two groups called number 450 and 400. The subsequent challenge addresses the 450 prophets of Baal. The sum of those summoned gives no count of those who answer. -/
theorem prophets (calls : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (number : Catalog.Entry → Nat)
    (tableOf : Catalog.Entry → Talmud.Person)
    (place : calls Catalog.elijah Catalog.ahab Catalog.israel = Catalog.«carmel-mount»)
    (baal : number Catalog.baal = 450)
    (grove : number Catalog.asherah = 400)
    (patron : tableOf Catalog.asherah = Catalog.jezebel) :
    calls Catalog.elijah Catalog.ahab Catalog.israel = Catalog.«carmel-mount» ∧ tableOf Catalog.asherah = Catalog.jezebel ∧ number Catalog.baal + number Catalog.asherah = 850 ∧ number Catalog.baal < 850 := by
  grind

/-! 1Ki.18.21 1Ki.18.22 1Ki.18.23 1Ki.18.24 | elijah | How long would Israel halt?
Elias sets two possible responses before the people. In his proposed test, an answer by fire identifies the one to follow. If exactly one side answers, the test singles out a unique side. -/
theorem twoSides (fire follow : Talmud.Person → Bool → Prop)
    (test : ∀ b, follow Catalog.elijah b ↔ fire Catalog.elijah b)
    (only : ∀ a b, fire Catalog.elijah a → fire Catalog.elijah b → a = b) :
    ∀ a b, follow Catalog.elijah a → follow Catalog.elijah b → a = b := by
  exact fun a b x y => only a b ((test a).mp x) ((test b).mp y)

/-! 1Ki.18.25 1Ki.18.26 1Ki.18.27 1Ki.18.28 1Ki.18.29 | elijah baal | Did Baal answer?
The prophets call on Baal from morning until noon and continue until the time of sacrifice. Under Elias’s test the absence of a response by fire prevents a positive result for Baal. -/
theorem noVoice (answer : Catalog.Entry → Bool → Prop)
    (passes : Talmud.Person → Catalog.Entry → Prop)
    (test : passes Catalog.elijah Catalog.baal → ∃ later, answer Catalog.baal later)
    (silence : ¬ answer Catalog.baal false ∧ ¬ answer Catalog.baal true) :
    ¬ passes Catalog.elijah Catalog.baal := by
  intro h
  obtain ⟨b,hb⟩ := test h
  cases b
  · exact silence.1 hb
  · exact silence.2 hb

/-! 1Ki.18.30 1Ki.18.31 1Ki.18.32 1Ki.18.33 1Ki.18.34 1Ki.18.35 | elijah israel | How many stones and how much water?
Elias uses twelve stones according to the tribes of Israel. He has four buckets of water poured out on each of three occasions. Twelve is the number of bucketfuls, without implying twelve separate vessels. -/
theorem water (stones : Talmud.Person → Talmud.Person → Nat)
    (loads : Talmud.Person → List Nat)
    (altar : stones Catalog.elijah Catalog.israel = 12)
    (water : loads Catalog.elijah = [4,4,4]) :
    (loads Catalog.elijah).sum = stones Catalog.elijah Catalog.israel ∧ (loads Catalog.elijah).length = 3 ∧ (loads Catalog.elijah).sum = 12 := by
  rw [altar,water]
  decide

/-! 1Ki.18.36 1Ki.18.37 1Ki.18.38 1Ki.18.39 1Ki.18.40 | elijah abraham isaac israel kishon | What did the fire consume?
Elias invokes the God of Abraham, Isaac and Israel. The fire consumes the offering, wood, stones and dust and takes the water in the trench. The torrent Cison belongs to the subsequent action. -/
theorem consumed (invokes : Talmud.Person → List Talmud.Person)
    (consumed : List String)
    (leadsTo : Talmud.Person → Catalog.Entry)
    (prayer : invokes Catalog.elijah = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (fire : consumed = ["offering","wood","stones","dust","water"])
    (thenAt : leadsTo Catalog.elijah = Catalog.kishon) :
    (invokes Catalog.elijah).Nodup ∧ consumed.getLast? = some "water" ∧ (consumed.erase "water").length = 4 ∧ leadsTo Catalog.elijah = Catalog.kishon := by
  rw [prayer,fire]
  exact ⟨by decide,rfl,rfl,thenAt⟩

/-! 1Ki.18.41 1Ki.18.42 1Ki.18.43 1Ki.18.44 1Ki.18.45 1Ki.18.46 | elijah carmel-mount ahab jezreel | How large was the cloud?
From Carmel the servant looks seaward seven times. The first six reports are negative. The seventh reports a small cloud. Heavy rain follows, and Elias runs before Achab to Jezrahel. -/
theorem seventh (lookout : Talmud.Person → Catalog.Entry)
    (reports : List Bool)
    (runsBefore : Talmud.Person → Talmud.Person → Catalog.Entry)
    (hill : lookout Catalog.elijah = Catalog.«carmel-mount»)
    (looks : reports = [false,false,false,false,false,false,true])
    (race : runsBefore Catalog.elijah Catalog.ahab = Catalog.jezreel) :
    lookout Catalog.elijah ≠ runsBefore Catalog.elijah Catalog.ahab ∧ (reports.take 6).contains true = false ∧ reports[6]? = some true ∧ reports.length = 7 := by
  rw [hill,looks,race]
  decide

/-! 1Ki.19.1 1Ki.19.2 1Ki.19.3 1Ki.19.4 | ahab jezebel elijah beersheba judah | What did Elias ask under the juniper?
Achab reports the events to Jezabel. Her threat sends Elias to Bersabee in Juda. He leaves his servant there and goes on alone before asking to die. -/
theorem enough (tells threatens : Talmud.Person → Talmud.Person → Prop)
    (leavesServant : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Talmud.Person)
    (asksToDie : Talmud.Person → Prop)
    (report : tells Catalog.ahab Catalog.jezebel)
    (threat : threatens Catalog.jezebel Catalog.elijah)
    (flight : leavesServant Catalog.elijah = Catalog.beersheba)
    (land : region Catalog.beersheba = Catalog.judah)
    (plea : asksToDie Catalog.elijah) :
    ∃ p q, tells Catalog.ahab p ∧ threatens p q ∧ region (leavesServant q) = Catalog.judah ∧ asksToDie q := by
  exact ⟨_,_,report,threat,by rw [flight,land],plea⟩

/-! 1Ki.19.5 1Ki.19.6 1Ki.19.7 1Ki.19.8 | elijah sinai | How far did that food carry him?
The journey to Horeb is described by forty days and forty nights. Counting a day and its night as a single cycle gives forty cycles. -/
theorem fortyDays (toMount : Talmud.Person → Catalog.Entry)
    (days nights : Talmud.Person → Nat)
    (arrival : toMount Catalog.elijah = Catalog.sinai)
    (time : days Catalog.elijah = 40 ∧ nights Catalog.elijah = 40) :
    toMount Catalog.elijah = Catalog.sinai ∧ days Catalog.elijah = nights Catalog.elijah ∧ (days Catalog.elijah + nights Catalog.elijah) / 2 = 40 := by
  rw [time.1,time.2]
  exact ⟨arrival,rfl,rfl⟩

/-! 1Ki.19.9 1Ki.19.10 1Ki.19.11 1Ki.19.12 1Ki.19.13 | elijah israel | In which was the Lord?
Elias speaks of the covenant of Israel. The text rules out wind, earthquake and fire. The last entry in the ordered comparison is the whistling of a gentle air, after which he covers his face. -/
theorem gentleAir (appeal : Talmud.Person → Talmud.Person → Prop)
    (covers : Talmud.Person → Prop)
    (word : appeal Catalog.elijah Catalog.israel)
    (veil : covers Catalog.elijah) :
    appeal Catalog.elijah Catalog.israel ∧ (passing.take 3).all (fun e => !e.2) = true ∧ (passing.filter (·.2)).map (·.1) = ["the whistling of a gentle air"] ∧ covers Catalog.elijah := by
  exact ⟨word,by decide,by decide,veil⟩

/-! 1Ki.19.9 1Ki.19.10 1Ki.19.13 1Ki.19.14 | elijah israel | What did Elias answer twice?
The two answers of Elias agree on the covenant, the altars, the prophets and the threat to his life. This compares the sequence of subjects. English uses different verbs for the damage to the altars. -/
theorem twice (themes : Talmud.Person → Talmud.Person → Bool → List String)
    (verb : Bool → String)
    (contents : ∀ b, themes Catalog.elijah Catalog.israel b = ["covenant","altars","prophets","life"])
    (one : verb false = "thrown down")
    (two : verb true = "destroyed") :
    themes Catalog.elijah Catalog.israel false = themes Catalog.elijah Catalog.israel true ∧ verb false ≠ verb true := by
  rw [contents,contents,one,two]
  decide

/-! 1Ki.19.15 1Ki.19.16 1Ki.19.17 1Ki.19.18 | elijah damascus syria hazael israel jehu elisha nimshi shaphat abel-meholah | Whom was Elias to anoint?
The way leads toward Damascus. Hazael and Jehu are designated for different kingdoms. Eliseus son of Saphat from Abelmeula is to succeed Elias as prophet. The three commissions have different recipients. -/
theorem anoint (direction : Talmud.Person → Catalog.Entry)
    (kingSyria : Catalog.Entry → Talmud.Person)
    (kingIsrael prophet ancestor : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (road : direction Catalog.elijah = Catalog.damascus)
    (orders : kingSyria Catalog.syria = Catalog.hazael ∧ kingIsrael Catalog.israel = Catalog.jehu ∧ prophet Catalog.elijah = Catalog.elisha)
    (line : ancestor Catalog.jehu = Catalog.nimshi ∧ ancestor Catalog.elisha = Catalog.shaphat)
    (town : home Catalog.elisha = Catalog.«abel-meholah») :
    direction Catalog.elijah = Catalog.damascus ∧ [kingSyria Catalog.syria,kingIsrael Catalog.israel,prophet Catalog.elijah].Nodup ∧ ancestor (kingIsrael Catalog.israel) = Catalog.nimshi ∧ ancestor (prophet Catalog.elijah) = Catalog.shaphat ∧ home (prophet Catalog.elijah) = Catalog.«abel-meholah» := by
  rw [orders.1,orders.2.1,orders.2.2]
  exact ⟨road,by decide,line.1,line.2,town⟩

/-! 1Ki.19.19 1Ki.19.20 1Ki.19.21 | elisha shaphat elijah | What did Eliseus do with his oxen?
Elias finds Eliseus son of Saphat ploughing with twelve yoke. Eliseus takes one yoke for the meal and follows Elias. Removing one from the group leaves eleven. The count gives no ownership claim over the other teams. -/
theorem yoke (father follows : Talmud.Person → Talmud.Person)
    (teams used : Talmud.Person → Nat)
    (line : father Catalog.elisha = Catalog.shaphat)
    (plough : teams Catalog.elisha = 12)
    (supper : used Catalog.elisha = 1)
    (service : follows Catalog.elisha = Catalog.elijah) :
    ∃ p, father p = Catalog.shaphat ∧ teams p - used p = 11 ∧ follows p = Catalog.elijah := by
  exact ⟨_,line,by omega,service⟩

end Bible.OneKingsElijah
