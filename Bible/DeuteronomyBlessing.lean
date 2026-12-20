import Bible.Catalog

namespace Bible.DeuteronomyBlessing

-- The four paired blessings and curses of Deuteronomy 28:3–6 and 28:16–19.
def blessings : List String := ["city and field", "fruit of womb, ground and cattle", "barns and stores", "coming in and going out"]
def cursings : List String := ["city and field", "barns and stores", "fruit of womb, ground and cattle", "coming in and going out"]

/-! Deu.28.3 Deu.28.4 Deu.28.5 Deu.28.6 |  | What does the blessing cover?
The four lines name city and field, fruit of womb, ground and cattle, barns and stores, and coming in and going out. Each line is counted once. The list begins with location and ends with movement. -/
theorem fourBlessings :
    blessings.length = 4 ∧ blessings.Nodup ∧ blessings.head? = some "city and field" ∧
  blessings.getLast? = some "coming in and going out" := by
  decide

/-! Deu.28.7 Deu.28.8 Deu.28.9 Deu.28.10 Deu.28.11 | israel | How do the enemies flee?
The enemies approach one way and flee seven ways. The difference is six ways, without specifying how many people take each route. -/
theorem sevenWays (approach flee : Talmud.Person → Nat)
    (one : approach Catalog.israel = 1)
    (seven : flee Catalog.israel = 7) :
    approach Catalog.israel < flee Catalog.israel ∧ flee Catalog.israel - approach Catalog.israel = 6 := by
  omega

/-! Deu.28.3 Deu.28.4 Deu.28.5 Deu.28.6 Deu.28.16 Deu.28.17 Deu.28.18 Deu.28.19 |  | Do the curses answer the blessings?
The two lists have exactly the same four domains. Their first and last entries match while the middle two exchange places. -/
theorem sameDomains :
    blessings.Perm cursings ∧ blessings.head? = cursings.head? ∧ blessings.getLast? = cursings.getLast? ∧
  (blessings.drop 1).take 2 = ((cursings.drop 1).take 2).reverse ∧ blessings ≠ cursings := by
  decide

/-! Deu.28.20 Deu.28.21 Deu.28.22 |  | What does the curse send?
Count the terms in the Douay wording of the three clauses. The first joins famine and hunger with a rebuke. The second names pestilence. The third lists seven further forms of affliction ending in corrupted air and blasting. -/
theorem plagues (first second third : List String)
    (a : first = ["famine","hunger","rebuke"])
    (b : second = ["pestilence"])
    (c : third = ["want","fever","cold","burning","heat","corrupted air","blasting"]) :
    third.length = 7 ∧ (first ++ second ++ third).length = 11 ∧ (first ++ second ++ third).Nodup := by
  rw [a,b,c]
  decide

/-! Deu.28.7 Deu.28.25 Deu.28.26 | israel | How is the battle reversed?
The numbers stay the same while the parties exchange roles. In the earlier verse the enemy flees seven ways before Israel. Here Israel flees seven ways before the enemy. -/
theorem reversed (approach flight : Bool → Nat)
    (earlier : approach false = 1 ∧ flight false = 7)
    (later : approach true = 1 ∧ flight true = 7)
    (fleeing : Bool → Talmud.Person)
    (people : fleeing true = Catalog.israel)
    (enemy : fleeing false ≠ Catalog.israel) :
    approach false = approach true ∧ flight false = flight true ∧ fleeing false ≠ fleeing true := by
  rw [people]
  exact ⟨earlier.1.trans later.1.symm,earlier.2.trans later.2.symm,enemy⟩

/-! Deu.28.28 Deu.28.29 Deu.28.30 Deu.28.31 Deu.28.32 Deu.28.33 Deu.28.34 |  | What is begun and not enjoyed?
A house is built but another enjoys it. A vineyard is planted and the grower does not gather its fruit. Either instance rules out a general inference from labor to enjoyment. -/
theorem notEnjoyed (works enjoys : String → Prop)
    (house : works "house" ∧ ¬ enjoys "house")
    (vine : works "vineyard" ∧ ¬ enjoys "vineyard") :
    ¬ (∀ x, works x → enjoys x) ∧ ¬ enjoys "vineyard" := by
  exact ⟨fun h => house.2 (h _ house.1),vine.2⟩

/-! Deu.28.35 Deu.28.36 Deu.28.37 | israel | Where is the king taken?
The ruler and people are taken to a nation unknown to them and their fathers. With the destination shared, the king cannot stay within the familiar lands described in the warning. -/
theorem byword (travel : Talmud.Person → Catalog.Entry)
    (king : Talmud.Person)
    (together : travel king = travel Catalog.israel)
    (known : Catalog.Entry → Prop)
    (newLand : ¬ known (travel Catalog.israel)) :
    ¬ known (travel king) := by
  rw [together]
  exact newLand

/-! Deu.15.6 Deu.28.42 Deu.28.43 Deu.28.44 |  | Who becomes the head?
Compare the two directions of lending with the promise in chapter 15. Borrowing from the stranger without lending back reverses both terms of the earlier relation. -/
theorem headAndTail (lends borrows : Bool → Prop)
    (old : lends false ∧ ¬ borrows false)
    (newRule : borrows true ∧ ¬ lends true) :
    ¬ (lends false ↔ lends true) ∧ ¬ (borrows false ↔ borrows true) := by
  exact ⟨fun h => newRule.2 (h.mp old.1),fun h => old.2 (h.mpr newRule.1)⟩

/-! Deu.28.46 Deu.28.47 Deu.28.48 Deu.28.49 Deu.28.50 Deu.28.51 Deu.28.52 |  | What kind of nation is brought?
The invading nation comes from afar, speaks a language unfamiliar to the people and lays siege even to fortified cities. The warning ties the fall of walls to cities the people had trusted. -/
theorem fromAfar (walled trusted falls : Catalog.Entry → Prop)
    (word : ∀ city, walled city → trusted city → falls city)
    (instanceAt : ∃ city, walled city ∧ trusted city) :
    ∃ city, trusted city ∧ falls city := by
  obtain ⟨x,w,t⟩ := instanceAt
  exact ⟨x,t,word _ w t⟩

/-! Deu.28.56 Deu.28.57 |  | How great is the siege?
The description of the siege places former delicacy and desperate want in the same person. It rules out an inference from earlier comfort to safety in the siege. -/
theorem delicate (tender desperate : Talmud.Person → Prop)
    (w : Talmud.Person)
    (earlier : tender w)
    (later : desperate w) :
    ¬ ∀ p, tender p → ¬ desperate p := by
  exact fun claim => claim _ earlier later

/-! Deu.28.27 Deu.28.59 Deu.28.60 Deu.28.61 | egypt | Are the plagues limited to what is written?
The warning mentions the ulcer and the diseases of Egypt and then extends to afflictions absent from the written list. A single unwritten example suffices to rule out equality of scope. -/
theorem beyondWritten (returns : Catalog.Entry → String → Prop)
    (egypt : returns Catalog.egypt "ulcer")
    (written threatened : String → Prop)
    (included : ∀ x, returns Catalog.egypt x → threatened x)
    (additional : ∃ x, threatened x ∧ ¬ written x) :
    threatened "ulcer" ∧ ¬ ∀ x, threatened x → written x := by
  obtain ⟨x,h,w⟩ := additional
  exact ⟨included _ egypt,fun all => w (all _ h)⟩

/-! Deu.28.64 Deu.28.65 Deu.28.66 Deu.28.67 |  | What rest is there in exile?
The morning wish looks to evening and the evening wish to morning. Under this description, applying the requested change twice would bring a person back to the time they first wished to leave. -/
theorem noRest (wish : Bool → Bool)
    (morning : wish true = false)
    (evening : wish false = true)
    (time : Bool) :
    wish time ≠ time ∧ wish (wish time) = time := by
  cases time <;> simp [morning,evening]

/-! Deu.29.1 Deu.29.2 Deu.29.3 Deu.29.4 Deu.29.5 Deu.29.6 | moses israel sinai moab egypt pharaoh | What lasted forty years?
The covenant spoken by Moses in Moab is distinguished from that of Horeb. The people are reminded of what happened to Pharao in Egypt. Forty years are given for the journey, and the same span for the endurance of garments and shoes. -/
theorem fortyYears (covenants : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (two : covenants Catalog.moses Catalog.israel = [Catalog.sinai,Catalog.moab])
    (king : Catalog.Entry → Talmud.Person)
    (pharaoh : king Catalog.egypt = Catalog.pharaoh)
    (duration clothing shoes : Talmud.Person → Nat)
    (years : duration Catalog.israel = 40)
    (coat : duration Catalog.israel ≤ clothing Catalog.israel)
    (feet : duration Catalog.israel ≤ shoes Catalog.israel) :
    (covenants Catalog.moses Catalog.israel).Nodup ∧ king Catalog.egypt ≠ Catalog.moses ∧ 40 ≤ min (clothing Catalog.israel) (shoes Catalog.israel) := by
  rw [two,pharaoh]
  exact ⟨by decide,by decide,by omega⟩

/-! Deu.29.7 Deu.29.8 | heshbon sihon bashan og reuben gad manasseh tribe-manasseh | Who received the land of the two kings?
The kingdoms of Sehon and Og are recalled together. The two full grants to Ruben and Gad and the half grant to Manasses total five half shares. The number of named beneficiaries exceeds the number of defeated kings. -/
theorem twoAndHalf (king : Catalog.Entry → Talmud.Person)
    (s : king Catalog.heshbon = Catalog.sihon)
    (o : king Catalog.bashan = Catalog.og)
    (portions : List (Talmud.Person × Nat))
    (grants : portions = [(Catalog.reuben,2),(Catalog.gad,2),(Catalog.manasseh,1)])
    (branch : Talmud.Person → Catalog.Entry)
    (m : branch Catalog.manasseh = Catalog.«tribe-manasseh») :
    king Catalog.heshbon ≠ king Catalog.bashan ∧ 2 < portions.length ∧
  (portions.map Prod.snd).sum = 5 ∧ (portions.map (fun p => branch p.1)).getLast? = some Catalog.«tribe-manasseh» := by
  rw [s,o,grants]
  exact ⟨by decide,by decide,by decide,congrArg some m⟩

/-! Deu.29.9 Deu.29.10 Deu.29.11 Deu.29.12 Deu.29.13 Deu.29.14 Deu.29.15 Deu.29.16 | abraham isaac israel egypt | For whom is the covenant made?
The address recalls Egypt and the oath to three fathers. It expressly includes both those present and those absent. This double condition leaves no person outside the scope solely on grounds of absence. -/
theorem sworn (oath : List Talmud.Person)
    (fathers : oath = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (remember : Talmud.Person → Catalog.Entry)
    (past : remember Catalog.israel = Catalog.egypt)
    (present included : Talmud.Person → Prop)
    (here : ∀ p, present p → included p)
    (away : ∀ p, ¬ present p → included p) :
    oath.length = 3 ∧ oath.Nodup ∧ remember Catalog.israel = Catalog.egypt ∧ ∀ p, included p := by
  rw [fathers,past]
  refine ⟨rfl,by decide,rfl,?_⟩
  intro p
  exact (Classical.em (present p)).elim (here p) (away p)

/-! Deu.29.20 Deu.29.21 Deu.29.22 Deu.29.23 Deu.29.24 Deu.29.25 | sodom gomorrah admah zeboiim israel egypt | What will later generations see?
The later generation sees a desolate land. Four cities supply the comparison. The question about Israel’s land is answered by recalling the covenant at the departure from Egypt. Egypt is outside the list of four. -/
theorem fourCities (examples : List Catalog.Entry)
    (towns : examples = [Catalog.sodom,Catalog.gomorrah,Catalog.admah,Catalog.zeboiim])
    (cameFrom : Talmud.Person → Catalog.Entry)
    (past : cameFrom Catalog.israel = Catalog.egypt) :
    examples.length = 4 ∧ examples.Nodup ∧ cameFrom Catalog.israel ∉ examples := by
  rw [towns,past]
  decide

/-! Deu.29.28 Deu.29.29 |  | What belongs to whom?
The verse assigns secret things to God and the revealed things to the hearers and their children for practice. When a matter is revealed, the stated obligation reaches both generations. -/
theorem secretOrManifest (revealed today children : String → Prop)
    (word : ∀ x, revealed x → today x ∧ children x) :
    ∀ x, ¬ children x → ¬ revealed x := by
  exact fun x n r => n (word x r).2

/-! Deu.30.1 Deu.30.2 Deu.30.3 Deu.30.4 Deu.30.5 Deu.30.6 Deu.30.7 Deu.30.8 Deu.30.9 Deu.30.17 Deu.30.18 Deu.30.19 Deu.30.20 | israel jordan abraham isaac | What follows return?
The call to return and the warning against turning away frame the choice set before Israel. The Jordan marks the crossing to the land sworn to the patriarchs. Take both conditional outcomes seriously. A turn away and enduring possession are incompatible under the warning. -/
theorem cursesTurned (across : Talmud.Person → Catalog.Entry)
    (river : across Catalog.israel = Catalog.jordan)
    (oath : List Talmud.Person)
    (name : oath = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (returns restored turnsAway stays : Talmud.Person → Prop)
    (mercy : returns Catalog.israel → restored Catalog.israel)
    (warning : turnsAway Catalog.israel → ¬ stays Catalog.israel) :
    across Catalog.israel = Catalog.jordan ∧ oath.Nodup ∧
  (returns Catalog.israel ∧ stays Catalog.israel → restored Catalog.israel ∧ ¬ turnsAway Catalog.israel) := by
  rw [name]
  exact ⟨river,by decide,fun h => ⟨mercy h.1,fun t => warning t h.2⟩⟩

/-! Deu.31.1 Deu.31.2 Deu.31.3 Deu.31.4 Deu.31.5 Deu.31.6 Deu.31.7 Deu.31.8 | moses jordan israel joshua amorites sihon og | What is said to Josue?
Moses tells Israel he cannot cross the Jordan. He charges Josue to lead the people across and recalls the two kings defeated earlier. The assurance of help supports the call for courage. -/
theorem notForsake (cross : Talmud.Person → Catalog.Entry → Prop)
    (no : ¬ cross Catalog.moses Catalog.jordan)
    (leader : Talmud.Person → Talmud.Person)
    (choice : leader Catalog.israel = Catalog.joshua)
    (yes : cross Catalog.joshua Catalog.jordan)
    (kings : Catalog.Entry → List Talmud.Person)
    (earlier : kings Catalog.amorites = [Catalog.sihon,Catalog.og])
    (help courage : Talmud.Person → Prop)
    (promise : help Catalog.joshua)
    (reason : ∀ p, help p → courage p) :
    cross (leader Catalog.israel) Catalog.jordan ∧ ¬ cross Catalog.moses Catalog.jordan ∧
  (kings Catalog.amorites).Nodup ∧ courage (leader Catalog.israel) := by
  rw [choice,earlier]
  exact ⟨yes,no,by decide,reason _ promise⟩

/-! Deu.31.9 Deu.31.10 Deu.31.11 Deu.31.12 Deu.31.13 | moses levi israel jordan | When is the law read to all?
Moses gives the law to the priests who carry the ark. At the feast in each year of remission four groups must hear it, including children who will live beyond the Jordan. Consecutive readings on a seven-year cycle are seven years apart. -/
theorem seventhYear (hands : Talmud.Person → Talmud.Person)
    (keepers : hands Catalog.moses = Catalog.levi)
    (listeners : Talmud.Person → List String)
    (assembly : listeners Catalog.israel = ["men","women","children","strangers"])
    (cross : Talmud.Person → Catalog.Entry)
    (land : cross Catalog.israel = Catalog.jordan)
    (first period : Nat) :
    hands Catalog.moses = Catalog.levi ∧ (listeners Catalog.israel).Nodup ∧ "children" ∈ listeners Catalog.israel ∧
  cross Catalog.israel = Catalog.jordan ∧ first + 7 * (period + 1) = first + 7 * period + 7 := by
  rw [keepers,assembly,land]
  exact ⟨rfl,by decide,by decide,rfl,by omega⟩

/-! Deu.31.14 Deu.31.15 Deu.31.16 Deu.31.17 Deu.31.18 Deu.31.19 Deu.31.20 Deu.31.21 Deu.31.22 Deu.31.30 | moses joshua israel | What is foretold to Moses?
Moses and Josue are summoned before the warning is given. Moses is told to teach Israel a song that can serve as a witness even after his death. The charge and its later fulfillment link composition with public recitation. -/
theorem foretold (called : List Talmud.Person)
    (pair : called = [Catalog.moses,Catalog.joshua])
    (teach recite : Talmud.Person → Talmud.Person → Prop)
    (act : teach Catalog.moses Catalog.israel)
    (spoken : recite Catalog.moses Catalog.israel)
    (witness : Talmud.Person → Prop)
    (rule : ∀ p, teach p Catalog.israel → recite p Catalog.israel → witness Catalog.israel) :
    Catalog.moses ∈ called ∧ Catalog.joshua ∈ called ∧ witness Catalog.israel := by
  rw [pair]
  exact ⟨by decide,by decide,rule _ act spoken⟩

/-! Deu.31.23 Deu.31.24 Deu.31.25 Deu.31.26 Deu.31.27 Deu.31.28 Deu.31.29 | joshua nun israel moses tribe-levi | What does Moses know of after his death?
The future warning is accompanied by two assignments. Josue son of Nun is to bring Israel in. The Levites receive the book Moses has finished. The order to put it beside the ark follows the completion of the book. -/
theorem afterDeath (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.joshua = Catalog.nun)
    (leader : Talmud.Person → Talmud.Person)
    (goIn : leader Catalog.israel = Catalog.joshua)
    (finish : Talmud.Person → Nat)
    (deliver : Talmud.Person → Catalog.Entry → Nat)
    (sequence : finish Catalog.moses < deliver Catalog.moses Catalog.«tribe-levi») :
    father (leader Catalog.israel) = Catalog.nun ∧ ¬ deliver Catalog.moses Catalog.«tribe-levi» ≤ finish Catalog.moses := by
  rw [goIn,son]
  exact ⟨rfl,by omega⟩

/-! Deu.32.5 Deu.32.6 | israel | What return do they make?
The question about repayment is followed by three verbs describing what the father did. The remembered gifts and the people’s corrupt response occur together in the song. -/
theorem threeVerbs (gifts : Talmud.Person → List String)
    (words : gifts Catalog.israel = ["possessed","made","created"])
    (faithful : Talmud.Person → Prop)
    (rebuke : ¬ faithful Catalog.israel) :
    (gifts Catalog.israel).Nodup ∧ (gifts Catalog.israel).length = 3 ∧ ¬ (gifts Catalog.israel ≠ [] → faithful Catalog.israel) := by
  rw [words]
  exact ⟨by decide,rfl,fun h => rebuke (h (by decide))⟩

/-! Deu.32.8 Deu.32.9 | adam israel | Whose portion is Israel?
The verse on the division of the nations refers to the sons of Adam. The next identifies Jacob as the Lord’s portion. Keep the common ancestor and the particular people in different positions in the reading. -/
theorem portion (humanity portion : Talmud.Person)
    (sons : humanity = Catalog.adam)
    (jacob : portion = Catalog.israel) :
    portion ≠ humanity ∧ portion = Catalog.israel := by
  rw [sons,jacob]
  decide

/-! Deu.32.10 Deu.32.11 Deu.32.12 Deu.32.13 | israel lord | How was Jacob led?
The song speaks of guidance in the wilderness without a foreign god. If the only guide is the Lord, no distinct figure can share that role in the account. -/
theorem noStrangeGod (guides : Talmud.Person → List Catalog.Entry)
    (alone : guides Catalog.israel = [Catalog.lord]) :
    ∀ p ∈ guides Catalog.israel, p = Catalog.lord := by
  rw [alone]
  simp

/-! Deu.32.14 Deu.32.15 Deu.32.16 Deu.32.17 Deu.32.18 | israel bashan | Whom did they forsake?
Among the good things is the produce of Basan. The song then describes the beloved as forsaking his maker for gods unknown to the fathers. A being classified as new on that criterion cannot belong to the familiar group. -/
theorem newGods (fromLand : Talmud.Person → Catalog.Entry)
    (flock : fromLand Catalog.israel = Catalog.bashan)
    (known serves : Catalog.Entry → Prop)
    (recent : ∀ x, serves x → ¬ known x)
    (foreignGod : Catalog.Entry)
    (turn : serves foreignGod) :
    fromLand Catalog.israel = Catalog.bashan ∧ ¬ known foreignGod := by
  exact ⟨flock,recent _ turn⟩

/-! Deu.32.22 Deu.32.23 Deu.32.24 |  | What does wrath send?
Fire and arrows introduce threats of famine and birds. The two initial images and the two later threats occupy different positions. This comparison selects four images from the longer passage. -/
theorem arrows (images : List String)
    (order : images = ["fire","arrows","famine","birds"]) :
    images.Nodup ∧ images.idxOf "arrows" < images.idxOf "famine" ∧ images.idxOf "famine" < images.idxOf "birds" := by
  rw [order]
  decide

/-! Deu.32.28 Deu.32.29 Deu.32.30 Deu.32.31 Deu.32.32 Deu.32.33 Deu.32.34 | sodom gomorrah | What are their vines?
The vine is associated with Sodom and the fields with Gomorrha. Their grapes are called bitter. In this comparison one origin is assigned to the vine and the other to the fields. -/
theorem gall (origin : String → Catalog.Entry)
    (vine : origin "vine" = Catalog.sodom)
    (fields : origin "fields" = Catalog.gomorrah)
    (taste : String → String)
    (fruit : taste "grapes" = "bitter") :
    origin "vine" ≠ origin "fields" ∧ taste "grapes" ≠ "sweet" := by
  rw [vine,fields,fruit]
  decide

/-! Deu.32.36 Deu.32.37 Deu.32.38 Deu.32.39 Deu.32.40 Deu.32.41 Deu.32.42 | israel lord | When will the Lord judge his people?
The judgment is linked to the exhaustion of strength. The speaker who gives life also wounds and heals. The two powers are therefore compatible in one subject. -/
theorem liveForever (exhausted judged : Talmud.Person → Prop)
    (whenWeak : exhausted Catalog.israel → judged Catalog.israel)
    (weak : exhausted Catalog.israel)
    (wounds heals : Catalog.Entry → Prop)
    (both : wounds Catalog.lord ∧ heals Catalog.lord) :
    judged Catalog.israel ∧ ∃ p, wounds p ∧ heals p := by
  exact ⟨whenWeak weak,_,both⟩

/-! Deu.31.30 Deu.32.44 Deu.32.45 Deu.32.46 Deu.32.47 Deu.32.48 | israel moses joshua nun jordan | Who spoke the canticle?
Moses has recited the song to Israel. The close names Josue beside him and identifies Josue by his father Nun. The exhortation concerns the land across the Jordan. -/
theorem twoSpeakers (speaks : Talmud.Person → List Talmud.Person)
    (pair : speaks Catalog.israel = [Catalog.moses,Catalog.joshua])
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.joshua = Catalog.nun)
    (cross : Talmud.Person → Catalog.Entry)
    (river : cross Catalog.israel = Catalog.jordan) :
    (speaks Catalog.israel).length = 2 ∧ (speaks Catalog.israel).Nodup ∧
  ((speaks Catalog.israel).map father).getLast? = some Catalog.nun ∧ cross Catalog.israel = Catalog.jordan := by
  rw [pair,river]
  exact ⟨rfl,by decide,congrArg some son,rfl⟩

/-! Deu.33.1 Deu.33.2 Deu.33.3 Deu.33.4 Deu.33.5 | moses israel sinai seir paran-mount | Who blesses before death?
Moses blesses Israel before his death. The opening names Sinai, Seir and mount Pharan before recalling the law Moses commanded to the assembly. Distinguish the speaker and the recipients from the three places. -/
theorem blessesBeforeDeath (blessing law : Talmud.Person → Talmud.Person)
    (recipients : blessing Catalog.moses = Catalog.israel)
    (hearers : law Catalog.moses = Catalog.israel)
    (places : List Catalog.Entry)
    (opening : places = [Catalog.sinai,Catalog.seir,Catalog.«paran-mount»]) :
    blessing Catalog.moses = law Catalog.moses ∧ blessing Catalog.moses ≠ Catalog.moses ∧ places.Nodup ∧ places.length = 3 := by
  rw [recipients,hearers,opening]
  decide

/-! Deu.33.8 Deu.33.9 Deu.33.10 Deu.33.11 | levi massah meribah-h4809g israel | Why is Levi given the law?
The blessing recalls the testing of Levi at the place of temptation and the waters of contradiction. Compare the two named tests with the three duties of instruction, incense and offering. -/
theorem leviDuties (tested : Talmud.Person → List Catalog.Entry)
    (sites : tested Catalog.levi = [Catalog.massah,Catalog.«meribah-h4809g»])
    (service : Talmud.Person → Talmud.Person → List String)
    (charge : service Catalog.levi Catalog.israel = ["judgments","incense","holocaust"]) :
    (tested Catalog.levi).Nodup ∧ (service Catalog.levi Catalog.israel).length = (tested Catalog.levi).length + 1 ∧
  (service Catalog.levi Catalog.israel).head? = some "judgments" := by
  rw [sites,charge]
  decide

/-! Deu.33.12 | benjamin | Where does the beloved dwell?
The phrase “all the day long” in the blessing of Benjamin describes uninterrupted protection. For a modeled day, protection at every time in that day rules out an uncovered interval within it. -/
theorem beloved (sheltered : Talmud.Person → Nat → Prop)
    (day : Nat)
    (throughout : ∀ t, t < day → sheltered Catalog.benjamin t) :
    ¬ ∃ t, t < day ∧ ¬ sheltered Catalog.benjamin t := by
  exact fun ⟨t,h,n⟩ => n (throughout t h)

/-! Deu.33.20 Deu.33.21 Deu.33.22 Deu.33.23 Deu.33.24 Deu.33.25 | gad dan bashan naphtali asher israel | How are Gad, Dan and Aser blessed?
Gad is compared with a lion and Dan with a young lion from Basan. The blessing of Nephtali names the sea and the south. Aser’s blessing compares old age with youth. The lion imagery alone cannot choose between the first two divisions. -/
theorem youthAndAge (image : Sum Talmud.Person Catalog.Entry → String)
    (gad : image (.inl Catalog.gad) = "lion")
    (dan : image (.inr Catalog.dan) = "lion")
    (fromLand : Catalog.Entry → Catalog.Entry)
    (origin : fromLand Catalog.dan = Catalog.bashan)
    (portion : Talmud.Person → List String)
    (sea : portion Catalog.naphtali = ["sea","south"])
    (days : Talmud.Person → Bool → Nat)
    (age : days Catalog.asher false = days Catalog.asher true)
    (withPeople : Talmud.Person → Talmud.Person → Prop)
    (judgment : withPeople Catalog.gad Catalog.israel) :
    image (.inl Catalog.gad) = image (.inr Catalog.dan) ∧ (.inl Catalog.gad : Sum Talmud.Person Catalog.Entry) ≠ .inr Catalog.dan ∧
  fromLand Catalog.dan = Catalog.bashan ∧ "sea" ∈ portion Catalog.naphtali ∧
  days Catalog.asher true ≤ days Catalog.asher false ∧ withPeople Catalog.gad Catalog.israel := by
  rw [gad,dan,origin,sea,age]
  exact ⟨rfl,by decide,rfl,by decide,Nat.le_refl _,judgment⟩

/-! Deu.33.26 Deu.33.27 Deu.33.28 Deu.33.29 | israel | What is beneath them?
The description of help from heaven and arms underneath leads to the assurance that Israel will dwell safely. Test what follows when both images are taken as grounds for that assurance. -/
theorem aboveAndBelow (above below safe : Talmud.Person → Prop)
    (heaven : above Catalog.israel)
    (arms : below Catalog.israel)
    (help : ∀ p, above p → below p → safe p) :
    safe Catalog.israel ∧ ¬ (above Catalog.israel ∧ ¬ below Catalog.israel) := by
  exact ⟨help _ heaven arms,fun h => h.2 arms⟩

/-! Deu.34.5 Deu.34.6 Deu.34.7 Deu.34.8 | moses moab beth-peor israel moab-plains | How old was Moses at his death?
Moses dies in Moab at 120 years of age. The valley opposite Bethphogor is the general location of the burial. Thirty days measure the mourning of Israel in the plains. Distinguish the location of the people from knowledge of the grave. -/
theorem moses120 (age : Talmud.Person → Nat)
    (years : age Catalog.moses = 120)
    (death : Talmud.Person → Catalog.Entry)
    (country : death Catalog.moses = Catalog.moab)
    (opposite : Talmud.Person → Catalog.Entry)
    (valley : opposite Catalog.moses = Catalog.«beth-peor»)
    (mourning : Talmud.Person → Talmud.Person → Catalog.Entry × Nat)
    (days : mourning Catalog.israel Catalog.moses = (Catalog.«moab-plains»,30))
    (knows : Talmud.Person → Talmud.Person → Prop)
    (unknown : ¬ ∃ p, knows p Catalog.moses) :
    age Catalog.moses = 120 ∧ (mourning Catalog.israel Catalog.moses).2 = 30 ∧
  opposite Catalog.moses ≠ (mourning Catalog.israel Catalog.moses).1 ∧ death Catalog.moses = Catalog.moab ∧
  ∀ p, ¬ knows p Catalog.moses := by
  rw [years,country,valley,days]
  exact ⟨rfl,rfl,by decide,rfl,fun p h => unknown ⟨p,h⟩⟩

/-! Deu.34.9 Deu.34.10 Deu.34.11 Deu.34.12 | joshua nun israel moses egypt pharaoh | What is said of no other prophet?
The people obey Josue son of Nun as successor. The closing comparison distinguishes the role of successor from the claim that another prophet was like Moses, recalling the signs shown to Pharao in Egypt and before Israel. -/
theorem mightyHand (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.joshua = Catalog.nun)
    (obeys : Talmud.Person → Talmud.Person → Prop)
    (follow : obeys Catalog.israel Catalog.joshua)
    (signs : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (past : signs Catalog.moses Catalog.egypt Catalog.pharaoh)
    (likeMoses : Talmud.Person → Prop)
    (unique : ∀ p, likeMoses p → p = Catalog.moses) :
    father Catalog.joshua = Catalog.nun ∧ signs Catalog.moses Catalog.egypt Catalog.pharaoh ∧
  ∃ p, obeys Catalog.israel p ∧ ¬ likeMoses p := by
  exact ⟨son,past,Catalog.joshua,follow,fun h => (by decide : Catalog.joshua ≠ Catalog.moses) (unique _ h)⟩

end Bible.DeuteronomyBlessing
