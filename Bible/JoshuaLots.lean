import Bible.Catalog

namespace Bible.JoshuaLots

-- Benjamin's cities, Joshua 18:21–28, in two groups.
def benjaminFirst : List String :=
  ["Jericho", "Bethhagla", "Vale-Casis", "Betharaba", "Samaraim", "Bethel", "Avim", "Aphara", "Ophera", "Emona", "Ophni", "Gabee"]
def benjaminSecond : List String :=
  ["Gabam", "Rama", "Beroth", "Mesphe", "Caphara", "Amosa", "Recem", "Jarephel", "Tharela", "Sela", "Eleph", "Jebus", "Gabaath", "Cariath"]

-- Simeon's first group, Joshua 19:2–6, as Douay lists it.
def simeonFirst : List String :=
  ["Bersabee", "Sabee", "Molada", "Hasersual", "Bala", "Asem", "Eltholad", "Bethul", "Harma", "Siceleg",
   "Bethmarchaboth", "Hasersusa", "Bethlebaoth", "Sarohen"]

-- The stated city counts of Juda in Joshua 15, group by group.
def judaCounts : List Nat := [29, 14, 16, 9, 11, 9, 10, 6, 2, 6]

-- The seven lots cast at Silo, in order.
def sevenLots : List String := ["Benjamin", "Simeon", "Zabulon", "Issachar", "Aser", "Nephtali", "Dan"]

/-! Jos.13.1 Jos.13.2 Jos.13.3 Jos.13.4 Jos.13.5 Jos.13.6 Jos.13.7 | joshua israel manasseh tribe-manasseh philistia gaza ashdod ashkelon gath ekron egypt brook-of-egypt galilee geshur-south | What land remained?
Josue is to divide the remaining territory among nine tribes and a half. The five Philistine districts run in the account from Gaza to Accaron, one for each lord. The troubled river of Egypt marks the other end of the description. -/
theorem nineAndHalf (assigns : Talmud.Person → Talmud.Person → Nat)
    (shares : assigns Catalog.joshua Catalog.israel = 2 * 9 + 1)
    (half : Talmud.Person → Catalog.Entry)
    (part : half Catalog.manasseh = Catalog.«tribe-manasseh»)
    (districts : Catalog.Entry → List Catalog.Entry)
    (five : districts Catalog.philistia = [Catalog.gaza,Catalog.ashdod,Catalog.ashkelon,Catalog.gath,Catalog.ekron])
    (river : Catalog.Entry → Catalog.Entry)
    (start : river Catalog.egypt = Catalog.«brook-of-egypt»)
    (left : List Catalog.Entry)
    (areas : left = [Catalog.galilee,Catalog.philistia,Catalog.«geshur-south»]) :
    assigns Catalog.joshua Catalog.israel = 19 ∧ half Catalog.manasseh ≠ Catalog.philistia ∧ Catalog.philistia ∈ left ∧
  (districts Catalog.philistia).length = 5 ∧ (districts Catalog.philistia).Nodup ∧ river Catalog.egypt ∉ districts Catalog.philistia := by
  rw [shares,part,areas,five,start]
  decide

/-! Jos.13.10 Jos.13.11 Jos.13.12 Jos.13.13 | moses sihon heshbon og bashan amorites rephaim gilead geshur maacah hermon-mount salecah ashtaroth edrei israel ammon | Whom did Israel not drive out?
Israel’s defeat of Sehon and Og under Moses did not entail expulsion of every neighboring group. The report singles out Gessuri and Machati. The boundary of Galaad and Basan runs beside their territory. -/
theorem notDriven (kings : Talmud.Person → List (Talmud.Person × Catalog.Entry))
    (taken : kings Catalog.moses = [(Catalog.sihon,Catalog.heshbon),(Catalog.og,Catalog.bashan)])
    (side : Talmud.Person → Catalog.Entry)
    (first : side Catalog.sihon = Catalog.amorites)
    (second : side Catalog.og = Catalog.rephaim)
    (edges : Catalog.Entry → List Catalog.Entry)
    (extent : edges Catalog.gilead = [Catalog.geshur,Catalog.maacah,Catalog.«hermon-mount»,Catalog.salecah])
    (cities : Talmud.Person → List Catalog.Entry)
    (palaces : cities Catalog.og = [Catalog.ashtaroth,Catalog.edrei])
    (remain : Talmud.Person → List Catalog.Entry)
    (report : remain Catalog.israel = [Catalog.geshur,Catalog.maacah]) :
    (kings Catalog.moses).length = 2 ∧ side Catalog.sihon ≠ side Catalog.og ∧
  (cities Catalog.og).Nodup ∧ (edges Catalog.gilead).take 2 = remain Catalog.israel ∧ Catalog.ammon ∉ remain Catalog.israel := by
  rw [taken,first,second,palaces,report,extent]
  decide

/-! Jos.13.14 Jos.13.33 | levi tribe-levi moses israel | What is Levi’s possession?
The two notices about Levi bracket the territorial grants. Under the rule stated by Moses, the tribe’s share in the offerings of Israel is compatible with no territorial allotment. -/
theorem leviNoLand (tribe : Talmud.Person → Catalog.Entry)
    (sons : tribe Catalog.levi = Catalog.«tribe-levi»)
    (lots : Talmud.Person → Catalog.Entry → Nat)
    (law : lots Catalog.moses Catalog.«tribe-levi» = 0)
    (offering : Talmud.Person → Catalog.Entry → Prop)
    (share : offering Catalog.israel Catalog.«tribe-levi») :
    offering Catalog.israel (tribe Catalog.levi) ∧ ¬ (∀ t,offering Catalog.israel t → 0 < lots Catalog.moses t) := by
  rw [sons]
  exact ⟨share,fun h => Nat.ne_of_gt (h _ share) law⟩

/-! Jos.13.15 Jos.13.16 Jos.13.17 Jos.13.18 Jos.13.19 Jos.13.20 Jos.13.21 Jos.13.22 | aroer arnon moses reuben medeba heshbon dibon bamoth-baal baal-meon jahaz kedemoth mephaath kiriathaim sibmah zereth-shahar beth-peor asedoth-slopes pisgah beth-jeshimoth sihon amorites midian evi rekem-h7552g zur-h6698h hur-h2354h reba balaam beor | What did Ruben receive?
Ruben’s eastern territory runs from Aroer by the Arnon across the plain of Medaba. The first four places after that form a single group. The five princes of Madian in the account of Sehon are distinct from Balaam son of Beor. -/
theorem rubenFirst (bank : Catalog.Entry → Catalog.Entry)
    (stream : bank Catalog.aroer = Catalog.arnon)
    (road : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (land : road Catalog.moses Catalog.reuben = [Catalog.aroer,Catalog.medeba,Catalog.heshbon,Catalog.dibon,Catalog.«bamoth-baal»,Catalog.«baal-meon»,Catalog.jahaz,Catalog.kedemoth,Catalog.mephaath,Catalog.kiriathaim,Catalog.sibmah,Catalog.«zereth-shahar»,Catalog.«beth-peor»,Catalog.«asedoth-slopes»,Catalog.pisgah,Catalog.«beth-jeshimoth»])
    (rules : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (king : rules Catalog.sihon = (Catalog.amorites,Catalog.heshbon))
    (chiefs : Catalog.Entry → List Talmud.Person)
    (five : chiefs Catalog.midian = [Catalog.evi,Catalog.«rekem-h7552g»,Catalog.«zur-h6698h»,Catalog.«hur-h2354h»,Catalog.reba])
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.balaam = Catalog.beor) :
    let towns := road Catalog.moses Catalog.reuben
  towns.head?.map bank = some Catalog.arnon ∧ (towns.drop 2).take 4 = [(rules Catalog.sihon).2,Catalog.dibon,Catalog.«bamoth-baal»,Catalog.«baal-meon»] ∧
  (chiefs Catalog.midian).length = 5 ∧ (chiefs Catalog.midian).Nodup ∧ Catalog.balaam ∉ chiefs Catalog.midian ∧ father Catalog.balaam ∉ chiefs Catalog.midian := by
  rw [land,king,five,son]
  exact ⟨congrArg some stream,rfl,rfl,by decide,by decide,by decide⟩

/-! Jos.13.24 Jos.13.25 Jos.13.26 Jos.13.27 Jos.13.28 | moses gad tribe-gad jazer gilead ammon aroer-h6177g rabbah sihon heshbon ramoth betonim mahanaim lo-debar beth-haram beth-nimrah succoth zaphon jordan chinnereth | What did Gad receive?
Moses gives Gad half the land described at the Ammonite frontier. Aroer opposite Rabba lies on this side of the description. In the valley the four named places run up to the Jordan facing the sea of Cenereth. -/
theorem halfAmmon (grant : Talmud.Person → Talmud.Person → Catalog.Entry)
    (toGad : grant Catalog.moses Catalog.gad = Catalog.«tribe-gad»)
    (front : Catalog.Entry → List Catalog.Entry)
    (edge : front Catalog.«tribe-gad» = [Catalog.jazer,Catalog.gilead,Catalog.ammon,Catalog.«aroer-h6177g»,Catalog.rabbah])
    (capital : Talmud.Person → Catalog.Entry)
    (king : capital Catalog.sihon = Catalog.heshbon)
    (limits : List Catalog.Entry)
    (line : limits = [Catalog.heshbon,Catalog.ramoth,Catalog.betonim,Catalog.mahanaim,Catalog.«lo-debar»])
    (valley : List Catalog.Entry)
    (low : valley = [Catalog.«beth-haram»,Catalog.«beth-nimrah»,Catalog.succoth,Catalog.zaphon])
    (water : List Catalog.Entry)
    (endOfLand : water = [Catalog.jordan,Catalog.chinnereth])
    (part total : Nat)
    (half : part + part = total) :
    (front (grant Catalog.moses Catalog.gad)).drop 3 = [Catalog.«aroer-h6177g»,Catalog.rabbah] ∧ limits.head? = some (capital Catalog.sihon) ∧
  valley.length = 4 ∧ (valley ++ water).Nodup ∧ 2 * part = total := by
  rw [toGad,edge,line,king,low,endOfLand]
  exact ⟨rfl,rfl,rfl,by decide,by omega⟩

/-! Jos.13.29 Jos.13.30 Jos.13.31 | moses manasseh tribe-manasseh mahanaim bashan gilead og ashtaroth edrei jair jair-h2971h machir | How many towns of Jair?
The district bearing Jair’s name in Basan is counted as sixty towns. The separate reference to half the children of Machir does not halve that figure. Manaim is the starting point. Astaroth and Edrai are named as royal cities of Og. -/
theorem threescore (grant : Talmud.Person → Talmud.Person → Catalog.Entry)
    (tribe : grant Catalog.moses Catalog.manasseh = Catalog.«tribe-manasseh»)
    (road : Catalog.Entry → List Catalog.Entry)
    (lands : road Catalog.«tribe-manasseh» = [Catalog.mahanaim,Catalog.bashan,Catalog.gilead])
    (cities : Talmud.Person → List Catalog.Entry)
    (two : cities Catalog.og = [Catalog.ashtaroth,Catalog.edrei])
    (towns : Talmud.Person → Catalog.Entry)
    (place : towns Catalog.jair = Catalog.«jair-h2971h»)
    (number : Catalog.Entry → Nat)
    (total : number Catalog.«jair-h2971h» = 3 * 20)
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.machir = Catalog.manasseh) :
    number (towns Catalog.jair) = 60 ∧ number (towns Catalog.jair) ≠ 30 ∧ (cities Catalog.og).Nodup ∧
  (road (grant Catalog.moses (father Catalog.machir))).head? = some Catalog.mahanaim := by
  rw [place,total,two,son,tribe,lands]
  decide

/-! Jos.14.1 Jos.14.2 Jos.14.3 Jos.14.4 Jos.14.5 | canaan eleazar joshua jordan moses nun joseph manasseh ephraim israel levi | How are there still twelve portions without Levi?
Eleazar and Josue son of Nun divide Chanaan. Moses has already made grants beyond the Jordan. Joseph is represented by two sons, Levi receives cities in place of a tribal district. Removing Levi and replacing Joseph by those sons keeps the number at twelve. -/
theorem stillTwelve (rulers : Catalog.Entry → List Talmud.Person)
    (west : rulers Catalog.canaan = [Catalog.eleazar,Catalog.joshua])
    (east : rulers Catalog.jordan = [Catalog.moses])
    (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.joshua = Catalog.nun)
    (sons : Talmud.Person → List Talmud.Person)
    (part : sons Catalog.joseph = [Catalog.manasseh,Catalog.ephraim])
    (count : Talmud.Person → Nat)
    (initial : count Catalog.israel = 12) :
    Catalog.moses ∈ rulers Catalog.jordan ∧ Catalog.moses ∉ rulers Catalog.canaan ∧ father Catalog.joshua ≠ Catalog.eleazar ∧
  Catalog.levi ∉ sons Catalog.joseph ∧ (sons Catalog.joseph).Nodup ∧ count Catalog.israel - 2 + (sons Catalog.joseph).length = 12 := by
  rw [west,east,line,part,initial]
  decide

/-! Jos.14.6 Jos.14.7 Jos.14.8 Jos.14.9 Jos.14.10 Jos.14.11 Jos.14.12 Jos.14.13 Jos.14.14 Jos.14.15 | caleb jephunneh kenizzites judah moses kadesh joshua gilgal israel hebron arba adam anak | How old was Caleb?
At Galgal Caleb son of Jephone recalls being sent from Cadesbarne by Moses at forty. Forty-five years later Josue grants him Hebron. The name Cenezite marks descent. The closing notice links Hebron with Cariath-Arbe and, in the western editions, with Adam. -/
theorem calebAge (son : Talmud.Person → Talmud.Person)
    (birth : son Catalog.caleb = Catalog.jephunneh)
    (clan : Talmud.Person → Catalog.Entry × Talmud.Person)
    (ancestry : clan Catalog.caleb = (Catalog.kenizzites,Catalog.judah))
    (age : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (thenAt : age Catalog.moses Catalog.caleb Catalog.kadesh = 40)
    (later : age Catalog.joshua Catalog.caleb Catalog.gilgal = age Catalog.moses Catalog.caleb Catalog.kadesh + 45)
    (grant : Talmud.Person → Talmud.Person → Catalog.Entry)
    (share : grant Catalog.israel Catalog.caleb = Catalog.hebron)
    (oldName : Talmud.Person → Catalog.Entry)
    (place : oldName Catalog.arba = Catalog.hebron)
    (burial : Talmud.Person → Catalog.Entry)
    (west : burial Catalog.adam = Catalog.hebron)
    (giants : Talmud.Person → Catalog.Entry)
    (enac : giants Catalog.anak = Catalog.hebron) :
    age Catalog.joshua Catalog.caleb Catalog.gilgal = 85 ∧ son Catalog.caleb ≠ Catalog.arba ∧ (clan Catalog.caleb).2 = Catalog.judah ∧
  grant Catalog.israel Catalog.caleb = oldName Catalog.arba ∧ burial Catalog.adam = giants Catalog.anak := by
  rw [later,thenAt,birth,ancestry,share,place,west,enac]
  decide

/-! Jos.15.13 Jos.15.14 Jos.15.15 | joshua caleb judah hebron jephunneh anak arba sheshai ahiman talmai-h8526g debir | Which three men did Caleb drive from Hebron?
Josue grants Caleb son of Jephone a place in Juda. Arbe is named as father of Enac, and the three sons of Enac form a different generation. The next destination is Dabir. -/
theorem threeSons (give : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (lot : give Catalog.joshua Catalog.caleb Catalog.judah = Catalog.hebron)
    (father : Talmud.Person → Talmud.Person)
    (c : father Catalog.caleb = Catalog.jephunneh)
    (a : father Catalog.anak = Catalog.arba)
    (sons : Talmud.Person → List Talmud.Person)
    (names : sons Catalog.anak = [Catalog.sheshai,Catalog.ahiman,Catalog.«talmai-h8526g»])
    (nextTown : Catalog.Entry → Catalog.Entry)
    (road : nextTown Catalog.hebron = Catalog.debir) :
    (sons Catalog.anak).length = 3 ∧ (sons Catalog.anak).Nodup ∧ father Catalog.anak ∉ sons Catalog.anak ∧
  father Catalog.caleb ≠ father Catalog.anak ∧ nextTown (give Catalog.joshua Catalog.caleb Catalog.judah) = Catalog.debir := by
  rw [names,a,c,lot,road]
  decide

/-! Jos.15.20 | judah | How many cities do the counts of Juda give?
Add the ten explicit district totals for Juda. These cover the groups for which a figure is given. The coastal cities between the lowland and mountain groups lack a subtotal here. -/
theorem judaTotal (counts : Talmud.Person → List Nat)
    (book : counts Catalog.judah = judaCounts) :
    (counts Catalog.judah).length = 10 ∧ (counts Catalog.judah).sum = 112 := by
  rw [book]
  decide

/-! Jos.15.3 Jos.15.21 Jos.15.22 Jos.15.23 Jos.15.24 Jos.15.25 Jos.15.26 Jos.15.27 Jos.15.28 Jos.15.29 Jos.15.30 Jos.15.31 Jos.15.32 | judah negeb edom kabzeel eder-h5740b jagur kinah dimonah adadah kadesh hazor-h2674h ithnan ziph-h2128g telem-h2928g baalath-beer hazor-hadattah kerioth-hezron hazor-h2674i amam shema-h8090 moladah hazar-gaddah heshmon beth-pelet hazar-shual beersheba biziothiah baalah iim ezem eltolad chesil hormah ziklag madmannah sansannah lebaoth sharuhen ain rimmon-h7417i hezron-border | How many cities in the far south?
The text reports twenty-nine in the south toward Edom. The index keeps separate keys for the names in the list, including the alternative name Asor after Hesron. This counts distinct identifiers, without assuming they denote different settlements. Esron on the boundary has a separate address. -/
theorem southTwentyNine (southern : Talmud.Person → Catalog.Entry → Catalog.Entry → List Catalog.Entry)
    (names : southern Catalog.judah Catalog.negeb Catalog.edom = [Catalog.kabzeel,Catalog.«eder-h5740b»,Catalog.jagur,Catalog.kinah,Catalog.dimonah,Catalog.adadah,Catalog.kadesh,Catalog.«hazor-h2674h»,Catalog.ithnan,Catalog.«ziph-h2128g»,Catalog.«telem-h2928g»,Catalog.«baalath-beer»,Catalog.«hazor-hadattah»,Catalog.«kerioth-hezron»,Catalog.«hazor-h2674i»,Catalog.amam,Catalog.«shema-h8090»,Catalog.moladah,Catalog.«hazar-gaddah»,Catalog.heshmon,Catalog.«beth-pelet»,Catalog.«hazar-shual»,Catalog.beersheba,Catalog.biziothiah,Catalog.baalah,Catalog.iim,Catalog.ezem,Catalog.eltolad,Catalog.chesil,Catalog.hormah,Catalog.ziklag,Catalog.madmannah,Catalog.sansannah,Catalog.lebaoth,Catalog.sharuhen,Catalog.ain,Catalog.«rimmon-h7417i»]) :
    let entries := southern Catalog.judah Catalog.negeb Catalog.edom
  judaCounts.head? = some 29 ∧ entries.length = 37 ∧ entries.Nodup ∧
  entries.length = 29 + 8 ∧ Catalog.«hezron-border» ∉ entries := by
  rw [names]
  decide

/-! Jos.15.33 Jos.15.34 Jos.15.35 Jos.15.36 Jos.15.37 Jos.15.38 Jos.15.39 Jos.15.40 Jos.15.41 | shephelah eshtaol zorah ashnah zanoah en-gannim-h5873g tappuah-h8599g enam jarmuth adullam socoh azekah shaaraim adithaim gederah gederothaim zenan hadashah migdal-gad dilean mizpeh joktheel lachish bozkath eglon cabbon lahmam chitlish gederoth beth-dagon naamah-h5279b makkedah | How many in the first plain groups?
The first two stated totals for the lowland are fourteen and sixteen. The first list gives separate names Gedera and Gederothaim. Keeping both produces fifteen keys. Compare the number of keys with the printed subtotals. -/
theorem plainThirty (lists : Catalog.Entry → List Catalog.Entry × List Catalog.Entry)
    (towns : lists Catalog.shephelah = ([Catalog.eshtaol,Catalog.zorah,Catalog.ashnah,Catalog.zanoah,Catalog.«en-gannim-h5873g»,Catalog.«tappuah-h8599g»,Catalog.enam,Catalog.jarmuth,Catalog.adullam,Catalog.socoh,Catalog.azekah,Catalog.shaaraim,Catalog.adithaim,Catalog.gederah,Catalog.gederothaim],[Catalog.zenan,Catalog.hadashah,Catalog.«migdal-gad»,Catalog.dilean,Catalog.mizpeh,Catalog.joktheel,Catalog.lachish,Catalog.bozkath,Catalog.eglon,Catalog.cabbon,Catalog.lahmam,Catalog.chitlish,Catalog.gederoth,Catalog.«beth-dagon»,Catalog.«naamah-h5279b»,Catalog.makkedah])) :
    let t := lists Catalog.shephelah
  (judaCounts.drop 1).take 2 = [14,16] ∧ t.1.length = 15 ∧ t.2.length = 16 ∧
  (t.1 ++ t.2).Nodup ∧ (t.1 ++ t.2).length = 14 + 16 + 1 := by
  rw [towns]
  decide

/-! Jos.15.42 Jos.15.43 Jos.15.44 Jos.15.45 Jos.15.46 Jos.15.47 | libnah ether ashan iphtah ashnah-south nezib keilah achzib mareshah ekron ashdod gaza egypt brook-of-egypt great-sea ashnah | How many in the third plain group?
The third lowland group names nine places. Esna differs from Asena in the first group. Accaron, Azotus and Gaza begin the next description, which extends to the torrent of Egypt and the great sea. -/
theorem plainNine (places : List Catalog.Entry)
    (towns : places = [Catalog.libnah,Catalog.ether,Catalog.ashan,Catalog.iphtah,Catalog.«ashnah-south»,Catalog.nezib,Catalog.keilah,Catalog.achzib,Catalog.mareshah])
    (coast : List Catalog.Entry)
    (next : coast = [Catalog.ekron,Catalog.ashdod,Catalog.gaza])
    (line : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (endOfLand : line Catalog.egypt = (Catalog.«brook-of-egypt»,Catalog.«great-sea»)) :
    judaCounts[3]? = some places.length ∧ (places ++ coast).Nodup ∧
  Catalog.ashnah ∉ places ∧ Catalog.«ashnah-south» ∈ places ∧ (line Catalog.egypt).1 ≠ (line Catalog.egypt).2 := by
  rw [towns,next,endOfLand]
  decide

/-! Jos.15.48 Jos.15.49 Jos.15.50 Jos.15.51 Jos.15.52 Jos.15.53 Jos.15.54 | shamir-h8069g jattir socoh-h7755h dannah debir anab eshtemoa anim goshen-h1657h holon giloh arab dumah-h7316g eshan janim beth-tappuah aphek humtah hebron zior | How many in the first mountain groups?
Two towns are also given other names. Cariath-senna is Dabir and Cariath-Arbe is Hebron. Treating each pair as one town, the first two hill groups match both printed totals. -/
theorem mountainTwenty (first second : List Catalog.Entry)
    (a : first = [Catalog.«shamir-h8069g»,Catalog.jattir,Catalog.«socoh-h7755h»,Catalog.dannah,Catalog.debir,Catalog.anab,Catalog.eshtemoa,Catalog.anim,Catalog.«goshen-h1657h»,Catalog.holon,Catalog.giloh])
    (b : second = [Catalog.arab,Catalog.«dumah-h7316g»,Catalog.eshan,Catalog.janim,Catalog.«beth-tappuah»,Catalog.aphek,Catalog.humtah,Catalog.hebron,Catalog.zior]) :
    (judaCounts.drop 4).take 2 = [first.length,second.length] ∧
  (first ++ second).Nodup ∧ (first ++ second).length = 20 := by
  rw [a,b]
  decide

/-! Jos.15.55 Jos.15.56 Jos.15.57 Jos.15.58 Jos.15.59 Jos.15.60 | maon carmel ziph juttah jezreel-h3157g jokdeam zanoah-h2182h kain gibeah-h1390g timnah-h8553h halhul beth-zur gedor maarath beth-anoth eltekon kiriath-jearim rabbah-judah rabbah | How many in the remaining mountain groups?
The last three hill groups give ten, six and two. The last ends with Arebba, distinguished here from the Ammonite capital with the same Hebrew name. -/
theorem mountainEighteen (first second last : List Catalog.Entry)
    (a : first = [Catalog.maon,Catalog.carmel,Catalog.ziph,Catalog.juttah,Catalog.«jezreel-h3157g»,Catalog.jokdeam,Catalog.«zanoah-h2182h»,Catalog.kain,Catalog.«gibeah-h1390g»,Catalog.«timnah-h8553h»])
    (b : second = [Catalog.halhul,Catalog.«beth-zur»,Catalog.gedor,Catalog.maarath,Catalog.«beth-anoth»,Catalog.eltekon])
    (c : last = [Catalog.«kiriath-jearim»,Catalog.«rabbah-judah»]) :
    (judaCounts.drop 6).take 3 = [first.length,second.length,last.length] ∧
  (first ++ second ++ last).Nodup ∧ first.length + second.length + last.length = 18 ∧ Catalog.rabbah ∉ last := by
  rw [a,b,c]
  decide

/-! Jos.15.61 Jos.15.62 Jos.15.63 | judah beth-arabah middin secacah nibshan city-of-salt engedi jebusites jerusalem | How many in the desert, and what remained?
The last six names include the City of Salt. The separate statement about the Jebusites living with Juda in Jerusalem does not add another desert city. -/
theorem desertSix (desert : Talmud.Person → List Catalog.Entry)
    (towns : desert Catalog.judah = [Catalog.«beth-arabah»,Catalog.middin,Catalog.secacah,Catalog.nibshan,Catalog.«city-of-salt»,Catalog.engedi])
    (live : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (still : live Catalog.jebusites Catalog.judah = Catalog.jerusalem) :
    (desert Catalog.judah).length = 6 ∧ (desert Catalog.judah).Nodup ∧
  judaCounts.getLast? = some (desert Catalog.judah).length ∧ live Catalog.jebusites Catalog.judah ∉ desert Catalog.judah := by
  rw [towns,still]
  decide

/-! Jos.16.1 Jos.16.2 Jos.16.3 Jos.16.4 Jos.16.5 | joseph manasseh ephraim jordan jericho bethel archites ataroth japhletites beth-horon-lower gezer great-sea ataroth-addar beth-horon-upper | Who received the lot of Joseph?
The lot of Joseph goes to two sons. The shared description runs from the Jordan near Jericho by Bethel, the Archites and Jephleti toward lower Beth-horon and Gazer. The separate description for Ephraim mentions upper Beth-horon. -/
theorem josephTwo (children : Talmud.Person → List Talmud.Person)
    (two : children Catalog.joseph = [Catalog.manasseh,Catalog.ephraim])
    (bounds : Talmud.Person → List Catalog.Entry)
    (common : bounds Catalog.joseph = [Catalog.jordan,Catalog.jericho,Catalog.bethel,Catalog.archites,Catalog.ataroth,Catalog.japhletites,Catalog.«beth-horon-lower»,Catalog.gezer,Catalog.«great-sea»])
    (special : bounds Catalog.ephraim = [Catalog.«ataroth-addar»,Catalog.«beth-horon-upper»]) :
    (children Catalog.joseph).length = 2 ∧ Catalog.ephraim ∈ children Catalog.joseph ∧
  Catalog.«beth-horon-lower» ∈ bounds Catalog.joseph ∧ Catalog.«beth-horon-upper» ∈ bounds Catalog.ephraim ∧
  Catalog.«beth-horon-upper» ∉ bounds Catalog.joseph := by
  rw [two,common,special]
  decide

/-! Jos.16.9 Jos.16.10 | ephraim manasseh canaan gezer | Was Gazer taken?
Ephraim also has towns within Manasses. The Chanaanites at Gazer remain subject to tribute, so receipt of tribute cannot entail expulsion. -/
theorem tribute (has : Talmud.Person → Talmud.Person → Prop)
    (towns : has Catalog.ephraim Catalog.manasseh)
    (pays stays : Catalog.Entry → Catalog.Entry → Prop)
    (labor : pays Catalog.canaan Catalog.gezer)
    (still : stays Catalog.canaan Catalog.gezer) :
    has Catalog.ephraim Catalog.manasseh ∧ ¬ (∀ c,pays Catalog.canaan c → ¬ stays Catalog.canaan c) := by
  exact ⟨towns,fun h => h _ labor still⟩

/-! Jos.17.1 Jos.17.2 Jos.17.3 Jos.17.4 Jos.17.5 Jos.17.6 | manasseh joseph machir gilead-h1568h hepher zelophehad tribe-manasseh abiezer helek asriel shechem-h7928g shemida mahlah noah-h5270 hoglah milcah-h4435h tirzah-h8656g jordan gilead bashan eleazar joshua moses nun | Did Salphaad’s daughters inherit?
The six families include Hepher. Replace his one place by the five daughters of Salphaad. The resulting number matches the ten portions, apart from Galaad and Basan across the Jordan. The count models this division without specifying sizes. -/
theorem fiveDaughters (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.manasseh = Catalog.joseph ∧ father Catalog.machir = Catalog.manasseh ∧ father Catalog.«gilead-h1568h» = Catalog.machir ∧ father Catalog.hepher = Catalog.«gilead-h1568h» ∧ father Catalog.zelophehad = Catalog.hepher)
    (families : Catalog.Entry → List Talmud.Person)
    (clans : families Catalog.«tribe-manasseh» = [Catalog.abiezer,Catalog.helek,Catalog.asriel,Catalog.«shechem-h7928g»,Catalog.hepher,Catalog.shemida])
    (daughters : Talmud.Person → List Talmud.Person)
    (heirs : daughters Catalog.zelophehad = [Catalog.mahlah,Catalog.«noah-h5270»,Catalog.hoglah,Catalog.«milcah-h4435h»,Catalog.«tirzah-h8656g»])
    (beyond : Catalog.Entry → List Catalog.Entry)
    (east : beyond Catalog.jordan = [Catalog.gilead,Catalog.bashan])
    (grant : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (treated : grant Catalog.eleazar Catalog.joshua Catalog.moses)
    (son : father Catalog.joshua = Catalog.nun) :
    let portions := (families Catalog.«tribe-manasseh»).erase (father Catalog.zelophehad) ++ daughters Catalog.zelophehad
  portions.length = 10 ∧ portions.Nodup ∧ Catalog.hepher ∉ portions ∧ (beyond Catalog.jordan).length = 2 ∧
  father (father (father (father Catalog.hepher))) = Catalog.joseph ∧ grant Catalog.eleazar Catalog.joshua Catalog.moses ∧ father Catalog.joshua = Catalog.nun := by
  obtain ⟨a,b,c,d,e⟩ := line
  rw [clans,e,heirs,east,d,c,b,a,son]
  exact ⟨rfl,by decide,by decide,rfl,rfl,treated,rfl⟩

/-! Jos.17.11 Jos.17.12 Jos.17.13 | manasseh issachar asher beth-shean ibleam dor en-dor taanach megiddo israel canaan naphath | Were the Chanaanites destroyed?
Manasses holds places in Issachar and Aser. Six principal towns appear with their dependencies and the region of Nopheth. The final report distinguishes imposing tribute from putting the Chanaanites to death. -/
theorem madeTributary (lots : Talmud.Person → List Talmud.Person)
    (neighbors : lots Catalog.manasseh = [Catalog.issachar,Catalog.asher])
    (towns : Talmud.Person → List Catalog.Entry)
    (list : towns Catalog.manasseh = [Catalog.«beth-shean»,Catalog.ibleam,Catalog.dor,Catalog.«en-dor»,Catalog.taanach,Catalog.megiddo])
    (tax kill : Talmud.Person → Catalog.Entry → Prop)
    (later : tax Catalog.israel Catalog.canaan ∧ ¬ kill Catalog.israel Catalog.canaan) :
    (lots Catalog.manasseh).Nodup ∧ (towns Catalog.manasseh).length = 6 ∧ Catalog.naphath ∉ towns Catalog.manasseh ∧
  ¬ (tax Catalog.israel Catalog.canaan → kill Catalog.israel Catalog.canaan) := by
  rw [neighbors,list]
  exact ⟨by decide,rfl,by decide,fun h => later.2 (h later.1)⟩

/-! Jos.17.14 Jos.17.15 Jos.17.16 Jos.17.17 Jos.17.18 | joshua joseph ephraim manasseh ephraim-mount perizzites rephaim canaan beth-shean jezreel-valley | How many lots for Joseph?
The children of Joseph complain to Josue of a single lot. Josue directs them to the wooded country and promises room beyond the first share. They cite the iron chariots of the Chanaanites in the lowland. -/
theorem notOneLot (answer : Talmud.Person → Talmud.Person → List Talmud.Person)
    (two : answer Catalog.joshua Catalog.joseph = [Catalog.ephraim,Catalog.manasseh])
    (country : List Catalog.Entry)
    (wood : country = [Catalog.«ephraim-mount»,Catalog.perizzites,Catalog.rephaim])
    (chariots : Catalog.Entry → List Catalog.Entry)
    (plain : chariots Catalog.canaan = [Catalog.«beth-shean»,Catalog.«jezreel-valley»])
    (lots : Talmud.Person → Nat)
    (extra : 1 < lots Catalog.joseph) :
    (answer Catalog.joshua Catalog.joseph).length = 2 ∧ Catalog.«ephraim-mount» ∈ country ∧
  Catalog.«ephraim-mount» ∉ chariots Catalog.canaan ∧ 2 ≤ lots Catalog.joseph := by
  rw [two,wood,plain]
  exact ⟨rfl,by decide,by decide,extra⟩

/-! Jos.18.1 Jos.18.2 Jos.18.3 Jos.18.4 Jos.18.5 Jos.18.6 Jos.18.7 | israel shiloh joshua judah joseph moses jordan gad reuben manasseh tribe-manasseh levi | How many tribes were still waiting?
At Silo Josue orders a survey of the land between Juda and Joseph. Taking the three surveyors from each of the seven unassigned tribes gives twenty-one. Levi has the priesthood. Gad, Ruben and half Manasses have grants from Moses across the Jordan. -/
theorem sevenWaiting (meet : Talmud.Person → Catalog.Entry)
    (place : meet Catalog.israel = Catalog.shiloh)
    (send : Talmud.Person → Nat)
    (per : send Catalog.joshua = 3)
    (bounds : Talmud.Person × Talmud.Person)
    (between : bounds = (Catalog.judah,Catalog.joseph))
    (grants : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (east : grants Catalog.moses Catalog.jordan = [Catalog.gad,Catalog.reuben,Catalog.manasseh])
    (half : Catalog.Entry → Talmud.Person)
    (part : half Catalog.«tribe-manasseh» = Catalog.manasseh) :
    meet Catalog.israel ≠ Catalog.jordan ∧ sevenLots.length * send Catalog.joshua = 21 ∧
  bounds.1 ≠ bounds.2 ∧ half Catalog.«tribe-manasseh» ∈ grants Catalog.moses Catalog.jordan ∧ Catalog.levi ∉ grants Catalog.moses Catalog.jordan := by
  rw [place,per,between,east,part]
  decide

/-! Jos.18.8 Jos.18.9 Jos.18.10 Jos.18.11 | joshua israel shiloh tribe-benjamin benjamin judah joseph | Whose lot came first?
At Silo Josue casts lots for Israel. Benjamin receives the first of the seven, between Juda and Joseph. The neighboring houses are distinct from the recipient. -/
theorem benjaminFirstLot (castLots : Talmud.Person → Talmud.Person → Catalog.Entry)
    (whereAt : castLots Catalog.joshua Catalog.israel = Catalog.shiloh)
    (first : Catalog.Entry → Catalog.Entry × Talmud.Person × String)
    (winner : first Catalog.shiloh = (Catalog.«tribe-benjamin»,Catalog.benjamin,"Benjamin"))
    (between : Catalog.Entry → Talmud.Person × Talmud.Person)
    (edges : between Catalog.«tribe-benjamin» = (Catalog.judah,Catalog.joseph)) :
    let lot := first (castLots Catalog.joshua Catalog.israel)
  sevenLots.head? = some lot.2.2 ∧ lot.2.1 ≠ (between lot.1).1 ∧ lot.2.1 ≠ (between lot.1).2 := by
  rw [whereAt,winner]
  change _ ∧ Catalog.benjamin ≠ (between Catalog.«tribe-benjamin»).1 ∧ Catalog.benjamin ≠ (between Catalog.«tribe-benjamin»).2
  rw [edges]
  decide

/-! Jos.18.13 Jos.18.21 Jos.18.22 Jos.18.23 Jos.18.24 | benjamin jericho beth-hoglah emek-keziz beth-arabah zemaraim bethel avvim-h5761h parah ophrah-h6084g chephar-ammoni ophni geba ataroth-addar beth-horon-lower | How many cities in Benjamin’s first group?
The first twelve run from Jericho to Gabee. Of the three landmarks Bethel, Ataroth-addar and lower Beth-horon on the northern border, only Bethel occurs in this group of twelve. -/
theorem benjaminTwelve (group : Talmud.Person → List (Catalog.Entry × String))
    (sites : group Catalog.benjamin = [(Catalog.jericho,"Jericho"),(Catalog.«beth-hoglah»,"Bethhagla"),(Catalog.«emek-keziz»,"Vale-Casis"),(Catalog.«beth-arabah»,"Betharaba"),(Catalog.zemaraim,"Samaraim"),(Catalog.bethel,"Bethel"),(Catalog.«avvim-h5761h»,"Avim"),(Catalog.parah,"Aphara"),(Catalog.«ophrah-h6084g»,"Ophera"),(Catalog.«chephar-ammoni»,"Emona"),(Catalog.ophni,"Ophni"),(Catalog.geba,"Gabee")]) :
    let l := group Catalog.benjamin
  l.map Prod.snd = benjaminFirst ∧ l.length = 12 ∧ (l.map Prod.fst).Nodup ∧
  Catalog.bethel ∈ l.map Prod.fst ∧ Catalog.«ataroth-addar» ∉ l.map Prod.fst ∧ Catalog.«beth-horon-lower» ∉ l.map Prod.fst := by
  rw [sites]
  decide

/-! Jos.18.25 Jos.18.26 Jos.18.27 Jos.18.28 | benjamin gibeon ramah beeroth mizpah chephirah mozah rekem-h7552h irpeel taralah zela haeleph jerusalem gibeah kiriath-jearim | How many in the second group?
The name Jebus refers to Jerusalem in the second list. Counting it once gives fourteen entries. Together the two groups number twenty-six. -/
theorem benjaminFourteen (group : Talmud.Person → List (Catalog.Entry × String))
    (sites : group Catalog.benjamin = [(Catalog.gibeon,"Gabam"),(Catalog.ramah,"Rama"),(Catalog.beeroth,"Beroth"),(Catalog.mizpah,"Mesphe"),(Catalog.chephirah,"Caphara"),(Catalog.mozah,"Amosa"),(Catalog.«rekem-h7552h»,"Recem"),(Catalog.irpeel,"Jarephel"),(Catalog.taralah,"Tharela"),(Catalog.zela,"Sela"),(Catalog.haeleph,"Eleph"),(Catalog.jerusalem,"Jebus"),(Catalog.gibeah,"Gabaath"),(Catalog.«kiriath-jearim»,"Cariath")]) :
    let l := group Catalog.benjamin
  l.map Prod.snd = benjaminSecond ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.fst).count Catalog.jerusalem = 1 ∧
  benjaminFirst.length + l.length = 26 := by
  rw [sites]
  decide

/-! Jos.19.1 Jos.19.2 Jos.19.3 Jos.19.4 Jos.19.5 Jos.19.6 | simeon judah beersheba moladah hazar-shual balah ezem eltolad bethel-h1008h hormah ziklag madmannah hazar-susah beth-lebaoth sharuhen | Do Simeon’s names match the count?
There are fourteen written names and a stated total of thirteen cities. The directory gives Bersabee and Sabee the same place key, as the Russian alternative suggests. Under that identification the count is thirteen. The calculation does not force the identification. -/
theorem simeonListed (lot : Talmud.Person → Talmud.Person → List (Catalog.Entry × String))
    (list : lot Catalog.simeon Catalog.judah = [(Catalog.beersheba,"Bersabee"),(Catalog.beersheba,"Sabee"),(Catalog.moladah,"Molada"),(Catalog.«hazar-shual»,"Hasersual"),(Catalog.balah,"Bala"),(Catalog.ezem,"Asem"),(Catalog.eltolad,"Eltholad"),(Catalog.«bethel-h1008h»,"Bethul"),(Catalog.hormah,"Harma"),(Catalog.ziklag,"Siceleg"),(Catalog.madmannah,"Bethmarchaboth"),(Catalog.«hazar-susah»,"Hasersusa"),(Catalog.«beth-lebaoth»,"Bethlebaoth"),(Catalog.sharuhen,"Sarohen")]) :
    let l := lot Catalog.simeon Catalog.judah
  l.map Prod.snd = simeonFirst ∧ l.length = 14 ∧ (l.map Prod.fst).eraseDups.length = 13 ∧
  (l.map Prod.fst).count Catalog.beersheba = 2 ∧ (l.tail.map Prod.fst).Nodup := by
  rw [list]
  decide

/-! Jos.19.7 Jos.19.8 Jos.19.9 | judah simeon ain rimmon-h7417i ether ashan negeb baalath-beer ramath-negeb | Why did Simeon dwell inside Juda?
Simeon receives a share within Juda because the first allotment exceeded Juda’s need. The second group has four towns. The southern limit at Baalath Beer and Ramath does not add a fifth to that subtotal. -/
theorem simeonFour (grant : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (share : grant Catalog.judah Catalog.simeon = [Catalog.ain,Catalog.«rimmon-h7417i»,Catalog.ether,Catalog.ashan])
    (boundary : Catalog.Entry → List Catalog.Entry)
    (south : boundary Catalog.negeb = [Catalog.«baalath-beer»,Catalog.«ramath-negeb»])
    (land need : Talmud.Person → Nat)
    (extra : need Catalog.judah < land Catalog.judah) :
    (grant Catalog.judah Catalog.simeon).length = 4 ∧ ((grant Catalog.judah Catalog.simeon) ++ boundary Catalog.negeb).Nodup ∧
  0 < land Catalog.judah - need Catalog.judah := by
  rw [share,south]
  exact ⟨rfl,by decide,by omega⟩

/-! Jos.19.10 Jos.19.11 Jos.19.12 Jos.19.13 Jos.19.14 Jos.19.15 Jos.19.16 | zebulun tribe-zebulun sarid mareal dabbesheth jokneam chesulloth daberath japhia-h3309h gath-hepher eth-kazin dimnah neah hannathon iphtahel-valley kitron nahalol shimron-h8110a idalah bethlehem-h1035h | How many cities had Zabulon?
Zabulon’s third lot is described from Sarid in two directions. Compare the torrent facing Jeconam with the valley at the opposite end. The last five names do not exhaust the stated twelve towns. -/
theorem zabulonThird (tribe : Talmud.Person → Catalog.Entry)
    (lot : tribe Catalog.zebulun = Catalog.«tribe-zebulun»)
    (west east : Catalog.Entry → List Catalog.Entry)
    (sea : west Catalog.«tribe-zebulun» = [Catalog.sarid,Catalog.mareal,Catalog.dabbesheth,Catalog.jokneam])
    (rise : east Catalog.«tribe-zebulun» = [Catalog.sarid,Catalog.chesulloth,Catalog.daberath,Catalog.«japhia-h3309h»,Catalog.«gath-hepher»,Catalog.«eth-kazin»,Catalog.dimnah,Catalog.neah,Catalog.hannathon,Catalog.«iphtahel-valley»])
    (last : List Catalog.Entry)
    (five : last = [Catalog.kitron,Catalog.nahalol,Catalog.«shimron-h8110a»,Catalog.idalah,Catalog.«bethlehem-h1035h»]) :
    let t := tribe Catalog.zebulun
  sevenLots.idxOf "Zabulon" + 1 = 3 ∧ (west t).head? = (east t).head? ∧
  (west t).getLast? ≠ (east t).getLast? ∧ last.length = 5 ∧ last.length < 12 := by
  rw [lot]
  simp only [sea,rise,five]
  decide

/-! Jos.19.17 Jos.19.18 Jos.19.19 Jos.19.20 Jos.19.21 Jos.19.22 Jos.19.23 | issachar jezreel chesulloth shunem ophrah shion anaharath rabbith kishion ebez remeth en-gannim en-haddah beth-pazzez tabor-mount shahazumah beth-shemesh-h1053h jordan | Which lot was Issachar’s?
Issachar’s fourth lot reaches the Jordan. Listing the named sites up to Bethsames gives sixteen keys. The river is the endpoint of the border and is counted separately. -/
theorem issacharFourth (places : Talmud.Person → List Catalog.Entry)
    (towns : places Catalog.issachar = [Catalog.jezreel,Catalog.chesulloth,Catalog.shunem,Catalog.ophrah,Catalog.shion,Catalog.anaharath,Catalog.rabbith,Catalog.kishion,Catalog.ebez,Catalog.remeth,Catalog.«en-gannim»,Catalog.«en-haddah»,Catalog.«beth-pazzez»,Catalog.«tabor-mount»,Catalog.shahazumah,Catalog.«beth-shemesh-h1053h»])
    (outlet : Talmud.Person → Catalog.Entry)
    (river : outlet Catalog.issachar = Catalog.jordan) :
    sevenLots.idxOf "Issachar" + 1 = 4 ∧ (places Catalog.issachar).length = 16 ∧
  (places Catalog.issachar).Nodup ∧ outlet Catalog.issachar ∉ places Catalog.issachar := by
  rw [towns,river]
  decide

/-! Jos.19.24 Jos.19.25 Jos.19.26 Jos.19.27 Jos.19.28 Jos.19.29 Jos.19.30 Jos.19.31 | asher tribe-asher helkath hali beten achshaph allammelech amad mishal carmel-mount shihor-libnath zebulun beth-dagon-h1016h iphtahel-valley beth-emek neah cabul-h3521g abdon rehob-h7340g hammath kanah sidon ramah-h7414h tyre hosah-h2621g ahlab achzib-h0392h ummah aphek-h0663h rehob | How many cities had Aser?
The fifth lot gives Aser twenty-two cities. The boundary also names the mountain by the sea and the valley toward Zabulon. The two occurrences of Rohob, one before Sidon and one after Aphec, have different place keys in the directory. -/
theorem aserFifth (lot : Talmud.Person → Catalog.Entry)
    (portion : lot Catalog.asher = Catalog.«tribe-asher»)
    (count : Catalog.Entry → Nat)
    (cities : count Catalog.«tribe-asher» = 22)
    (first middle last : List Catalog.Entry)
    (coast : first = [Catalog.helkath,Catalog.hali,Catalog.beten,Catalog.achshaph,Catalog.allammelech,Catalog.amad,Catalog.mishal,Catalog.«carmel-mount»,Catalog.«shihor-libnath»])
    (toward : Talmud.Person → List Catalog.Entry)
    (valley : toward Catalog.zebulun = [Catalog.«beth-dagon-h1016h»,Catalog.«iphtahel-valley»,Catalog.«beth-emek»,Catalog.neah,Catalog.«cabul-h3521g»])
    (sidon : middle = [Catalog.abdon,Catalog.«rehob-h7340g»,Catalog.hammath,Catalog.kanah,Catalog.sidon])
    (turn : last = [Catalog.«ramah-h7414h»,Catalog.tyre,Catalog.«hosah-h2621g»,Catalog.ahlab,Catalog.«achzib-h0392h»,Catalog.ummah,Catalog.«aphek-h0663h»,Catalog.rehob]) :
    sevenLots.idxOf "Aser" + 1 = 5 ∧ count (lot Catalog.asher) = 22 ∧
  middle[1]? ≠ last.getLast? ∧ (first ++ toward Catalog.zebulun ++ middle ++ last).length > count (lot Catalog.asher) := by
  rw [portion,cities,coast,valley,sidon,turn]
  decide

/-! Jos.19.32 Jos.19.33 Jos.19.34 Jos.19.35 Jos.19.36 Jos.19.37 Jos.19.38 Jos.19.39 | naphtali heleph allon-h0438g zaanannim adami-nekeb jabneel-h2995h lakkum jordan aznoth-tabor hukkok zebulun asher judah ziddim zer hammath rakkath chinnereth adamah ramah-h7414i hazor kedesh edrei en-hazor yiron migdal-el horem beth-anath beth-shemesh-h1053i | How many had Nephtali?
The sixth lot touches Zabulon, Aser and Juda. After the line to the Jordan, sixteen names are given under fortified cities. The reported total is nineteen. The two counts need different scopes or a further explanation. -/
theorem nephtaliSixth (edge : Talmud.Person → List Catalog.Entry)
    (route : edge Catalog.naphtali = [Catalog.heleph,Catalog.«allon-h0438g»,Catalog.zaanannim,Catalog.«adami-nekeb»,Catalog.«jabneel-h2995h»,Catalog.lakkum,Catalog.jordan])
    (turn : List Catalog.Entry)
    (way : turn = [Catalog.«aznoth-tabor»,Catalog.hukkok])
    (neighbors : List Talmud.Person)
    (touch : neighbors = [Catalog.zebulun,Catalog.asher,Catalog.judah])
    (forts : List Catalog.Entry)
    (fortified : forts = [Catalog.ziddim,Catalog.zer,Catalog.hammath,Catalog.rakkath,Catalog.chinnereth,Catalog.adamah,Catalog.«ramah-h7414i»,Catalog.hazor,Catalog.kedesh,Catalog.edrei,Catalog.«en-hazor»,Catalog.yiron,Catalog.«migdal-el»,Catalog.horem,Catalog.«beth-anath»,Catalog.«beth-shemesh-h1053i»]) :
    sevenLots.idxOf "Nephtali" + 1 = 6 ∧ (edge Catalog.naphtali).getLast? = some Catalog.jordan ∧
  (turn ++ forts).Nodup ∧ Catalog.naphtali ∉ neighbors ∧ forts.length = 16 ∧ 19 - forts.length = 3 ∧
  12 + 16 + 22 + 19 = 69 := by
  rw [route,way,touch,fortified]
  decide

/-! Jos.19.40 Jos.19.41 Jos.19.42 Jos.19.43 Jos.19.44 Jos.19.45 Jos.19.46 Jos.19.47 Jos.19.48 | tribe-dan dan-h1835h zorah eshtaol beth-shemesh aijalon shaalbim ithlah elon-h0356i timnah ekron eltekeh gibbethon baalath-h1191g jehud bene-berak gath-rimmon me-jarkon rakkon joppa dan | Where did Dan go when its land was too small?
Dan receives the seventh lot extending toward Joppe. The narrative then describes another capture. Lesem takes the name Dan after the ancestor. Distinguish the person, tribe and name of the city. -/
theorem danLast (ancestor : Catalog.Entry → Talmud.Person)
    (father : ancestor Catalog.«tribe-dan» = Catalog.«dan-h1835h»)
    (road : Catalog.Entry → List Catalog.Entry)
    (towns : road Catalog.«tribe-dan» = [Catalog.zorah,Catalog.eshtaol,Catalog.«beth-shemesh»,Catalog.aijalon,Catalog.shaalbim,Catalog.ithlah,Catalog.«elon-h0356i»,Catalog.timnah,Catalog.ekron,Catalog.eltekeh,Catalog.gibbethon,Catalog.«baalath-h1191g»,Catalog.jehud,Catalog.«bene-berak»,Catalog.«gath-rimmon»,Catalog.«me-jarkon»,Catalog.rakkon,Catalog.joppa])
    (namedFor : Talmud.Person → Catalog.Entry)
    (lesem : namedFor Catalog.«dan-h1835h» = Catalog.dan) :
    sevenLots.getLast? = some "Dan" ∧ (road Catalog.«tribe-dan»).getLast? = some Catalog.joppa ∧
  namedFor (ancestor Catalog.«tribe-dan») ∉ road Catalog.«tribe-dan» ∧ namedFor (ancestor Catalog.«tribe-dan») ≠ Catalog.«tribe-dan» := by
  rw [father,lesem,towns]
  decide

/-! Jos.19.49 Jos.19.50 Jos.19.51 | joshua nun israel timnath-heres ephraim ephraim-mount eleazar shiloh | What did Josue receive?
After the tribes, Israel grants Josue son of Nun the town he requested in mount Ephraim. Eleazar and Josue complete the division at Silo. The town granted and the site of the division have distinct keys. -/
theorem josueLast (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.joshua = Catalog.nun)
    (gives : Talmud.Person → Talmud.Person → Catalog.Entry)
    (last : gives Catalog.israel Catalog.joshua = Catalog.«timnath-heres»)
    (district : Catalog.Entry → Talmud.Person × Catalog.Entry)
    (town : district Catalog.«timnath-heres» = (Catalog.ephraim,Catalog.«ephraim-mount»))
    (finish : Talmud.Person → Talmud.Person → Catalog.Entry)
    (place : finish Catalog.eleazar Catalog.joshua = Catalog.shiloh) :
    district (gives Catalog.israel Catalog.joshua) = (Catalog.ephraim,Catalog.«ephraim-mount») ∧
  gives Catalog.israel Catalog.joshua ≠ finish Catalog.eleazar Catalog.joshua ∧ father Catalog.joshua ≠ Catalog.eleazar := by
  rw [last,town,place,son]
  decide

end Bible.JoshuaLots
