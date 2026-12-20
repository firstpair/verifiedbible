import Bible.Catalog

namespace Bible.OneChroniclesArk

-- The tribes coming to Hebron and their numbers as given (12:24–37).
def toHebron : List (String × Nat) :=
  [("Juda", 6800), ("Simeon", 7100), ("Levi", 4600), ("Joiada of Aaron", 3700), ("Benjamin", 3000),
   ("Ephraim", 20800), ("half Manasses", 18000), ("Zabulon", 50000), ("Nephtali", 37000),
   ("Dan", 28600), ("Aser", 40000), ("beyond the Jordan", 120000)]

-- The Levite families gathered for the ark: (head, brethren) (15:5–10).
def arkLevites : List (String × Nat) :=
  [("Uriel", 120), ("Asaia", 220), ("Joel", 130), ("Semeias", 200), ("Eliel", 80), ("Aminadab", 112)]

/-! 1Ch.10.1 1Ch.10.2 1Ch.10.3 1Ch.10.4 1Ch.10.5 1Ch.10.6 | philistia israel gilboa-mount saul jonathan abinadab malchi-shua | How did Saul die?
The archers wound Saul. His armourbearer refuses the order and Saul falls on his own sword. The king and three named sons make four members of the royal family in this notice. -/
theorem saulFell (battle : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (sons : Talmud.Person → List Talmud.Person)
    (wounded obeyed fell : Talmud.Person → Prop)
    (a : battle Catalog.philistia Catalog.israel = Catalog.«gilboa-mount»)
    (b : sons Catalog.saul = [Catalog.jonathan,Catalog.abinadab,Catalog.«malchi-shua»])
    (c : wounded Catalog.saul ∧ ¬ obeyed Catalog.saul)
    (turn : ∀ p, wounded p → ¬ obeyed p → fell p) :
    (∃ p, fell p ∧ (List.cons p (sons p)).length = 4 ∧ (List.cons p (sons p)).Nodup) ∧
    battle Catalog.philistia Catalog.israel ≠ Catalog.philistia := by
  refine ⟨⟨Catalog.saul,turn _ c.1 c.2,?_⟩,?_⟩
  · rw [b]; decide
  · rw [a]; decide

/-! 1Ch.10.7 1Ch.10.8 1Ch.10.9 1Ch.10.10 | israel philistia saul gilboa-mount dagon | What did the Philistines do with Saul’s head?
The people of Israel abandoned their cities and the Philistines occupied them. The victors found Saul on Gelboe. The notice places his head in the temple of Dagon. -/
theorem dagon (occupier : Talmud.Person → Catalog.Entry)
    (found : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (dedicated : Talmud.Person → String → Catalog.Entry)
    (a : occupier Catalog.israel = Catalog.philistia)
    (b : found Catalog.philistia Catalog.saul = Catalog.«gilboa-mount»)
    (c : dedicated Catalog.saul "head" = Catalog.dagon) :
    found (occupier Catalog.israel) Catalog.saul = Catalog.«gilboa-mount» ∧
    dedicated Catalog.saul "head" = Catalog.dagon ∧ found (occupier Catalog.israel) Catalog.saul ≠ dedicated Catalog.saul "head" := by
  rw [a,b,c]
  decide

/-! 1Ch.10.11 1Ch.10.12 1Ch.10.13 1Ch.10.14 | philistia saul jabesh gilead david jesse | Why did Saul die?
Jabes in Galaad recovers the bodies after the Philistine action and fasts for seven days. The chronicle connects Saul’s disobedience and consultation with the transfer of rule to David son of Isai. -/
theorem iniquities (town : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (land : Catalog.Entry → Catalog.Entry)
    (fast : Catalog.Entry → Nat)
    (disobeyed consulted : Talmud.Person → Prop)
    (next father : Talmud.Person → Talmud.Person)
    (a : town Catalog.philistia Catalog.saul = Catalog.jabesh ∧ land Catalog.jabesh = Catalog.gilead ∧ fast Catalog.jabesh = 7)
    (b : disobeyed Catalog.saul ∧ consulted Catalog.saul)
    (c : disobeyed Catalog.saul → consulted Catalog.saul → next Catalog.saul = Catalog.david)
    (d : father Catalog.david = Catalog.jesse) :
    land (town Catalog.philistia Catalog.saul) = Catalog.gilead ∧ fast (town Catalog.philistia Catalog.saul) = 7 ∧
    father (next Catalog.saul) = Catalog.jesse ∧ next Catalog.saul ≠ Catalog.saul := by
  rw [a.1,a.2.1,a.2.2,c b.1 b.2,d]
  decide

/-! 1Ch.11.1 1Ch.11.2 1Ch.11.3 | israel david saul samuel hebron | What did Israel say at Hebron?
Israel claims kinship with David at Hebron. The elders distinguish his earlier leadership under Saul from the anointing which accords with the word through Samuel. -/
theorem boneAndFlesh (kin : Talmud.Person → Talmud.Person → Prop)
    (led : Talmud.Person → Talmud.Person → Talmud.Person)
    (word : Talmud.Person → Talmud.Person → Talmud.Person)
    (anointed : Talmud.Person → Catalog.Entry → Talmud.Person)
    (a : kin Catalog.israel Catalog.david)
    (b : led Catalog.israel Catalog.saul = Catalog.david)
    (c : word Catalog.samuel Catalog.israel = Catalog.david)
    (d : anointed Catalog.israel Catalog.hebron = word Catalog.samuel Catalog.israel) :
    kin Catalog.israel (anointed Catalog.israel Catalog.hebron) ∧ led Catalog.israel Catalog.saul = anointed Catalog.israel Catalog.hebron ∧
    anointed Catalog.israel Catalog.hebron ≠ Catalog.saul := by
  rw [d,c,b]
  exact ⟨a,rfl,by decide⟩

/-! 1Ch.11.4 1Ch.11.5 1Ch.11.6 1Ch.11.7 1Ch.11.8 1Ch.11.9 | israel jerusalem jebusites joab zeruiah david millo | Who first struck the Jebusites?
David promises command to the first to strike the Jebusites. Joab son of Sarvia goes up first. He later builds the rest of the city after David builds from Mello. -/
theorem joabFirst (city : Talmud.Person → Catalog.Entry)
    (first commander : Catalog.Entry → Talmud.Person)
    (mother : Talmud.Person → Talmud.Person)
    (began : Talmud.Person → Catalog.Entry)
    (rest : Catalog.Entry → Talmud.Person)
    (a : city Catalog.israel = Catalog.jerusalem)
    (b : first Catalog.jebusites = Catalog.joab ∧ mother Catalog.joab = Catalog.zeruiah)
    (c : commander Catalog.jerusalem = first Catalog.jebusites)
    (d : began Catalog.david = Catalog.millo ∧ rest Catalog.jerusalem = Catalog.joab) :
    mother (commander (city Catalog.israel)) = Catalog.zeruiah ∧ commander (city Catalog.israel) = rest Catalog.jerusalem ∧
    rest Catalog.jerusalem ≠ Catalog.david ∧ began Catalog.david ≠ city Catalog.israel := by
  rw [a,c,b.1,b.2,d.2,d.1]
  decide

/-! 1Ch.11.10 1Ch.11.11 1Ch.11.12 1Ch.11.13 1Ch.11.14 | david israel jashobeam eleazar-h0499i hachmonite dodo ahoah philistia ephes-dammim | Who were the first mighties?
Jesbaam is first and Eleazar follows him. The first has the spear notice of three hundred. The second is with David at the barley field. The name Dodo follows the Hebrew patronymic where Douay reads a kinship term. -/
theorem jesbaam (chiefs : Talmud.Person → Talmud.Person → List Talmud.Person)
    (clan : Talmud.Person → Catalog.Entry)
    (father descent : Talmud.Person → Talmud.Person)
    (wounded : Talmud.Person → Nat)
    (stood : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry)
    (a : chiefs Catalog.david Catalog.israel = [Catalog.jashobeam,Catalog.«eleazar-h0499i»])
    (b : clan Catalog.jashobeam = Catalog.hachmonite ∧ wounded Catalog.jashobeam = 300)
    (c : father Catalog.«eleazar-h0499i» = Catalog.dodo ∧ descent Catalog.dodo = Catalog.ahoah)
    (d : stood Catalog.david Catalog.«eleazar-h0499i» Catalog.philistia = Catalog.«ephes-dammim») :
    (∃ p, (chiefs Catalog.david Catalog.israel).head? = some p ∧ clan p = Catalog.hachmonite ∧ wounded p = 3 * 100) ∧
    ∃ q, (chiefs Catalog.david Catalog.israel)[1]? = some q ∧ descent (father q) = Catalog.ahoah ∧ stood Catalog.david q Catalog.philistia = Catalog.«ephes-dammim» := by
  rw [a]
  exact ⟨⟨Catalog.jashobeam,rfl,b⟩,Catalog.«eleazar-h0499i»,rfl,by rw [c.1,c.2],d⟩

/-! 1Ch.11.15 1Ch.11.16 1Ch.11.17 1Ch.11.18 1Ch.11.19 | philistia rephaim-valley david adullam bethlehem | Why did David pour out the water?
Three captains cross the Philistine camp to bring water from Bethlehem to David near Odollam. He treats the danger of their lives as a reason to offer it and decline to drink. -/
theorem pouredOut (camp : Catalog.Entry → Catalog.Entry)
    (hold source : Talmud.Person → Catalog.Entry)
    (bearers : Catalog.Entry → Talmud.Person → Nat)
    (peril offered drank : Talmud.Person → Catalog.Entry → Prop)
    (a : camp Catalog.philistia = Catalog.«rephaim-valley» ∧ hold Catalog.david = Catalog.adullam)
    (b : source Catalog.david = Catalog.bethlehem ∧ bearers Catalog.bethlehem Catalog.david = 3)
    (c : peril Catalog.david Catalog.bethlehem)
    (d : ∀ place, peril Catalog.david place → offered Catalog.david place ∧ ¬ drank Catalog.david place) :
    [camp Catalog.philistia,hold Catalog.david,source Catalog.david].Nodup ∧ bearers (source Catalog.david) Catalog.david = 3 ∧
    offered Catalog.david (source Catalog.david) ∧ ¬ drank Catalog.david (source Catalog.david) := by
  rw [a.1,a.2,b.1,b.2]
  exact ⟨by decide,rfl,d _ c⟩

/-! 1Ch.11.20 1Ch.11.21 1Ch.11.22 1Ch.11.23 1Ch.11.24 1Ch.11.25 | joab abishai benaiah jehoiada-h3077g kabzeel ariel moab egypt david | What did Banaias do?
Banaias son of Joiada of Cabseel is credited with two ariels in Moab, the lion in the pit and the Egyptian. The Egyptian’s five cubits measure stature. Abisai’s three hundred belong to a different notice. -/
theorem banaias (brother father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (spear : Talmud.Person → Nat)
    (targets : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (stature : Catalog.Entry → Nat)
    (counsellor : Talmud.Person → Talmud.Person)
    (a : brother Catalog.joab = Catalog.abishai ∧ spear Catalog.abishai = 300)
    (b : father Catalog.benaiah = Catalog.«jehoiada-h3077g» ∧ home Catalog.benaiah = Catalog.kabzeel)
    (c : targets Catalog.benaiah Catalog.ariel Catalog.moab = 2 ∧ stature Catalog.egypt = 5)
    (d : counsellor Catalog.david = Catalog.benaiah) :
    father (counsellor Catalog.david) = Catalog.«jehoiada-h3077g» ∧ home (counsellor Catalog.david) ≠ Catalog.moab ∧
    targets (counsellor Catalog.david) Catalog.ariel Catalog.moab + 1 + 1 = 4 ∧ stature Catalog.egypt = 5 ∧
    spear (brother Catalog.joab) = 300 ∧ counsellor Catalog.david ≠ brother Catalog.joab := by
  rw [d,b.1,b.2,c.1,c.2,a.1,a.2]
  decide

/-! 1Ch.11.26 1Ch.11.27 1Ch.11.28 1Ch.11.29 1Ch.11.30 1Ch.11.31 1Ch.11.32 1Ch.11.33 1Ch.11.34 1Ch.11.35 1Ch.11.36 1Ch.11.37 1Ch.11.38 1Ch.11.39 1Ch.11.40 1Ch.11.41 1Ch.11.42 1Ch.11.43 1Ch.11.44 1Ch.11.45 1Ch.11.46 | asahel elhanan-h0445h shammah-h8048h helez ira abiezer-h0044g sibbecai zalmon maharai heleb ittai-h0863h benaiah-h1141h hiddai abi-albon azmaveth-h5820g eliahba jonathan-h3083j ahiam eliphal hepher-h2660h ahijah-h0281l hezro naarai joel-h3100m mibhar zelek naharai ira-h5896i gareb uriah zabad-h2066i adina hanan-h2605i joshaphat uzzia shama jeiel-h3273h jediael-h3043h joha eliel-h0447j jeribai joshaviah ithmah eliel-h0447k obed-h5744i jaasiel joab dodo-h1734i ikkesh ahoah baanah-h1196h ribai benjamin jashen shammah-h8048i sharar ur-h0218a ezbai nathan-h5416i father-of-nathan hagri zeruiah heth ahlai shiza reuben maacah-h4601o hotham-h2369h shimri elnaam bethlehem harod pelonites tekoa anathoth hushathites netophah gibeah pirathon gaash beth-arabah bahurim shaalbim gizonites hararites mecherathites carmel ammon beeroth ithrites mithnites ashtaroth aroer-h6177g tizites mezobaites moab mahavites | How many individually named warriors run from Asael to Jasiel?
There are 46 keys for named warriors in these verses. The count excludes the unnamed sons of Assem, Adina’s thirty companions as a group, family references and places. Hurai of the torrent Gaas is thirteenth. Two men called Ira and two called Eliel have distinct keys. -/
theorem roll (warriors kin : List Talmud.Person)
    (origins : List Catalog.Entry)
    (reach : Talmud.Person → Catalog.Entry)
    (a : warriors = [Catalog.asahel,Catalog.«elhanan-h0445h»,Catalog.«shammah-h8048h»,Catalog.helez,
       Catalog.ira,Catalog.«abiezer-h0044g»,Catalog.sibbecai,Catalog.zalmon,Catalog.maharai,
       Catalog.heleb,Catalog.«ittai-h0863h»,Catalog.«benaiah-h1141h»,Catalog.hiddai,
       Catalog.«abi-albon»,Catalog.«azmaveth-h5820g»,Catalog.eliahba,Catalog.«jonathan-h3083j»,
       Catalog.ahiam,Catalog.eliphal,Catalog.«hepher-h2660h»,Catalog.«ahijah-h0281l»,
       Catalog.hezro,Catalog.naarai,Catalog.«joel-h3100m»,Catalog.mibhar,Catalog.zelek,
       Catalog.naharai,Catalog.«ira-h5896i»,Catalog.gareb,Catalog.uriah,Catalog.«zabad-h2066i»,
       Catalog.adina,Catalog.«hanan-h2605i»,Catalog.joshaphat,Catalog.uzzia,Catalog.shama,
       Catalog.«jeiel-h3273h»,Catalog.«jediael-h3043h»,Catalog.joha,Catalog.«eliel-h0447j»,
       Catalog.jeribai,Catalog.joshaviah,Catalog.ithmah,Catalog.«eliel-h0447k»,
       Catalog.«obed-h5744i»,Catalog.jaasiel])
    (b : kin = [Catalog.joab,Catalog.«dodo-h1734i»,Catalog.ikkesh,Catalog.ahoah,Catalog.«baanah-h1196h»,
       Catalog.ribai,Catalog.benjamin,Catalog.jashen,Catalog.«shammah-h8048i»,Catalog.sharar,
       Catalog.«ur-h0218a»,Catalog.ezbai,Catalog.«nathan-h5416i»,Catalog.«father-of-nathan»,
       Catalog.hagri,Catalog.zeruiah,Catalog.heth,Catalog.ahlai,Catalog.shiza,
       Catalog.reuben,Catalog.«maacah-h4601o»,Catalog.«hotham-h2369h»,Catalog.shimri,
       Catalog.elnaam])
    (c : origins = [Catalog.bethlehem,Catalog.harod,Catalog.pelonites,Catalog.tekoa,Catalog.anathoth,
       Catalog.hushathites,Catalog.netophah,Catalog.gibeah,Catalog.pirathon,Catalog.gaash,
       Catalog.«beth-arabah»,Catalog.bahurim,Catalog.shaalbim,Catalog.gizonites,
       Catalog.hararites,Catalog.mecherathites,Catalog.carmel,Catalog.ammon,Catalog.beeroth,
       Catalog.ithrites,Catalog.mithnites,Catalog.ashtaroth,Catalog.«aroer-h6177g»,
       Catalog.tizites,Catalog.mezobaites,Catalog.moab,Catalog.mahavites])
    (d : reach Catalog.hiddai = Catalog.gaash) :
    warriors.length = 46 ∧ warriors.Nodup ∧ warriors.head? = some Catalog.asahel ∧ warriors.getLast? = some Catalog.jaasiel ∧
    warriors[12]? = some Catalog.hiddai ∧ reach Catalog.hiddai ∈ origins ∧ Catalog.jashen ∈ kin ∧ Catalog.jashen ∉ warriors ∧
    Catalog.adina ∈ warriors ∧ Catalog.shiza ∉ warriors ∧ Catalog.«eliel-h0447j» ≠ Catalog.«eliel-h0447k» := by
  rw [a,b,c,d]
  decide

/-! 1Ch.12.1 1Ch.12.2 1Ch.12.3 1Ch.12.4 1Ch.12.5 1Ch.12.6 1Ch.12.7 | saul kish benjamin david ziklag ahiezer-h0295h joash-h3101l jeziel pelet beracah jehu-h3058k ishmaiah jeremiah-h3414i jahaziel-h3166g johanan-h3076g jozabad-h3107h eluzai jerimoth-h3406j bealiah shemariah shephatiah-h8203i elkanah-h0511l isshiah-h3449h azarel joezer jashobeam-h3434h joelah zebadiah shemaah gibeah azmaveth-h5820i anathoth gibeon gederah haruphites korah jeroham-h3395k gedor | How did the Benjamites fight?
The Benjamites use either hand for stones and arrows. The five groups of names in the notice about David at Siceleg have six, five, five, five and two entries. The place keys follow the separate origins. -/
theorem eitherHand (gathered : Talmud.Person → Catalog.Entry → List (List Talmud.Person))
    (family father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (hand : Talmud.Person → Bool → Prop)
    (a : father Catalog.saul = Catalog.kish ∧ family Catalog.saul = Catalog.benjamin)
    (b : gathered Catalog.david Catalog.ziklag = [[Catalog.«ahiezer-h0295h»,Catalog.«joash-h3101l»,Catalog.jeziel,Catalog.pelet,
       Catalog.beracah,Catalog.«jehu-h3058k»],
       [Catalog.ishmaiah,Catalog.«jeremiah-h3414i»,Catalog.«jahaziel-h3166g»,Catalog.«johanan-h3076g»,
       Catalog.«jozabad-h3107h»],
       [Catalog.eluzai,Catalog.«jerimoth-h3406j»,Catalog.bealiah,Catalog.shemariah,
       Catalog.«shephatiah-h8203i»],
       [Catalog.«elkanah-h0511l»,Catalog.«isshiah-h3449h»,Catalog.azarel,Catalog.joezer,
       Catalog.«jashobeam-h3434h»],[Catalog.joelah,Catalog.zebadiah]])
    (c : father Catalog.«ahiezer-h0295h» = Catalog.shemaah ∧ home Catalog.shemaah = Catalog.gibeah ∧ father Catalog.pelet = Catalog.«azmaveth-h5820i»)
    (d : home Catalog.«jehu-h3058k» = Catalog.anathoth ∧ home Catalog.ishmaiah = Catalog.gibeon ∧ home Catalog.«jozabad-h3107h» = Catalog.gederah)
    (e : home Catalog.«shephatiah-h8203i» = Catalog.haruphites ∧ family Catalog.«jashobeam-h3434h» = Catalog.korah)
    (f : father Catalog.joelah = Catalog.«jeroham-h3395k» ∧ home Catalog.«jeroham-h3395k» = Catalog.gedor)
    (both : ∀ side, hand Catalog.benjamin side) :
    let groups := gathered Catalog.david Catalog.ziklag
    groups.map List.length = [6,5,5,5,2] ∧ groups.flatten.length = 23 ∧
    hand (family Catalog.saul) true ∧ hand (family Catalog.saul) false ∧ father Catalog.saul ≠ father Catalog.pelet ∧
    family Catalog.«jashobeam-h3434h» ≠ family Catalog.saul ∧ [home (father Catalog.«ahiezer-h0295h»),home Catalog.«jehu-h3058k»,
      home Catalog.ishmaiah,home Catalog.«jozabad-h3107h»,home Catalog.«shephatiah-h8203i»,home (father Catalog.joelah)].Nodup := by
  rw [b,a.1,a.2,c.1,c.2.1,c.2.2,d.1,d.2.1,d.2.2,e.1,e.2,f.1,f.2]
  exact ⟨rfl,rfl,both _,both _,by decide⟩

/-! 1Ch.12.8 1Ch.12.9 1Ch.12.10 1Ch.12.11 1Ch.12.12 1Ch.12.13 1Ch.12.14 1Ch.12.15 | gad david ezer-h5829h obadiah-h5662l eliab-h0446j mishmannah jeremiah-h3414j attai-h6262h eliel-h0447l johanan-h3076h elzabad jeremiah-h3414k machbannai jordan | What were the men of Gad like?
Eleven captains of Gad cross the Jordan in the first month when the banks are flooded. Ezer heads the list. Jeremias and Jerenias occupy the fifth and tenth places. -/
theorem eleven (captains : Talmud.Person → Talmud.Person → List Talmud.Person)
    (crossing : Talmud.Person → Catalog.Entry → Nat)
    (overflows : Catalog.Entry → Nat → Prop)
    (a : captains Catalog.gad Catalog.david = [Catalog.«ezer-h5829h»,Catalog.«obadiah-h5662l»,Catalog.«eliab-h0446j»,Catalog.mishmannah,
       Catalog.«jeremiah-h3414j»,Catalog.«attai-h6262h»,Catalog.«eliel-h0447l»,
       Catalog.«johanan-h3076h»,Catalog.elzabad,Catalog.«jeremiah-h3414k»,Catalog.machbannai])
    (b : crossing Catalog.gad Catalog.jordan = 1)
    (c : overflows Catalog.jordan 1) :
    let party := captains Catalog.gad Catalog.david
    party.length = 11 ∧ party.Nodup ∧ party.head? = some Catalog.«ezer-h5829h» ∧
    party[4]? = some Catalog.«jeremiah-h3414j» ∧ party[9]? = some Catalog.«jeremiah-h3414k» ∧
    crossing Catalog.gad Catalog.jordan = 1 ∧ overflows Catalog.jordan (crossing Catalog.gad Catalog.jordan) := by
  rw [a,b]
  exact ⟨rfl,by decide,rfl,rfl,rfl,rfl,c⟩

/-! 1Ch.12.16 1Ch.12.17 1Ch.12.18 | david benjamin judah jesse amasai-h6022h | What did Amasai say?
Amasai addresses David as son of Isai. He says peace to David twice and once to his helpers. David receives those who came from Benjamin and Juda. -/
theorem peace (came : Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (greetings : Talmud.Person → Talmud.Person → Nat)
    (received : Talmud.Person → Talmud.Person → Prop)
    (a : came Catalog.david = [Catalog.benjamin,Catalog.judah])
    (b : father Catalog.david = Catalog.jesse)
    (c : greetings Catalog.«amasai-h6022h» Catalog.david = 2)
    (d : ∀ p ∈ came Catalog.david, received Catalog.david p) :
    father Catalog.david = Catalog.jesse ∧ greetings Catalog.«amasai-h6022h» Catalog.david + 1 = 3 ∧
    received Catalog.david Catalog.benjamin ∧ received Catalog.david Catalog.judah := by
  rw [b,c]
  exact ⟨rfl,rfl,d _ (by rw [a]; decide),d _ (by rw [a]; decide)⟩

/-! 1Ch.12.19 1Ch.12.20 1Ch.12.21 1Ch.12.22 | manasseh ziklag adnah jozabad jediael-h3043i michael-h4317m jozabad-h3107j elihu-h0453h zillethai philistia david saul | Who came of Manasses?
The list at Siceleg has eight positions in Douay and seven in Hebrew. Douay repeats Ednas after Michael. Both lists give two positions to Jozabad. The count is a comparison of entries. -/
theorem manasses (west east : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (sentBack : Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (a : west Catalog.manasseh Catalog.ziklag = [Catalog.adnah,Catalog.jozabad,Catalog.«jediael-h3043i»,Catalog.«michael-h4317m»,
       Catalog.adnah,Catalog.«jozabad-h3107j»,Catalog.«elihu-h0453h»,Catalog.zillethai])
    (b : east Catalog.manasseh Catalog.ziklag = [Catalog.adnah,Catalog.jozabad,Catalog.«jediael-h3043i»,Catalog.«michael-h4317m»,
       Catalog.«jozabad-h3107j»,Catalog.«elihu-h0453h»,Catalog.zillethai])
    (c : sentBack Catalog.philistia Catalog.david Catalog.saul) :
    let w := west Catalog.manasseh Catalog.ziklag
    let e := east Catalog.manasseh Catalog.ziklag
    sentBack Catalog.philistia Catalog.david Catalog.saul ∧ w.length = e.length + 1 ∧ w[4]? = some Catalog.adnah ∧
    w.take 4 ++ w.drop 5 = e ∧ ¬ w.Nodup ∧ e.Nodup ∧ Catalog.jozabad ≠ Catalog.«jozabad-h3107j» := by
  rw [a,b]
  exact ⟨c,by decide⟩

/-! 1Ch.12.23 1Ch.12.24 1Ch.12.25 1Ch.12.26 1Ch.12.27 1Ch.12.28 1Ch.12.29 1Ch.12.30 1Ch.12.31 | hebron david judah simeon levi jehoiada-h3077g benjamin ephraim manasseh saul aaron zadok tribe-manasseh | How many came of Juda, Simeon and Levi?
Juda, Simeon and Levi supply 18,500 in the first three figures. The first seven contingent counts reach 64,000. The twenty-two chiefs with Sadoc are counted separately here. -/
theorem juda (arrivals : Catalog.Entry → Talmud.Person → List (Talmud.Person × Nat))
    (fromKing : Talmud.Person → Talmud.Person)
    (line : Talmud.Person → Talmud.Person)
    (chiefs : Talmud.Person → Nat)
    (half : Talmud.Person → Catalog.Entry)
    (a : arrivals Catalog.hebron Catalog.david = [(Catalog.judah,6800),(Catalog.simeon,7100),(Catalog.levi,4600),
       (Catalog.«jehoiada-h3077g»,3700),(Catalog.benjamin,3000),(Catalog.ephraim,20800),(Catalog.manasseh,18000)])
    (b : fromKing Catalog.david = Catalog.saul ∧ line Catalog.«jehoiada-h3077g» = Catalog.aaron)
    (c : chiefs Catalog.zadok = 22 ∧ half Catalog.manasseh = Catalog.«tribe-manasseh») :
    let rows := arrivals Catalog.hebron Catalog.david
    ((rows.take 3).map Prod.snd).sum = 18500 ∧ (rows.map Prod.snd).sum = 64000 ∧
    rows.map Prod.snd = (toHebron.take 7).map Prod.snd ∧ fromKing Catalog.david ≠ line Catalog.«jehoiada-h3077g» ∧
    chiefs Catalog.zadok < 3000 ∧ half Catalog.manasseh = Catalog.«tribe-manasseh» := by
  rw [a,b.1,b.2,c.1,c.2]
  decide

/-! 1Ch.12.32 1Ch.12.33 1Ch.12.34 1Ch.12.35 1Ch.12.36 1Ch.12.37 | issachar israel naphtali zebulun dan asher jordan reuben gad manasseh tribe-manasseh | Who knew the times?
Two hundred leaders from Issachar advise Israel. Those leaders and the thousand leaders from Nephtali are reported separately from the five contingent figures ending with 120,000 across the Jordan. -/
theorem beyond (advisers : Talmud.Person → Talmud.Person → Nat)
    (leaders : Talmud.Person → Nat)
    (crossed : Catalog.Entry → List Talmud.Person)
    (half : Talmud.Person → Catalog.Entry)
    (arms : Talmud.Person → Nat)
    (force : Catalog.Entry → Nat)
    (a : advisers Catalog.issachar Catalog.israel = 200 ∧ leaders Catalog.naphtali = 1000)
    (b : arms Catalog.zebulun = 50000 ∧ arms Catalog.naphtali = 37000 ∧ force Catalog.dan = 28600 ∧ arms Catalog.asher = 40000)
    (c : crossed Catalog.jordan = [Catalog.reuben,Catalog.gad,Catalog.manasseh] ∧ half Catalog.manasseh = Catalog.«tribe-manasseh» ∧ force Catalog.jordan = 120000) :
    [arms Catalog.zebulun,arms Catalog.naphtali,force Catalog.dan,arms Catalog.asher,force Catalog.jordan] = (toHebron.drop 7).map Prod.snd ∧
    advisers Catalog.issachar Catalog.israel + leaders Catalog.naphtali = 1200 ∧ (crossed Catalog.jordan).length = 3 ∧
    (crossed Catalog.jordan).getLast? = some Catalog.manasseh ∧ half Catalog.manasseh ≠ Catalog.dan := by
  rw [b.1,b.2.1,b.2.2.1,b.2.2.2,c.2.2,a.1,a.2,c.1,c.2.1]
  decide

/-! 1Ch.12.23 1Ch.12.24 1Ch.12.25 1Ch.12.26 1Ch.12.27 1Ch.12.28 1Ch.12.29 1Ch.12.30 1Ch.12.31 1Ch.12.32 1Ch.12.33 1Ch.12.34 1Ch.12.35 1Ch.12.36 1Ch.12.37 1Ch.12.38 1Ch.12.39 1Ch.12.40 | israel david hebron issachar zebulun naphtali | How long did they feast?
Three days with David in Hebron. Counting one daily provision for each of the twelve recorded contingent figures gives 1,018,800 portions over three days. This conditional estimate omits separately reported leaders and unnumbered followers. -/
theorem threeDays (king : Talmud.Person → Talmud.Person)
    (days : Talmud.Person → Catalog.Entry → Nat)
    (suppliers : Catalog.Entry → List Talmud.Person)
    (a : king Catalog.israel = Catalog.david)
    (b : days Catalog.david Catalog.hebron = 3)
    (c : suppliers Catalog.hebron = [Catalog.issachar,Catalog.zebulun,Catalog.naphtali]) :
    toHebron.length = 12 ∧ (toHebron.map Prod.snd).sum = 339600 ∧
    days (king Catalog.israel) Catalog.hebron * (toHebron.map Prod.snd).sum = 1018800 ∧
    (suppliers Catalog.hebron).length = days (king Catalog.israel) Catalog.hebron := by
  rw [a,b,c]
  decide

/-! 1Ch.13.1 1Ch.13.2 1Ch.13.3 1Ch.13.4 1Ch.13.5 1Ch.13.6 | saul david levi israel nile hamath egypt kiriath-jearim judah | Why bring the ark again?
David contrasts the days of Saul with the present summons. The assembly includes the Levites and ranges from Sihor of Egypt to Emath. The ark is to come from Cariathiarim in Juda. -/
theorem sought (soughtIn : Talmud.Person → Prop)
    (sent : Talmud.Person → Talmud.Person → Prop)
    (bounds : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (ofLand : Catalog.Entry → Catalog.Entry)
    (origin : Talmud.Person → Catalog.Entry)
    (tribe : Catalog.Entry → Talmud.Person)
    (a : ¬ soughtIn Catalog.saul ∧ soughtIn Catalog.david)
    (b : sent Catalog.david Catalog.levi ∧ bounds Catalog.israel = (Catalog.nile,Catalog.hamath))
    (c : ofLand Catalog.nile = Catalog.egypt)
    (d : origin Catalog.david = Catalog.«kiriath-jearim» ∧ tribe Catalog.«kiriath-jearim» = Catalog.judah) :
    soughtIn Catalog.david ∧ ¬ soughtIn Catalog.saul ∧ sent Catalog.david Catalog.levi ∧ ofLand (bounds Catalog.israel).1 = Catalog.egypt ∧
    (bounds Catalog.israel).2 ≠ origin Catalog.david ∧ tribe (origin Catalog.david) = Catalog.judah := by
  rw [b.2,d.1,d.2]
  exact ⟨a.2,a.1,b.1,c,by decide⟩

/-! 1Ch.13.7 1Ch.13.8 1Ch.13.9 1Ch.13.10 1Ch.13.11 | abinadab-h0041g uzzah ahio david israel nacon perez-uzza | Why was Oza struck?
Oza and his brother drive the cart from Abinadab’s house. At Chidon Oza touches the ark. The name Breach of Oza commemorates the death. The keys for the brother and the floor also connect the parallel in Samuel. -/
theorem breach (drivers : Talmud.Person → List Talmud.Person)
    (played : Talmud.Person → Talmud.Person → Prop)
    (touched struck : Talmud.Person → Talmud.Person → Prop)
    (named : Talmud.Person → Talmud.Person → Catalog.Entry)
    (a : drivers Catalog.«abinadab-h0041g» = [Catalog.uzzah,Catalog.ahio])
    (b : played Catalog.david Catalog.israel)
    (c : touched Catalog.uzzah Catalog.nacon)
    (d : ∀ p, touched p Catalog.nacon → struck p Catalog.nacon)
    (e : named Catalog.david Catalog.uzzah = Catalog.«perez-uzza») :
    played Catalog.david Catalog.israel ∧ ∃ p ∈ drivers Catalog.«abinadab-h0041g»,
      p ≠ Catalog.ahio ∧ struck p Catalog.nacon ∧ named Catalog.david p = Catalog.«perez-uzza» := by
  rw [a]
  exact ⟨b,Catalog.uzzah,by decide,by decide,d _ c,e⟩

/-! 1Ch.13.12 1Ch.13.13 1Ch.13.14 | david obed-edom gath | How long was the ark with Obededom?
The ark stays in the house of Obededom the Gethite for three months. The text supplies months. The calculation of ninety days takes thirty days per month as an explicit convention. -/
theorem threeMonths (diverted : Talmud.Person → Talmud.Person)
    (fromTown : Talmud.Person → Catalog.Entry)
    (months : Talmud.Person → Nat)
    (daysPerMonth : Nat)
    (a : diverted Catalog.david = Catalog.«obed-edom»)
    (b : fromTown Catalog.«obed-edom» = Catalog.gath ∧ months Catalog.«obed-edom» = 3) :
    fromTown (diverted Catalog.david) = Catalog.gath ∧ months (diverted Catalog.david) = 3 ∧
    (months (diverted Catalog.david) * daysPerMonth = 90 ↔ daysPerMonth = 30) := by
  rw [a,b.1,b.2]
  exact ⟨rfl,rfl,by omega⟩

/-! 1Ch.3.5 1Ch.3.6 1Ch.3.7 1Ch.3.8 1Ch.3.9 1Ch.14.1 1Ch.14.2 1Ch.14.3 1Ch.14.4 1Ch.14.5 1Ch.14.6 1Ch.14.7 | tyre hiram david israel jerusalem shammua shobab nathan-h5416g solomon ibhar elishua elpelet nogah nepheg japhia elishama-h0476h eliada eliphelet | How many sons were born in Jerusalem?
Hiram sends to David from Tyre. The Jerusalem list gives thirteen distinct keys, including the two entries rendered Eliphalet. Baaliada here corresponds to Eliada in chapter 3. -/
theorem thirteen (king : Catalog.Entry → Talmud.Person)
    (rule recipient : Talmud.Person → Talmud.Person)
    (sons : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (a : king Catalog.tyre = Catalog.hiram ∧ recipient Catalog.hiram = Catalog.david ∧ rule Catalog.israel = Catalog.david)
    (b : sons Catalog.david Catalog.jerusalem = [Catalog.shammua,Catalog.shobab,Catalog.«nathan-h5416g»,Catalog.solomon,Catalog.ibhar,
       Catalog.elishua,Catalog.elpelet,Catalog.nogah,Catalog.nepheg,Catalog.japhia,
       Catalog.«elishama-h0476h»,Catalog.eliada,Catalog.eliphelet]) :
    let family := sons (rule Catalog.israel) Catalog.jerusalem
    rule Catalog.israel = recipient (king Catalog.tyre) ∧ family.length = 13 ∧ family.Nodup ∧
    family[6]? = some Catalog.elpelet ∧ family[12]? = some Catalog.eliphelet := by
  rw [a.2.2,a.1,a.2.1,b]
  decide

/-! 1Ch.14.8 1Ch.14.9 1Ch.14.10 1Ch.14.11 1Ch.14.12 | israel david philistia rephaim-valley baal-perazim | What did David do with the Philistines’ gods?
David compares the breach to divided waters. The Philistines spread out in the valley of Raphaim and are defeated at Baalpharasim, where he orders the abandoned gods burned. -/
theorem burnt (king : Talmud.Person → Talmud.Person)
    (camp : Catalog.Entry → Catalog.Entry)
    (victory : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (burn : Talmud.Person → Catalog.Entry → Prop)
    (a : king Catalog.israel = Catalog.david ∧ camp Catalog.philistia = Catalog.«rephaim-valley»)
    (b : victory Catalog.david Catalog.philistia = Catalog.«baal-perazim»)
    (c : burn Catalog.david Catalog.«baal-perazim») :
    let ruler := king Catalog.israel
    victory ruler Catalog.philistia ≠ camp Catalog.philistia ∧ burn ruler (victory ruler Catalog.philistia) := by
  dsimp only
  rw [a.1,a.2,b]
  exact ⟨by decide,c⟩

/-! 1Ch.14.13 1Ch.14.14 1Ch.14.15 1Ch.14.16 1Ch.14.17 | david philistia gibeon gezer | When was David to go out?
David is to wait for the sound above the trees before going out. The pursuit in this account runs from Gabaon to Gazera. -/
theorem pearTrees (signal departure : Talmud.Person → Nat)
    (route : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (a : signal Catalog.david ≤ departure Catalog.david)
    (b : route Catalog.david Catalog.philistia = [Catalog.gibeon,Catalog.gezer]) :
    ¬ departure Catalog.david < signal Catalog.david ∧ (route Catalog.david Catalog.philistia).head? = some Catalog.gibeon ∧
    (route Catalog.david Catalog.philistia).getLast? = some Catalog.gezer ∧ (route Catalog.david Catalog.philistia).Nodup := by
  rw [b]
  exact ⟨Nat.not_lt.mpr a,by decide⟩

/-! 1Ch.15.1 1Ch.15.2 1Ch.15.3 1Ch.15.4 | israel jerusalem david aaron levi | Who alone may carry the ark?
David gathers Israel to Jerusalem and calls the sons of Aaron and the Levites. The duty of carrying the ark is restricted to Levi. Being called to the gathering alone cannot establish that duty. -/
theorem levites (invited : Talmud.Person → Talmud.Person → Prop)
    (assembly : Talmud.Person → Catalog.Entry)
    (eligible : Talmud.Person → Prop)
    (a : assembly Catalog.israel = Catalog.jerusalem)
    (b : invited Catalog.david Catalog.aaron ∧ invited Catalog.david Catalog.levi)
    (c : ∀ group, eligible group → group = Catalog.levi)
    (d : eligible Catalog.levi) :
    assembly Catalog.israel = Catalog.jerusalem ∧ (∃ group, invited Catalog.david group ∧ eligible group) ∧
    ∀ group, eligible group → invited Catalog.david group := by
  refine ⟨a,⟨Catalog.levi,b.2,d⟩,?_⟩
  intro group h
  rw [c group h]
  exact b.2

/-! 1Ch.15.5 1Ch.15.6 1Ch.15.7 1Ch.15.8 1Ch.15.9 1Ch.15.10 | kohath uriel merari asaiah-h6222k gershon joel-h3100n elizaphan shemaiah-h8098g hebron-h2275b eliel uzziel amminadab-h5992h | How many Levites gathered under the six heads?
Six chiefs and 862 brethren give 868 when each chief is counted separately. The largest company follows Asaia. -/
theorem levitesSum (groups : List (Talmud.Person × Talmud.Person × Nat))
    (listed : groups = [(Catalog.kohath,Catalog.uriel,120),(Catalog.merari,Catalog.«asaiah-h6222k»,220),(Catalog.gershon,Catalog.«joel-h3100n»,130),
       (Catalog.elizaphan,Catalog.«shemaiah-h8098g»,200),(Catalog.«hebron-h2275b»,Catalog.eliel,80),(Catalog.uzziel,Catalog.«amminadab-h5992h»,112)]) :
    let counts := groups.map (fun g => g.2.2)
    counts = arkLevites.map Prod.snd ∧ counts.sum = 862 ∧ counts.sum + groups.length = 868 ∧
    (Catalog.merari,Catalog.«asaiah-h6222k»,220) ∈ groups ∧ ∀ n ∈ counts, n ≤ 220 := by
  rw [listed]
  decide

/-! 1Ch.15.11 1Ch.15.12 1Ch.15.13 1Ch.15.14 1Ch.15.15 | david zadok abiathar uriel asaiah-h6222k joel-h3100n shemaiah-h8098g eliel amminadab-h5992h levi moses israel | Why were they sanctified?
David calls two priests and the six heads. With the Levites sanctified, the second journey uses shoulders and staves under the command of Moses. -/
theorem shoulders (called : Talmud.Person → List Talmud.Person)
    (sanctified : Talmud.Person → Prop)
    (ordered carries : Talmud.Person → Talmud.Person → String)
    (a : called Catalog.david = [Catalog.zadok,Catalog.abiathar,Catalog.uriel,Catalog.«asaiah-h6222k»,
       Catalog.«joel-h3100n»,Catalog.«shemaiah-h8098g»,Catalog.eliel,Catalog.«amminadab-h5992h»])
    (b : sanctified Catalog.levi)
    (c : ordered Catalog.moses Catalog.israel = "shoulders and staves")
    (d : sanctified Catalog.levi → carries Catalog.levi Catalog.israel = ordered Catalog.moses Catalog.israel) :
    (called Catalog.david).length = 8 ∧ ((called Catalog.david).drop 2).length = 6 ∧
    carries Catalog.levi Catalog.israel = "shoulders and staves" ∧ carries Catalog.levi Catalog.israel ≠ "cart" := by
  rw [a,d b,c]
  decide

/-! 1Ch.15.16 1Ch.15.17 1Ch.15.18 1Ch.15.19 1Ch.15.20 1Ch.15.21 1Ch.15.22 1Ch.15.23 1Ch.15.24 | david levi chenaniah heman asaph jeduthun joel berechiah kishi merari zechariah-h2148a ben jaaziel shemiramoth jehiel-h3171g unni eliab-h0446k benaiah-h1141j maaseiah-h4641g mattithiah eliphelehu mikneiah obed-edom jeiel azaziah shebaniah-h7645g joshaphat-h3146h nethanel-h5417i amasai-h6022i zechariah-trumpet benaiah-trumpet eliezer-h0461j elkanah-h0511m jehiah-porter alamoth sheminith | Who sounded the cymbals of brass?
Heman, Asaph and Ethan play the cymbals. Eight players have psalteries, six have harps and seven priests sound trumpets. The names Zacharias and Banaias occur in both the psaltery list and the priestly list. The roles have separate keys. The Hebrew musical headings are Alamoth and Sheminith. -/
theorem cymbals (parts : Catalog.Entry → List Talmud.Person)
    (assigned : Talmud.Person → Talmud.Person → Talmud.Person)
    (father branch : Talmud.Person → Talmud.Person)
    (cymbals second psalteries harps trumpets doors : List Talmud.Person)
    (a : assigned Catalog.david Catalog.levi = Catalog.chenaniah)
    (b : cymbals = [Catalog.heman,Catalog.asaph,Catalog.jeduthun])
    (c : father Catalog.heman = Catalog.joel ∧ father Catalog.asaph = Catalog.berechiah ∧ father Catalog.jeduthun = Catalog.kishi ∧ branch Catalog.kishi = Catalog.merari)
    (d : second = [Catalog.«zechariah-h2148a»,Catalog.ben,Catalog.jaaziel,Catalog.shemiramoth,
       Catalog.«jehiel-h3171g»,Catalog.unni,Catalog.«eliab-h0446k»,Catalog.«benaiah-h1141j»,
       Catalog.«maaseiah-h4641g»,Catalog.mattithiah,Catalog.eliphelehu,Catalog.mikneiah,
       Catalog.«obed-edom»,Catalog.jeiel])
    (e : psalteries = [Catalog.«zechariah-h2148a»,Catalog.jaaziel,Catalog.shemiramoth,Catalog.«jehiel-h3171g»,
       Catalog.unni,Catalog.«eliab-h0446k»,Catalog.«maaseiah-h4641g»,Catalog.«benaiah-h1141j»])
    (f : harps = [Catalog.mattithiah,Catalog.eliphelehu,Catalog.mikneiah,Catalog.«obed-edom»,
       Catalog.jeiel,Catalog.azaziah])
    (g : trumpets = [Catalog.«shebaniah-h7645g»,Catalog.«joshaphat-h3146h»,Catalog.«nethanel-h5417i»,
       Catalog.«amasai-h6022i»,Catalog.«zechariah-trumpet»,Catalog.«benaiah-trumpet»,
       Catalog.«eliezer-h0461j»])
    (h : doors = [Catalog.berechiah,Catalog.«elkanah-h0511m»,Catalog.«obed-edom»,Catalog.«jehiah-porter»])
    (notes : parts Catalog.alamoth = psalteries ∧ parts Catalog.sheminith = harps) :
    cymbals.length = 3 ∧ assigned Catalog.david Catalog.levi ∉ cymbals ∧ (cymbals.map father).Nodup ∧
    branch (father Catalog.jeduthun) = Catalog.merari ∧ second.length = 14 ∧
    (parts Catalog.alamoth).length = 8 ∧ (parts Catalog.sheminith).length = 6 ∧
    trumpets.length = 7 ∧ (psalteries ++ trumpets).Nodup ∧
    doors.filter (fun p => harps.contains p) = [Catalog.«obed-edom»] ∧ Catalog.«jehiah-porter» ∉ second := by
  rw [notes.1,notes.2,a,b,d,e,f,g,h]
  simp only [List.map_cons,List.map_nil,c.1,c.2.1,c.2.2.1,c.2.2.2]
  decide

/-! 1Ch.15.25 1Ch.15.26 1Ch.15.27 1Ch.15.28 1Ch.15.29 | david israel obed-edom levi chenaniah michal saul | What did Michol see?
The elders come with David to Obededom’s house. Seven oxen and seven rams accompany the procession. Chonenias leads the singers. Michol daughter of Saul sees David dancing and despises him. -/
theorem despised (went : Talmud.Person → Talmud.Person → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (singers : Talmud.Person → Talmud.Person)
    (offering : Talmud.Person → Nat × Nat)
    (saw despised : Talmud.Person → Talmud.Person → Prop)
    (a : went Catalog.david Catalog.israel = Catalog.«obed-edom»)
    (b : offering Catalog.levi = (7,7) ∧ singers Catalog.levi = Catalog.chenaniah)
    (c : father Catalog.michal = Catalog.saul ∧ saw Catalog.michal Catalog.david ∧ despised Catalog.michal Catalog.david) :
    let pair := offering Catalog.levi
    pair.1 + pair.2 = 14 ∧ singers Catalog.levi ≠ went Catalog.david Catalog.israel ∧
    ∃ p, father p = Catalog.saul ∧ saw p Catalog.david ∧ despised p Catalog.david := by
  rw [b.1,b.2,a]
  exact ⟨rfl,by decide,Catalog.michal,c⟩

/-! 1Ch.16.1 1Ch.16.2 1Ch.16.3 1Ch.16.4 1Ch.16.5 1Ch.16.6 | david israel levi asaph zechariah-h2148a jaaziel shemiramoth jehiel-h3171g mattithiah eliab-h0446k benaiah-h1141j obed-edom jeiel benaiah-trumpet jahaziel-h3166h | What was given to every one?
David’s distribution provides a loaf, roasted beef and flour fried with oil to each recipient. Ten names occur in the list beginning with Asaph and two priests have the trumpets. -/
theorem portion (gave : Talmud.Person → Talmud.Person → List String)
    (officials : Talmud.Person → List Talmud.Person)
    (priests : List Talmud.Person)
    (a : gave Catalog.david Catalog.israel = ["loaf","roasted beef","flour fried with oil"])
    (b : officials Catalog.levi = [Catalog.asaph,Catalog.«zechariah-h2148a»,Catalog.jaaziel,Catalog.shemiramoth,
       Catalog.«jehiel-h3171g»,Catalog.mattithiah,Catalog.«eliab-h0446k»,Catalog.«benaiah-h1141j»,
       Catalog.«obed-edom»,Catalog.jeiel])
    (c : priests = [Catalog.«benaiah-trumpet»,Catalog.«jahaziel-h3166h»]) :
    (gave Catalog.david Catalog.israel).length = 3 ∧ (officials Catalog.levi).length = 10 ∧
    (officials Catalog.levi).head? = some Catalog.asaph ∧ priests.length = 2 ∧ (officials Catalog.levi ++ priests).Nodup := by
  rw [a,b,c]
  decide

/-! 1Ch.16.7 1Ch.16.8 1Ch.16.9 1Ch.16.10 1Ch.16.11 1Ch.16.12 1Ch.16.13 1Ch.16.14 | david asaph israel | Who leads the praise appointed by David?
Asaph leads the praise. The charge includes telling the deeds and remembering the wonders. The response is addressed to Israel. -/
theorem asaph (chief : Talmud.Person → Talmud.Person)
    (task : Talmud.Person → Talmud.Person → List String)
    (a : chief Catalog.david = Catalog.asaph)
    (b : task Catalog.asaph Catalog.israel = ["praise","call","tell","sing","seek","remember"]) :
    "tell" ∈ task (chief Catalog.david) Catalog.israel ∧ "remember" ∈ task (chief Catalog.david) Catalog.israel ∧
    chief Catalog.david ≠ Catalog.david := by
  rw [a,b]
  decide

/-! 1Ch.16.15 1Ch.16.16 1Ch.16.17 1Ch.16.18 1Ch.16.19 1Ch.16.20 1Ch.16.21 1Ch.16.22 | abraham isaac israel canaan | How long is the covenant remembered?
The song speaks of a thousand generations. It moves from Abraham and the oath to Isaac to Jacob, also called Israel, and names Chanaan as the inheritance. -/
theorem thousand (inheritance : Talmud.Person → Catalog.Entry)
    (line : List Talmud.Person)
    (generations : Talmud.Person → Nat)
    (a : line = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (b : inheritance Catalog.israel = Catalog.canaan)
    (c : generations Catalog.abraham = 1000) :
    line.Nodup ∧ line.length = 3 ∧ (∃ p, line.getLast? = some p ∧ inheritance p = Catalog.canaan) ∧
    line.length < generations Catalog.abraham := by
  rw [a,c]
  exact ⟨by decide,rfl,⟨Catalog.israel,rfl,b⟩,by decide⟩

/-! 1Ch.16.23 1Ch.16.24 1Ch.16.25 1Ch.16.26 1Ch.16.27 1Ch.16.28 1Ch.16.29 1Ch.16.30 | gentile lord | What are the gods of the nations?
The hymn addresses the nations and calls their gods idols. In a reading that excludes idols from making the heavens, none of those idols can be the maker celebrated in the hymn. -/
theorem idols (gods : Catalog.Entry → List Catalog.Entry)
    (idol madeHeavens : Catalog.Entry → Prop)
    (a : ∀ x ∈ gods Catalog.gentile, idol x)
    (b : ∀ x, idol x → ¬ madeHeavens x)
    (c : madeHeavens Catalog.lord) :
    Catalog.lord ∉ gods Catalog.gentile ∧ ∀ x ∈ gods Catalog.gentile, ¬ madeHeavens x := by
  exact ⟨fun h => b _ (a _ h) c,fun x h => b x (a x h)⟩

/-! 1Ch.16.31 1Ch.16.32 1Ch.16.33 1Ch.16.34 1Ch.16.35 1Ch.16.36 | israel | How long does his mercy endure?
The sea, fields and trees join the hymn. Reading the enduring mercy proclaimed by Israel as holding on every future day precludes a last day even after a proposed finite limit. -/
theorem forEver (praise : List String)
    (mercy : Talmud.Person → Nat → Prop)
    (a : praise = ["heavens","earth","sea","fields","trees"])
    (b : ∀ day, mercy Catalog.israel day) :
    "sea" ∈ praise ∧ ¬ ∃ last, ∀ d, mercy Catalog.israel d → d ≤ last := by
  rw [a]
  refine ⟨by decide,?_⟩
  rintro ⟨n,h⟩
  exact Nat.not_succ_le_self n (h _ (b (n+1)))

/-! 1Ch.16.37 1Ch.16.38 1Ch.16.39 1Ch.16.40 1Ch.16.41 1Ch.16.42 1Ch.16.43 | david asaph gibeon zadok obed-edom hosah heman jeduthun israel | Who stayed before the ark and who at Gabaon?
Asaph stays at the ark. Sadoc is at Gabaon. Obededom has sixty-eight brethren. Heman and Idithun lead thanksgiving. The two daily offerings give fourteen in a seven-day span. -/
theorem twoPlaces (leftAtArk : Talmud.Person → Talmud.Person)
    (beforeTent : Catalog.Entry → Talmud.Person)
    (porters singers : List Talmud.Person)
    (brethren : Talmud.Person → Nat)
    (offerings : Talmud.Person → List String)
    (a : leftAtArk Catalog.david = Catalog.asaph ∧ beforeTent Catalog.gibeon = Catalog.zadok)
    (b : porters = [Catalog.«obed-edom»,Catalog.hosah] ∧ brethren Catalog.«obed-edom» = 68)
    (c : singers = [Catalog.heman,Catalog.jeduthun])
    (d : offerings Catalog.israel = ["morning","evening"]) :
    leftAtArk Catalog.david ≠ beforeTent Catalog.gibeon ∧ (porters ++ singers).Nodup ∧
    (∃ p ∈ porters, brethren p = 68) ∧ 7 * (offerings Catalog.israel).length = 14 := by
  rw [a.1,a.2,b.1,c,d]
  exact ⟨by decide,by decide,⟨Catalog.«obed-edom»,by decide,b.2⟩,rfl⟩

end Bible.OneChroniclesArk
