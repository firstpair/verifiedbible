import Bible.Catalog

namespace Bible.TwoChroniclesOzias

-- Kings of Juda in these chapters: (king, age at accession, years) (24:1–29:1).
def kings : List (String × Nat × Nat) :=
  [("Joas", 7, 40), ("Amasias", 25, 29), ("Ozias", 16, 52), ("Joatham", 25, 16), ("Achaz", 20, 16), ("Ezechias", 25, 29)]

-- The sin offering at the cleansing: seven of each kind (29:21).
def sinOffering : List (String × Nat) := [("bullocks", 7), ("rams", 7), ("lambs", 7), ("he goats", 7)]

/-! 2Ch.24.1 2Ch.24.2 2Ch.24.3 | joash zibiah beersheba jerusalem jehoiada | How long was Joas good?
Joas son of Sebia of Bersabee begins at seven and reigns forty years in Jerusalem. The favorable description is qualified by the lifetime of Joiada. The limit is relevant to the later reversal. -/
theorem joas (mother : Talmud.Person → Talmud.Person)
    (home city : Talmud.Person → Catalog.Entry)
    (record : Talmud.Person → String × Nat × Nat)
    (alive good : Talmud.Person → Nat → Prop)
    (a : mother Catalog.joash = Catalog.zibiah ∧ home Catalog.zibiah = Catalog.beersheba ∧ city Catalog.joash = Catalog.jerusalem)
    (b : record Catalog.joash = ("Joas",7,40))
    (c : ∀ t, alive Catalog.jehoiada t → good Catalog.joash t) :
    home (mother Catalog.joash) ≠ city Catalog.joash ∧ kings.head? = some (record Catalog.joash) ∧
    ∀ t, ¬ good Catalog.joash t → ¬ alive Catalog.jehoiada t := by
  rw [a.1,a.2.1,a.2.2,b]
  exact ⟨by decide,rfl,fun t => mt (c t)⟩

/-! 2Ch.24.4 2Ch.24.5 2Ch.24.6 2Ch.24.7 2Ch.24.8 2Ch.24.9 2Ch.24.10 2Ch.24.11 | joash jehoiada levi israel moses judah jerusalem athaliah baal | How was the money gathered?
Joas questions Joiada about the delayed collection by the Levites. The proclamation in Juda and Jerusalem recalls Moses’ levy on Israel. Athalia’s use of the dedicated things for Baal precedes the repair. Each full chest returns empty for further collection. -/
theorem chest (asks : Talmud.Person → Talmud.Person → Talmud.Person)
    (levy : Talmud.Person → Talmud.Person)
    (proclaim : Talmud.Person → Catalog.Entry)
    (used : Talmud.Person → Catalog.Entry)
    (full paid left : Nat)
    (a : asks Catalog.joash Catalog.jehoiada = Catalog.levi ∧ levy Catalog.israel = Catalog.moses)
    (b : proclaim Catalog.judah = Catalog.jerusalem ∧ used Catalog.athaliah = Catalog.baal)
    (c : 0 < full ∧ paid = full ∧ left = full - paid) :
    asks Catalog.joash Catalog.jehoiada ≠ levy Catalog.israel ∧ proclaim Catalog.judah ≠ used Catalog.athaliah ∧
    0 < paid ∧ left = 0 := by
  rw [a.1,a.2,b.1,b.2]
  exact ⟨by decide,by decide,by omega⟩

/-! 2Ch.24.12 2Ch.24.13 2Ch.24.14 | jehoiada | What was made of the rest?
The workmen first complete the repairs. The balance comes before the king and Joiada for the vessels. With a positive balance, spending on repairs alone is strictly below the collection. -/
theorem rest (balance : Talmud.Person → Nat)
    (collected repairs : Nat)
    (a : repairs + balance Catalog.jehoiada = collected)
    (b : 0 < balance Catalog.jehoiada) :
    repairs < collected ∧ collected - repairs = balance Catalog.jehoiada := by
  omega

/-! 2Ch.24.15 2Ch.24.16 | jehoiada david israel | How old was Joiada?
The account gives the priest an age of 130 years and burial among the kings in the city of David. The reason it supplies is the good he did for Israel. -/
theorem joiada (age : Talmud.Person → Nat)
    (burial : Talmud.Person → Talmud.Person)
    (good : Talmud.Person → Talmud.Person → Prop)
    (royal : Talmud.Person → Prop)
    (a : age Catalog.jehoiada = 130 ∧ burial Catalog.jehoiada = Catalog.david)
    (b : good Catalog.jehoiada Catalog.israel)
    (c : good Catalog.jehoiada Catalog.israel → royal Catalog.jehoiada) :
    ∃ p, age p = 13*10 ∧ burial p = Catalog.david ∧ good p Catalog.israel ∧ royal p := by
  exact ⟨Catalog.jehoiada,a.1,a.2,b,c b⟩

/-! 2Ch.24.17 2Ch.24.18 2Ch.24.19 2Ch.24.20 2Ch.24.21 2Ch.24.22 | judah asherah jerusalem zechariah-h2148w jehoiada joash | What did Zacharias say when stoned?
After the return to the groves, Zacharias rebukes the people. Joas orders the death of a son of his own benefactor. The dying request that the Lord see and require it names the harm still to be answered for. -/
theorem require (service : Talmud.Person → Catalog.Entry)
    (place : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (kind orders : Talmud.Person → Talmud.Person → Prop)
    (last : Talmud.Person → List String)
    (a : service Catalog.judah = Catalog.asherah ∧ place Catalog.judah = Catalog.jerusalem)
    (b : father Catalog.«zechariah-h2148w» = Catalog.jehoiada ∧ kind Catalog.jehoiada Catalog.joash)
    (c : orders Catalog.joash Catalog.«zechariah-h2148w» ∧ last Catalog.«zechariah-h2148w» = ["see","require"]) :
    service Catalog.judah ≠ place Catalog.judah ∧ ∃ p, kind (father p) Catalog.joash ∧
    orders Catalog.joash p ∧ (last p).getLast? = some "require" := by
  rw [a.1,a.2]
  exact ⟨by decide,Catalog.«zechariah-h2148w»,by rw [b.1]; exact b.2,c.1,by rw [c.2]; rfl⟩

/-! 2Ch.24.15 2Ch.24.16 2Ch.24.23 2Ch.24.24 2Ch.24.25 2Ch.24.26 2Ch.24.27 | syria judah jerusalem damascus joash jozacar jehozabad shimeath shomer-h7763g ammon moab david jehoiada amaziah | How did a small Syrian army prevail?
The smaller Syrian force overcomes Juda and sends the spoils to Damascus. The two conspirators against Joas have mothers identified with Ammon and Moab. The burial in David’s city is distinct from burial among the kings granted to Joiada. -/
theorem small (number : Sum Talmud.Person Catalog.Entry → Nat)
    (spoils : Catalog.Entry → Catalog.Entry)
    (defeats : Catalog.Entry → Talmud.Person → Prop)
    (mother successor buried : Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (royal : Talmud.Person → Prop)
    (against : Talmud.Person → List Talmud.Person)
    (a : number (.inr Catalog.syria) < number (.inl Catalog.judah) ∧ defeats Catalog.syria Catalog.judah ∧ spoils Catalog.jerusalem = Catalog.damascus)
    (b : against Catalog.joash = [Catalog.jozacar,Catalog.jehozabad] ∧ mother Catalog.jozacar = Catalog.shimeath ∧ mother Catalog.jehozabad = Catalog.«shomer-h7763g»)
    (c : people Catalog.shimeath = Catalog.ammon ∧ people Catalog.«shomer-h7763g» = Catalog.moab)
    (d : buried Catalog.joash = Catalog.david ∧ ¬ royal Catalog.joash ∧ royal Catalog.jehoiada ∧ successor Catalog.joash = Catalog.amaziah) :
    (∃ p q, number (.inr p) < number (.inl q) ∧ defeats p q) ∧ spoils Catalog.jerusalem ≠ Catalog.jerusalem ∧
    ((against Catalog.joash).map (fun p => people (mother p))).Nodup ∧
    successor Catalog.joash ∉ against Catalog.joash ∧ buried Catalog.joash = Catalog.david ∧ (royal Catalog.jehoiada ∧ ¬ royal Catalog.joash) := by
  rw [a.2.2,b.1,d.2.2.2]
  refine ⟨⟨_,_,a.1,a.2.1⟩,by decide,?_,by decide,d.1,d.2.2.1,d.2.1⟩
  change [people (mother Catalog.jozacar),people (mother Catalog.jehozabad)].Nodup
  rw [b.2.1,b.2.2,c.1,c.2]
  decide

/-! 2Ch.25.1 2Ch.25.2 2Ch.25.3 2Ch.25.4 | amaziah jehoaddan jerusalem moses | Were the murderers’ children slain?
Amasias son of Joadan punishes the men who killed his father. Under the stated rule of Moses, a child’s relationship to one of these men cannot alone be a ground for the death penalty. -/
theorem ownSin (mother : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (follows : Talmud.Person → Talmud.Person)
    (punished guilty : Talmud.Person → Prop)
    (child : Talmud.Person → Talmud.Person → Prop)
    (a : mother Catalog.amaziah = Catalog.jehoaddan ∧ home Catalog.jehoaddan = Catalog.jerusalem)
    (b : follows Catalog.amaziah = Catalog.moses)
    (c : follows Catalog.amaziah = Catalog.moses → ∀ p, punished p → guilty p) :
    home (mother Catalog.amaziah) = Catalog.jerusalem ∧
    ¬ ∃ p q, punished p ∧ child q p ∧ ¬ guilty q ∧ punished q := by
  rw [a.1,a.2]
  refine ⟨rfl,?_⟩
  rintro ⟨p,q,_,_,n,h⟩
  exact n (c b _ h)

/-! 2Ch.25.5 2Ch.25.6 2Ch.25.7 2Ch.25.8 2Ch.25.9 2Ch.25.10 | amaziah judah benjamin israel ephraim | What of the hundred talents?
Amasias dismisses the 100,000 hired from Israel, identified here with Ephraim. The 300,000 mustered in Juda and Benjamin remain. The prophet says God can give more than that payment. The passage does not report a refund. -/
theorem moreThan (muster : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (hire : Talmud.Person → Talmud.Person → Nat × Nat)
    (dismissed : Talmud.Person → Talmud.Person)
    (possible : Nat)
    (a : muster Catalog.amaziah Catalog.judah Catalog.benjamin = 300000)
    (b : hire Catalog.amaziah Catalog.israel = (100000,100) ∧ dismissed Catalog.amaziah = Catalog.ephraim)
    (c : 100 < possible) :
    let paid := hire Catalog.amaziah Catalog.israel
    muster Catalog.amaziah Catalog.judah Catalog.benjamin = 3*paid.1 ∧ paid.1 = 1000*paid.2 ∧
    paid.2 < possible ∧ dismissed Catalog.amaziah ∉ [Catalog.judah,Catalog.benjamin] := by
  rw [a,b.1,b.2]
  exact ⟨rfl,rfl,c,by decide⟩

/-! 2Ch.25.11 2Ch.25.12 2Ch.25.13 | amaziah seir salt-valley judah sela samaria beth-horon-lower | How many of Seir fell?
The ten thousand at the valley of salt and the ten thousand at the rock are separate. The three thousand in the raid by the dismissed soldiers concern the towns of Juda along the route from Samaria to Bethoron. -/
theorem seir (battle : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (taken : Talmud.Person → Catalog.Entry → Nat)
    (raid : Talmud.Person → Catalog.Entry × Catalog.Entry × Nat)
    (a : battle Catalog.amaziah Catalog.seir Catalog.«salt-valley» = 10000)
    (b : taken Catalog.judah Catalog.sela = 10000)
    (c : raid Catalog.judah = (Catalog.samaria,Catalog.«beth-horon-lower»,3000)) :
    battle Catalog.amaziah Catalog.seir Catalog.«salt-valley» + taken Catalog.judah Catalog.sela = 20000 ∧
    (raid Catalog.judah).1 ≠ (raid Catalog.judah).2.1 ∧ (raid Catalog.judah).2.2 < taken Catalog.judah Catalog.sela := by
  rw [a,b,c]
  decide

/-! 2Ch.25.14 2Ch.25.15 2Ch.25.16 | seir amaziah edom | Why was Amasias rebuked?
The prophet points to the defeat of Edom. The gods brought from Seir and adored by Amasias had failed to deliver their own people. Veneration and power to save are separate claims here. -/
theorem gods (gods : Catalog.Entry → List Catalog.Entry)
    (venerates : Talmud.Person → Catalog.Entry → Prop)
    (saved : Catalog.Entry → Catalog.Entry → Prop)
    (a : ∃ g ∈ gods Catalog.seir, venerates Catalog.amaziah g)
    (b : ∀ g ∈ gods Catalog.seir, ¬ saved g Catalog.edom) :
    ∃ g, venerates Catalog.amaziah g ∧ ¬ saved g Catalog.edom := by
  obtain ⟨g,h,k⟩ := a
  exact ⟨_,k,b g h⟩

/-! 2Ch.25.17 2Ch.25.18 2Ch.25.19 2Ch.25.20 2Ch.25.21 2Ch.25.22 2Ch.25.23 2Ch.25.24 | israel joash-h3101j jehoahaz jehu judah amaziah joash ahaziah lebanon edom beth-shemesh jerusalem ephraim-gate corner-gate obed-edom samaria | How much wall did Joas break?
There are two men called Joas. The king of Israel takes Amasias, whose father is the other Joas. The taunt mentions Libanus and Edom, the battle is at Bethsames, and the 400 cubits of wall are in Jerusalem. The plunder goes to Samaria. -/
theorem wall (king father : Talmud.Person → Talmud.Person)
    (parable victory : Talmud.Person → Catalog.Entry)
    (took : Talmud.Person → Talmud.Person → Catalog.Entry)
    (breach : Catalog.Entry → Catalog.Entry × Catalog.Entry × Nat)
    (plunder : Talmud.Person → Catalog.Entry)
    (a : king Catalog.israel = Catalog.«joash-h3101j» ∧ father Catalog.«joash-h3101j» = Catalog.jehoahaz ∧ father Catalog.jehoahaz = Catalog.jehu)
    (b : king Catalog.judah = Catalog.amaziah ∧ father Catalog.amaziah = Catalog.joash ∧ father Catalog.joash = Catalog.ahaziah)
    (c : parable Catalog.«joash-h3101j» = Catalog.lebanon ∧ victory Catalog.amaziah = Catalog.edom)
    (d : took Catalog.«joash-h3101j» Catalog.amaziah = Catalog.«beth-shemesh»)
    (e : breach Catalog.jerusalem = (Catalog.«ephraim-gate»,Catalog.«corner-gate»,400) ∧ plunder Catalog.«obed-edom» = Catalog.samaria) :
    let i := king Catalog.israel
    let j := king Catalog.judah
    i ≠ father j ∧ father (father i) ≠ father (father j) ∧
    [parable i,victory j,took i j,Catalog.jerusalem,plunder Catalog.«obed-edom»].Nodup ∧
    (breach Catalog.jerusalem).1 ≠ (breach Catalog.jerusalem).2.1 ∧ (breach Catalog.jerusalem).2.2 = 4*100 := by
  dsimp only
  rw [a.1,b.1,b.2.1,b.2.2,a.2.1,a.2.2,c.1,c.2,d,e.1,e.2]
  decide

/-! 2Ch.25.25 2Ch.25.26 2Ch.25.27 2Ch.25.28 | judah amaziah joash israel joash-h3101j jehoahaz jerusalem lachish david | How long did Amasias outlive Joas?
Amasias, son of Joas of Juda, survives the other Joas, king of Israel, by fifteen years. The conspiracy is in Jerusalem and the killing in Lachis. Douay names the city of David for burial where Hebrew reads the city of Juda. -/
theorem fifteen (king father : Talmud.Person → Talmud.Person)
    (died : Talmud.Person → Nat)
    (plot killed : Talmud.Person → Catalog.Entry)
    (burial : Talmud.Person → Talmud.Person × Talmud.Person)
    (a : king Catalog.judah = Catalog.amaziah ∧ father Catalog.amaziah = Catalog.joash)
    (b : king Catalog.israel = Catalog.«joash-h3101j» ∧ father Catalog.«joash-h3101j» = Catalog.jehoahaz)
    (c : died Catalog.amaziah = died Catalog.«joash-h3101j» + 15)
    (d : plot Catalog.amaziah = Catalog.jerusalem ∧ killed Catalog.amaziah = Catalog.lachish ∧ burial Catalog.amaziah = (Catalog.david,Catalog.judah)) :
    let k := king Catalog.judah
    [father k,king Catalog.israel,father (king Catalog.israel)].Nodup ∧ died (king Catalog.israel) < died k ∧
    plot k ≠ killed k ∧ (burial k).1 ≠ (burial k).2 := by
  dsimp only
  rw [a.1,a.2,b.1,b.2,c,d.1,d.2.1,d.2.2]
  exact ⟨by decide,by omega,by decide⟩

/-! 2Ch.26.1 2Ch.26.2 2Ch.26.3 2Ch.26.4 2Ch.26.5 | judah uzziah amaziah elath jecoliah jerusalem zechariah-h2148l | How long did Ozias prosper?
Ozias succeeds Amasias, restores Ailath to Juda and reigns in Jerusalem. In the days of Zacharias his prosperity accompanies his seeking. The implication is restricted to the times described. -/
theorem prospered (king mother father : Talmud.Person → Talmud.Person)
    (restored home : Talmud.Person → Catalog.Entry)
    (days seeks prospers : Talmud.Person → Nat → Prop)
    (a : king Catalog.judah = Catalog.uzziah ∧ father Catalog.uzziah = Catalog.amaziah)
    (b : restored Catalog.judah = Catalog.elath ∧ mother Catalog.uzziah = Catalog.jecoliah ∧ home Catalog.jecoliah = Catalog.jerusalem)
    (c : ∀ t, days Catalog.«zechariah-h2148l» t → seeks Catalog.uzziah t → prospers Catalog.uzziah t) :
    let k := king Catalog.judah
    father k = Catalog.amaziah ∧ restored Catalog.judah ≠ home (mother k) ∧
    (kings.find? (·.1 = "Ozias")).map (·.2) = some (16,52) ∧
    ¬ ∃ t, days Catalog.«zechariah-h2148l» t ∧ seeks k t ∧ ¬ prospers k t := by
  dsimp only
  rw [a.1,a.2,b.1,b.2.1,b.2.2]
  refine ⟨rfl,by decide,by decide,?_⟩
  rintro ⟨t,h,s,n⟩
  exact n (c t h s)

/-! 2Ch.26.6 2Ch.26.7 2Ch.26.8 2Ch.26.9 2Ch.26.10 | philistia gath jabneel ashdod arabia gurbaal uzziah ammon meunites egypt jerusalem corner-gate valley-gate angle shephelah carmel-vineyards | Why did Ozias dig cisterns?
The three walls on the Philistine side are distinguished from the three tower locations in Jerusalem. The attack notice has Ammonites in Douay and Meunites in Hebrew. The following gifts are from Ammon. The cisterns are linked to the king’s cattle. -/
theorem cisterns (walls towers : Catalog.Entry → List Catalog.Entry)
    (dwells : Catalog.Entry → Catalog.Entry)
    (opponents : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (gifts : Catalog.Entry → Talmud.Person)
    (fame cattle vines : Talmud.Person → Catalog.Entry)
    (digs : Talmud.Person → Prop)
    (a : walls Catalog.philistia = [Catalog.gath,Catalog.jabneel,Catalog.ashdod] ∧ dwells Catalog.arabia = Catalog.gurbaal)
    (b : opponents Catalog.uzziah = (Catalog.ammon,Catalog.meunites) ∧ gifts Catalog.ammon = Catalog.uzziah ∧ fame Catalog.uzziah = Catalog.egypt)
    (c : towers Catalog.jerusalem = [Catalog.«corner-gate»,Catalog.«valley-gate»,Catalog.angle])
    (d : cattle Catalog.uzziah = Catalog.shephelah ∧ vines Catalog.uzziah = Catalog.«carmel-vineyards»)
    (e : cattle Catalog.uzziah = Catalog.shephelah → digs Catalog.uzziah) :
    (walls Catalog.philistia).length = (towers Catalog.jerusalem).length ∧
    (walls Catalog.philistia ++ towers Catalog.jerusalem).Nodup ∧ dwells Catalog.arabia ≠ fame Catalog.uzziah ∧
    (opponents Catalog.uzziah).1 ≠ (opponents Catalog.uzziah).2 ∧ gifts (opponents Catalog.uzziah).1 = Catalog.uzziah ∧
    vines Catalog.uzziah ≠ cattle Catalog.uzziah ∧ digs Catalog.uzziah := by
  rw [a.1,a.2,b.1,b.2.2,c,d.1,d.2]
  exact ⟨rfl,by decide,by decide,by decide,b.2.1,by decide,e d.1⟩

/-! 2Ch.26.11 2Ch.26.12 2Ch.26.13 2Ch.26.14 2Ch.26.15 | uzziah jeiel-h3273k maaseiah-h4641i hananiah-h2608q jerusalem | How large was his army?
The record names three overseers. There are 2,600 family heads and 307,500 fighting men under them. An exactly even division is impossible. With 118 per head there are 700 left. -/
theorem army (officers : Talmud.Person → List Talmud.Person)
    (inCity : Talmud.Person → Catalog.Entry)
    (chiefs force : Nat)
    (a : officers Catalog.uzziah = [Catalog.«jeiel-h3273k»,Catalog.«maaseiah-h4641i»,Catalog.«hananiah-h2608q»] ∧ inCity Catalog.uzziah = Catalog.jerusalem)
    (b : chiefs = 2600 ∧ force = 307500) :
    (officers Catalog.uzziah).Nodup ∧ (officers Catalog.uzziah).length = 3 ∧ inCity Catalog.uzziah = Catalog.jerusalem ∧
    force = 118*chiefs + 700 ∧ force % chiefs = 700 ∧ ¬ ∃ n, force = n*chiefs := by
  rw [a.1,a.2,b.1,b.2]
  exact ⟨by decide,rfl,rfl,rfl,rfl,by rintro ⟨n,h⟩; omega⟩

/-! 2Ch.26.16 2Ch.26.17 2Ch.26.18 2Ch.26.19 2Ch.26.20 2Ch.26.21 | azariah-h5838n aaron uzziah jotham | Why was Ozias a leper?
Azarias enters with eighty priests. Their objection restricts the incense service to consecrated descendants of Aaron. The king holds the censer and is expelled. His son Joatham then governs the household. -/
theorem leper (companions : Talmud.Person → Nat)
    (authorized : Talmud.Person → Prop)
    (consecrated : Talmud.Person → Talmud.Person → Prop)
    (governs : Talmud.Person → Talmud.Person)
    (excluded : Talmud.Person → Prop)
    (a : companions Catalog.«azariah-h5838n» = 80)
    (b : ∀ p, authorized p → consecrated p Catalog.aaron)
    (c : ¬ consecrated Catalog.uzziah Catalog.aaron ∧ excluded Catalog.uzziah)
    (d : governs Catalog.uzziah = Catalog.jotham) :
    companions Catalog.«azariah-h5838n» + 1 = 81 ∧ ¬ authorized Catalog.uzziah ∧
    excluded Catalog.uzziah ∧ governs Catalog.uzziah ≠ Catalog.uzziah := by
  rw [a,d]
  exact ⟨rfl,mt (b _) c.1,c.2,by decide⟩

/-! 2Ch.26.22 2Ch.26.23 | uzziah isaiah amoz jotham | Who wrote Ozias’ acts?
The author of the record is Isaias son of Amos. Joatham succeeds Ozias. The author and the successor are different people. -/
theorem isaias (writer father successor : Talmud.Person → Talmud.Person)
    (a : writer Catalog.uzziah = Catalog.isaiah ∧ father Catalog.isaiah = Catalog.amoz)
    (b : successor Catalog.uzziah = Catalog.jotham) :
    father (writer Catalog.uzziah) = Catalog.amoz ∧ [writer Catalog.uzziah,Catalog.uzziah,successor Catalog.uzziah].Nodup := by
  rw [a.1,a.2,b]
  decide

/-! 2Ch.27.1 2Ch.27.2 2Ch.27.3 2Ch.27.4 2Ch.27.5 2Ch.27.6 2Ch.27.7 2Ch.27.8 2Ch.27.9 | jotham jerusha zadok-h6659h uzziah jerusalem ophel israel judah ammon david ahaz | Why was Joatham strengthened?
Joatham strengthens the wall of Ophel and receives tribute from Ammon. Three equal annual payments give 300 talents of silver and 60,000 measures of the two grains combined. Achaz succeeds him. -/
theorem joatham (mother father buried successor : Talmud.Person → Talmud.Person)
    (city work : Talmud.Person → Catalog.Entry)
    (record : Talmud.Person → List Talmud.Person)
    (tribute : Catalog.Entry → Nat × Nat × Nat)
    (a : mother Catalog.jotham = Catalog.jerusha ∧ father Catalog.jerusha = Catalog.«zadok-h6659h» ∧ father Catalog.jotham = Catalog.uzziah)
    (b : city Catalog.jotham = Catalog.jerusalem ∧ work Catalog.jotham = Catalog.ophel ∧ record Catalog.jotham = [Catalog.israel,Catalog.judah])
    (c : tribute Catalog.ammon = (100,10000,10000))
    (d : buried Catalog.jotham = Catalog.david ∧ successor Catalog.jotham = Catalog.ahaz) :
    let gift := tribute Catalog.ammon
    (kings.find? (·.1 = "Joatham")).map (·.2) = some (25,16) ∧
    [father (mother Catalog.jotham),father Catalog.jotham,buried Catalog.jotham,successor Catalog.jotham].Nodup ∧
    city Catalog.jotham ≠ work Catalog.jotham ∧ (record Catalog.jotham).length = 2 ∧
    3*gift.1 = 300 ∧ 3*(gift.2.1 + gift.2.2) = 60000 := by
  rw [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,c,d.1,d.2]
  decide

/-! 2Ch.28.1 2Ch.28.2 2Ch.28.3 2Ch.28.4 | ahaz jerusalem topheth baal israel david | What did Achaz do?
Achaz reigns sixteen years in Jerusalem. The account distinguishes his imitation of the kings of Israel from David’s example. The incense notice concerns the valley of Benennom, indexed with Topheth. -/
theorem achaz (city incense images : Talmud.Person → Catalog.Entry)
    (imitates : Talmud.Person → Talmud.Person → Prop)
    (a : city Catalog.ahaz = Catalog.jerusalem ∧ incense Catalog.ahaz = Catalog.topheth ∧ images Catalog.ahaz = Catalog.baal)
    (b : imitates Catalog.ahaz Catalog.israel ∧ ¬ imitates Catalog.ahaz Catalog.david) :
    (kings.find? (·.1 = "Achaz")).map (·.2) = some (20,16) ∧
    [city Catalog.ahaz,incense Catalog.ahaz,images Catalog.ahaz].Nodup ∧
    ∃ p, imitates p Catalog.israel ∧ ¬ imitates p Catalog.david := by
  rw [a.1,a.2.1,a.2.2]
  exact ⟨by decide,by decide,_,b⟩

/-! 2Ch.28.5 2Ch.28.6 2Ch.28.7 2Ch.28.8 | syria damascus israel samaria pekah remaliah judah zichri-h2147p ephraim maaseiah-h4641j azrikam-h5840j elkanah-h0511n | How many of Juda did Phacee slay?
Phacee son of Romelia is credited with 120,000 slain in Juda. The 200,000 taken to Samaria are captives, a separate figure. Three named deaths are attributed to Zechri of Ephraim. The Syrian booty goes to Damascus. -/
theorem phacee (loot : Catalog.Entry → Catalog.Entry)
    (captives : Talmud.Person → Catalog.Entry × Nat)
    (father tribe : Talmud.Person → Talmud.Person)
    (slain : Talmud.Person → Talmud.Person → Nat)
    (named : Talmud.Person → List Talmud.Person)
    (a : loot Catalog.syria = Catalog.damascus ∧ captives Catalog.israel = (Catalog.samaria,200000))
    (b : father Catalog.pekah = Catalog.remaliah ∧ slain Catalog.pekah Catalog.judah = 120000)
    (c : tribe Catalog.«zichri-h2147p» = Catalog.ephraim ∧ named Catalog.«zichri-h2147p» = [Catalog.«maaseiah-h4641j»,Catalog.«azrikam-h5840j»,Catalog.«elkanah-h0511n»]) :
    loot Catalog.syria ≠ (captives Catalog.israel).1 ∧
    (∃ p, father p = Catalog.remaliah ∧ (captives Catalog.israel).2 = slain p Catalog.judah + 80000) ∧
    ∃ q, tribe q = Catalog.ephraim ∧ (named q).length = 3 ∧ (named q).Nodup := by
  rw [a.1,a.2]
  exact ⟨by decide,⟨_,b.1,by rw [b.2]⟩,_,c.1,by rw [c.2]; decide⟩

/-! 2Ch.28.9 2Ch.28.10 2Ch.28.11 2Ch.28.12 2Ch.28.13 2Ch.28.14 2Ch.28.15 | oded-h5752h israel samaria judah jerusalem ephraim azariah-h5838o johanan-h3076l berechiah-h1296j meshillemoth jehizkiah shallum-h7967n amasa-h6021h hadlai jericho | Why were the captives released?
Oded confronts the army at Samaria. Four heads of Ephraim oppose holding captives from Juda and Jerusalem. They provide for the captives and lead them to Jericho before returning to Samaria. -/
theorem released (met : Talmud.Person → Talmud.Person → Catalog.Entry)
    (captives : Talmud.Person → Catalog.Entry)
    (heads : Talmud.Person → List (Talmud.Person × Talmud.Person))
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (a : met Catalog.«oded-h5752h» Catalog.israel = Catalog.samaria ∧ captives Catalog.judah = Catalog.jerusalem)
    (b : heads Catalog.ephraim = [(Catalog.«azariah-h5838o»,Catalog.«johanan-h3076l»),(Catalog.«berechiah-h1296j»,Catalog.meshillemoth),
       (Catalog.jehizkiah,Catalog.«shallum-h7967n»),(Catalog.«amasa-h6021h»,Catalog.hadlai)])
    (c : route Catalog.ephraim = (Catalog.jericho,Catalog.samaria)) :
    (heads Catalog.ephraim).length = 4 ∧ ((heads Catalog.ephraim).map Prod.fst).Nodup ∧
    ((heads Catalog.ephraim).map Prod.snd).Nodup ∧ (route Catalog.ephraim).2 = met Catalog.«oded-h5752h» Catalog.israel ∧
    [captives Catalog.judah,(route Catalog.ephraim).1,(route Catalog.ephraim).2].Nodup := by
  rw [a.1,a.2,b,c]
  decide

/-! 2Ch.28.16 2Ch.28.17 2Ch.28.18 2Ch.28.19 2Ch.28.20 2Ch.28.21 | edom judah philistia shephelah negeb beth-shemesh aijalon gederoth socoh timnah gimzo ahaz israel assyria tiglath-pileser | Did the king of Assyria help Achaz?
Edom raids Juda and the Philistines take six towns in the plains and the south. The ruler to whom Achaz sends gifts brings trouble instead of relief. The title at verse 19 has Juda in Douay and Israel in Hebrew. -/
theorem nothing (raids : Catalog.Entry → Talmud.Person)
    (regions : Catalog.Entry → List Catalog.Entry)
    (towns : Catalog.Entry → List Catalog.Entry)
    (title : Talmud.Person → Talmud.Person × Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (sent helped : Talmud.Person → Talmud.Person → Prop)
    (a : raids Catalog.edom = Catalog.judah ∧ regions Catalog.philistia = [Catalog.shephelah,Catalog.negeb])
    (b : towns Catalog.philistia = [Catalog.«beth-shemesh»,Catalog.aijalon,Catalog.gederoth,Catalog.socoh,Catalog.timnah,
       Catalog.gimzo])
    (c : title Catalog.ahaz = (Catalog.judah,Catalog.israel) ∧ king Catalog.assyria = Catalog.«tiglath-pileser»)
    (d : sent Catalog.ahaz Catalog.«tiglath-pileser» ∧ ¬ helped Catalog.«tiglath-pileser» Catalog.ahaz) :
    raids Catalog.edom = (title Catalog.ahaz).1 ∧ raids Catalog.edom ≠ (title Catalog.ahaz).2 ∧
    (towns Catalog.philistia).length = 3*(regions Catalog.philistia).length ∧ (towns Catalog.philistia).Nodup ∧
    sent Catalog.ahaz (king Catalog.assyria) ∧ ¬ helped (king Catalog.assyria) Catalog.ahaz := by
  rw [a.1,a.2,b,c.1,c.2]
  exact ⟨rfl,by decide,rfl,by decide,d⟩

/-! 2Ch.28.22 2Ch.28.23 2Ch.28.24 2Ch.28.25 2Ch.28.26 2Ch.28.27 | ahaz damascus syria judah israel jerusalem hezekiah | Where was Achaz buried?
Achaz appeals to the gods of Damascus after the Syrian defeat. The acts are recorded with Juda and Israel. His grave is in Jerusalem but outside the royal sepulchres. Ezechias succeeds him. -/
theorem notWithKings (gods : Talmud.Person → Catalog.Entry)
    (defeated : Catalog.Entry → Talmud.Person)
    (record : Talmud.Person → List Talmud.Person)
    (buried : Talmud.Person → Catalog.Entry)
    (royal : Talmud.Person → Prop)
    (successor : Talmud.Person → Talmud.Person)
    (a : gods Catalog.ahaz = Catalog.damascus ∧ defeated Catalog.syria = Catalog.ahaz)
    (b : record Catalog.ahaz = [Catalog.judah,Catalog.israel] ∧ buried Catalog.ahaz = Catalog.jerusalem)
    (c : ¬ royal Catalog.ahaz ∧ successor Catalog.ahaz = Catalog.hezekiah) :
    gods (defeated Catalog.syria) ≠ buried Catalog.ahaz ∧ (record Catalog.ahaz).length = 2 ∧
    ¬ royal Catalog.ahaz ∧ successor Catalog.ahaz ≠ Catalog.ahaz := by
  rw [a.2,a.1,b.1,b.2,c.2]
  exact ⟨by decide,rfl,c.1,by decide⟩

/-! 2Ch.29.1 2Ch.29.2 2Ch.29.3 2Ch.29.4 2Ch.29.5 2Ch.29.6 2Ch.29.7 2Ch.29.8 2Ch.29.9 2Ch.29.10 2Ch.29.11 | hezekiah abi zechariah-h2148c david levi holy-place judah jerusalem israel | What did Ezechias do first?
Ezechias follows David’s example, opening the doors in his first month and summoning the Levites to purify the sanctuary. His mother Abia is daughter of Zacharias. The proposed covenant follows the account of trouble in Juda and Jerusalem. -/
theorem firstMonth (mother father model : Talmud.Person → Talmud.Person)
    (opened : Talmud.Person → Nat × Nat)
    (purify : Talmud.Person → Catalog.Entry)
    (city : Talmud.Person → Catalog.Entry)
    (covenant : Talmud.Person → Talmud.Person)
    (years : Talmud.Person → Nat × Nat)
    (a : mother Catalog.hezekiah = Catalog.abi ∧ father Catalog.abi = Catalog.«zechariah-h2148c» ∧ model Catalog.hezekiah = Catalog.david)
    (b : opened Catalog.hezekiah = (1,1) ∧ purify Catalog.levi = Catalog.«holy-place»)
    (c : city Catalog.judah = Catalog.jerusalem ∧ covenant Catalog.hezekiah = Catalog.israel ∧ years Catalog.hezekiah = (25,29)) :
    kings.getLast? = some ("Ezechias",years Catalog.hezekiah) ∧ father (mother Catalog.hezekiah) ≠ model Catalog.hezekiah ∧
    opened Catalog.hezekiah = (1,1) ∧ purify Catalog.levi ≠ city Catalog.judah ∧ covenant Catalog.hezekiah ≠ Catalog.judah := by
  rw [a.1,a.2.1,a.2.2,b.1,b.2,c.1,c.2.1,c.2.2]
  decide

/-! 2Ch.29.12 2Ch.29.13 2Ch.29.14 2Ch.29.15 2Ch.29.16 2Ch.29.17 2Ch.29.18 2Ch.29.19 | kohath mahath joel-h3100q merari kish-h7027i azariah-h5838v gershon joah-h3098k eden-h5731a elizaphan shimri-h8113j jeuel-h3273l asaph zechariah-h2148m mattaniah-h4983j heman jehuel shimei-h8096p jeduthun shemaiah-h8098k uzziel-h5816k amasai-h6022j azariah-h5838u abdi-h5660h jehallelel-h3094h zimmah-h2155h joah-h3098l levi kidron hezekiah ahaz | How long did the cleansing take?
Two men from each of seven houses make fourteen. The Joah named with Zemma and the Joah given as Eden’s father have separate entries in the register. The Levites carry the refuse to Cedron. They reach the porch on day eight and finish on day sixteen. -/
theorem cleansing (pairs : List (Talmud.Person × Talmud.Person × Talmud.Person))
    (parent : Talmud.Person → Talmud.Person)
    (cleared : Talmud.Person → Catalog.Entry)
    (report : Talmud.Person → Talmud.Person)
    (porch finish : Nat)
    (a : pairs = [(Catalog.kohath,Catalog.mahath,Catalog.«joel-h3100q»),
       (Catalog.merari,Catalog.«kish-h7027i»,Catalog.«azariah-h5838v»),
       (Catalog.gershon,Catalog.«joah-h3098k»,Catalog.«eden-h5731a»),
       (Catalog.elizaphan,Catalog.«shimri-h8113j»,Catalog.«jeuel-h3273l»),
       (Catalog.asaph,Catalog.«zechariah-h2148m»,Catalog.«mattaniah-h4983j»),(Catalog.heman,Catalog.jehuel,Catalog.«shimei-h8096p»),
       (Catalog.jeduthun,Catalog.«shemaiah-h8098k»,Catalog.«uzziel-h5816k»)])
    (b : parent Catalog.mahath = Catalog.«amasai-h6022j» ∧ parent Catalog.«joel-h3100q» = Catalog.«azariah-h5838u»)
    (c : parent Catalog.«kish-h7027i» = Catalog.«abdi-h5660h» ∧ parent Catalog.«azariah-h5838v» = Catalog.«jehallelel-h3094h»)
    (d : parent Catalog.«joah-h3098k» = Catalog.«zimmah-h2155h» ∧ parent Catalog.«eden-h5731a» = Catalog.«joah-h3098l»)
    (e : cleared Catalog.levi = Catalog.kidron ∧ report Catalog.hezekiah = Catalog.ahaz)
    (f : porch = 8 ∧ finish = 16) :
    let men := pairs.flatMap fun p => [p.2.1,p.2.2]
    pairs.length = 7 ∧ men.length = 14 ∧ men.Nodup ∧
    [parent Catalog.mahath,parent Catalog.«joel-h3100q»,parent Catalog.«kish-h7027i»,parent Catalog.«azariah-h5838v»,
      parent Catalog.«joah-h3098k»,parent Catalog.«eden-h5731a»].filter (· ∈ men) = [] ∧
    cleared Catalog.levi = Catalog.kidron ∧ report Catalog.hezekiah ≠ Catalog.hezekiah ∧ finish - porch = 8 := by
  rw [a,b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2,f.1,f.2]
  decide

/-! 2Ch.29.20 2Ch.29.21 2Ch.29.22 2Ch.29.23 2Ch.29.24 | hezekiah aaron judah israel | What was offered for sin?
The four groups of seven give 28 animals. The initial notice includes Juda among the purposes of the offering. The closing instruction extends its scope to all Israel. -/
theorem sevens (commands : Talmud.Person → Talmud.Person → Prop)
    (initial finalPeople : Talmud.Person)
    (a : commands Catalog.hezekiah Catalog.aaron)
    (b : initial = Catalog.judah ∧ finalPeople = Catalog.israel) :
    commands Catalog.hezekiah Catalog.aaron ∧ initial ≠ finalPeople ∧ (sinOffering.map Prod.snd).sum = 28 ∧
    sinOffering.all (·.2 = 7) = true := by
  rw [b.1,b.2]
  exact ⟨a,by decide⟩

/-! 2Ch.29.25 2Ch.29.26 2Ch.29.27 2Ch.29.28 2Ch.29.29 2Ch.29.30 | levi david gad-h1410h nathan hezekiah asaph israel | With what did the Levites praise?
David appears both among the authorities for the instruments and with Asaph for the words of praise. Gad and Nathan occur in the first list. The trumpets are assigned to the priests. -/
theorem instruments (regulation : Talmud.Person → List Talmud.Person)
    (words : Talmud.Person → Talmud.Person → List Talmud.Person)
    (king : Talmud.Person → Talmud.Person)
    (instruments : Talmud.Person → List String)
    (a : regulation Catalog.levi = [Catalog.david,Catalog.«gad-h1410h»,Catalog.nathan])
    (b : words Catalog.hezekiah Catalog.levi = [Catalog.david,Catalog.asaph] ∧ king Catalog.israel = Catalog.david)
    (c : instruments Catalog.levi = ["cymbals","psalteries","harps"]) :
    (regulation Catalog.levi).filter (· ∈ words Catalog.hezekiah Catalog.levi) = [king Catalog.israel] ∧
    (instruments Catalog.levi).length = 3 ∧ "trumpets" ∉ instruments Catalog.levi := by
  rw [a,b.1,b.2,c]
  decide

/-! 2Ch.29.31 2Ch.29.32 2Ch.29.33 2Ch.29.34 2Ch.29.35 2Ch.29.36 | hezekiah levi | How many holocausts?
The three kinds of burnt offerings total 370. The separately consecrated oxen and sheep total 3,600. The limited number of priests explains the Levites’ assistance with preparation in the account of Ezechias. -/
theorem holocausts (burnt dedicated : Talmud.Person → List Nat)
    (short : Prop)
    (help : Talmud.Person → Prop)
    (a : burnt Catalog.hezekiah = [70,100,200] ∧ dedicated Catalog.hezekiah = [600,3000])
    (b : short ∧ (short → help Catalog.levi)) :
    (burnt Catalog.hezekiah).sum = 370 ∧ (dedicated Catalog.hezekiah).sum = 3600 ∧
    9*(burnt Catalog.hezekiah).sum < (dedicated Catalog.hezekiah).sum ∧ help Catalog.levi := by
  rw [a.1,a.2]
  exact ⟨rfl,rfl,by decide,b.2 b.1⟩

end Bible.TwoChroniclesOzias
