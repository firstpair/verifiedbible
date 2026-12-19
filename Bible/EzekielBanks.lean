import Bible.Catalog
import Bible.EzekielCity

namespace Bible.EzekielBanks

/-! Ezk.47.1 Ezk.47.2 Ezk.47.3 |  | Do the observer and the water leave the house by the same route?
The stream issues beneath the east-facing threshold on the right, south of the altar. The guide takes the observer out through the north gate and turns toward the east outside. The two descriptions have an eastern destination but distinct first locations. -/
theorem threshold :
    let stream := ["threshold","south of altar","east"]
  let walk := ["north gate","outside","east"]
  stream.getLast? = walk.getLast? ∧ stream.head? ≠ walk.head? ∧ stream.filter walk.contains = ["east"] := by
  decide

/-! Ezk.47.3 Ezk.47.4 Ezk.47.5 |  | Which sounding changes verse when the guide’s four measurements are aligned by depth?
In the Douay, Latin and Italian readings the third thousand cubits, at the loins, occurs in verse five. Russian and Hebrew place it in verse four. Pairing each depth with its verse keeps the four stations distinct while locating exactly one disagreement. -/
theorem fourSoundings :
    let depths := ["ankles","knees","loins","beyond wading"]
  let douay := depths.zip [3,4,5,5]
  let hebrew := depths.zip [3,4,4,5]
  douay.map Prod.fst = hebrew.map Prod.fst ∧ douay.filter (fun x => !hebrew.contains x) = [("loins",5)] ∧ hebrew.filter (fun x => !douay.contains x) = [("loins",4)] ∧ douay.length * 1000 = 4000 := by
  decide

/-! Ezk.47.3 Ezk.47.4 Ezk.47.5 Ezk.47.6 |  | What bound does the last successful crossing give on the point where wading fails?
Each measured segment adds a thousand cubits eastward. The third ends at the loins and the fourth at an impassable torrent. For a single threshold of loss of footing, the first impassable point is later than 3,000 and at most 4,000 cubits from the start. Turning back supplies no intermediate sounding. -/
theorem wading (start stop : Nat)
    (wade : Nat → Prop)
    (criterion : ∀ d, wade d ↔ d < stop)
    (third : wade (start + 3 * 1000))
    (fourth : ¬ wade (start + 4 * 1000)) : 3000 < stop - start ∧ stop - start ≤ 4000 := by
  have lo := (criterion _).mp third
  have hi := mt (criterion _).mpr fourth
  omega

/-! Ezk.47.6 Ezk.47.7 Ezk.47.8 Ezk.47.9 Ezk.47.11 | arabah | Does the promise of life imply that every wet place downstream becomes fresh?
The return along the tree-lined bank brings an explanation of the water descending through the desert plain indexed as Arabah. Waters reached by the healing flow are restored. The marshes kept for salt provide an explicit exception to extending this claim to every wet place. Under a uniform healing rule they fall outside its effective reach. -/
theorem marsh (wet reached healed : Catalog.Entry → Nat → Prop)
    (flow : ∀ p, reached Catalog.arabah p → healed Catalog.arabah p)
    (salt : ∃ p, wet Catalog.arabah p ∧ ¬ healed Catalog.arabah p) :
    ∃ p, wet Catalog.arabah p ∧ ¬ reached Catalog.arabah p ∧ ¬ healed Catalog.arabah p := by
  grind

/-! Ezk.47.8 Ezk.47.9 Ezk.47.10 Ezk.47.11 | engedi eneglaim great-sea | Does the comparison with the great sea add another endpoint to the fishing grounds?
Fishermen and drying nets extend from Engaddi to Engallim. The great sea enters the comparison for the variety of fish. In the two endpoint positions its key never occurs. The comparison itself gives no third boundary for the nets. -/
theorem nets :
    let endpoints := [Catalog.engedi,Catalog.eneglaim]
  let comparison := Catalog.«great-sea»
  endpoints.Nodup ∧ endpoints.length = 2 ∧ comparison ∉ endpoints := by
  decide

/-! Ezk.47.7 Ezk.47.12 |  | How many bank and month combinations are represented by a twelve-month observation?
Trees on both banks receive water from the sanctuary. Fruit is for food and leaves for healing. With a monthly observation on each bank there are twenty-four observation slots in twelve months, without determining the number of trees or the quantity of fruit. -/
theorem fruit :
    let banks := ["left","right"]
  let months := (List.range 12).map (· + 1)
  let slots := banks.flatMap (fun b => months.map (fun m => (b,m)))
  slots.length = 24 ∧ slots.Nodup ∧ ("left",1) ∈ slots ∧ ("right",12) ∈ slots := by
  decide

/-! Ezk.47.13 Ezk.47.14 Ezk.48.4 Ezk.48.5 Ezk.48.32 | israel joseph tribe-joseph manasseh tribe-manasseh ephraim tribe-ephraim | How can twelve equal tribal portions include a double share for Joseph?
Joseph is named for two shares among the tribes of Israel. The land register puts Manasses and Ephraim next to each other, and the gate list uses Joseph’s own tribal name. Counting the two strips separately leaves ten other strips. Collapsing both to one family would give eleven family headings. -/
theorem double :
    let family := (Catalog.israel.slug,Catalog.joseph.slug,Catalog.«tribe-joseph».slug)
  let children := [(Catalog.manasseh,Catalog.«tribe-manasseh»),(Catalog.ephraim,Catalog.«tribe-ephraim»)]
  let shares := children.map (fun x => x.2.slug)
  (EzekielCity.land.drop 3).take 2 = shares ∧ family.2.2 ∈ EzekielCity.gates ∧ family.2.2 ∉ EzekielCity.land ∧ family.1 ≠ family.2.1 ∧ EzekielCity.land.length - shares.length + 1 = 11 := by
  decide

/-! Ezk.47.15 Ezk.47.16 Ezk.47.17 Ezk.47.20 | great-sea hethlon zedad hamath damascus hazar-enan | What joins the north and the sea side of the boundary?
The northern description runs from the great sea by Hethalon to Sedada, with Emath named in the following line. The directory also carries the Lebo-hamath reading at verse 15. Damascus and the court of Enan enter before the return to Emath. Of these selected labels, only the great sea and Emath recur in the western line. -/
theorem northWest :
    let north := [Catalog.«great-sea»,Catalog.hethlon,Catalog.zedad,Catalog.hamath,Catalog.damascus,Catalog.«hazar-enan»]
  let west := [Catalog.«great-sea»,Catalog.hamath]
  north.filter west.contains = west ∧ north.length = 3 * west.length := by
  decide

/-! Ezk.47.16 Ezk.47.17 Ezk.47.18 | sibraim damascus hamath hazer-hatticon hauran gilead jordan berothah | Which names describe the neighbours of Sabarim and which locate the house of Tichon?
Berotha and Sabarim are named in the north. Sabarim lies between the borders of Damascus and Emath. Tichon is by the border of Auran. Of those three bordering names, Damascus and Auran recur in the east-side description. -/
theorem borders :
    let middle := (Catalog.sibraim,[Catalog.damascus,Catalog.hamath])
  let next := (Catalog.«hazer-hatticon»,[Catalog.hauran])
  let east := [Catalog.hauran,Catalog.damascus,Catalog.gilead,Catalog.jordan]
  east.filter (middle.2 ++ next.2).contains = [Catalog.hauran,Catalog.damascus] ∧ [Catalog.berothah,middle.1,next.1].any east.contains = false := by
  decide

/-! Ezk.47.18 Ezk.47.19 Ezk.47.20 Ezk.48.28 | hauran damascus gilead israel jordan tamar-h8559j meribah kadesh brook-of-egypt great-sea | What changes at the turn from the Jordan boundary to the southern line?
The Douay names Auran, Damascus, Galaad, Israel and the Jordan toward the eastern sea. Thamar begins the south side. A reading indexed also at verse 18 extends the eastern list to Thamar. On either division, Thamar leads toward the waters of Meribah at Cades, the torrent and the great sea, as repeated by Gad’s border. -/
theorem turn :
    let east := [Catalog.hauran.slug,Catalog.damascus.slug,Catalog.gilead.slug,Catalog.israel.slug,Catalog.jordan.slug]
  let south := [Catalog.«tamar-h8559j».slug,Catalog.meribah.slug,Catalog.kadesh.slug,Catalog.«brook-of-egypt».slug,Catalog.«great-sea».slug]
  east.any south.contains = false ∧ (east ++ [Catalog.«tamar-h8559j».slug]).filter south.contains = [south.head!] ∧ south.getLast? = some Catalog.«great-sea».slug := by
  decide

/-! Ezk.47.21 Ezk.47.22 Ezk.47.23 | israel | Does the injunction to give strangers a share leave the tribe of allocation arbitrary?
A stranger settled with children among Israel is treated as native for inheritance. The last line places the possession in the tribe of residence. If each holding is assigned in a single tribe, two qualifying residents of different tribes receive assignments in different tribes. -/
theorem strangers (resident : Talmud.Person → Nat → Prop)
    (home allot : Nat → Catalog.Entry)
    (rule : ∀ p, resident Catalog.israel p → allot p = home p) :
    ∀ p q, resident Catalog.israel p → resident Catalog.israel q → home p ≠ home q → allot p ≠ allot q := by
  grind

/-! Ezk.48.1 Ezk.48.2 Ezk.48.3 Ezk.48.4 Ezk.48.5 Ezk.48.6 Ezk.48.7 Ezk.48.8 | hethlon hamath hazar-enan damascus dan tribe-dan asher tribe-asher naphtali tribe-naphtali manasseh tribe-manasseh ephraim tribe-ephraim reuben tribe-reuben judah tribe-judah | How do the seven northern portions connect the border to the sanctuary district?
The northern approach names Hethalon, Emath, Enan and Damascus. Dan begins the sequence. Aser, Nephthali, Manasses, Ephraim and Ruben intervene before Juda, beside the reserve. The territory key for Dan is distinct from the tribe key. Comparing the paired register with the five-edition order fixes the whole first run. -/
theorem northern :
    let frontier := [Catalog.hethlon,Catalog.hamath,Catalog.«hazar-enan»,Catalog.damascus]
  let strips := [(Catalog.dan.slug,Catalog.«tribe-dan»),(Catalog.asher.slug,Catalog.«tribe-asher»),(Catalog.naphtali.slug,Catalog.«tribe-naphtali»),(Catalog.manasseh.slug,Catalog.«tribe-manasseh»),(Catalog.ephraim.slug,Catalog.«tribe-ephraim»),(Catalog.reuben.slug,Catalog.«tribe-reuben»),(Catalog.judah.slug,Catalog.«tribe-judah»)]
  strips.map (fun row => row.2.slug) = EzekielCity.land.take 7 ∧ (strips.map Prod.fst).Nodup ∧ Catalog.dan ∉ frontier ∧ strips.getLast?.map Prod.snd = some Catalog.«tribe-judah» := by
  decide

/-! Ezk.48.8 Ezk.48.9 Ezk.48.10 Ezk.48.11 Ezk.48.12 Ezk.48.13 Ezk.48.14 | zadok israel levi tribe-levi | Which adjacent portions have equal dimensions without equal assignments?
A sacred portion is for the priests descended from Sadoc who kept the charge when Israel strayed. Beside it is the Levites’ portion, subject to limits on alienation. Each measures twenty-five thousand by ten thousand. Matching extents do not merge the named assignments. -/
theorem priestlyStrip (served : Talmud.Person → Talmud.Person → Prop)
    (descendant : Talmud.Person → Talmud.Person → Prop)
    (ward : served Catalog.zadok Catalog.israel)
    (lineage : descendant Catalog.zadok Catalog.levi) :
    let priests := (Catalog.zadok.slug,25000,10000)
  let levites := (Catalog.«tribe-levi».slug,25000,10000)
  served Catalog.zadok Catalog.israel ∧ descendant Catalog.zadok Catalog.levi ∧ priests.2 = levites.2 ∧ priests.1 ≠ levites.1 ∧ priests.2.2 + levites.2.2 = 20000 := by
  exact ⟨ward,lineage,by decide⟩

/-! Ezk.48.15 Ezk.48.16 Ezk.48.17 Ezk.48.18 Ezk.48.19 Ezk.48.20 | israel | How much space do the suburbs and the land for city workers occupy?
The city is 4,500 on a side with a margin of 250 on each edge. Its outer square is 5,000 across. The remaining length for those serving from the tribes of Israel is ten thousand to either side. The area calculation counts each corner of the margin just once. -/
theorem suburbs (workers : Talmud.Person → Prop)
    (tribes : workers Catalog.israel) :
    let town := 4500
  let outskirts := town + 2 * 250
  let fields := 2 * 10000 * outskirts
  workers Catalog.israel ∧ outskirts ^ 2 - town ^ 2 = 4750000 ∧ fields = 100000000 ∧ fields + outskirts ^ 2 = 25000 * 5000 := by
  exact ⟨tribes,by decide⟩

/-! Ezk.48.7 Ezk.48.8 Ezk.48.21 Ezk.48.22 Ezk.48.23 | judah tribe-judah levi tribe-levi benjamin tribe-benjamin | Which two strips frame the Levites, city and portions of the prince?
The prince has land east and toward the sea. The Levites’ and city holdings are central between the portions bounded by Juda and Benjamin. In the ordered list of tribal strips, removing the central reserve makes Juda followed immediately by Benjamin. Levi is absent from that list despite his name in the district. -/
theorem centre :
    let district := [(Catalog.judah,Catalog.«tribe-judah»),(Catalog.levi,Catalog.«tribe-levi»),(Catalog.benjamin,Catalog.«tribe-benjamin»)]
  let named := district.map (fun p => p.2.slug)
  named.filter EzekielCity.land.contains = (EzekielCity.land.drop 6).take 2 ∧ named.filter (fun t => !EzekielCity.land.contains t) = [Catalog.«tribe-levi».slug] ∧ (district.map Prod.fst).Nodup := by
  decide

/-! Ezk.48.23 Ezk.48.24 Ezk.48.25 Ezk.48.26 Ezk.48.27 Ezk.48.28 Ezk.48.29 | benjamin tribe-benjamin simeon tribe-simeon issachar tribe-issachar zebulun tribe-zebulun gad tribe-gad tamar-h8559j meribah kadesh brook-of-egypt great-sea israel | How do the five remaining portions reach the southern water boundary?
Benjamin begins the second run, followed by Simeon, Issachar, Zabulon and Gad. Gad borders the line from Thamar by the waters of Cades toward the great sea. The five paired names complete the land register of Israel with Gad last. -/
theorem southern :
    let south := [(Catalog.benjamin,Catalog.«tribe-benjamin»),(Catalog.simeon,Catalog.«tribe-simeon»),(Catalog.issachar,Catalog.«tribe-issachar»),(Catalog.zebulun,Catalog.«tribe-zebulun»),(Catalog.gad,Catalog.«tribe-gad»)]
  let boundary := [Catalog.«tamar-h8559j»,Catalog.meribah,Catalog.kadesh,Catalog.«brook-of-egypt»,Catalog.«great-sea»]
  south.map (fun row => row.2.slug) = EzekielCity.land.drop 7 ∧ south.getLast? = some (Catalog.gad,Catalog.«tribe-gad») ∧ Catalog.israel ∉ south.map Prod.fst ∧ boundary.any (south.map Prod.snd).contains = false := by
  decide

/-! Ezk.48.30 Ezk.48.31 Ezk.48.32 | reuben tribe-reuben judah tribe-judah levi tribe-levi joseph tribe-joseph benjamin tribe-benjamin dan tribe-dan israel | Which gate names on the first two sides lack their own land strips?
The gates for Israel on the north name Ruben, Juda and Levi. The east names Joseph, Benjamin and Dan. Reading each heading with its tribal key and filtering against the allocation leaves Levi on the north and Joseph on the east. -/
theorem northEast :
    let north := [(Catalog.reuben.slug,Catalog.«tribe-reuben»),(Catalog.judah.slug,Catalog.«tribe-judah»),(Catalog.levi.slug,Catalog.«tribe-levi»)]
  let east := [(Catalog.joseph.slug,Catalog.«tribe-joseph»),(Catalog.benjamin.slug,Catalog.«tribe-benjamin»),(Catalog.dan.slug,Catalog.«tribe-dan»)]
  let keys := (north ++ east).map (fun row => row.2.slug)
  keys = EzekielCity.gates.take 6 ∧ EzekielCity.onlyIn keys EzekielCity.land = [Catalog.«tribe-levi».slug,Catalog.«tribe-joseph».slug] ∧ Catalog.israel.slug ∉ (north ++ east).map Prod.fst := by
  decide

/-! Ezk.48.24 Ezk.48.25 Ezk.48.26 Ezk.48.27 Ezk.48.33 Ezk.48.34 | simeon tribe-simeon issachar tribe-issachar zebulun tribe-zebulun gad tribe-gad asher tribe-asher naphtali tribe-naphtali | How much of the southern allocation order survives in the last six gate names?
The south gate sequence is Simeon, Issachar and Zabulon. The west continues with Gad, then Aser and Nephthali. Thus four consecutive southern portions occur in order across the turn to the west. The last two return to the second and third northern strips. -/
theorem southWest :
    let gates := [(Catalog.simeon,Catalog.«tribe-simeon»),(Catalog.issachar,Catalog.«tribe-issachar»),(Catalog.zebulun,Catalog.«tribe-zebulun»),(Catalog.gad,Catalog.«tribe-gad»),(Catalog.asher,Catalog.«tribe-asher»),(Catalog.naphtali,Catalog.«tribe-naphtali»)]
  let keys := gates.map (fun row => row.2.slug)
  keys = EzekielCity.gates.drop 6 ∧ keys.take 4 = EzekielCity.land.drop 8 ∧ keys.drop 4 = (EzekielCity.land.drop 1).take 2 ∧ (gates.map Prod.fst).Nodup := by
  decide

/-! Ezk.48.16 Ezk.48.30 Ezk.48.31 Ezk.48.32 Ezk.48.33 Ezk.48.34 Ezk.48.35 | lord-is-there jerusalem | What is confirmed by the stated circumference and what must come from the final naming line?
Four sides of 4,500 give the reported 18,000, with twelve named gates. This geometry cannot select a unique name. The directory’s Jerusalem association and the explicit closing name The Lord is there remain distinct keys for the same measured plan. -/
theorem cityName :
    let sides := List.replicate 4 4500
  let plan := (sides.sum,EzekielCity.gates.length)
  let named := (Catalog.«lord-is-there»,plan)
  let linked := (Catalog.jerusalem,plan)
  named.2 = (18000,12) ∧ named.2 = linked.2 ∧ named.1 ≠ linked.1 := by
  decide

end Bible.EzekielBanks
