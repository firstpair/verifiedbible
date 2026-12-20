import Bible.Catalog

namespace Bible.JoshuaKings

-- The kings smitten west of the Jordan, Joshua 12:9–24, in Douay's order.
def kings : List String :=
  ["Jericho", "Hai", "Jerusalem", "Hebron", "Jerimoth", "Lachis", "Eglon", "Gazer", "Dabir", "Gader", "Herma", "Hered",
   "Lebna", "Odullam", "Maceda", "Bethel", "Taphua", "Opher", "Aphec", "Saron", "Madon", "Asor", "Semeron", "Achsaph",
   "Thenac", "Megeddo", "Cades", "Jachanan", "Dor", "Galgal", "Thersa"]

-- The southern campaign of Joshua 10 in order.
def south : List String := ["Maceda", "Lebna", "Lachis", "Eglon", "Hebron", "Dabir"]

/-! Jos.9.1 Jos.9.2 Jos.9.3 Jos.9.4 Jos.9.5 Jos.9.6 Jos.9.8 | gibeon joshua jericho ai israel gilgal | How did the Gabaonites deceive Josue?
Gabaon hears what Josue did to Jericho and Hai. The envoys arrive in the Israelite camp at Galgal with five signs of age. These signs can accompany a false report about distance. -/
theorem showOfAge (reports : Catalog.Entry → Talmud.Person → List Catalog.Entry)
    (news : reports Catalog.gibeon Catalog.joshua = [Catalog.jericho,Catalog.ai])
    (camp : Talmud.Person → Catalog.Entry)
    (site : camp Catalog.israel = Catalog.gilgal)
    (signs : Catalog.Entry → List String)
    (things : signs (camp Catalog.israel) = ["sacks","bottles","shoes","garments","bread"])
    (far : Catalog.Entry → Prop)
    (nearby : ¬ far Catalog.gibeon) :
    (reports Catalog.gibeon Catalog.joshua).Nodup ∧ (signs Catalog.gilgal).length = 5 ∧ ¬ far Catalog.gibeon := by
  rw [news,← site,things]
  exact ⟨by decide,rfl,nearby⟩

/-! Jos.9.7 Jos.9.8 Jos.9.9 Jos.9.10 Jos.9.11 Jos.9.12 Jos.9.13 Jos.9.14 | hivites egypt amorites jordan sihon heshbon og ashtaroth bashan israel | What did Israel fail to do?
The visitors recall Egypt and distinguish Sehon at Hesebon from Og of Basan at Astaroth. The people take the provisions of these Hevites. No consultation follows. Receiving their evidence and seeking counsel are distinct acts. -/
theorem consultedNot (heard : Catalog.Entry → Catalog.Entry → Prop)
    (egypt : heard Catalog.hivites Catalog.egypt)
    (records : Catalog.Entry → Catalog.Entry → List (Talmud.Person × Catalog.Entry))
    (east : records Catalog.amorites Catalog.jordan = [(Catalog.sihon,Catalog.heshbon),(Catalog.og,Catalog.ashtaroth)])
    (realm : Talmud.Person → Catalog.Entry)
    (king : realm Catalog.og = Catalog.bashan)
    (take ask : Talmud.Person → Catalog.Entry → Prop)
    (bread : take Catalog.israel Catalog.hivites)
    (silence : ¬ ask Catalog.israel Catalog.hivites) :
    heard Catalog.hivites Catalog.egypt ∧ Catalog.bashan ∈ (records Catalog.amorites Catalog.jordan).map (fun x => realm x.1) ∧
  ¬ (take Catalog.israel Catalog.hivites ↔ ask Catalog.israel Catalog.hivites) := by
  rw [east]
  refine ⟨egypt,?_,fun h => silence (h.mp bread)⟩
  change Catalog.bashan ∈ [realm Catalog.sihon,realm Catalog.og]
  rw [king]
  simp

/-! Jos.9.15 Jos.9.16 Jos.9.17 Jos.9.18 Jos.9.19 Jos.9.20 | joshua gibeon chephirah beeroth kiriath-jearim israel | Why were the Gabaonites spared?
Israel learns the truth after three days. The agreement made by Josue protects four towns, even after their proximity is known. -/
theorem oathHolds (towns : Talmud.Person → List Catalog.Entry)
    (list : towns Catalog.joshua = [Catalog.gibeon,Catalog.chephirah,Catalog.beeroth,Catalog.«kiriath-jearim»])
    (sworn : Talmud.Person → Prop)
    (oath : sworn Catalog.israel)
    (spared : Nat → Catalog.Entry → Prop)
    (kept : ∀ t,t ∈ towns Catalog.joshua → sworn Catalog.israel → spared 3 t) :
    (towns Catalog.joshua).length = 4 ∧ (towns Catalog.joshua).Nodup ∧
  spared 3 Catalog.gibeon ∧ spared 3 Catalog.beeroth := by
  have h := kept
  rw [list] at h ⊢
  exact ⟨rfl,by decide,h _ (by decide) oath,h _ (by decide) oath⟩

/-! Jos.9.21 Jos.9.22 Jos.9.23 Jos.9.24 Jos.9.25 Jos.9.26 Jos.9.27 | gibeon moses joshua israel | What became of the Gabaonites?
The visitors explain their fear of the order given to Moses concerning the land of Israel. Josue spares them and assigns the Gabaonites two duties. Water service is one of the duties even though wood is mentioned first. -/
theorem woodAndWater (fear : Catalog.Entry → Talmud.Person → Prop)
    (why : fear Catalog.gibeon Catalog.moses)
    (spared : Talmud.Person → Catalog.Entry → Prop)
    (grant : spared Catalog.joshua Catalog.gibeon)
    (work : Catalog.Entry → Talmud.Person → List String)
    (rule : spared Catalog.joshua Catalog.gibeon → work Catalog.gibeon Catalog.israel = ["wood","water"]) :
    fear Catalog.gibeon Catalog.moses ∧ (work Catalog.gibeon Catalog.israel).length = 2 ∧
  (work Catalog.gibeon Catalog.israel)[1]? = some "water" := by
  rw [rule grant]
  exact ⟨why,rfl,rfl⟩

/-! Jos.10.1 Jos.10.2 Jos.10.3 Jos.10.4 Jos.10.5 | adoni-zedek joshua jericho ai israel gibeon amorites jerusalem hoham hebron piram jarmuth japhia-h3309g lachish debir-h1688h eglon | How many kings came against Gabaon?
Adonisedec of Jerusalem hears of Jericho, Hai and the peace made by Gabaon. He calls the rulers of Hebron, Jerimoth, Lachis and Eglon. The resulting list has five different kings and five different cities in the order of Joshua 12. -/
theorem fiveKings (news : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (report : news Catalog.«adoni-zedek» Catalog.joshua = [Catalog.jericho,Catalog.ai])
    (peace : Talmud.Person → Catalog.Entry → Prop)
    (pact : peace Catalog.israel Catalog.gibeon)
    (army : Catalog.Entry → List (Talmud.Person × Catalog.Entry × String))
    (allies : army Catalog.amorites = [(Catalog.«adoni-zedek»,Catalog.jerusalem,"Jerusalem"),(Catalog.hoham,Catalog.hebron,"Hebron"),(Catalog.piram,Catalog.jarmuth,"Jerimoth"),(Catalog.«japhia-h3309g»,Catalog.lachish,"Lachis"),(Catalog.«debir-h1688h»,Catalog.eglon,"Eglon")]) :
    let a := army Catalog.amorites
  (news Catalog.«adoni-zedek» Catalog.joshua).length = 2 ∧ peace Catalog.israel Catalog.gibeon ∧
  a.length = 5 ∧ (a.map Prod.fst).Nodup ∧ (a.map fun x => x.2.1).Nodup ∧
  (a.map fun x => x.2.2) = (kings.take 7).drop 2 := by
  rw [allies,report]
  exact ⟨rfl,pact,rfl,by decide,by decide,rfl⟩

/-! Jos.10.6 Jos.10.7 Jos.10.8 Jos.10.9 Jos.10.10 Jos.10.11 | joshua israel gilgal gibeon beth-horon-lower azekah makkedah amorites | What was greater on the road from Gabaon?
Israel comes up from Galgal to help Gabaon. The pursuit of the Amorites goes by Beth-horon toward Azeca and Maceda. If the two causes are counted separately, those killed by hail form more than half of the combined count. -/
theorem moreByHail (march : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (road : march Catalog.joshua Catalog.israel = [Catalog.gilgal,Catalog.gibeon,Catalog.«beth-horon-lower»,Catalog.azekah,Catalog.makkedah])
    (hail sword : Catalog.Entry → Nat)
    (greater : sword Catalog.amorites < hail Catalog.amorites) :
    (march Catalog.joshua Catalog.israel)[2]? = some Catalog.«beth-horon-lower» ∧
  hail Catalog.amorites + sword Catalog.amorites < 2 * hail Catalog.amorites := by
  rw [road]
  exact ⟨rfl,by omega⟩

/-! Jos.10.12 Jos.10.13 Jos.10.14 Jos.10.15 | jashar joshua gibeon aijalon israel amorites gilgal | Was there ever such a day?
The report cited from the book of the just pairs the sun with Gabaon and the moon with Ajalon. It calls that day unique. The claim about a day before or after is expressed as a uniqueness condition on the account. -/
theorem unique (words : Catalog.Entry → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (cited : words Catalog.jashar Catalog.joshua = (Catalog.gibeon,Catalog.aijalon))
    (day : Talmud.Person → Catalog.Entry → Nat)
    (answered : Nat → Prop)
    (here : answered (day Catalog.israel Catalog.amorites))
    (only : ∀ d,answered d → d = day Catalog.israel Catalog.amorites)
    (returned : Talmud.Person → Catalog.Entry)
    (camp : returned Catalog.joshua = Catalog.gilgal) :
    (words Catalog.jashar Catalog.joshua).1 ≠ (words Catalog.jashar Catalog.joshua).2 ∧ returned Catalog.joshua ≠ Catalog.gibeon ∧
  ∀ d,answered d ↔ d = day Catalog.israel Catalog.amorites := by
  rw [cited,camp]
  exact ⟨by decide,by decide,fun d => ⟨only d,fun h => h.symm ▸ here⟩⟩

/-! Jos.10.16 Jos.10.17 Jos.10.18 Jos.10.19 Jos.10.20 Jos.10.21 Jos.10.22 | makkedah joshua israel | Where did the five kings hide?
Five kings take refuge in the cave at Maceda. Josue orders the mouth blocked before Israel pursues the rest. The cave is opened only on the return. -/
theorem caveFirst (cave : Catalog.Entry → Nat)
    (number : cave Catalog.makkedah = 5)
    (close openAt : Talmud.Person → Catalog.Entry → Nat)
    (pursuit : Talmud.Person → Nat)
    (before : close Catalog.joshua Catalog.makkedah < pursuit Catalog.israel)
    (after : pursuit Catalog.israel < openAt Catalog.joshua Catalog.makkedah) :
    0 < cave Catalog.makkedah ∧ close Catalog.joshua Catalog.makkedah < openAt Catalog.joshua Catalog.makkedah := by
  rw [number]
  exact ⟨by decide,Nat.lt_trans before after⟩

/-! Jos.10.22 Jos.10.23 Jos.10.24 Jos.10.25 Jos.10.26 Jos.10.27 | joshua israel jerusalem hebron jarmuth lachish eglon | What was done to the kings?
Josue calls the men of Israel. The captains place their feet on the necks of the kings. Check that each of the five cities supplies one king, then compare the number of gibbets and the time of removal. -/
theorem feetOnNecks (showKings : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (chiefs : showKings Catalog.joshua Catalog.israel = [Catalog.jerusalem,Catalog.hebron,Catalog.jarmuth,Catalog.lachish,Catalog.eglon])
    (posts sunset removal : Nat)
    (five : posts = 5)
    (down : sunset ≤ removal) :
    (showKings Catalog.joshua Catalog.israel).length = posts ∧ (showKings Catalog.joshua Catalog.israel).Nodup ∧ ¬ removal < sunset := by
  rw [chiefs,five]
  exact ⟨rfl,by decide,Nat.not_lt.mpr down⟩

/-! Jos.10.28 Jos.10.29 Jos.10.30 Jos.10.31 Jos.10.32 Jos.10.33 Jos.10.34 Jos.10.35 | joshua israel makkedah libnah lachish eglon horam gezer jericho | In what order were the southern cities taken?
Maceda, Lebna, Lachis and Eglon are successive captures. Horam king of Gazer dies coming to the aid of Lachis. Neither his city nor Jericho, used as a comparison, is another capture in that stretch. -/
theorem southOrder (leg : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (way : leg Catalog.joshua Catalog.israel = [Catalog.makkedah,Catalog.libnah,Catalog.lachish,Catalog.eglon])
    (capital aid : Talmud.Person → Catalog.Entry)
    (king : capital Catalog.horam = Catalog.gezer)
    (relief : aid Catalog.horam = Catalog.lachish) :
    let towns := leg Catalog.joshua Catalog.israel
  towns[2]? = some (aid Catalog.horam) ∧ capital Catalog.horam ∉ towns ∧ Catalog.jericho ∉ towns ∧ towns.Nodup := by
  rw [way,king,relief]
  decide

/-! Jos.10.28 Jos.10.29 Jos.10.30 Jos.10.31 Jos.10.32 Jos.10.33 Jos.10.34 Jos.10.35 Jos.10.36 Jos.10.37 Jos.10.38 Jos.10.39 | joshua israel makkedah libnah lachish eglon hebron debir | Which cities ended the campaign?
From Eglon the march continues to Hebron and Dabir. The reference back to Lebna repeats an earlier conquest. Check the six places in the printed order. -/
theorem sixCities (march : Talmud.Person → Talmud.Person → List (Catalog.Entry × String))
    (road : march Catalog.joshua Catalog.israel = [(Catalog.makkedah,"Maceda"),(Catalog.libnah,"Lebna"),(Catalog.lachish,"Lachis"),(Catalog.eglon,"Eglon"),(Catalog.hebron,"Hebron"),(Catalog.debir,"Dabir")]) :
    let m := march Catalog.joshua Catalog.israel
  m.map Prod.snd = south ∧ (m.map Prod.fst).Nodup ∧ m.length = 6 ∧
  (m.map Prod.fst).drop 3 = [Catalog.eglon,Catalog.hebron,Catalog.debir] ∧ Catalog.libnah ∉ (m.map Prod.fst).drop 3 := by
  rw [road]
  decide

/-! Jos.10.40 Jos.10.41 Jos.10.42 Jos.10.43 | joshua negeb shephelah asedoth-slopes kadesh gaza goshen-h1657h gibeon israel gilgal | How was the south taken?
The southern summary includes the Negeb, lowland and slopes. Cadesbarne to Gaza and Gosen to Gabaon describe the extent. The return with Israel to Galgal gives the camp, outside those pairs of endpoints. -/
theorem allInSouth (regions : Talmud.Person → List Catalog.Entry)
    (areas : regions Catalog.joshua = [Catalog.negeb,Catalog.shephelah,Catalog.«asedoth-slopes»])
    (edges : List (Catalog.Entry × Catalog.Entry))
    (limits : edges = [(Catalog.kadesh,Catalog.gaza),(Catalog.«goshen-h1657h»,Catalog.gibeon)])
    (camp : Talmud.Person → Catalog.Entry)
    (returning : camp Catalog.israel = Catalog.gilgal) :
    (regions Catalog.joshua).Nodup ∧ edges.length = 2 ∧
  camp Catalog.israel ∉ edges.map Prod.fst ∧ camp Catalog.israel ∉ edges.map Prod.snd := by
  rw [areas,limits,returning]
  decide

/-! Jos.11.1 Jos.11.2 Jos.11.3 Jos.11.4 Jos.11.5 Jos.11.6 Jos.11.7 Jos.11.8 | jabin-h2985g hazor jobab-h3103i madon shimron-h8110a achshaph arabah chinnereth shephelah dor canaan amorites heth perizzites jebusites hivites hermon-mount mizpeh-valley | Who gathered in the north?
Jabin of Asor summons Jobab of Madon and two further kings. The wider call extends from the plain south of Ceneroth to the lowland and Dor, and to the Hevites under Hermon. Compare the countries of the messengers with the six peoples named. -/
theorem northKings (seat : Talmud.Person → Catalog.Entry)
    (first : seat Catalog.«jabin-h2985g» = Catalog.hazor)
    (second : seat Catalog.«jobab-h3103i» = Catalog.madon)
    (sent : Talmud.Person → List Catalog.Entry)
    (call : sent Catalog.«jabin-h2985g» = [Catalog.madon,Catalog.«shimron-h8110a»,Catalog.achshaph])
    (regions : List Catalog.Entry)
    (extent : regions = [Catalog.arabah,Catalog.chinnereth,Catalog.shephelah,Catalog.dor])
    (peoples : List (Sum Talmud.Person Catalog.Entry))
    (allies : peoples = [.inr Catalog.canaan,.inr Catalog.amorites,.inl Catalog.heth,.inr Catalog.perizzites,.inr Catalog.jebusites,.inr Catalog.hivites])
    (dwell : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (foot : dwell Catalog.hivites = (Catalog.«hermon-mount»,Catalog.«mizpeh-valley»)) :
    seat Catalog.«jobab-h3103i» ∈ sent Catalog.«jabin-h2985g» ∧ seat Catalog.«jabin-h2985g» ∉ sent Catalog.«jabin-h2985g» ∧
  regions.Nodup ∧ peoples.length = 6 ∧ peoples.getLast? = some (.inr Catalog.hivites) ∧
  (dwell Catalog.hivites).2 ∉ regions := by
  rw [first,second,call,extent,allies,foot]
  decide

/-! Jos.11.9 Jos.11.10 Jos.11.11 Jos.11.12 Jos.11.13 Jos.11.14 Jos.11.15 | joshua moses israel hazor | Which city was burned?
The horses and chariots are dealt with separately. Of the cities on the hills, the text makes Asor the sole exception. With Josue carrying out Moses’ command, burning any other such city is excluded. -/
theorem onlyAsor (obey : Talmud.Person → Talmud.Person → Prop)
    (fulfil : obey Catalog.joshua Catalog.moses)
    (hill : Catalog.Entry → Prop)
    (burn : Talmud.Person → Catalog.Entry → Prop)
    (exception : obey Catalog.joshua Catalog.moses → ∀ c,hill c → (burn Catalog.israel c ↔ c = Catalog.hazor))
    (main : hill Catalog.hazor) :
    burn Catalog.israel Catalog.hazor ∧ ∀ c,hill c → c ≠ Catalog.hazor → ¬ burn Catalog.israel c := by
  exact ⟨(exception fulfil _ main).mpr rfl,fun c h ne b => ne ((exception fulfil c h).mp b)⟩

/-! Jos.11.16 Jos.11.17 Jos.11.18 Jos.11.19 Jos.11.20 | joshua negeb goshen-h1657h arabah shephelah halak-mount seir baalgad lebanon-valley hermon-mount israel gibeon hivites | Did any city make peace?
After the account of Josue’s long campaign, the exception to taking cities by force is the agreement with the Hevites of Gabaon. The survey stretches from the ascent to Seir to Baalgad in the valley below Hermon. -/
theorem onlyGabaon (regions : Talmud.Person → List Catalog.Entry)
    (survey : regions Catalog.joshua = [Catalog.negeb,Catalog.«goshen-h1657h»,Catalog.arabah,Catalog.shephelah])
    (limits : List (Catalog.Entry × Catalog.Entry))
    (ends : limits = [(Catalog.«halak-mount»,Catalog.seir),(Catalog.baalgad,Catalog.«lebanon-valley»)])
    (below : Catalog.Entry → Catalog.Entry)
    (foot : below Catalog.«hermon-mount» = Catalog.baalgad)
    (peace : Talmud.Person → Catalog.Entry → Prop)
    (only : ∀ c,peace Catalog.israel c ↔ c = Catalog.gibeon)
    (home : Catalog.Entry → Catalog.Entry)
    (city : home Catalog.hivites = Catalog.gibeon) :
    peace Catalog.israel (home Catalog.hivites) ∧ ¬ peace Catalog.israel (below Catalog.«hermon-mount») ∧
  limits[1]? = some (below Catalog.«hermon-mount»,Catalog.«lebanon-valley») ∧ (regions Catalog.joshua).Nodup := by
  rw [only,only,city,foot,ends,survey]
  decide

/-! Jos.11.21 Jos.11.22 Jos.11.23 | joshua judah israel hebron debir anab anak gaza gath ashdod moses | Where did the Enacims remain?
Josue removes the children of Enac from the hill country of Juda and Israel. The account leaves three places where they remain. Neither Hebron nor Dabir nor Anab belongs to that second list. -/
theorem enacimsLeft (cleared : Talmud.Person → Talmud.Person → Talmud.Person → List Catalog.Entry)
    (towns : cleared Catalog.joshua Catalog.judah Catalog.israel = [Catalog.hebron,Catalog.debir,Catalog.anab])
    (remain : Talmud.Person → List Catalog.Entry)
    (coast : remain Catalog.anak = [Catalog.gaza,Catalog.gath,Catalog.ashdod])
    (obey : Talmud.Person → Talmud.Person → Prop)
    (law : obey Catalog.joshua Catalog.moses) :
    obey Catalog.joshua Catalog.moses ∧ (remain Catalog.anak).length = 3 ∧
  ∀ p,p ∈ cleared Catalog.joshua Catalog.judah Catalog.israel → p ∉ remain Catalog.anak := by
  refine ⟨law,?_,?_⟩
  · rw [coast]; rfl
  · rw [towns,coast]
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide

/-! Jos.12.1 Jos.12.2 Jos.12.3 Jos.12.4 Jos.12.5 Jos.12.6 | moses israel sihon heshbon og bashan rephaim ashtaroth edrei hermon-mount salecah geshur maacah gilead reuben gad manasseh tribe-gad tribe-manasseh | Who took the land east of the Jordan?
Moses and Israel take the eastern kingdoms of Sehon at Hesebon and Og of Basan. Og, one of the Raphaims, rules at Astaroth and Edrai. Hermon and Salecha occur in the western verse four and the eastern verse five. The land goes to Ruben, Gad and half of Manasses. -/
theorem eastKings (wins : Talmud.Person → Talmud.Person → List (Talmud.Person × Catalog.Entry))
    (kingsE : wins Catalog.moses Catalog.israel = [(Catalog.sihon,Catalog.heshbon),(Catalog.og,Catalog.bashan)])
    (rule : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (land : rule Catalog.og Catalog.rephaim = [Catalog.ashtaroth,Catalog.edrei,Catalog.«hermon-mount»,Catalog.salecah,Catalog.geshur,Catalog.maacah,Catalog.gilead])
    (shares : List (Talmud.Person × Nat))
    (grant : shares = [(Catalog.reuben,2),(Catalog.gad,2),(Catalog.manasseh,1)])
    (tribe : Talmud.Person → Catalog.Entry)
    (g : tribe Catalog.gad = Catalog.«tribe-gad»)
    (m : tribe Catalog.manasseh = Catalog.«tribe-manasseh») :
    (wins Catalog.moses Catalog.israel).length = 2 ∧ ((rule Catalog.og Catalog.rephaim).drop 2).take 2 = [Catalog.«hermon-mount»,Catalog.salecah] ∧
  (shares.map Prod.snd).sum = 5 ∧ (shares.tail.map fun p => tribe p.1) = [Catalog.«tribe-gad»,Catalog.«tribe-manasseh»] := by
  rw [kingsE,land,grant]
  exact ⟨rfl,rfl,rfl,by change [tribe Catalog.gad,tribe Catalog.manasseh] = _; rw [g,m]⟩

/-! Jos.12.7 Jos.12.8 Jos.12.9 Jos.12.10 Jos.12.11 Jos.12.12 Jos.12.13 Jos.12.14 Jos.12.15 Jos.12.16 Jos.12.17 Jos.12.18 Jos.12.19 Jos.12.20 Jos.12.21 Jos.12.22 Jos.12.23 Jos.12.24 | joshua jordan jericho ai jerusalem hebron jarmuth lachish eglon gezer debir gedor hormah arad libnah adullam makkedah bethel tappuah hepher-h2660b aphek lasharon madon hazor shimron-h8110a achshaph taanach megiddo kedesh jokneam dor galilee tirzah carmel goiim | How many kings did Josue smite west of the Jordan?
Each king is counted once, from Jericho to Thersa. The register pairs the names in the Douay with their keys in order. Bethel is a landmark for Hai in verse nine and has its own king in verse sixteen. Carmel locates Jachanan. The king of the nations at Galgal occupies one position. -/
theorem thirtyOne (roll : Talmud.Person → Catalog.Entry → List (Catalog.Entry × String))
    (cities : roll Catalog.joshua Catalog.jordan = [(Catalog.jericho,"Jericho"),(Catalog.ai,"Hai"),(Catalog.jerusalem,"Jerusalem"),(Catalog.hebron,"Hebron"),(Catalog.jarmuth,"Jerimoth"),(Catalog.lachish,"Lachis"),(Catalog.eglon,"Eglon"),(Catalog.gezer,"Gazer"),(Catalog.debir,"Dabir"),(Catalog.gedor,"Gader"),(Catalog.hormah,"Herma"),(Catalog.arad,"Hered"),(Catalog.libnah,"Lebna"),(Catalog.adullam,"Odullam"),(Catalog.makkedah,"Maceda"),(Catalog.bethel,"Bethel"),(Catalog.tappuah,"Taphua"),(Catalog.«hepher-h2660b»,"Opher"),(Catalog.aphek,"Aphec"),(Catalog.lasharon,"Saron"),(Catalog.madon,"Madon"),(Catalog.hazor,"Asor"),(Catalog.«shimron-h8110a»,"Semeron"),(Catalog.achshaph,"Achsaph"),(Catalog.taanach,"Thenac"),(Catalog.megiddo,"Megeddo"),(Catalog.kedesh,"Cades"),(Catalog.jokneam,"Jachanan"),(Catalog.dor,"Dor"),(Catalog.galilee,"Galgal"),(Catalog.tirzah,"Thersa")])
    (near : Catalog.Entry → Catalog.Entry)
    (hai : near Catalog.ai = Catalog.bethel)
    (carmel : near Catalog.jokneam = Catalog.carmel)
    (people : Catalog.Entry → Catalog.Entry)
    (galgal : people Catalog.galilee = Catalog.goiim) :
    let l := roll Catalog.joshua Catalog.jordan
  l.map Prod.snd = kings ∧ l.length = 31 ∧ (l.map Prod.fst).Nodup ∧
  (l.map Prod.fst).count (near Catalog.ai) = 1 ∧ near Catalog.jokneam ∉ l.map Prod.fst ∧
  l[29]?.map (fun p => people p.1) = some Catalog.goiim := by
  rw [cities,hai,carmel]
  exact ⟨rfl,rfl,by decide,by decide,by decide,congrArg some galgal⟩

end Bible.JoshuaKings
