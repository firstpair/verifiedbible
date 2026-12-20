import Bible.Catalog

namespace Bible.SharedBoundaries

/-! Jos.12.1 Jos.12.2 Jos.12.3 Jos.12.4 Jos.12.5 Jos.12.6 Jos.13.8 Jos.13.9 Jos.13.15 Jos.13.16 Jos.13.23 Jos.13.32 | sihon aroer arnon gilead jabbok ammon reuben medeba dibon jordan moses moab-plains jericho gad manasseh | Does the description of Ruben’s inheritance start with the same boundary as Sehon’s territory?
Aroer on the Arnon appears first in both accounts. The larger description extends to the Jaboc at Ammon. The grant names Medaba and Dibon. Distinguish their common starting point from the points mentioned later. -/
theorem arnon (edge : Talmud.Person → List Catalog.Entry)
    (old : edge Catalog.sihon = [Catalog.aroer,Catalog.arnon,Catalog.gilead,Catalog.jabbok,Catalog.ammon])
    (grant : edge Catalog.reuben = [Catalog.aroer,Catalog.arnon,Catalog.medeba,Catalog.dibon,Catalog.jordan])
    (given : Talmud.Person → Catalog.Entry → Catalog.Entry → List Talmud.Person)
    (who : given Catalog.moses Catalog.«moab-plains» Catalog.jericho = [Catalog.reuben,Catalog.gad,Catalog.manasseh]) :
    (edge Catalog.sihon).take 2 = (edge Catalog.reuben).take 2 ∧
  (edge Catalog.sihon).getLast? ≠ (edge Catalog.reuben).getLast? ∧
  Catalog.reuben ∈ given Catalog.moses Catalog.«moab-plains» Catalog.jericho := by
  rw [old,grant,who]
  decide

/-! Jos.12.1 Jos.12.2 Jos.12.3 Jos.12.4 Jos.12.7 Jos.12.8 | sihon jordan arabah chinnereth salt-sea beth-jeshimoth asedoth-slopes pisgah joshua shephelah negeb | Can the plain and the slopes alone distinguish the eastern account from the western one?
The Arabah and the slopes of Asedoth occur in both lists of terrain by the Jordan. Compare the named features. The southern district and the low country belong to the western list here. -/
theorem bothBanks (features : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (east : features Catalog.sihon Catalog.jordan = [Catalog.arabah,Catalog.chinnereth,Catalog.«salt-sea»,Catalog.«beth-jeshimoth»,Catalog.«asedoth-slopes»,Catalog.pisgah])
    (west : features Catalog.joshua Catalog.jordan = [Catalog.shephelah,Catalog.arabah,Catalog.«asedoth-slopes»,Catalog.negeb])
    (x : Catalog.Entry) :
    x ∈ features Catalog.sihon Catalog.jordan ∧ x ∈ features Catalog.joshua Catalog.jordan ↔
  x = Catalog.arabah ∨ x = Catalog.«asedoth-slopes» := by
  rw [east,west]
  constructor
  · rintro ⟨h,k⟩
    simp only [List.mem_cons,List.not_mem_nil] at k
    rcases k with rfl|rfl|rfl|rfl|contra
    · exact False.elim ((by decide : Catalog.shephelah ∉ [Catalog.arabah,Catalog.chinnereth,Catalog.«salt-sea»,Catalog.«beth-jeshimoth»,Catalog.«asedoth-slopes»,Catalog.pisgah]) h)
    · left; rfl
    · right; rfl
    · exact False.elim ((by decide : Catalog.negeb ∉ [Catalog.arabah,Catalog.chinnereth,Catalog.«salt-sea»,Catalog.«beth-jeshimoth»,Catalog.«asedoth-slopes»,Catalog.pisgah]) h)
    · contradiction
  · rintro (rfl|rfl) <;> decide

/-! Jos.12.1 Jos.12.2 Jos.12.7 Jos.13.5 Jos.13.6 | israel jordan arnon hermon-mount joshua lebanon-valley baalgad halak-mount seir lebanon hamath | Where does the western summary meet the description of Libanus?
Israel’s eastern list runs from the Arnon to Hermon. Baalgad in the valley of Libanus stands below Hermon in the next account. Starting from the same Baalgad, the two descriptions lead towards Seir and towards Emath respectively. -/
theorem hermon (summary : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (east : summary Catalog.israel Catalog.jordan = [Catalog.arnon,Catalog.«hermon-mount»])
    (west : summary Catalog.joshua Catalog.«lebanon-valley» = [Catalog.baalgad,Catalog.«halak-mount»,Catalog.seir])
    (further : summary Catalog.israel Catalog.lebanon = [Catalog.baalgad,Catalog.«hermon-mount»,Catalog.hamath])
    (site : Catalog.Entry → Catalog.Entry)
    (foot : site Catalog.baalgad = Catalog.«hermon-mount») :
    (summary Catalog.joshua Catalog.«lebanon-valley»).head? = (summary Catalog.israel Catalog.lebanon).head? ∧
  (summary Catalog.joshua Catalog.«lebanon-valley»).head?.map site = (summary Catalog.israel Catalog.jordan).getLast? ∧
  (summary Catalog.joshua Catalog.«lebanon-valley»).getLast? ≠ (summary Catalog.israel Catalog.lebanon).getLast? := by
  rw [east,west,further]
  exact ⟨rfl,congrArg some foot,by decide⟩

/-! Jos.3.10 Jos.12.2 Jos.12.8 Jos.24.11 | canaan heth hivites perizzites girgashite jebusites amorites | Which people drops out of the summary of the western campaign?
The six names in the summary all occur in Josue’s sevenfold list before the crossing. Test the difference by identity, allowing for a change of order. -/
theorem sixOfSeven (promised summary : List (Sum Talmud.Person Catalog.Entry))
    (seven : promised = [.inr Catalog.canaan,.inl Catalog.heth,.inr Catalog.hivites,.inr Catalog.perizzites,.inr Catalog.girgashite,.inr Catalog.jebusites,.inr Catalog.amorites])
    (six : summary = [.inl Catalog.heth,.inr Catalog.amorites,.inr Catalog.canaan,.inr Catalog.perizzites,.inr Catalog.hivites,.inr Catalog.jebusites]) :
    promised.filter (fun k => decide (k ∉ summary)) = [.inr Catalog.girgashite] ∧
  summary.filter (fun k => decide (k ∉ promised)) = [] := by
  rw [seven,six]
  decide

/-! Jos.13.3 Jos.13.4 Jos.13.5 Jos.13.6 | philistia gaza ashdod ashkelon gath ekron canaan avvim mearah aphek-h0663h amorites lebanon gebal baalgad hamath sidon | Does the next description of Chanaan repeat any of the five Philistine cities?
Group the five cities together. The following lines name Hevites, Maara of the Sidonians and Apheca towards the Amorites. Test those entries against the five and mark the separate reference to the land of Gebal. -/
theorem stillToDivide (lords : Catalog.Entry → List Catalog.Entry)
    (five : lords Catalog.philistia = [Catalog.gaza,Catalog.ashdod,Catalog.ashkelon,Catalog.gath,Catalog.ekron])
    (more : Catalog.Entry → List Catalog.Entry)
    (south : more Catalog.canaan = [Catalog.avvim,Catalog.mearah,Catalog.«aphek-h0663h»,Catalog.amorites])
    (north : more Catalog.lebanon = [Catalog.gebal,Catalog.baalgad,Catalog.hamath])
    (ofCity : Catalog.Entry → Catalog.Entry)
    (town : ofCity Catalog.mearah = Catalog.sidon) :
    (lords Catalog.philistia).length = 5 ∧
  (more Catalog.canaan ++ more Catalog.lebanon).all (fun k => decide (k ∉ lords Catalog.philistia)) = true ∧
  (more Catalog.canaan)[1]?.map ofCity = some Catalog.sidon := by
  rw [five,south,north]
  exact ⟨rfl,by decide,congrArg some town⟩

/-! Jos.13.21 Jos.13.22 Jos.24.9 Jos.24.10 Num.31.8 | midian evi rekem-h7552g zur-h6698h hur-h2354h reba balaam beor balak israel | Do the two accounts count Balaam as a sixth prince of Madian?
Compare the order of the five princes in Numbers with the order in the account of the inheritance. The additional death is that of Balaam, son of Beor, whom Balac had summoned to curse Israel. -/
theorem princes (princes slain : Catalog.Entry → List Talmud.Person)
    (roll : princes Catalog.midian = [Catalog.evi,Catalog.«rekem-h7552g»,Catalog.«zur-h6698h»,Catalog.«hur-h2354h»,Catalog.reba])
    (deaths : slain Catalog.midian = [Catalog.evi,Catalog.«rekem-h7552g»,Catalog.«zur-h6698h»,Catalog.«hur-h2354h»,Catalog.reba,Catalog.balaam])
    (father : Talmud.Person → Talmud.Person)
    (beor : father Catalog.balaam = Catalog.beor)
    (sentFor : Talmud.Person → Talmud.Person → Talmud.Person)
    (call : sentFor Catalog.balak Catalog.israel = Catalog.balaam) :
    (slain Catalog.midian).take 5 = princes Catalog.midian ∧
  (slain Catalog.midian).drop 5 = [sentFor Catalog.balak Catalog.israel] ∧
  sentFor Catalog.balak Catalog.israel ∉ princes Catalog.midian ∧ father (sentFor Catalog.balak Catalog.israel) = Catalog.beor := by
  rw [roll,deaths,call,beor]
  decide

/-! Jos.15.1 Jos.15.2 Jos.15.3 Jos.15.4 Jos.15.5 Jos.15.11 Jos.15.12 | judah tribe-judah edom salt-sea akrabbim zin kadesh hezron-border addar-h0146g karka azmon brook-of-egypt great-sea ekron shikkeron baalah-mount jabneel | Where do Juda’s southern and western borders end?
Start on the Salt Sea and follow the southern markers on the side of Edom, through Sin to the torrent of Egypt. The course from Accaron comes to the same sea from a different direction. -/
theorem southernEdge (tribe : Talmud.Person → Catalog.Entry)
    (house : tribe Catalog.judah = Catalog.«tribe-judah»)
    (south : Catalog.Entry → Catalog.Entry → List Catalog.Entry)
    (way : south Catalog.«tribe-judah» Catalog.edom = [Catalog.«salt-sea»,Catalog.akrabbim,Catalog.zin,Catalog.kadesh,Catalog.«hezron-border»,Catalog.«addar-h0146g»,Catalog.karka,Catalog.azmon,Catalog.«brook-of-egypt»,Catalog.«great-sea»])
    (west : Catalog.Entry → List Catalog.Entry)
    (endpoints : west Catalog.«tribe-judah» = [Catalog.ekron,Catalog.shikkeron,Catalog.«baalah-mount»,Catalog.jabneel,Catalog.«great-sea»]) :
    let path := south (tribe Catalog.judah) Catalog.edom
  path.take 3 = [Catalog.«salt-sea»,Catalog.akrabbim,Catalog.zin] ∧ path.getLast? = (west (tribe Catalog.judah)).getLast? ∧
  path.filter (fun x => decide (x ∈ west (tribe Catalog.judah))) = [Catalog.«great-sea»] := by
  rw [house,way,endpoints]
  decide

/-! Jos.15.5 Jos.15.6 Jos.15.7 Jos.15.8 Jos.15.9 Jos.18.14 Jos.18.15 Jos.18.16 Jos.18.17 Jos.18.18 Jos.18.19 Jos.18.20 | judah beth-hoglah bohan adummim en-shemesh en-rogel topheth rephaim-valley nephtoah kiriath-jearim benjamin reuben | Do Juda and Benjamin name the same springs in reverse order?
Compare the shared landmarks between Beth-Hagla and Cariathiarim. Take the stone of Boen as a personal marker, and use the ascent of Adommim as the common point near Galgal. The lists trace the same sequence in opposite directions. -/
theorem mirror (markers : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (north : markers Catalog.judah = [.inr Catalog.«beth-hoglah»,.inl Catalog.bohan,.inr Catalog.adummim,.inr Catalog.«en-shemesh»,.inr Catalog.«en-rogel»,.inr Catalog.topheth,.inr Catalog.«rephaim-valley»,.inr Catalog.nephtoah,.inr Catalog.«kiriath-jearim»])
    (south : markers Catalog.benjamin = [.inr Catalog.«kiriath-jearim»,.inr Catalog.nephtoah,.inr Catalog.«rephaim-valley»,.inr Catalog.topheth,.inr Catalog.«en-rogel»,.inr Catalog.«en-shemesh»,.inr Catalog.adummim,.inl Catalog.bohan,.inr Catalog.«beth-hoglah»])
    (father : Talmud.Person → Talmud.Person)
    (stone : father Catalog.bohan = Catalog.reuben) :
    (markers Catalog.judah).reverse = markers Catalog.benjamin ∧ (markers Catalog.judah).Nodup ∧
  (markers Catalog.benjamin)[7]? = some (.inl Catalog.bohan) ∧ father Catalog.bohan = Catalog.reuben := by
  rw [north,south,stone]
  decide

/-! Jos.15.6 Jos.15.7 Jos.15.8 Jos.15.9 Jos.18.16 Jos.18.17 Jos.18.18 | beth-arabah arabah jerusalem achor-valley debir-h1688g gilgal en-shemesh en-rogel topheth adummim jebusites debir | What lies between the stone of Boen and the Jebusite side of Jerusalem?
On Juda’s side the route goes past the valley of Achor towards Debara, distinct from Dabir taken by Othoniel. Both descriptions put Galgal or Geliloth opposite the ascent. The two springs come before the valley of Ennom when going towards Jerusalem. -/
theorem bohan (plain : Catalog.Entry → Catalog.Entry)
    (down : plain Catalog.«beth-arabah» = Catalog.arabah)
    (sectionOf : Catalog.Entry → Catalog.Entry → List Catalog.Entry)
    (line : sectionOf Catalog.«beth-arabah» Catalog.jerusalem = [Catalog.«achor-valley»,Catalog.«debir-h1688g»,Catalog.gilgal,Catalog.«en-shemesh»,Catalog.«en-rogel»,Catalog.topheth])
    (beside : Catalog.Entry → Catalog.Entry)
    (ascent : beside Catalog.gilgal = Catalog.adummim)
    (side : beside Catalog.topheth = Catalog.jebusites) :
    let part := sectionOf Catalog.«beth-arabah» Catalog.jerusalem
  plain Catalog.«beth-arabah» = Catalog.arabah ∧ Catalog.debir ∉ part ∧ part[2]?.map beside = some Catalog.adummim ∧
  (part.drop 3).take 2 = [Catalog.«en-shemesh»,Catalog.«en-rogel»] ∧ part.getLast?.map beside = some Catalog.jebusites := by
  rw [line]
  exact ⟨down,by decide,congrArg some ascent,rfl,congrArg some side⟩

/-! Jos.15.9 Jos.15.10 Jos.15.11 Jos.18.14 Jos.18.15 | nephtoah ephron-mount kiriath-jearim seir-mount-h8165h chesalon beth-shemesh timnah ekron shikkeron baalah-mount | Does the border keep going through Baala under its second name?
Baala here is Cariathiarim. Join the account from Nephtoa via mount Ephron to the next stage westwards. The town at the join counts once. Mount Baala further west has its own key. -/
theorem baala (first second : List Catalog.Entry)
    (one : first = [Catalog.nephtoah,Catalog.«ephron-mount»,Catalog.«kiriath-jearim»])
    (two : second = [Catalog.«kiriath-jearim»,Catalog.«seir-mount-h8165h»,Catalog.chesalon,Catalog.«beth-shemesh»,Catalog.timnah,Catalog.ekron,Catalog.shikkeron,Catalog.«baalah-mount»]) :
    first.getLast? = second.head? ∧ (first ++ second.tail).length = 10 ∧
  (first ++ second.tail).Nodup ∧ Catalog.«baalah-mount» ≠ Catalog.«kiriath-jearim» := by
  rw [one,two]
  decide

/-! Jos.16.6 Jos.16.7 Jos.18.11 Jos.18.12 Jos.18.13 Jos.18.19 Jos.18.20 | ephraim janoah ataroth naaran jericho jordan benjamin beth-aven tribe-benjamin | How do the borders of Ephraim and Benjamin meet at Jericho?
The descent from Janoe to the Jordan ends with Jericho and the river. Benjamin’s northern line begins with the same pair reversed and goes on to Bethaven. The river is also the eastern border of Benjamin. -/
theorem jericho (points : Talmud.Person → List Catalog.Entry)
    (endOf : points Catalog.ephraim = [Catalog.janoah,Catalog.ataroth,Catalog.naaran,Catalog.jericho,Catalog.jordan])
    (startOf : points Catalog.benjamin = [Catalog.jordan,Catalog.jericho,Catalog.«beth-aven»])
    (tribe : Talmud.Person → Catalog.Entry)
    (part : tribe Catalog.benjamin = Catalog.«tribe-benjamin»)
    (east : Catalog.Entry → Catalog.Entry)
    (river : east Catalog.«tribe-benjamin» = Catalog.jordan) :
    ((points Catalog.ephraim).drop 3).reverse = (points Catalog.benjamin).take 2 ∧
  (points Catalog.ephraim).getLast? = some (east (tribe Catalog.benjamin)) := by
  rw [endOf,startOf,part,river]
  decide

/-! Jos.16.6 Jos.16.9 Jos.17.7 Jos.17.8 | manasseh asher michmethath tappuah shechem tribe-manasseh ephraim tribe-ephraim | Can the land and the town of Taphua have different holders?
The line of Manasses starts at Aser, passes Machmethath facing Sichem and reaches the spring of Taphua. Read the assignment of the surrounding land separately from the assignment of the town to Ephraim. -/
theorem taphua (line : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (way : line Catalog.manasseh Catalog.asher = [Catalog.michmethath,Catalog.tappuah])
    (faces : Catalog.Entry → Catalog.Entry)
    (look : faces Catalog.michmethath = Catalog.shechem)
    (lot : Talmud.Person → Catalog.Entry)
    (west : lot Catalog.manasseh = Catalog.«tribe-manasseh»)
    (south : lot Catalog.ephraim = Catalog.«tribe-ephraim»)
    (land town : Catalog.Entry → Catalog.Entry)
    (field : land Catalog.tappuah = lot Catalog.manasseh)
    (city : town Catalog.tappuah = lot Catalog.ephraim) :
    (line Catalog.manasseh Catalog.asher).head?.map faces = some Catalog.shechem ∧
  (line Catalog.manasseh Catalog.asher).getLast?.map land ≠ (line Catalog.manasseh Catalog.asher).getLast?.map town := by
  rw [way]
  refine ⟨congrArg some look,?_⟩
  change some (land Catalog.tappuah) ≠ some (town Catalog.tappuah)
  rw [field,city,west,south]
  decide

end Bible.SharedBoundaries
