import Bible.EzekielCity

namespace Bible.ShoreBoundaries

/-! Gen.10.5 | gentile | Does a common heading for the islands imply one language?
The division of the islands of the Gentiles is described by tongues, families and nations. Two families can be classified under one heading while their language labels differ. The model is a possibility, not a count of the languages. -/
theorem tongues : ∃ group : Bool → Catalog.Entry, ∃ tongue : Bool → Nat, group true = Catalog.gentile ∧ group false = Catalog.gentile ∧ tongue true ≠ tongue false := by
  exact ⟨fun _ => Catalog.gentile,fun b => if b then 1 else 0,rfl,rfl,by decide⟩

/-! Gen.14.3 | siddim-valley salt-sea | Can the earlier valley and the present sea refer to one site?
The narrator identifies the place of assembly with what is now the salt sea. A single location function can map different headings to the same site. The lexical distinction alone cannot disprove the identification. -/
theorem site (location : Catalog.Entry → Nat)
    (now : location Catalog.«siddim-valley» = location Catalog.«salt-sea») : ¬Function.Injective location := by
  exact fun h => (by decide : Catalog.«siddim-valley» ≠ Catalog.«salt-sea») (h now)

/-! Gen.41.48 Gen.41.49 1Ki.4.20 1Ki.4.29 | joseph israel judah solomon | Do the three sand comparisons supply a common numerical measure?
Joseph’s grain, the population of Juda and Israel and Solomon’s breadth of heart are all compared with sand. The people in the population comparison form a pair separate from the two individual figures. A shared simile supplies no equation of the quantities. -/
theorem sand (likeSand : Talmud.Person → Prop)
    (grain : likeSand Catalog.joseph)
    (breadth : likeSand Catalog.solomon) : ∃ p q, likeSand p ∧ likeSand q ∧ p ≠ q ∧ p ∉ [Catalog.judah,Catalog.israel] ∧ q ∉ [Catalog.judah,Catalog.israel] := by
  exact ⟨_,_,grain,breadth,by decide,by decide,by decide⟩

/-! Num.13.30 | amalek negeb heth jebusites amorites canaan jordan | How many groups are placed in the mountains between the southern and riverside reports?
The report puts Amalec in the south, names three peoples in the mountains and places the Chanaanite near the sea and Jordan. The regional keys identify the flanks of the three-name list. -/
theorem scouts (dwells : String → String → Prop)
    (south : dwells Catalog.amalek.slug Catalog.negeb.slug)
    (river : dwells Catalog.canaan.slug Catalog.jordan.slug) : (∃ a b, dwells a Catalog.negeb.slug ∧ dwells b Catalog.jordan.slug ∧ a ≠ b) ∧ [Catalog.heth.slug,Catalog.jebusites.slug,Catalog.amorites.slug].eraseDups.length = 3 := by
  exact ⟨⟨_,_,south,river,by decide⟩,by decide⟩

/-! Num.34.3 Num.34.12 Jos.15.2 Jos.15.5 Jos.18.19 | zin edom salt-sea jordan beth-hoglah | How can a southern boundary and an eastern boundary meet?
The survey starts near Edom in the wilderness indexed as Zin and closes by the Jordan at the salt sea. Juda’s southern and eastern descriptions both name the sea. The later account reaches its northern end by Bethhagla. The common landmark witnesses intersection of the two descriptions. -/
theorem corner (southern eastern : Catalog.Entry → Prop)
    (start : southern Catalog.«salt-sea»)
    (endPoint : eastern Catalog.«salt-sea») : ∃ p, southern p ∧ eastern p ∧ p.slug ∉ [Catalog.zin.slug,Catalog.edom.slug,Catalog.jordan.slug,Catalog.«beth-hoglah».slug] := by
  exact ⟨_,start,endPoint,by decide⟩

/-! Num.34.5 Num.34.6 Num.34.7 Jos.15.4 | azmon brook-of-egypt great-sea hor-north | Where does the end of the southern description become the starting point for the north?
Both boundary lists reach the great sea through Asemona and the torrent of Egypt. Numbers follows the western edge and begins its northern description from the same sea. The northern mountain has its own entry for Hor, distinct from the mountain by Edom. -/
theorem boundary : [Catalog.azmon,Catalog.«brook-of-egypt»,Catalog.«great-sea»].getLast? = [Catalog.«great-sea»,Catalog.«hor-north»].head? ∧ Catalog.«great-sea» ≠ Catalog.«hor-north» := by
  decide

/-! Deu.1.7 Deu.11.24 Jos.1.4 | amorites arabah shephelah negeb canaan lebanon great-sea heth euphrates | Which northern and western markers persist in the two statements of extent?
The instruction ranges over Amorite country, plain, lowland, south and Chanaan. The later descriptions share Libanus, Euphrates and the western sea. The Hethite heading in Josue describes territory within the extent. -/
theorem extent : [Catalog.lebanon.slug,Catalog.euphrates.slug,Catalog.«great-sea».slug].filter (fun x => [Catalog.amorites.slug,Catalog.arabah.slug,Catalog.shephelah.slug,Catalog.negeb.slug,Catalog.canaan.slug,Catalog.lebanon.slug,Catalog.heth.slug].contains x) = [Catalog.lebanon.slug] := by
  decide

/-! Deu.4.49 Jos.12.3 | arabah jordan salt-sea pisgah | Does the plain extend to the same sea in both descriptions?
The account beyond the Jordan joins the sea of the wilderness and the foot of Phasga. Josue identifies that sea as the salt sea. The two accounts can share a terminus without identifying the river with the sea. -/
theorem plain (reaches : Catalog.Entry → Catalog.Entry → Prop)
    (edge : reaches Catalog.arabah Catalog.«salt-sea») : ∃ p, reaches Catalog.arabah p ∧ p ∉ [Catalog.jordan,Catalog.pisgah] := by
  exact ⟨_,edge,by decide⟩

/-! Deu.34.2 | naphtali ephraim manasseh judah | Which territory is named last before the furthermost sea?
Nephtali comes first, then Ephraim and Manasses together. Juda closes the sequence. The fourth entry follows both members of the middle pair. -/
theorem view : [Catalog.naphtali,Catalog.ephraim,Catalog.manasseh,Catalog.judah].eraseDups[3]? = some Catalog.judah := by
  decide

/-! Jos.3.16 | adam-h0121h zarethan salt-sea jericho | Do the stopping point and crossing point occupy the same role?
The upstream account locates Adom beside Sarthan. The lower flow toward the salt sea fails, and the people cross opposite Jericho. The four directory keys separate the upstream pair from the crossing and downstream destination. -/
theorem stopped : [Catalog.«adam-h0121h»,Catalog.zarethan].filter (fun p => p == Catalog.«salt-sea» || p == Catalog.jericho) = [] := by
  decide

/-! Jos.5.1 Jos.9.1 | amorites canaan israel jordan great-sea lebanon shephelah heth perizzites hivites jebusites girgashite | Which groups recur after news of the Jordan crossing?
The kings of the Amorrhites and Chanaan hear about Israel crossing the Jordan. The later gathering extends across the lowlands to the great sea and Libanus. Those two groups recur among the six printed names. The Gergesite concordance key is outside that English list. -/
theorem kings : [Catalog.heth.slug,Catalog.amorites.slug,Catalog.canaan.slug,Catalog.perizzites.slug,Catalog.hivites.slug,Catalog.jebusites.slug].filter (fun x => [Catalog.amorites.slug,Catalog.canaan.slug,Catalog.girgashite.slug].contains x) = [Catalog.amorites.slug,Catalog.canaan.slug] ∧ [Catalog.jordan.slug,Catalog.«great-sea».slug,Catalog.lebanon.slug,Catalog.shephelah.slug].eraseDups.length = 4 ∧ Catalog.israel.slug ≠ Catalog.canaan.slug := by
  decide

/-! Jos.15.11 | ekron shikkeron baalah-mount jabneel great-sea | Which waypoint immediately precedes the sea?
The line bends from Accaron to Sechrona, passes mount Baala and reaches Jebneel. Reversing the sequence puts the sea and its last approach first. -/
theorem approach : [Catalog.ekron,Catalog.shikkeron,Catalog.«baalah-mount»,Catalog.jabneel,Catalog.«great-sea»].reverse.take 2 = [Catalog.«great-sea»,Catalog.jabneel] := by
  decide

/-! Jos.15.46 Jos.15.47 | ekron ashdod jemnath gaza brook-of-egypt great-sea | Which city carries over between the two coastal descriptions?
The first description goes from Accaron toward Azotus. The next joins Azotus and Gaza to the torrent of Egypt and the great sea. STEP lists Jemnath as a Septuagint addition at 15:46. It supplies no extra shared city in the two English lists. -/
theorem adjacent : [Catalog.ekron,Catalog.ashdod].filter (fun p => [Catalog.ashdod,Catalog.gaza,Catalog.«brook-of-egypt»,Catalog.«great-sea»].contains p) = [Catalog.ashdod] ∧ Catalog.jemnath ≠ Catalog.ashdod := by
  decide

/-! Jos.16.3 Jos.16.6 | japhlet beth-horon-lower gezer great-sea michmethath taanath-shiloh janoah | Do the two stretches give the same intermediate landmarks?
The westward description passes the border of Jephleti, lower Beth-horon and Gazer. The next account turns from Machmethath through Thanath-selo to Janoe. Removing the sea from the comparison leaves different sets of waypoints. -/
theorem turns : [Catalog.japhlet.slug,Catalog.«beth-horon-lower».slug,Catalog.gezer.slug,Catalog.«great-sea».slug].filter (fun x => [Catalog.michmethath.slug,Catalog.«taanath-shiloh».slug,Catalog.janoah.slug].contains x) = [] := by
  decide

/-! Jos.16.8 Jos.17.9 Jos.17.10 | tappuah kanah-h7071g ephraim manasseh asher issachar tribe-ephraim tribe-manasseh tribe-asher tribe-issachar | Which two allotments meet at the valley of reeds?
The boundary from Taphua reaches the valley indexed as Kanah. Ephraim and Manasses share a border, and Aser and Issachar are named as neighbours. Pairing each ancestral heading with its tribe preserves the four territorial names. -/
theorem tribes : [(Catalog.ephraim,Catalog.«tribe-ephraim»),(Catalog.manasseh,Catalog.«tribe-manasseh»),(Catalog.asher,Catalog.«tribe-asher»),(Catalog.issachar,Catalog.«tribe-issachar»)].map Prod.snd = [Catalog.«tribe-ephraim»,Catalog.«tribe-manasseh»,Catalog.«tribe-asher»,Catalog.«tribe-issachar»] ∧ Catalog.tappuah ≠ Catalog.«kanah-h7071g» := by
  decide

/-! Jos.18.14 Jos.18.15 | beth-horon-lower kiriath-jearim judah tribe-judah ephron-mount nephtoah | Where does the western description join the southern one?
The western line from the vicinity of Beth-horon reaches Cariathiarim in Juda. The south begins at that point and goes to the waters of Nephtoa. The hill and ancestral keys describe the setting of the junction. -/
theorem junction : [Catalog.«beth-horon-lower».slug,Catalog.«ephron-mount».slug,Catalog.«kiriath-jearim».slug].getLast? = [Catalog.«kiriath-jearim».slug,Catalog.nephtoah.slug].head? ∧ Catalog.judah.slug ≠ Catalog.«tribe-judah».slug := by
  decide

/-! Jos.19.11 | mareal dabbesheth jokneam | Which place lies between Merala and the torrent opposite Jeconam?
The route goes up from Merala to Debbaseth before the torrent. Debbaseth occupies the middle position in the three-name sequence. -/
theorem torrent : [Catalog.mareal,Catalog.dabbesheth,Catalog.jokneam].eraseDups[1]? = some Catalog.dabbesheth := by
  decide

/-! Jos.19.26 Jos.19.29 | allammelech amad mishal carmel-mount shihor-libnath ramah-h7414h tyre hosah-h2621g achzib-h0392h ahlab | Do the two approaches to the sea repeat any named landmark?
One list runs through Elmelech, Amaad and Messal to Carmel and Sihor. The later return passes Tyre and Hosa toward Achziba. The two lists have no common key even with the additional Ahlab concordance heading. -/
theorem coast : [Catalog.allammelech,Catalog.amad,Catalog.mishal,Catalog.«carmel-mount»,Catalog.«shihor-libnath»].filter (fun p => [Catalog.«ramah-h7414h»,Catalog.tyre,Catalog.«hosah-h2621g»,Catalog.«achzib-h0392h»,Catalog.ahlab].contains p) = [] := by
  decide

/-! Jos.23.4 Jos.24.7 | great-sea jordan egypt | Which two geographical limits belong to the allotment?
The division by lot extends from the Jordan to the great sea. The later recollection mentions the Egyptians covered by the sea. Egypt identifies the pursuing party’s country outside the allotment’s pair of markers. -/
theorem lot : Catalog.egypt ∉ [Catalog.jordan,Catalog.«great-sea»] ∧ Catalog.jordan ≠ Catalog.«great-sea» := by
  decide

/-! Jdg.7.12 1Sa.13.5 2Sa.17.11 | midian amalek east philistia israel michmash beth-aven dan beersheba | What is counted exactly among the comparisons with sand?
The camels of Madian, Amalec and the eastern peoples are compared with sand. So are the forces mustered from Dan to Bersabee in the later advice. Only the Philistine account near Machmas and Bethaven gives a ratio of chariots to horsemen, leaving the other people uncounted. -/
theorem chariots (cars riders : String → Nat)
    (camp : cars Catalog.philistia.slug = 30000)
    (horse : riders Catalog.philistia.slug = 6000) : cars Catalog.philistia.slug = 5 * riders Catalog.philistia.slug ∧ [Catalog.midian.slug,Catalog.amalek.slug,Catalog.east.slug].eraseDups.length = 3 ∧ [Catalog.michmash.slug,Catalog.«beth-aven».slug,Catalog.dan.slug,Catalog.beersheba.slug,Catalog.israel.slug].eraseDups.length = 5 := by
  exact ⟨by omega,by decide,by decide⟩

/-! 1Ki.18.43 1Ki.18.44 | elijah ahab | Who sends the message after the seventh look?
Elias sends his servant back to look toward the sea. The small cloud at the seventh look prompts a message to Achab to prepare his chariot. A report on the seventh observation leaves six earlier observations. -/
theorem cloud (sends : Talmud.Person → Talmud.Person → Nat → Prop)
    (report : sends Catalog.elijah Catalog.ahab 7) : ∃ n, sends Catalog.elijah Catalog.ahab n ∧ n - 1 = 6 ∧ Catalog.elijah ≠ Catalog.ahab := by
  exact ⟨_,report,by decide,by decide⟩

/-! 2Ki.14.25 | israel hamath salt-sea jonah amittai gath-hepher | Does the prophet’s home supply a third endpoint for the restoration?
The borders of Israel run from the entrance of Emath to the sea of the wilderness. Geth in Opher belongs to the identification of Jonas son of Amathi. The hometown is distinct from both boundary markers. -/
theorem prophet (son : Talmud.Person → Talmud.Person → Prop)
    (home : Talmud.Person → Catalog.Entry → Prop)
    (lineage : son Catalog.jonah Catalog.amittai)
    (town : home Catalog.jonah Catalog.«gath-hepher») : ∃ p place, son p Catalog.amittai ∧ home p place ∧ place ∉ [Catalog.hamath,Catalog.«salt-sea»] ∧ p ≠ Catalog.israel := by
  exact ⟨_,_,lineage,town,by decide,by decide⟩

/-! 1Ch.18.8 | berothah tibhath hadadezer david solomon molten-sea | Who obtains the bronze and who uses it for the sea?
David obtains bronze from two cities of Adarezer. Solomon later makes the temple basin, pillars and vessels. The directory indexes the two cities under Tibhath and Berothah. The sea here is a manufactured object. -/
theorem metal (obtains : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (makes : Talmud.Person → Catalog.Entry → Prop)
    (a : obtains Catalog.david Catalog.hadadezer Catalog.tibhath)
    (b : obtains Catalog.david Catalog.hadadezer Catalog.berothah)
    (basin : makes Catalog.solomon Catalog.«molten-sea») : ∃ p q, obtains p Catalog.hadadezer Catalog.tibhath ∧ obtains p Catalog.hadadezer Catalog.berothah ∧ makes q Catalog.«molten-sea» ∧ p ≠ q := by
  exact ⟨_,_,a,b,basin,by decide⟩

/-! 2Ch.20.2 | edom engedi jehoshaphat | Is the position reported to Josaphat identical to the point of origin?
The report places the force at Engaddi. The Douay line reads Syria for the origin where the concordance has Edom. Keeping that variant separate avoids treating the reported position as a second name for the origin. -/
theorem dispatch (told : Talmud.Person → String → Prop)
    (news : told Catalog.jehoshaphat Catalog.engedi.slug) : ∃ point, told Catalog.jehoshaphat point ∧ point ≠ Catalog.edom.slug := by
  exact ⟨_,news,by decide⟩

/-! Ezr.3.7 | cyrus persia sidon tyre lebanon joppa | Which two ports supply the carriers of timber?
Sidonians and Tyrians are paid in provisions to bring cedar from Libanus to Joppe. Cyrus of Persia authorizes the work. The shared destination is distinct from both carriers’ cities. -/
theorem cedar (bring : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (king : Talmud.Person → String → Prop)
    (a : bring Catalog.sidon Catalog.lebanon Catalog.joppa)
    (b : bring Catalog.tyre Catalog.lebanon Catalog.joppa)
    (authority : king Catalog.cyrus Catalog.persia.slug) : (∃ port, bring Catalog.sidon Catalog.lebanon port ∧ bring Catalog.tyre Catalog.lebanon port ∧ port ∉ [Catalog.sidon,Catalog.tyre]) ∧ ∃ ruler, king ruler Catalog.persia.slug := by
  exact ⟨⟨_,a,b,by decide⟩,⟨_,authority⟩⟩

/-! Tob.8.7 | tobias tobias-younger | Who calls on sea, springs and rivers to bless God?
The younger Tobias prays after his marriage. The shared spelling heading leads to the same verse. The three waters belong to one invocation by the younger speaker. -/
theorem prayer (invokes : Talmud.Person → Prop)
    (voice : invokes Catalog.«tobias-younger») : ∃ p, invokes p ∧ p.slug ≠ Catalog.tobias.slug := by
  exact ⟨_,voice,by decide⟩

/-! Jdt.2.15 | cilicia japheth-coast | How many endpoints are supplied by the southern coastal description?
The account gives an extent from Cilicia to the coasts of Japheth toward the south. The second key is a regional heading, so the endpoints describe two locations. -/
theorem southern (extent : Catalog.Entry → Catalog.Entry → Prop)
    (line : extent Catalog.cilicia Catalog.«japheth-coast») : ∃ start finish, extent start finish ∧ start ≠ finish := by
  exact ⟨_,_,line,by decide⟩

/-! Est.10.1 | ahasuerus | Does the levy of Assuerus leave the islands exempt?
The account includes both land and islands in the tribute. Within that two-part division every category is subject to the levy. -/
theorem tribute (tax : Talmud.Person → Bool → Prop)
    (land : tax Catalog.ahasuerus true)
    (islands : tax Catalog.ahasuerus false) : ∀ kind, tax Catalog.ahasuerus kind := by
  intro kind; cases kind <;> assumption

/-! Psa.67.23 Psa.88.13 | bashan hermon-mount tabor-mount | Which mountain names form the rejoicing pair?
One psalm speaks of return from Basan and the depth of the sea. The other names Thabor and Hermon together after the north and the sea. Basan stays outside that pair. -/
theorem mountains : Catalog.bashan.slug ∉ [Catalog.«tabor-mount».slug,Catalog.«hermon-mount».slug] ∧ Catalog.«tabor-mount» ≠ Catalog.«hermon-mount» := by
  decide

/-! Psa.71.8 Psa.79.12 | euphrates | Which shared river heading connects the extent of rule and the vine?
Both texts say the river without a proper name alongside the sea. Taking the directory identification in both gives one common limit. The inference depends on that reading of the unnamed river. -/
theorem river (rule vine : Catalog.Entry → Prop)
    (king : rule Catalog.euphrates)
    (branches : vine Catalog.euphrates) : ∃ p, rule p ∧ vine p := by
  exact ⟨_,king,branches⟩

/-! Psa.71.10 | tarshish sheba seba-h5434h | Are the two Saba-related headings interchangeable in the gift list?
Tharsis and the islands are followed by the kings described in English as Arabians and Saba. The two southern catalogue keys are distinct even though their spellings are close. -/
theorem gifts : [Catalog.tarshish.slug,Catalog.sheba.slug,Catalog.«seba-h5434h».slug].eraseDups.length = 3 := by
  decide

/-! Psa.113.3 Psa.113.5 | jordan | Which movement is repeated as a question?
The earlier line says the sea fled and the Jordan turned back. The question repeats those two movements in the same order. The river keeps the second position. -/
theorem movement (line : Nat → List String)
    (report : line 3 = ["sea",Catalog.jordan.slug])
    (question : line 5 = ["sea",Catalog.jordan.slug]) : line 3 = line 5 ∧ (line 5)[1]? = some Catalog.jordan.slug := by
  rw [report,question]; decide

/-! Sir.47.17 Sir.50.3 | solomon simon-son-of-onias | Are the distant islands and the overflowing wells part of the same portrait?
Solomon’s name reaches distant islands. The wells compared with the sea occur in the account of Simon. The two comparisons attach to different subjects. -/
theorem portraits (fame wells : Talmud.Person → Prop)
    (islands : fame Catalog.solomon)
    (water : wells Catalog.«simon-son-of-onias») : ∃ p q, fame p ∧ wells q ∧ p ≠ q := by
  exact ⟨_,_,islands,water,by decide⟩

/-! Ezk.48.1 Ezk.48.2 Ezk.48.3 Ezk.48.4 Ezk.48.5 Ezk.48.6 Ezk.48.7 Ezk.48.8 | tribe-dan tribe-asher tribe-naphtali tribe-manasseh tribe-ephraim tribe-reuben tribe-judah dan | Does the sanctuary occupy an eighth tribal strip?
The first seven portions run from Dan to Juda. Verse 8 sets apart the offering. The next tribal portion starts in verse 23. The first key denotes the tribe, distinct from the directory’s place called Dan. -/
theorem northernStrips :
    (EzekielCity.en.take 7).map Prod.fst =
      [Catalog.«tribe-dan», Catalog.«tribe-asher», Catalog.«tribe-naphtali»,
       Catalog.«tribe-manasseh», Catalog.«tribe-ephraim», Catalog.«tribe-reuben»,
       Catalog.«tribe-judah»].map (·.slug) ∧
    Catalog.dan ≠ Catalog.«tribe-dan» ∧
    (EzekielCity.en.take 8).map (·.2.1) = [1,2,3,4,5,6,7,23] := by
  decide

/-! Ezk.48.2 Ezk.48.3 Ezk.48.4 Ezk.48.5 Ezk.48.6 Ezk.48.7 Ezk.48.8 Ezk.48.27 Ezk.48.28 | asher naphtali manasseh ephraim reuben judah zebulun gad tribe-asher tribe-naphtali tribe-manasseh tribe-ephraim tribe-reuben tribe-judah tribe-zebulun tribe-gad | Can repeated border names be counted as additional recipients?
Each neighbouring strip repeats the previous name. Pair the ancestral names with the tribal keys in the northern sequence after Dan and in the final two strips. Each column has eight distinct entries. -/
theorem borderNames :
    let pairs := [(Catalog.asher, Catalog.«tribe-asher»), (Catalog.naphtali, Catalog.«tribe-naphtali»),
      (Catalog.manasseh, Catalog.«tribe-manasseh»), (Catalog.ephraim, Catalog.«tribe-ephraim»),
      (Catalog.reuben, Catalog.«tribe-reuben»), (Catalog.judah, Catalog.«tribe-judah»),
      (Catalog.zebulun, Catalog.«tribe-zebulun»), (Catalog.gad, Catalog.«tribe-gad»)]
    (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧
    pairs.map (·.2.slug) =
      (((EzekielCity.en.drop 1).take 6) ++ ((EzekielCity.en.drop 10).take 2)).map Prod.fst := by
  decide

/-! Ezk.48.1 Ezk.48.28 | hethlon hamath hazar-enan damascus tamar-h8559j meribah brook-of-egypt great-sea | Which end of the allotments carries the boundary at the great sea?
The northern description locates the approach to Emath near Damascus. The southern description runs from Thamar to the waters of contradiction and towards the great sea. The brook follows the directory’s identification of the watercourse. The two lists share no place key. -/
theorem endpoints :
    ∀ p ∈ [Catalog.hethlon, Catalog.hamath, Catalog.«hazar-enan», Catalog.damascus],
      p ∉ [Catalog.«tamar-h8559j», Catalog.meribah, Catalog.«brook-of-egypt», Catalog.«great-sea»] := by
  decide

end Bible.ShoreBoundaries
