import Bible.Catalog

namespace Bible.EzraReturn

-- The families of the people by name, as numbered in 2:3–35.
def laity : List (String × Nat) :=
  [("Pharos", 2172), ("Sephatia", 372), ("Area", 775), ("Phahath Moab", 2812), ("Elam", 1254), ("Zethua", 945),
   ("Zachai", 760), ("Bani", 642), ("Bebai", 623), ("Azgad", 1222), ("Adonicam", 666), ("Beguai", 2056),
   ("Adin", 454), ("Ather", 98), ("Besai", 323), ("Jora", 112), ("Hasum", 223), ("Gebbar", 95),
   ("Bethlehem", 123), ("Netupha", 56), ("Anathoth", 128), ("Azmaveth", 42), ("Cariathiarim", 743),
   ("Rama", 621), ("Machmas", 122), ("Bethel", 223), ("Nebo", 52), ("Megbis", 156), ("the other Elam", 1254),
   ("Harim", 320), ("Lod", 725), ("Jericho", 345), ("Senaa", 3630)]

-- Priests, Levites, singers, porters, Nathinites and the unproven families (2:36–60).
def clergy : List (String × Nat) :=
  [("Jadaia", 973), ("Emmer", 1052), ("Pheshur", 1247), ("Harim", 1017), ("Levites", 74), ("singers", 128),
   ("porters", 139), ("Nathinites and Solomon's servants", 392), ("Dalaia, Tobia, Necoda", 652)]

-- The vessels Cyrus restored (1:9–10).
def vessels : List (String × Nat) :=
  [("bowls of gold", 30), ("bowls of silver", 1000), ("knives", 29), ("cups of gold", 30),
   ("silver cups of a second sort", 410), ("other vessels", 1000)]

/-! Ezr.1.1 Ezr.1.2 Ezr.1.3 Ezr.1.4 | persia cyrus jeremiah israel jerusalem judah | Whose proclamation directs the return and where is the work to be done?
The narrative connects the word through Jeremias with the decree of Cyrus, king of Persia. The people of Israel are invited to build at Jerusalem in Juda, while others can help from where they live. -/
theorem goUp (king : Catalog.Entry → Talmud.Person)
    (charge : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (fulfils : Talmud.Person → Talmud.Person → Prop)
    (district : Catalog.Entry → Talmud.Person)
    (ruler : king Catalog.persia = Catalog.cyrus)
    (word : fulfils Catalog.cyrus Catalog.jeremiah)
    (house : charge Catalog.cyrus Catalog.israel Catalog.jerusalem)
    (land : district Catalog.jerusalem = Catalog.judah) :
    ∃ city, charge (king Catalog.persia) Catalog.israel city ∧ district city = Catalog.judah ∧ fulfils (king Catalog.persia) Catalog.jeremiah := by
  rw [ruler]
  exact ⟨_,house,land,word⟩

/-! Ezr.1.5 Ezr.1.6 Ezr.1.7 Ezr.1.8 | judah benjamin levi nebuchadnezzar jerusalem persia cyrus mithredath zerubbabel | Which two actions reverse the earlier removal of the vessels?
Juda, Benjamin and the Levites figure in the return. Cyrus entrusts the vessels taken from Jerusalem to Mithridates for a count to Sassabasar, indexed with Zorobabel in this directory. -/
theorem raised (king agent : Catalog.Entry → Talmud.Person)
    (removes : Talmud.Person → Catalog.Entry → Prop)
    (counts : Talmud.Person → Talmud.Person → Prop)
    (leaders : List Talmud.Person)
    (groups : leaders = [Catalog.judah,Catalog.benjamin,Catalog.levi])
    (seizure : removes Catalog.nebuchadnezzar Catalog.jerusalem)
    (persian : king Catalog.persia = Catalog.cyrus)
    (treasurer : agent Catalog.persia = Catalog.mithredath)
    (inventory : counts Catalog.mithredath Catalog.zerubbabel) :
    leaders.Nodup ∧ counts (agent Catalog.persia) Catalog.zerubbabel ∧ ∃ p, removes p Catalog.jerusalem ∧ p ≠ king Catalog.persia := by
  rw [groups,treasurer,persian]
  exact ⟨by decide,inventory,_,seizure,by decide⟩

/-! Ezr.1.9 Ezr.1.10 Ezr.1.11 | zerubbabel babylon jerusalem | Do the six groups of vessels account for the reported total?
The inventory associated with the return from Babylon to Jerusalem adds up to 2,499. It leaves a difference of 2,901 against 5,400. The arithmetic alone cannot identify the reason for the difference. -/
theorem vesselsCount (brings : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat → Prop)
    (account : brings Catalog.zerubbabel Catalog.babylon Catalog.jerusalem 5400) :
    let listed := (vessels.map Prod.snd).sum
    listed = 2499 ∧ listed < 5400 ∧ brings Catalog.zerubbabel Catalog.babylon Catalog.jerusalem (listed + 2901) := by
  exact ⟨by decide,by decide,account⟩

/-! Ezr.2.1 Ezr.2.2 | babylon nebuchadnezzar judah jerusalem israel zerubbabel joshua-h3091j nehemiah-h5166g seraiah-h8304l reelaiah mordecai-h4782g bilshan mispar bigvai-h0902g rehum baanah-h1196i | Which names open and close the list of eleven who returned?
The return from Babylon to Jerusalem and Juda follows the captivity under Nabuchodonosor. The first two names on Israel’s list are Zorobabel and Josue, and the last is Baana. -/
theorem leaders (king : Catalog.Entry → Talmud.Person)
    (destination : Talmud.Person → Catalog.Entry)
    (leaders : Talmud.Person → List Talmud.Person)
    (exile : king Catalog.babylon = Catalog.nebuchadnezzar)
    (city : destination Catalog.judah = Catalog.jerusalem)
    (names : leaders Catalog.israel = [Catalog.zerubbabel,Catalog.«joshua-h3091j»,Catalog.«nehemiah-h5166g»,Catalog.«seraiah-h8304l»,Catalog.reelaiah,
       Catalog.«mordecai-h4782g»,Catalog.bilshan,Catalog.mispar,Catalog.«bigvai-h0902g»,Catalog.rehum,Catalog.«baanah-h1196i»]) :
    (leaders Catalog.israel).length = 11 ∧ (leaders Catalog.israel).take 2 = [Catalog.zerubbabel,Catalog.«joshua-h3091j»] ∧
    (leaders Catalog.israel).getLast? = some Catalog.«baanah-h1196i» ∧ king Catalog.babylon ∉ leaders Catalog.israel ∧ destination Catalog.judah ≠ Catalog.babylon := by
  rw [names,exile,city]
  decide

/-! Ezr.2.3 Ezr.2.4 Ezr.2.5 Ezr.2.6 Ezr.2.7 Ezr.2.8 Ezr.2.9 Ezr.2.10 Ezr.2.11 Ezr.2.12 Ezr.2.13 Ezr.2.14 Ezr.2.15 Ezr.2.16 Ezr.2.17 Ezr.2.18 Ezr.2.19 Ezr.2.20 Ezr.2.21 Ezr.2.22 Ezr.2.23 Ezr.2.24 Ezr.2.25 Ezr.2.26 Ezr.2.27 Ezr.2.28 Ezr.2.29 Ezr.2.30 Ezr.2.31 Ezr.2.32 Ezr.2.33 Ezr.2.34 Ezr.2.35 | parosh shephatiah arah pahath-moab jeshua-h3442i joab-h3097i elam-h5867b zattu zaccai bani-h1137q bebai azgad adonikam bigvai adin ater hezekiah-h2396i bezai jorah hashum gibeon bethlehem netophah anathoth beth-azmaveth kiriath-jearim chephirah beeroth ramah geba michmash bethel ai nebo-h5015g magbish harim-h2766h lod hadid ono jericho senaah | Which entries account for the 33 family and town totals?
A group such as Cariathiarim, Cephira and Beroth has a single count. Both lines headed Elam have 1,254. The two largest counts are Senaa and Phahath Moab, only the former reaching three thousand. -/
theorem people (heads : List (List (Sum Talmud.Person Catalog.Entry)))
    (roll : heads = [
      [.inl Catalog.parosh],[.inl Catalog.shephatiah],[.inl Catalog.arah],[.inl Catalog.«pahath-moab»,.inl Catalog.«jeshua-h3442i»,.inl Catalog.«joab-h3097i»],
      [.inl Catalog.«elam-h5867b»],[.inl Catalog.zattu],[.inl Catalog.zaccai],[.inl Catalog.«bani-h1137q»],[.inl Catalog.bebai],[.inl Catalog.azgad],
      [.inl Catalog.adonikam],[.inl Catalog.bigvai],[.inl Catalog.adin],[.inl Catalog.ater,.inl Catalog.«hezekiah-h2396i»],[.inl Catalog.bezai],
      [.inl Catalog.jorah],[.inl Catalog.hashum],[.inr Catalog.gibeon],[.inr Catalog.bethlehem],[.inr Catalog.netophah],[.inr Catalog.anathoth],
      [.inr Catalog.«beth-azmaveth»],[.inr Catalog.«kiriath-jearim»,.inr Catalog.chephirah,.inr Catalog.beeroth],[.inr Catalog.ramah,.inr Catalog.geba],
      [.inr Catalog.michmash],[.inr Catalog.bethel,.inr Catalog.ai],[.inr Catalog.«nebo-h5015g»],[.inr Catalog.magbish],[.inl Catalog.«elam-h5867b»],
      [.inl Catalog.«harim-h2766h»],[.inr Catalog.lod,.inr Catalog.hadid,.inr Catalog.ono],[.inr Catalog.jericho],[.inl Catalog.senaah]]) :
    let rows := heads.zip (laity.map Prod.snd)
    heads.length = laity.length ∧ rows.length = 33 ∧ (rows.map Prod.snd).sum = 24144 ∧
    rows[22]? = some ([.inr Catalog.«kiriath-jearim»,.inr Catalog.chephirah,.inr Catalog.beeroth],743) ∧
    rows[4]? = rows[28]? ∧ rows[4]? = some ([.inl Catalog.«elam-h5867b»],1254) ∧
    (rows.filter fun r => r.2 ≥ 2800) = [([.inl Catalog.«pahath-moab»,.inl Catalog.«jeshua-h3442i»,.inl Catalog.«joab-h3097i»],2812),([.inl Catalog.senaah],3630)] := by
  rw [roll]
  decide

/-! Ezr.2.36 Ezr.2.37 Ezr.2.38 Ezr.2.39 | jedaiah-h3048h immer pashhur harim jeshua-h3442g | What is the subtotal for the four priestly families?
The first family is identified with the house of Josue. The four counts total 4,289. Pheshur has the largest of the four, with 1,247. -/
theorem priests (families : List Talmud.Person)
    (house : Talmud.Person → Talmud.Person)
    (group : families = [Catalog.«jedaiah-h3048h»,Catalog.immer,Catalog.pashhur,Catalog.harim])
    (first : house Catalog.«jedaiah-h3048h» = Catalog.«jeshua-h3442g») :
    let rows := families.zip (clergy.map Prod.snd)
    (rows.map Prod.snd).sum = 4289 ∧ (rows.filter fun r => 1100 ≤ r.2) = [(Catalog.pashhur,1247)] ∧
    (families.map house).head? = some Catalog.«jeshua-h3442g» := by
  rw [group]
  exact ⟨by decide,by decide,congrArg some first⟩

/-! Ezr.2.40 Ezr.2.41 Ezr.2.42 Ezr.2.43 Ezr.2.44 Ezr.2.45 Ezr.2.46 Ezr.2.47 Ezr.2.48 Ezr.2.49 Ezr.2.50 Ezr.2.51 Ezr.2.52 Ezr.2.53 Ezr.2.54 Ezr.2.55 Ezr.2.56 Ezr.2.57 Ezr.2.58 | levi jeshua kadmiel hodaviah asaph shallum-h7967m ater-h0333h talmon akkub hatita shobai nathinites-temple ziha hasupha tabbaoth keros siaha padon lebanah hagabah akkub-h6126i hagab shalmai hanan-h2605j giddel gahar reaiah rezin-h7526h nekoda gazzam uzza paseah besai asnah meunim nephushesim bakbuk hakupha harhur bazluth mehida harsha barkos sisera-h5516h temah neziah hatipha solomon sotai sophereth peruda jaalah darkon giddel-h1435h shephatiah-h8203m hattil pochereth-hazzebaim ami | Do the lengths of the family lists give the numbers of people?
There are six porter families, thirty-five headings for the Nathinites and ten for Solomon’s servants. The last two lists have one combined count of 392 people. It would be an error to count that number twice. -/
theorem fewLevites (levites : Talmud.Person → List Talmud.Person)
    (singers : Talmud.Person)
    (porters : List Talmud.Person)
    (families : Catalog.Entry → List (Sum Talmud.Person Catalog.Entry))
    (servants : Talmud.Person → List Talmud.Person)
    (lev : levites Catalog.levi = [Catalog.jeshua,Catalog.kadmiel,Catalog.hodaviah])
    (songs : singers = Catalog.asaph)
    (gates : porters = [Catalog.«shallum-h7967m»,Catalog.«ater-h0333h»,Catalog.talmon,Catalog.akkub,Catalog.hatita,Catalog.shobai])
    (roll : families Catalog.«nathinites-temple» = [
       .inl Catalog.ziha,.inl Catalog.hasupha,.inl Catalog.tabbaoth,.inl Catalog.keros,.inl Catalog.siaha,.inl Catalog.padon,
       .inl Catalog.lebanah,.inl Catalog.hagabah,.inl Catalog.«akkub-h6126i»,.inl Catalog.hagab,.inl Catalog.shalmai,.inl Catalog.«hanan-h2605j»,
       .inl Catalog.giddel,.inl Catalog.gahar,.inl Catalog.reaiah,.inl Catalog.«rezin-h7526h»,.inl Catalog.nekoda,.inl Catalog.gazzam,
       .inl Catalog.uzza,.inl Catalog.paseah,.inl Catalog.besai,.inl Catalog.asnah,.inr Catalog.meunim,.inr Catalog.nephushesim,
       .inl Catalog.bakbuk,.inl Catalog.hakupha,.inl Catalog.harhur,.inl Catalog.bazluth,.inl Catalog.mehida,.inl Catalog.harsha,
       .inl Catalog.barkos,.inl Catalog.«sisera-h5516h»,.inl Catalog.temah,.inl Catalog.neziah,.inl Catalog.hatipha])
    (royal : servants Catalog.solomon = [Catalog.sotai,Catalog.sophereth,Catalog.peruda,Catalog.jaalah,Catalog.darkon,Catalog.«giddel-h1435h»,
       Catalog.«shephatiah-h8203m»,Catalog.hattil,Catalog.«pochereth-hazzebaim»,Catalog.ami]) :
    singers ∉ levites Catalog.levi ∧ porters.length = 6 ∧ (families Catalog.«nathinites-temple»).length = 35 ∧
    (servants Catalog.solomon).length = 10 ∧ ((clergy.drop 4).take 4).map Prod.snd = [74,128,139,392] ∧
    (((clergy.drop 4).take 4).map Prod.snd).sum = 733 := by
  rw [songs,lev,gates,roll,royal]
  decide

/-! Ezr.2.59 Ezr.2.60 Ezr.2.61 Ezr.2.62 Ezr.2.63 | tel-melah tel-harsha cherub addan immer-h0564i israel delaiah tobiah-h2900h nekoda-h5353h habaiah hakkoz barzillai-h1271i barzillai gileadites | Which two enquiries into ancestry are separate?
Five localities and three families come first. In the following priestly enquiry the name Berzellai is shared with the Galaadite by marriage. The name alone cannot supply the missing record of priesthood. -/
theorem noRecord (places : List Catalog.Entry)
    (families : Talmud.Person → List Talmud.Person)
    (priests : List Talmud.Person)
    (namedFor : Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (origins : places = [Catalog.«tel-melah»,Catalog.«tel-harsha»,Catalog.cherub,Catalog.addan,Catalog.«immer-h0564i»])
    (claims : families Catalog.israel = [Catalog.delaiah,Catalog.«tobiah-h2900h»,Catalog.«nekoda-h5353h»])
    (roll : priests = [Catalog.habaiah,Catalog.hakkoz,Catalog.«barzillai-h1271i»])
    (name : namedFor Catalog.«barzillai-h1271i» = Catalog.barzillai)
    (peopleOf : people Catalog.barzillai = Catalog.gileadites)
    (record accepted : Talmud.Person → Prop)
    (rule : ∀ p ∈ priests, accepted p → record p)
    (missing : ∀ p ∈ priests, ¬ record p) :
    places.length = 5 ∧ (families Catalog.israel).length = 3 ∧ people (namedFor Catalog.«barzillai-h1271i») = Catalog.gileadites ∧
    namedFor Catalog.«barzillai-h1271i» ∉ priests ∧ ¬ accepted Catalog.«barzillai-h1271i» := by
  have member : Catalog.«barzillai-h1271i» ∈ priests := by rw [roll]; decide
  have denied : ¬ accepted Catalog.«barzillai-h1271i» := fun a => missing _ member (rule _ member a)
  rw [origins,claims,name,peopleOf,roll]
  exact ⟨rfl,rfl,rfl,by decide,denied⟩

/-! Ezr.2.64 Ezr.2.65 Ezr.2.66 Ezr.2.67 |  | Do the numbered entries account for the assembly?
The listed subtotals fall short of 42,360 by 12,542. Adding the separately mentioned 7,337 servants to the subtotal still leaves a difference. The comparison does not assume they belonged in that subtotal. -/
theorem total :
    (laity.map Prod.snd).sum + (clergy.map Prod.snd).sum = 29818 ∧
    42360 - 29818 = 12542 ∧ 29818 + 7337 < 42360 ∧ 736 + 245 + 435 + 6720 = 8136 := by
  decide

/-! Ezr.2.68 Ezr.2.69 Ezr.2.70 | jerusalem israel levi nathinites-temple | How should the three kinds of gifts at Jerusalem be counted?
The gold is in solids, the silver in pounds and the priestly garments in pieces. Each category has its own total. A value in one unit requires an explicit conversion for silver and clothing. -/
theorem freewill (gifts : Catalog.Entry → Nat × Nat × Nat)
    (donations : gifts Catalog.jerusalem = (61000,5000,100))
    (settled : Sum Talmud.Person Catalog.Entry → Prop)
    (groups : settled (.inl Catalog.israel) ∧ settled (.inl Catalog.levi) ∧ settled (.inr Catalog.«nathinites-temple»))
    (pound garment : Nat)
    (positive : 0 < pound) :
    let (gold,silver,clothes) := gifts Catalog.jerusalem
    settled (.inl Catalog.levi) ∧ settled (.inr Catalog.«nathinites-temple») ∧ 61000 < gold + silver * pound + clothes * garment := by
  rw [donations]
  exact ⟨groups.2.1,groups.2.2,by omega⟩

/-! Ezr.3.1 Ezr.3.2 Ezr.3.3 Ezr.3.4 Ezr.3.5 Ezr.3.6 | joshua-h3091j jehozadak zerubbabel shealtiel israel jerusalem moses | Does offering a sacrifice require an already completed foundation in this account?
Israel assembles at Jerusalem. Josue and Zorobabel build the altar under the prescription of Moses. The first offering precedes the foundation and therefore rules out a requirement for the foundation first. -/
theorem altarFirst (father : Talmud.Person → Talmud.Person)
    (built : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (gathered : Talmud.Person → Catalog.Entry → Prop)
    (priest : father Catalog.«joshua-h3091j» = Catalog.jehozadak)
    (governor : father Catalog.zerubbabel = Catalog.shealtiel)
    (assembly : gathered Catalog.israel Catalog.jerusalem)
    (law : ∀ p ∈ [Catalog.«joshua-h3091j»,Catalog.zerubbabel], built p Catalog.moses Catalog.jerusalem)
    (offering foundation : Nat)
    (order : offering < foundation) :
    gathered Catalog.israel Catalog.jerusalem ∧ father Catalog.«joshua-h3091j» ≠ father Catalog.zerubbabel ∧
    built Catalog.zerubbabel Catalog.moses Catalog.jerusalem ∧ ¬ foundation ≤ offering := by
  rw [priest,governor]
  exact ⟨assembly,by decide,law _ (by decide),by omega⟩

/-! Ezr.3.7 Ezr.3.8 Ezr.3.9 | persia cyrus sidon tyre lebanon joppa jerusalem zerubbabel shealtiel joshua-h3091j jehozadak levi jeshua kadmiel hodaviah henadad | Where was the cedar to go by sea, and who could direct work in Jerusalem?
Cyrus authorises the cedar shipment by the Sidonians and Tyrians from Lebanon to Joppe. The two leaders and the Levite families at the building site belong to a separate list. The age threshold of twenty applies to the Levite overseers. -/
theorem twenty (king : Catalog.Entry → Talmud.Person)
    (ship : Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (decree : king Catalog.persia = Catalog.cyrus)
    (cedar : ∀ p ∈ [Catalog.sidon,Catalog.tyre], ship Catalog.cyrus p Catalog.lebanon Catalog.joppa)
    (heads : Catalog.Entry → List (Talmud.Person × Talmud.Person))
    (builders : heads Catalog.jerusalem = [(Catalog.zerubbabel,Catalog.shealtiel),(Catalog.«joshua-h3091j»,Catalog.jehozadak)])
    (families : Talmud.Person → List Talmud.Person)
    (workers : families Catalog.levi = [Catalog.jeshua,Catalog.kadmiel,Catalog.hodaviah,Catalog.henadad])
    (appointed : Nat → Prop)
    (age : ∀ n, appointed n ↔ 20 ≤ n) :
    ship (king Catalog.persia) Catalog.sidon Catalog.lebanon Catalog.joppa ∧ ship (king Catalog.persia) Catalog.tyre Catalog.lebanon Catalog.joppa ∧
    Catalog.«joshua-h3091j» ∈ (heads Catalog.jerusalem).map Prod.fst ∧ Catalog.«joshua-h3091j» ∉ families Catalog.levi ∧ ¬ appointed 19 ∧ appointed 20 := by
  rw [decree,builders,workers,age,age]
  exact ⟨cedar _ (by decide),cedar _ (by decide),by decide,by decide,by decide,by decide⟩

/-! Ezr.3.10 Ezr.3.11 Ezr.3.12 Ezr.3.13 | israel david asaph levi | Can the distant listener recover the response from its sound alone?
The Levites of Asaph’s line praise according to the order of David. The distant listener hears a common sound for joy and weeping. No function of that sound alone distinguishes the two responses. -/
theorem indistinct (king : Talmud.Person → Talmud.Person)
    (line : Talmud.Person → Talmud.Person)
    (israelKing : king Catalog.israel = Catalog.david)
    (musicians : line Catalog.asaph = Catalog.levi)
    (Sound : Type)
    (heard : Bool → Sound)
    (mixed : heard true = heard false) :
    line Catalog.asaph ≠ king Catalog.israel ∧ ¬ ∃ recover : Sound → Bool, ∀ joy, recover (heard joy) = joy := by
  rw [musicians,israelKing]
  refine ⟨by decide,?_⟩
  rintro ⟨recover,h⟩
  have eq := h true
  rw [mixed,h] at eq
  contradiction

/-! Ezr.4.1 Ezr.4.2 Ezr.4.3 Ezr.4.4 Ezr.4.5 | assyria esarhaddon persia cyrus israel zerubbabel joshua-h3091j judah benjamin darius | Do the newcomers’ claim and the leaders’ refusal contradict one another?
Opponents of Juda and Benjamin appeal to worship since the time of Asor Haddan of Assyria. Israel’s leaders invoke Cyrus of Persia. A claim of shared worship and rejection of joint building can hold together. The interference continues toward Darius’s reign. -/
theorem refused (king : Catalog.Entry → Talmud.Person)
    (leaders : Talmud.Person → List Talmud.Person)
    (opposes : Talmud.Person → Prop)
    (claimsSince : Talmud.Person → Prop)
    (accepts : Talmud.Person → Prop)
    (assyria : king Catalog.assyria = Catalog.esarhaddon)
    (persia : king Catalog.persia = Catalog.cyrus)
    (heads : leaders Catalog.israel = [Catalog.zerubbabel,Catalog.«joshua-h3091j»])
    (parties : opposes Catalog.judah ∧ opposes Catalog.benjamin)
    (appeal : claimsSince Catalog.esarhaddon)
    (answer : ∀ p ∈ leaders Catalog.israel, ¬ accepts p)
    (later : king Catalog.persia ≠ Catalog.darius) :
    claimsSince (king Catalog.assyria) ∧ (opposes Catalog.judah ∧ opposes Catalog.benjamin) ∧ ¬ accepts Catalog.zerubbabel ∧ Catalog.cyrus ≠ Catalog.darius := by
  rw [assyria]
  rw [persia] at later
  exact ⟨appeal,parties,answer _ (by rw [heads]; decide),later⟩

/-! Ezr.4.6 Ezr.4.7 Ezr.4.8 Ezr.4.9 Ezr.4.10 Ezr.4.11 Ezr.4.12 Ezr.4.13 Ezr.4.14 Ezr.4.15 Ezr.4.16 | ahasuerus judah persia artaxerxes aramaic bishlam mithredath-h4990h tabeel rehum-h7348b shimshai dinaite apharsachite erech babylon susa dehavite elam osnappar samaria euphrates jerusalem | What must hold for the letter’s forecast of lost revenue to apply?
An earlier accusation concerns Juda under Assuerus. The later Syriac letter names its writers and the communities on the Samaria side of the river. Its forecast to Artaxerxes depends on both rebuilding Jerusalem and repairing its walls. -/
theorem allegation (accused : Talmud.Person → Talmud.Person → Prop)
    (king : Catalog.Entry → Talmud.Person)
    (language : Talmud.Person → Catalog.Entry)
    (writers : List Talmud.Person)
    (copy : List Talmud.Person)
    (regions : List Catalog.Entry)
    (settled : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (early : accused Catalog.ahasuerus Catalog.judah)
    (ruler : king Catalog.persia = Catalog.artaxerxes)
    (syriac : language Catalog.artaxerxes = Catalog.aramaic)
    (names : writers = [Catalog.bishlam,Catalog.«mithredath-h4990h»,Catalog.tabeel])
    (officials : copy = [Catalog.«rehum-h7348b»,Catalog.shimshai])
    (signatories : List Catalog.Entry)
    (witnesses : signatories = [Catalog.dinaite,Catalog.apharsachite])
    (locations : regions = [Catalog.erech,Catalog.babylon,Catalog.susa,Catalog.dehavite,Catalog.elam])
    (settlers : settled Catalog.osnappar Catalog.samaria Catalog.euphrates)
    (built walls : Catalog.Entry → Prop)
    (paid : Talmud.Person → Prop)
    (claim : built Catalog.jerusalem → walls Catalog.jerusalem → ¬ paid Catalog.artaxerxes) :
    accused Catalog.ahasuerus Catalog.judah ∧ language (king Catalog.persia) = Catalog.aramaic ∧ (writers ++ copy).Nodup ∧
    regions.length = 5 ∧ signatories.length = 2 ∧ settled Catalog.osnappar Catalog.samaria Catalog.euphrates ∧
    (paid (king Catalog.persia) → ¬ (built Catalog.jerusalem ∧ walls Catalog.jerusalem)) := by
  rw [ruler,names,officials,locations,witnesses]
  exact ⟨early,syriac,by decide,rfl,rfl,settlers,fun h both => claim both.1 both.2 h⟩

/-! Ezr.4.17 Ezr.4.18 Ezr.4.19 Ezr.4.20 Ezr.4.21 Ezr.4.22 Ezr.4.23 Ezr.4.24 | artaxerxes rehum-h7348b shimshai samaria euphrates judah jerusalem persia darius | Do the king who issues the order and the king who dates the interruption have the same role?
Artaxerxes replies to Reum and Samsai and their associates in Samaria beyond the river. The work in Jerusalem is halted. The end of the pause is dated to year two of Darius of Persia. -/
theorem ceased (addresses : Talmud.Person → List Talmud.Person)
    (district : Catalog.Entry → Catalog.Entry)
    (halt : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (untilYear : Catalog.Entry → Talmud.Person × Nat)
    (names : addresses Catalog.artaxerxes = [Catalog.«rehum-h7348b»,Catalog.shimshai])
    (place : district Catalog.samaria = Catalog.euphrates)
    (edict : halt Catalog.artaxerxes Catalog.judah Catalog.jerusalem)
    (resumption : untilYear Catalog.persia = (Catalog.darius,2)) :
    Catalog.shimshai ∈ addresses Catalog.artaxerxes ∧ district Catalog.samaria = Catalog.euphrates ∧
    halt Catalog.artaxerxes Catalog.judah Catalog.jerusalem ∧ (untilYear Catalog.persia).1 ≠ Catalog.artaxerxes ∧ (untilYear Catalog.persia).2 > 1 := by
  rw [names,resumption]
  exact ⟨by decide,place,edict,by decide,by decide⟩

/-! Ezr.5.1 Ezr.5.2 Ezr.5.3 Ezr.5.4 Ezr.5.5 | israel judah judea haggai zechariah-h2148v iddo jerusalem zerubbabel joshua-h3091j shealtiel jehozadak euphrates tattenai shethar-bozenai darius | Who restarts construction and who asks about authority?
The two prophets encourage the builders in Judea. Zorobabel and Josue take up the work in Jerusalem. The two officials beyond the river refer the question to Darius. The enquiry proceeds without a halt to construction. -/
theorem prophets (father : Talmud.Person → Talmud.Person)
    (prophets : Talmud.Person → Talmud.Person → Catalog.Entry → List Talmud.Person)
    (builders : Catalog.Entry → List Talmud.Person)
    (officials : Catalog.Entry → List Talmud.Person)
    (refer : Talmud.Person → Talmud.Person → Prop)
    (address : prophets Catalog.israel Catalog.judah Catalog.judea = [Catalog.haggai,Catalog.«zechariah-h2148v»])
    (line : father Catalog.«zechariah-h2148v» = Catalog.iddo)
    (work : builders Catalog.jerusalem = [Catalog.zerubbabel,Catalog.«joshua-h3091j»])
    (first : father Catalog.zerubbabel = Catalog.shealtiel)
    (second : father Catalog.«joshua-h3091j» = Catalog.jehozadak)
    (desk : officials Catalog.euphrates = [Catalog.tattenai,Catalog.«shethar-bozenai»])
    (question : ∀ p ∈ officials Catalog.euphrates, refer p Catalog.darius) :
    Catalog.iddo ∈ (prophets Catalog.israel Catalog.judah Catalog.judea).map father ∧ (builders Catalog.jerusalem).map father = [Catalog.shealtiel,Catalog.jehozadak] ∧
    refer Catalog.tattenai Catalog.darius ∧ Catalog.tattenai ∉ builders Catalog.jerusalem := by
  have sent := question Catalog.tattenai (by rw [desk]; decide)
  rw [address,work]
  simp only [List.map_cons,List.map_nil,first,second,line]
  exact ⟨List.mem_cons_of_mem _ (by simp),trivial,sent,by decide⟩

/-! Ezr.5.6 Ezr.5.7 Ezr.5.8 Ezr.5.9 Ezr.5.10 | tattenai shethar-bozenai euphrates judea darius apharsachite | Is the province visited the same entry as the river used to identify the senders?
Thathanai and Stharbuzanai write with their counsellors from beyond the river. The report to Darius concerns a visit to the building work in Judea. The river and the province serve different purposes in the account. -/
theorem report (fromRiver : Talmud.Person → Catalog.Entry)
    (visited : Talmud.Person → Catalog.Entry)
    (writes : Talmud.Person → Talmud.Person → Prop)
    (council : Talmud.Person → Catalog.Entry)
    (sender : ∀ p ∈ [Catalog.tattenai,Catalog.«shethar-bozenai»], fromRiver p = Catalog.euphrates ∧ visited p = Catalog.judea ∧ writes p Catalog.darius)
    (group : council Catalog.tattenai = Catalog.apharsachite) :
    ∃ p, writes p Catalog.darius ∧ council p = Catalog.apharsachite ∧ fromRiver p ≠ visited p := by
  obtain ⟨a,b,c⟩ := sender Catalog.tattenai (by decide)
  exact ⟨_,c,group,by rw [a,b]; decide⟩

/-! Ezr.5.11 Ezr.5.12 Ezr.5.13 Ezr.5.14 Ezr.5.15 Ezr.5.16 Ezr.5.17 | nebuchadnezzar chaldea jerusalem babylon cyrus zerubbabel israel | How does the decree reverse the route of the vessels?
The elders describe removal by the Chaldean king from Jerusalem to Babylon. Under Cyrus the governor receives the charge to return the vessels to Jerusalem. The endpoints swap roles. -/
theorem answer (origin : Talmud.Person → Catalog.Entry)
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (appoints : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (land : origin Catalog.nebuchadnezzar = Catalog.chaldea)
    (outward : route Catalog.nebuchadnezzar = (Catalog.jerusalem,Catalog.babylon))
    (decree : appoints Catalog.cyrus Catalog.zerubbabel Catalog.israel)
    (back : route Catalog.zerubbabel = (Catalog.babylon,Catalog.jerusalem)) :
    ∃ p q, origin p = Catalog.chaldea ∧ appoints Catalog.cyrus q Catalog.israel ∧ route q = (route p).swap ∧ route q ≠ route p := by
  refine ⟨_,_,land,decree,?_⟩
  rw [outward,back]
  decide

/-! Ezr.6.1 Ezr.6.2 Ezr.6.3 Ezr.6.4 Ezr.6.5 | darius babylon cyrus ecbatana media nebuchadnezzar jerusalem | Where does the search start and where is the record found?
Darius orders a search of the Babylonian archive. The record from Cyrus is found at Ecbatana in Media. The Jerusalem decree gives equal height and breadth and reverses the removal of vessels by Nabuchodonosor. -/
theorem ecbatana (search found : Talmud.Person → Catalog.Entry)
    (province : Catalog.Entry → Catalog.Entry)
    (removed : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (height breadth : Catalog.Entry → Nat)
    (start : search Catalog.darius = Catalog.babylon)
    (record : found Catalog.cyrus = Catalog.ecbatana)
    (land : province Catalog.ecbatana = Catalog.media)
    (vessels : removed Catalog.nebuchadnezzar Catalog.jerusalem Catalog.babylon)
    (high : height Catalog.jerusalem = 60)
    (wide : breadth Catalog.jerusalem = 60) :
    search Catalog.darius ≠ found Catalog.cyrus ∧ province (found Catalog.cyrus) = Catalog.media ∧
    removed Catalog.nebuchadnezzar Catalog.jerusalem (search Catalog.darius) ∧ height Catalog.jerusalem = breadth Catalog.jerusalem := by
  rw [start,record]
  exact ⟨by decide,land,vessels,high.trans wide.symm⟩

/-! Ezr.6.6 Ezr.6.7 Ezr.6.8 Ezr.6.9 Ezr.6.10 Ezr.6.11 Ezr.6.12 | tattenai shethar-bozenai darius euphrates apharsachite judah jerusalem | Does the order to stand back remove the obligation to finance the work?
Darius directs Thathanai, Stharbuzanai and the counsellors beyond the river to keep clear of the builders of Juda. The same order charges the cost of the Jerusalem work to the tribute from that district. -/
theorem darius (commands : Talmud.Person → Talmud.Person → Prop)
    (council : Catalog.Entry → Catalog.Entry)
    (withdraw : Talmud.Person → Talmud.Person → Prop)
    (fund : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (officials : ∀ p ∈ [Catalog.tattenai,Catalog.«shethar-bozenai»], commands Catalog.darius p)
    (district : council Catalog.euphrates = Catalog.apharsachite)
    (terms : ∀ p, commands Catalog.darius p → withdraw p Catalog.judah ∧ fund p Catalog.euphrates Catalog.jerusalem) :
    council Catalog.euphrates = Catalog.apharsachite ∧ ¬ ∀ p, withdraw p Catalog.judah → ¬ fund p Catalog.euphrates Catalog.jerusalem := by
  obtain ⟨w,f⟩ := terms Catalog.tattenai (officials _ (by decide))
  exact ⟨district,fun h => h _ w f⟩

/-! Ezr.6.13 Ezr.6.14 Ezr.6.15 | persia cyrus darius artaxerxes euphrates tattenai shethar-bozenai israel judah haggai zechariah-h2148v iddo adar | Which named king dates the completion of the house?
The account names three Persian kings in connection with the work. The dedication date is a separate matter. Completion is placed on the third day of Adar in the sixth year of the middle king, Darius. -/
theorem finished (kings : Catalog.Entry → List Talmud.Person)
    (date : Talmud.Person → Nat × Catalog.Entry × Nat)
    (obey : Catalog.Entry → Talmud.Person → List Talmud.Person)
    (prophets : Talmud.Person → Talmud.Person → List Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (court : kings Catalog.persia = [Catalog.cyrus,Catalog.darius,Catalog.artaxerxes])
    (governors : obey Catalog.euphrates Catalog.darius = [Catalog.tattenai,Catalog.«shethar-bozenai»])
    (word : prophets Catalog.israel Catalog.judah = [Catalog.haggai,Catalog.«zechariah-h2148v»])
    (ancestry : father Catalog.«zechariah-h2148v» = Catalog.iddo)
    (endDate : date Catalog.darius = (6,Catalog.adar,3)) :
    ∃ p, (kings Catalog.persia)[1]? = some p ∧ date p = (6,Catalog.adar,3) ∧ Catalog.tattenai ∈ obey Catalog.euphrates p ∧
    ∃ q ∈ prophets Catalog.israel Catalog.judah, father q = Catalog.iddo := by
  rw [court,word]
  exact ⟨_,rfl,endDate,by rw [governors]; decide,_,by decide,ancestry⟩

/-! Ezr.6.16 Ezr.6.17 Ezr.6.18 | israel moses jerusalem levi | Do the twelve goats belong in the subtotal of calves, rams and lambs?
The three classes total 700. The sin offering adds twelve goats for the tribes of Israel. The passage then assigns priestly divisions and Levite courses at Jerusalem according to Moses. -/
theorem dedication (tribes : Talmud.Person → Nat)
    (goats : Nat)
    (law : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (twelve : tribes Catalog.israel = 12)
    (offering : goats = tribes Catalog.israel)
    (service : law Catalog.moses Catalog.jerusalem Catalog.levi) :
    100 + 200 + 400 = 700 ∧ 700 + goats = 712 ∧ 700 < 700 + goats ∧ law Catalog.moses Catalog.jerusalem Catalog.levi := by
  exact ⟨rfl,by omega,by omega,service⟩

/-! Ezr.6.19 Ezr.6.20 Ezr.6.21 Ezr.6.22 | passover levi gentile israel assyria | Which dates distinguish the paschal observance from the week of unleavened bread?
Israel keeps the phase on the fourteenth. Taking the next day as the first of the seven days puts the last on the twenty-first. The account also records purification of the Levites and participation of those separated from the nations. -/
theorem phase (date : Catalog.Entry → Nat)
    (purified : Talmud.Person → Prop)
    (joins : Catalog.Entry → Talmud.Person → Prop)
    (aid : Catalog.Entry → Talmud.Person → Prop)
    (day : date Catalog.passover = 14)
    (clean : purified Catalog.levi)
    (meal : joins Catalog.gentile Catalog.israel)
    (king : aid Catalog.assyria Catalog.israel)
    (first last : Nat)
    (begins : first = date Catalog.passover + 1)
    (week : last + 1 = first + 7) :
    last = 21 ∧ purified Catalog.levi ∧ ∃ p, joins Catalog.gentile p ∧ aid Catalog.assyria p := by
  exact ⟨by omega,clean,_,meal,king⟩

end Bible.EzraReturn
