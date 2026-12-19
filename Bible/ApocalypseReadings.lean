import Bible.Catalog

namespace Bible.ApocalypseReadings

/-! Rev.1.9 | patmos asia john-patmos | Where does John put himself when explaining his testimony?
The island has three distinct written forms in these five versions. The regional name Asia in the next instruction is a different directory entry. Only the island occurs as the place of testimony in this statement. -/
theorem island :
    let names := [("Patmos",Catalog.patmos),("Patmos",Catalog.patmos),("Patmos",Catalog.patmos),("Патмос",Catalog.patmos),("πατμω",Catalog.patmos)]
  (names.map Prod.fst).eraseDups.length = 3 ∧ (names.map Prod.snd).eraseDups = [Catalog.patmos] ∧ Catalog.asia ∉ names.map Prod.snd := by
  decide

/-! Rev.1.10 Rev.1.11 | asia alpha omega | Is the beginning of the speech always in the verse naming Asia?
The Russian voice begins to speak in verse 10. The destination is in 11 in all five editions. Greek also gives Alpha and Omega in this speech, but puts the opening in 11 along with the destination. -/
theorem voice :
    let first := [("Saying",11),("dicentis",11),("La qual diceva",11),("который говорил",10),("λεγουσης",11)]
  let second := [("in Asia",11),("in Asia",11),("in Asia",11),("в Асии",11),("εν ασια",11)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(11,11),(10,11)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 4 := by
  decide

/-! Rev.2.23 Rev.2.24 | thyatira | Where is the change of address in the message to Thyatira?
The English, Latin and Italian begin to address the hearers at the end of 23. Russian and Greek put the turn to the audience in 24, where all five name the city. -/
theorem address :
    let first := [("But to you I say",23),("Vobis autem dico",23),("Ed a voi io dico",23),("Вам же",24),("υμιν δε λεγω",24)]
  let second := [("Thyatira",24),("Thyatiræ",24),("Tiatira",24),("Фиатире",24),("θυατειροις",24)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(23,24),(24,24)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 2 := by
  decide

/-! Rev.2.27 Rev.2.28 |  | Which editions group the reference to the Father with the promise of the star?
In three editions both clauses are in 28. In Russian and Greek the Father is mentioned in 27 with the rule over the nations. The morning star stays in 28. -/
theorem gift :
    let first := [("received of my Father",28),("accepi a Patre meo",28),("ottenni dal Padre mio",28),("получил власть от Отца Моего",27),("ειληφα παρα του πατρος μου",27)]
  let second := [("morning star",28),("stellam matutinam",28),("la stella del mattino",28),("звезду утреннюю",28),("τον αστερα τον πρωινον",28)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(28,28),(27,28)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 3 := by
  decide

/-! Rev.4.6 Rev.15.2 |  | What accompanies the image of glass in the two visions of a sea?
Crystal is the comparison in the throne vision. The later scene adds fire. Pairing the extracts language by language shows the same change of description in every pair. The test compares imagery without requiring that the two scenes be simultaneous. -/
theorem glass :
    let throne := [("sea of glass like to crystal","crystal"),("mare vitreum simile crystallo","crystal"),("mare di vetro somigliante al cristallo","crystal"),("море стеклянное, подобное кристаллу","crystal"),("θαλασσα υαλινη ομοια κρυσταλλω","crystal")]
  let victory := [("sea of glass mingled with fire","fire"),("mare vitreum mistum igne","fire"),("mare di vetro misto di fuoco","fire"),("стеклянное море, смешанное с огнем","fire"),("θαλασσαν υαλινην μεμιγμενην πυρι","fire")]
  let images := (throne.map Prod.snd).zip (victory.map Prod.snd)
  images.length = 5 ∧ images.eraseDups = [("crystal","fire")] ∧ images.all (fun p => p.1 != p.2) := by
  decide

/-! Rev.5.8 | the-lamb | Which action precedes the prostration before the Lamb in this verse?
English, Latin and Italian describe opening the book here. The Russian and Greek verbs refer to taking it. This distinction matters when a reader looks for the act of opening within this one verse. -/
theorem book :
    let action := [("had opened the book",true),("aperuisset librum",true),("aperto che ebbe il libro",true),("взял книгу",false),("ελαβεν το βιβλιον",false)]
  (action.filter Prod.snd).length = 3 ∧ (action.filter (fun p => !p.2)).map Prod.fst = ["взял книгу","ελαβεν το βιβλιον"] := by
  decide

/-! Rev.6.8 | death | How many parts of the earth are specified in the grant of power to Death?
The English and Latin have a plural with the cardinal four. The other three give a single fourth part. Count the parts in these two readings before drawing a conclusion about the extent of the grant. -/
theorem parts :
    let portions := [("the four parts of the earth",4),("quatuor partes terræ",4),("la quarta parte della terra",1),("четвертою частью земли",1),("το τεταρτον της γης",1)]
  (portions.filter (fun p => p.2 == 4)).map Prod.fst = ["the four parts of the earth","quatuor partes terræ"] ∧ (portions.filter (fun p => p.2 == 1)).length = 3 := by
  decide

/-! Rev.7.4 Rev.7.5 Rev.7.6 Rev.7.7 Rev.7.8 | israel | Does the number heard agree with the twelve allotments that follow?
The Greek numeral before thousands gives 144. Reading the five forms in thousands makes it possible to check the total against twelve groups of twelve thousand in the following list. -/
theorem signed :
    let thousands := [("an hundred forty-four thousand",144),("centum quadraginta quatuor millia",144),("centoquaranta quattro mila",144),("сто сорок четыре тысячи",144),("ρμδ χιλιαδες",144)]
  let allotted := (List.replicate 12 12000).sum
  (thousands.map (fun p => p.2 * 1000)).eraseDups = [allotted] ∧ allotted = 144000 := by
  decide

/-! Rev.8.9 |  | What would the loss of a third mean for a fleet composed of three equal groups?
The phrases apply the fraction to the ships themselves. For any such fleet subtracting one group leaves twice its size. The text supplies no absolute count of ships. -/
theorem third (n : Nat) :
    let shares := [("the third part of the ships",3),("tertia pars navium",3),("la terza parte delle navi",3),("третья часть судов",3),("το τριτον των πλοιων",3)]
  ∀ p ∈ shares, p.2 * n - n = 2 * n := by
  simp
  omega

/-! Rev.8.11 | wormwood euphrates | Do the names of the star and the river refer to the same entry?
The five names of the star connect to Wormwood. The river named at the next trumpet is the Euphrates. The word for the star also describes the change in the water. -/
theorem bitter :
    let star := [("Wormwood",Catalog.wormwood),("Absinthium",Catalog.wormwood),("assenzio",Catalog.wormwood),("полынь",Catalog.wormwood),("αψινθος",Catalog.wormwood)]
  (star.map Prod.snd).eraseDups = [Catalog.wormwood] ∧ Catalog.euphrates ∉ star.map Prod.snd := by
  decide

/-! Rev.8.13 |  | Which messenger flies across the sky before the remaining three trumpets?
The first expression for the flying herald gives an eagle in English, Latin and Italian. Russian and Greek have an angel here. The angels still to blow their trumpets are mentioned separately at the end of the verse. -/
theorem eagle :
    let herald := [("one eagle",true),("unius aquilæ",true),("un'aquila",true),("одного Ангела",false),("ενος αγγελου",false)]
  (herald.filter Prod.snd).length = 3 ∧ (herald.filter (fun p => !p.2)).map Prod.fst = ["одного Ангела","ενος αγγελου"] := by
  decide

/-! Rev.9.10 Rev.9.11 | abaddon | Where does the clause about the ruler of the locusts begin?
English and Italian introduce the relation at the end of 10 and give the royal title in 11. Latin groups both in 11, as do Russian and Greek. This division differs from the one at Thyatira. -/
theorem king :
    let first := [("And they had over them",10),("et habebant super se",11),("e avevano sopra di loro",10),("над собою она имела",11),("εχουσιν εφ αυτων",11)]
  let second := [("A king",11),("regem",11),("Per re",11),("Царем",11),("βασιλεα",11)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(10,11),(11,11)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 3 := by
  decide

/-! Rev.9.11 | abaddon exterminans | Do the two names explicitly marked as Hebrew and Greek identify two kings?
The two forms differ in each edition. In each case both identify the angel over the locusts. A further Latin name is supplied as Exterminans in English and Latin and Sterminatore in Italian. The Russian and Greek end with the Greek name. -/
theorem abyss :
    let hebrew := [("Abaddon",Catalog.abaddon),("Abaddon",Catalog.abaddon),("Abaddon",Catalog.abaddon),("Аваддон",Catalog.abaddon),("αβαδδων",Catalog.abaddon)]
  let greek := [("Apollyon",Catalog.abaddon),("Apollyon",Catalog.abaddon),("Apollyon",Catalog.abaddon),("Аполлион",Catalog.abaddon),("απολλυων",Catalog.abaddon)]
  let pairs := hebrew.zip greek
  pairs.length = 5 ∧ pairs.all (fun p => p.1.1 != p.2.1 && p.1.2 == p.2.2) ∧ ((hebrew ++ greek).map Prod.snd).eraseDups = [Catalog.abaddon] := by
  decide

/-! Rev.9.14 Rev.16.12 | euphrates angels-euphrates kings-east | Does the river of the sixth trumpet have the same name as the river of the sixth vial?
The endings differ in Latin, Russian and Greek. In all five editions the place key is the same. The command at the river concerns four angels, while the drying of the water prepares a way for kings. -/
theorem river :
    let trumpet := [("Euphrates",Catalog.euphrates),("Euphrate",Catalog.euphrates),("Eufrate",Catalog.euphrates),("Евфрате",Catalog.euphrates),("ευφρατη",Catalog.euphrates)]
  let vial := [("Euphrates",Catalog.euphrates),("Euphraten",Catalog.euphrates),("Eufrate",Catalog.euphrates),("Евфрат",Catalog.euphrates),("ευφρατην",Catalog.euphrates)]
  let pairs := trumpet.zip vial
  (pairs.filter (fun p => p.1.1 != p.2.1)).length = 3 ∧ ((trumpet ++ vial).map Prod.snd).eraseDups = [Catalog.euphrates] := by
  decide

/-! Rev.10.2 | angel-sea-land | Which foot rests on the water and which on the land?
The five pairs have the right foot on the sea and the left on the earth. Position matters here. Reversing the order still names both domains but changes the posture. -/
theorem feet :
    let right := [("right foot upon the sea","sea"),("dextrum super mare","sea"),("piede destro sul mare","sea"),("правую ногу свою на море","sea"),("δεξιον επι την θαλασσαν","sea")]
  let left := [("left foot upon the earth","land"),("sinistrum autem super terram","land"),("il sinistro sulla terra","land"),("левую на землю","land"),("ευωνυμον επι την γην","land")]
  let positions := (right.map Prod.snd).zip (left.map Prod.snd)
  positions.eraseDups = [("sea","land")] ∧ ("land","sea") ∉ positions := by
  decide

/-! Rev.11.6 | two-witnesses | What two powers over water are given to the witnesses?
Closing heaven withholds rain. The second power changes the waters into blood. An index of what happens to the water must distinguish the two even though both powers belong to the same witnesses. -/
theorem witnesses :
    let rain := [("rain not","withhold"),("ne pluat","withhold"),("non piova","withhold"),("не шел дождь","withhold"),("μη βρεχη υετος","withhold")]
  let waters := [("turn them into blood","change"),("convertendi eas in sanguinem","change"),("cangiarle in sangue","change"),("превращать их в кровь","change"),("στρεφειν αυτα εις αιμα","change")]
  let acts := (rain ++ waters).map Prod.snd
  acts.eraseDups = ["withhold","change"] ∧ acts.count "withhold" = acts.count "change" := by
  decide

/-! Rev.12.15 Rev.12.16 | woman-sun satan | Does the fate of the water match the serpent's purpose?
The water is first compared to a river in pursuit of the woman. In the next verse the earth takes in that river. In each pair the first passage describes the threat and the second gives the intervention. -/
theorem flood :
    let threat := [("water as it were a river",15),("aquam tamquam flumen",15),("quasi un fiume d'acqua",15),("воду как реку",15),("υδωρ ως ποταμον",15)]
  let help := [("swallowed up the river",16),("absorbuit flumen",16),("assorbì la fiumana",16),("поглотила реку",16),("κατεπιεν τον ποταμον",16)]
  let events := threat.zip help
  events.length = 5 ∧ events.all (fun p => p.1.2 + 1 == p.2.2) ∧ (events.map (fun p => p.1.1 == p.2.1)).eraseDups = [false] := by
  decide

/-! Rev.12.18 Rev.13.1 | sea-beast | Which editions put the sand and the rising beast in one verse?
The sand closes chapter 12 in English, Latin and Italian. The Russian and Greek reader texts include the sand in the first verse of 13. The Greek also marks the two boundaries within the line. All five put the rising beast in 13.1. -/
theorem sand :
    let shore := [("sand of the sea",(12,18)),("arenam maris",(12,18)),("arena del mare",(12,18)),("на песке морском",(13,1)),("την αμμον της θαλασσης",(13,1))]
  let beast := [("a beast coming up out of the sea",(13,1)),("de mari bestiam ascendentem",(13,1)),("una bestia, che saliva dal mare",(13,1)),("выходящего из моря зверя",(13,1)),("εκ της θαλασσης θηριον",(13,1))]
  let pairs := shore.zip beast
  (pairs.filter (fun p => p.1.2 == p.2.2)).map (fun p => p.1.1) = ["на песке морском","την αμμον της θαλασσης"] ∧ (beast.map Prod.snd).eraseDups = [(13,1)] := by
  decide

/-! Rev.13.4 | satan sea-beast | Where is the Russian homage to the dragon in relation to the homage to the beast?
The first act follows the healing in verse 3 in Russian. The second begins verse 4. The other four editions keep the two acts in 4. A search for the dragon in this passage must therefore include Russian verse 3. -/
theorem homage :
    let first := [("adored the dragon",4),("adoraverunt draconem",4),("adorarono il dragone",4),("поклонились дракону",3),("προσεκυνησαν τον δρακοντα",4)]
  let second := [("adored the beast",4),("adoraverunt bestiam",4),("adorarono la bestia",4),("поклонились зверю",4),("προσεκυνησαν το θηριον",4)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(4,4),(3,4)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 4 := by
  decide

/-! Rev.14.1 | the-lamb | How many names does the description of the foreheads expressly give?
All five give the Father's name. English, Latin and Italian also specify the Lamb's own name here. Counting what is explicit avoids making a claim about the meaning of the mark beyond these words. -/
theorem inscription :
    let writing := [("his name, and the name of his Father",2),("nomen ejus, et nomen Patris ejus",2),("il nome di lui, e il nome del Padre di lui",2),("имя Отца Его",1),("το ονομα του πατρος αυτου",1)]
  (writing.filter (fun p => p.2 == 1)).map Prod.fst = ["имя Отца Его","το ονομα του πατρος αυτου"] ∧ (writing.filter (fun p => p.2 == 2)).length = 3 := by
  decide

/-! Rev.15.3 | moses the-lamb | Is the name in the title of the song the point of variation at the glass sea?
Moses is named in all five versions. In the address to the King the English, Latin and Italian refer to ages, and the Russian and Greek to saints. A title variation leaves the name of the servant unchanged. -/
theorem song :
    let song := [("canticle of Moses",Catalog.moses),("canticum Moysi",Catalog.moses),("cantico di Mosè",Catalog.moses),("песнь Моисея",Catalog.moses),("ωδην μωσεως",Catalog.moses)]
  let king := [("King of ages","ages"),("Rex sæculorum","ages"),("Re de' secoli","ages"),("Царь святых","saints"),("βασιλευς των αγιων","saints")]
  let readings := (song.map Prod.snd).zip (king.map Prod.snd)
  readings.eraseDups = [(Catalog.moses,"ages"),(Catalog.moses,"saints")] ∧ readings.count (Catalog.moses,"saints") = 2 := by
  decide

/-! Rev.16.16 | armagedon megiddo hebrew | How should a search for the name given in Hebrew find the place of assembly?
The three distinct written forms here can share one heading for the word Armagedon. A link from that heading to Megiddo in the place index keeps the spelling and the proposed geographic association separately searchable. -/
theorem gathered :
    let forms := [("Armagedon",Catalog.armagedon),("Armagedon",Catalog.armagedon),("Armagedon",Catalog.armagedon),("Армагеддон",Catalog.armagedon),("αρμαγεδδων",Catalog.armagedon)]
  (forms.map Prod.fst).eraseDups.length = 3 ∧ (forms.map Prod.snd).eraseDups = [Catalog.armagedon] ∧ Catalog.megiddo ∉ forms.map Prod.snd := by
  decide

/-! Rev.17.9 Rev.17.10 | woman-waters | Where do the seven kings first appear in the explanation of the heads?
All five put the seven mountains in 9. English, Latin and Italian immediately add the seven kings there. Russian and Greek put them with the account of those who have fallen in 10. -/
theorem mountains :
    let first := [("seven mountains",9),("septem montes",9),("sette monti",9),("семь гор",9),("ορη εισιν επτα",9)]
  let second := [("seven kings",9),("reges septem",9),("sette sono Re",9),("семь царей",10),("βασιλεις επτα",10)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(9,9),(9,10)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 3 := by
  decide

/-! Rev.18.2 Rev.18.3 | merchants-babylon kings-babylon | Does the Russian verse about the nations drinking the wine mention the merchants?
The nations close the Russian second verse. The merchants remain with the kings in verse 3. The other four editions have the nations and merchants together in 3. -/
theorem trade :
    let first := [("all nations have drunk",3),("biberunt omnes gentes",3),("bevvero tutte le genti",3),("напоила все народы",2),("πεπωκεν παντα τα εθνη",3)]
  let second := [("the merchants of the earth",3),("mercatores terræ",3),("mercadanti della terra",3),("купцы земные",3),("εμποροι της γης",3)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(3,3),(2,3)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 4 := by
  decide

/-! Rev.18.17 Rev.18.18 | mariners-babylon | What do the sailors see, and how does the previous line describe their voyage?
Pair the two lines within each edition. The lake goes with seeing the place of the burning in English, Latin and Italian. The versions mentioning ships here give the smoke of the fire in the next line. These are observations about the paired readings, without a causal claim. -/
theorem mariners :
    let voyage := [("sail into the lake","lake"),("in lacum navigat","lake"),("navigano pel lago","lake"),("плывущие на кораблях","ships"),("επι των πλοιων","ships")]
  let sight := [("the place of her burning","place"),("locum incendii ejus","place"),("il luogo del suo incendio","place"),("дым от пожара ее","smoke"),("τον καπνον της πυρωσεως αυτης","smoke")]
  let pairs := (voyage.map Prod.snd).zip (sight.map Prod.snd)
  pairs.eraseDups = [("lake","place"),("ships","smoke")] ∧ pairs.count ("lake","place") = 3 ∧ pairs.count ("ships","smoke") = 2 := by
  decide

/-! Rev.18.17 Rev.18.19 | mariners-babylon shipowners-babylon | Does being a sailor necessarily imply owning a ship in the lament?
The earlier list includes mariners. The lament recalls those enriched through having ships at sea. Each pair of extracts has two different role keys. An individual could fill both roles, but the first expression alone does not establish ownership. -/
theorem owners :
    let crew := [("mariners",Catalog.«mariners-babylon»),("nautæ",Catalog.«mariners-babylon»),("nocchieri",Catalog.«mariners-babylon»),("корабельщики",Catalog.«mariners-babylon»),("ναυται",Catalog.«mariners-babylon»)]
  let owners := [("had ships at sea",Catalog.«shipowners-babylon»),("habebant naves in mari",Catalog.«shipowners-babylon»),("avevano navi sul mare",Catalog.«shipowners-babylon»),("имеющие корабли на море",Catalog.«shipowners-babylon»),("εχοντες πλοια εν τη θαλασση",Catalog.«shipowners-babylon»)]
  let roles := (crew.map Prod.snd).zip (owners.map Prod.snd)
  roles.eraseDups = [(Catalog.«mariners-babylon»,Catalog.«shipowners-babylon»)] ∧ roles.all (fun p => p.1 != p.2) := by
  decide

/-! Rev.18.21 | angel-millstone babylon | What goes into the sea in the enacted comparison with Babylon?
Each edition describes the stone by likeness to a millstone, and each describes the angel casting it into the sea. The comparison with the city's fall comes in the speech after the action. -/
theorem stone :
    let object := [("as it were a great millstone","stone"),("quasi molarem magnum","stone"),("come una grossa macine","stone"),("подобный большому жернову","stone"),("ως μυλον μεγαν","stone")]
  let destination := [("cast it into the sea","sea"),("misit in mare","sea"),("la scagliò nel mare","sea"),("поверг в море","sea"),("εβαλεν εις την θαλασσαν","sea")]
  let actions := (object.map Prod.snd).zip (destination.map Prod.snd)
  actions.length = 5 ∧ actions.eraseDups = [("stone","sea")] ∧ ("city","sea") ∉ actions := by
  decide

/-! Rev.20.7 | satan gog magog | Is the release of Satan in the same verse as the naming of Gog and Magog?
Four editions give the release and the names in 7. The Greek verse stops at the release. The pair of names belongs with the nations in 8 there. -/
theorem release :
    let first := [("Satan shall be loosed",7),("solvetur Satanas",7),("sarà sciolto satana",7),("сатана будет освобожден",7),("λυθησεται ο σατανας",7)]
  let second := [("Gog, and Magog",7),("Gog, et Magog",7),("Gog, e Magog",7),("Гога и Магога",7),("γωγ και τον μαγωγ",8)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(7,7),(7,8)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 4 := by
  decide

/-! Rev.20.8 Rev.20.9 |  | Which editions put the surrounding of the camp and the descent of fire together?
The camp occurs with the fire in Greek verse 9. The other four editions separate the camp in 8 from the fire in 9. This is a different division from that of the scene of the pool. -/
theorem camp :
    let first := [("camp of the saints",8),("castra sanctorum",8),("alloggiamenti de' santi",8),("стан святых",8),("παρεμβολην των αγιων",9)]
  let second := [("fire from God out of heaven",9),("ignis a Deo de cælo",9),("dal cielo un fuoco",9),("огонь с неба от Бога",9),("πυρ απο του θεου εκ του ουρανου",9)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(8,9),(9,9)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 1 := by
  decide

/-! Rev.20.9 Rev.20.10 | satan false-prophet-rev | Is the pool of fire in the same verse as the false prophet?
In the English, Latin and Italian texts the pool comes at the end of 9 and the false prophet in 10. Russian and Greek keep the two together in 10. None moves the mention of the false prophet back to 9. -/
theorem pool :
    let first := [("pool of fire and brimstone",9),("stagnum ignis, et sulphuris",9),("stagno di fuoco, e di zolfo",9),("озеро огненное и серное",10),("λιμνην του πυρος και θειου",10)]
  let second := [("the false prophet",10),("pseudopropheta",10),("falso profeta",10),("лжепророк",10),("ψευδοπροφητης",10)]
  let addresses := (first.map Prod.snd).zip (second.map Prod.snd)
  addresses.eraseDups = [(9,10),(10,10)] ∧ (addresses.filter (fun p => p.1 == p.2)).length = 2 := by
  decide

/-! Rev.21.1 Rev.22.1 Rev.22.2 |  | Does the absence of the sea in the new creation remove the river as well?
The three expressions distinguish the sea that has gone, the river of life and the two sides of that river. In every edition the first is absent in the description and the second is present with two banks. -/
theorem waters :
    let sea := [("the sea is now no more",false),("mare jam non est",false),("il mare già più non è",false),("моря уже нет",false),("η θαλασσα ουκ εστιν ετι",false)]
  let river := [("a river of water of life",true),("fluvium aquæ vitæ",true),("un fiume di acqua viva",true),("реку воды жизни",true),("ποταμον υδατος ζωης",true)]
  let banks := [("on both sides of the river",2),("ex utraque parte fluminis",2),("da ambe le parti del fiume",2),("по ту и по другую сторону реки",2),("του ποταμου εντευθεν και εντευθεν",2)]
  let states := (sea.map Prod.snd).zip ((river.map Prod.snd).zip (banks.map Prod.snd))
  states.length = 5 ∧ states.eraseDups = [(false,true,2)] ∧ states.all (fun p => p.1 != p.2.1) := by
  decide

/-! Rev.21.2 | john-patmos jerusalem john-g2491h | Who sees the holy city descend?
The five first-person forms name John as the observer, with the new Jerusalem as the city. The Patmos account supplies the witness key. The identification of the writer with a particular apostle is a separate historical question. -/
theorem seer :
    let observer := [("I John",Catalog.«john-patmos»),("ego Joannes",Catalog.«john-patmos»),("io Giovanni",Catalog.«john-patmos»),("я, Иоанн",Catalog.«john-patmos»),("εγω ιωαννης",Catalog.«john-patmos»)]
  let city := [("the new Jerusalem",Catalog.jerusalem),("Jerusalem novam",Catalog.jerusalem),("la nuova Gerusalemme",Catalog.jerusalem),("Иерусалим, новый",Catalog.jerusalem),("ιερουσαλημ καινην",Catalog.jerusalem)]
  let readings := (observer.map Prod.snd).zip (city.map Prod.snd)
  readings.eraseDups = [(Catalog.«john-patmos»,Catalog.jerusalem)] ∧ (Catalog.«john-g2491h»,Catalog.jerusalem) ∉ readings := by
  decide

/-! Rev.22.14 |  | Which versions of the blessing refer to washing robes?
English, Latin and Italian have washing here. Russian and Greek specify doing the commandments. A search for washing can legitimately give different local results even with identical verse numbers. -/
theorem robes :
    let washing := [("wash their robes",true),("lavant stolas suas",true),("lavan le loro stole",true),("соблюдают заповеди Его",false),("ποιουντες τας εντολας αυτου",false)]
  (washing.filter Prod.snd).length = 3 ∧ (washing.filter (fun p => !p.2)).map Prod.fst = ["соблюдают заповеди Его","ποιουντες τας εντολας αυτου"] := by
  decide

/-! Rev.22.21 | jesus lord | Whose grace is invoked and for whom in the last verse?
Each edition names Jesus Christ and explicitly extends the blessing to all the addressees. The second phrase describes the scope of the blessing and supplies no additional personal name. -/
theorem blessing :
    let giver := [("our Lord Jesus Christ",Catalog.jesus),("Domini nostri Jesu Christi",Catalog.jesus),("Signor nostro Gesù Cristo",Catalog.jesus),("Господа нашего Иисуса Христа",Catalog.jesus),("κυριου ημων ιησου χριστου",Catalog.jesus)]
  let audience := [("with you all","all"),("cum omnibus vobis","all"),("con tutti voi","all"),("со всеми вами","all"),("μετα παντων υμων","all")]
  let scope := (giver.map Prod.snd).zip (audience.map Prod.snd)
  scope.length = 5 ∧ scope.eraseDups = [(Catalog.jesus,"all")] := by
  decide

end Bible.ApocalypseReadings
