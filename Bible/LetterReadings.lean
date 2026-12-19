import Bible.Catalog

namespace Bible.LetterReadings

/-! Gal.2.19 | jesus | Which verse contains the clause about being crucified with Christ?
The English, Latin, Italian and Russian editions end verse 19 with the cross. The Greek reading places the clause in verse 20. The statement counts the two placements at this one boundary. -/
theorem cross :
    let cross := [("with Christ I am nailed to the cross",19),("Christo confixus sum cruci",19),("con Cristo sono sconfitto in croce",19),("Я сораспялся Христу",19),("χριστω συνεσταυρωμαι",20)]
  (cross.map Prod.snd).count 19 = 4 ∧ (cross.map Prod.snd).count 20 = 1 := by
  decide

/-! Gal.4.31 | jesus | Which chapter contains the statement that Christ has made us free?
The clause is at the end of chapter four in the first three editions. It opens chapter five in Russian and Greek. Recording both chapter and verse keeps the invitation to stand firm in view when the reader switches languages. -/
theorem liberty :
    let freedom := [("Christ has made us free",(4,31)),("Christus nos liberavit",(4,31)),("Cristo ci ha affrancati",(4,31)),("которую даровал нам Христос",(5,1)),("χριστος ημας ηλευθερωσεν",(5,1))]
  (freedom.map Prod.snd).eraseDups = [(4,31),(5,1)] ∧ (freedom.map Prod.snd).count (5,1) = 2 := by
  decide

/-! Gal.2.3 | gentile greeks-nt titus javan | How is Titus described in the account of circumcision?
English, Latin and Italian use Gentile. Russian and Greek describe him as Greek. These are group terms applied to the one companion. The earlier patriarch Javan has no role in the attribution. -/
theorem titus :
    let terms := [("being a Gentile",Catalog.gentile),("cum esset gentilis",Catalog.gentile),("essendo gentile",Catalog.gentile),("хотя и Еллина",Catalog.«greeks-nt»),("ελλην ων",Catalog.«greeks-nt»)]
  (terms.map Prod.snd).count Catalog.gentile = 3 ∧ (terms.map Prod.snd).count Catalog.«greeks-nt» = 2 ∧ Catalog.titus ≠ Catalog.javan := by
  decide

/-! Gal.3.28 Col.3.11 | greeks-nt gentile judah | Do the two letters use the same term alongside Jew in every edition?
Galatians places Jew first. Colossians places the other term first. The Italian and Greek editions use Greek in both passages. English and Latin change from Greek to Gentile, while Russian changes from Gentile to Greek. The paired classification records each choice. -/
theorem pairs :
    let galatia := [("Jew nor Greek",Catalog.«greeks-nt»),("Judæus, neque Græcus",Catalog.«greeks-nt»),("Giudeo, né Greco",Catalog.«greeks-nt»),("Иудея, ни язычника",Catalog.gentile),("ιουδαιος ουδε ελλην",Catalog.«greeks-nt»)]
  let colossa := [("Gentile nor Jew",Catalog.gentile),("gentilis et Judæus",Catalog.gentile),("Greco, e Giudeo",Catalog.«greeks-nt»),("Еллина, ни Иудея",Catalog.«greeks-nt»),("ελλην και ιουδαιος",Catalog.«greeks-nt»)]
  let linked := (galatia.map Prod.snd).zip (colossa.map Prod.snd)
  (linked.filter (fun p => p.1 == p.2)).length = 2 ∧ (Catalog.gentile,Catalog.gentile) ∉ linked ∧ linked.eraseDups.length = 3 := by
  decide

/-! Eph.4.14 Jas.3.4 |  | Which uses of wind are compared in Ephesians and James?
In Ephesians the disturbing force is a wind of teaching. In James the force acting on a ship is the wind. Within each edition the two descriptions differ. The comparison keeps the figurative and sailing contexts attached to their own references. -/
theorem winds :
    let doctrine := [("every wind of doctrine",(4,14)),("omni vento doctrinæ",(4,14)),("ogni vento di dottrina",(4,14)),("всяким ветром учения",(4,14)),("παντι ανεμω της διδασκαλιας",(4,14))]
  let ships := [("strong winds",(3,4)),("ventis validis",(3,4)),("venti gagliardi",(3,4)),("сильными ветрами",(3,4)),("σκληρων ανεμων",(3,4))]
  (doctrine.map Prod.snd).eraseDups = [(4,14)] ∧ (ships.map Prod.snd).eraseDups = [(3,4)] ∧
    ((doctrine.map Prod.fst).zip (ships.map Prod.fst)).all (fun p => p.1 != p.2) = true := by
  decide

/-! Jas.3.4 |  | Do the ship and the small steering instrument occur together?
Each of the five versions compares the large ship to a little helm in the same numbered verse. Pairing the terms in edition order gives five distinct pairs and a single location. -/
theorem helm :
    let helms := [("a small helm",(3,4)),("modico gubernaculo",(3,4)),("un piccolo timone",(3,4)),("небольшим рулем",(3,4)),("ελαχιστου πηδαλιου",(3,4))]
  let vessels := [("ships",(3,4)),("naves",(3,4)),("navi",(3,4)),("корабли",(3,4)),("πλοια",(3,4))]
  let pairs := (vessels.map Prod.fst).zip (helms.map Prod.fst)
  pairs.Nodup ∧ pairs.length = 5 ∧ (vessels.map Prod.snd).eraseDups = [(3,4)] ∧ vessels.map Prod.snd = helms.map Prod.snd := by
  decide

/-! Php.1.16 Php.1.17 | jesus | Does charity precede contention in every version of the two preaching motives?
English, Latin and Italian give charity first. Russian and Greek reverse the order. Counting by motive places each at one of the two verse numbers in every edition. Both appear even when the order changes. -/
theorem order :
    let charity := [("out of charity",16),("ex caritate",16),("per carità",16),("из любви",17),("εξ αγαπης",17)]
  let rivalry := [("out of contention",17),("ex contentione",17),("per picca",17),("по любопрению",16),("εξ εριθειας",16)]
  let pairs := (charity.map Prod.snd).zip (rivalry.map Prod.snd)
  pairs.count (16,17) = 3 ∧ pairs.count (17,16) = 2 ∧ pairs.all (fun p => p.1 != p.2) = true := by
  decide

/-! Col.4.11 Heb.4.8 Heb.4.14 | justus-g2459h joshua jesus | What distinguishes the three uses of the name Jesus in these letters?
Colossians identifies a helper also called Justus. The rest in Hebrews concerns Joshua, whose patronymic is explicit in Russian. Later the same chapter names the Son of God. Grouping forms by context yields three distinct directory keys even though the Douay uses the same first name. -/
theorem threeNames :
    let helper := [("Jesus, that is called Justus",Catalog.«justus-g2459h»),("Jesus, qui dicitur Justus",Catalog.«justus-g2459h»),("Gesù chiamato giusto",Catalog.«justus-g2459h»),("Иисус, прозываемый Иустом",Catalog.«justus-g2459h»),("ιησους ο λεγομενος ιουστος",Catalog.«justus-g2459h»)]
  let leader := [("if Jesus",Catalog.joshua),("si eis Jesus",Catalog.joshua),("se Gesù",Catalog.joshua),("Иисус Навин",Catalog.joshua),("ιησους κατεπαυσεν",Catalog.joshua)]
  let priest := [("Jesus the Son of God",Catalog.jesus),("Jesum Filium Dei",Catalog.jesus),("Gesù, Figliuolo di Dio",Catalog.jesus),("Иисуса Сына Божия",Catalog.jesus),("ιησουν τον υιον του θεου",Catalog.jesus)]
  let keys := (helper ++ leader ++ priest).map Prod.snd
  keys.eraseDups = [Catalog.«justus-g2459h»,Catalog.joshua,Catalog.jesus] ∧ keys.count Catalog.jesus = 5 ∧ keys.count Catalog.joshua = 5 ∧ keys.count Catalog.«justus-g2459h» = 5 := by
  decide

/-! Col.4.15 | nympha | How many hosts do the spellings in the closing greeting identify here?
The greeting names the host of a house church. The directory retains Nympha and the Douay form Nymphas. Five written forms point to a single entry. The name comparison by itself leaves open questions about the pronoun and the host’s gender. -/
theorem household :
    let forms := [("Nymphas",Catalog.nympha),("Nympham",Catalog.nympha),("Ninfa",Catalog.nympha),("Нимфана",Catalog.nympha),("νυμφαν",Catalog.nympha)]
  (forms.map Prod.fst).Nodup ∧ (forms.map Prod.snd).eraseDups = [Catalog.nympha] := by
  decide

/-! 1Th.2.7 | jesus | Does the title apostles of Christ always share a verse with the image of the nurse?
The Greek title closes verse 6, followed by the comparison in verse 7. The other four readings place the two expressions together. The result counts the two ways the sentence is divided. -/
theorem nurse :
    let apostles := [("apostles of Christ",7),("Christi apostoli",7),("Apostoli di Cristo",7),("Апостолы Христовы",7),("χριστου αποστολοι",6)]
  let nurses := [("a nurse",7),("nutrix",7),("nutrice",7),("кормилица",7),("τροφος",7)]
  let divisions := (apostles.map Prod.snd).zip (nurses.map Prod.snd)
  divisions.count (7,7) = 4 ∧ divisions.count (6,7) = 1 := by
  decide

/-! 1Th.4.15 2Th.2.13 | jesus | Can one shift of verse numbers align both letters to Thessalonica in Italian?
In the first letter the Italian line on rising first follows the Latin, Russian and Greek numbering. In the second the call to glory shares the English number. The pair of numbers for Italian is thus unique among these five columns. -/
theorem numbering :
    let rise := [("shall rise first",15),("resurgent primi",16),("risorgeranno i primi",16),("воскреснут прежде",16),("αναστησονται πρωτον",16)]
  let call := [("Lord Jesus Christ",13),("Domini nostri Jesu Christi",14),("Gesù Cristo Signor nostro",13),("Господа нашего Иисуса Христа",14),("κυριου ημων ιησου χριστου",14)]
  let placements := (rise.map Prod.snd).zip (call.map Prod.snd)
  placements[2]? = some (16,13) ∧ placements.count (16,13) = 1 ∧ placements.eraseDups.length = 3 := by
  decide

/-! 1Ti.1.19 2Co.11.25 | paul timothy | Can the loss of faith be added as one more shipwreck in Paul’s report of three?
First Timothy applies the language of shipwreck to faith. Second Corinthians reports three shipwrecks. Classifying the first as imagery contributes zero reported vessel losses to that count. The five translations give five reports of the same numbers. They are not separate voyages. -/
theorem shipwreck :
    let faith := [("shipwreck concerning the faith",0),("circa fidem naufragaverunt",0),("naufragio intorno alla fede",0),("кораблекрушение в вере",0),("περι την πιστιν εναυαγησαν",0)]
  let sea := [("thrice I suffered shipwreck",3),("ter naufragium feci",3),("tre volte naufragai",3),("три раза я терпел кораблекрушение",3),("τρις εναυαγησα",3)]
  let totals := ((faith.map Prod.snd).zip (sea.map Prod.snd)).map (fun p => p.1 + p.2)
  totals.eraseDups = [3] ∧ totals.length = 5 ∧ 4 ∉ totals := by
  decide

/-! 1Ti.1.20 2Ti.4.14 | alexander alexander-smith hymenaeus | What detail separates the two entries for Alexander in the letters to Timothy?
The first passage pairs Alexander with Hymeneus. The second identifies a coppersmith. The five texts preserve these two different ways of identifying him. The proof distinguishes the records. The question of whether they refer to one historical individual remains open. -/
theorem alexanders :
    let pair := [("Hymeneus and Alexander",Catalog.alexander),("Hymenæus, et Alexander",Catalog.alexander),("Hymeneo, e Alessandro",Catalog.alexander),("Именей и Александр",Catalog.alexander),("υμεναιος και αλεξανδρος",Catalog.alexander)]
  let craft := [("Alexander the coppersmith",Catalog.«alexander-smith»),("Alexander ærarius",Catalog.«alexander-smith»),("Alessandro ramaio",Catalog.«alexander-smith»),("Александр медник",Catalog.«alexander-smith»),("αλεξανδρος ο χαλκευς",Catalog.«alexander-smith»)]
  (pair.map Prod.snd).eraseDups = [Catalog.alexander] ∧ (craft.map Prod.snd).eraseDups = [Catalog.«alexander-smith»] ∧
    Catalog.alexander ∉ craft.map Prod.snd := by
  decide

/-! 2Ti.4.8 2Ti.4.9 | demas | Does the request for a speedy visit precede the departure of Demas in all five editions?
In English, Latin and Italian the appeal closes verse 8 and the news about Demas opens verse 9. Russian and Greek place them in verses 9 and 10. In each case the departure follows one verse after the request in the text. This is an order of clauses, independent of when Demas actually left. -/
theorem hurry :
    let haste := [("Make haste to come to me quickly",8),("Festina ad me venire cito",8),("Affrettati di venir tosto da me",8),("Постарайся придти ко мне скоро",9),("σπουδασον ελθειν προς με ταχεως",9)]
  let departure := [("Demas",9),("Demas",9),("Demade",9),("Димас",10),("δημας",10)]
  let locations := (haste.map Prod.snd).zip (departure.map Prod.snd)
  locations.eraseDups = [(8,9),(9,10)] ∧ locations.all (fun p => p.2 == p.1 + 1) = true := by
  decide

/-! 2Ti.4.10 2Ti.4.11 | crescens luke mark | Where does the line about Luke being present stand relative to Crescens and Mark?
Russian puts Luke with the departures in verse 10. The other four versions place Luke with the request for Mark in verse 11. No version in this comparison assigns Mark to the list of departures. -/
theorem company :
    let moves := [("Crescens",10),("Crescens",10),("Crescente",10),("Крискент",10),("κρησκης",10)]
  let stays := [("Only Luke",11),("Lucas est mecum solus",11),("Il solo Luca",11),("один Лука",10),("λουκας εστιν μονος",11)]
  let bring := [("Take Mark",11),("Marcum assume",11),("Prendi teco Marco",11),("Марка возьми",11),("μαρκον αναλαβων",11)]
  let lines := (moves.map Prod.snd).zip ((stays.map Prod.snd).zip (bring.map Prod.snd))
  lines.count (10,11,11) = 4 ∧ lines.count (10,10,11) = 1 ∧ (bring.map Prod.snd).eraseDups = [11] := by
  decide

/-! Tit.3.12 | nicopolis macedonia | Does the place of wintering itself name a province in these five expressions?
These five forms of Nicopolis in the body of the letter are city names. The Greek subscription supplies further geographical information. The five selected forms resolve to the one city key and none to the province. The proof concerns the address in the verse. -/
theorem winter :
    let city := [("Nicopolis",Catalog.nicopolis),("Nicopolim",Catalog.nicopolis),("Nicopoli",Catalog.nicopolis),("Никополь",Catalog.nicopolis),("νικοπολιν",Catalog.nicopolis)]
  (city.map Prod.fst).Nodup ∧ (city.map Prod.snd).eraseDups = [Catalog.nicopolis] ∧ Catalog.macedonia ∉ city.map Prod.snd := by
  decide

/-! Phm.1.10 | onesimus philemon | What preserves the identity of the person for whom the prisoner pleads?
The request for Onesimus contains four different written forms in the five editions. Latin and Italian share Onesimo. The common key points to the person being commended, distinct from Philemon who receives the plea. -/
theorem captive :
    let forms := [("Onesimus",Catalog.onesimus),("Onesimo",Catalog.onesimus),("Onesimo",Catalog.onesimus),("Онисиме",Catalog.onesimus),("ονησιμον",Catalog.onesimus)]
  (forms.map Prod.fst).eraseDups.length = 4 ∧ (forms.map Prod.snd).eraseDups = [Catalog.onesimus] ∧ Catalog.philemon ∉ forms.map Prod.snd := by
  decide

/-! Heb.6.19 Heb.6.20 | jesus | Where does the maritime comparison meet the language of the sanctuary?
The anchor and the veil appear in the same verse in all five editions. Pairing the two expressions for each edition gives five different pairs at one common address. The following verse names the forerunner. -/
theorem anchor :
    let anchors := [("anchor of the soul",(6,19)),("anchoram habemus animæ",(6,19)),("ancora sicura",(6,19)),("якорь безопасный",(6,19)),("αγκυραν εχομεν της ψυχης",(6,19))]
  let veils := [("within the veil",(6,19)),("interiora velaminis",(6,19)),("dopo il velo",(6,19)),("за завесу",(6,19)),("εσωτερον του καταπετασματος",(6,19))]
  let terms := (anchors.map Prod.fst).zip (veils.map Prod.fst)
  terms.length = 5 ∧ terms.Nodup ∧ (anchors.map Prod.snd).eraseDups = [(6,19)] ∧ anchors.map Prod.snd = veils.map Prod.snd := by
  decide

/-! 1Pe.3.20 2Pe.2.5 | noah | How does the Italian mention of seven others agree with the eight persons in the ark?
The first letter gives eight lives. In the second, English, Latin and Greek use the ordinal eighth, Russian describes the group as eight, and Italian gives seven others alongside Noe. Adding Noe to those seven recovers the same total. The calculation counts the whole company once. -/
theorem ark :
    let lives := [("eight souls",8),("octo animæ",8),("otto anime",8),("восемь душ",8),("οκτω ψυχαι",8)]
  let withNoah := [("Noe, the eighth person",8),("octavum Noë",8),("con sette altri Noè",(7+1)),("в восьми душах",8),("ογδοον νωε",8)]
  (lives.map Prod.snd) = (withNoah.map Prod.snd) ∧ (withNoah.map Prod.snd).eraseDups = [8] ∧
    (lives.map Prod.snd).length = 5 := by
  decide

/-! 1Jn.2.13 1Jn.2.14 |  | Where does the second address to the children occur in relation to the first address to fathers?
English, Latin and Italian put the second address to the children in verse 14. Russian and Greek put it with the first address to fathers in verse 13 and return to the fathers in verse 14. This locates the clause about knowing the Father. -/
theorem children :
    let fathers := [("fathers",13),("patres",13),("padri",13),("отцы",13),("πατερες",13)]
  let children := [("babes",14),("infantes",14),("fanciulli",14),("отроки",13),("παιδια",13)]
  let placements := (fathers.map Prod.snd).zip (children.map Prod.snd)
  placements.count (13,14) = 3 ∧ placements.count (13,13) = 2 := by
  decide

/-! 2Jn.1.1 |  | Does the word order of the address to the lady remain constant?
The English expression puts the noun before Elect. The four other renderings give the corresponding qualifying term first. The comparison counts word order only. It leaves the choice between a title, a name or a collective interpretation open. -/
theorem lady :
    let nounFirst := [("lady Elect",true),("Electæ dominæ",false),("Eletta signora",false),("избранной госпоже",false),("εκλεκτη κυρια",false)]
  (nounFirst.map Prod.snd).count true = 1 ∧ (nounFirst.map Prod.snd).count false = 4 := by
  decide

/-! 3Jn.1.12 Act.19.24 1Ma.7.1 1Ma.10.67 | demetrius-john demetrius demetrius-crete demetrius-seleucus | Where does the name of the person commended by the witnesses lead?
The five versions of the final commendation point to the entry for Demetrius in Third John. This entry differs from the directory record for the silversmith in Acts and from the two royal names in Machabees. That editorial separation avoids asserting a trade for the person commended here. -/
theorem commended :
    let forms := [("To Demetrius",Catalog.«demetrius-john»),("Demetrio",Catalog.«demetrius-john»),("A Demetrio",Catalog.«demetrius-john»),("О Димитрии",Catalog.«demetrius-john»),("δημητριω",Catalog.«demetrius-john»)]
  (forms.map Prod.snd).eraseDups = [Catalog.«demetrius-john»] ∧
    ([Catalog.«demetrius-john»,Catalog.demetrius,Catalog.«demetrius-crete»,Catalog.«demetrius-seleucus»] : List Talmud.Person).Nodup := by
  decide

/-! Jud.1.13 |  | Does the verse with the raging sea also include the wandering stars?
Pair the two images in each edition of Jude. There are five distinct word pairs and one shared address. The two images describe the same people under judgment, with neither phrase supplying a geographical name. -/
theorem waves :
    let sea := [("Raging waves of the sea",(1,13)),("fluctus feri maris",(1,13)),("Flutti del mare infierito",(1,13)),("свирепые морские волны",(1,13)),("κυματα αγρια θαλασσης",(1,13))]
  let stars := [("wandering stars",(1,13)),("sidera errantia",(1,13)),("stelle erranti",(1,13)),("звезды блуждающие",(1,13)),("αστερες πλανηται",(1,13))]
  let images := (sea.map Prod.fst).zip (stars.map Prod.fst)
  images.Nodup ∧ images.length = 5 ∧ sea.map Prod.snd = stars.map Prod.snd ∧ (stars.map Prod.snd).eraseDups = [(1,13)] := by
  decide

/-! Eph.6.21 2Ti.4.12 | tychicus | Do the different endings of the name in Ephesians and Second Timothy indicate another messenger?
The nominative and the object forms refer to Tychicus. English and Italian repeat the spelling, while Latin, Russian and Greek change it. The directory keeps the same person in both readings. These clauses do not identify a specific journey. -/
theorem tychicus :
    let sendsNews := [("Tychicus",Catalog.tychicus),("Tychicus",Catalog.tychicus),("Tichico",Catalog.tychicus),("Тихик",Catalog.tychicus),("τυχικος",Catalog.tychicus)]
  let sent := [("Tychicus",Catalog.tychicus),("Tychicum",Catalog.tychicus),("Tichico",Catalog.tychicus),("Тихика",Catalog.tychicus),("τυχικον",Catalog.tychicus)]
  let pairs := (sendsNews.map Prod.fst).zip (sent.map Prod.fst)
  (pairs.filter (fun p => p.1 == p.2)).length = 2 ∧ ((sendsNews ++ sent).map Prod.snd).eraseDups = [Catalog.tychicus] := by
  decide

end Bible.LetterReadings
