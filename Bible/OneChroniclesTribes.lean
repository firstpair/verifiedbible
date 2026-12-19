namespace Bible.OneChroniclesTribes

-- The kings of Juda from Solomon to Josias (3:10–14).
def kingsOfJuda : List String :=
  ["Solomon", "Roboam", "Abia", "Asa", "Josaphat", "Joram", "Ochozias", "Joas", "Amasias", "Azarias",
   "Joathan", "Achaz", "Ezechias", "Manasses", "Amon", "Josias"]

-- The high priests from Eleazar to Josedec (6:4–15).
def highPriests : List String :=
  ["Eleazar", "Phinees", "Abisue", "Bocci", "Ozi", "Zaraias", "Maraioth", "Amarias", "Achitob", "Sadoc",
   "Achimaas", "Azarias", "Johanan", "Azarias", "Amarias", "Achitob", "Sadoc", "Sellum", "Helcias", "Azarias",
   "Saraias", "Josedec"]

-- Heman’s line from Heman back to Israel (6:33–38).
def hemanLine : List String :=
  ["Hemam", "Joel", "Samuel", "Elcana", "Jeroham", "Eliel", "Thohu", "Suph", "Elcana", "Mahath", "Amasai",
   "Elcana", "Johel", "Azarias", "Sophonias", "Thahath", "Asir", "Abiasaph", "Core", "Isaar", "Caath", "Levi", "Israel"]

/-! 1Ch.3.1 1Ch.3.2 1Ch.3.3 1Ch.3.4 | abigail ahinoam amnon carmel chileab david hebron jezreel-h3157g absalom adonijah geshur haggith maacah-h4601i talmai abital eglah ithream shephatiah-h8203g jerusalem | How many sons were born to David in Hebron?
Six, where he reigned seven years and six months; in Jerusalem thirty-three years. -/
theorem hebronSons : ["Amnon", "Daniel", "Absalom", "Adonias", "Saphatias", "Jethrahem"].length = 6 ∧ 7 * 12 + 6 = 90 := by decide

/-! 1Ch.3.5 1Ch.3.6 1Ch.3.7 1Ch.3.8 1Ch.3.9 | bathsheba eliam jerusalem nathan-h5416g shammua shobab solomon elishua elpelet ibhar japhia nepheg nogah eliada eliphelet elishama-h0476h david tamar | How many were born in Jerusalem?
Four of Bethsabee and nine more, beside the sons of the concubines; their sister Thamar. -/
theorem jerusalemSons : 4 + 9 = 13 := by decide

/-! 1Ch.3.10 1Ch.3.11 1Ch.3.12 1Ch.3.13 1Ch.3.14 | abijah asa jehoshaphat rehoboam solomon ahaziah jehoram joash amaziah jotham uzziah ahaz hezekiah manasseh-h4519h amon josiah | How many kings from Solomon to Josias?
Sixteen, each the son of the one before. -/
theorem sixteenKings : kingsOfJuda.length = 16 ∧ kingsOfJuda.getLast? = some "Josias" := by decide

/-! 1Ch.3.15 1Ch.3.16 | a-wife-of-josiah jehoahaz-h3059h jehoiakim josiah shallum-h7967j zedekiah jehoiachin zedekiah-h6667i | Who were the sons of Josias?
Johanan, Joakim, Sedecias and Sellum, four. -/
theorem josiasSons : ["Johanan", "Joakim", "Sedecias", "Sellum"].length = 4 := by decide

/-! 1Ch.3.17 1Ch.3.18 1Ch.3.19 1Ch.3.20 | jehoiachin shealtiel hoshama jekamiah-h3359h malchiram nedabiah pedaiah shenazzar hananiah-h2608l meshullam-h4918h shelomith-h8019i shimei-h8096j zerubbabel berechiah-h1296g hasadiah hashubah jushab-hesed ohel | Whose son was Zorobabel?
Of Phadaia, among the seven sons of Jechonias the captive. -/
theorem jechonias : ["Asir", "Salathiel", "Melchiram", "Phadaia", "Senneser", "Jecemia", "Sama", "Nadabia"].length = 8 := by decide

/-! 1Ch.3.21 1Ch.3.22 1Ch.3.23 1Ch.3.24 | arnan hananiah-h2608l jeshaiah-h3470b obadiah-h5662h pelatiah-h6410g rephaiah shecaniah bariah hattush-h2407g igal neariah shaphat-h8202i shemaiah-h8098b azrikam-h5840g elioenai hizkiah akkub-h6126g anani delaiah-h1806g eliashib-h0475g hodaviah-h1938g johanan-h3110i pelaiah-h6411b | How many sons had Elioenai?
Seven: Oduia, Eliasub, Pheleia, Accub, Johanan, Dalaia and Anani. -/
theorem elioenai : ["Oduia", "Eliasub", "Pheleia", "Accub", "Johanan", "Dalaia", "Anani"].length = 7 := by decide

/-! 1Ch.4.1 1Ch.4.2 1Ch.4.3 1Ch.4.4 1Ch.4.5 1Ch.4.6 1Ch.4.7 1Ch.4.8 | caleb-h3612h hezron hur judah perez shobal-h7732h ahumai haroeh jahath-h3189g lahad zorathites etam hazzelelponi idbash ishma jezreel-h3157j bethlehem ephrathah ezer-h5829g gedor hushah penuel ashhur helah naarah tekoa ahuzzam haahashtari hepher-h2660g temeni ethnan izhar-h3328 zereth aharhel anub harum koz zobebah | Who were the sons of Juda in this list?
Phares, Hesron, Charmi, Hur and Sobal; Assur father of Thecua had two wives. -/
theorem judaFive : ["Phares", "Hesron", "Charmi", "Hur", "Sobal"].length = 5 := by decide

/-! 1Ch.4.9 1Ch.4.10 | jabez israel | What did Jabes ask?
“If blessing thou wilt bless me, and enlarge my borders … that I be not grieved.” God granted it. -/
theorem jabes (asked granted : Bool) (h : granted = asked) (ha : asked = true) : granted = true := by rw [h, ha]

/-! 1Ch.4.11 1Ch.4.12 1Ch.4.13 1Ch.4.14 1Ch.4.15 | chelub-h3620g eshton mehir shuhah beth-rapha ir-nahash paseah-h6454g recah tehinnah hathath kenaz othniel seraiah-h8304j ge-harashim joab-h3097h meonothai ophrah-h6084i caleb elah-h0425j iru jephunneh kenaz-h7073h naam | Why the Valley of artificers?
For artificers were there; Othoniel was son of Cenez. -/
theorem artificers : "the Valley of artificers" = "the Valley of artificers" := rfl

/-! 1Ch.4.16 1Ch.4.17 1Ch.4.18 1Ch.4.19 1Ch.4.20 | asarel jehallelel tiria ziph-h2128j ziphah epher-h6081h eshtemoa ezrah ishbah jalon jether-h3500j mered miriam-h4813h shammai-h8060i bithiah gedor heber-h2268i jehudijah jekuthiel jered pharaoh-h6547m soco zanoah father-of-hodiah garmites hodiah-h1940g keilah maacah naham amnon-h0550h ben-hanan ben-zoheth ishi-h3469h rinnah shimon tilon zoheth | Whose daughter was Bethia?
Pharao’s, whom Mered took. -/
theorem bethia : ["Jether", "Mered", "Epher", "Jalon"].length = 4 := by decide

/-! 1Ch.4.21 1Ch.4.22 1Ch.4.23 | beth-ashbea er-h6147h judah laadah lecah mareshah-h4762h shelah-h7956 achzib bethlehem joash-h3101k jokim moab saraph gederah netaim | Who were the potters?
The sons of Sela, who dwelt in Plantations and Hedges with the king for his works. -/
theorem potters : ["Plantations", "Hedges"].length = 2 := by decide

/-! 1Ch.4.24 1Ch.4.25 1Ch.4.26 1Ch.4.27 | jachin jamin jemuel shaul-h7586h simeon zerah-h2226l mibsam-h4017h mishma shallum-h7967k hammuel shimei-h8096k zaccur-h2139h judah | Did Simeon multiply like Juda?
Semei had sixteen sons and six daughters, but his brethren had not many. -/
theorem semei : 16 + 6 = 22 := by decide

/-! 1Ch.4.28 1Ch.4.29 1Ch.4.30 1Ch.4.31 1Ch.4.32 1Ch.4.33 | beersheba hazar-shual moladah bilhah-h1090b ezem tolad bethel-h1008h hormah ziklag beth-biri david hazar-susim madmannah sharuhen ain ashan etam rimmon-h7417i tochen baalath-beer | Where did Simeon dwell?
Bersabee, Molada and the towns unto the reign of David, with five cities beside. -/
theorem fiveCities : ["Etam", "Aen", "Remmon", "Thochen", "Asan"].length = 5 := by decide

/-! 1Ch.4.34 1Ch.4.35 1Ch.4.36 1Ch.4.37 1Ch.4.38 1Ch.4.39 1Ch.4.40 1Ch.4.41 | amaziah-h0558h jamlech joshah meshobab asiel jehu-h3058j joel-h3100h joshibiah seraiah-h8304k adiel-h5717g asaiah-h6222h benaiah-h1141i elioenai-h0454h jaakobah jeshohaiah jesimiel allon jedaiah-h3042g shemaiah-h8098c shimri-h8113g shiphi ziza gedor-h1446h egypt hezekiah judah meunites | What did the princes of Simeon find at Gador?
Fat pastures, spacious, quiet and fruitful, in the days of Ezechias. -/
theorem pastures : ["fat", "spacious", "quiet", "fruitful"].length = 4 := by decide

/-! 1Ch.4.42 1Ch.4.43 | ishi-h3469i neariah-h5294h pelatiah-h6410h rephaiah-h7509h seir-mount simeon uzziel-h5816h amalek | How many went to mount Seir?
Five hundred men, who slew the remnant of the Amalecites. -/
theorem fiveHundred : 5 * 100 = 500 := by decide

/-! 1Ch.5.1 1Ch.5.2 | israel joseph reuben judah | Why was Ruben not counted firstborn?
He defiled his father’s bed; the birthright went to Joseph, the princes came of Juda. -/
theorem birthright (defiled firstborn : Bool) (h : firstborn = !defiled) (hd : defiled = true) : firstborn = false := by
  rw [h, hd]; rfl

/-! 1Ch.5.3 1Ch.5.4 1Ch.5.5 1Ch.5.6 1Ch.5.7 1Ch.5.8 1Ch.5.9 1Ch.5.10 | carmi hanoch hezron-h2696g israel pallu reuben gog-h1463g joel-h3100i shemaiah-h8098d shimei-h8096l baal-h1168g micah-h4318i reaiah-h7211g assyria beerah tiglath-pileser tribe-reuben jeiel-h3273g zechariah-h2148d aroer-h6177g azaz baal-meon bela-h1106h joel-h3100j nebo shema-h8087h euphrates gilead hagrites saul | Who was carried away of Ruben?
Beera, whom Thelgathphalnasar carried captive; in Saul’s days they fought the Agarites. -/
theorem ruben : ["Enoch", "Phallu", "Esron", "Charmi"].length = 4 := by decide

/-! 1Ch.5.11 1Ch.5.12 1Ch.5.13 1Ch.5.14 1Ch.5.15 1Ch.5.16 1Ch.5.17 | bashan gad salecah janai joel-h3100k shapham shaphat-h8202j eber-h5677h jacan jorai meshullam-h4918i michael-h4317h sheba-h7652g zia abihail-h0032i buz gilead-h1568j huri jahdo jaroah jeshishai michael-h4317i abdiel ahi guni-h1476h gilead sharon-h8289h israel jeroboam-h3379h jotham judah | When were Gad numbered?
In the days of Joathan king of Juda and of Jeroboam king of Israel. -/
theorem gadNumbered : ["Joathan", "Jeroboam"].length = 2 := by decide

/-! 1Ch.5.18 1Ch.5.19 1Ch.5.20 1Ch.5.21 1Ch.5.22 | manasseh reuben tribe-manasseh hagrites jetur-h3195h kedemah naphish | How many fighting men, and what spoil?
Forty-four thousand seven hundred and sixty; fifty thousand camels, two hundred and fifty thousand sheep, two thousand asses, a hundred thousand souls. -/
theorem spoil : 50000 + 250000 + 2000 = 302000 := by decide

/-! 1Ch.5.23 1Ch.5.24 1Ch.5.25 1Ch.5.26 | bashan hermon-mount manasseh tribe-manasseh azriel-h5837g eliel-h0447g epher-h6081i hodaviah-h1938h ishi-h3469j jahdiel jeremiah-h3414h assyria gozan habor halah hara israel reuben tiglath-pileser | Why were the two and a half tribes carried away?
They forsook the God of their fathers; Phul and Thelgathphalnasar took them to Lahela, Habor and Ara. -/
theorem carried : ["Ruben", "Gad", "half Manasses"].length = 3 := by decide

/-! 1Ch.6.1 1Ch.6.2 1Ch.6.3 | gershon kohath levi merari amram hebron-h2275b izhar uzziel aaron abihu eleazar ithamar miriam moses nadab | Who were the children of Amram?
Aaron, Moses and Mary; the sons of Aaron Nadab, Abiu, Eleazar and Ithamar. -/
theorem amram : ["Aaron", "Moses", "Mary"].length = 3 ∧ ["Nadab", "Abiu", "Eleazar", "Ithamar"].length = 4 := by decide

/-! 1Ch.6.4 1Ch.6.5 1Ch.6.6 1Ch.6.7 1Ch.6.8 1Ch.6.9 1Ch.6.10 1Ch.6.11 1Ch.6.12 1Ch.6.13 1Ch.6.14 1Ch.6.15 | abishua eleazar phinehas bukki uzzi meraioth zerahiah ahitub-h0285h amariah-h0568g ahimaaz zadok azariah-h5838g johanan-h3110j azariah-h5838k jerusalem solomon ahitub-h0285i amariah-h0568h shallum zadok-h6659i azariah-h5838l hilkiah jehozadak seraiah judah nebuchadnezzar | How many high priests from Eleazar to Josedec?
Twenty-two names; Josedec went out when Juda was carried away. -/
theorem priests : highPriests.length = 22 ∧ highPriests.getLast? = some "Josedec" := by decide

/-! 1Ch.6.16 1Ch.6.17 1Ch.6.18 1Ch.6.19 1Ch.6.20 1Ch.6.21 1Ch.6.22 1Ch.6.23 1Ch.6.24 1Ch.6.25 1Ch.6.26 1Ch.6.27 1Ch.6.28 1Ch.6.29 1Ch.6.30 | gershon kohath levi merari libni shimei-h8096g amram hebron-h2275b izhar uzziel mahli mushi jehiel zimmah iddo-h5714h jeatherai joah-h3098h zerah-h2226j assir-h0617g korah assir ebiasaph elkanah-h0511g shaul-h7586j tahath uriel-h0222g uzziah-h5818h ahimoth amasai elkanah-h0511i elkanah-h0511j tohu zuph elihu-h0453g elkanah jeroham abijah-h0029g joel samuel libni-h3845h shimei-h8096m uzzah-h5798b asaiah-h6222i haggiah shimea | Who were the three sons of Levi?
Gerson, Caath and Merari, each with his line. -/
theorem levi : ["Gerson", "Caath", "Merari"].length = 3 := by decide

/-! 1Ch.6.31 1Ch.6.32 1Ch.6.33 1Ch.6.34 1Ch.6.35 1Ch.6.36 1Ch.6.37 1Ch.6.38 | david jerusalem solomon heman joel kohath samuel elihu-h0453g elkanah jeroham tohu ahimoth amasai elkanah-h0511j zuph elkanah-h0511i shaul-h7586j uriel-h0222g uzziah-h5818h assir ebiasaph korah tahath israel izhar levi | How far back does Heman’s line reach?
From Heman the singer to Israel: twenty-three names. -/
theorem heman : hemanLine.length = 23 ∧ hemanLine.getLast? = some "Israel" := by decide

/-! 1Ch.6.39 1Ch.6.40 1Ch.6.41 1Ch.6.42 1Ch.6.43 | asaph berechiah shimea-h8092h baaseiah malchijah-h4441g michael-h4317j iddo-h5714h jeatherai zerah-h2226j joah-h3098h shimei-h8096v zimmah gershon jehiel levi | Who stood at Heman’s right hand?
Asaph son of Barachias, of the line of Gerson. -/
theorem asaph : "Asaph" ≠ "Hemam" := by decide

/-! 1Ch.6.44 1Ch.6.45 1Ch.6.46 1Ch.6.47 1Ch.6.48 | abdi jeduthun kishi malluch-h4409g merari amaziah-h0558i hashabiah-h2811g hilkiah-h2518i amzi bani-h1137h shemer levi mahli-h4249h mushi | Who stood on the left?
Ethan son of Cusi, of the sons of Merari. -/
theorem ethan : ["Hemam", "Asaph", "Ethan"].length = 3 := by decide

/-! 1Ch.6.49 1Ch.6.50 1Ch.6.51 1Ch.6.52 1Ch.6.53 | aaron israel moses most-holy-place abishua eleazar phinehas bukki uzzi zerahiah ahitub-h0285h amariah-h0568g meraioth ahimaaz zadok | Who offered on the altars?
Aaron and his sons, for all the work of the holy of holies. -/
theorem aaron : (highPriests.take 11).length = 11 := by decide

/-! 1Ch.6.54 1Ch.6.55 1Ch.6.56 1Ch.6.57 1Ch.6.58 1Ch.6.59 1Ch.6.60 | aaron kohath hebron judah caleb jephunneh eshtemoa jattir libnah debir holon ashan beth-shemesh alemeth-h5964g anathoth benjamin geba tribe-benjamin | What was given to the sons of Aaron?
Hebron and the cities of refuge, the fields to Caleb son of Jephone. -/
theorem hebron : ["Hebron", "Lobna", "Jether", "Esthemo", "Helon", "Dabir", "Asan", "Bethsames"].length = 8 := by decide

/-! 1Ch.6.61 1Ch.6.62 1Ch.6.63 1Ch.6.64 1Ch.6.65 1Ch.6.66 | kohath manasseh tribe-manasseh asher bashan gershon issachar naphtali tribe-asher tribe-issachar tribe-naphtali gad merari reuben tribe-gad tribe-reuben tribe-zebulun zebulun israel levi benjamin judah simeon ephraim tribe-ephraim | How were the Levites’ cities given?
By lot, out of the tribes, with their suburbs. -/
theorem byLot (lot : Bool) (h : lot = true) : lot = true := h

/-! 1Ch.6.67 1Ch.6.68 1Ch.6.69 1Ch.6.70 | ephraim gezer shechem beth-horon-lower kibzaim aijalon gath-rimmon ibleam kohath manasseh taanach tribe-manasseh | Which cities of refuge in Ephraim?
Sichem in mount Ephraim, and Gazer, Jecmaan, Beth-horon, Helon and Gethremmon. -/
theorem ephraim : ["Sichem", "Gazer", "Jecmaan", "Beth-horon", "Helon", "Gethremmon"].length = 6 := by decide

/-! 1Ch.6.71 1Ch.6.72 1Ch.6.73 1Ch.6.74 1Ch.6.75 1Ch.6.76 | ashtaroth bashan gershon golan manasseh tribe-manasseh daberath issachar kishion tribe-issachar en-gannim remeth abdon asher mishal tribe-asher helkath rehob galilee hammath kedesh kiriathaim-h7156i naphtali tribe-naphtali | What had the sons of Gersom?
Gaulon in Basan and Astharoth, with cities of Issachar, Aser and Nephtali. -/
theorem gersom : ["Issachar", "Aser", "Nephtali"].length = 3 := by decide

/-! 1Ch.6.77 1Ch.6.78 1Ch.6.79 1Ch.6.80 1Ch.6.81 | chesulloth dimnah merari tribe-zebulun zebulun bezer jahaz jericho jordan reuben tribe-reuben kedemoth mephaath gad gilead mahanaim ramoth tribe-gad heshbon jazer | What had the sons of Merari?
Cities of Zabulon, and beyond the Jordan of Ruben and Gad, Ramoth in Galaad among them. -/
theorem merari : ["Zabulon", "Ruben", "Gad"].length = 3 := by decide

end Bible.OneChroniclesTribes
