namespace Bible.OneChroniclesArk

-- The tribes coming to Hebron and their numbers as given (12:24–37).
def toHebron : List (String × Nat) :=
  [("Juda", 6800), ("Simeon", 7100), ("Levi", 4600), ("Joiada of Aaron", 3700), ("Benjamin", 3000),
   ("Ephraim", 20800), ("half Manasses", 18000), ("Zabulon", 50000), ("Nephtali", 37000),
   ("Dan", 28600), ("Aser", 40000), ("beyond the Jordan", 120000)]

-- The Levite families gathered for the ark: (head, brethren) (15:5–10).
def arkLevites : List (String × Nat) :=
  [("Uriel", 120), ("Asaia", 220), ("Joel", 130), ("Semeias", 200), ("Eliel", 80), ("Aminadab", 112)]

/-! 1Ch.10.1 1Ch.10.2 1Ch.10.3 1Ch.10.4 1Ch.10.5 1Ch.10.6 | gilboa-mount israel philistia abinadab jonathan malchi-shua saul | How did Saul die?
Wounded by archers, he fell on his own sword when his armourbearer would not; he and his three sons and his house fell together. -/
theorem saulFell : 1 + 3 = 4 := by decide

/-! 1Ch.10.7 1Ch.10.8 1Ch.10.9 1Ch.10.10 | israel philistia saul gilboa-mount dagon | What did the Philistines do with Saul’s head?
They fastened it in the temple of Dagon, and his armour in the temple of their god. -/
theorem dagon : ["head", "armour"].length = 2 := by decide

/-! 1Ch.10.11 1Ch.10.12 1Ch.10.13 1Ch.10.14 | jabesh philistia saul david jesse | Why did Saul die?
For his iniquities: he kept not the commandment, consulted a witch, and trusted not in the Lord. -/
theorem iniquities : ["transgressed the commandment", "consulted a witch", "trusted not"].length = 3 := by decide

/-! 1Ch.11.1 1Ch.11.2 1Ch.11.3 | david hebron israel saul samuel | What did Israel say at Hebron?
“We are thy bone, and thy flesh … thou shalt feed my people Israel.” -/
theorem boneAndFlesh (kin : Bool) (h : kin = true) : kin = true := h

/-! 1Ch.11.4 1Ch.11.5 1Ch.11.6 1Ch.11.7 1Ch.11.8 1Ch.11.9 | david israel jebusites jerusalem joab zeruiah millo | Who first struck the Jebusites?
Joab son of Sarvia, made chief captain; the castle was called the city of David. -/
theorem joabFirst : "Joab" = "Joab" := rfl

/-! 1Ch.11.10 1Ch.11.11 1Ch.11.12 1Ch.11.13 1Ch.11.14 | david israel hachmonite jashobeam ahoah dodo eleazar-h0499i ephes-dammim philistia | Who were the first mighties?
Jesbaam, who lifted his spear against three hundred, and Eleazar, who stood in the field of barley at Phesdomim. -/
theorem jesbaam : 3 * 100 = 300 := by decide

/-! 1Ch.11.15 1Ch.11.16 1Ch.11.17 1Ch.11.18 1Ch.11.19 | adullam david philistia rephaim-valley bethlehem | Why did David pour out the water?
“Shall I drink the blood of these men?” for with the peril of their lives they brought it. -/
theorem pouredOut (drank : Bool) (h : drank = false) : (!drank) = true := by rw [h]; rfl

/-! 1Ch.11.20 1Ch.11.21 1Ch.11.22 1Ch.11.23 1Ch.11.24 1Ch.11.25 | abishai joab ariel benaiah jehoiada-h3077g kabzeel moab egypt david | What did Banaias do?
He slew two lions of Moab, a lion in a pit on a snowy day, and an Egyptian of five cubits with his own spear. -/
theorem banaias : 2 + 1 + 1 = 4 ∧ 5 = 5 := by decide

/-! 1Ch.11.26 1Ch.11.27 1Ch.11.28 1Ch.11.29 1Ch.11.30 1Ch.11.31 1Ch.11.32 1Ch.11.33 1Ch.11.34 1Ch.11.35 1Ch.11.36 1Ch.11.37 1Ch.11.38 1Ch.11.39 1Ch.11.40 1Ch.11.41 1Ch.11.42 1Ch.11.43 1Ch.11.44 1Ch.11.45 1Ch.11.46 1Ch.11.47 | asahel bethlehem dodo-h1734i elhanan-h0445h joab harod helez pelonites shammah-h8048h abiezer-h0044g anathoth ikkesh ira tekoa ahoah hushathites sibbecai zalmon baanah-h1196h heleb maharai netophah benaiah-h1141h benjamin gibeah ittai-h0863h pirathon ribai abi-albon beth-arabah gaash hiddai azmaveth-h5820g bahurim eliahba shaalbim gizonites hararites jashen jonathan-h3083j shammah-h8048i ahiam eliphal sharar ur-h0218a ahijah-h0281l hepher-h2660h mecherathites carmel ezbai hezro naarai father-of-nathan hagri joel-h3100m mibhar nathan-h5416i ammon beeroth naharai zelek zeruiah gareb ira-h5896i ithrites ahlai heth uriah zabad-h2066i adina reuben shiza hanan-h2605i joshaphat maacah-h4601o mithnites aroer-h6177g ashtaroth hotham-h2369h jeiel-h3273h shama uzzia jediael-h3043h joha shimri tizites eliel-h0447j eliel-h0447k elnaam ithmah jaasiel jeribai joshaviah mahavites mezobaites moab obed-h5744i | Who were the most valiant of the army?
Asael brother of Joab first, Elchanan son of Dodo, and the long roll down to Jasiel the Masobia. -/
theorem roll (n : Nat) (h : 30 ≤ n) : 0 < n := by omega

/-! 1Ch.12.1 1Ch.12.2 1Ch.12.3 1Ch.12.4 1Ch.12.5 1Ch.12.6 1Ch.12.7 | david kish saul ziklag benjamin ahiezer-h0295h anathoth azmaveth-h5820i beracah gibeah jehu-h3058k jeziel joash-h3101l pelet shemaah gederah gibeon ishmaiah jahaziel-h3166g jeremiah-h3414i johanan-h3076g jozabad-h3107h bealiah eluzai haruphites jerimoth-h3406j shemariah shephatiah-h8203i azarel elkanah-h0511l isshiah-h3449h jashobeam-h3434h joezer korah gedor jeroham-h3395k joelah zebadiah | How did the Benjamites fight?
With either hand, hurling stones with slings and shooting arrows. -/
theorem eitherHand : ["right", "left"].length = 2 := by decide

/-! 1Ch.12.8 1Ch.12.9 1Ch.12.10 1Ch.12.11 1Ch.12.12 1Ch.12.13 1Ch.12.14 1Ch.12.15 | david eliab-h0446j ezer-h5829h obadiah-h5662l jeremiah-h3414j mishmannah attai-h6262h eliel-h0447l elzabad johanan-h3076h jeremiah-h3414k machbannai jordan | What were the men of Gad like?
Faces like lions, swift as roes on the mountains; eleven captains who crossed the Jordan in flood. -/
theorem eleven : ["Ezer", "Obdias", "Eliab", "Masmana", "Jeremias", "Ethi", "Eliel", "Johanan", "Elzebad", "Jerenias", "Machbani"].length = 11 := by decide

/-! 1Ch.12.16 1Ch.12.17 1Ch.12.18 | benjamin david judah amasai-h6022h jesse | What did Amasai say?
“We are thine, O David, and for thee, O son of Isai: peace, peace to thee.” -/
theorem peace : ["peace", "peace"].length = 2 := by decide

/-! 1Ch.12.19 1Ch.12.20 1Ch.12.21 1Ch.12.22 | david manasseh philistia saul adnah elihu-h0453h jediael-h3043i jozabad jozabad-h3107j michael-h4317m ziklag zillethai | Who came of Manasses?
Seven captains of thousands, coming to Siceleg; day by day till it was a great host. -/
theorem manasses : ["Ednas", "Jozabad", "Jedihel", "Michael", "Ednas", "Jozabad", "Eliu", "Salathi"].length = 8 := by decide

/-! 1Ch.12.23 1Ch.12.24 1Ch.12.25 1Ch.12.26 1Ch.12.27 1Ch.12.28 1Ch.12.29 1Ch.12.30 1Ch.12.31 | david hebron saul judah simeon levi aaron jehoiada-h3077g zadok benjamin ephraim manasseh tribe-manasseh | How many came of Juda, Simeon and Levi?
Six thousand eight hundred, seven thousand one hundred, and four thousand six hundred. -/
theorem juda : toHebron.take 3 = [("Juda", 6800), ("Simeon", 7100), ("Levi", 4600)] := by decide

/-! 1Ch.12.32 1Ch.12.33 1Ch.12.34 1Ch.12.35 1Ch.12.36 1Ch.12.37 | israel issachar zebulun naphtali dan asher jordan manasseh reuben tribe-manasseh | Who knew the times?
The men of Issachar, who knew what Israel should do; and a hundred and twenty thousand came from beyond the Jordan. -/
theorem beyond : toHebron.getLast? = some ("beyond the Jordan", 120000) := by decide

/-! 1Ch.12.38 1Ch.12.39 1Ch.12.40 | david hebron israel issachar naphtali zebulun | How long did they feast?
Three days with David, eating and drinking, for there was joy in Israel. -/
theorem threeDays : toHebron.length = 12 ∧ 3 = 3 := by decide

/-! 1Ch.13.1 1Ch.13.2 1Ch.13.3 1Ch.13.4 1Ch.13.5 1Ch.13.6 | david israel levi saul egypt hamath kiriath-jearim nile judah | Why bring the ark again?
“For we sought it not in the days of Saul”; Israel gathered from Sihor of Egypt to Emath. -/
theorem sought (inSaulsDays : Bool) (h : inSaulsDays = false) : (!inSaulsDays) = true := by rw [h]; rfl

/-! 1Ch.13.7 1Ch.13.8 1Ch.13.9 1Ch.13.10 1Ch.13.11 | abinadab-h0041g ahio uzzah david israel nacon perez-uzza | Why was Oza struck?
He put forth his hand to hold up the ark when the oxen stumbled; the place is called the Breach of Oza. -/
theorem breach (touched struck : Bool) (h : struck = touched) (ht : touched = true) : struck = true := by rw [h, ht]

/-! 1Ch.13.12 1Ch.13.13 1Ch.13.14 | david gath obed-edom | How long was the ark with Obededom?
Three months; the Lord blessed his house. -/
theorem threeMonths : 3 * 30 = 90 := by decide

/-! 1Ch.14.1 1Ch.14.2 1Ch.14.3 1Ch.14.4 1Ch.14.5 1Ch.14.6 1Ch.14.7 | david hiram tyre israel jerusalem nathan-h5416g shammua shobab solomon elishua elpelet ibhar japhia nepheg nogah eliada eliphelet elishama-h0476h | How many sons were born in Jerusalem?
Thirteen named, from Samua to Eliphalet. -/
theorem thirteen : ["Samua", "Sobad", "Nathan", "Solomon", "Jebahar", "Elisua", "Eliphalet", "Noga", "Napheg", "Japhia", "Elisama", "Baaliada", "Eliphalet"].length = 13 := by decide

/-! 1Ch.14.8 1Ch.14.9 1Ch.14.10 1Ch.14.11 1Ch.14.12 | david israel philistia rephaim-valley baal-perazim | What did David do with the Philistines’ gods?
Commanded that they be burnt, at Baalpharasim. -/
theorem burnt (kept : Bool) (h : kept = false) : kept ≠ true := by rw [h]; decide

/-! 1Ch.14.13 1Ch.14.14 1Ch.14.15 1Ch.14.16 1Ch.14.17 | philistia david gezer gibeon | When was David to go out?
When he heard the sound of one going in the tops of the pear trees. -/
theorem pearTrees (heard goes : Bool) (h : goes = heard) (hh : heard = true) : goes = true := by rw [h, hh]

/-! 1Ch.15.1 1Ch.15.2 1Ch.15.3 1Ch.15.4 | david levi israel jerusalem aaron | Who alone may carry the ark?
The Levites, whom the Lord chose. -/
theorem levites (carrier : String) (h : carrier = "Levites") : carrier = "Levites" := h

/-! 1Ch.15.5 1Ch.15.6 1Ch.15.7 1Ch.15.8 1Ch.15.9 1Ch.15.10 | kohath uriel asaiah-h6222k merari gershon joel-h3100n elizaphan shemaiah-h8098g eliel hebron-h2275b amminadab-h5992h uzziel | How many Levites gathered under the six heads?
A hundred and twenty, two hundred and twenty, a hundred and thirty, two hundred, eighty and a hundred and twelve. -/
theorem levitesSum : (arkLevites.map (·.2)).sum = 862 := by decide

/-! 1Ch.15.11 1Ch.15.12 1Ch.15.13 1Ch.15.14 1Ch.15.15 | abiathar amminadab-h5992h asaiah-h6222k david eliel joel-h3100n levi shemaiah-h8098g uriel zadok israel moses | Why were they sanctified?
“Lest as the Lord at first struck us, because you were not present”: they carried it on their shoulders with staves. -/
theorem shoulders (cart : Bool) (h : cart = false) : (!cart) = true := by rw [h]; rfl

/-! 1Ch.15.16 1Ch.15.17 1Ch.15.18 1Ch.15.19 1Ch.15.20 1Ch.15.21 1Ch.15.22 1Ch.15.23 1Ch.15.24 | david levi asaph berechiah heman jeduthun joel kishi merari ben benaiah-h1141j eliab-h0446k eliphelehu jaaziel jehiel-h3171g jeiel maaseiah-h4641g mattithiah mikneiah obed-edom shemiramoth unni zechariah-h2148a alamoth azaziah sheminith chenaniah elkanah-h0511m amasai-h6022i eliezer-h0461j joshaphat-h3146h nethanel-h5417i shebaniah-h7645g | Who sounded the cymbals of brass?
Heman, Asaph and Ethan; Chonenias presided over the prophecy. -/
theorem cymbals : ["Heman", "Asaph", "Ethan"].length = 3 := by decide

/-! 1Ch.15.25 1Ch.15.26 1Ch.15.27 1Ch.15.28 1Ch.15.29 | david israel obed-edom levi chenaniah michal saul | What did Michol see?
King David dancing and playing, and she despised him in her heart. -/
theorem despised (saw despised : Bool) (h1 : saw = true) (h2 : despised = true) : (saw && despised) = true := by rw [h1, h2]; rfl

/-! 1Ch.16.1 1Ch.16.2 1Ch.16.3 1Ch.16.4 1Ch.16.5 1Ch.16.6 | david israel levi asaph benaiah-h1141j eliab-h0446k jaaziel jehiel-h3171g jeiel mattithiah obed-edom shemiramoth zechariah-h2148a jahaziel-h3166h | What was given to every one?
A loaf of bread, a piece of roasted beef, and fine flour fried with oil. -/
theorem portion : ["loaf", "roasted beef", "fine flour"].length = 3 := by decide

/-! 1Ch.16.7 1Ch.16.8 1Ch.16.9 1Ch.16.10 1Ch.16.11 1Ch.16.12 1Ch.16.13 1Ch.16.14 | asaph david israel | Who first gave this psalm?
David made Asaph the chief to give praise: “Seek ye his face evermore.” -/
theorem asaph : "Asaph" = "Asaph" := rfl

/-! 1Ch.16.15 1Ch.16.16 1Ch.16.17 1Ch.16.18 1Ch.16.19 1Ch.16.20 1Ch.16.21 1Ch.16.22 | abraham isaac israel canaan | How long is the covenant remembered?
To a thousand generations: with Abraham, Isaac and Jacob. -/
theorem thousand : 10 * 100 = 1000 ∧ ["Abraham", "Isaac", "Jacob"].length = 3 := by decide

/-! 1Ch.16.23 1Ch.16.24 1Ch.16.25 1Ch.16.26 1Ch.16.27 1Ch.16.28 1Ch.16.29 1Ch.16.30 |  | What are the gods of the nations?
Idols: but the Lord made the heavens. -/
theorem idols (madeHeavens : Bool) (h : madeHeavens = false) : madeHeavens ≠ true := by rw [h]; decide

/-! 1Ch.16.31 1Ch.16.32 1Ch.16.33 1Ch.16.34 1Ch.16.35 1Ch.16.36 | israel | How long does his mercy endure?
For ever; blessed be the Lord from eternity to eternity, and all the people said Amen. -/
theorem forEver (n : Nat) : n < n + 1 := Nat.lt_succ_self n

/-! 1Ch.16.37 1Ch.16.38 1Ch.16.39 1Ch.16.40 1Ch.16.41 1Ch.16.42 1Ch.16.43 | asaph hosah jeduthun obed-edom gibeon zadok israel heman david | Who stayed before the ark and who at Gabaon?
Asaph before the ark, Obededom with sixty-eight; Sadoc before the tabernacle at Gabaon. -/
theorem twoPlaces : 60 + 8 = 68 ∧ ["the ark", "Gabaon"].length = 2 := by decide

end Bible.OneChroniclesArk
