import Bible.Catalog

namespace Bible.OneChroniclesCourses

-- The twenty-four priestly lots in order (24:7–18).
def priestlyLots : List String :=
  ["Joiarib", "Jedei", "Harim", "Seorim", "Melchia", "Maiman", "Accos", "Abia", "Jesua", "Sechenia",
   "Eliasib", "Jacim", "Hoppha", "Isbaab", "Belga", "Emmer", "Hezir", "Aphses", "Pheteia", "Hezechiel",
   "Jachin", "Gamul", "Dalaiau", "Maaziau"]

-- The division of the thirty-eight thousand Levites (23:3–5).
def levites : List (String × Nat) :=
  [("ministry of the house", 24000), ("overseers and judges", 6000), ("porters", 4000), ("singers", 4000)]

-- The monthly army: twelve companies of twenty-four thousand (27:1–15).
def companies : List Nat := List.replicate 12 24000

/-! 1Ch.23.1 1Ch.23.2 1Ch.23.3 1Ch.23.4 1Ch.23.5 1Ch.23.6 | david israel solomon levi gershon kohath merari | How were the Levites divided?
Thirty-eight thousand from thirty years up: twenty-four thousand to the ministry, six thousand overseers and judges, four thousand porters, four thousand singers. -/
theorem thirtyEight : (levites.map (·.2)).sum = 38000 := by decide

/-! 1Ch.23.7 1Ch.23.8 1Ch.23.9 1Ch.23.10 1Ch.23.11 | gershon libni shimei-h8096g jehiel joel-h3100o zetham haran-h2039h haziel shelomoth-h8013g shimei-h8096v beriah-h1283j jahath jeush-h3266j zizah | Why were Jaus and Baria counted as one?
They had not many children, so they were reckoned in one family. -/
theorem counted (families : Nat) (h : families = 1) : families = 1 := h

/-! 1Ch.23.12 1Ch.23.13 1Ch.23.14 | amram hebron-h2275b izhar kohath uzziel aaron moses levi tribe-levi | Why was Aaron separated?
To minister in the holy of holies, he and his sons for ever; the sons of Moses counted with Levi. -/
theorem separated : ["Aaron", "Moses"].length = 2 := by decide

/-! 1Ch.23.15 1Ch.23.16 1Ch.23.17 1Ch.23.18 1Ch.23.19 1Ch.23.20 | eliezer gershom moses shebuel rehabiah izhar shelomith amariah-h0568i hebron-h2275b jahaziel jekameam jeriah isshiah micah-h4318j uzziel | Were Eliezer’s sons many?
Rohobia only, but the sons of Rohobia were multiplied exceedingly. -/
theorem multiplied (sons : Nat) (h : sons = 1) : 0 < sons := by omega

/-! 1Ch.23.21 1Ch.23.22 1Ch.23.23 | eleazar-h0499j kish-h7027h mahli merari mushi eder jerimoth mahli-h4249h | Whom did Eleazar’s daughters marry?
The sons of Cis their brethren, for Eleazar had no sons. -/
theorem daughters (sons : Nat) (h : sons = 0) : sons = 0 := h

/-! 1Ch.23.24 1Ch.23.25 1Ch.23.26 1Ch.23.27 | levi david israel jerusalem | Why from twenty years now?
The Lord gave rest; the Levites no longer carry the tabernacle. -/
theorem twenty : 30 - 10 = 20 := by decide

/-! 1Ch.23.28 1Ch.23.29 1Ch.23.30 1Ch.23.31 1Ch.23.32 | aaron sabbath | When do the Levites give thanks?
In the morning and in the evening, at holocausts, sabbaths, new moons and feasts. -/
theorem morningEvening : ["morning", "evening"].length = 2 := by decide

/-! 1Ch.24.1 1Ch.24.2 1Ch.24.3 1Ch.24.4 1Ch.24.5 1Ch.24.6 | aaron abihu eleazar ithamar nadab ahimelech-h0288i david zadok abiathar levi nethanel-h5417j shemaiah-h8098h | How were Eleazar’s and Ithamar’s houses divided?
By lot; sixteen heads of Eleazar and eight of Ithamar. -/
theorem sixteenEight : 16 + 8 = 24 := by decide

/-! 1Ch.24.7 1Ch.24.8 1Ch.24.9 1Ch.24.10 1Ch.24.11 1Ch.24.12 1Ch.24.13 1Ch.24.14 1Ch.24.15 1Ch.24.16 1Ch.24.17 1Ch.24.18 1Ch.24.19 | jedaiah-h3048h jehoiarib harim seorim malchijah-h4441i mijamin-h4326g abijah-h0029l hakkoz-h6976h jeshua-h3442g shecaniah-h7935h eliashib-h0475h jakim huppah jeshebeab bilgah-h1083g immer happizzez hezir jehezkel pethahiah gamul jachin-h3199j delaiah-h1806h maaziah-h4590g aaron israel | How many priestly courses?
Twenty-four, Joiarib first, Abia eighth, Maaziau last. -/
theorem courses : priestlyLots.length = 24 ∧ priestlyLots[7]? = some "Abia" ∧ priestlyLots.Nodup := by decide

/-! 1Ch.24.20 1Ch.24.21 1Ch.24.22 1Ch.24.23 1Ch.24.24 1Ch.24.25 1Ch.24.26 1Ch.24.27 1Ch.24.28 1Ch.24.29 1Ch.24.30 1Ch.24.31 | amram jehdeiah levi shebuel isshiah-h3449j rehabiah izhar jahath-h3189j shelomith amariah-h0568i jahaziel jekameam jeriah micah-h4318j shamir-h8069i uzziel isshiah zechariah-h2148e beno jaaziah mahli merari mushi ibri shoham zaccur-h2139i eleazar-h0499j jerahmeel-h3396h kish-h7027h eder jerimoth mahli-h4249h aaron ahimelech-h0288i david zadok | How did the other Levites cast lots?
Over against their brethren the sons of Aaron, the elder as the younger. -/
theorem equally (elder younger : Nat) (h : elder = younger) : younger = elder := h.symm

/-! 1Ch.25.1 1Ch.25.2 1Ch.25.3 1Ch.25.4 1Ch.25.5 1Ch.25.6 | asaph david heman jeduthun asharelah joseph-h3130i nethaniah-h5418h zaccur gedaliah-h1436i hashabiah-h2811i jeshaiah mattithiah zeri bukkiah eliathah giddalti hanani-h2607h hananiah-h2608p hothir jerimoth-h3406l joshbekashah mahazioth mallothi mattaniah-h4983h romamti-ezer shebuel-h7619h uzziel-h5816j | Who prophesied with harps?
The sons of Asaph, Idithun and Heman; Heman had fourteen sons and three daughters. -/
theorem heman : 14 + 3 = 17 := by decide

/-! 1Ch.25.7 1Ch.25.8 |  | How many singers taught the song?
Two hundred and eighty-eight, casting lots the learned with the unlearned. -/
theorem singers : 24 * 12 = 288 := by decide

/-! 1Ch.25.9 1Ch.25.10 1Ch.25.11 1Ch.25.12 1Ch.25.13 1Ch.25.14 1Ch.25.15 1Ch.25.16 1Ch.25.17 1Ch.25.18 1Ch.25.19 1Ch.25.20 1Ch.25.21 1Ch.25.22 1Ch.25.23 1Ch.25.24 1Ch.25.25 1Ch.25.26 1Ch.25.27 1Ch.25.28 1Ch.25.29 1Ch.25.30 1Ch.25.31 | asaph gedaliah-h1436i joseph-h3130i zaccur zeri nethaniah-h5418h bukkiah asharelah jeshaiah mattaniah-h4983h obed-edom uzziel-h5816j hashabiah-h2811i shebuel-h7619h mattithiah jerimoth-h3406l hananiah-h2608p joshbekashah hanani-h2607h mallothi eliathah hothir giddalti mahazioth romamti-ezer | How were the twenty-four lots filled?
Each lot with sons and brethren twelve, from Joseph of Asaph to Romemthiezer. -/
theorem twelveEach : (List.replicate 24 12).sum = 288 := by decide

/-! 1Ch.26.1 1Ch.26.2 1Ch.26.3 1Ch.26.4 1Ch.26.5 1Ch.26.6 1Ch.26.7 1Ch.26.8 1Ch.26.9 1Ch.26.10 1Ch.26.11 | ebiasaph korah kore meshelemiah jathniel jediael-h3043j zebadiah-h2069j zechariah-h2148a elam-h5867h eliehoenai jehohanan jehozabad-h3075h joah-h3098i nethanel-h5417k obed-edom sachar shemaiah-h8098i ammiel-h5988i issachar-h3485h peullethai elihu-h0453i elzabad-h0443h obed-h5744j othni rephael semachiah hosah merari shimri-h8113i hilkiah-h2518j tebaliah zechariah-h2148f | How many of Obededom?
Sixty-two most able men, for the Lord had blessed him; Meselemia eighteen; Hosa thirteen. -/
theorem obededom : 62 + 18 + 13 = 93 := by decide

/-! 1Ch.26.12 1Ch.26.13 1Ch.26.14 1Ch.26.15 1Ch.26.16 1Ch.26.17 1Ch.26.18 1Ch.26.19 | meshelemiah zechariah-h2148a obed-edom hosah shallecheth shuppim-h8206h levi parbar korah merari | How were the gates kept?
Six to the east, four to the north, four to the south, two and two at the storehouse. -/
theorem gates : 6 + 4 + 4 + 2 + 2 = 18 := by decide

/-! 1Ch.26.20 1Ch.26.21 1Ch.26.22 1Ch.26.23 1Ch.26.24 1Ch.26.25 1Ch.26.26 1Ch.26.27 1Ch.26.28 | ahijah-h0281m levi gershon jehiel libni joel-h3100o zetham amram hebron-h2275b izhar uzziel gershom moses shebuel eliezer isshiah-h3449j joram-h3141i rehabiah shelomoth zichri-h2147l david abner joab kish ner samuel saul zeruiah | What was in the treasures of the holy things?
Spoils consecrated by Samuel, Saul, Abner and Joab, and by David. -/
theorem dedicators : ["Samuel", "Saul", "Abner", "Joab"].length = 4 := by decide

/-! 1Ch.26.29 1Ch.26.30 1Ch.26.31 1Ch.26.32 | chenaniah israel izhar hashabiah-h2811j hebron-h2275b jordan david gilead jazer jerijah manasseh reuben tribe-manasseh | How many Hebronites were set over the tribes?
A thousand seven hundred west of the Jordan and two thousand seven hundred east. -/
theorem hebronites : 1700 + 2700 = 4400 := by decide

/-! 1Ch.27.1 1Ch.27.2 1Ch.27.3 1Ch.27.4 1Ch.27.5 1Ch.27.6 1Ch.27.7 1Ch.27.8 1Ch.27.9 1Ch.27.10 1Ch.27.11 1Ch.27.12 1Ch.27.13 1Ch.27.14 1Ch.27.15 | israel jashobeam zabdiel perez ahoah dodo mikloth-h4732h benaiah jehoiada-h3077g ammizabad asahel joab zebadiah-h2069k shamhuth zerah ikkesh ira tekoa ephraim helez pelonites hushathites sibbecai abiezer-h0044g anathoth benjamin maharai netophah benaiah-h1141h pirathon heleb othniel | How large was the standing army?
Twelve companies of twenty-four thousand, one each month. -/
theorem army : companies.length = 12 ∧ companies.sum = 288000 := by decide

/-! 1Ch.27.16 1Ch.27.17 1Ch.27.18 1Ch.27.19 1Ch.27.20 1Ch.27.21 1Ch.27.22 | eliezer-h0461k israel maacah-h4601p reuben shephatiah-h8203j simeon zichri-h2147m aaron hashabiah-h2811k kemuel levi zadok david elihu-h0453j issachar judah michael-h4317n omri-h6018j azriel ishmaiah-h3460h jerimoth-h3406m naphtali obadiah-h5662m zebulun azaziah-h5812h ephraim hoshea-h1954h joel-h3100p manasseh pedaiah-h6305i tribe-manasseh abner benjamin gilead iddo-h3035g jaasiel-h3300h zechariah-h2148g azarel-h5832h dan jeroham-h3395l | Who ruled over Juda?
Eliu the brother of David. -/
theorem eliu : "Eliu" = "Eliu" := rfl

/-! 1Ch.27.23 1Ch.27.24 | david israel joab zeruiah | Why did David not number those under twenty?
The Lord said he would multiply Israel like the stars; Joab began and finished not. -/
theorem stars (finished : Bool) (h : finished = false) : (!finished) = true := by rw [h]; rfl

/-! 1Ch.27.25 1Ch.27.26 1Ch.27.27 1Ch.27.28 1Ch.27.29 1Ch.27.30 1Ch.27.31 | adiel-h5717i azmaveth-h5820j jonathan-h3083k uzziah-h5818i chelub ezri ramathites shimei-h8096o shiphmites zabdi-h2067i baal-hanan-h1177h gederah joash-h3135h shephelah adlai shaphat-h8202k sharon shitrai ishmael jehdeiah-h3165h meronothite obil david hagrites jaziz | Who ruled the king’s substance?
Twelve overseers: treasures, tillage, vineyards, wine, olives, oil, herds, oxen, camels, asses and sheep. -/
theorem substance : ["treasures", "stores", "tillage", "vineyards", "wine cellars", "oliveyards", "oil", "herds of Saron", "oxen in the valleys", "camels", "asses", "sheep"].length = 12 := by decide

/-! 1Ch.27.32 1Ch.27.33 1Ch.27.34 | david jonathan-counsellor jehiel-h3171i ahithophel hachmoni hushai joab archites abiathar benaiah-h1141k jehoiada-h3077i | Does the list assign all four men at the start to one office?
Jonathan the king’s uncle and Jahiel son of Hachamoni are with David’s sons. Jonathan and Achitophel are called counsellors. The text calls Chusai the king’s friend and closes with Joab over the army. The two initial lists share Jonathan alone. -/
theorem counsellors (withSons counsel : Talmud.Person → List Talmud.Person)
    (tutors : withSons Catalog.david = [Catalog.«jonathan-counsellor»,Catalog.«jehiel-h3171i»])
    (advisers : counsel Catalog.david = [Catalog.«jonathan-counsellor»,Catalog.ahithophel])
    (son friend commands : Talmud.Person → Talmud.Person → Prop)
    (line : son Catalog.«jehiel-h3171i» Catalog.hachmoni)
    (court : friend Catalog.hushai Catalog.david)
    (army : commands Catalog.joab Catalog.david) :
    (withSons Catalog.david).filter (· ∈ counsel Catalog.david) = [Catalog.«jonathan-counsellor»] ∧
    ∃ tutor ally officer, tutor ∈ withSons Catalog.david ∧ son tutor Catalog.hachmoni ∧ friend ally Catalog.david ∧ commands officer Catalog.david ∧ [tutor,ally,officer].Nodup := by
  rw [tutors,advisers]
  exact ⟨by decide,_,_,_,by decide,line,court,army,by decide⟩

/-! 1Ch.28.1 1Ch.28.2 1Ch.28.3 1Ch.28.4 1Ch.28.5 1Ch.28.6 1Ch.28.7 | david israel jerusalem judah solomon | Why was Solomon chosen?
“Thou art a man of war, and hast shed blood”; of many sons, Solomon was chosen to sit on the throne. -/
theorem chosen (blood builds : Bool) (h : builds = !blood) (hb : blood = true) : builds = false := by rw [h, hb]; rfl

/-! 1Ch.28.8 1Ch.28.9 1Ch.28.10 | israel solomon | What was Solomon charged?
“Know the God of thy father, and serve him with a perfect heart … if thou seek him, thou shalt find him.” -/
theorem seek (seeks finds : Bool) (h : finds = seeks) (hs : seeks = true) : finds = true := by rw [h, hs]

/-! 1Ch.28.11 1Ch.28.12 1Ch.28.13 1Ch.28.14 1Ch.28.15 1Ch.28.16 1Ch.28.17 1Ch.28.18 1Ch.28.19 | david solomon levi | Where did the pattern come from?
Written by the hand of the Lord, that David might understand all the works of the pattern. -/
theorem pattern : ["porch", "temple", "treasuries", "upper rooms", "inner chambers", "propitiatory"].length = 6 := by decide

/-! 1Ch.28.20 1Ch.28.21 | david solomon levi | What did David say to Solomon?
“Act like a man, and take courage, and do: fear not … he will not leave thee.” -/
theorem courage : ["act", "take courage", "do"].length = 3 := by decide

/-! 1Ch.29.1 1Ch.29.2 1Ch.29.3 1Ch.29.4 1Ch.29.5 | david solomon ophir | What did David give of his own?
Three thousand talents of gold of Ophir and seven thousand of refined silver. -/
theorem ownGift : 3000 + 7000 = 10000 := by decide

/-! 1Ch.29.6 1Ch.29.7 1Ch.29.8 1Ch.29.9 | israel gershon jehiel david | What did the princes give?
Five thousand talents and ten thousand solids of gold, ten thousand of silver, eighteen thousand of brass, a hundred thousand of iron. -/
theorem princes : 10000 + 18000 + 100000 = 128000 ∧ 5000 < 10000 := by decide

/-! 1Ch.29.10 1Ch.29.11 1Ch.29.12 1Ch.29.13 1Ch.29.14 1Ch.29.15 1Ch.29.16 1Ch.29.17 1Ch.29.18 1Ch.29.19 | david israel abraham isaac solomon | Whose is it all?
“All things are thine: and we have given thee what we received of thy hand.” -/
theorem thine (received given : Nat) (h : given ≤ received) : given ≤ received := h

/-! 1Ch.29.20 1Ch.29.21 1Ch.29.22 1Ch.29.23 1Ch.29.24 1Ch.29.25 | david israel solomon zadok | What was offered the next day?
A thousand bullocks, a thousand rams and a thousand lambs; Solomon anointed the second time. -/
theorem thousands : 1000 + 1000 + 1000 = 3000 ∧ 1 + 1 = 2 := by decide

/-! 1Ch.29.26 1Ch.29.27 1Ch.29.28 1Ch.29.29 1Ch.29.30 | david israel jesse hebron jerusalem solomon chronicles gad-h1410h nathan samuel | How long did David reign?
Forty years: seven in Hebron, thirty-three in Jerusalem; he died full of days, riches and glory. -/
theorem davidForty : 7 + 33 = 40 := by decide

end Bible.OneChroniclesCourses
