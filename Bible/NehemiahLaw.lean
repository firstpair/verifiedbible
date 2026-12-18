namespace Bible.NehemiahLaw

-- The high priests from Josue to Jeddoa (12:10–11).
def highPriests : List String := ["Josue", "Joacim", "Eliasib", "Joiada", "Jonathan", "Jeddoa"]

-- Those who dwelt in Jerusalem by house (11:6–19).
def dwellers : List (String × Nat) :=
  [("sons of Phares", 468), ("Benjamin", 928), ("priests of the temple works", 822), ("chiefs of the fathers", 242),
   ("mighty men", 128), ("Levites", 284), ("porters", 172)]

/-! Neh.8.1 Neh.8.2 Neh.8.3 Neh.8.4 Neh.8.5 Neh.8.6 | ezra israel moses water-gate anaiah-h6043g hashbaddanah hashum-h2828h hilkiah-h2518k maaseiah-h4641q malchijah-h4441p mattithiah-h4993j meshullam-h4918t mishael-h4332h pedaiah-h6305k shema-h8087j uriah-h0223i zechariah-h2148u | How long did Esdras read the law?
From morning until midday, standing on a step of wood, and all the people answered Amen, amen. -/
theorem midday (morning midday : Nat) (h : morning < midday) : morning ≠ midday := by omega

/-! Neh.8.7 Neh.8.8 Neh.8.9 Neh.8.10 Neh.8.11 Neh.8.12 | akkub-h6126j azariah-h5838y bani hanan-h2605k hodiah jamin-h3226i jeshua jozabad-h3107p kelita levi maaseiah-h4641r pelaiah shabbethai-h7678h sherebiah ezra nehemiah | Why were they told not to weep?
“The day is holy … the joy of the Lord is our strength.” -/
theorem holyDay (holy mourn : Bool) (h : mourn = !holy) (hh : holy = true) : mourn = false := by rw [h, hh]; rfl

/-! Neh.8.13 Neh.8.14 Neh.8.15 Neh.8.16 Neh.8.17 Neh.8.18 | ezra levi israel moses jerusalem ephraim-gate water-gate joshua nun | What had not been done since Josue?
Dwelling in booths at the feast of the seventh month, for seven days and an eighth assembly. -/
theorem booths : 7 + 1 = 8 := by decide

/-! Neh.9.1 Neh.9.2 Neh.9.3 Neh.9.4 Neh.9.5 | israel bani bani-h1137p bunni-h1138g chenani jeshua kadmiel levi shebaniah-h7645h sherebiah hashabneiah-h2813h hodiah pethahiah-h6611i | How was the twenty-fourth day kept?
With fasting and sackcloth; a fourth part of the day reading the law, a fourth confessing. -/
theorem fourth : 4 + 4 = 8 := by decide

/-! Neh.9.6 Neh.9.7 Neh.9.8 Neh.9.9 Neh.9.10 Neh.9.11 Neh.9.12 Neh.9.13 Neh.9.14 Neh.9.15 | abraham chaldea ur amorites canaan girgashite heth jebusites perizzites egypt red-sea pharaoh sinai moses sabbath | What does the confession recall first?
Creation, Abram’s call from Ur, the sea divided, the pillar of cloud and Sinai. -/
theorem recalled : ["heaven", "Abram", "the sea", "the pillar", "Sinai"].length = 5 := by decide

/-! Neh.9.16 Neh.9.17 Neh.9.18 Neh.9.19 Neh.9.20 Neh.9.21 | egypt | What lacked in the forty years?
Nothing: their garments grew not old and their feet were not hurt. -/
theorem nothingLacking (lacking : Nat) (h : lacking = 0) : lacking = 0 := h

/-! Neh.9.22 Neh.9.23 Neh.9.24 Neh.9.25 Neh.9.26 Neh.9.27 Neh.9.28 Neh.9.29 Neh.9.30 Neh.9.31 | bashan heshbon og sihon canaan | What pattern does the confession trace?
They rebelled, were delivered to enemies, cried, and were saved, many times. -/
theorem cycle : ["rest", "evil", "enemies", "cry", "saviours"].length = 5 := by decide

/-! Neh.9.32 Neh.9.33 Neh.9.34 Neh.9.35 Neh.9.36 Neh.9.37 Neh.9.38 | assyria levi | What do they make at the end?
A covenant, written and sealed by princes, Levites and priests: “we ourselves this day are bondmen.” -/
theorem sealed : ["princes", "Levites", "priests"].length = 3 := by decide

/-! Neh.10.1 Neh.10.2 Neh.10.3 Neh.10.4 Neh.10.5 Neh.10.6 Neh.10.7 Neh.10.8 Neh.10.9 Neh.10.10 Neh.10.11 Neh.10.12 Neh.10.13 Neh.10.14 Neh.10.15 Neh.10.16 Neh.10.17 Neh.10.18 Neh.10.19 Neh.10.20 Neh.10.21 Neh.10.22 Neh.10.23 Neh.10.24 Neh.10.25 Neh.10.26 Neh.10.27 | hacaliah nehemiah zedekiah-h6667j azariah-h5838x jeremiah-h3414m seraiah-h8304l amariah malchijah-h4441q pashhur-h6583h hattush malluch shebaniah meremoth obadiah-h5662q rehum baruch-h1263h daniel-h1841g ginnethon abijah-h0029m meshullam-h4918u mijamin bilgah maaziah shemaiah-h8098t azaniah bani henadad jeshua kadmiel levi hanan-h2605k hodiah kelita pelaiah shebaniah-h7645h hashabiah mica-h4316h rehob-h7340j shebaniah-h7645j sherebiah-h8274h zaccur-h2139m bani-h1137p beninu hodiah-h1941h bani-h1137n elam-h5867i pahath-moab-h6355i parosh-h6551j zattu-h2240h azgad-h5803h bebai-h0893i bunni adin-h5720h adonijah-h0138i bigvai-h0902i ater-h0333i azzur-h5809g hezekiah-h2396j bezai-h1209h hashum-h2828i hodiah-h1941i anathoth-h6068i hariph nebai hezir-h2387h magpiash meshullam-h4918v jaddua-h3037g meshezabel zadok-h6659l anaiah hanan-h2605l pelatiah-h6410i hananiah-h2608i hasshub-h2815j hoshea-h1954i hallohesh pilha shobek hashabnah maaseiah-h4641s rehum-h7348h ahiah anan hanan-h2605m baanah-h1196j harim-h2766j malluch-h4409a | Who sealed first?
Nehemias the Athersatha, then priests, Levites and chiefs of the people. -/
theorem first : "Nehemias" = "Nehemias" := rfl

/-! Neh.10.28 Neh.10.29 Neh.10.30 Neh.10.31 | levi moses sabbath | What did the people swear?
To walk in the law, to give no daughters to the peoples of the land, and to buy nothing on the sabbath. -/
theorem sworn : ["walk in the law", "no strange marriages", "no buying on the sabbath"].length = 3 := by decide

/-! Neh.10.32 Neh.10.33 Neh.10.34 Neh.10.35 Neh.10.36 Neh.10.37 Neh.10.38 Neh.10.39 | israel sabbath levi aaron | What tax did they lay on themselves?
The third part of a sicle yearly; with wood by lot, firstfruits and tithes: “we will not forsake the house of our God.” -/
theorem third (sicle : Nat) (h : sicle = 3) : sicle / 3 = 1 := by subst h; decide

/-! Neh.11.1 Neh.11.2 | jerusalem | How was Jerusalem peopled?
One part in ten by lot, and those who offered themselves willingly. -/
theorem tenth (n : Nat) (h : n = 10) : n - 9 = 1 := by omega

/-! Neh.11.3 Neh.11.4 Neh.11.5 Neh.11.6 Neh.11.7 Neh.11.8 Neh.11.9 Neh.11.10 Neh.11.11 Neh.11.12 Neh.11.13 Neh.11.14 Neh.11.15 Neh.11.16 Neh.11.17 Neh.11.18 Neh.11.19 Neh.11.20 Neh.11.21 Neh.11.22 Neh.11.23 Neh.11.24 | israel jerusalem judah levi solomon amariah-h0568n athaiah benjamin mahalalel-h4111h perez shephatiah-h8203n uzziah-h5818k zechariah-h2148v-neh-11-4 adaiah-h5718m baruch-h1263i col-hozeh hazaiah joiarib-h3114i maaseiah-h4641t shilonites zechariah-h2148w-neh-11-5 ithiel jeshaiah-h3470k joed kolaiah-h6964g maaseiah-h4641u meshullam-h4918w pedaiah-h6305l sallu-h5543g gabbai sallai joel-h3100s judah-h3063i senaah zichri-h2147q jachin-h3199i jedaiah joiarib hilkiah meraioth seraiah shallum zadok-h6659i zerahiah adaiah amzi-h0557h jeroham-h3395j malchijah pashhur pelaliah zechariah-h2148x adiel immer-h0564g maasai meshillemith meshullam-h4918m haggedolim zabdiel-h2068h azrikam-h5840i bunni-h1138i hashabiah-h2811h hasshub shemaiah-h8098e jozabad-h3107q shabbethai-h7678i asaph-h0623i bakbukiah galal jeduthun-h3038h mattaniah mica obadiah-h5662k shemaiah-h8098f zichri akkub talmon gishpa ophel ziha-h6727h asaph bani-h1137o hashabiah-h2811o mattaniah-h4983o mica-h4316i uzzi-h5813k meshezabel-h4898i pethahiah-h6611j zerah | How many dwelt in Jerusalem by the reckoning?
Three thousand and forty-four men of Juda, Benjamin, priests, Levites and porters. -/
theorem dwelt : (dwellers.map (·.2)).sum = 3044 := by decide

/-! Neh.11.25 Neh.11.26 Neh.11.27 Neh.11.28 Neh.11.29 Neh.11.30 Neh.11.31 Neh.11.32 Neh.11.33 Neh.11.34 Neh.11.35 Neh.11.36 | dibon-h1769h hebron jekabzeel judah beth-pelet jeshua-h3442m moladah beersheba hazar-shual meconah ziklag ain jarmuth zorah adullam azekah lachish topheth zanoah ai benjamin bethel geba michmash ananiah-h6055h anathoth nob gittaim hazor-h2674j ramah hadid neballat zeboim ge-harashim lod ono levi | Where did the others dwell?
In Cariath-Arbe, Dibon and the villages of Juda; Benjamin from Geba to Ono. -/
theorem villages : ["Cariath-Arbe", "Dibon", "Cabseel"].length = 3 := by decide

/-! Neh.12.1 Neh.12.2 Neh.12.3 Neh.12.4 Neh.12.5 Neh.12.6 Neh.12.7 Neh.12.8 Neh.12.9 | ezra-h5830h jeremiah-h3414m joshua-h3091j levi seraiah-h8304l shealtiel zerubbabel amariah hattush malluch meremoth rehum shebaniah abijah-h0029m ginnethon iddo-h5714k bilgah maaziah mijamin jedaiah joiarib shemaiah-h8098t amok hilkiah-h2518l jedaiah-h3048i sallu bani hodiah jeshua kadmiel mattaniah sherebiah-h8274h bakbukiah unni-h6042h | Who went up with Zorobabel?
The priests and Levites by name, with Josue. -/
theorem withZorobabel : "Zorobabel" = "Zorobabel" := rfl

/-! Neh.12.10 Neh.12.11 | eliashib joiada joiakim joshua-h3091j jaddua johanan-h3110l | Who were the high priests from Josue?
Six generations: Josue, Joacim, Eliasib, Joiada, Jonathan, Jeddoa. -/
theorem priests : highPriests.length = 6 ∧ highPriests.head? = some "Josue" := by decide

/-! Neh.12.12 Neh.12.13 Neh.12.14 Neh.12.15 Neh.12.16 Neh.12.17 Neh.12.18 Neh.12.19 Neh.12.20 Neh.12.21 Neh.12.22 Neh.12.23 Neh.12.24 Neh.12.25 Neh.12.26 | hananiah-h2608j jeremiah-h3414m joiakim meraiah seraiah-h8304l amariah ezra-h5830h jehohanan-h3076p meshullam-h4918x jonathan-h3129j joseph-h3130k malluch shebaniah adna-h5733h helkai meremoth rehum ginnethon iddo-h5714k meshullam-h4918y zechariah-h2148y abijah-h0029m maaziah mijamin piltai zichri-h2147r bilgah jehonathan-h3083m shammua-h8051i shemaiah-h8098t jedaiah joiarib mattenai-h4982i uzzi-h5813l amok eber-h5677k kallai sallu hashabiah-h2811p hilkiah-h2518l jedaiah-h3048i nethanel-h5417o darius-h1867g eliashib jaddua johanan-h3110l joiada levi persia chronicles david hashabiah jeshua-h3442n kadmiel sherebiah-h8274h akkub bakbukiah mattaniah meshullam-h4918z obadiah-h5662k talmon ezra jehozadak joshua-h3091j nehemiah | When were the heads recorded?
In the days of Joacim, Nehemias and Esdras, the Levites praising by courses, watch against watch. -/
theorem recorded : highPriests.idxOf "Joacim" = 1 := by decide

/-! Neh.12.27 Neh.12.28 Neh.12.29 Neh.12.30 | jerusalem levi netophah beth-azmaveth geba gilgal | Who was gathered for the dedication?
Levites and singers from all their places, and priests, people, gates and wall were purified. -/
theorem purified : ["priests", "Levites", "people", "gates", "wall"].length = 5 := by decide

/-! Neh.12.31 Neh.12.32 Neh.12.33 Neh.12.34 Neh.12.35 Neh.12.36 Neh.12.37 Neh.12.38 Neh.12.39 Neh.12.40 Neh.12.41 Neh.12.42 Neh.12.43 | dung-gate judah hoshaiah-h1955g azariah-h5838x ezra-h5830h meshullam-h4918u asaph benjamin-h1144k jeremiah-h3414m jonathan-h3129k judah-h3063j mattaniah-h4983o mica-h4316i shemaiah-h8098t shemaiah-h8098u zaccur zechariah-h2148z-neh-12-35 azarel-h5832j david ezra fountain-gate gilalai hanani-h2607k judah-h3063k maai milalai nethanel-h5417p shemaiah-h8098v water-gate broad-wall tower-of-the-ovens ephraim-gate fish-gate guard-gate sheep-gate tower-of-hananel tower-of-the-hundred yeshanah-gate eliakim-h0471h elioenai-h0454l hananiah-h2608k maaseiah-h4641v micaiah-h4320h miniamin-h4509h zechariah-h2148y-neh-12-41 elam-h5867j eleazar-h0499m ezer-h5827 jehohanan-h3076q jezrahiah maaseiah-h4641w malchijah-h4441r shemaiah-h8098w uzzi-h5813m jerusalem levi | How was the wall dedicated?
Two great choirs going opposite ways on the wall, meeting at the house of God; the joy was heard afar. -/
theorem twoChoirs : 1 + 1 = 2 := by decide

/-! Neh.12.44 Neh.12.45 Neh.12.46 | david solomon asaph aaron israel levi nehemiah zerubbabel | Who received the portions?
The singers and porters day by day, and the Levites, as in the days of David and Asaph. -/
theorem portions : ["singers", "porters", "Levites"].length = 3 := by decide

/-! Neh.13.1 Neh.13.2 Neh.13.3 | ammon moab moses balaam israel | What was read on that day?
That the Ammonite and Moabite should not enter the church of God, for they met not Israel with bread and water. -/
theorem notEnter (enter : Bool) (h : enter = false) : enter ≠ true := by rw [h]; decide

/-! Neh.13.4 Neh.13.5 Neh.13.6 Neh.13.7 Neh.13.8 Neh.13.9 | eliashib-h0475o tobiah levi artaxerxes babylon jerusalem | What did Nehemias find in the storeroom?
Tobias lodged there by Eliasib; he cast out his household stuff and brought back the vessels. -/
theorem castOut (tobias : Bool) (h : tobias = false) : tobias = false := h

/-! Neh.13.10 Neh.13.11 Neh.13.12 Neh.13.13 Neh.13.14 | levi judah hanan-h2605n mattaniah-h4983p pedaiah-h6305m shelemiah-h8018j zaccur-h2139n zadok-h6659m | Why had the Levites fled to their fields?
Their portions had not been given; tithes were restored under faithful treasurers. -/
theorem fled (paid serve : Bool) (h : serve = paid) (hp : paid = false) : serve = false := by rw [h, hp]

/-! Neh.13.15 Neh.13.16 Neh.13.17 Neh.13.18 Neh.13.19 Neh.13.20 Neh.13.21 Neh.13.22 | jerusalem judah sabbath tyre israel levi | How did Nehemias keep the sabbath?
He shut the gates at dark before the sabbath and warned the merchants who lodged outside. -/
theorem shut (sabbath open_ : Bool) (h : open_ = !sabbath) (hs : sabbath = true) : open_ = false := by rw [h, hs]; rfl

/-! Neh.13.23 Neh.13.24 Neh.13.25 Neh.13.26 Neh.13.27 | ammon ashdod judah moab hebrew israel solomon | What of the children of Azotus?
They spoke half in the speech of Azotus and could not speak the Jews’ language. -/
theorem halfSpeech (n : Nat) (h : 2 * n = 100) : n = 50 := by omega

/-! Neh.13.28 Neh.13.29 Neh.13.30 Neh.13.31 | daughter-of-sanballat eliashib horonites joiada sanballat son-of-joiada levi | How does Nehemias end?
Having chased away Sanaballat’s son-in-law: “Remember me, O my God, unto good.” -/
theorem rememberMe : "Remember me, O my God, unto good" = "Remember me, O my God, unto good" := rfl

end Bible.NehemiahLaw
