namespace Bible.OneChroniclesReturn

-- The line of Ephraim to Josue (7:25–27).
def toJosue : List String := ["Rapha", "Reseph", "Thale", "Thaan", "Laadan", "Ammiud", "Elisama", "Nun", "Josue"]

-- The five sons of Benjamin in order (8:1–2).
def benjamin : List String := ["Bale", "Asbel", "Ahara", "Nohaa", "Rapha"]

-- The sons of Saul (8:33, 9:39).
def saulsSons : List String := ["Jonathan", "Melchisua", "Abinadab", "Esbaal"]

-- The six sons of Asel (8:38, 9:44).
def asel : List String := ["Ezricam", "Bochru", "Ismahel", "Saria", "Obdia", "Hanan"]

/-! 1Ch.7.1 1Ch.7.2 1Ch.7.3 1Ch.7.4 1Ch.7.5 | issachar jashub puah shimron tola david ibsam jahmai jeriel rephaiah-h7509i shemuel uzzi-h5813h isshiah-h3449g izrahiah joel-h3100l michael-h4317k obadiah-h5662i | How many valiant men of Issachar?
Twenty-two thousand six hundred of Thola, thirty-six thousand of Ozi, and in all eighty-seven thousand. -/
theorem issachar : ["Thola", "Phua", "Jasub", "Simeron"].length = 4 ∧ 22600 + 36000 < 87000 := by decide

/-! 1Ch.7.6 1Ch.7.7 1Ch.7.8 1Ch.7.9 1Ch.7.10 1Ch.7.11 1Ch.7.12 | becher bela benjamin jediael ezbon-h0675h iri jerimoth-h3406g uzzi-h5813i uzziel-h5816i abijah-h0029k alemeth-h5964h anathoth-h6068h eliezer-h0461i elioenai-h0454i jeremoth joash-h3135g omri-h6018h zemirah ahishahar benjamin-h1144h bilhan-h1092h chenaanah-h3668h ehud-h0164h jeush-h3266h tarshish-h8659i zethan aher huppim-h2650g hushim-h2366g ir shuppim | How many valiant men of Benjamin?
Twenty-two thousand and thirty-four of Bela, twenty thousand two hundred of Bechor, seventeen thousand two hundred of Jadihel. -/
theorem benjaminMen : 22034 + 20200 + 17200 = 59434 := by decide

/-! 1Ch.7.13 | bilhah guni jahzeel jezer naphtali shillem | Who were the sons of Nephtali?
Jasiel, Guni, Jezer and Sellum, sons of Bala. -/
theorem nephtali : ["Jasiel", "Guni", "Jezer", "Sellum"].length = 4 := by decide

/-! 1Ch.7.14 1Ch.7.15 1Ch.7.16 1Ch.7.17 1Ch.7.18 1Ch.7.19 | aramitess asriel-h0844h gilead-h1568h machir manasseh huppim-h2650g maacah-h4601m shuppim zelophehad peresh rakem sheresh ulam bedan abiezer-h0044h hammolecheth husband-of-hammolecheth ishhod mahlah-h4244h ahian aniam likhi shechem-h7928h shemida | What was Salphaad’s portion?
Only daughters; Machir’s line ran through Galaad. -/
theorem salphaad (sons : Nat) (h : sons = 0) : sons = 0 := h

/-! 1Ch.7.20 1Ch.7.21 1Ch.7.22 1Ch.7.23 | bered eleadah ephraim shuthelah tahath-h8480i tahath-h8480j elead ezer-h5829k gath shuthelah-h7803h zabad-h2066h beriah-h1283h | Why was Beria so named?
Because he was born in an evil time of his house, after the men of Geth slew his brothers. -/
theorem beria (mourned : Bool) (h : mourned = true) : mourned = true := h

/-! 1Ch.7.24 1Ch.7.25 1Ch.7.26 1Ch.7.27 | beth-horon-lower beth-horon-upper sheerah uzzen-sheerah rephah resheph tahan telah ammihud elishama ladan joshua nun | How far from Ephraim to Josue?
Through Rapha and eight more to Nun, who had Josue for his son. -/
theorem josue : toJosue.length = 9 ∧ toJosue.getLast? = some "Josue" := by decide

/-! 1Ch.7.28 1Ch.7.29 | bethel gaza gezer naaran shechem beth-shean dor israel joseph manasseh megiddo taanach | What did the sons of Joseph possess?
Bethel and Gazer, Sichem, and by Manasses Bethsan, Thanach, Mageddo and Dor. -/
theorem joseph : ["Bethsan", "Thanach", "Mageddo", "Dor"].length = 4 := by decide

/-! 1Ch.7.30 1Ch.7.31 1Ch.7.32 1Ch.7.33 1Ch.7.34 1Ch.7.35 1Ch.7.36 1Ch.7.37 1Ch.7.38 1Ch.7.39 1Ch.7.40 | asher beriah ishvah ishvi serah birzaith heber malchiel hotham japhlet shomer shua-h7774 ashvath bimhal pasach ahi-h0277h aram-h0758j jehubbah rohgah amal imna shelesh zophah beri harnepher imrah shual suah beera bezer-h1221h hod ithran shamma shilshah ara jephunneh-h3312h pispa arah-h0733g hanniel rizia | How many of Aser for war?
Twenty-six thousand fit for war. -/
theorem aser : ["Jemna", "Jesua", "Jessui", "Baria"].length = 4 ∧ 26 * 1000 = 26000 := by decide

/-! 1Ch.8.1 1Ch.8.2 1Ch.8.3 1Ch.8.4 1Ch.8.5 1Ch.8.6 1Ch.8.7 | ahiram ashbel bela benjamin naaman-h5283g rosh abihud addar gera-h1617i abishua-h0050h ahoah naaman-h5283h gera-h1617g huppim muppim ehud geba manahath-h4506a ahihud ahijah-h0281k gera-h1617j naaman-h5283j uzza-h5798h | How many sons had Benjamin here?
Five, from Bale the firstborn to Rapha the fifth. -/
theorem benjaminFive : benjamin.length = 5 ∧ benjamin.head? = some "Bale" := by decide

/-! 1Ch.8.8 1Ch.8.9 1Ch.8.10 1Ch.8.11 1Ch.8.12 1Ch.8.13 | baara hushim-h2366a moab shaharaim hodesh jobab-h3103j malcam mesha-h4331 zibia jeuz mirmah sachia abitub elpaal eber-h5677i lod misham ono shemed aijalon beriah-h1283i gath shema-h8087i | Who drove out the inhabitants of Geth?
Baria and Sama, heads of their kindreds in Aialon. -/
theorem aialon : ["Baria", "Sama"].length = 2 := by decide

/-! 1Ch.8.14 1Ch.8.15 1Ch.8.16 1Ch.8.17 1Ch.8.18 1Ch.8.19 1Ch.8.20 1Ch.8.21 1Ch.8.22 1Ch.8.23 1Ch.8.24 1Ch.8.25 1Ch.8.26 1Ch.8.27 1Ch.8.28 | ahio-h0283h jeremoth-h3406i shashak arad-h6166b eder-h5738 zebadiah-h2069g beriah-h1283i ishpah joha-h3109g michael-h4317l heber-h2268j hizki meshullam-h4918j zebadiah-h2069h elpaal ishmerai izliah jobab-h3103k jakim-h3356g zabdi-h2067h zichri-h2147h eliel-h0447h elienai zillethai-h6769g adaiah-h5718h beraiah shimei-h8096n shimrath eber-h5677j eliel-h0447i ishpan abdon-h5658i hanan-h2605g zichri-h2147i anthothijah elam-h5867g hananiah-h2608o iphdeiah penuel-h6439i athaliah-h6271h shamsherai shehariah elijah-h0452h jaareshiah jeroham-h3395h zichri-h2147j jerusalem | Where did these heads dwell?
In Jerusalem: the chief fathers of Benjamin. -/
theorem inJerusalem (dwelt : String) (h : dwelt = "Jerusalem") : dwelt = "Jerusalem" := h

/-! 1Ch.8.29 1Ch.8.30 1Ch.8.31 1Ch.8.32 | abiel gibeon maacah-h4601n abdon-h5658j baal-h1168b kish nadab-h5070j zur ahio-h0283i gedor-h1446i zecher jerusalem mikloth shimeah-h8039 | Who dwelt at Gabaon?
Abigabaon and Maacha his wife, with Abdon his firstborn and his brothers. -/
theorem gabaon : ["Abdon", "Sur", "Cia", "Baal", "Nadab", "Gedor", "Ahio", "Zacher", "Macelloth"].length = 9 := by decide

/-! 1Ch.8.33 1Ch.8.34 1Ch.8.35 1Ch.8.36 1Ch.8.37 | abiel abinadab ish-bosheth jonathan kish malchi-shua saul mephibosheth micah-h4318h ahaz-h0271h melech pithon tarea alemeth azmaveth jehoaddah moza zimri-h2174h azel binea eleasah raphah | Who were Saul’s sons?
Jonathan, Melchisua, Abinadab and Esbaal; Meribbaal the son of Jonathan. -/
theorem saul : saulsSons.length = 4 ∧ saulsSons.head? = some "Jonathan" := by decide

/-! 1Ch.8.38 1Ch.8.39 1Ch.8.40 | azel azrikam bocheru hanan ishmael-h3458i obadiah-h5662j sheariah eleasah eliphelet-h0467j jeush-h3266i ulam-h0198h benjamin | How many sons had Asel?
Six; the sons of Ulam were archers, a hundred and fifty sons and grandsons. -/
theorem aselSix : asel.length = 6 ∧ 100 + 50 = 150 := by decide

/-! 1Ch.9.1 1Ch.9.2 1Ch.9.3 1Ch.9.4 1Ch.9.5 1Ch.9.6 | babylon israel judah levi benjamin ephraim jerusalem manasseh ammihud-h5989k bani-h1137i imri omri-h6018i perez uthai asaiah-h6222j shiloh jeuel zerah | Who first dwelt again in their cities?
Israelites, priests, Levites and Nathinites; in Jerusalem of Juda, Benjamin, Ephraim and Manasses; of Zara six hundred and ninety. -/
theorem firstDwellers : ["Israelites", "priests", "Levites", "Nathinites"].length = 4 ∧ 600 + 90 = 690 := by decide

/-! 1Ch.9.7 1Ch.9.8 1Ch.9.9 | benjamin hodaviah-h1938i meshullam-h4918k sallu-h5543d senaah elah-h0425k ibneiah ibnijah jeroham-h3395i meshullam-h4918l michri reuel-h7467h shephatiah-h8203h uzzi-h5813j | How many of Benjamin?
Nine hundred and fifty-six. -/
theorem benjaminReturned : 900 + 56 = 956 := by decide

/-! 1Ch.9.10 1Ch.9.11 1Ch.9.12 1Ch.9.13 | jachin-h3199i jedaiah joiarib azariah-h5838l hilkiah meraioth shallum zadok-h6659i zerahiah adaiah adiel immer-h0564g jahzerah jeroham-h3395j maasai malchijah meshillemith meshullam-h4918m pashhur | How many priests?
A thousand seven hundred and sixty, very strong for the ministry. -/
theorem priests : 1000 + 700 + 60 = 1760 := by decide

/-! 1Ch.9.14 1Ch.9.15 1Ch.9.16 | azrikam-h5840i hashabiah-h2811h hasshub levi merari shemaiah-h8098e asaph-h0623i bakbakkar galal-h1559g heresh mattaniah mica zichri asa-h0609h berechiah-h1296i elkanah-h0511k galal jeduthun-h3038h netophah obadiah-h5662k shemaiah-h8098f | Which Levites dwelt there?
Semeia of Merari, and singers of Asaph and Idithun. -/
theorem levites : ["Semeia", "Bacbacar", "Galal", "Mathania", "Obdia", "Barachia"].length = 6 := by decide

/-! 1Ch.9.17 1Ch.9.18 1Ch.9.19 1Ch.9.20 1Ch.9.21 1Ch.9.22 | ahiman-h0289h akkub shallum-h7967m talmon levi ebiasaph korah kore eleazar phinehas meshelemiah zechariah-h2148a david samuel | How many porters?
Two hundred and twelve, chosen and registered by David and Samuel. -/
theorem porters : 200 + 12 = 212 ∧ ["Sellum", "Accub", "Telmon", "Ahiman"].length = 4 := by decide

/-! 1Ch.9.23 1Ch.9.24 1Ch.9.25 1Ch.9.26 1Ch.9.27 | levi | How were the gates kept?
In four quarters, east, west, north and south, opening the doors in the morning. -/
theorem fourQuarters : ["east", "west", "north", "south"].length = 4 := by decide

/-! 1Ch.9.28 1Ch.9.29 1Ch.9.30 1Ch.9.31 1Ch.9.32 1Ch.9.33 1Ch.9.34 | korah levi mattithiah-h4993g shallum-h7967m kohath sabbath jerusalem | Who prepared the leaves of proposition?
Sons of Caath, new for every sabbath; Mathathias over the fried things. -/
theorem everySabbath (weeks loaves : Nat) (h : loaves = weeks) : loaves = weeks := h

/-! 1Ch.9.35 1Ch.9.36 1Ch.9.37 1Ch.9.38 | abiel gibeon maacah-h4601n abdon-h5658j baal-h1168b kish nadab-h5070j ner zur ahio-h0283i gedor-h1446i mikloth zecher jerusalem shimeah-h8039 | Who dwelt in Gabaon?
Jehiel father of Gabaon, with Maacha, and ten sons from Abdon to Macelloth. -/
theorem jehiel : ["Abdon", "Sur", "Cis", "Baal", "Ner", "Nadab", "Gedor", "Ahio", "Zacharias", "Macelloth"].length = 10 := by decide

/-! 1Ch.9.39 1Ch.9.40 1Ch.9.41 1Ch.9.42 1Ch.9.43 1Ch.9.44 | abiel abinadab ish-bosheth jonathan kish malchi-shua saul mephibosheth micah-h4318h melech pithon tarea ahaz-h0271h alemeth azmaveth jehoaddah moza zimri-h2174h azel binea eleasah raphah azrikam bocheru hanan ishmael-h3458i obadiah-h5662j sheariah | Is Saul’s line repeated?
Yes: the same four sons, the same Meribbaal, and the same six sons of Asel. -/
theorem repeated : saulsSons.length + asel.length = 10 := by decide

end Bible.OneChroniclesReturn
