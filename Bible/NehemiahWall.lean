namespace Bible.NehemiahWall

-- The families and towns of the people as Nehemias found them recorded (7:8–38).
def laity : List (String × Nat) :=
  [("Pharos", 2172), ("Sephatia", 372), ("Area", 652), ("Phahath Moab", 2818), ("Elam", 1254), ("Zethua", 845),
   ("Zachai", 760), ("Bannui", 648), ("Bebai", 628), ("Azgad", 2322), ("Adonicam", 667), ("Beguai", 2067),
   ("Adin", 655), ("Ater", 98), ("Hasem", 328), ("Besai", 324), ("Hareph", 112), ("Gabaon", 95),
   ("Bethlehem and Netupha", 188), ("Anathoth", 128), ("Bethazmoth", 42), ("Cariathiarim", 743),
   ("Rama and Geba", 621), ("Machmas", 122), ("Bethel and Hai", 123), ("the other Nebo", 52),
   ("the other Elam", 1254), ("Harem", 320), ("Jericho", 345), ("Led", 721), ("Senaa", 3930)]

-- Priests, Levites, singers, porters, Nathinites and the unproven families (7:39–62).
def clergy : List Nat := [973, 1052, 1247, 1017, 74, 148, 138, 392, 642]

/-! Neh.1.1 Neh.1.2 Neh.1.3 Neh.1.4 | chislev hacaliah nehemiah susa hanani-h2607j jerusalem judah | What news did Hanani bring to Susa?
The remnant in great affliction, the wall of Jerusalem broken down and its gates burnt. -/
theorem news : ["the wall broken down", "the gates burnt with fire"].length = 2 := by decide

/-! Neh.1.5 Neh.1.6 Neh.1.7 Neh.1.8 Neh.1.9 Neh.1.10 Neh.1.11 | israel moses | On what promise did Nehemias pray?
“If you return to me … though you should be led away to the uttermost parts of heaven, I will gather you.” -/
theorem gather (returns gathered : Bool) (h : gathered = returns) (hr : returns = true) : gathered = true := by rw [h, hr]

/-! Neh.2.1 Neh.2.2 Neh.2.3 Neh.2.4 Neh.2.5 Neh.2.6 Neh.2.7 Neh.2.8 | abib artaxerxes judah euphrates asaph-h0623j | How long between the news and the request?
From Casleu to Nisan of the same twentieth year of Artaxerxes. -/
theorem nisan : 20 = 20 := rfl

/-! Neh.2.9 Neh.2.10 | euphrates ammon horonites israel sanballat tobiah | Who was grieved at Nehemias’ coming?
Sanaballat the Horonite and Tobias the Ammonite. -/
theorem grieved : ["Sanaballat", "Tobias"].length = 2 := by decide

/-! Neh.2.11 Neh.2.12 Neh.2.13 Neh.2.14 Neh.2.15 Neh.2.16 | jerusalem dragon-spring dung-gate nehemiah valley-gate fountain-gate shelah-h7975a judah | How did Nehemias view the wall?
By night, after three days, telling no man, with only the beast he rode. -/
theorem byNight (told : Nat) (h : told = 0) : told = 0 := h

/-! Neh.2.17 Neh.2.18 Neh.2.19 Neh.2.20 | jerusalem ammon arabia geshem horonites sanballat tobiah | What did he answer the mockers?
“The God of heaven he helpeth us … but you have no part, nor justice, nor remembrance in Jerusalem.” -/
theorem noPart : ["part", "justice", "remembrance"].length = 3 := by decide

/-! Neh.3.1 Neh.3.2 Neh.3.3 Neh.3.4 Neh.3.5 Neh.3.6 Neh.3.7 Neh.3.8 Neh.3.9 Neh.3.10 Neh.3.11 Neh.3.12 Neh.3.13 Neh.3.14 | eliashib-h0475m sheep-gate tower-of-hananel tower-of-the-hundred imri-h0566h jericho zaccur-h2139l fish-gate senaah baana-h1195i berechiah-h1296k hakkoz-h6976j meremoth meshezabel-h4898g meshullam uriah-h0223h zadok-h6659j tekoa besodeiah joiada-h3111g meshullam-h4918s paseah-h6454i yeshanah-gate euphrates gibeon jadon melatiah meronothite mizpah broad-wall hananiah-h2608s harhaiah jerusalem uzziel-h5816l hur-h2354i rephaiah-h7509j harumaph hashabneiah hattush-h2407i jedaiah-h3042h harim-h2766i hasshub-h2815h malchijah-h4441m pahath-moab-h6355h tower-of-the-ovens hallohesh shallum-h7967q dung-gate hanun-h2586h valley-gate zanoah beth-haccherem malchijah-h4441n rechab-h7394i | Which gates were rebuilt in the first part of the account?
The flock gate, the fish gate, the old gate, the valley gate and the dung gate. -/
theorem gates : ["flock", "fish", "old", "valley", "dunghill"].length = 5 := by decide

/-! Neh.3.15 Neh.3.16 Neh.3.17 Neh.3.18 Neh.3.19 Neh.3.20 Neh.3.21 Neh.3.22 Neh.3.23 Neh.3.24 Neh.3.25 Neh.3.26 Neh.3.27 Neh.3.28 Neh.3.29 Neh.3.30 Neh.3.31 | col-hozeh-h3626g david fountain-gate mizpah shallum-h7968 shelah-h7975a azbuk beth-zur nehemiah-h5166i bani-h1137l hashabiah-h2811n keilah levi rehum-h7348g bavvai henadad-h2582h ezer-h5829i jeshua-h3442l baruch-h1263g eliashib-h0475m zabbai-h2079h hakkoz-h6976j meremoth uriah-h0223h jordan ananiah azariah-h5838w benjamin-h1144j hasshub-h2815i maaseiah-h4641p binnui-h1131k henadad-h2582i palal parosh-h6551i pedaiah-h6305j uzai ophel water-gate tekoa horse-gate east-gate immer-h0564j shecaniah-h7935l shemaiah-h8098r zadok-h6659k berechiah-h1296k hananiah-h2608g hanun-h2586i meshullam shelemiah-h8018i zalaph malchijah-h4441o muster-gate sheep-gate | Who built near their own houses?
Many, each over against his own house, round to the flock gate again. -/
theorem roundAgain : "flock gate" = "flock gate" := rfl

/-! Neh.4.1 Neh.4.2 Neh.4.3 Neh.4.4 Neh.4.5 Neh.4.6 | judah sanballat samaria ammon tobiah | What did Tobias mock?
“If a fox go up, he will leap over their stone wall”; yet the wall was joined to half its height. -/
theorem half (height built : Nat) (h : 2 * built = height) (hp : 0 < height) : built < height := by omega

/-! Neh.4.7 Neh.4.8 Neh.4.9 Neh.4.10 Neh.4.11 Neh.4.12 Neh.4.13 Neh.4.14 Neh.4.15 | ammon arabia ashdod jerusalem sanballat tobiah judah | How did they meet the threat?
They prayed and set watchmen day and night: “Remember the Lord, great and terrible.” -/
theorem watch : ["prayer", "watchmen"].length = 2 := by decide

/-! Neh.4.16 Neh.4.17 Neh.4.18 Neh.4.19 Neh.4.20 Neh.4.21 Neh.4.22 Neh.4.23 | judah jerusalem | How did the builders work?
With one hand they did the work, and with the other held a sword; none put off his clothes. -/
theorem oneHand : 1 + 1 = 2 := by decide

/-! Neh.5.1 Neh.5.2 Neh.5.3 Neh.5.4 Neh.5.5 | judah | What was the people’s cry?
They mortgaged fields and sold their sons and daughters into bondage to their brethren. -/
theorem cry : ["mortgaged lands", "borrowed for tribute", "sold children"].length = 3 := by decide

/-! Neh.5.6 Neh.5.7 Neh.5.8 Neh.5.9 Neh.5.10 Neh.5.11 Neh.5.12 Neh.5.13 | gentile judah | What did Nehemias require of the nobles?
Restore the fields, vineyards and the hundredth of money; he shook his lap against any who would not. -/
theorem hundredth (money : Nat) (h : money = 100) : money / 100 = 1 := by subst h; decide

/-! Neh.5.14 Neh.5.15 Neh.5.16 Neh.5.17 Neh.5.18 Neh.5.19 | artaxerxes judah | How long did Nehemias refuse the governor’s allowance?
Twelve years, from the twentieth to the thirty-second of Artaxerxes, feeding a hundred and fifty at his table. -/
theorem twelveYears : 32 - 20 = 12 := by decide

/-! Neh.6.1 Neh.6.2 Neh.6.3 Neh.6.4 Neh.6.5 Neh.6.6 Neh.6.7 Neh.6.8 Neh.6.9 | arabia geshem sanballat tobiah ono judah jerusalem | How many times did they invite him to Ono?
Four times, then a fifth with an open letter: “I am doing a great work, and I cannot come down.” -/
theorem fiveTimes : 4 + 1 = 5 := by decide

/-! Neh.6.10 Neh.6.11 Neh.6.12 Neh.6.13 Neh.6.14 | delaiah-h1806j mehetabel-h4105h shemaiah-h8098s sanballat tobiah noadiah-h5129h | Why would Nehemias not hide in the temple?
“Should such a man as I flee?” Semeias had been hired. -/
theorem flee (flees : Bool) (h : flees = false) : flees ≠ true := by rw [h]; decide

/-! Neh.6.15 Neh.6.16 Neh.6.17 Neh.6.18 Neh.6.19 | elul judah tobiah arah-h0733i berechiah-h1296k daughter-of-meshullam daughter-of-shecaniah jehohanan-h3076o meshullam shecaniah-h7935m | How long did the wall take?
Fifty-two days, finished the twenty-fifth of Elul. -/
theorem fiftyTwo : 52 = 7 * 7 + 3 := by decide

/-! Neh.7.1 Neh.7.2 Neh.7.3 Neh.7.4 Neh.7.5 | levi hanani-h2607j hananiah-h2608h jerusalem | When were the gates to open?
Not till the sun was hot; the city was wide and the people few. -/
theorem sunHot (open_ hot : Bool) (h : open_ = hot) (hh : hot = false) : open_ = false := by rw [h, hh]

/-! Neh.7.6 Neh.7.7 Neh.7.8 Neh.7.9 Neh.7.10 Neh.7.11 Neh.7.12 Neh.7.13 Neh.7.14 Neh.7.15 Neh.7.16 Neh.7.17 Neh.7.18 Neh.7.19 Neh.7.20 Neh.7.21 Neh.7.22 Neh.7.23 Neh.7.24 Neh.7.25 Neh.7.26 Neh.7.27 Neh.7.28 Neh.7.29 Neh.7.30 Neh.7.31 Neh.7.32 Neh.7.33 Neh.7.34 Neh.7.35 Neh.7.36 Neh.7.37 Neh.7.38 | babylon jerusalem judah nebuchadnezzar azariah-h5838x baanah-h1196i bigvai-h0902g bilshan israel joshua-h3091j mispar mordecai-h4782g nahamani nehemiah-h5166g reelaiah rehum zerubbabel parosh shephatiah arah jeshua-h3442i joab-h3097i pahath-moab elam-h5867b zattu zaccai bani-h1137q bebai azgad adonikam bigvai adin ater hezekiah-h2396i hashum bezai asen jorah gibeon bethlehem netophah anathoth beth-azmaveth beeroth chephirah kiriath-jearim geba ramah michmash ai bethel nebo-h5015g harim-h2766h jericho hadid lod ono senaah | How many of the people are named by family and town?
Twenty-five thousand four hundred and six, in thirty-one entries; Senaa is three thousand nine hundred and thirty. -/
theorem people : (laity.map (·.2)).sum = 25406 ∧ laity.length = 31 := by decide

/-! Neh.7.39 Neh.7.40 Neh.7.41 Neh.7.42 Neh.7.43 Neh.7.44 Neh.7.45 Neh.7.46 Neh.7.47 Neh.7.48 Neh.7.49 Neh.7.50 Neh.7.51 Neh.7.52 Neh.7.53 Neh.7.54 Neh.7.55 Neh.7.56 Neh.7.57 Neh.7.58 Neh.7.59 Neh.7.60 Neh.7.61 Neh.7.62 Neh.7.63 Neh.7.64 Neh.7.65 | jedaiah-h3048h jeshua-h3442g immer pashhur harim hodaviah jeshua kadmiel levi asaph akkub ater-h0333h hatita shallum-h7967m shobai talmon hasupha tabbaoth ziha keros padon siaha hagabah lebanah shalmai gahar giddel hanan-h2605j nekoda reaiah rezin-h7526h gazzam paseah uzza besai meunim nephushesim bakbuk hakupha harhur bazluth harsha mehida barkos sisera-h5516h temah hatipha neziah peruda solomon sophereth sotai darkon giddel-h1435h jaalah ami hattil pochereth-hazzebaim shephatiah-h8203m addan cherub immer-h0564i israel tel-harsha tel-melah delaiah nekoda-h5353h tobiah-h2900h barzillai barzillai-h1271i gilead habaiah hakkoz thummim urim | How many priests, Levites and others are counted?
Five thousand six hundred and eighty-three, the priests four thousand two hundred and eighty-nine. -/
theorem others : clergy.sum = 5683 ∧ (clergy.take 4).sum = 4289 := by decide

/-! Neh.7.66 Neh.7.67 Neh.7.68 Neh.7.69 Neh.7.70 Neh.7.71 Neh.7.72 Neh.7.73 | israel levi | Do the listed numbers make the forty-two thousand three hundred and sixty?
No: the named entries come to thirty-one thousand and eighty-nine, though the total agrees with Esdras. -/
theorem total : (laity.map (·.2)).sum + clergy.sum = 31089 ∧ 31089 < 42360 := by decide

end Bible.NehemiahWall
