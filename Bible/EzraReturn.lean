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

/-! Ezr.1.1 Ezr.1.2 Ezr.1.3 Ezr.1.4 | cyrus jeremiah persia jerusalem judah israel | What did Cyrus proclaim?
That the God of heaven charged him to build a house in Jerusalem: let any of his people go up, and the rest help him. -/
theorem goUp (ofPeople goes : Bool) (h : goes = ofPeople) (hp : ofPeople = true) : goes = true := by rw [h, hp]

/-! Ezr.1.5 Ezr.1.6 Ezr.1.7 Ezr.1.8 | benjamin jerusalem judah levi cyrus nebuchadnezzar mithredath persia zerubbabel | Who rose up to go?
Everyone whose spirit God had raised; Mithridates counted the vessels to Sassabasar. -/
theorem raised : ["Juda", "Benjamin", "priests", "Levites"].length = 4 := by decide

/-! Ezr.1.9 Ezr.1.10 Ezr.1.11 | babylon jerusalem zerubbabel | Do the listed vessels make the five thousand four hundred?
No: the items named come to two thousand four hundred and ninety-nine, short of the total the verse gives. -/
theorem vesselsCount : (vessels.map (·.2)).sum = 2499 ∧ (vessels.map (·.2)).sum < 5400 := by decide

/-! Ezr.2.1 Ezr.2.2 | babylon jerusalem judah nebuchadnezzar baanah-h1196i bigvai-h0902g bilshan israel joshua-h3091j mispar mordecai-h4782g nehemiah-h5166g reelaiah rehum seraiah-h8304l zerubbabel | Who led the return?
Zorobabel, Josue and nine more heads: eleven names. -/
theorem leaders : ["Zorobabel", "Josue", "Nehemia", "Saraia", "Rahelaia", "Mardochai", "Belsan", "Mesphar", "Beguai", "Rehum", "Baana"].length = 11 := by decide

/-! Ezr.2.3 Ezr.2.4 Ezr.2.5 Ezr.2.6 Ezr.2.7 Ezr.2.8 Ezr.2.9 Ezr.2.10 Ezr.2.11 Ezr.2.12 Ezr.2.13 Ezr.2.14 Ezr.2.15 Ezr.2.16 Ezr.2.17 Ezr.2.18 Ezr.2.19 Ezr.2.20 Ezr.2.21 Ezr.2.22 Ezr.2.23 Ezr.2.24 Ezr.2.25 Ezr.2.26 Ezr.2.27 Ezr.2.28 Ezr.2.29 Ezr.2.30 Ezr.2.31 Ezr.2.32 Ezr.2.33 Ezr.2.34 Ezr.2.35 | parosh shephatiah arah jeshua-h3442i joab-h3097i pahath-moab elam-h5867b zattu zaccai bani-h1137q bebai azgad adonikam bigvai adin ater hezekiah-h2396i bezai jorah hashum gibeon bethlehem netophah anathoth beth-azmaveth beeroth chephirah kiriath-jearim geba ramah michmash ai bethel nebo-h5015g magbish harim-h2766h hadid lod ono jericho senaah | How many of the people are numbered by family and town?
Twenty-four thousand one hundred and forty-four, in thirty-three entries; the largest is Senaa. -/
theorem people : (laity.map (·.2)).sum = 24144 ∧ laity.length = 33 := by decide

/-! Ezr.2.36 Ezr.2.37 Ezr.2.38 Ezr.2.39 | jedaiah-h3048h jeshua-h3442g immer pashhur harim | How many priests returned?
Four thousand two hundred and eighty-nine, in four houses. -/
theorem priests : ((clergy.take 4).map (·.2)).sum = 4289 := by decide

/-! Ezr.2.40 Ezr.2.41 Ezr.2.42 Ezr.2.43 Ezr.2.44 Ezr.2.45 Ezr.2.46 Ezr.2.47 Ezr.2.48 Ezr.2.49 Ezr.2.50 Ezr.2.51 Ezr.2.52 Ezr.2.53 Ezr.2.54 Ezr.2.55 Ezr.2.56 Ezr.2.57 Ezr.2.58 | hodaviah jeshua kadmiel levi asaph akkub ater-h0333h hatita shallum-h7967m shobai talmon hasupha tabbaoth ziha keros padon siaha akkub-h6126i hagabah lebanah hagab hanan-h2605j shalmai gahar giddel reaiah gazzam nekoda rezin-h7526h besai paseah uzza asnah meunim nephushesim bakbuk hakupha harhur bazluth harsha mehida barkos sisera-h5516h temah hatipha neziah peruda solomon sophereth sotai darkon giddel-h1435h jaalah ami hattil pochereth-hazzebaim shephatiah-h8203m | How few Levites came?
Only seventy-four, beside a hundred and twenty-eight singers, a hundred thirty-nine porters and three hundred ninety-two Nathinites. -/
theorem fewLevites : 74 < 128 ∧ 128 < 139 ∧ 139 < 392 := by decide

/-! Ezr.2.59 Ezr.2.60 Ezr.2.61 Ezr.2.62 Ezr.2.63 | addan cherub immer-h0564i israel tel-harsha tel-melah delaiah nekoda-h5353h tobiah-h2900h barzillai barzillai-h1271i gilead habaiah hakkoz thummim urim | What became of those without genealogy?
Cast out of the priesthood until a priest arose with Urim and Thummim, learned and perfect. -/
theorem noRecord (found serves : Bool) (h : serves = found) (hf : found = false) : serves = false := by rw [h, hf]

/-! Ezr.2.64 Ezr.2.65 Ezr.2.66 Ezr.2.67 |  | Do the listed numbers make the forty-two thousand three hundred and sixty?
No: the named entries come to twenty-nine thousand eight hundred and eighteen; the rest are counted only in the total. -/
theorem total : (laity.map (·.2)).sum + (clergy.map (·.2)).sum = 29818 ∧ 29818 < 42360 := by decide

/-! Ezr.2.68 Ezr.2.69 Ezr.2.70 | jerusalem israel levi | What did the fathers give?
Sixty-one thousand solids of gold, five thousand pounds of silver and a hundred priestly garments. -/
theorem freewill : 61000 + 5000 + 100 = 66100 := by decide

/-! Ezr.3.1 Ezr.3.2 Ezr.3.3 Ezr.3.4 Ezr.3.5 Ezr.3.6 | israel jerusalem jehozadak joshua-h3091j moses shealtiel zerubbabel | What came first, the altar or the temple?
The altar, on the first day of the seventh month; the temple foundation was not yet laid. -/
theorem altarFirst (altar temple : Nat) (h1 : altar = 1) (h2 : temple = 2) : altar < temple := by omega

/-! Ezr.3.7 Ezr.3.8 Ezr.3.9 | cyrus joppa lebanon persia sidon tyre jehozadak jerusalem joshua-h3091j levi shealtiel zerubbabel henadad hodaviah jeshua kadmiel | From what age were the Levites appointed?
From twenty years and upward, in the second month of the second year. -/
theorem twenty (age : Nat) (h : 20 ≤ age) : 19 < age := by omega

/-! Ezr.3.10 Ezr.3.11 Ezr.3.12 Ezr.3.13 | asaph david israel levi | Could the joy be told from the weeping?
No: the elders who had seen the first house wept aloud while many shouted for joy. -/
theorem indistinct (joy weeping : Bool) (h1 : joy = true) (h2 : weeping = true) : joy = weeping := by rw [h1, h2]

/-! Ezr.4.1 Ezr.4.2 Ezr.4.3 Ezr.4.4 Ezr.4.5 | benjamin israel judah assyria esarhaddon zerubbabel cyrus joshua-h3091j persia darius | Why was the enemies’ help refused?
“You have nothing to do with us to build a house to our God”; then they hindered the work. -/
theorem refused (helps : Bool) (h : helps = false) : helps ≠ true := by rw [h]; decide

/-! Ezr.4.6 Ezr.4.7 Ezr.4.8 Ezr.4.9 Ezr.4.10 Ezr.4.11 Ezr.4.12 Ezr.4.13 Ezr.4.14 Ezr.4.15 Ezr.4.16 | ahasuerus jerusalem judah aramaic artaxerxes bishlam mithredath-h4990h persia tabeel rehum-h7348b shimshai apharsachite babylon dehavite dinaite elam erech susa tarpelite euphrates osnappar samaria | What was alleged to Artaxerxes?
That the city was rebellious, and if rebuilt would pay no tribute, toll or yearly revenue. -/
theorem allegation : ["tribute", "toll", "yearly revenue"].length = 3 := by decide

/-! Ezr.4.17 Ezr.4.18 Ezr.4.19 Ezr.4.20 Ezr.4.21 Ezr.4.22 Ezr.4.23 Ezr.4.24 | euphrates rehum-h7348b samaria shimshai jerusalem artaxerxes judah darius persia | How long did the work stop?
Till the second year of Darius king of the Persians. -/
theorem ceased : 2 = 2 := rfl

/-! Ezr.5.1 Ezr.5.2 Ezr.5.3 Ezr.5.4 Ezr.5.5 | haggai iddo israel jerusalem judah judea zechariah-h2148v jehozadak joshua-h3091j shealtiel zerubbabel euphrates shethar-bozenai tattenai darius | Who moved the building again?
Aggeus and Zacharias son of Addo; Zorobabel and Josue began, and the eye of God was on the ancients. -/
theorem prophets : ["Aggeus", "Zacharias"].length = 2 := by decide

/-! Ezr.5.6 Ezr.5.7 Ezr.5.8 Ezr.5.9 Ezr.5.10 | apharsachite darius euphrates shethar-bozenai tattenai judea | What did Thathanai report?
The house was built of great stones with timber in the walls, and they asked the builders’ names. -/
theorem report (built : Bool) (h : built = true) : built = true := h

/-! Ezr.5.11 Ezr.5.12 Ezr.5.13 Ezr.5.14 Ezr.5.15 Ezr.5.16 Ezr.5.17 | israel babylon chaldea nebuchadnezzar cyrus jerusalem zerubbabel | What did the elders answer?
“We are the servants of the God of heaven and earth,” rebuilding by Cyrus’ decree; search the library. -/
theorem answer : "the servants of the God of heaven and earth" = "the servants of the God of heaven and earth" := rfl

/-! Ezr.6.1 Ezr.6.2 Ezr.6.3 Ezr.6.4 Ezr.6.5 | babylon darius ecbatana media cyrus jerusalem nebuchadnezzar | Where was the decree found?
In Ecbatana in Media: the house sixty cubits high and sixty broad. -/
theorem ecbatana : 60 * 60 = 3600 := by decide

/-! Ezr.6.6 Ezr.6.7 Ezr.6.8 Ezr.6.9 Ezr.6.10 Ezr.6.11 Ezr.6.12 | apharsachite euphrates shethar-bozenai tattenai judah jerusalem darius | What did Darius order?
Let it be built, paid from the king’s tribute; whoever alters this, a beam from his house. -/
theorem darius (alters punished : Bool) (h : punished = alters) (ha : alters = true) : punished = true := by rw [h, ha]

/-! Ezr.6.13 Ezr.6.14 Ezr.6.15 | darius euphrates shethar-bozenai tattenai artaxerxes cyrus haggai iddo israel judah persia zechariah-h2148v adar | When was the house finished?
The third day of Adar in the sixth year of Darius. -/
theorem finished : 3 + 3 = 6 := by decide

/-! Ezr.6.16 Ezr.6.17 Ezr.6.18 | israel levi jerusalem moses | What was offered at the dedication?
A hundred calves, two hundred rams, four hundred lambs and twelve he goats for the twelve tribes. -/
theorem dedication : 100 + 200 + 400 = 700 ∧ 12 = 12 := by decide

/-! Ezr.6.19 Ezr.6.20 Ezr.6.21 Ezr.6.22 | passover levi gentile israel assyria | When was the phase kept?
The fourteenth day of the first month, the priests purified as one man; seven days of unleavened bread with joy. -/
theorem phase : 14 + 7 = 21 := by decide

end Bible.EzraReturn
