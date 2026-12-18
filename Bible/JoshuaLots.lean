namespace Bible.JoshuaLots

-- Benjamin's cities, Joshua 18:21–28, in two groups.
def benjaminFirst : List String :=
  ["Jericho", "Bethhagla", "Vale-Casis", "Betharaba", "Samaraim", "Bethel", "Avim", "Aphara", "Ophera", "Emona", "Ophni", "Gabee"]
def benjaminSecond : List String :=
  ["Gabam", "Rama", "Beroth", "Mesphe", "Caphara", "Amosa", "Recem", "Jarephel", "Tharela", "Sela", "Eleph", "Jebus", "Gabaath", "Cariath"]

-- Simeon's first group, Joshua 19:2–6, as Douay lists it.
def simeonFirst : List String :=
  ["Bersabee", "Sabee", "Molada", "Hasersual", "Bala", "Asem", "Eltholad", "Bethul", "Harma", "Siceleg",
   "Bethmarchaboth", "Hasersusa", "Bethlebaoth", "Sarohen"]

-- The stated city counts of Juda in Joshua 15, group by group.
def judaCounts : List Nat := [29, 14, 16, 9, 11, 9, 10, 6, 2, 6]

-- The seven lots cast at Silo, in order.
def sevenLots : List String := ["Benjamin", "Simeon", "Zabulon", "Issachar", "Aser", "Nephtali", "Dan"]

/-! Jos.13.1 Jos.13.2 Jos.13.4 Jos.13.5 Jos.13.7 | joshua geshur hivites sidon aphek-h0663h baalgad hermon-mount hamath tribe-manasseh | What land remained?
Josue was old and “a very large country left”: Galilee, Philistia, Gessuri and Libanus, to be divided among nine tribes and a half. -/
theorem nineAndHalf : 9 * 2 + 1 = 19 ∧ 12 - 2 - 1 = 9 := by decide

/-! Jos.13.10 Jos.13.11 Jos.13.12 Jos.13.13 | sihon heshbon ammon gilead geshur og bashan ashtaroth edrei rephaim | Whom did Israel not drive out?
“The children of Israel would not destroy Gessuri and Machati: and they have dwelt in the midst of Israel.” -/
theorem notDriven : ["Gessuri", "Machati"].length = 2 := by decide

/-! Jos.13.14 Jos.13.33 | levi israel | What is Levi’s possession?
Twice: no land, “because the Lord the God of Israel himself is their possession.” -/
theorem leviNoLand (land : Nat) (h : land = 0) : ¬ 0 < land := by omega

/-! Jos.13.15 Jos.13.17 Jos.13.18 Jos.13.19 Jos.13.20 Jos.13.21 | moses reuben heshbon dibon bamoth-baal baal-meon jahaz kedemoth kiriathaim beth-peor beth-jeshimoth sihon evi | What did Ruben receive?
Hesebon and its villages, Dibon, Bamothbaal, Baalmaon and the cities of the plain of Sehon, whom Moses slew with the princes of Madian. -/
theorem rubenFirst : ["Hesebon", "Dibon", "Bamothbaal", "Baalmaon"].length = 4 := by decide

/-! Jos.13.24 Jos.13.25 Jos.13.26 Jos.13.28 | gad jazer gilead ammon aroer heshbon ramoth debir | What did Gad receive?
Jaser, the cities of Galaad and half the land of Ammon, from Hesebon unto Ramoth. -/
theorem halfAmmon (land : Nat) : land / 2 ≤ land := Nat.div_le_self land 2

/-! Jos.13.29 Jos.13.30 Jos.13.31 | manasseh bashan og jair-h2971h machir ashtaroth edrei | How many towns of Jair?
“All the villages of Jair, which are in Basan, threescore towns.” -/
theorem threescore : 3 * 20 = 60 := by decide

/-! Jos.14.1 Jos.14.2 Jos.14.4 Jos.14.5 | eleazar joshua nun moses joseph manasseh ephraim levites | How are there still twelve portions without Levi?
Joseph is divided into Manasses and Ephraim, and Levi takes no land: twelve tribes still share the land. -/
theorem stillTwelve : 12 - 1 + 1 = 12 := by decide

/-! Jos.14.6 Jos.14.8 Jos.14.9 Jos.14.12 Jos.14.13 Jos.14.14 Jos.14.15 | caleb jephunneh kenaz moses hebron anak arba | How old was Caleb?
Forty when Moses sent him from Cadesbarne, eighty-five now, “as strong as I was at that time.” Hebron, once Cariath-Arbe, became his. -/
theorem calebAge : 40 + 45 = 85 := by decide

/-! Jos.15.13 Jos.15.14 Jos.15.15 | caleb jephunneh arba anak ahiman debir | Whom did Caleb destroy?
“The three sons of Enac, Sesai and Ahiman and Tholmai,” then went up to Dabir, once Cariath-Sepher, the city of letters. -/
theorem threeSons : ["Sesai", "Ahiman", "Tholmai"].length = 3 := by decide

/-! Jos.15.20 | judah | How many cities do the counts of Juda give?
Adding the stated counts group by group: twenty-nine, fourteen, sixteen, nine, eleven, nine, ten, six, two and six make one hundred twelve. -/
theorem judaTotal : judaCounts.sum = 112 := by decide

/-! Jos.15.3 Jos.15.21 Jos.15.22 Jos.15.23 Jos.15.24 Jos.15.25 Jos.15.26 Jos.15.27 Jos.15.28 Jos.15.29 Jos.15.30 Jos.15.31 Jos.15.32 | judah edom | How many cities in the far south?
Juda’s border runs up by the ascent of the scorpion; its southern cities, from Cabseel to Remmon, are “all the cities twenty-nine.” -/
theorem southTwentyNine : judaCounts.head? = some 29 := by decide

/-! Jos.15.33 Jos.15.34 Jos.15.35 Jos.15.36 Jos.15.37 Jos.15.38 Jos.15.39 Jos.15.40 Jos.15.41 | judah | How many in the first plain groups?
From Estaol to Gederothaim “fourteen cities,” and from Sanan to Maceda “sixteen cities.” -/
theorem plainThirty : (judaCounts.drop 1).take 2 = [14, 16] ∧ 14 + 16 = 30 := by decide

/-! Jos.15.42 Jos.15.43 Jos.15.44 Jos.15.45 | judah achzib ekron | How many in the third plain group?
Labana to Maresa, “nine cities,” then Accaron with its towns and villages. -/
theorem plainNine : judaCounts[3]? = some 9 := by decide

/-! Jos.15.48 Jos.15.49 Jos.15.50 Jos.15.51 Jos.15.52 Jos.15.53 Jos.15.54 | judah hebron | How many in the first mountain groups?
From Samir to Gilo “eleven cities,” and from Arab to Sior with Hebron “nine cities.” -/
theorem mountainTwenty : (judaCounts.drop 4).take 2 = [11, 9] := by decide

/-! Jos.15.55 Jos.15.56 Jos.15.57 Jos.15.58 Jos.15.59 Jos.15.60 | judah kiriath-jearim | How many in the remaining mountain groups?
Maon to Thamna “ten cities,” Halhul to Eltecon “six,” and Cariathbaal and Arebba “two.” -/
theorem mountainEighteen : (judaCounts.drop 6).take 3 = [10, 6, 2] ∧ 10 + 6 + 2 = 18 := by decide

/-! Jos.15.61 Jos.15.62 Jos.15.63 | judah jebusites jerusalem | How many in the desert, and what remained?
Six cities in the desert, Engaddi among them. “The Jebusite … the children of Juda could not destroy”: he dwells in Jerusalem. -/
theorem desertSix : judaCounts.getLast? = some 6 ∧ judaCounts.length = 10 := by decide

/-! Jos.16.2 Jos.16.4 Jos.16.5 | bethel luza ataroth manasseh ephraim ataroth-addar beth-horon-upper | Who received the lot of Joseph?
“Manasses and Ephraim the children of Joseph possessed it.” -/
theorem josephTwo : ["Manasses", "Ephraim"].length = 2 := by decide

/-! Jos.16.9 Jos.16.10 | ephraim manasseh gezer | Was Gazer taken?
“The children of Ephraim slew not the Chanaanite, who dwelt in Gazer,” who paid tribute. -/
theorem tribute (slain tributary : Bool) (h1 : slain = false) (h2 : tributary = true) : slain ≠ tributary := by rw [h1, h2]; decide

/-! Jos.17.1 Jos.17.2 Jos.17.3 Jos.17.4 Jos.17.6 | manasseh machir gilead abiezer helek asriel shechem-h7928g hepher shemida zelophehad mahlah noah-h5270 hoglah milcah-h4435h tirzah-h8656g eleazar joshua | Did Salphaad’s daughters inherit?
Salphaad had no sons, only Maala, Noa, Hegla, Melcha and Thersa; they received inheritance in the midst of the sons. -/
theorem fiveDaughters : ["Maala", "Noa", "Hegla", "Melcha", "Thersa"].length = 5 := by decide

/-! Jos.17.11 Jos.17.12 Jos.17.13 | manasseh issachar asher beth-shean ibleam dor | Were the Chanaanites destroyed?
Manasses could not overthrow Bethsan and the rest; later Israel grew strong and made them tributaries, “and they did not kill them.” -/
theorem madeTributary (strong killed : Bool) (h1 : strong = true) (h2 : killed = false) : strong ≠ killed := by rw [h1, h2]; decide

/-! Jos.17.16 Jos.17.17 Jos.17.18 | joseph ephraim manasseh beth-shean | How many lots for Joseph?
“Thou art a great people … thou shalt not have one lot only”: cut down the wood of the mountain. -/
theorem notOneLot (lots : Nat) (h : 1 < lots) : lots ≠ 1 := by omega

/-! Jos.18.1 Jos.18.2 Jos.18.3 Jos.18.4 Jos.18.5 Jos.18.6 | israel joshua | How many tribes were still waiting?
At Silo, seven tribes had no possession; three men from each were sent to mark out seven parts. -/
theorem sevenWaiting : sevenLots.length = 7 ∧ 7 * 3 = 21 := by decide

/-! Jos.18.8 Jos.18.9 Jos.18.10 Jos.18.11 | joshua benjamin judah joseph | Whose lot came first?
The land written in a book in seven parts; the first lot came up for Benjamin, between Juda and Joseph. -/
theorem benjaminFirstLot : sevenLots.head? = some "Benjamin" := by decide

/-! Jos.18.13 Jos.18.21 Jos.18.22 Jos.18.23 Jos.18.24 | luza bethel ataroth-addar beth-horon-lower jericho beth-hoglah beth-arabah avvim-h5761h parah ophrah-h6084g | How many cities in Benjamin’s first group?
From Jericho to Gabee, “twelve cities, and their villages.” The list has exactly twelve names. -/
theorem benjaminTwelve : benjaminFirst.length = 12 ∧ benjaminFirst.Nodup := by decide

/-! Jos.18.25 Jos.18.26 Jos.18.27 Jos.18.28 | gibeon ramah beeroth mizpah chephirah mozah rekem-h7552h irpeel jebusites jerusalem gibeah | How many in the second group?
From Gabam to Cariath, “fourteen cities,” Jebus among them. Twenty-six cities for Benjamin. -/
theorem benjaminFourteen : benjaminSecond.length = 14 ∧ benjaminFirst.length + benjaminSecond.length = 26 := by decide

/-! Jos.19.1 Jos.19.2 Jos.19.3 Jos.19.4 Jos.19.5 Jos.19.6 | simeon judah beersheba | Do Simeon’s names match the count?
The text says “thirteen cities,” but Douay lists fourteen names: Bersabee and Sabee both appear. The model records the difference rather than hiding it. -/
theorem simeonListed : simeonFirst.length = 14 ∧ simeonFirst.length = 13 + 1 := by decide

/-! Jos.19.7 Jos.19.8 Jos.19.9 | simeon ain asan judah | Why did Simeon dwell inside Juda?
Four more cities; “because it was too great,” Simeon’s possession was in the midst of Juda’s. -/
theorem simeonFour : ["Ain", "Remmon", "Athor", "Asan"].length = 4 := by decide

/-! Jos.19.12 Jos.19.13 Jos.19.14 Jos.19.15 Jos.19.16 | zebulun bethlehem-h1035h | How many cities had Zabulon?
“Twelve cities and their villages”: the third lot. -/
theorem zabulonThird : sevenLots.idxOf "Zabulon" = 2 := by decide

/-! Jos.19.17 Jos.19.18 Jos.19.19 Jos.19.20 Jos.19.21 Jos.19.23 | issachar | Which lot was Issachar’s?
The fourth, from Jezrael and Casaloth and Sunem: sixteen cities. -/
theorem issacharFourth : sevenLots.idxOf "Issachar" = 3 := by decide

/-! Jos.19.25 Jos.19.27 Jos.19.30 Jos.19.31 | asher achshaph aphek-h0663h | How many cities had Aser?
“Twenty-two cities, and their villages.” The fifth lot. -/
theorem aserFifth : sevenLots.idxOf "Aser" = 4 := by decide

/-! Jos.19.32 Jos.19.36 Jos.19.37 Jos.19.38 Jos.19.39 | naphtali | How many had Nephtali?
The sixth lot: “nineteen cities, and their villages.” -/
theorem nephtaliSixth : sevenLots.idxOf "Nephtali" = 5 ∧ 12 + 16 + 22 + 19 = 69 := by decide

/-! Jos.19.40 Jos.19.41 Jos.19.42 Jos.19.43 Jos.19.44 Jos.19.45 Jos.19.46 Jos.19.47 Jos.19.48 | dan aijalon | Where did Dan go when its land was too small?
The seventh lot; Dan went up and took Lesem and called it Dan. -/
theorem danLast : sevenLots.getLast? = some "Dan" := by decide

/-! Jos.19.49 Jos.19.50 Jos.19.51 | joshua nun eleazar ephraim timnath-heres | What did Josue receive?
After the land was divided, “the city which he asked for, Thamnath Saraa, in mount Ephraim.” The leader is served last. -/
theorem josueLast : ["tribes", "Josue"].getLast? = some "Josue" := by decide

end Bible.JoshuaLots
