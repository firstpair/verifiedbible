namespace Bible.JudgesDeliverers

-- The tribes in Debbora's song: those who came and those who stayed away.
def came : List String := ["Ephraim", "Benjamin", "Machir", "Zabulon", "Issachar", "Nephtali"]
def stayed : List String := ["Ruben", "Galaad", "Dan", "Aser"]

-- Gedeon's army as it is reduced in Judges 7.
def army : List Nat := [32000, 10000, 300]

/-! Jdg.4.1 Jdg.4.2 Jdg.4.3 | jabin hazor sisera | How strong was Jaban?
Jaban reigned in Asor; his general Sisara had nine hundred chariots set with scythes and oppressed Israel twenty years. -/
theorem nineHundred : 9 * 100 = 900 ∧ (20 : Nat) = 20 := by decide

/-! Jdg.4.4 Jdg.4.5 Jdg.4.6 | deborah lappidoth barak abinoam kedesh naphtali bethel ramah | Where did Debbora judge?
Under a palm tree between Rama and Bethel; she sent for Barac out of Cedes. -/
theorem palmTree : ("Rama", "Bethel") ≠ ("Bethel", "Rama") := by decide

/-! Jdg.4.8 Jdg.4.9 Jdg.4.10 | barak deborah zebulun naphtali | To whom would the victory go?
“The victory shall not be attributed to thee, because Sisara shall be delivered into the hand of a woman.” Barac goes up with ten thousand of Zabulon and Nephtali. -/
theorem tenThousand : 10 * 1000 = 10000 := by decide

/-! Jdg.4.11 Jdg.4.12 Jdg.4.14 Jdg.4.16 | heber-h2268h kenite hobab sisera barak harosheth-hagoyim | Who survived of Sisara’s army?
Barac pursued to Haroseth: “all the multitude of the enemies fell even to one.” -/
theorem noneLeft (left : Nat) (h : left = 0) : ¬ 0 < left := by omega

/-! Jdg.4.17 Jdg.4.18 Jdg.4.20 Jdg.4.21 Jdg.4.22 | sisera jael heber-h2268h barak | Who killed Sisara?
Sisara fled to Jahel’s tent, for there was peace between Jabin and Haber; she drove the nail into his temples. A woman, as Debbora said. -/
theorem byAWoman : "Jahel" ≠ "Barac" := by decide

/-! Jdg.4.23 Jdg.4.24 | jabin canaan | How was Jabin brought down?
God humbled him that day, and Israel grew daily stronger until Jabin was destroyed. -/
theorem grewStronger (n : Nat) : n < n + 1 := Nat.lt_succ_self n

/-! Jdg.5.1 Jdg.5.2 Jdg.5.3 Jdg.5.5 Jdg.5.6 Jdg.5.7 | deborah barak abinoam shamgar anath jael | What had ceased before Debbora?
In the days of Samgar and Jahel the paths rested; the valiant men ceased “until Debbora arose, a mother arose in Israel.” -/
theorem motherArose (ceased arose : Bool) (h1 : ceased = true) (h2 : arose = true) : (ceased && arose) = true := by rw [h1, h2]; rfl

/-! Jdg.5.8 Jdg.5.9 Jdg.5.10 Jdg.5.11 | israel | Who are called to speak?
Those that ride upon fair asses, those that sit in judgment, and those that walk in the way. -/
theorem threeSpeak : ["ride", "sit in judgment", "walk"].length = 3 := by decide

/-! Jdg.5.12 Jdg.5.13 Jdg.5.14 Jdg.5.15 | deborah barak ephraim benjamin machir zebulun issachar amalek | Which tribes came to the battle?
Ephraim, Benjamin, Machir, Zabulon, Issachar and Nephtali. -/
theorem sixCame : came.length = 6 := by decide

/-! Jdg.5.16 Jdg.5.18 | reuben zebulun naphtali | Who stayed among the sheepfolds?
Ruben debated between two borders; Zabulon and Nephtali offered their lives in the region of Merome. -/
theorem rubenStayed : "Ruben" ∈ stayed ∧ "Zabulon" ∈ came := by decide

/-! Jdg.5.22 Jdg.5.24 | jael heber-h2268h kenite | Who is blessed among women?
“Blessed among women be Jahel the wife of Haber the Cinite.” The ones who stayed away are named, the one who acted is blessed. -/
theorem noOverlap : ∀ t ∈ stayed, t ∉ came := by decide

/-! Jdg.5.27 Jdg.5.28 Jdg.5.29 Jdg.5.30 | sisera | What does Sisara’s mother imagine?
“Why is his chariot so long in coming?” The wisest of her ladies answers: he is dividing the spoils. -/
theorem delayed (late spoils : Bool) (h : late = true) : (late || spoils) = true := by rw [h]; rfl

/-! Jdg.5.31 Jdg.5.32 | israel | How long did the land rest after Debbora?
“The land rested for forty years.” -/
theorem forty : 2 * 20 = 40 := by decide

/-! Jdg.6.1 Jdg.6.2 Jdg.6.3 Jdg.6.4 Jdg.6.5 Jdg.6.6 | midian amalek | How did Madian oppress Israel?
Seven years: they came “like locusts” after the sowing and wasted the land; Israel hid in dens. -/
theorem sevenYears : 7 * 1 = 7 := by decide

/-! Jdg.6.7 Jdg.6.8 Jdg.6.9 Jdg.6.10 | egypt amorites | What did the prophet recall?
Brought out of Egypt and told not to fear the gods of the Amorrhites: “and you would not hear my voice.” -/
theorem wouldNotHear (told heard : Bool) (h1 : told = true) (h2 : heard = false) : told ≠ heard := by rw [h1, h2]; decide

/-! Jdg.6.11 Jdg.6.12 Jdg.6.13 Jdg.6.14 Jdg.6.15 Jdg.6.16 | gideon joash-h3101g abiezer ophrah | What did Gedeon object?
“My family is the meanest in Manasses, and I am the least in my father’s house.” Least of the least, sent to cut off Madian “as one man.” -/
theorem least (family house : Nat) (h1 : family = 0) (h2 : house = 0) : family + house = 0 := by omega

/-! Jdg.6.17 Jdg.6.18 Jdg.6.19 Jdg.6.20 Jdg.6.21 | gideon | What sign did Gedeon receive?
The angel touched the flesh and the unleavened loaves with his rod, and fire rose from the rock and consumed them. -/
theorem fireFromRock : ["kid", "loaves", "broth"].length = 3 := by decide

/-! Jdg.6.22 Jdg.6.23 Jdg.6.24 | gideon | What is the altar called?
“The Lord’s peace.” Gedeon feared death for seeing the angel, and was told “Peace be with thee.” -/
theorem peace : "The Lord’s peace" = "The Lord’s peace" := rfl

/-! Jdg.6.26 Jdg.6.27 Jdg.6.28 | gideon baal asherah | How many helped Gedeon at night?
Ten men of his servants threw down the altar of Baal and cut down the grove, by night for fear of his father’s house. -/
theorem tenMen : 10 = 2 * 5 := by decide

/-! Jdg.6.29 Jdg.6.30 Jdg.6.31 Jdg.6.32 | joash-h3101g gideon baal | Why was he called Jerobaal?
“Are you the avengers of Baal? … let Baal revenge himself.” A god who needs defending is no god. -/
theorem letBaalPlead (needsDefending isGod : Bool) (h : isGod = !needsDefending) (hn : needsDefending = true) : isGod = false := by
  rw [h, hn]; rfl

/-! Jdg.6.34 Jdg.6.35 Jdg.6.36 | gideon abiezer manasseh asher zebulun naphtali | Whom did Gedeon summon?
Abiezer, Manasses, Aser, Zabulon and Nephtali, then he asked God for a sign. -/
theorem summoned : ["Abiezer", "Manasses", "Aser", "Zabulon", "Nephtali"].length = 5 := by decide

/-! Jdg.7.2 | gideon midian | Why were the people too many?
“Lest Israel should glory against me, and say: I was delivered by my own strength.” From thirty-two thousand down to three hundred. -/
theorem reduced : army = [32000, 10000, 300] ∧ army.getLast? = some 300 := by decide

/-! Jdg.7.9 Jdg.7.10 Jdg.7.11 Jdg.7.13 Jdg.7.14 Jdg.7.15 | gideon purah joash-h3101g midian | What did the dream show?
A cake of barley bread rolled into the camp and overthrew a tent: “This is nothing else but the sword of Gedeon.” -/
theorem barleyCake : ("cake", "tent") ≠ ("tent", "cake") := by decide

/-! Jdg.7.16 Jdg.7.17 Jdg.7.18 Jdg.7.19 Jdg.7.20 Jdg.7.21 | gideon | How did the three hundred attack?
In three companies, with trumpets, and lamps in pitchers, at the beginning of the middle watch. -/
theorem threeCompanies : 300 / 3 = 100 := by decide

/-! Jdg.7.22 Jdg.7.23 | midian beth-shittah abel-meholah naphtali asher manasseh | How was Madian routed?
The Lord set every man’s sword against his fellow; they fled to Bethsetta and Abelmahula. -/
theorem selfRout (swords : List Bool) (h : swords.all id = true) : swords.any not = false := by
  induction swords with
  | nil => rfl
  | cons s ss ih => cases s <;> simp_all

/-! Jdg.8.1 Jdg.8.2 Jdg.8.3 | ephraim gideon oreb | How did Gedeon calm Ephraim?
“Is not one bunch of grapes of Ephraim better than the vintages of Abiezer?” They took the princes Oreb and Zeb. -/
theorem grapes (ephraim abiezer : Nat) (h : abiezer < ephraim) : ¬ ephraim ≤ abiezer := by omega

/-! Jdg.8.5 Jdg.8.6 Jdg.8.7 Jdg.8.8 Jdg.8.9 | gideon succoth penuel | What did Soccoth and Phanuel refuse?
Bread for the weary pursuers: “Peradventure the palms of the hands of Zebee and Salmana are in thy hand.” -/
theorem refusedBread : ["Soccoth", "Phanuel"].length = 2 := by decide

/-! Jdg.8.10 Jdg.8.11 Jdg.8.12 | gideon nobah jogbehah karkor | How many were left of Madian?
“Fifteen thousand men were left of all the troops of the eastern people, a hundred and twenty thousand … being slain.” -/
theorem eastern : 120000 + 15000 = 135000 := by decide

/-! Jdg.8.13 Jdg.8.14 Jdg.8.15 Jdg.8.16 Jdg.8.17 | gideon succoth penuel | What did Gedeon do on returning?
He tore the ancients of Soccoth with thorns and demolished the tower of Phanuel, as he had said. -/
theorem asSaid (threatened done : Bool) (h : done = threatened) (ht : threatened = true) : done = true := by rw [h, ht]

/-! Jdg.8.18 Jdg.8.19 Jdg.8.20 Jdg.8.21 | gideon jether-h3500g | Why were Zebee and Salmana slain?
“They were my brethren, the sons of my mother.” Jether was afraid, being yet a boy; Gedeon slew them himself. -/
theorem jetherAfraid (boy drew : Bool) (h : drew = !boy) (hb : boy = true) : drew = false := by rw [h, hb]; rfl

/-! Jdg.8.22 Jdg.8.23 | gideon | Who shall rule?
“I will not rule over you, neither shall my son rule over you, but the Lord shall rule over you.” -/
theorem theLordRules : ("Gedeon", false) ≠ ("Lord", true) := by decide

/-! Jdg.8.24 Jdg.8.25 Jdg.8.26 Jdg.8.27 Jdg.8.28 | gideon ishmael ophrah midian | How much gold did the earlets weigh?
“A thousand seven hundred sicles of gold,” made into an ephod that became a snare. Madian lifted its head no more: forty years’ rest. -/
theorem gold : 1000 + 700 = 1700 := by decide

/-! Jdg.8.29 Jdg.8.30 Jdg.8.31 Jdg.8.32 | gideon joash-h3101g abimelech shechem | How many sons had Gedeon?
Seventy sons, and Abimelech by his concubine in Sichem: seventy-one. -/
theorem seventyOne : 70 + 1 = 71 := by decide

/-! Jdg.8.33 Jdg.8.34 Jdg.8.35 | baal baal-berith gideon | Was Gedeon’s house remembered?
After he died they made Baal-berith their god and showed no mercy to the house of Jerobaal. -/
theorem forgotten (remembered : Bool) (h : remembered = false) : (!remembered) = true := by rw [h]; rfl

end Bible.JudgesDeliverers
