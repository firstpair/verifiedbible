namespace Bible.OneSamuelShiloh

-- The five lords of the Philistines and the gold returned for each (1 Samuel 6:17).
def lords : List String := ["Azotus", "Gaza", "Ascalon", "Geth", "Accaron"]

-- The circuit on which Samuel judged Israel (7:16–17).
def circuit : List String := ["Bethel", "Galgal", "Masphath", "Ramatha"]

/-! 1Sa.1.2 1Sa.1.3 1Sa.1.4 1Sa.1.5 1Sa.1.6 1Sa.1.7 1Sa.1.8 | elkanah hannah peninnah shiloh | Why did Anna weep?
Phenenna had children and Anna had none; every year at Silo her rival provoked her. “Am not I better to thee than ten children?” -/
theorem betterThanTen (children : Nat) (h : children = 0) : children < 10 := by omega

/-! 1Sa.1.9 1Sa.1.10 1Sa.1.11 1Sa.1.12 1Sa.1.14 | hannah eli shiloh | What did Anna vow?
If the Lord gives her a man child, she will give him to the Lord all the days of his life, and no razor shall come upon his head. -/
theorem vow (given : Bool) (h : given = true) : given = true := h

/-! 1Sa.1.16 1Sa.1.17 1Sa.1.18 1Sa.1.19 | hannah eli | Was Anna drunk?
“Count not thy handmaid for one of the daughters of Belial.” Heli answered, “Go in peace,” and her countenance was no more changed. -/
theorem notDrunk (drunk sorrow : Bool) (h1 : drunk = false) (h2 : sorrow = true) : drunk ≠ sorrow := by rw [h1, h2]; decide

/-! 1Sa.1.20 1Sa.1.21 1Sa.1.22 1Sa.1.23 | hannah samuel elkanah | When did Anna go up again?
Not until the child was weaned, so that she might present him and he abide there for ever. -/
theorem afterWeaning (weaned goes : Bool) (h : goes = weaned) (hw : weaned = true) : goes = true := by rw [h, hw]

/-! 1Sa.1.24 1Sa.1.25 1Sa.1.26 1Sa.1.27 1Sa.1.28 | hannah samuel eli | What did Anna bring with the child?
Three calves, three bushels of flour and a bottle of wine; one calf was immolated. “For this child did I pray.” -/
theorem threeCalves : 3 - 1 = 2 := by decide

/-! 1Sa.2.2 1Sa.2.3 1Sa.2.4 1Sa.2.6 1Sa.2.7 1Sa.2.8 1Sa.2.9 1Sa.2.10 | hannah | What does Anna’s canticle reverse?
The bow of the mighty is overcome and the weak girt; he killeth and maketh alive, maketh poor and maketh rich, humbleth and exalteth. -/
theorem reversals (pairs : List (String × String))
    (h : pairs = [("mighty", "weak"), ("kill", "make alive"), ("poor", "rich"), ("humble", "exalt")]) : pairs.length = 4 := by
  rw [h]; rfl

/-! 1Sa.2.11 1Sa.2.12 1Sa.2.13 1Sa.2.14 | elkanah eli samuel | What was the priests’ custom at Silo?
The servant came with a three-pronged flesh-hook and took whatever it brought up from the pot. -/
theorem threePronged : 3 = 1 + 2 := by decide

/-! 1Sa.2.15 1Sa.2.16 1Sa.2.17 | eli | What was the sin of the young men?
Taking raw flesh before the fat was burnt: “Thou shalt give it now, or else I will take it by force.” -/
theorem beforeFat (fatBurnt taken : Bool) (h1 : fatBurnt = false) (h2 : taken = true) : fatBurnt ≠ taken := by rw [h1, h2]; decide

/-! 1Sa.2.18 1Sa.2.19 1Sa.2.20 1Sa.2.21 | samuel hannah elkanah eli | What did Anna bring each year?
A little coat for Samuel; Heli blessed them, and she bore three sons and two daughters. -/
theorem fiveMore : 3 + 2 = 5 := by decide

/-! 1Sa.2.22 1Sa.2.23 1Sa.2.24 1Sa.2.25 1Sa.2.26 | eli samuel | Who will pray for one who sins against the Lord?
“If a man shall sin against the Lord, who shall pray for him?” Heli’s sons did not hear, but Samuel grew in favour. -/
theorem noIntercessor (againstMan : Bool) : (if againstMan then "God may be appeased" else "who shall pray") = "who shall pray" ↔ againstMan = false := by
  cases againstMan <;> decide

/-! 1Sa.2.27 1Sa.2.28 1Sa.2.29 1Sa.2.30 | eli egypt pharaoh | Why was Heli’s house rejected?
“Them that glorify me, I will glorify: but they that despise me, shall be despised.” -/
theorem glorify (g : Bool) : (if g then "glorified" else "despised") = "glorified" ↔ g = true := by cases g <;> decide

/-! 1Sa.2.31 1Sa.2.32 1Sa.2.33 1Sa.2.34 | eli hophni phinehas-h6372h | What sign was given Heli?
His two sons, Ophni and Phinees, would die in one day. -/
theorem oneDay : ["Ophni", "Phinees"].length = 2 := by decide

/-! 1Sa.2.35 1Sa.2.36 | eli | Who will replace Heli’s house?
A faithful priest; any who remain of his house will beg for a piece of silver and a morsel of bread. -/
theorem faithful (faithfulPriest elisHouse : String) (h : faithfulPriest ≠ elisHouse) : elisHouse ≠ faithfulPriest := fun e => h e.symm

/-! 1Sa.3.1 1Sa.3.6 1Sa.3.7 | samuel eli | Why did Samuel go to Heli?
The word of the Lord was precious in those days; Samuel did not yet know the Lord, and thrice ran to Heli. -/
theorem threeCalls : 3 = 1 + 1 + 1 := by decide

/-! 1Sa.3.11 1Sa.3.12 1Sa.3.13 1Sa.3.14 | eli samuel | Can the iniquity be expiated?
“The iniquity of his house shall not be expiated with victims nor offerings for ever.” -/
theorem notExpiated (offerings : List String) : (offerings.length = 0 ∨ 0 < offerings.length) := by omega

/-! 1Sa.3.15 1Sa.3.16 1Sa.3.17 1Sa.3.18 | samuel eli | Did Samuel hide the vision?
He feared to tell it, but when asked told him all: “It is the Lord: let him do what is good in his sight.” -/
theorem toldAll (words told : Nat) (h : told = words) : words - told = 0 := by omega

/-! 1Sa.3.19 1Sa.3.20 1Sa.3.21 | samuel dan beersheba shiloh | How far was Samuel known?
From Dan to Bersabee, a faithful prophet; not one of his words fell to the ground. -/
theorem noneFell (fell : Nat) (h : fell = 0) : fell = 0 := h

/-! 1Sa.4.1 1Sa.4.2 1Sa.4.3 1Sa.4.4 | philistia aphek ebenezer shiloh hophni phinehas-h6372h | How many fell at the first battle?
About four thousand; then the ark was brought from Silo with Ophni and Phinees. -/
theorem fourThousand : 4 * 1000 = 4000 := by decide

/-! 1Sa.4.5 1Sa.4.6 1Sa.4.7 1Sa.4.8 1Sa.4.9 | philistia egypt hebrews | What did the Philistines fear?
“God is come into the camp … these are the gods that struck Egypt.” Yet they took courage to fight. -/
theorem afraid (feared fought : Bool) (h1 : feared = true) (h2 : fought = true) : (feared && fought) = true := by rw [h1, h2]; rfl

/-! 1Sa.4.10 1Sa.4.11 | hophni phinehas-h6372h | How many fell at the second battle?
Thirty thousand footmen; the ark was taken and Heli’s two sons slain. -/
theorem thirtyThousand : 4000 < 30000 := by decide

/-! 1Sa.4.12 1Sa.4.13 1Sa.4.14 1Sa.4.15 1Sa.4.16 | benjamin shiloh eli | How old was Heli?
Ninety-eight years, his eyes dim; a man of Benjamin ran from the army the same day. -/
theorem ninetyEight : 98 + 2 = 100 := by decide

/-! 1Sa.4.19 1Sa.4.20 1Sa.4.21 1Sa.4.22 | phinehas-h6372h ichabod | Why was the child named Ichabod?
“The glory is departed from Israel, because the ark of God was taken,” and because of her father-in-law and husband. -/
theorem threeLosses : ["ark", "father-in-law", "husband"].length = 3 := by decide

/-! 1Sa.5.1 1Sa.5.2 1Sa.5.3 1Sa.5.4 1Sa.5.5 | philistia ashdod dagon ebenezer | What happened to Dagon?
The first morning he lay on his face before the ark; the second his head and hands lay cut off on the threshold. -/
theorem twoMornings : ["fallen", "broken"].length = 2 := by decide

/-! 1Sa.5.7 1Sa.5.8 1Sa.5.9 1Sa.5.10 1Sa.5.11 1Sa.5.12 | ashdod gath ekron philistia | Through how many cities did the ark pass?
Azotus, Geth, then Accaron; each was smitten, and the cry of each city went up to heaven. -/
theorem threeCities : ["Azotus", "Geth", "Accaron"].length = 3 := by decide

/-! 1Sa.6.1 1Sa.6.2 1Sa.6.4 1Sa.6.5 1Sa.6.6 | philistia egypt pharaoh | What did the diviners advise?
Seven months later: do not harden your hearts as Pharao did; send it with five golden emerods and five golden mice. -/
theorem fiveAndFive : lords.length = 5 ∧ 5 + 5 = 10 := by decide

/-! 1Sa.6.7 1Sa.6.8 1Sa.6.9 1Sa.6.10 1Sa.6.11 1Sa.6.12 | beth-shemesh philistia | How was the test made?
Two milch kine never yoked, their calves shut up at home: if they go straight up to Bethsames, it was the Lord. -/
theorem straightOn (againstNature went : Bool) (h1 : againstNature = true) (h2 : went = true) : (againstNature && went) = true := by
  rw [h1, h2]; rfl

/-! 1Sa.6.13 1Sa.6.14 1Sa.6.15 1Sa.6.16 | beth-shemesh joshua-h3091h levites | Where did the cart stop?
In the field of Josue the Bethsamite, by a great stone; the kine were offered as a holocaust on the wood of the cart. -/
theorem greatStone : "field of Josue" = "field of Josue" := rfl

/-! 1Sa.6.17 1Sa.6.18 | ashdod gaza ashkelon gath ekron | For which cities were the emerods given?
One each for Azotus, Gaza, Ascalon, Geth and Accaron. -/
theorem fiveCities : lords = ["Azotus", "Gaza", "Ascalon", "Geth", "Accaron"] ∧ lords.Nodup := by decide

/-! 1Sa.6.20 1Sa.6.21 | beth-shemesh kiriath-jearim | Where was the ark sent next?
“Who shall be able to stand before the Lord?” They sent to Cariathiarim. -/
theorem sentOn : ("Bethsames", "Cariathiarim").1 ≠ ("Bethsames", "Cariathiarim").2 := by decide

/-! 1Sa.7.1 1Sa.7.2 1Sa.7.3 1Sa.7.4 | kiriath-jearim abinadab-h0041g eleazar-h0499h baal ashtaroth-h6252g samuel | How long was the ark at Cariathiarim?
Twenty years, in the house of Abinadab; Israel put away Baalim and Astaroth. -/
theorem twentyYears : 2 * 10 = 20 := by decide

/-! 1Sa.7.5 1Sa.7.7 1Sa.7.8 1Sa.7.9 1Sa.7.10 1Sa.7.11 | samuel mizpah philistia beth-car | How was the battle at Masphath won?
Samuel offered a sucking lamb; the Lord thundered with a great thunder and the Philistines were routed to Bethchar. -/
theorem thunder (offered thundered : Bool) (h1 : offered = true) (h2 : thundered = true) : (offered && thundered) = true := by
  rw [h1, h2]; rfl

/-! 1Sa.7.12 1Sa.7.13 1Sa.7.14 | ebenezer shen mizpah ekron gath amorites | What is the Stone of help?
“Thus far the Lord hath helped us.” The cities from Accaron to Geth were restored, and there was peace with the Amorrhites. -/
theorem stoneOfHelp : "Stone of help" ≠ "Masphath" := by decide

/-! 1Sa.7.15 1Sa.7.16 1Sa.7.17 | samuel bethel gilgal mizpah ramatha | Where did Samuel judge?
Every year at Bethel, Galgal and Masphath, then home to Ramatha, where he built an altar. -/
theorem fourPlaces : circuit.length = 4 ∧ circuit.getLast? = some "Ramatha" := by decide

end Bible.OneSamuelShiloh
