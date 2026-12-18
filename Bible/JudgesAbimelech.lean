namespace Bible.JudgesAbimelech

-- The trees offered the kingship in Joatham's parable, with the reason each refused.
def offered : List String := ["olive", "fig", "vine", "bramble"]

-- The minor judges of Judges 10 and 12 with their years.
def minorJudges : List (String × Nat) := [("Thola", 23), ("Jair", 22), ("Jephte", 6), ("Abesan", 7), ("Ahialon", 10), ("Abdon", 8)]

/-! Jdg.9.1 Jdg.9.2 Jdg.9.3 | abimelech shechem gideon | What did Abimelech ask Sichem?
“Whether is better for you that seventy men … rule over you, or that one man rule over you? … I am your bone, and your flesh.” -/
theorem oneOrSeventy : (1 : Nat) < 70 := by decide

/-! Jdg.9.4 Jdg.9.5 Jdg.9.6 | abimelech baal-berith ophrah jotham-h3147g beth-millo | How many brothers did Abimelech kill?
Seventy weight of silver hired vain men; he slew seventy brothers “upon one stone,” and only Joatham the youngest remained. -/
theorem joathamRemained (sons slain : Nat) (h1 : sons = 71) (h2 : slain = 70) : sons - slain = 1 := by omega

/-! Jdg.9.7 Jdg.9.8 Jdg.9.9 Jdg.9.10 Jdg.9.11 Jdg.9.12 | jotham-h3147g gerizim-mount | Which trees refused the crown?
The olive would not leave its fatness, the fig its sweetness, the vine its wine. -/
theorem threeRefused : (offered.take 3).length = 3 := by decide

/-! Jdg.9.14 Jdg.9.15 | jotham-h3147g lebanon | Who accepted?
The bramble, the last asked: “Come ye and rest under my shadow: but if you mean it not, let fire come out from the bramble.” -/
theorem bramble : offered.getLast? = some "bramble" := by decide

/-! Jdg.9.16 Jdg.9.17 Jdg.9.18 Jdg.9.19 Jdg.9.20 Jdg.9.21 | jotham-h3147g gideon midian abimelech shechem beth-millo beeroth | What is Joatham’s condition?
If you dealt well with Jerobaal, rejoice in Abimelech; if unjustly, let fire come out from each to consume the other. -/
theorem mutualFire (well : Bool) : (if well then "rejoice" else "fire") = "fire" ↔ well = false := by cases well <;> decide

/-! Jdg.9.22 Jdg.9.23 Jdg.9.24 | abimelech shechem | How long did Abimelech reign before the evil spirit came?
Three years; then the Lord sent an evil spirit between him and Sichem, to repay the blood of the seventy. -/
theorem threeYears : 3 * 12 = 36 := by decide

/-! Jdg.9.26 Jdg.9.27 Jdg.9.28 Jdg.9.29 | gaal ebed shechem abimelech hamor zebul | What did Gaal boast?
At the feast in their god’s temple: “Who is Abimelech … that we should serve him?” -/
theorem boast (served : Bool) (h : served = false) : (!served) = true := by rw [h]; rfl

/-! Jdg.9.30 Jdg.9.31 Jdg.9.32 Jdg.9.33 | zebul gaal abimelech | What did Zebul advise?
Arise in the night, hide in the field, and set upon the city at sunrise. -/
theorem nightThenMorning : ["night", "field", "sunrise"].length = 3 := by decide

/-! Jdg.9.34 Jdg.9.35 Jdg.9.36 Jdg.9.37 Jdg.9.38 | abimelech gaal zebul diviners-oak | What did Gaal see?
Abimelech laid ambush in four companies; Gaal saw people coming down from the mountains, and Zebul said they were shadows. -/
theorem fourAmbushes : 4 = 2 * 2 := by decide

/-! Jdg.9.39 Jdg.9.40 Jdg.9.41 | gaal abimelech arumah zebul | Where did Abimelech stay?
He chased Gaal to the city, then sat down in Ruma, while Zebul drove Gaal out. -/
theorem gaalDriven (inside : Bool) (h : inside = false) : inside ≠ true := by rw [h]; decide

/-! Jdg.9.42 Jdg.9.43 Jdg.9.44 Jdg.9.45 | abimelech shechem | What did Abimelech do to Sichem?
In three companies he took the city, destroyed it and sowed salt in it. -/
theorem threeCompanies : 2 + 1 = 3 := by decide

/-! Jdg.9.46 Jdg.9.47 Jdg.9.48 Jdg.9.49 | shechem baal-berith abimelech | How many died in the tower of Sichem?
“A thousand persons, men and women together,” burned in the hold with the boughs from mount Selmon. -/
theorem thousand : 10 * 100 = 1000 := by decide

/-! Jdg.9.50 Jdg.9.51 Jdg.9.52 Jdg.9.53 Jdg.9.54 Jdg.9.55 | abimelech thebez | How did Abimelech die?
A woman cast a piece of millstone on his head at Thebes; he asked his armourbearer to kill him “lest it should be said that I was slain by a woman.” -/
theorem byAWoman (struck killed : String) (h1 : struck = "woman") (h2 : killed = "armourbearer") : struck ≠ killed := by
  rw [h1, h2]; decide

/-! Jdg.9.56 Jdg.9.57 | abimelech jotham-h3147g shechem | Was the curse fulfilled?
God repaid Abimelech, and the curse of Joatham came upon the Sichemites. -/
theorem repaid : offered.length = 4 ∧ "bramble" ∈ offered := by decide

/-! Jdg.10.1 Jdg.10.2 | tola-h8439h puah-h6312h dodo-h1734g issachar shamir | How long did Thola judge?
Twenty-three years, and was buried in Samir. -/
theorem thola : minorJudges.head? = some ("Thola", 23) := by decide

/-! Jdg.10.3 Jdg.10.4 Jdg.10.5 | jair-h2971i gilead havvoth-jair kamon | How many sons had Jair?
Thirty sons on thirty ass colts, princes of thirty cities; he judged twenty-two years. -/
theorem jair : (minorJudges[1]?).map (·.2) = some 22 ∧ 30 = 30 := by decide

/-! Jdg.10.6 Jdg.10.7 | baal ashtaroth-h6252g syria sidon moab ammon philistines | How many gods did Israel serve?
Baalim, Astaroth and the gods of Syria, Sidon, Moab, Ammon and the Philistines: seven named. -/
theorem sevenGods : ["Baalim", "Astaroth", "Syria", "Sidon", "Moab", "Ammon", "Philistines"].length = 7 := by decide

/-! Jdg.10.10 Jdg.10.11 Jdg.10.12 Jdg.10.13 Jdg.10.14 | egypt amorites ammon philistines sidon amalek canaan | What did the Lord answer?
Seven deliverances recalled, yet “I will deliver you no more. Go and call upon the gods which you have chosen.” -/
theorem noMore (delivered : Nat) (h : delivered = 7) : 0 < delivered := by omega

/-! Jdg.10.17 Jdg.10.18 | ammon gilead mizpah | What did the princes of Galaad promise?
Whoever first fights against Ammon shall be head over all the inhabitants of Galaad. -/
theorem firstIsHead (first head : String) (h : head = first) : head = first := h

/-! Jdg.11.1 Jdg.11.2 Jdg.11.3 | jephthah gilead tob | Why was Jephte cast out?
The son of a harlot, thrust out by his brothers: “Thou canst not inherit in the house of our father.” -/
theorem castOut (harlotSon inherits : Bool) (h : inherits = !harlotSon) (hs : harlotSon = true) : inherits = false := by
  rw [h, hs]; rfl

/-! Jdg.11.4 Jdg.11.5 Jdg.11.6 Jdg.11.7 Jdg.11.8 Jdg.11.9 Jdg.11.10 Jdg.11.11 | ammon gilead jephthah mizpah | On what terms did Jephte return?
“If you be come to me sincerely … shall I be your prince?” The Lord was witness, and the people made him prince. -/
theorem prince (fights wins : Bool) (h1 : fights = true) (h2 : wins = true) : (fights && wins) = true := by rw [h1, h2]; rfl

/-! Jdg.11.12 Jdg.11.14 Jdg.11.15 Jdg.11.17 | jephthah ammon moab edom kadesh | What was Jephte’s first argument?
Israel did not take the land of Moab nor of Ammon; Edom and Moab refused passage, and Israel went around. -/
theorem didNotTake : ["Moab", "Ammon"].all (fun l => l != "taken") = true := by decide

/-! Jdg.11.20 Jdg.11.23 Jdg.11.24 | sihon amorites jahaz chemosh | What is the argument from Chamos?
“Are not those things which thy god Chamos possesseth, due to thee? … what the Lord our God hath obtained by conquest shall be our possession.” -/
theorem chamos (yours ours : String) (h : yours ≠ ours) : ours ≠ yours := fun e => h e.symm

/-! Jdg.11.27 Jdg.11.28 | ammon jephthah | Who wrongs whom?
“I do not trespass against thee, but thou wrongest me.” The Lord judges between them. -/
theorem notTrespass (trespass wronged : Bool) (h1 : trespass = false) (h2 : wronged = true) : trespass ≠ wronged := by
  rw [h1, h2]; decide

/-! Jdg.11.29 Jdg.11.30 Jdg.11.31 Jdg.11.32 Jdg.11.33 | jephthah gilead manasseh mizpah aroer minnith abel-keramim ammon | How many cities were struck?
From Aroer to Mennith, twenty cities, as far as Abel. -/
theorem twentyCities : 2 * 10 = 20 := by decide

/-! Jdg.11.34 Jdg.11.35 Jdg.11.36 | jephthah mizpah | Who came out first?
His only daughter with timbrels: “Thou hast deceived me … I have opened my mouth to the Lord, and I can do no other thing.” -/
theorem onlyDaughter (children : Nat) (h : children = 1) : children - 1 = 0 := by omega

/-! Jdg.11.37 Jdg.11.38 Jdg.11.39 Jdg.11.40 | jephthah | How long did she mourn?
Two months on the mountains; and four days every year the daughters of Israel lament her. -/
theorem twoMonths : 2 + 4 = 6 := by decide

/-! Jdg.12.1 Jdg.12.2 Jdg.12.3 Jdg.12.4 | ephraim jephthah zaphon gilead ammon | Why did Ephraim fight Jephte?
“Why wouldst thou not call us?” Jephte had called and they came not; Galaad defeated Ephraim. -/
theorem calledNotCame (called came : Bool) (h1 : called = true) (h2 : came = false) : called ≠ came := by rw [h1, h2]; decide

/-! Jdg.12.7 | jephthah gilead | How long did Jephte judge?
Six years. -/
theorem jephte : (minorJudges[2]?).map (·.2) = some 6 := by decide

/-! Jdg.12.8 Jdg.12.9 Jdg.12.10 | ibzan bethlehem | How many children had Abesan?
Thirty sons and thirty daughters; he judged seven years. -/
theorem abesan : 30 + 30 = 60 ∧ (minorJudges[3]?).map (·.2) = some 7 := by decide

/-! Jdg.12.11 Jdg.12.12 | elon-h0356j zebulun aijalon | How long did Ahialon judge?
Ten years. -/
theorem ahialon : (minorJudges[4]?).map (·.2) = some 10 := by decide

/-! Jdg.12.13 Jdg.12.14 Jdg.12.15 | abdon-h5658h hillel pirathon ephraim amalek | How many rode Abdon’s ass colts?
Forty sons and thirty grandsons on seventy ass colts; he judged eight years. -/
theorem abdon : 40 + 30 = 70 ∧ (minorJudges.map (·.2)).foldl (· + ·) 0 = 76 := by decide

end Bible.JudgesAbimelech
