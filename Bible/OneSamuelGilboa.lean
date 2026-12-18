namespace Bible.OneSamuelGilboa

-- The towns of Juda that received David's presents (30:27–31).
def presents : List String := ["Bethel", "Ramoth", "Jether", "Aroer", "Sephamoth", "Esthamo", "Rachal", "Jerameel", "Ceni", "Arama", "Lacu", "Athach", "Hebron"]

/-! 1Sa.26.1 1Sa.26.2 1Sa.26.3 1Sa.26.4 | ziph saul gibeah hachilah | How many sought David in Ziph?
Three thousand chosen men of Israel, camped in Gabaa Hachila; spies confirmed David was come. -/
theorem threeThousand : 3 * 1000 = 3000 := by decide

/-! 1Sa.26.5 1Sa.26.6 1Sa.26.7 1Sa.26.8 | david ahimelech-h0288h heth abishai zeruiah joab saul abner | Who went down with David?
Abisai, son of Sarvia: “I will pierce him with the spear … and there shall be no need of a second time.” -/
theorem oneStroke (strokes : Nat) (h : strokes = 1) : strokes < 2 := by omega

/-! 1Sa.26.9 1Sa.26.13 1Sa.26.14 1Sa.26.15 | david abishai abner ner | Why did David not kill Saul?
“Who shall put forth his hand against the Lord’s anointed, and shall be guiltless?” He rebuked Abner for keeping no watch. -/
theorem anointed (guiltless : Bool) (h : guiltless = false) : (!guiltless) = true := by rw [h]; rfl

/-! 1Sa.26.17 1Sa.26.18 1Sa.26.20 | saul david | What did David ask?
“What have I done? … the king of Israel is come out to seek a flea, as the partridge is hunted in the mountains.” -/
theorem partridge : ["flea", "partridge"].length = 2 := by decide

/-! 1Sa.26.21 1Sa.26.22 | saul david | What did David return?
The king’s spear: “let one of the king’s servants come over and fetch it.” Saul said: “I have sinned.” -/
theorem spearReturned (taken returned : Bool) (h1 : taken = true) (h2 : returned = true) : (taken && returned) = true := by
  rw [h1, h2]; rfl

/-! 1Sa.26.23 1Sa.26.24 1Sa.26.25 | david saul | How will the Lord reward?
Every one according to his justice: as Saul’s life was set by in David’s eyes, so may David’s be in the Lord’s. -/
theorem measure (given received : Nat) (h : received = given) : received = given := h

/-! 1Sa.27.2 1Sa.27.3 1Sa.27.4 | david achish gath ahinoam abigail nabal saul | Why did Saul stop seeking David?
David went with six hundred men to Achis at Geth, and Saul sought him no more. -/
theorem sixHundred : 6 * 100 = 600 := by decide

/-! 1Sa.27.5 1Sa.27.6 1Sa.27.7 | david achish ziklag judah philistia | How long did David live among the Philistines?
A year and four months; Achis gave him Siceleg, which has belonged to the kings of Juda since. -/
theorem sixteenMonths : 12 + 4 = 16 := by decide

/-! 1Sa.27.8 1Sa.27.9 | geshur girzites amalek shur egypt | Whom did David raid?
Gessuri, Gerzi and the Amalecites, from the way of Sur to Egypt. -/
theorem threeRaided : ["Gessuri", "Gerzi", "Amalecites"].length = 3 := by decide

/-! 1Sa.27.10 1Sa.27.11 1Sa.27.12 | achish david judah jerahmeel kenite gath | What did David tell Achis?
“Against the south of Juda, and of Jerameel, and of Ceni”; he left none alive to tell. Achis believed him. -/
theorem believed (told true_ : Bool) (h1 : told = true) (h2 : true_ = false) : told ≠ true_ := by rw [h1, h2]; decide

/-! 1Sa.28.1 1Sa.28.2 | philistia achish david | What did Achis appoint?
David as keeper of his head for ever. -/
theorem keeper : "keeper of my head" = "keeper of my head" := rfl

/-! 1Sa.28.3 1Sa.28.4 1Sa.28.5 1Sa.28.6 | samuel ramatha saul philistia shunem gilboa urim | Why did Saul seek a medium?
The Lord answered him not, neither by dreams, nor by priests, nor by prophets. -/
theorem threeSilent : ["dreams", "priests", "prophets"].length = 3 := by decide

/-! 1Sa.28.7 1Sa.28.8 1Sa.28.9 1Sa.28.10 | saul en-dor | How did Saul go to the woman?
Disguised, by night, with two men; he swore no evil would come to her. -/
theorem disguised (seen known : Bool) (h1 : seen = true) (h2 : known = false) : seen ≠ known := by rw [h1, h2]; decide

/-! 1Sa.28.11 1Sa.28.12 1Sa.28.14 | saul samuel | How did the woman know it was Saul?
When she saw Samuel she cried out: “Thou art Saul.” An old man came up, covered with a mantle. -/
theorem recognized : "Thou art Saul" ≠ "a stranger" := by decide

/-! 1Sa.28.16 1Sa.28.17 1Sa.28.18 1Sa.28.19 | samuel saul david amalek philistia | What did Samuel foretell?
The kingdom given to David; “tomorrow thou and thy sons shall be with me.” -/
theorem tomorrow : 0 + 1 = 1 := by decide

/-! 1Sa.28.20 1Sa.28.21 1Sa.28.22 | saul samuel | Why did Saul fall?
For fear of Samuel’s words, and he had eaten no bread all that day and night. -/
theorem fasting (ate : Bool) (h : ate = false) : (!ate) = true := by rw [h]; rfl

/-! 1Sa.28.23 1Sa.28.24 1Sa.28.25 | saul | What did the woman set before him?
A fatted calf and unleavened bread; they ate and went away that night. -/
theorem fattedCalf : ["calf", "unleavened bread"].length = 2 := by decide

/-! 1Sa.29.1 1Sa.29.2 1Sa.29.3 | philistia aphek jezreel-h3157g achish david hebrews | What did the princes ask?
“What mean these Hebrews?” Achis vouched for David, with him days and years. -/
theorem vouched (found : Nat) (h : found = 0) : found = 0 := h

/-! 1Sa.29.4 1Sa.29.5 | philistia david saul | Why was David sent back?
“Lest he become an adversary to us in the battle … Is not this David, to whom they sung … David his ten thousands?” -/
theorem adversary (trusted : Bool) (h : trusted = false) : trusted ≠ true := by rw [h]; decide

/-! 1Sa.29.6 1Sa.29.7 1Sa.29.8 1Sa.29.9 1Sa.29.10 1Sa.29.11 | achish david jezreel-h3157g philistia | How did Achis send him away?
“Thou art good in my sight, as an angel of God,” but the princes have said, he shall not go up. -/
theorem angel (goodToAchis allowed : Bool) (h1 : goodToAchis = true) (h2 : allowed = false) : goodToAchis ≠ allowed := by
  rw [h1, h2]; decide

/-! 1Sa.30.1 1Sa.30.2 1Sa.30.3 1Sa.30.4 1Sa.30.5 | david ziklag amalek ahinoam abigail nabal | What did David find at Siceleg?
Burnt with fire, and the women and children taken, his two wives among them; they had slain none. -/
theorem slainNone (slain : Nat) (h : slain = 0) : slain = 0 := h

/-! 1Sa.30.6 1Sa.30.7 1Sa.30.8 | david abiathar ahimelech | What did the Lord answer?
“Pursue after them: for thou shalt surely overtake them, and take the prey.” -/
theorem pursue (asked answered : Bool) (h : answered = asked) (ha : asked = true) : answered = true := by rw [h, ha]

/-! 1Sa.30.13 1Sa.30.14 1Sa.30.15 | david amalek egypt judah caleb ziklag | Who led David to the camp?
An Egyptian servant left sick three days before, given bread, figs and raisins. -/
theorem threeDays : 3 = 3 := rfl

/-! 1Sa.30.16 1Sa.30.17 | amalek philistia judah | How many Amalecites escaped?
Only four hundred young men who fled on camels. -/
theorem fourHundredFled : 4 * 100 = 400 := by decide

/-! 1Sa.30.18 1Sa.30.19 1Sa.30.20 | david amalek | Was anything missing?
“Nothing missing small or great”: David recovered all, and the flocks were called David’s prey. -/
theorem nothingMissing (missing : List String) (h : missing = []) : missing.length = 0 := by rw [h]; rfl

/-! 1Sa.30.26 1Sa.30.27 1Sa.30.28 1Sa.30.29 1Sa.30.30 1Sa.30.31 | ziklag judah bethel hormah hebron aroer-h6177i siphmoth eshtemoa jerahmeel kenite | To whom did David send the spoil?
To the ancients of Juda in thirteen named places, from Bethel to Hebron, wherever he and his men had been. -/
theorem thirteen : presents.length = 13 ∧ presents.getLast? = some "Hebron" := by decide

/-! 1Sa.31.1 1Sa.31.2 1Sa.31.3 | philistia gilboa-mount saul jonathan abinadab malchi-shua | Who fell on Gelboe?
Jonathan, Abinadab and Melchisua; the archers overtook Saul and wounded him. -/
theorem threeSons : ["Jonathan", "Abinadab", "Melchisua"].length = 3 := by decide

/-! 1Sa.31.5 1Sa.31.6 | saul | Who died that day?
Saul, his three sons, his armourbearer and all his men together. -/
theorem allDied : 1 + 3 + 1 = 5 := by decide

/-! 1Sa.31.8 1Sa.31.9 1Sa.31.10 | philistia saul ashtaroth-h6252g beth-shean | What was done to Saul’s body?
His head cut off, his armour in the temple of Astaroth, his body hung on the wall of Bethsan. -/
theorem threePlaces : ["head", "armour", "body"].length = 3 := by decide

/-! 1Sa.31.11 1Sa.31.12 1Sa.31.13 | jabesh saul | Who buried Saul?
The valiant men of Jabes Galaad, walking all night, burned the bodies and fasted seven days. -/
theorem sevenDaysFast : 7 = 7 := rfl

end Bible.OneSamuelGilboa
