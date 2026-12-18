namespace Bible.OneSamuelSaul

-- Saul's household named in 14:49–51.
def sauls : List String := ["Jonathan", "Jessui", "Melchisua"]
def daughters : List String := ["Merob", "Michol"]

/-! 1Sa.13.2 1Sa.13.3 1Sa.13.4 | saul jonathan michmash gibeah philistia | How did Saul divide his men?
Three thousand chosen: two thousand with Saul in Machmas, a thousand with Jonathan in Gabaa. Jonathan smote the garrison. -/
theorem threeThousand : 2000 + 1000 = 3000 := by decide

/-! 1Sa.13.5 1Sa.13.6 1Sa.13.7 | philistia michmash beth-aven gad gilead | What army came against Israel?
Thirty thousand chariots, six thousand horsemen and people as the sand; Israel hid in caves and crossed the Jordan. -/
theorem chariots : 30000 / 6000 = 5 := by decide

/-! 1Sa.13.8 1Sa.13.9 1Sa.13.10 | saul samuel gilgal | Did Saul wait the seven days?
He waited seven days; Samuel had not come, and as he finished the holocaust Samuel arrived. -/
theorem sevenDays (waited : Nat) (h : waited = 7) : waited = 7 := h

/-! 1Sa.13.11 1Sa.13.12 1Sa.13.13 1Sa.13.14 | samuel saul gilgal philistia | Why was the kingdom not to continue?
“Thou hast done foolishly.” The Lord sought a man according to his own heart. -/
theorem notContinue (kept continues : Bool) (h : continues = kept) (hk : kept = false) : continues = false := by rw [h, hk]

/-! 1Sa.13.15 1Sa.13.16 1Sa.13.17 1Sa.13.18 | samuel gibeah benjamin saul jonathan philistia ophrah-h6084g shual-h7777a beth-horon-lower zeboim-valley | How many remained with Saul?
About six hundred; the Philistine plunderers went out in three companies, toward Ephra, Beth-horon and the border. -/
theorem sixHundred : 600 / 3 = 200 := by decide

/-! 1Sa.13.19 1Sa.13.20 1Sa.13.21 1Sa.13.22 1Sa.13.23 | philistia michmash | Why had Israel no swords?
No smith was left in Israel; all went down to the Philistines to sharpen ploughshare, spade, axe and rake. Only Saul and Jonathan had swords. -/
theorem twoSwords (armed : List String) (h : armed = ["Saul", "Jonathan"]) : armed.length = 2 := by rw [h]; rfl

/-! 1Sa.14.1 1Sa.14.2 1Sa.14.3 | jonathan saul gibeah migron ahijah ahitub ichabod phinehas-h6372h eli shiloh | Who was with Saul under the pomegranate tree?
About six hundred men, and Achias the son of Achitob, wearing the ephod; the people knew not that Jonathan was gone. -/
theorem achias : ["Heli", "Phinees", "Achitob", "Achias"].length = 4 := by decide

/-! 1Sa.14.4 1Sa.14.5 | jonathan bozez seneh michmash geba | What lay between the passes?
Two sharp rocks, Boses and Sene, one toward Machmas on the north, one toward Gabaa on the south. -/
theorem twoRocks : ("Boses", "north") ≠ ("Sene", "south") := by decide

/-! 1Sa.14.6 1Sa.14.7 1Sa.14.8 1Sa.14.9 1Sa.14.10 | jonathan philistia | What sign did Jonathan set?
“It is easy for the Lord to save either by many, or by few.” If they say “come up,” we go up. -/
theorem sign (comeUp : Bool) : (if comeUp then "go up" else "stand still") = "go up" ↔ comeUp = true := by cases comeUp <;> decide

/-! 1Sa.14.11 1Sa.14.12 1Sa.14.13 1Sa.14.14 1Sa.14.15 | jonathan philistia | How many fell in the first slaughter?
About twenty men, within half an acre; there was a trembling in the camp and the earth quaked. -/
theorem twenty : 20 = 2 * 10 := by decide

/-! 1Sa.14.16 1Sa.14.17 1Sa.14.18 1Sa.14.19 | saul jonathan gibeah benjamin | Who was found missing?
Jonathan and his armourbearer; Saul called for the ark, then said to the priest: “Draw in thy hand.” -/
theorem missing : ["Jonathan", "armourbearer"].length = 2 := by decide

/-! 1Sa.14.20 1Sa.14.21 1Sa.14.22 1Sa.14.23 | hebrews ephraim philistia beth-aven | Who turned against the Philistines?
Every man’s sword was against his neighbour; the Hebrews with the Philistines turned, and those hidden in mount Ephraim pursued. -/
theorem turned (wasWithPhilistines nowWithIsrael : Bool) (h1 : wasWithPhilistines = true) (h2 : nowWithIsrael = true) :
    (wasWithPhilistines && nowWithIsrael) = true := by rw [h1, h2]; rfl

/-! 1Sa.14.24 1Sa.14.25 1Sa.14.26 1Sa.14.27 1Sa.14.28 | saul jonathan | What was Saul’s oath?
“Cursed be the man that shall eat food till evening.” Jonathan did not hear, and tasted honey with the end of his rod. -/
theorem didNotHear (heard ate : Bool) (h1 : heard = false) (h2 : ate = true) : heard ≠ ate := by rw [h1, h2]; decide

/-! 1Sa.14.29 1Sa.14.30 1Sa.14.31 1Sa.14.32 | jonathan philistia michmash aijalon | What did Jonathan say of the oath?
“My father hath troubled the land … how much more if the people had eaten.” They smote from Machmas to Ailon and fell upon the spoil. -/
theorem howMuchMore (little much : Nat) (h : little < much) : ¬ much ≤ little := by omega

/-! 1Sa.14.35 | saul | Which altar was Saul’s first?
“He then first began to build an altar to the Lord.” -/
theorem firstAltar (altars : Nat) (h : altars = 1) : 0 < altars := by omega

/-! 1Sa.14.36 1Sa.14.37 1Sa.14.38 1Sa.14.39 | saul philistia jonathan | Why did God not answer?
“See by whom this sin hath happened … if it was done by Jonathan my son, he shall surely die.” -/
theorem noAnswer (answered : Bool) (h : answered = false) : answered ≠ true := by rw [h]; decide

/-! 1Sa.14.40 1Sa.14.41 1Sa.14.42 | saul jonathan | How did the lot fall?
Saul and Jonathan on one side, the people on the other; Saul and Jonathan were taken, then Jonathan. -/
theorem lots : ["people or Saul and Jonathan", "Saul or Jonathan"].length = 2 := by decide

/-! 1Sa.14.43 1Sa.14.44 1Sa.14.45 1Sa.14.46 | saul jonathan philistia | Was Jonathan put to death?
“Shall Jonathan then die, who hath wrought this great salvation?” The people delivered him. -/
theorem delivered (oath people : Bool) (h1 : oath = true) (h2 : people = true) : (oath && !people) = false := by rw [h1, h2]; rfl

/-! 1Sa.14.47 1Sa.14.48 | saul moab ammon edom zobah philistia amalek | Against whom did Saul fight?
Moab, Ammon, Edom, the kings of Soba, the Philistines, and Amalec. -/
theorem enemies : ["Moab", "Ammon", "Edom", "Soba", "Philistines", "Amalec"].length = 6 := by decide

/-! 1Sa.14.49 1Sa.14.50 1Sa.14.51 1Sa.14.52 | jonathan malchi-shua merab michal ahinoam-h0293g ahimaaz-h0290g abner ner kish abiel saul | Who were Saul’s household?
Sons Jonathan, Jessui and Melchisua; daughters Merob and Michol; wife Achinoam; captain Abner his uncle’s son. -/
theorem household : sauls.length + daughters.length = 5 := by decide

/-! 1Sa.15.1 1Sa.15.2 1Sa.15.3 | samuel saul amalek egypt | What was the charge against Amalec?
“I have reckoned up all that Amalec hath done to Israel … spare him not.” -/
theorem spareNot (spare : Bool) (h : spare = false) : (!spare) = true := by rw [h]; rfl

/-! 1Sa.15.6 1Sa.15.7 | kenite amalek havilah-h2341j shur egypt | Why did the Cinite depart?
“Thou hast shewn kindness to all the children of Israel.” Saul smote Amalec from Hevila to Sur. -/
theorem kindness (kind spared : Bool) (h : spared = kind) (hk : kind = true) : spared = true := by rw [h, hk]

/-! 1Sa.15.8 1Sa.15.9 | agag amalek saul | What did Saul spare?
Agag and the best of the flocks; what was vile they destroyed. -/
theorem spared : ["Agag", "best of the flocks"].length = 2 := by decide

/-! 1Sa.15.10 1Sa.15.11 1Sa.15.12 1Sa.15.13 1Sa.15.14 | samuel saul carmel gilgal | What betrayed Saul?
“What meaneth then this bleating of the flocks, which soundeth in my ears?” -/
theorem bleating (fulfilled bleating : Bool) (h : bleating = true) (h2 : fulfilled = !bleating) : fulfilled = false := by
  rw [h2, h]; rfl

/-! 1Sa.15.16 1Sa.15.17 1Sa.15.18 1Sa.15.19 1Sa.15.20 1Sa.15.21 | samuel saul amalek | What did Saul plead?
That he obeyed, but the people took the spoils as firstfruits to sacrifice. -/
theorem people : "the people took" ≠ "I took" := by decide

/-! 1Sa.15.22 1Sa.15.23 | samuel saul | Does the Lord desire holocausts?
“Obedience is better than sacrifices”: to rebel is like witchcraft, to refuse to obey like idolatry. -/
theorem obedienceBetter (sacrifice obedience : Nat) (h : sacrifice < obedience) : ¬ obedience ≤ sacrifice := by omega

/-! 1Sa.15.24 1Sa.15.25 1Sa.15.26 1Sa.15.27 1Sa.15.28 1Sa.15.29 | saul samuel | What did the torn mantle mean?
“The Lord hath rent the kingdom of Israel from thee this day, and hath given it to thy neighbour.” -/
theorem rent (torn given : Bool) (h : given = torn) (ht : torn = true) : given = true := by rw [h, ht]

/-! 1Sa.15.30 1Sa.15.31 1Sa.15.32 1Sa.15.33 | saul samuel agag amalek gilgal | What became of Agag?
“As thy sword hath made women childless, so shall thy mother be childless among women.” Samuel hewed him in pieces. -/
theorem measure (done suffered : String) (h : suffered = done) : suffered = done := h

/-! 1Sa.15.34 1Sa.15.35 | samuel saul ramatha gibeah | Did Samuel see Saul again?
Not till the day of his death; yet Samuel mourned for Saul. -/
theorem mourned (saw mourned : Bool) (h1 : saw = false) (h2 : mourned = true) : saw ≠ mourned := by rw [h1, h2]; decide

end Bible.OneSamuelSaul
