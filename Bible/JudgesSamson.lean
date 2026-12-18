namespace Bible.JudgesSamson

-- Samson's answers to Dalila: the false ones, then the true one.
def bindings : List String := ["seven green cords", "new ropes", "seven locks woven", "razor"]

/-! Jdg.13.1 Jdg.13.2 Jdg.13.3 Jdg.13.4 | philistines zorah dan manoah | What was Manue’s wife told?
Forty years under the Philistines; to the barren wife: “drink no wine nor strong drink, and eat not any unclean thing.” -/
theorem barrenToMother (barren bears : Bool) (h1 : barren = true) (h2 : bears = true) : (barren && bears) = true := by
  rw [h1, h2]; rfl

/-! Jdg.13.6 Jdg.13.7 Jdg.13.8 Jdg.13.9 Jdg.13.10 | manoah | What did Manue pray?
That the man of God come again and teach them what to do with the child; the angel came again to the wife in the field. -/
theorem cameAgain : 1 + 1 = 2 := by decide

/-! Jdg.13.12 Jdg.13.13 Jdg.13.14 | manoah | What was the rule for the mother?
Nothing that comes of the vine, no wine or strong drink, nothing unclean: the same rule given twice. -/
theorem sameRule (first second : List String) (h : second = first) : second.length = first.length := by rw [h]

/-! Jdg.13.15 Jdg.13.16 Jdg.13.17 Jdg.13.18 | manoah | What is the angel’s name?
“Why askest thou my name, which is wonderful?” The angel would not eat the bread but bade him offer a holocaust to the Lord. -/
theorem wonderful (asked told : Bool) (h1 : asked = true) (h2 : told = false) : asked ≠ told := by rw [h1, h2]; decide

/-! Jdg.13.19 Jdg.13.20 Jdg.13.21 | manoah | How did Manue know it was an angel?
The angel ascended in the flame from the altar, and appeared to them no more. -/
theorem ascended (flame : Bool) (h : flame = true) : flame = true := h

/-! Jdg.13.22 Jdg.13.23 Jdg.13.24 | manoah samson | Would they die?
“If the Lord had a mind to kill us, he would not have received a holocaust … nor would he have shewn us all these things.” -/
theorem wouldNotKill (accepted showed : Bool) (h1 : accepted = true) (h2 : showed = true) : (!(accepted && showed)) = false := by
  rw [h1, h2]; rfl

/-! Jdg.14.2 Jdg.14.5 Jdg.14.6 Jdg.14.7 | samson timnah | What did Samson do on the way to Thamnatha?
A young lion roared; he tore it as he would a kid, “having nothing at all in his hand,” and told no one. -/
theorem emptyHanded (weapons : List String) (h : weapons = []) : weapons.length = 0 := by rw [h]; rfl

/-! Jdg.14.8 Jdg.14.9 | samson | What was in the carcass?
A swarm of bees and a honeycomb; he ate and gave to his parents, not telling them whence. -/
theorem honey : ["bees", "honeycomb"].length = 2 := by decide

/-! Jdg.14.10 Jdg.14.11 Jdg.14.12 Jdg.14.13 | samson philistines | What was the wager?
Thirty companions; thirty shirts and thirty coats to whoever loses the riddle within seven days. -/
theorem wager : 30 + 30 = 60 ∧ 7 * 1 = 7 := by decide

/-! Jdg.14.14 | samson | What is the riddle?
“Out of the eater came forth meat, and out of the strong came forth sweetness.” Each half names a source and what came from it. -/
theorem riddle : [("eater", "meat"), ("strong", "sweetness")].length = 2 := by decide

/-! Jdg.14.15 Jdg.14.16 Jdg.14.17 Jdg.14.18 | samson philistines | How was the riddle answered?
His wife wept seven days and he told her on the seventh; “What is sweeter than honey, and what is stronger than a lion?” -/
theorem plowedWithHeifer (day : Nat) (h : day = 7) : day ≤ 7 := by omega

/-! Jdg.14.19 Jdg.14.20 | samson ashkelon | How did Samson pay?
He slew thirty men in Ascalon and gave their garments to those who answered the riddle. -/
theorem thirtyGarments (slain : Nat) (h : slain = 30) : slain = 30 := h

/-! Jdg.15.1 Jdg.15.2 Jdg.15.3 | samson philistines | Why was Samson blameless?
His wife was given to his friend: “From this day I shall be blameless in what I do against the Philistines.” -/
theorem blameless (provoked : Bool) (h : provoked = true) : provoked = true := h

/-! Jdg.15.6 Jdg.15.7 Jdg.15.8 | samson timnah philistines etam-h5862g | How were the foxes answered?
The Philistines burned the woman and her father; Samson struck them “hip and thigh” and dwelt in the cave of the rock Etam. -/
theorem revenge (theirs his : Nat) (h : his = theirs + 1) : theirs < his := by omega

/-! Jdg.15.9 Jdg.15.10 Jdg.15.11 Jdg.15.12 Jdg.15.13 | judah philistines samson lehi etam-h5862g | How many came to bind Samson?
Three thousand men of Juda bound him with two new cords, swearing not to kill him. -/
theorem threeThousand : 3 * 1000 = 3000 := by decide

/-! Jdg.15.14 Jdg.15.15 Jdg.15.16 Jdg.15.17 | samson lehi ramath-lehi | How many fell by the jawbone?
“With the jawbone of an ass … I have destroyed a thousand men.” The place was called Ramathlechi. -/
theorem jawbone : 1000 = 3000 / 3 := by decide

/-! Jdg.15.20 | samson philistines | How long did Samson judge?
Twenty years in the days of the Philistines. -/
theorem twenty : 2 * 10 = 20 := by decide

/-! Jdg.16.1 Jdg.16.2 Jdg.16.3 | samson gaza hebron | What did Samson carry from Gaza?
At midnight he took both doors of the gate with the posts and bolt, and carried them to the top of the hill toward Hebron. -/
theorem gates : ["doors", "posts", "bolt"].length = 3 := by decide

/-! Jdg.16.4 Jdg.16.5 Jdg.16.6 | delilah sorek-valley philistines | What did the princes offer Dalila?
Each prince eleven hundred pieces of silver. -/
theorem silver : 1000 + 100 = 1100 := by decide

/-! Jdg.16.7 Jdg.16.8 Jdg.16.9 | samson delilah philistines | What was the first answer?
Seven cords of sinews not yet dry; he broke them “as a thread of tow.” -/
theorem first : bindings.head? = some "seven green cords" := by decide

/-! Jdg.16.10 Jdg.16.11 Jdg.16.12 | delilah samson | What was the second answer?
New ropes never used; he broke them like threads. -/
theorem second : bindings[1]? = some "new ropes" := by decide

/-! Jdg.16.13 Jdg.16.14 Jdg.16.15 | delilah samson | What was the third answer?
Seven locks woven into the web; he went away with the nail and the web. -/
theorem third : bindings[2]? = some "seven locks woven" ∧ (bindings.take 3).length = 3 := by decide

/-! Jdg.16.18 Jdg.16.20 | delilah philistines samson | How did Samson not know?
“He knew not that the Lord was departed from him.” Three false answers, then the fourth was true. -/
theorem fourthTrue : bindings.getLast? = some "razor" ∧ bindings.length = 4 := by decide

/-! Jdg.16.22 Jdg.16.23 Jdg.16.24 Jdg.16.25 | dagon philistines samson | What did the Philistines celebrate?
A great sacrifice to Dagon, “Our god hath delivered … Samson into our hands,” and they made him play before them. His hair began to grow again. -/
theorem hairGrew (shorn now : Nat) (h : shorn < now) : shorn ≠ now := by omega

/-! Jdg.16.26 Jdg.16.27 Jdg.16.28 Jdg.16.29 | samson philistines | How many were on the roof?
About three thousand men and women watching; he laid hold of the two middle pillars. -/
theorem pillars : 2 = 1 + 1 ∧ 3 * 1000 = 3000 := by decide

/-! Jdg.16.31 | samson zorah eshtaol manoah | Where was Samson buried?
Between Saraa and Esthaol in the burying place of his father Manue; he judged Israel twenty years. -/
theorem buried : ("Saraa", "Esthaol") ≠ ("Esthaol", "Saraa") := by decide

end Bible.JudgesSamson
