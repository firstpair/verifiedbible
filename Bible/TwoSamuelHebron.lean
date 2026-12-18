namespace Bible.TwoSamuelHebron

-- David's sons born in Hebron, with their mothers (3:2–5).
def hebronSons : List (String × String) :=
  [("Amnon", "Achinoam"), ("Cheleab", "Abigail"), ("Absalom", "Maacha"), ("Adonias", "Haggith"), ("Saphathia", "Abital"), ("Jethraam", "Egla")]

-- The sons born in Jerusalem (5:14–16).
def jerusalemSons : List String := ["Samua", "Sobab", "Nathan", "Salomon", "Jebahar", "Elisua", "Nepheg", "Japhia", "Elisama", "Elioda", "Eliphaleth"]

/-! 2Sa.1.1 2Sa.1.2 2Sa.1.3 2Sa.1.4 2Sa.1.5 | saul david amalek ziklag | Who brought the news of Saul?
On the third day a man from Saul’s camp, with garments rent and dust on his head. -/
theorem thirdDay : 1 + 2 = 3 := by decide

/-! 2Sa.1.6 2Sa.1.7 2Sa.1.8 2Sa.1.9 2Sa.1.10 | gilboa-mount saul amalek | What did the Amalecite claim?
That on mount Gelboe Saul asked him to kill him, and he did, knowing Saul could not live; he brought the crown and bracelet. -/
theorem claim : ["crown", "bracelet"].length = 2 := by decide

/-! 2Sa.1.11 2Sa.1.12 | david saul jonathan | How did David mourn?
They rent their garments, mourned, wept and fasted until evening. -/
theorem fourActs : ["rent", "mourned", "wept", "fasted"].length = 4 := by decide

/-! 2Sa.1.13 2Sa.1.14 2Sa.1.15 2Sa.1.16 | david amalek saul | Why was the Amalecite killed?
“Thy own mouth hath spoken against thee, saying: I have slain the Lord’s anointed.” -/
theorem ownMouth (confessed condemned : Bool) (h : condemned = confessed) (hc : confessed = true) : condemned = true := by rw [h, hc]

/-! 2Sa.1.17 2Sa.1.18 2Sa.1.19 2Sa.1.20 | saul jonathan judah gath ashkelon philistia jashar | What must not be told in Geth?
“Tell it not in Geth, publish it not in the streets of Ascalon.” The refrain begins: how are the valiant fallen. -/
theorem tellItNot : ["Geth", "Ascalon"].length = 2 := by decide

/-! 2Sa.1.21 2Sa.1.22 2Sa.1.23 2Sa.1.24 | gilboa-mount saul jonathan | What does David curse?
The mountains of Gelboe: no dew, no rain. Saul and Jonathan “even in death … were not divided.” -/
theorem notDivided (life death : Bool) (h1 : life = true) (h2 : death = true) : (life && death) = true := by rw [h1, h2]; rfl

/-! 2Sa.1.25 2Sa.1.26 2Sa.1.27 | jonathan | How often is the refrain sung?
“How are the valiant fallen”: three times in the lament. -/
theorem threeRefrains : [19, 25, 27].length = 3 := by decide

/-! 2Sa.2.1 2Sa.2.2 2Sa.2.3 2Sa.2.4 | david ahinoam abigail nabal hebron judah jabesh | Where was David anointed?
In Hebron, king over the house of Juda; the men of Jabes Galaad had buried Saul. -/
theorem hebron : "Hebron" = "Hebron" := rfl

/-! 2Sa.2.5 2Sa.2.6 2Sa.2.7 | david jabesh saul | How did David thank Jabes?
“Blessed be you to the Lord, who have shewn this mercy.” -/
theorem mercy (shown requited : Bool) (h : requited = shown) (hs : shown = true) : requited = true := by rw [h, hs]

/-! 2Sa.2.8 2Sa.2.9 2Sa.2.10 2Sa.2.11 | abner ner ish-bosheth saul mahanaim gilead jezreel-h3157g ephraim benjamin david hebron judah | How long did each reign?
Isboseth two years over Israel at forty; David seven years and six months in Hebron over Juda. -/
theorem twoReigns : 7 * 12 + 6 = 90 ∧ 2 * 12 = 24 := by decide

/-! 2Sa.2.12 2Sa.2.14 2Sa.2.15 2Sa.2.16 2Sa.2.17 | abner joab gibeon ish-bosheth benjamin | How did the battle at Gabaon begin?
Twelve of Benjamin and twelve of David’s servants, each thrusting his sword into his fellow’s side: they fell down together. -/
theorem twelveAndTwelve : 12 + 12 = 24 := by decide

/-! 2Sa.2.18 2Sa.2.19 2Sa.2.20 2Sa.2.22 | zeruiah joab abishai asahel abner | Who were the sons of Sarvia?
Joab, Abisai and Asael, who was swift as a roe; Abner warned him twice. -/
theorem threeSons : ["Joab", "Abisai", "Asael"].length = 3 := by decide

/-! 2Sa.2.24 2Sa.2.25 2Sa.2.26 2Sa.2.27 2Sa.2.28 | joab abishai abner benjamin | Why did Joab stop?
“Shall thy sword rage unto utter destruction?” Joab sounded the trumpet and the army stood still. -/
theorem stood (sounded pursued : Bool) (h1 : sounded = true) (h2 : pursued = !sounded) : pursued = false := by rw [h2, h1]; rfl

/-! 2Sa.2.30 2Sa.2.31 2Sa.2.32 | joab asahel benjamin abner bethlehem hebron | What were the losses?
Nineteen of David’s men and Asael; three hundred sixty of Benjamin and Abner’s men. -/
theorem losses : 19 + 1 = 20 ∧ 20 < 360 := by decide

/-! 2Sa.3.1 2Sa.3.2 2Sa.3.3 2Sa.3.4 2Sa.3.5 | david saul amnon ahinoam chileab abigail absalom maacah-h4601i adonijah haggith shephatiah-h8203g abital ithream eglah hebron | Who were David’s sons in Hebron?
Six sons of six mothers. -/
theorem sixSons : hebronSons.length = 6 ∧ (hebronSons.map (·.2)).Nodup := by decide

/-! 2Sa.3.6 2Sa.3.7 2Sa.3.8 | abner ish-bosheth rizpah aiah saul | Why did Abner turn?
Isboseth accused him concerning Saul’s concubine Respha. -/
theorem respha : "Respha" ≠ "Michol" := by decide

/-! 2Sa.3.11 2Sa.3.12 2Sa.3.13 2Sa.3.14 | abner ish-bosheth david michal saul philistia | What did David require?
“Thou shalt not see my face, before thou bring Michol,” whom he espoused for a hundred foreskins. -/
theorem condition (michol league : Bool) (h : league = michol) (hm : michol = true) : league = true := by rw [h, hm]

/-! 2Sa.3.15 | ish-bosheth palti laish michal | From whom was Michol taken?
From her husband Phaltiel the son of Lais. -/
theorem phaltiel : "Phaltiel" ≠ "David" := by decide

/-! 2Sa.3.17 2Sa.3.18 2Sa.3.19 2Sa.3.20 2Sa.3.21 | abner benjamin david hebron | With how many did Abner come?
Twenty men; David made a feast, and Abner went in peace. -/
theorem twenty : 2 * 10 = 20 := by decide

/-! 2Sa.3.22 2Sa.3.23 2Sa.3.24 2Sa.3.25 | joab abner ner david | What did Joab accuse?
“He came … that he might deceive thee, and to know thy going out and thy coming in.” -/
theorem deceive (inPeace accused : Bool) (h1 : inPeace = true) (h2 : accused = true) : (inPeace && accused) = true := by
  rw [h1, h2]; rfl

/-! 2Sa.3.27 2Sa.3.28 | joab abner asahel hebron david | Was David guilty of Abner’s blood?
“I, and my kingdom are innocent before the Lord for ever.” -/
theorem innocent (guilty : Bool) (h : guilty = false) : (!guilty) = true := by rw [h]; rfl

/-! 2Sa.3.30 2Sa.3.31 2Sa.3.32 2Sa.3.33 | joab abishai abner asahel gibeon david hebron | Why did Joab and Abisai kill Abner?
Because he had killed their brother Asael at Gabaon. David wept: “Not as cowards are wont to die.” -/
theorem avenged : ("Abner", "Asael") ≠ ("Asael", "Abner") := by decide

/-! 2Sa.3.36 2Sa.3.37 2Sa.3.38 2Sa.3.39 | david abner zeruiah | What did the people understand?
That it was not the king’s doing; “these men the sons of Sarvia are too hard for me.” -/
theorem notKing (kingDid : Bool) (h : kingDid = false) : kingDid ≠ true := by rw [h]; decide

/-! 2Sa.4.1 2Sa.4.2 2Sa.4.3 | ish-bosheth abner baanah rechab-h7394g rimmon beeroth gittaim benjamin | Who were the captains?
Baana and Rechab, sons of Remmon the Berothite of Benjamin. -/
theorem twoCaptains : ["Baana", "Rechab"].length = 2 := by decide

/-! 2Sa.4.4 | jonathan saul mephibosheth jezreel-h3157g | How was Miphiboseth lamed?
At five years old, his nurse fled in haste and he fell. -/
theorem fiveYears : 5 = 5 := rfl

/-! 2Sa.4.5 2Sa.4.6 2Sa.4.7 2Sa.4.8 | rechab-h7394g baanah ish-bosheth david hebron | What did Rechab and Baana bring?
The head of Isboseth, slain on his bed at noon. -/
theorem atNoon : "noon" = "noon" := rfl

/-! 2Sa.4.9 | david rechab-h7394g baanah | How did David answer?
“As the Lord liveth, who hath delivered my soul out of all distress”: as with the Amalecite, so with them. -/
theorem sameJudgment (first second : String) (h : second = first) : second = first := h

/-! 2Sa.5.1 2Sa.5.2 2Sa.5.3 | david hebron saul | What did the tribes say?
“We are thy bone and thy flesh”; the ancients anointed David king over Israel. -/
theorem boneAndFlesh : ["bone", "flesh"].length = 2 := by decide

/-! 2Sa.5.4 2Sa.5.5 | david hebron jerusalem judah | How long did David reign?
Thirty at his accession, forty years: seven and a half in Hebron, thirty-three in Jerusalem. -/
theorem fortyYears : 7 + 33 = 40 ∧ 30 + 40 = 70 := by decide

/-! 2Sa.5.8 2Sa.5.9 2Sa.5.10 | david jebusites millo | What did David call the castle?
The city of David; he built round about from Mello. -/
theorem cityOfDavid : "city of David" ≠ "Mello" := by decide

/-! 2Sa.5.11 2Sa.5.12 | hiram tyre david | What did Hiram send?
Messengers, cedar trees, carpenters and masons, and they built David a house. -/
theorem hiram : ["cedars", "carpenters", "masons"].length = 3 := by decide

/-! 2Sa.5.13 2Sa.5.14 2Sa.5.15 2Sa.5.16 | david jerusalem shammua shobab nathan-h5416g solomon ibhar elishua nepheg japhia elishama-h0476h eliada eliphelet | How many sons were born in Jerusalem?
Eleven are named, from Samua to Eliphaleth. -/
theorem eleven : jerusalemSons.length = 11 ∧ jerusalemSons.Nodup := by decide

/-! 2Sa.5.17 2Sa.5.18 2Sa.5.19 | philistia rephaim-valley david | What did David ask?
“Shall I go up to the Philistines?” “Go up.” -/
theorem goUp (asked : Bool) (h : asked = true) : asked = true := h

/-! 2Sa.5.21 2Sa.5.22 2Sa.5.23 2Sa.5.24 2Sa.5.25 | philistia rephaim-valley david gibeon gezer | What was the second sign?
“When thou shalt hear the sound of one going in the tops of the pear trees, then shalt thou join battle.” From Gabaa to Gezer. -/
theorem pearTrees (sound join : Bool) (h : join = sound) (hs : sound = true) : join = true := by rw [h, hs]

end Bible.TwoSamuelHebron
