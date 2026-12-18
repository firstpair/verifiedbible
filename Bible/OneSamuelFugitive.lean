namespace Bible.OneSamuelFugitive

-- Abigail's gift to David (25:18).
def abigailGift : List (String × Nat) := [("loaves", 200), ("vessels of wine", 2), ("sheep", 5), ("measures of parched corn", 5), ("bunches of raisins", 100), ("cakes of figs", 200)]

/-! 1Sa.20.1 1Sa.20.2 1Sa.20.3 1Sa.20.4 | david jonathan naioth ramatha saul | How near was David to death?
“There is but one step, as I may say, between me and death.” Jonathan: whatever thy soul shall say, I will do. -/
theorem oneStep (steps : Nat) (h : steps = 1) : steps < 2 := by omega

/-! 1Sa.20.5 1Sa.20.6 1Sa.20.7 1Sa.20.8 | david jonathan saul bethlehem | What was David’s test?
The new moon feast: if the king says “It is well,” there is peace; if he is angry, evil is determined. -/
theorem test (angry : Bool) : (if angry then "evil determined" else "peace") = "peace" ↔ angry = false := by cases angry <;> decide

/-! 1Sa.20.9 1Sa.20.10 1Sa.20.11 | jonathan david | Who will bring the answer?
“Come and let us go out into the field.” -/
theorem field : "field" = "field" := rfl

/-! 1Sa.20.12 1Sa.20.13 1Sa.20.14 1Sa.20.15 1Sa.20.16 1Sa.20.17 | jonathan david | What covenant did Jonathan ask?
“Thou shalt not take away thy kindness from my house for ever.” He made a covenant with the house of David. -/
theorem forEver (kept : Bool) (h : kept = true) : kept = true := h

/-! 1Sa.20.18 1Sa.20.19 1Sa.20.20 1Sa.20.21 1Sa.20.22 1Sa.20.23 | jonathan david ezel-stone | What were the arrow signs?
Three arrows by the stone Ezel: “on this side … come thou”; “beyond thee … go in peace.” -/
theorem arrows (beyond : Bool) : (if beyond then "go" else "come") = "go" ↔ beyond = true := by cases beyond <;> decide

/-! 1Sa.20.24 1Sa.20.25 1Sa.20.27 1Sa.20.28 1Sa.20.29 | saul jonathan abner david bethlehem | Who sat at the feast?
Saul by the wall, Jonathan, Abner by Saul’s side; David’s place was empty the first and second day. -/
theorem emptyTwice : 1 + 1 = 2 := by decide

/-! 1Sa.20.30 1Sa.20.31 1Sa.20.32 1Sa.20.33 1Sa.20.34 | saul jonathan jesse david | Why was Jonathan’s kingdom not established?
“As long as the son of Isai liveth upon earth, thou shalt not be established.” Saul cast a spear at Jonathan. -/
theorem notEstablished (davidLives established : Bool) (h : established = !davidLives) (hd : davidLives = true) : established = false := by
  rw [h, hd]; rfl

/-! 1Sa.20.35 1Sa.20.36 1Sa.20.37 1Sa.20.38 1Sa.20.39 1Sa.20.40 | jonathan david | Did the boy understand?
“He knew not at all what was doing: for only Jonathan and David knew the matter.” -/
theorem twoKnew (knew : List String) (h : knew = ["Jonathan", "David"]) : knew.length = 2 ∧ "boy" ∉ knew := by rw [h]; decide

/-! 1Sa.20.41 1Sa.20.42 1Sa.20.43 | david jonathan | How did they part?
David bowed three times; they kissed and wept, “David more”: “Go in peace.” -/
theorem threeBows : 3 = 3 := rfl

/-! 1Sa.21.1 1Sa.21.2 1Sa.21.3 1Sa.21.4 1Sa.21.5 | david ahimelech nob | What did David ask of Achimelech?
Five loaves, or what could be found; there was only holy bread, if the young men were clean from women. -/
theorem fiveLoaves : 5 ≤ 5 := by decide

/-! 1Sa.21.7 1Sa.21.8 1Sa.21.9 | doeg edom saul ahimelech goliath david elah-valley | What weapon was at Nobe?
The sword of Goliath, wrapped in a cloth behind the ephod: “There is none like that, give it me.” -/
theorem goliathsSword : "sword of Goliath" ≠ "spear" := by decide

/-! 1Sa.21.10 1Sa.21.11 1Sa.21.12 1Sa.21.13 1Sa.21.14 1Sa.21.15 | david achish gath | How did David escape Achis?
Feigning madness, scrabbling on the doors and letting his spittle run down his beard: “Have we need of madmen?” -/
theorem feigned (mad seemedMad : Bool) (h1 : mad = false) (h2 : seemedMad = true) : mad ≠ seemedMad := by rw [h1, h2]; decide

/-! 1Sa.22.1 1Sa.22.2 | david adullam | Who gathered at Odollam?
All in distress, in debt and afflicted, about four hundred men. -/
theorem fourHundred : 4 * 100 = 400 := by decide

/-! 1Sa.22.3 1Sa.22.4 1Sa.22.5 | david moab mizpah gad-h1410h hereth judah | Where did David leave his parents?
With the king of Moab in Maspha; Gad the prophet sent him to the forest of Haret in Juda. -/
theorem parentsInMoab : ("Moab", "Haret").1 ≠ ("Moab", "Haret").2 := by decide

/-! 1Sa.22.6 1Sa.22.7 1Sa.22.8 | saul gibeah benjamin jesse jonathan | What did Saul ask the Benjamites?
“Will the son of Isai give every one of you fields and vineyards?” No one told him of Jonathan’s league. -/
theorem noInformer (informed : Nat) (h : informed = 0) : informed = 0 := h

/-! 1Sa.22.9 1Sa.22.10 | doeg edom ahimelech ahitub nob goliath | What did Doeg report?
That Achimelech consulted the Lord for David, gave him victuals and the sword of Goliath. -/
theorem doegReport : ["consulted", "victuals", "sword"].length = 3 := by decide

/-! 1Sa.22.11 1Sa.22.12 1Sa.22.13 1Sa.22.14 1Sa.22.15 | saul ahimelech ahitub jesse david | How did Achimelech answer?
“Who amongst all thy servants is so faithful as David?” He knew nothing of the matter. -/
theorem faithful (knew : Bool) (h : knew = false) : (!knew) = true := by rw [h]; rfl

/-! 1Sa.22.16 1Sa.22.17 | saul ahimelech | Would the guard kill the priests?
The king commanded them, “but the servants of the king would not put forth their hands.” -/
theorem refused (commanded obeyed : Bool) (h1 : commanded = true) (h2 : obeyed = false) : commanded ≠ obeyed := by rw [h1, h2]; decide

/-! 1Sa.22.18 1Sa.22.19 | doeg edom nob | How many priests did Doeg kill?
Eighty-five men that wore the linen ephod, and he smote Nobe the city of the priests. -/
theorem eightyFive : 85 = 80 + 5 := by decide

/-! 1Sa.22.20 1Sa.22.21 1Sa.22.22 1Sa.22.23 | abiathar ahimelech ahitub david doeg | Who escaped?
Abiathar alone fled to David: “He that seeketh my life, seeketh thy life also.” -/
theorem oneEscaped (escaped : List String) (h : escaped = ["Abiathar"]) : escaped.length = 1 := by rw [h]; rfl

/-! 1Sa.23.1 1Sa.23.5 1Sa.23.6 | david keilah philistia abiathar | Whom did David save?
Ceila from the Philistines robbing the barns; Abiathar came with the ephod. -/
theorem ceila (saved : Bool) (h : saved = true) : saved = true := h

/-! 1Sa.23.7 1Sa.23.8 1Sa.23.9 1Sa.23.10 | saul keilah david abiathar | Was Ceila a trap?
“He is shut in, being come into a city that hath gates and bars.” David asked by the ephod. -/
theorem gatesAndBars : ["gates", "bars"].length = 2 := by decide

/-! 1Sa.23.14 1Sa.23.15 1Sa.23.16 1Sa.23.17 1Sa.23.18 | david ziph jonathan saul | What did Jonathan say in the wood?
“Thou shalt reign over Israel, and I shall be next to thee.” They made a covenant. -/
theorem nextToThee (king second : String) (h1 : king = "David") (h2 : second = "Jonathan") : king ≠ second := by rw [h1, h2]; decide

/-! 1Sa.23.19 1Sa.23.20 1Sa.23.21 1Sa.23.22 1Sa.23.23 | ziph saul gibeah hachilah | What did the Ziphites offer?
To deliver David into Saul’s hands: “Consider and see all his lurking holes.” -/
theorem lurking (found : Bool) (h : found = false) : found ≠ true := by rw [h]; decide

/-! 1Sa.23.24 1Sa.23.25 1Sa.23.26 1Sa.23.27 1Sa.23.28 | ziph maon saul david philistia rock-of-escape | How did David escape at Maon?
Saul on one side of the mountain, David on the other; a messenger came: the Philistines have invaded. The Rock of division. -/
theorem twoSides : ("Saul", "this side") ≠ ("David", "other side") := by decide

/-! 1Sa.24.1 1Sa.24.2 1Sa.24.3 | david engedi saul philistia wildgoats-rocks | How many sought David at Engaddi?
Three thousand chosen men, upon the rocks of the wild goats. -/
theorem engaddi : 3 * 1000 = 3000 := by decide

/-! 1Sa.24.5 1Sa.24.6 1Sa.24.7 1Sa.24.8 | david saul | Why did David’s heart strike him?
He cut off only the hem of Saul’s robe: “The Lord be merciful unto me, that I may do no such thing to my master.” -/
theorem hemOnly (cut : String) (h : cut = "hem") : cut ≠ "life" := by rw [h]; decide

/-! 1Sa.24.9 1Sa.24.10 1Sa.24.12 1Sa.24.13 | david saul | What proof did David show?
The hem in his hand: “when I cut off the hem of thy robe, I would not put out my hand against thee.” -/
theorem proof (couldKill killed : Bool) (h1 : couldKill = true) (h2 : killed = false) : couldKill ≠ killed := by rw [h1, h2]; decide

/-! 1Sa.24.15 1Sa.24.16 | david saul | Whom does Saul pursue?
“After a dead dog, after a flea.” -/
theorem flea : ["dead dog", "flea"].length = 2 := by decide

/-! 1Sa.24.17 1Sa.24.18 1Sa.24.19 1Sa.24.20 | saul david | What did Saul confess?
“Thou art more just than I: for thou hast done good to me, and I have rewarded thee with evil.” -/
theorem moreJust (davidGood saulGood : Nat) (h : saulGood < davidGood) : ¬ davidGood ≤ saulGood := by omega

/-! 1Sa.24.21 1Sa.24.22 1Sa.24.23 | saul david | What did Saul ask David to swear?
That he would not destroy his seed nor take away his name. David swore. -/
theorem swore (asked sworn : Bool) (h : sworn = asked) (ha : asked = true) : sworn = true := by rw [h, ha]

/-! 1Sa.25.1 1Sa.25.2 1Sa.25.3 | samuel ramatha paran maon carmel nabal abigail caleb | Who were Nabal and Abigail?
Nabal had three thousand sheep and a thousand goats, churlish and evil; Abigail was prudent and very comely. -/
theorem flocks : 3000 + 1000 = 4000 := by decide

/-! 1Sa.25.4 1Sa.25.5 1Sa.25.6 1Sa.25.7 1Sa.25.8 1Sa.25.9 | david nabal carmel | What did David’s ten men ask?
“We never molested them … give to thy servants whatsoever thy hand shall find.” -/
theorem tenMen : 10 = 10 := rfl

/-! 1Sa.25.10 1Sa.25.11 1Sa.25.12 | nabal david jesse | How did Nabal answer?
“Who is David? … Shall I then take my bread … and give to men whom I know not whence they are?” -/
theorem whoIsDavid (gave : Bool) (h : gave = false) : (!gave) = true := by rw [h]; rfl

/-! 1Sa.25.14 1Sa.25.15 1Sa.25.16 1Sa.25.17 | abigail nabal david | What did the servant tell Abigail?
“They were a wall unto us both by night and day.” Evil is determined against thy husband. -/
theorem wall (night day : Bool) (h1 : night = true) (h2 : day = true) : (night && day) = true := by rw [h1, h2]; rfl

/-! 1Sa.25.18 1Sa.25.19 1Sa.25.20 | abigail nabal david | What did Abigail bring?
Two hundred loaves, two vessels of wine, five sheep, five measures of parched corn, a hundred bunches of raisins and two hundred cakes of figs. -/
theorem gift : abigailGift.length = 6 ∧ (abigailGift.map (·.2)).foldl (· + ·) 0 = 512 := by decide

/-! 1Sa.25.21 1Sa.25.22 | david nabal | What had David sworn?
That he would not leave of all belonging to Nabal one that pisseth against the wall. -/
theorem vainKeeping (kept repaid : Bool) (h1 : kept = true) (h2 : repaid = false) : kept ≠ repaid := by rw [h1, h2]; decide

/-! 1Sa.25.23 1Sa.25.24 1Sa.25.25 1Sa.25.26 1Sa.25.27 | abigail nabal david | What did Abigail plead?
“According to his name, he is a fool”: “Upon me let this iniquity be.” -/
theorem foolByName : "Nabal" = "Nabal" := rfl

/-! 1Sa.25.28 1Sa.25.29 1Sa.25.30 | abigail david | What did Abigail foresee?
A faithful house for David; the soul of David bound in the bundle of the living, the enemies’ souls slung away. -/
theorem bundle (bound slung : Bool) (h1 : bound = true) (h2 : slung = true) : (bound && slung) = true := by rw [h1, h2]; rfl

/-! 1Sa.25.32 1Sa.25.33 1Sa.25.34 1Sa.25.35 | david abigail | What did David bless?
“Blessed be thou, who hast kept me today from coming to blood.” -/
theorem keptFromBlood (shed : Bool) (h : shed = false) : shed ≠ true := by rw [h]; decide

/-! 1Sa.25.36 1Sa.25.37 1Sa.25.38 | abigail nabal | How did Nabal die?
Told in the morning, his heart died within him; after ten days the Lord struck him. -/
theorem tenDays : 10 = 10 := rfl

/-! 1Sa.25.39 1Sa.25.40 1Sa.25.41 1Sa.25.42 | david abigail nabal carmel | Whom did David send for?
Abigail, who came with five damsels and became his wife. -/
theorem fiveDamsels : 5 = 5 := rfl

/-! 1Sa.25.43 1Sa.25.44 | ahinoam jezreel-h3157g david michal saul palti gallim | Who were David’s wives?
Achinoam of Jezrahel and Abigail; Michol was given to Phalti of Gallim. -/
theorem twoWives (wives : List String) (h : wives = ["Achinoam", "Abigail"]) : wives.length = 2 := by rw [h]; rfl

end Bible.OneSamuelFugitive
