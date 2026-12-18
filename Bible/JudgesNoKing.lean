namespace Bible.JudgesNoKing

-- The three battles against Gabaa: Israel's losses and Benjamin's.
def israelLost : List Nat := [22000, 18000, 30]
def benjaminArmy : Nat := 25700
def benjaminRemnant : Nat := 600

/-! Jdg.17.1 Jdg.17.2 Jdg.17.3 Jdg.17.4 | micah ephraim | How much silver became the idol?
Eleven hundred pieces were consecrated; the mother gave two hundred to the founder. -/
theorem twoHundred : 200 < 1100 ∧ 1100 - 200 = 900 := by decide

/-! Jdg.17.5 Jdg.17.7 Jdg.17.8 Jdg.17.9 | micah levites bethlehem judah teraphim | Who came to Michas?
A young Levite of Bethlehem Juda, seeking where to sojourn. Michas already had an ephod, theraphim and a son as priest. -/
theorem levite : "Levite" ≠ "son of Michas" := by decide

/-! Jdg.17.10 Jdg.17.11 Jdg.17.12 Jdg.17.13 | micah levites | What was the Levite’s hire?
Ten pieces of silver a year, a double suit of apparel and his food: “Now I know God will do me good.” -/
theorem hire : (10, 2) = ((10 : Nat), (2 : Nat)) := rfl

/-! Jdg.18.1 Jdg.18.2 Jdg.18.3 Jdg.18.4 Jdg.18.5 Jdg.18.6 | dan zorah eshtaol micah levites | How many spies did Dan send?
Five valiant men from Saraa and Esthaol; the Levite told them “Go in peace.” -/
theorem fiveSpies : 5 = 5 := rfl

/-! Jdg.18.7 Jdg.18.8 Jdg.18.9 Jdg.18.10 | laish sidon dan | What did the spies find at Lais?
A people secure, far from Sidon, with no one to help them: “a spacious country … where there is no want.” -/
theorem secure (farFromHelp : Bool) (h : farFromHelp = true) : farFromHelp = true := h

/-! Jdg.18.11 Jdg.18.12 Jdg.18.13 | dan zorah eshtaol kiriath-jearim mahaneh-dan judah ephraim | How many Danites set out?
Six hundred armed men, who camped at Cariathiarim, called the camp of Dan. -/
theorem sixHundred : 6 * 100 = 600 := by decide

/-! Jdg.18.14 Jdg.18.15 Jdg.18.16 Jdg.18.17 | micah dan levites teraphim | What did the five tell the six hundred?
That in Michas’s house were an ephod, theraphim, a graven and a molten god. Four things to take. -/
theorem fourThings : ["ephod", "theraphim", "graven", "molten"].length = 4 := by decide

/-! Jdg.18.18 Jdg.18.19 Jdg.18.20 | levites micah dan | Why did the Levite go with them?
“Is it better for thee to be a priest in the house of one man, or in a tribe and family in Israel?” -/
theorem oneOrTribe (household tribe : Nat) (h1 : household = 1) (h2 : 1 < tribe) : household < tribe := by omega

/-! Jdg.18.21 Jdg.18.22 Jdg.18.23 Jdg.18.24 Jdg.18.25 Jdg.18.26 | micah dan | What did Michas protest?
“You have taken away my gods which I have made me, and the priest … and do you say: What aileth thee?” He saw they were stronger and went home. -/
theorem stronger (michas dan : Nat) (h : michas < dan) : ¬ dan ≤ michas := by omega

/-! Jdg.18.27 Jdg.18.28 Jdg.18.29 | laish sidon beth-rehob dan | What was Lais renamed?
Dan, after their father, the son of Israel; it had no help, being far from Sidon. -/
theorem renamed : ("Lais", "Dan").2 = "Dan" := rfl

/-! Jdg.18.30 Jdg.18.31 | jonathan-h3083g gershom moses dan micah shiloh | Who served the idol of Dan?
Jonathan son of Gersam son of Moses and his sons, all the while the house of God was in Silo. -/
theorem jonathan : ["Moses", "Gersam", "Jonathan"].length = 3 := by decide

/-! Jdg.19.1 Jdg.19.2 Jdg.19.3 Jdg.19.4 | levites ephraim bethlehem | How long did the Levite stay at first?
His concubine left him for four months; reconciled, he tarried three days in his father-in-law’s house. -/
theorem threeDays : 3 < 4 := by decide

/-! Jdg.19.5 Jdg.19.6 Jdg.19.7 Jdg.19.8 Jdg.19.9 | levites bethlehem | How often did the father-in-law delay him?
On the fourth and fifth days, each time with “strengthen thy heart with a morsel of bread.” -/
theorem delayed : [4, 5].length = 2 ∧ 3 + 2 = 5 := by decide

/-! Jdg.19.10 Jdg.19.11 Jdg.19.12 Jdg.19.13 Jdg.19.14 | jebusites jerusalem gibeah ramah benjamin | Why not lodge in Jebus?
“I will not go into the town of another nation, who are not of the children of Israel.” They went on to Gabaa. -/
theorem notJebus (israelite : Bool) (h : israelite = false) : (if israelite then "Jebus" else "Gabaa") = "Gabaa" := by
  rw [h]; rfl

/-! Jdg.19.15 Jdg.19.16 Jdg.19.17 Jdg.19.18 Jdg.19.19 Jdg.19.20 Jdg.19.21 | gibeah ephraim bethlehem judah benjamin | Who took them in?
No one but an old man of mount Ephraim returning from the field; they had their own straw, bread and wine. -/
theorem onlyOne (hosts : List String) (h : hosts = ["old man"]) : hosts.length = 1 := by rw [h]; rfl

/-! Jdg.19.22 Jdg.19.23 Jdg.19.24 | gibeah benjamin | What did the old man plead?
“Do not so, my brethren, do not so wickedly … this man is come into my lodging.” -/
theorem guest (lodged : Bool) (h : lodged = true) : lodged = true := h

/-! Jdg.19.25 Jdg.19.26 Jdg.19.27 Jdg.19.28 | gibeah levites | What was found at dawn?
The woman lying at the door with her hands on the threshold; “Arise, and let us be going,” and no answer. -/
theorem noAnswer (answered : Bool) (h : answered = false) : (!answered) = true := by rw [h]; rfl

/-! Jdg.19.29 Jdg.19.30 | israel egypt | How many pieces were sent?
Twelve, into all the borders of Israel: “There was never such a thing done since our fathers came up out of Egypt.” -/
theorem twelve : 12 = 2 * 6 := by decide

/-! Jdg.20.1 Jdg.20.2 Jdg.20.3 | dan beersheba gilead mizpah benjamin | Who gathered at Maspha?
All Israel “as one man from Dan to Bersabee,” four hundred thousand footmen. -/
theorem fourHundredThousand : 4 * 100000 = 400000 := by decide

/-! Jdg.20.4 Jdg.20.5 Jdg.20.6 Jdg.20.7 | gibeah benjamin levites | What did the Levite report?
“I came into Gabaa … they beset the house … and I cut her in pieces … determine what you ought to do.” -/
theorem determine : ["Gabaa", "beset", "pieces", "decide"].length = 4 := by decide

/-! Jdg.20.8 Jdg.20.9 Jdg.20.10 | gibeah benjamin | How were provisions drawn?
Ten men of a hundred, a hundred of a thousand, a thousand of ten thousand: one tenth at each scale. -/
theorem tenth : 100 / 10 = 10 ∧ 1000 / 100 = 10 ∧ 10000 / 1000 = 10 := by decide

/-! Jdg.20.12 Jdg.20.13 Jdg.20.14 | benjamin gibeah | What did Benjamin refuse?
To deliver up the men of Gabaa; they gathered from all their cities to fight. -/
theorem refused (deliver : Bool) (h : deliver = false) : deliver ≠ true := by rw [h]; decide

/-! Jdg.20.15 Jdg.20.16 Jdg.20.17 | benjamin gibeah | How large were the armies?
Benjamin twenty-five thousand and seven hundred, with seven hundred left-handed slingers; Israel four hundred thousand. -/
theorem armies : benjaminArmy = 25000 + 700 ∧ benjaminArmy < 400000 := by decide

/-! Jdg.20.18 Jdg.20.19 Jdg.20.20 Jdg.20.21 | judah shiloh gibeah benjamin | What happened the first day?
“Juda shall be your leader”; Benjamin slew twenty-two thousand of Israel. -/
theorem firstDay : israelLost.head? = some 22000 := by decide

/-! Jdg.20.22 Jdg.20.23 Jdg.20.24 Jdg.20.25 | benjamin gibeah | What happened the second day?
They wept until night and asked again; Benjamin slew eighteen thousand. -/
theorem secondDay : israelLost[1]? = some 18000 ∧ 22000 + 18000 = 40000 := by decide

/-! Jdg.20.26 Jdg.20.27 Jdg.20.28 | bethel phinehas eleazar aaron benjamin | Who stood before the ark?
Phinees son of Eleazar son of Aaron: “Go up: for to morrow I will deliver them into your hands.” -/
theorem phinees : ["Aaron", "Eleazar", "Phinees"].getLast? = some "Phinees" := by decide

/-! Jdg.20.29 Jdg.20.30 Jdg.20.31 Jdg.20.32 Jdg.20.33 Jdg.20.34 | gibeah benjamin baal-tamar | How was the third battle won?
Ambushes round about Gabaa and a feigned flight; about thirty of Israel fell at first. -/
theorem thirdDay : israelLost.getLast? = some 30 := by decide

/-! Jdg.20.35 Jdg.20.36 Jdg.20.37 Jdg.20.38 Jdg.20.39 Jdg.20.40 Jdg.20.41 | benjamin gibeah | What was the sign to the ambush?
A pillar of smoke from the city; Benjamin looked back and saw the city burning. -/
theorem smoke (burning fled : Bool) (h1 : burning = true) (h : fled = burning) : fled = true := by rw [h, h1]

/-! Jdg.20.42 Jdg.20.43 Jdg.20.44 Jdg.20.45 Jdg.20.46 | benjamin rimmon-h7417c gidom | How many of Benjamin fell?
Eighteen thousand, then five thousand, then two thousand: twenty-five thousand in all. -/
theorem fell : 18000 + 5000 + 2000 = 25000 := by decide

/-! Jdg.20.47 Jdg.20.48 | benjamin rimmon-h7417c | How many remained?
Six hundred at the rock Remmon four months; twenty-five thousand slain and six hundred left of twenty-five thousand seven hundred leave a hundred beyond the round count. -/
theorem remnant : benjaminRemnant = 600 ∧ benjaminArmy - 25000 - benjaminRemnant = 100 := by decide

/-! Jdg.21.1 Jdg.21.2 Jdg.21.3 Jdg.21.4 | mizpah shiloh bethel benjamin | What had Israel sworn?
“None of us shall give of his daughters to the children of Benjamin.” They wept: “one tribe is taken away.” -/
theorem oneTribeLess : 12 - 1 = 11 := by decide

/-! Jdg.21.5 Jdg.21.6 Jdg.21.7 Jdg.21.8 Jdg.21.9 | jabesh shiloh mizpah | Who did not come up?
None of Jabes Galaad was found in the camp. -/
theorem jabesAbsent (present : Nat) (h : present = 0) : ¬ 0 < present := by omega

/-! Jdg.21.10 Jdg.21.11 Jdg.21.12 Jdg.21.13 Jdg.21.14 | jabesh shiloh rimmon-h7417c benjamin canaan | How many wives were found?
Four hundred virgins of Jabes Galaad, for six hundred men: two hundred short. -/
theorem shortfall : benjaminRemnant - 400 = 200 := by decide

/-! Jdg.21.15 Jdg.21.16 Jdg.21.17 Jdg.21.18 | benjamin | Why could they not give their own daughters?
“We cannot give them, being bound with an oath and a curse.” -/
theorem bound (oath : Bool) (h : oath = true) : (!oath) = false := by rw [h]; rfl

/-! Jdg.21.19 Jdg.21.20 Jdg.21.21 | shiloh bethel shechem lebonah | Where were the rest to find wives?
At the yearly solemnity in Silo, between Bethel and Lebona, when the daughters came out to dance. -/
theorem dance : ("Bethel", "Lebona") ≠ ("Lebona", "Bethel") := by decide

/-! Jdg.21.22 Jdg.21.23 Jdg.21.24 | benjamin | Were the fathers forsworn?
“You did not give them”: taken, not given, so the oath held. Each returned to his inheritance. -/
theorem notGiven (given taken : Bool) (h1 : given = false) (h2 : taken = true) : given ≠ taken := by rw [h1, h2]; decide

end Bible.JudgesNoKing
