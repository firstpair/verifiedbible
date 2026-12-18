namespace Bible.ExodusCalf

/-! Exo.29.2 Exo.29.3 Exo.29.7 Exo.29.8 Exo.29.9 Exo.29.10 Exo.29.11 | aaron | What goes in the basket?
“Unleavened bread, and a cake without leaven, tempered with oil, wafers also unleavened anointed with oil.” Three kinds of bread, with the calf and two rams. -/
theorem basket : ["bread", "cake", "wafers"].length = 3 ∧ 1 + 2 = 3 := by decide

/-! Exo.29.13 Exo.29.14 |  | What of the sin calf is burnt outside the camp?
The fat, the caul and the two kidneys go on the altar. “The flesh of the calf and the hide and the dung, thou shalt burn abroad.” Nothing of it is eaten: what is on the altar and what is burnt outside cover the whole. -/
theorem sinCalf : (["fat", "caul", "kidneys"] ++ ["flesh", "hide", "dung"]).length = 6 ∧
    (["fat", "caul", "kidneys"] ++ ["flesh", "hide", "dung"]).Nodup := by decide

/-! Exo.29.15 Exo.29.16 Exo.29.17 Exo.29.18 | aaron | How much of the first ram is burnt?
“Thou shalt offer the whole ram for a burnt offering.” The whole is burnt, so nothing remains. -/
theorem wholeRam (ram burnt : Nat) (h : burnt = ram) : ram - burnt = 0 := by omega

/-! Exo.29.19 Exo.29.20 Exo.29.21 | aaron | Where is the blood of the second ram put?
On “the tip of the right ear … and upon the thumbs and great toes of their right hand and foot.” Three places, all on the right. -/
theorem rightSide : ["ear", "thumb", "great toe"].length = 3 := by decide

/-! Exo.29.22 Exo.29.23 Exo.29.24 Exo.29.25 | aaron | Which bread is lifted with the fat?
“One roll of bread, a cake tempered with oil, a wafer” — one of each of the three kinds in the basket. -/
theorem oneOfEach : ["roll", "cake", "wafer"].length = ["bread", "cake", "wafers"].length := by decide

/-! Exo.29.26 Exo.29.28 Exo.29.29 Exo.29.30 Exo.29.31 Exo.29.32 | aaron israel | Who succeeds to the vesture?
“The holy vesture, which Aaron shall use, his sons shall have after him.” The son appointed high priest wears it seven days. -/
theorem vesture : ["Aaron", "son"].idxOf "Aaron" < ["Aaron", "son"].idxOf "son" := by decide

/-! Exo.29.35 Exo.29.36 Exo.29.37 | aaron | How many sin calves in the consecration?
Seven days, “a calf for sin every day.” Seven calves. -/
theorem sevenCalves : 7 * 1 = 7 := by decide

/-! Exo.29.38 Exo.29.39 Exo.29.40 Exo.29.41 Exo.29.42 |  | How many lambs in a year of the daily offering?
“Two lambs of a year old every day continually. One lamb in the morning and another in the evening.” In seven days that is fourteen lambs, and each lamb has a fourth of a hin of oil and of wine. -/
theorem daily (days : Nat) : 2 * days = days + days ∧ 2 * 7 = 14 := ⟨by omega, by decide⟩

/-! Exo.29.43 Exo.29.44 Exo.29.45 Exo.29.46 | aaron israel egypt | Why did the Lord bring them out of Egypt?
“That I might abide among them.” The dwelling is the purpose of the exodus. -/
theorem abide (brought abides : Prop) (purpose : brought → abides) (h : brought) : abides := purpose h

/-! Exo.30.1 Exo.30.2 Exo.30.3 Exo.30.4 Exo.30.5 Exo.30.6 Exo.30.9 |  | How does the altar of incense compare with the altar of holocausts?
The incense altar is a cubit by a cubit and two high, the altar of holocausts five by five and three high. The base of the one is a twenty-fifth of the other’s. -/
theorem incenseAltar : 1 * 1 * 25 = 5 * 5 ∧ 2 < 3 := by decide

/-! Exo.30.11 Exo.30.13 Exo.30.14 Exo.30.15 Exo.30.16 | israel | What is the half sicle in obols?
“A sicle hath twenty obols. Half a sicle shall be offered.” Ten obols. The rich give no more and the poor no less, so each gives the same. -/
theorem halfSicle : 20 / 2 = 10 ∧ (fun (rich poor : Nat) => rich = 10 ∧ poor = 10) 10 10 := by decide

/-! Exo.30.17 Exo.30.21 Exo.30.22 | moses | How long is the law of washing?
“It shall be an everlasting law to him, and to his seed by successions.” It holds in every generation. -/
theorem everlasting (holds : Nat → Prop) (law : ∀ g, holds g) (g : Nat) : holds g := law g

/-! Exo.30.25 Exo.30.26 Exo.30.27 Exo.30.28 Exo.30.29 Exo.30.30 | aaron | What is anointed with the oil?
The tabernacle, the ark, the table, the candlestick, the altar of incense and the altar of holocaust: six things, then Aaron and his sons. -/
theorem anointed : ["tabernacle", "ark", "table", "candlestick", "incense altar", "holocaust altar"].length = 6 := by decide

/-! Exo.30.35 Exo.30.36 Exo.30.38 |  | Who perishes for the incense?
“What man soever shall make the like, to enjoy the smell thereof, he shall perish.” Making it for his own pleasure is the offence. -/
theorem incense (makes forSmell perishes : Prop) (rule : makes ∧ forSmell → perishes) (h1 : makes) (h2 : forSmell) : perishes :=
  rule ⟨h1, h2⟩

/-! Exo.31.1 Exo.31.2 Exo.31.3 Exo.31.4 Exo.31.5 Exo.31.6 | bezalel uri hur judah oholiab ahisamach dan | Who are called to build?
“Beseleel the son of Uri the son of Hur of the tribe of Juda … Ooliab the son of Achisamech of the tribe of Dan.” Two builders from two tribes. -/
theorem builders : ("Beseleel", "Juda") ≠ ("Ooliab", "Dan") := by decide

/-! Exo.31.7 Exo.31.8 Exo.31.9 Exo.31.10 Exo.31.11 | aaron | How many works are entrusted to them?
The tabernacle, the ark, the propitiatory, the table, the candlestick, the altars, the laver, the vestments, the oil and the incense. -/
theorem works : ["tabernacle", "ark", "propitiatory", "table", "candlestick", "altars", "laver", "vestments", "oil", "incense"].length = 10 := by
  decide

/-! Exo.31.12 Exo.31.15 Exo.31.16 Exo.31.18 | moses israel sinai | How is the week divided?
“Six days shall you do work: in the seventh day is the sabbath.” Then he gave Moses the two tables. -/
theorem week : 6 + 1 = 7 := by decide

/-! Exo.32.1 Exo.32.2 Exo.32.3 Exo.32.4 Exo.32.5 Exo.32.6 | aaron moses israel egypt | Where does the gold come from?
“Take the golden earrings from the ears of your wives, and your sons and daughters.” From three groups the gold is gathered into one calf. -/
theorem earrings : ["wives", "sons", "daughters"].length = 3 := by decide

/-! Exo.32.7 Exo.32.9 Exo.32.10 Exo.32.11 Exo.32.12 Exo.32.13 Exo.32.14 | moses abraham isaac israel egypt | What arguments does Moses give?
He pleads three things: they are “thy people,” the Egyptians would speak ill, and the oath to Abraham, Isaac and Israel. “And the Lord was appeased.” -/
theorem plea : ["thy people", "the Egyptians", "the oath"].length = 3 := by decide

/-! Exo.32.16 Exo.32.17 Exo.32.18 | joshua moses | Is the noise the noise of battle?
Josue says, “The noise of battle.” Moses answers, “It is not the cry of men encouraging to fight, nor the shout of men compelling to flee: but I hear the voice of singers.” -/
theorem singers (s : String) (h : s ∈ ["victory", "defeat", "singing"]) (n1 : s ≠ "victory") (n2 : s ≠ "defeat") : s = "singing" := by
  simp at h; rcases h with h | h | h <;> simp_all

/-! Exo.32.19 Exo.32.21 Exo.32.22 Exo.32.23 Exo.32.24 | moses aaron egypt | What does Aaron say came out of the fire?
“I cast it into the fire, and this calf came out.” But the account says he “fashioned them by founders’ work.” The two accounts differ. -/
theorem aaronsAccount : "came out" ≠ "fashioned" := by decide

/-! Exo.32.25 Exo.32.26 Exo.32.27 Exo.32.28 Exo.32.29 | moses levi aaron israel | How many fell that day?
“There were slain that day about three and twenty thousand men.” The sons of Levi did according to Moses’ word. -/
theorem slain : 23000 = 23 * 1000 := by decide

/-! Exo.32.30 Exo.32.33 Exo.32.35 | moses aaron | Whom will the Lord strike out of his book?
“He that hath sinned against me, him will I strike out of my book.” Moses had asked to be struck out in their stead. -/
theorem book {Person : Type} (sinned struck : Person → Prop) (rule : ∀ p, struck p ↔ sinned p) (moses : Person)
    (h : ¬ sinned moses) : ¬ struck moses := fun s => h ((rule moses).mp s)

/-! Exo.33.1 Exo.33.2 Exo.33.3 Exo.33.4 Exo.33.5 Exo.33.6 | moses israel egypt horeb canaan amorites hethite perizzites hivites jebusites | Will the Lord go up in their midst?
“I will not go up with thee, because thou art a stiffnecked people: lest I destroy thee.” The people mourn and lay aside their ornaments by Horeb. -/
theorem notGoUp (goesUp destroys : Prop) (h : goesUp → destroys) (spare : ¬ destroys) : ¬ goesUp :=
  fun g => spare (h g)

/-! Exo.33.8 Exo.33.9 Exo.33.10 Exo.33.11 | moses joshua nun | Who stays in the tabernacle?
The Lord speaks to Moses “face to face, as a man is wont to speak to his friend.” When Moses returns, “his servant Josue the son of Nun … departed not from the tabernacle.” -/
theorem josue : "Josue" ≠ "Moses" := by decide

/-! Exo.33.12 Exo.33.13 Exo.33.14 Exo.33.17 Exo.33.18 Exo.33.19 Exo.33.21 Exo.33.22 | moses | What may Moses see?
“Shew me thy glory.” He is set in a hole of the rock and protected “till I pass.” He sees after the passing, not before. -/
theorem afterPassing (pass sees : Nat) (h : pass < sees) : ¬ sees ≤ pass := by omega

/-! Exo.34.1 Exo.34.2 Exo.34.3 Exo.34.4 Exo.34.5 | moses sinai | Who hews the second tables?
“Hew thee two tables of stone like unto the former.” The first were “the work of God.” The second tables are hewn by Moses, and the writing is the Lord’s. -/
theorem secondTables : ("first", "God") ≠ ("second", "Moses") := by decide

/-! Exo.34.6 Exo.34.7 Exo.34.8 Exo.34.9 Exo.34.10 | moses | How far does mercy reach compared with visiting?
He keeps mercy “unto thousands” and renders iniquity “unto the third and fourth generation.” A thousand exceeds four. -/
theorem mercy : 4 < 1000 := by decide

/-! Exo.34.11 Exo.34.12 Exo.34.13 Exo.34.15 Exo.34.16 | amorites canaan hethite perizzites hivites jebusites | What must be done to their worship?
“Destroy their altars, break their statues, and cut down their groves.” Three acts against three things. -/
theorem destroy : ["altars", "statues", "groves"].length = 3 := by decide

/-! Exo.34.19 Exo.34.22 Exo.34.23 Exo.34.24 | israel | How often do the males appear?
“Three times in a year all thy males shall appear.” No man lies in wait for their land while they go up. -/
theorem threeTimes : 3 * 1 = 3 := by decide

/-! Exo.34.29 Exo.34.30 Exo.34.31 Exo.34.32 Exo.34.33 Exo.34.34 Exo.34.35 | moses aaron israel sinai | When does Moses wear the veil?
He takes it off when he goes in to the Lord, and covers his face again when he has spoken to the people. In each visit the veil is off in the tabernacle and on afterwards. -/
theorem veil : [("in", false), ("speaking", false), ("after", true)].map (·.2) = [false, false, true] := by decide

end Bible.ExodusCalf
