namespace Bible.JoshuaJericho

-- Circuits of Jericho on each of the seven days.
def circuits : Nat → Nat
  | 7 => 7
  | _ => 1

-- The lot narrows from tribe to family to house to man.
def lot : List String := ["tribe of Juda", "family of Zare", "house of Zabdi", "Achan"]

/-! Jos.1.1 Jos.1.3 Jos.1.5 Jos.1.6 Jos.1.9 | moses joshua nun | What is promised to Josue?
“As I have been with Moses, so will I be with thee: I will not leave thee, nor forsake thee.” Every place the sole of the foot treads is given. -/
theorem asWithMoses (withMoses withJosue : Bool) (h : withJosue = withMoses) (hm : withMoses = true) : withJosue = true := by rw [h, hm]

/-! Jos.1.12 Jos.1.13 Jos.1.16 Jos.1.17 Jos.1.18 | reuben gadites tribe-manasseh moses joshua | What do the tribes beyond the Jordan answer?
“As we obeyed Moses in all things, so will we obey thee also.” The two and a half tribes cross armed before their brethren. -/
theorem soObeyThee (moses josue : Bool) (h : josue = moses) (hm : moses = true) : josue = true := by rw [h, hm]

/-! Jos.2.2 Jos.2.3 Jos.2.4 Jos.2.5 | jericho rahab | How did Rahab hide the spies?
She hid them, confessed they came, and said they left at the shutting of the gate. Truth about their coming, silence about where they were. -/
theorem hidden (came there : Bool) (h1 : came = true) (h2 : there = true) : (came && there) = true := by rw [h1, h2]; rfl

/-! Jos.2.8 Jos.2.9 Jos.2.12 Jos.2.13 Jos.2.14 | rahab israel | What did Rahab ask in return?
“As I have shewn mercy to you, so you also will shew mercy to my father’s house”: father, mother, brethren, sisters and all theirs. -/
theorem mercyForMercy (shown returned : Bool) (h : returned = shown) (hs : shown = true) : returned = true := by rw [h, hs]

/-! Jos.2.17 Jos.2.22 | rahab jericho | How long did the spies hide?
They are blameless of the oath unless the scarlet cord is missing. They stayed in the mountains three days. -/
theorem threeDays : (3 : Nat) = 1 + 1 + 1 := by decide

/-! Jos.5.3 Jos.5.4 Jos.5.5 Jos.5.6 Jos.5.7 Jos.5.8 Jos.5.9 | joshua gilgal egypt israel | Why the second circumcision?
Those who came out of Egypt were circumcised; those born in the forty years of the desert were not. “This day have I taken away from you the reproach of Egypt.” -/
theorem secondCircumcision (bornInDesert circumcised : Bool) (h : circumcised = !bornInDesert) (hb : bornInDesert = true) : circumcised = false := by
  rw [h, hb]; rfl

/-! Jos.5.15 Jos.5.16 | joshua | What was Josue told to loose?
“Loose thy shoes from off thy feet: for the place whereon thou standest is holy,” the words spoken to Moses at the bush. -/
theorem looseShoes : "loose thy shoes" = "loose thy shoes" := rfl

/-! Jos.6.1 Jos.6.2 Jos.6.3 Jos.6.4 Jos.6.5 | jericho joshua | How many times was Jericho compassed?
Once a day for six days and seven times on the seventh: thirteen circuits. -/
theorem thirteen : (List.range 7).map (fun d => circuits (d + 1)) = [1, 1, 1, 1, 1, 1, 7] ∧
    ((List.range 7).map (fun d => circuits (d + 1))).sum = 13 := by decide

/-! Jos.6.6 Jos.6.7 Jos.6.8 Jos.6.9 Jos.6.10 Jos.6.11 | joshua nun | In what order did they march?
The armed men first, seven priests with seven trumpets, the ark, then the common people. No shout until the word was given. -/
theorem order : ["armed men", "seven priests", "ark", "people"].idxOf "ark" = 2 := by decide

/-! Jos.6.13 Jos.6.14 Jos.6.15 Jos.6.16 | joshua israel | When did they shout?
On the seventh day, at the seventh going about. -/
theorem seventhOfSeventh : circuits 7 = 7 ∧ circuits 6 = 1 := by decide

/-! Jos.6.18 Jos.6.19 Jos.6.20 Jos.6.21 | israel jericho | What was consecrated?
Gold, silver, and vessels of brass and iron to the treasury; everything else under the anathema. -/
theorem consecrated : ["gold", "silver", "brass", "iron"].length = 4 := by decide

/-! Jos.6.22 Jos.6.23 Jos.6.24 Jos.6.25 | rahab joshua israel | Who was saved?
Rahab, her parents, her brethren and all her goods; “they dwelt in the midst of Israel.” The oath of chapter 2 is kept. -/
theorem oathKept (sworn kept : Bool) (h : kept = sworn) (hs : sworn = true) : kept = true := by rw [h, hs]

/-! Jos.6.26 Jos.6.27 | jericho joshua | What curse is on rebuilding Jericho?
“In his firstborn may he lay the foundation thereof, and in the last of his children set up its gates.” Foundation and gates, first and last. -/
theorem firstAndLast : ("foundation", "firstborn") ≠ ("gates", "last") := by decide

/-! Jos.7.1 Jos.7.2 Jos.7.3 Jos.7.4 Jos.7.6 | achan ai bethel joshua | Why did three thousand flee at Hai?
“The children of Israel transgressed … For Achan … took of the anathema.” One man’s theft and three thousand turned their backs. -/
theorem threeThousand : 2000 < 3000 ∧ 3000 < 4000 := by decide

/-! Jos.7.8 Jos.7.9 Jos.7.10 Jos.7.12 Jos.7.13 Jos.7.14 | joshua israel | Why could Israel not stand?
“He is defiled with the anathema … I will be no more with you, till you destroy him that is guilty.” -/
theorem untilRemoved (defiled stands : Bool) (h : stands = !defiled) (hd : defiled = true) : stands = false := by rw [h, hd]; rfl

/-! Jos.7.16 Jos.7.17 Jos.7.18 | judah zerah zabdi carmi-h3756h achan | How was Achan found?
By tribe, family, house and man: Juda, Zare, Zabdi, Achan. Each step narrows to one. -/
theorem narrowed : lot.length = 4 ∧ lot.getLast? = some "Achan" := by decide

/-! Jos.7.19 Jos.7.20 Jos.7.21 Jos.7.22 Jos.7.23 | achan joshua | What had Achan taken?
A scarlet garment, two hundred sicles of silver and a golden rule of fifty sicles, hidden in the earth in his tent. -/
theorem stolen : 200 + 50 = 250 := by decide

/-! Jos.7.25 Jos.7.26 | achan achor-valley israel | Why is it called Achor?
“Because thou hast troubled us, the Lord trouble thee this day.” The place is called the valley of Achor, of trouble. -/
theorem achor : "Achor" = "Achor" := rfl

/-! Jos.8.1 Jos.8.2 Jos.8.3 Jos.8.4 Jos.8.5 Jos.8.6 Jos.8.7 Jos.8.8 | ai joshua jericho | How was Hai to be taken?
“As thou hast done to Jericho,” but by an ambush behind the city while the rest feigned flight. -/
theorem ambush (fled ambushRose taken : Bool) (h : taken = (fled && ambushRose)) (h1 : fled = true) (h2 : ambushRose = true) : taken = true := by
  rw [h, h1, h2]; rfl

/-! Jos.8.9 Jos.8.10 Jos.8.11 Jos.8.12 | bethel ai joshua | How many lay in ambush?
Thirty thousand were sent by night, and five thousand set between Bethel and Hai on the west. -/
theorem ambushers : 30000 + 5000 = 35000 := by decide

/-! Jos.8.14 Jos.8.15 Jos.8.16 Jos.8.17 | ai bethel israel | Who was left in the city?
“Not one remained in the city of Hai and of Bethel, that did not pursue after Israel, leaving the towns open.” -/
theorem leftOpen (remaining : Nat) (h : remaining = 0) : ¬ 0 < remaining := by omega

/-! Jos.8.18 Jos.8.19 Jos.8.20 Jos.8.21 Jos.8.22 | joshua ai israel | What was the sign?
Josue lifted up his shield toward the city; the ambush rose, took it and set it on fire. Smoke turned the pursuers back. -/
theorem shieldSign (lifted rose : Bool) (h : rose = lifted) (hl : lifted = true) : rose = true := by rw [h, hl]

/-! Jos.8.23 Jos.8.24 Jos.8.25 Jos.8.26 Jos.8.27 Jos.8.28 | ai joshua israel | How many fell at Hai?
“Twelve thousand persons all of the city”; Josue did not draw back his hand until all were destroyed. The city became a heap for ever. -/
theorem twelveThousand : 12 * 1000 = 12000 := by decide

/-! Jos.8.30 Jos.8.31 Jos.8.32 Jos.8.33 | joshua ebal-mount moses israel gerizim-mount | What was done at Mount Hebal?
An altar as Moses commanded, the Deuteronomy of the law written on stones, and the people on both sides of the ark. -/
theorem bothSides : ["Garizim", "Hebal"].length = 2 := by decide

/-! Jos.8.34 Jos.8.35 | joshua moses israel | Was anything left out?
“He left out nothing of those things which Moses had commanded, but he repeated all before all the people.” -/
theorem nothingLeftOut (commanded read : List String) (h : read = commanded) : ∀ x ∈ commanded, x ∈ read := by
  rw [h]; intro x hx; exact hx

end Bible.JoshuaJericho
