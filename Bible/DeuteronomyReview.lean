namespace Bible.DeuteronomyReview

-- The peoples whose land Israel passes by or takes in Deuteronomy 2–3.
inductive Way where
  | passBy
  | take
  deriving DecidableEq, Repr

def route : List (String × Way) :=
  [("Esau in Seir", .passBy), ("Moab", .passBy), ("Ammon", .passBy), ("Sehon of Hesebon", .take), ("Og of Basan", .take)]

/-! Deu.1.2 Deu.1.6 Deu.1.8 | horeb seir-mount kadesh moses abraham isaac israel | How long should the road from Horeb have taken?
“Eleven days’ journey from Horeb by the way of Mount Seir to Cadesbarne,” and they were told, “You have stayed long enough in this mountain.” Forty years were spent on an eleven days’ road. -/
theorem elevenDays : 40 * 365 > 11 := by decide

/-! Deu.1.9 Deu.1.10 Deu.1.11 Deu.1.12 Deu.1.14 Deu.1.18 | moses israel | Why could Moses not bear them alone?
“You are this day as the stars of heaven, for multitude.” One man cannot bear a people that grows past his strength. -/
theorem aloneNotAble (people strength : Nat) (h : strength < people) : ¬ people ≤ strength := by omega

/-! Deu.1.19 Deu.1.20 Deu.1.22 Deu.1.24 Deu.1.25 Deu.1.26 | moses horeb amorites eshcol-valley | What did the spies bring back?
They came to the valley of the cluster and brought its fruits: “The land is good.” And still “you would not go up.” A good report did not bring obedience. -/
theorem goodLand (good wentUp : Bool) (h1 : good = true) (h2 : wentUp = false) : good ≠ wentUp := by rw [h1, h2]; decide

/-! Deu.1.29 Deu.1.31 Deu.1.32 Deu.1.33 Deu.1.34 | moses israel | How had God carried them?
“As a man is wont to carry his little son, all the way.” He went before them by fire at night and a cloud by day, and yet they did not believe. -/
theorem fireAndCloud (night : Bool) : (if night then "fire" else "cloud") ≠ "" := by cases night <;> decide

/-! Deu.1.37 Deu.1.38 Deu.1.39 | moses joshua nun | Who would enter instead?
Moses would not go in; Josue the son of Nun would, with the children of whom it was said they would be captives. -/
theorem josueEnters : "Josue" ≠ "Moses" := by decide

/-! Deu.1.41 Deu.1.44 Deu.1.45 Deu.1.46 | amorites seir hormah kadesh | Why did the late attack fail?
“We have sinned … we will go up and fight.” The Lord was not among them, and the Amorrhite chased them “as bees do.” -/
theorem notAmongYou (willing withThem won : Bool) (h : won = (willing && withThem)) (hw : withThem = false) : won = false := by
  rw [h, hw]; cases willing <;> rfl

/-! Deu.2.2 Deu.2.3 Deu.2.4 Deu.2.7 Deu.2.8 | esau seir elath ezion-geber israel | Why pass by Esau?
“You shall pass by the borders of your brethren the children of Esau … meddle not with them.” Forty years the Lord had been with them, and they lacked nothing. -/
theorem passEsau : route.head? = some ("Esau in Seir", .passBy) := by decide

/-! Deu.2.10 Deu.2.11 Deu.2.12 | emim anak moab hori esau seir | Who lived in the lands before?
The Emims in Moab, as tall as the Enacims, and the Horrhites in Seir, driven out by the children of Esau. Each land had an earlier people. -/
theorem earlierPeoples : [("Moab", "Emims"), ("Seir", "Horrhites")].length = 2 := by decide

/-! Deu.2.15 Deu.2.18 | moab ar | When were the men of war consumed?
“His hand was against them, that they should perish from the midst of the camp,” before they passed the borders of Moab at Ar. -/
theorem consumed (warriors : Nat) (h : warriors = 0) : ¬ 0 < warriors := by omega

/-! Deu.2.20 Deu.2.21 Deu.2.22 Deu.2.23 | ammon rephaim zomzommims anak esau hori avvim gaza caphtor | How were the giants of Ammon replaced?
The Zomzommims were destroyed before the Ammonites, as the Horrhites before Esau and the Hevites before the Cappadocians. Three peoples replaced in the same way. -/
theorem threeReplacements : ["Ammon", "Esau", "Cappadocians"].length = 3 := by decide

/-! Deu.2.26 Deu.2.31 Deu.2.32 Deu.2.33 | sihon heshbon kedemoth jahaz | Did Israel begin with war?
Messengers went first “with peaceable words.” Sehon came out to fight at Jasa and was slain with his sons. -/
theorem peaceFirst : route.idxOf ("Sehon of Hesebon", .take) = 3 ∧ (route.take 3).all (·.2 = .passBy) = true := by decide

/-! Deu.3.1 Deu.3.3 Deu.3.5 Deu.3.6 Deu.3.7 | og bashan edrei sihon heshbon | How were Og’s cities taken?
Cities fenced with very high walls and many unwalled towns; all destroyed as Sehon’s were, the cattle and spoils kept. -/
theorem twoKings : (route.filter (·.2 = .take)).length = 2 := by decide

/-! Deu.3.9 Deu.3.10 Deu.3.11 | sidon amorites og bashan rephaim | How large was Og’s bed?
Hermon is Sarion to the Sidonians and Sanir to the Amorrhites. Og’s iron bed is nine cubits long and four broad. -/
theorem ogBed : 9 * 4 = 36 ∧ ["Hermon", "Sarion", "Sanir"].length = 3 := by decide

/-! Deu.3.13 Deu.3.14 Deu.3.15 | manasseh bashan og argob jair geshur maacah machir gilead | Who received Basan and Galaad?
The half tribe of Manasses received Basan; Jair took Argob; Galaad was given to Machir. -/
theorem halfTribe : ["Basan", "Argob", "Galaad"].length = 3 := by decide

/-! Deu.3.18 Deu.3.19 | reuben manasseh israel | What did the tribes beyond the Jordan promise?
Their men go armed before their brethren, leaving wives, children and cattle in the cities. -/
theorem armedBefore (men left : Bool) (h : men = true ∧ left = true) : (men && left) = true := by rw [h.1, h.2]; rfl

/-! Deu.3.21 Deu.3.22 Deu.3.29 | joshua beth-peor | What did Josue’s eyes see?
“Thy eyes have seen what the Lord your God hath done to these two kings: so will he do to all the kingdoms.” -/
theorem soToAll (kings : Nat) (h : kings = 2) : 0 < kings := by omega

/-! Deu.4.1 Deu.4.2 Deu.4.3 Deu.4.4 | israel beelphegor baal | What does the law forbid adding?
“You shall not add to the word … neither shall you take away from it.” Adding then removing leaves the word unchanged only if nothing was added at all. -/
theorem notAdd (word : List String) : word ++ [] = word := List.append_nil word

/-! Deu.4.8 Deu.4.11 Deu.4.13 | horeb | How many words were written on the tables?
“The ten words that he wrote in two tables of stone.” -/
theorem tenWords : 10 = 5 * 2 := by decide

/-! Deu.4.20 | egypt israel | What is Egypt called?
“The iron furnace of Egypt,” out of which they are taken to be a people of inheritance. -/
theorem furnace : "iron furnace" ≠ "inheritance" := by decide

/-! Deu.4.27 Deu.4.28 | israel | What gods would they serve in exile?
“Wood and stone, that neither see, nor hear, nor eat, nor smell.” Four senses denied. -/
theorem fourSenses : ["see", "hear", "eat", "smell"].length = 4 := by decide

/-! Deu.4.36 Deu.4.38 Deu.4.40 | israel | How did they hear and see?
His voice from heaven and his great fire upon earth: one heard, one seen. -/
theorem heardAndSeen : ("heaven", "voice") ≠ ("earth", "fire") := by decide

/-! Deu.4.44 Deu.4.45 | moses israel egypt | What did Moses set before them?
The law, the testimonies, the ceremonies and the judgments, spoken after they came out of Egypt. -/
theorem lawSetBefore : ["testimonies", "ceremonies", "judgments"].length = 3 := by decide

end Bible.DeuteronomyReview
