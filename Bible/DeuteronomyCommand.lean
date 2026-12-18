namespace Bible.DeuteronomyCommand

-- The commandments of Deuteronomy 5 in order.
def decalogue : List String :=
  ["no strange gods", "no graven thing", "name not in vain", "sabbath", "honour parents",
   "not kill", "not commit adultery", "not steal", "not bear false witness", "not covet"]

/-! Deu.5.1 Deu.5.2 Deu.5.3 Deu.5.4 Deu.5.5 | moses israel horeb | With whom was the covenant made?
“He made not the covenant with our fathers, but with us, who are now present and living.” Moses stood between because they feared the fire. -/
theorem withUs (present fathers : Bool) (h1 : present = true) : (present || fathers) = true := by rw [h1]; rfl

/-! Deu.5.6 Deu.5.7 Deu.5.10 Deu.5.11 Deu.5.13 | egypt israel sabbath | How are the commandments grounded?
“I am the Lord thy God, who brought thee out of the land of Egypt, out of the house of bondage.” Mercy unto thousands, the name not taken in vain, six days of labour. -/
theorem sixDays : 6 + 1 = 7 ∧ decalogue.idxOf "sabbath" = 3 := by decide

/-! Deu.5.17 Deu.5.18 Deu.5.19 Deu.5.20 Deu.5.21 | israel | Which commandments concern the neighbour?
Not kill, not commit adultery, not steal, not bear false witness, not covet: the last five in order. -/
theorem lastFive : decalogue.drop 5 = ["not kill", "not commit adultery", "not steal", "not bear false witness", "not covet"] := by decide

/-! Deu.5.22 Deu.5.23 Deu.5.26 | israel | How many commandments were spoken from the fire?
“These words the Lord spoke … out of the midst of the fire … adding nothing more.” Ten, no more. -/
theorem nothingMore : decalogue.length = 10 ∧ decalogue.Nodup := by decide

/-! Deu.5.28 Deu.5.29 Deu.5.30 Deu.5.31 Deu.5.33 | moses israel | Who stays at the mountain?
“Return into your tents. But stand thou here with me.” The people go back, Moses stays to receive the rest. -/
theorem standThouHere : ("people", "tents") ≠ ("Moses", "mountain") := by decide

/-! Deu.6.1 Deu.6.2 Deu.6.3 Deu.6.4 Deu.6.5 | israel | What is the first commandment of love?
“Hear, O Israel, the Lord our God is one Lord. Thou shalt love the Lord thy God with thy whole heart, and with thy whole soul, and with thy whole strength.” -/
theorem threeWholes : ["heart", "soul", "strength"].length = 3 := by decide

/-! Deu.6.7 Deu.6.9 | israel | When are the words spoken?
“Sitting in thy house, and walking on thy journey, sleeping and rising.” Every state of the day is covered. -/
theorem everyTime (sitting : Bool) (h : sitting = true ∨ sitting = false) : sitting = true ∨ sitting = false := h

/-! Deu.6.10 Deu.6.16 Deu.6.17 Deu.6.19 | abraham isaac israel massah | What warning comes with the land?
Houses not built and wells not dug: “Thou shalt not tempt the Lord thy God, as thou temptedst him in the place of temptation.” -/
theorem notBuilt (built received : Bool) (h1 : built = false) (h2 : received = true) : built ≠ received := by rw [h1, h2]; decide

/-! Deu.6.20 Deu.6.21 Deu.6.22 Deu.6.23 Deu.6.24 | egypt pharaoh israel | What answer is given to the son?
“We were bondmen of Pharao in Egypt, and the Lord brought us out … that he might bring us in.” Brought out in order to be brought in. -/
theorem outToIn : ["bondage", "signs", "out", "in"].getLast? = some "in" := by decide

/-! Deu.7.1 Deu.7.2 Deu.7.3 Deu.7.5 | heth girgashite amorites canaan perizzites hivites jebusites | How many nations are named?
Seven nations greater and stronger: no league, no marriage, their altars destroyed. -/
theorem sevenNations : ["Hethite", "Gergezite", "Amorrhite", "Chanaanite", "Pherezite", "Hevite", "Jebusite"].length = 7 := by decide

/-! Deu.7.9 Deu.7.10 | israel | To how many generations is mercy kept?
“Keeping his covenant and mercy to them that love him … unto a thousand generations,” and repaying them that hate him forthwith. -/
theorem thousandGenerations : 1000 > 4 := by decide

/-! Deu.7.13 Deu.7.15 | egypt | What blessing is promised?
The fruit of the womb and of the land, corn, wine and oil, herds and flocks, and the sicknesses of Egypt taken away. -/
theorem fruitful : ["corn", "wine", "oil"].length = 3 := by decide

/-! Deu.7.19 Deu.7.20 Deu.7.23 Deu.7.24 | egypt | How will the nations be put out?
The plagues seen in Egypt, then the hornets, then the kings delivered “by little and little.” -/
theorem littleByLittle (n : Nat) : n / 2 ≤ n := Nat.div_le_self n 2

/-! Deu.8.1 Deu.8.3 Deu.8.4 Deu.8.5 Deu.8.6 | egypt | What did the manna teach?
“Not in bread alone doth man live, but in every word that proceedeth from the mouth of God.” Raiment did not decay for forty years. -/
theorem notBreadAlone (bread word : Bool) (h : word = true) : (bread || word) = true := by rw [h]; cases bread <;> rfl

/-! Deu.8.16 | israel | Why the affliction in the wilderness?
“After he had afflicted and proved thee, at the last he might have mercy on thee.” Proof first, mercy at the last. -/
theorem atTheLast : ["afflicted", "proved", "mercy"].getLast? = some "mercy" := by decide

/-! Deu.9.2 Deu.9.7 Deu.9.8 | anak horeb | Was the land given for their justice?
A people great and tall, the sons of the Enacims; and they had provoked the Lord from the day they came out of Egypt, even in Horeb. -/
theorem notForJustice (just given : Bool) (h1 : just = false) (h2 : given = true) : just ≠ given := by rw [h1, h2]; decide

/-! Deu.9.11 Deu.9.13 Deu.9.14 Deu.9.15 Deu.9.16 Deu.9.17 | israel | What became of the first tables?
After forty days and nights he received them; seeing the molten calf, “I cast the tables out of my hands, and broke them in your sight.” -/
theorem broken : 40 + 40 = 80 ∧ (2 : Nat) = 2 := by decide

/-! Deu.9.20 Deu.9.22 Deu.9.23 Deu.9.24 | aaron taberah massah kibroth-hattaavah kadesh | Where else did they provoke him?
At the burning, at the place of temptation, at the graves of lust, and at Cadesbarne: four places besides Horeb. -/
theorem fourPlaces : ["Burning", "Temptation", "Graves of lust", "Cadesbarne"].length = 4 := by decide

/-! Deu.9.25 Deu.9.26 Deu.9.27 | abraham isaac israel | What did Moses plead?
He lay prostrate forty days: “Remember thy servants Abraham, Isaac, and Jacob.” -/
theorem patriarchs : ["Abraham", "Isaac", "Jacob"].length = 3 := by decide

/-! Deu.10.3 Deu.10.4 Deu.10.5 | israel | Where were the second tables put?
Two tables hewn like the former, written “according as he had written before, the ten words,” and put into the ark. -/
theorem asBefore : decalogue.length = 10 := by decide

/-! Deu.10.10 Deu.10.11 Deu.10.13 Deu.10.14 Deu.10.15 | israel | How long did Moses stand the second time?
“As before, forty days and nights.” Heaven and the heaven of heaven are the Lord’s, and yet he chose their fathers. -/
theorem secondForty : 40 = 40 := rfl

/-! Deu.10.21 Deu.10.22 | egypt israel | How many went down to Egypt?
“In seventy souls thy fathers went down into Egypt: and behold now … as the stars of heaven.” -/
theorem seventySouls : 33 + 16 + 14 + 7 = 70 := by decide

/-! Deu.11.2 Deu.11.3 Deu.11.5 Deu.11.6 Deu.11.7 | egypt pharaoh dathan abiram eliab-h0446h reuben | What had their eyes seen?
The signs in Egypt, the wilderness, and Dathan and Abiron swallowed by the earth. They, not their children, saw it. -/
theorem yourEyes (sawIt children : Bool) (h1 : sawIt = true) (h2 : children = false) : sawIt ≠ children := by rw [h1, h2]; decide

/-! Deu.11.8 Deu.11.9 Deu.11.18 Deu.11.19 | israel | Where are the words laid up?
“In your hearts and minds … a sign on your hands … between your eyes,” and taught to the children. -/
theorem layUp : ["hearts", "hands", "eyes"].length = 3 := by decide

/-! Deu.11.25 | israel | Who shall stand against them?
“None shall stand against you.” -/
theorem noneStand (stand : List String) (h : stand = []) : stand.length = 0 := by rw [h]; rfl

/-! Deu.12.1 Deu.12.6 Deu.12.7 Deu.12.11 Deu.12.12 | tribe-levi | Where are the offerings brought?
To the place which the Lord shall choose: holocausts, victims, tithes, firstfruits and vows, eaten with rejoicing. -/
theorem onePlace (places : List String) (h : places = ["the chosen place"]) : places.length = 1 := by rw [h]; rfl

/-! Deu.12.17 Deu.12.18 Deu.12.19 Deu.12.20 | tribe-levi | What may not be eaten in the towns?
The tithes, the firstborn, the vows and the firstfruits; the Levite is not to be forsaken. Ordinary flesh may be eaten anywhere. -/
theorem notInTowns (holy anywhere : Bool) (h : anywhere = !holy) (hh : holy = true) : anywhere = false := by rw [h, hh]; rfl

/-! Deu.12.25 Deu.12.26 Deu.12.28 Deu.12.29 | israel | Why keep these things?
“That it may be well with thee and thy children after thee for ever.” -/
theorem forEver (n : Nat) : n < n + 1 := Nat.lt_succ_self n

end Bible.DeuteronomyCommand
