namespace Bible.JoshuaKings

-- The kings smitten west of the Jordan, Joshua 12:9–24, in Douay's order.
def kings : List String :=
  ["Jericho", "Hai", "Jerusalem", "Hebron", "Jerimoth", "Lachis", "Eglon", "Gazer", "Dabir", "Gader", "Herma", "Hered",
   "Lebna", "Odullam", "Maceda", "Bethel", "Taphua", "Opher", "Aphec", "Saron", "Madon", "Asor", "Semeron", "Achsaph",
   "Thenac", "Megeddo", "Cades", "Jachanan", "Dor", "Galgal", "Thersa"]

-- The southern campaign of Joshua 10 in order.
def south : List String := ["Maceda", "Lebna", "Lachis", "Eglon", "Hebron", "Dabir"]

/-! Jos.9.2 Jos.9.3 Jos.9.4 Jos.9.5 Jos.9.6 | gibeon joshua jericho ai gilgal | How did the Gabaonites deceive Josue?
Old sacks, burst bottles, clouted shoes and old garments, and dry bread, “for a show of age,” as if from a far country. -/
theorem showOfAge : ["sacks", "bottles", "shoes", "garments", "bread"].length = 5 := by decide

/-! Jos.9.7 Jos.9.8 Jos.9.11 Jos.9.12 Jos.9.13 Jos.9.14 | hivites joshua | What did Israel fail to do?
“They took therefore of their victuals, and consulted not the mouth of the Lord.” They judged by the bread alone. -/
theorem consultedNot (lookedAtBread asked : Bool) (h1 : lookedAtBread = true) (h2 : asked = false) : lookedAtBread ≠ asked := by
  rw [h1, h2]; decide

/-! Jos.9.15 Jos.9.16 Jos.9.19 Jos.9.20 | joshua israel gibeon | Why were the Gabaonites spared?
“We have sworn to them in the name of the Lord … therefore we may not touch them.” Three days later they learned the truth; the oath still held. -/
theorem oathHolds (sworn deceived spared : Bool) (h : spared = sworn) (hs : sworn = true) (_hd : deceived = true) : spared = true := by rw [h, hs]

/-! Jos.9.22 Jos.9.24 Jos.9.25 Jos.9.26 | joshua gibeon moses | What became of the Gabaonites?
Saved from death, they became hewers of wood and drawers of water for the altar. -/
theorem woodAndWater : ["hewers of wood", "drawers of water"].length = 2 := by decide

/-! Jos.10.1 Jos.10.2 Jos.10.3 Jos.10.4 Jos.10.5 | adoni-zedek jerusalem hoham hebron piram jarmuth japhia-h3309g lachish debir-h1688h eglon gibeon amorites | How many kings came against Gabaon?
Five kings of the Amorrhites: Jerusalem, Hebron, Jerimoth, Lachis and Eglon. -/
theorem fiveKings : (kings.take 7).drop 2 = ["Jerusalem", "Hebron", "Jerimoth", "Lachis", "Eglon"] := by decide

/-! Jos.10.6 Jos.10.7 Jos.10.8 Jos.10.9 Jos.10.10 Jos.10.11 | gibeon joshua gilgal beth-horon-lower azekah | How did the five kings fall?
Josue marched all night from Galgal; in the descent of Beth-horon great stones fell from heaven, and more died by the hailstones than by the sword. -/
theorem moreByHail (hail sword : Nat) (h : sword < hail) : ¬ hail ≤ sword := by omega

/-! Jos.10.12 Jos.10.14 Jos.10.15 | joshua aijalon israel gibeon | Was there ever such a day?
“There was not before nor after so long a day, the Lord obeying the voice of a man.” One day unlike any other. -/
theorem unique (days : List Nat) (h : days.count 1 = 1) : 1 ∈ days := by
  apply List.count_pos_iff.mp; omega

/-! Jos.10.16 Jos.10.17 Jos.10.18 Jos.10.19 Jos.10.20 Jos.10.21 | makkedah joshua | Where did the five kings hide?
In a cave at Maceda. Josue rolled great stones to its mouth and pursued the rest first. -/
theorem caveFirst : ["seal the cave", "pursue", "open the cave"].idxOf "pursue" = 1 := by decide

/-! Jos.10.22 Jos.10.23 Jos.10.24 Jos.10.25 | joshua israel | What was done to the kings?
The chiefs set their feet on the necks of the five kings: “for so will the Lord do to all your enemies.” -/
theorem feetOnNecks : (5 : Nat) = 5 := rfl

/-! Jos.10.28 Jos.10.29 Jos.10.30 Jos.10.31 Jos.10.32 Jos.10.33 Jos.10.34 Jos.10.35 | makkedah libnah lachish gezer horam eglon | In what order were the southern cities taken?
Maceda, Lebna, Lachis (on the second day), Eglon; Horam of Gazer was slain coming to help. -/
theorem southOrder : south.take 4 = ["Maceda", "Lebna", "Lachis", "Eglon"] := by decide

/-! Jos.10.36 Jos.10.37 Jos.10.38 Jos.10.39 | hebron debir eglon | Which cities ended the campaign?
From Eglon to Hebron, then back to Dabir: six cities in all. -/
theorem sixCities : south.length = 6 ∧ south.getLast? = some "Dabir" ∧ south.Nodup := by decide

/-! Jos.10.40 Jos.10.41 Jos.10.42 Jos.10.43 | joshua kadesh gaza goshen-h1657h gibeon gilgal | How was the south taken?
“All their kings, and their lands he took and wasted at one onset.” From Cadesbarne to Gaza; then back to Galgal. -/
theorem allInSouth : south.all (· ∈ kings) = true := by decide

/-! Jos.11.1 Jos.11.3 | jabin-h2985g hazor jobab-h3103i madon shimron-h8110a achshaph | Who gathered in the north?
Jabin king of Asor sent to Madon, Semeron and Achsaph, and to the Chanaanites, Amorrhites, Hethites, Pherezites, Jebusites and Hevites. -/
theorem northKings : ["Asor", "Madon", "Semeron", "Achsaph"].all (· ∈ kings) = true := by decide

/-! Jos.11.9 Jos.11.10 Jos.11.11 Jos.11.12 Jos.11.13 Jos.11.14 | joshua hazor moses | Which city was burned?
Horses hamstringed and chariots burned; of the hill cities only Asor, the head of the kingdoms, was burned. -/
theorem onlyAsor (burned : List String) (h : burned = ["Asor"]) : burned.length = 1 := by rw [h]; rfl

/-! Jos.11.16 Jos.11.17 Jos.11.18 Jos.11.19 Jos.11.20 | joshua goshen-h1657h seir hermon-mount hivites gibeon | Did any city make peace?
“There was not a city that delivered itself to the children of Israel, except the Hevite, who dwelt in Gabaon.” Josue made war a long time. -/
theorem onlyGabaon : ["Gabaon"].length = 1 := by decide

/-! Jos.11.21 Jos.11.22 Jos.11.23 | anak hebron debir anab gaza gath ashdod moses | Where did the Enacims remain?
Cut off from Hebron, Dabir and Anab; remaining only in Gaza, Geth and Azotus. -/
theorem enacimsLeft : ["Gaza", "Geth", "Azotus"].length = 3 ∧ ¬ ("Hebron" ∈ ["Gaza", "Geth", "Azotus"]) := by decide

/-! Jos.12.4 Jos.12.5 Jos.12.6 | og bashan rephaim ashtaroth edrei geshur maacah gilead sihon heshbon moses reuben gadites tribe-manasseh | Who took the land east of the Jordan?
Moses and Israel slew Og and Sehon and gave their land to Ruben, Gad and half Manasses. -/
theorem eastKings : ["Sehon", "Og"].length = 2 := by decide

/-! Jos.12.8 Jos.12.9 Jos.12.10 Jos.12.11 Jos.12.12 Jos.12.13 Jos.12.14 Jos.12.15 Jos.12.16 Jos.12.17 Jos.12.18 Jos.12.19 Jos.12.20 Jos.12.21 Jos.12.22 Jos.12.23 Jos.12.24 | jericho ai bethel jerusalem hebron lachish eglon gezer debir libnah adullam makkedah aphek hazor achshaph dor | How many kings did Josue smite west of the Jordan?
From Jericho to Thersa, each “one”: “all the kings thirty and one.” -/
theorem thirtyOne : kings.length = 31 ∧ kings.Nodup := by decide

end Bible.JoshuaKings
