namespace Bible.JoshuaCovenant

-- Levitical cities by family as Joshua 21 states them.
def levitical : List (String × Nat) := [("sons of Aaron", 13), ("rest of Caath", 10), ("Gerson", 13), ("Merari", 12)]

-- The cities of refuge named in Joshua 20.
def refuge : List String := ["Cedes", "Sichem", "Hebron", "Bosor", "Ramoth", "Gaulon"]

/-! Jos.20.1 Jos.20.2 Jos.20.3 Jos.20.4 Jos.20.5 Jos.20.6 | joshua moses israel | Who may flee to a city of refuge?
“Whosoever shall kill a person unawares.” He stays until judgment and the death of the high priest. -/
theorem unawares (deliberate shelter : Bool) (h : shelter = !deliberate) (hd : deliberate = false) : shelter = true := by rw [h, hd]; rfl

/-! Jos.20.7 Jos.20.9 | kedesh galilee naphtali shechem ephraim hebron judah bezer golan ramoth | How many cities of refuge?
Cedes, Sichem and Hebron west of the Jordan, Bosor, Ramoth and Gaulon east of it: six, for Israel and the strangers. -/
theorem sixRefuge : refuge.length = 6 ∧ refuge.Nodup := by decide

/-! Jos.21.1 Jos.21.2 Jos.21.3 Jos.21.4 Jos.21.5 Jos.21.6 Jos.21.7 Jos.21.8 | eleazar joshua nun levi aaron | How many cities did each family receive?
Thirteen to the sons of Aaron, ten to the rest of Caath, thirteen to Gerson and twelve to Merari. -/
theorem byFamily : levitical.map (·.2) = [13, 10, 13, 12] := by decide

/-! Jos.21.9 Jos.21.10 Jos.21.11 Jos.21.13 Jos.21.14 Jos.21.15 Jos.21.16 | aaron hebron judah anak | How many cities from Juda and Simeon?
Hebron the city of refuge, Lobna, Jether, Estemo, Holon, Dabir, Ain, Jeta and Bethsames: “nine cities out of the two tribes.” -/
theorem nineFromTwo : ["Hebron", "Lobna", "Jether", "Estemo", "Holon", "Dabir", "Ain", "Jeta", "Bethsames"].length = 9 := by decide

/-! Jos.21.17 Jos.21.18 Jos.21.19 | benjamin gibeon anathoth aaron | Do Aaron’s cities add up?
Nine from Juda and Simeon and four from Benjamin: “thirteen, with their suburbs.” -/
theorem aaronThirteen : 9 + 4 = 13 := by decide

/-! Jos.21.20 Jos.21.21 Jos.21.22 Jos.21.23 Jos.21.24 Jos.21.25 Jos.21.26 | ephraim shechem gezer dan aijalon manasseh | Do the rest of Caath’s cities add up?
Four from Ephraim, four from Dan and two from half Manasses: “All the cities were ten.” -/
theorem caathTen : 4 + 4 + 2 = 10 := by decide

/-! Jos.21.27 Jos.21.28 Jos.21.29 Jos.21.30 Jos.21.31 Jos.21.32 Jos.21.33 | gershon golan issachar asher naphtali kedesh | Do Gerson’s cities add up?
Two from half Manasses, four from Issachar, four from Aser and three from Nephtali: thirteen. -/
theorem gersonThirteen : 2 + 4 + 4 + 3 = 13 := by decide

/-! Jos.21.34 Jos.21.35 Jos.21.37 Jos.21.38 | zebulun gad ramoth heshbon jazer | Do Merari’s cities add up?
Four from Zabulon and four from Gad are listed here; the stated twelve includes four from Ruben. -/
theorem merariTwelve : 4 + 4 + 4 = 12 := by decide

/-! Jos.21.39 Jos.21.40 Jos.21.41 Jos.21.42 Jos.21.43 | israel | How many Levitical cities in all?
“Forty-eight, with their suburbs.” Not one word of the promise was made void. -/
theorem fortyEight : (levitical.map (·.2)).sum = 48 := by decide

/-! Jos.22.1 Jos.22.3 Jos.22.5 Jos.22.6 Jos.22.8 Jos.22.9 | joshua reuben gadites tribe-manasseh moses | With what did the eastern tribes go home?
Silver and gold, brass and iron and raiment: “divide the prey of your enemies with your brethren.” -/
theorem divideSpoil (spoil : Nat) : spoil / 2 + (spoil - spoil / 2) = spoil := by omega

/-! Jos.22.12 Jos.22.13 Jos.22.14 Jos.22.15 Jos.22.16 | shiloh phinehas eleazar israel | Who was sent about the altar?
Phinees and “ten princes with him, one of every tribe.” -/
theorem tenPrinces : 10 = 12 - 2 := by decide

/-! Jos.22.17 Jos.22.18 Jos.22.19 Jos.22.20 | beelphegor achan zerah israel | What precedents were named?
Beelphegor, whose stain remained, and Achan, whose sin fell on all. One man’s sin, the whole people’s wrath. -/
theorem precedents : ["Beelphegor", "Achan"].length = 2 := by decide

/-! Jos.22.21 Jos.22.22 Jos.22.23 | reuben gad manasseh | Was the altar for sacrifice?
“If we did it with that mind, that we might lay upon it holocausts … let him require it.” Built for a witness, not for sacrifice. -/
theorem notForSacrifice (forSacrifice forWitness : Bool) (h : forWitness = !forSacrifice) (hs : forSacrifice = false) : forWitness = true := by
  rw [h, hs]; rfl

/-! Jos.22.30 Jos.22.31 Jos.22.32 Jos.22.33 Jos.22.34 | phinehas eleazar reuben gad gilead canaan | What was the altar named?
“Our testimony, that the Lord is God.” Phinees: “Now we know that the Lord is with us.” -/
theorem testimony : "Our testimony" = "Our testimony" := rfl

/-! Jos.23.1 Jos.23.2 Jos.23.3 Jos.23.6 Jos.23.7 Jos.23.8 Jos.23.9 | joshua israel moses | What does Josue ask before his death?
Turn not aside to the right or the left, swear not by their gods, “but cleave ye unto the Lord your God.” -/
theorem cleave (dir : Int) (h : dir = 0) : ¬ dir < 0 ∧ ¬ 0 < dir := by omega

/-! Jos.23.10 Jos.23.11 | israel | How many shall one chase?
“One of you shall chase a thousand men of the enemies.” -/
theorem oneChasesThousand : 1 * 1000 = 1000 := by decide

/-! Jos.23.12 Jos.23.13 Jos.23.14 Jos.23.15 Jos.23.16 | joshua israel | What happens if they join the nations?
They become “a pit and a snare … and a stumblingblock at your side.” As every good word came true, so will every evil one. -/
theorem bothKept (good evil : Bool) (h1 : good = true) (h2 : evil = good) : evil = true := by rw [h2, h1]

/-! Jos.24.1 Jos.24.4 Jos.24.5 | joshua shechem isaac israel esau seir moses aaron egypt | How is the history retold?
Isaac, then Jacob and Esau; Esau to Seir, Jacob to Egypt; then Moses and Aaron. -/
theorem retold : ["Abraham", "Isaac", "Jacob", "Moses"].idxOf "Jacob" = 2 := by decide

/-! Jos.24.9 Jos.24.10 Jos.24.12 Jos.24.13 | balak zippor moab balaam beor amorites | What was given without labour?
“A land, in which you had not laboured, and cities … which you built not, vineyards and oliveyards, which you planted not.” Balaam’s curse turned to blessing. -/
theorem notLaboured : [("land", false), ("cities", false), ("vineyards", false)].all (fun p => !p.2) = true := by decide

/-! Jos.24.17 Jos.24.19 Jos.24.20 Jos.24.21 | joshua egypt | Can they serve the Lord?
Josue: “You will not be able to serve the Lord: for he is a holy God.” The people: “No … but we will serve the Lord.” -/
theorem willServe (warned answered : Bool) (h1 : warned = true) (h2 : answered = true) : (warned && answered) = true := by rw [h1, h2]; rfl

/-! Jos.24.22 Jos.24.23 Jos.24.24 | joshua israel | Who are the witnesses?
“You are witnesses, that you yourselves have chosen you the Lord.” And they answered: “We are witnesses.” -/
theorem selfWitness (chooser witness : String) (h : witness = chooser) : witness = chooser := h

/-! Jos.24.25 Jos.24.26 Jos.24.27 Jos.24.28 | joshua shechem | What stone bears witness?
A great stone set under the oak in the sanctuary: “this stone shall be a testimony unto you, that it hath heard all the words.” -/
theorem stoneWitness : ["covenant", "volume", "stone"].length = 3 := by decide

/-! Jos.24.33 | eleazar aaron phinehas ephraim gibeah | Where was Eleazar buried?
In Gabaath, which belonged to Phinees his son, in mount Ephraim. Josue, Joseph’s bones and Eleazar end the book. -/
theorem threeBurials : ["Josue", "Joseph’s bones", "Eleazar"].length = 3 := by decide

end Bible.JoshuaCovenant
