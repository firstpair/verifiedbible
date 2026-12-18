namespace Bible.JudgesCycles

-- Years of oppression and of rest in the first cycles of Judges.
structure Cycle where
  oppressor : String
  servedYears : Nat
  deliverer : String
  restYears : Nat
  deriving DecidableEq

def cycles : List Cycle :=
  [⟨"Chusan Rasathaim", 8, "Othoniel", 40⟩, ⟨"Eglon", 18, "Aod", 80⟩, ⟨"Jabin", 20, "Debbora and Barac", 40⟩,
   ⟨"Madian", 7, "Gedeon", 40⟩]

-- The tribes that did not drive out the Chanaanites in Judges 1.
def notDrivenOut : List String := ["Benjamin", "Manasses", "Ephraim", "Zabulon", "Aser", "Nephtali", "Dan"]

/-! Jdg.1.1 Jdg.1.2 Jdg.1.3 Jdg.1.4 | joshua judah simeon canaan perizzites | Who goes up first after Josue?
“Juda shall go up.” Juda asks Simeon to come into his lot, and promises to go into Simeon’s. -/
theorem judahFirst (lots : List String) (h : lots = ["Juda", "Simeon"]) : lots.head? = some "Juda" := by rw [h]; rfl

/-! Jdg.1.5 Jdg.1.6 Jdg.1.7 | adoni-bezek bezek | Why did Adonibezec say God had repaid him?
“Seventy kings having their fingers and toes cut off, gathered up the leavings of the meat under my table: as I have done, so hath God requited me.” -/
theorem requited (did suffered : String) (h : suffered = did) : suffered = did := h

/-! Jdg.1.8 Jdg.1.9 Jdg.1.10 Jdg.1.11 | judah jerusalem hebron sheshai ahiman talmai-h8526g debir | What did Juda take?
Jerusalem, then Hebron, once Cariath-Arbe, where Sesai, Ahiman and Tholmai were slain, then Dabir. -/
theorem judahTook : ["Jerusalem", "Hebron", "Dabir"].length = 3 := by decide

/-! Jdg.1.16 Jdg.1.17 Jdg.1.18 Jdg.1.19 | kenite jethro moses judah simeon hormah gaza ashkelon ekron | Why were the valley people not destroyed?
“He possessed the hill country: but was not able to destroy the inhabitants of the valley, because they had many chariots armed with scythes.” -/
theorem chariots (hills valley : Bool) (h1 : hills = true) (h2 : valley = false) : hills ≠ valley := by rw [h1, h2]; decide

/-! Jdg.1.20 Jdg.1.21 | caleb hebron anak benjamin jebusites jerusalem | Who did not destroy the Jebusites?
Benjamin: “the Jebusite hath dwelt with the children of Benjamin in Jerusalem until this present day.” -/
theorem benjaminFirst : notDrivenOut.head? = some "Benjamin" := by decide

/-! Jdg.1.22 Jdg.1.23 Jdg.1.24 Jdg.1.25 Jdg.1.26 | joseph bethel luz heth | How was Bethel taken?
A man showed the entrance and was let go with his kindred; he built another Luza in the land of Hethim. One city taken, another of the same name built. -/
theorem twoLuzas : ("Luza", "Bethel") ≠ ("Luza", "Hethim") := by decide

/-! Jdg.1.27 Jdg.1.28 | manasseh beth-shean taanach dor ibleam megiddo | What did Manasses do?
He did not destroy Bethsan, Thanac, Dor, Jeblaam and Mageddo; when Israel grew strong, he made them tributaries. -/
theorem manassesCities : ["Bethsan", "Thanac", "Dor", "Jeblaam", "Mageddo"].length = 5 := by decide

/-! Jdg.1.29 Jdg.1.30 Jdg.1.31 Jdg.1.32 Jdg.1.33 | ephraim gezer zebulun kitron nahalol asher acco sidon ahlab achzib-h0392h helbah aphek-h0663h rehob naphtali beth-shemesh-h1053i beth-anath | Which other tribes left the Chanaanite?
Ephraim at Gazer, Zabulon at Cetron and Naalol, Aser at Accho and Sidon, Nephtali at Bethsames and Bethanath. -/
theorem sevenTribes : notDrivenOut.length = 7 ∧ notDrivenOut.Nodup := by decide

/-! Jdg.1.34 Jdg.1.35 Jdg.1.36 | amorites dan aijalon shaalbim joseph | Who was pressed back?
The Amorrhite straitened Dan in the mountain; the house of Joseph later made the Amorrhite tributary. Dan is the last named. -/
theorem danLast : notDrivenOut.getLast? = some "Dan" := by decide

/-! Jdg.2.3 Jdg.2.4 Jdg.2.5 Jdg.2.6 | joshua israel | Why were the nations not driven out?
“That you may have enemies, and their gods may be your ruin.” They wept, and the place was called the place of weepers. -/
theorem weepers : "place of weepers" = "place of weepers" := rfl

/-! Jdg.2.10 Jdg.2.11 Jdg.2.12 Jdg.2.13 | baal ashtaroth-h6252g egypt | What did the next generation do?
“There arose others that knew not the Lord”: they served Baalim and Astaroth. -/
theorem knewNot (knew : Bool) (h : knew = false) : (!knew) = true := by rw [h]; rfl

/-! Jdg.2.14 Jdg.2.15 Jdg.2.16 Jdg.2.17 Jdg.2.18 Jdg.2.19 | israel | What is the pattern of the judges?
Sin, oppression, groaning, a judge raised up, deliverance; after the judge died, “they returned, and did much worse.” -/
theorem pattern : ["sin", "oppression", "cry", "judge", "rest", "death"].length = 6 := by decide

/-! Jdg.2.20 Jdg.2.21 Jdg.2.22 Jdg.2.23 Jdg.3.1 Jdg.3.2 Jdg.3.3 Jdg.3.4 | joshua philistines canaan sidon hivites hermon-mount hamath | Why were the nations left?
“That through them I may try Israel,” and that their children might learn war: five princes of the Philistines and the rest. -/
theorem fivePrinces : 5 = 5 := rfl

/-! Jdg.3.5 Jdg.3.6 Jdg.3.7 Jdg.3.8 | canaan heth amorites perizzites hivites jebusites cushan-rishathaim mesopotamia | How long did Israel serve Chusan?
They married among six nations and served Baalim; Chusan Rasathaim held them eight years. -/
theorem chusan : cycles.head?.map (·.servedYears) = some 8 := by decide

/-! Jdg.3.9 Jdg.3.10 Jdg.3.11 | othniel kenaz caleb | How long did the land rest under Othoniel?
“The land rested forty years,” five times the eight years of bondage. -/
theorem othoniel : cycles.head?.map (fun c => c.restYears) = some 40 ∧ 40 = 5 * 8 := by decide

/-! Jdg.3.12 Jdg.3.13 Jdg.3.14 | eglon-h5700h moab ammon amalek | How long did Israel serve Eglon?
Eglon king of Moab, with Ammon and Amalec, took the city of palms; they served him eighteen years. -/
theorem eglon : (cycles[1]?).map (·.servedYears) = some 18 := by decide

/-! Jdg.3.15 Jdg.3.16 Jdg.3.17 Jdg.3.18 | ehud gera-h1617g benjamin eglon-h5700h | What was Aod’s sword?
Aod, a Benjamite who used the left hand as well as the right, made a two-edged sword a cubit long and girded it on his right thigh. -/
theorem leftHanded (left right : Bool) (h1 : left = true) : (left || right) = true := by rw [h1]; rfl

/-! Jdg.3.19 Jdg.3.20 Jdg.3.21 Jdg.3.22 Jdg.3.23 | ehud eglon-h5700h gilgal | What word did Aod bring?
“I have a word from God to thee.” The king rose, and the dagger went in after the haft, closed up in the fat. -/
theorem secretMessage : ("secret message", "word from God").1 ≠ ("secret message", "word from God").2 := by decide

/-! Jdg.3.24 Jdg.3.25 Jdg.3.26 Jdg.3.27 | ehud ephraim | How did Aod escape?
The servants waited “till they were ashamed”; Aod went out by the postern, passed the idols and sounded the trumpet in mount Ephraim. -/
theorem escaped (doorsLocked waited : Bool) (h1 : doorsLocked = true) (h2 : waited = true) : (doorsLocked && waited) = true := by
  rw [h1, h2]; rfl

/-! Jdg.3.30 Jdg.3.31 | moab shamgar anath philistines | How long was the rest after Aod?
“The land rested eighty years,” the longest of the cycles; Samgar slew six hundred with a ploughshare. -/
theorem eighty : (cycles.map (·.restYears)).foldl max 0 = 80 ∧ (cycles[1]?).map (·.restYears) = some 80 := by decide

end Bible.JudgesCycles
