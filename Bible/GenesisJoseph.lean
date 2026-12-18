namespace Bible.GenesisJoseph

-- A dream and its interpretation: how many things it shows and how many days or years they stand for.
structure Dream where
  dreamer : String
  things : Nat
  span : Nat
  good : Bool
  deriving DecidableEq

def dreams : List Dream :=
  [⟨"butler", 3, 3, true⟩, ⟨"baker", 3, 3, false⟩, ⟨"Pharao: kine", 7, 7, true⟩, ⟨"Pharao: lean kine", 7, 7, false⟩,
   ⟨"Pharao: ears", 7, 7, true⟩, ⟨"Pharao: thin ears", 7, 7, false⟩]

/-! Gen.37.1 Gen.37.2 Gen.37.3 Gen.37.4 | israel joseph bilhah zilpah | Why did the brothers hate Joseph?
At sixteen Joseph fed the flock and brought an evil report; “Israel loved Joseph above all his sons, because he had him in his old age: and he made him a coat of divers colours.” -/
theorem aboveAll (love : String → Nat) (h : ∀ s, s ≠ "Joseph" → love s < love "Joseph") : ∀ s, love s ≤ love "Joseph" := by
  intro s
  by_cases e : s = "Joseph"
  · rw [e]; exact Nat.le_refl _
  · exact Nat.le_of_lt (h s e)

/-! Gen.37.5 Gen.37.6 Gen.37.7 Gen.37.8 Gen.37.9 | joseph | What did the two dreams show?
Sheaves bowing to his sheaf; then the sun, the moon and eleven stars bowing. Eleven stars for eleven brothers. -/
theorem elevenStars : 12 - 1 = 11 ∧ 1 + 1 + 11 = 13 := by decide

/-! Gen.37.11 Gen.37.12 Gen.37.13 Gen.37.14 Gen.37.15 Gen.37.16 Gen.37.17 | joseph israel shechem dothan hebron-valley | Where were the brothers found?
Sent from the vale of Hebron to Sichem, Joseph is told “They are departed from this place … Let us go to Dothain.” -/
theorem dothain : ["Hebron", "Sichem", "Dothain"].getLast? = some "Dothain" := by decide

/-! Gen.37.18 Gen.37.19 Gen.37.20 | joseph | What did the brothers plan?
“Behold the dreamer cometh. Come, let us kill him … and then it shall appear what his dreams avail him.” -/
theorem dreamer (killed fulfilled : Bool) (h : killed = true → fulfilled = false) (hk : killed = true) : fulfilled = false := h hk

/-! Gen.37.25 Gen.37.27 Gen.37.28 | judah ishmael midian joseph gilead egypt | For how much was Joseph sold?
“They … sold him to the Ismaelites, for twenty pieces of silver.” Juda said: “It is better that he be sold … and that our hands be not defiled.” -/
theorem twentyPieces : 2 * 10 = 20 := by decide

/-! Gen.37.29 Gen.37.30 Gen.37.32 Gen.37.33 Gen.37.34 Gen.37.35 | reuben joseph israel sheol | What did Ruben find?
Ruben returned to the pit and found him not. Jacob, shown the coat, “will go down to my son into hell, mourning.” -/
theorem emptyPit (inPit : Bool) (h : inPit = false) : (!inPit) = true := by rw [h]; rfl

/-! Gen.37.36 | midian joseph egypt potiphar pharaoh-h6547h | Who bought Joseph in Egypt?
The Madianites sold him to Putiphar, captain of the soldiers. Sold twice: in Chanaan and in Egypt. -/
theorem soldTwice : ["Ismaelites", "Putiphar"].length = 2 := by decide

/-! Gen.38.1 Gen.38.3 Gen.38.4 Gen.38.5 Gen.38.6 Gen.38.7 Gen.38.8 | judah hirah shua er onan shelah-h7956 tamar-h8559g adullam | Why was Onan to take Thamar?
Er was wicked and was slain. “Go in to thy brother’s wife … and raise seed to thy brother.” -/
theorem raiseSeed : ["Her", "Onan", "Sela"].length = 3 ∧ ["Her", "Onan", "Sela"].head? = some "Her" := by decide

/-! Gen.38.11 Gen.38.12 Gen.38.13 | judah tamar-h8559g shelah-h7956 timnah | Why was Thamar sent home?
“Remain a widow … till Sela my son grow up: for he was afraid lest he also might die.” Sela grew up and was not given. -/
theorem notGiven (grown given : Bool) (h1 : grown = true) (h2 : given = false) : (grown && !given) = true := by rw [h1, h2]; rfl

/-! Gen.38.16 Gen.38.17 Gen.38.18 | judah tamar-h8559g | What pledge did Juda give?
“Thy ring and bracelet, and the staff which thou holdest in thy hand.” Three tokens against a kid. -/
theorem threeTokens : ["ring", "bracelet", "staff"].length = 3 := by decide

/-! Gen.38.19 Gen.38.20 Gen.38.21 Gen.38.22 Gen.38.23 | judah hirah adullam enaim | Was the pledge redeemed?
The Odollamite sought her with the kid and found no harlot there. Juda: “Let her take it to herself, surely she cannot charge us with a lie.” -/
theorem unredeemed (found : Bool) (h : found = false) : (found && true) = false := by rw [h]; rfl

/-! Gen.38.25 Gen.38.27 Gen.38.28 Gen.38.29 Gen.38.30 | judah tamar-h8559g perez zerah | Who came out first?
The scarlet thread was tied on Zara’s hand, but Phares came out first. The marked one is born second. -/
theorem pharesFirst : ["Phares", "Zara"].head? = some "Phares" ∧ ["Phares", "Zara"].getLast? = some "Zara" := by decide

/-! Gen.39.2 Gen.39.3 Gen.39.4 Gen.39.5 Gen.39.6 | joseph potiphar egypt | Why did Putiphar trust Joseph?
“The Lord blessed the Egyptian’s house for Joseph’s sake … neither knew he any other thing, but the bread which he ate.” -/
theorem allInHisHand (house : List String) (overseen : String → Bool) (h : ∀ x ∈ house, overseen x = true) (x : String) (hx : x ∈ house) :
    overseen x = true := h x hx

/-! Gen.39.8 Gen.39.12 Gen.39.13 Gen.39.14 Gen.39.15 | joseph | What did the garment prove?
She caught his garment and he fled; she shows it as proof against him. A garment left behind shows where he was, not what he did. -/
theorem garment (present guilty : Bool) (h : present = true) : present = true ∨ guilty = true := Or.inl h

/-! Gen.39.16 Gen.39.17 Gen.39.18 Gen.39.19 Gen.39.20 | joseph potiphar | Where was Joseph put?
Into the prison “where the king’s prisoners were kept.” -/
theorem kingsPrison : "prison" = "prison" := rfl

/-! Gen.39.21 Gen.39.22 Gen.39.23 | joseph | Who kept the prison?
“The keeper of the prison delivered into his hand all the prisoners,” as Putiphar had his house. Joseph is set over all twice. -/
theorem setOverTwice : ["house of Putiphar", "prison"].length = 2 := by decide

/-! Gen.40.1 Gen.40.2 Gen.40.3 Gen.40.4 Gen.40.5 Gen.40.6 Gen.40.7 Gen.40.8 | joseph pharaoh-h6547h egypt hebrews | Whose dreams came in prison?
The chief butler and the chief baker dreamed in one night. “Doth not interpretation belong to God?” -/
theorem oneNight : (dreams.take 2).map (·.dreamer) = ["butler", "baker"] := by decide

/-! Gen.40.9 Gen.40.10 Gen.40.11 Gen.40.12 Gen.40.13 Gen.40.14 Gen.40.15 | joseph | What did the three branches mean?
“The three branches are yet three days.” The butler will be restored. -/
theorem threeBranches : (dreams.head?).map (fun d => decide (d.things = d.span) && d.good) = some true := by decide

/-! Gen.40.16 Gen.40.17 Gen.40.18 Gen.40.19 | joseph | What did the three baskets mean?
“The three baskets are yet three days”: the baker will be hanged. The same count, the opposite end. -/
theorem threeBaskets : (dreams[1]?).map (fun d => decide (d.things = d.span) && !d.good) = some true := by decide

/-! Gen.40.20 Gen.40.21 Gen.40.22 Gen.40.23 | pharaoh-h6547h joseph | Was the interpretation fulfilled?
“The third day … was the birthday of Pharao.” The butler was restored and the baker hanged, “and the chief butler … forgot his interpreter.” -/
theorem everyDreamCounts : dreams.all (fun d => d.things = d.span) = true := by decide

/-! Gen.41.5 Gen.41.6 Gen.41.7 Gen.41.8 | pharaoh-h6547h egypt | Could the wise men interpret?
Seven ears full and seven thin; “there was not any one that could interpret.” -/
theorem sevenAndSeven : 7 + 7 = 14 := by decide

/-! Gen.41.9 Gen.41.10 Gen.41.11 Gen.41.12 Gen.41.13 Gen.41.14 Gen.41.15 Gen.41.16 | joseph pharaoh-h6547h | How long was Joseph forgotten?
“After two years Pharao had a dream,” and the butler remembered. Joseph: “Without me, God shall give Pharao a prosperous answer.” -/
theorem twoYears : 3 + 2 * 365 > 365 := by decide

/-! Gen.41.22 Gen.41.23 Gen.41.24 Gen.41.28 Gen.41.31 | pharaoh-h6547h joseph | Are the two dreams one?
The kine and the ears “contain the same meaning.” Each good set is seven, each bad set seven. -/
theorem oneMeaning : (dreams.filter (·.good)).length = 3 ∧ (dreams.filter (·.span = 7)).length = 4 := by decide

/-! Gen.41.33 Gen.41.37 Gen.41.38 Gen.41.39 Gen.41.40 Gen.41.41 Gen.41.42 | joseph pharaoh-h6547h egypt | What was given Joseph?
Pharao’s ring, a robe of silk, a chain of gold, the second chariot: “only in the kingly throne will I be above thee.” -/
theorem secondOnly (rank : Nat) (h : rank = 2) : 1 < rank := by omega

/-! Gen.41.46 | joseph pharaoh-h6547h egypt | How many years passed from the dreams to Pharao’s court?
He was sixteen when he fed the flock with his brethren and thirty when he stood before Pharao: fourteen years. -/
theorem fourteenYears : 30 - 16 = 14 := by decide

/-! Gen.41.51 Gen.41.52 | joseph manasseh ephraim | Why were the sons so named?
Manasses: “God hath made me forget all my labours”; Ephraim: “God hath made me to grow in the land of my poverty.” -/
theorem twoSons : ["Manasses", "Ephraim"].length = 2 := by decide

/-! Gen.41.55 Gen.41.57 | joseph egypt pharaoh-h6547h | Where did the countries go for corn?
“Go to Joseph: and do all that he shall say to you … All provinces came into Egypt, to buy food.” Seven years of plenty pay for seven of famine. -/
theorem storedFor (plenty famine : Nat) (h : plenty = 7) (h2 : famine = 7) : plenty = famine := by omega

end Bible.GenesisJoseph
