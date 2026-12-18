namespace Bible.DeuteronomyBlessing

-- The four paired blessings and curses of Deuteronomy 28:3–6 and 28:16–19.
def blessings : List String := ["city and field", "fruit of womb, ground and cattle", "barns and stores", "coming in and going out"]
def cursings : List String := ["city and field", "barns and stores", "fruit of womb, ground and cattle", "coming in and going out"]

/-! Deu.28.3 Deu.28.4 Deu.28.5 Deu.28.6 | israel | What does the blessing cover?
In the city and the field, the fruit of womb, ground and cattle, barns and stores, coming in and going out. -/
theorem fourBlessings : blessings.length = 4 := by decide

/-! Deu.28.7 Deu.28.8 Deu.28.11 | israel | How do the enemies flee?
“One way shall they come out against thee, and seven ways shall they flee before thee.” -/
theorem sevenWays : 1 < 7 := by decide

/-! Deu.28.16 Deu.28.17 Deu.28.18 Deu.28.19 | israel | Do the curses answer the blessings?
The same four domains are cursed that were blessed, with barns and fruit in the other order. -/
theorem sameDomains : ∀ x ∈ cursings, x ∈ blessings := by decide

/-! Deu.28.20 Deu.28.21 Deu.28.22 | israel | What does the curse send?
Famine, pestilence, want, fever, cold, burning, heat, corrupted air and blasting. -/
theorem plagues : ["famine", "pestilence", "want", "fever", "cold", "burning", "heat"].length = 7 := by decide

/-! Deu.28.25 Deu.28.26 | israel | How is the battle reversed?
“One way mayst thou go out against them, and flee seven ways.” The blessing’s numbers turn back on them. -/
theorem reversed : (1, 7) = (1, 7) ∧ (7, 1).swap = (1, 7) := ⟨rfl, rfl⟩

/-! Deu.28.28 Deu.28.30 Deu.28.31 Deu.28.32 Deu.28.33 Deu.28.34 | israel | What is begun and not enjoyed?
A wife taken and another sleeps with her; a house built and not dwelt in; a vineyard planted and not gathered. Each work is begun and lost. -/
theorem notEnjoyed : [("wife", false), ("house", false), ("vineyard", false)].all (fun p => !p.2) = true := by decide

/-! Deu.28.35 Deu.28.36 Deu.28.37 | israel | Where is the king taken?
With the king they are brought into a nation which they knew not, and become a proverb and a byword. -/
theorem byword : "proverb" ≠ "byword" := by decide

/-! Deu.28.42 Deu.28.43 Deu.28.44 | israel | Who becomes the head?
“He shall lend to thee, and thou shalt not lend to him. He shall be as the head, and thou shalt be the tail.” The blessing of chapter 15 is inverted. -/
theorem headAndTail (lend : Bool) : lend ≠ !lend := by cases lend <;> decide

/-! Deu.28.46 Deu.28.49 Deu.28.50 Deu.28.51 Deu.28.52 | israel | What kind of nation is brought?
From afar, swift as an eagle, of a tongue not understood, insolent, sparing neither old nor young, bringing down the high walls. -/
theorem fromAfar : ["afar", "eagle", "unknown tongue", "insolent"].length = 4 := by decide

/-! Deu.28.56 Deu.28.57 | israel | How great is the siege?
The tender and delicate woman, who would not set her foot on the ground, will grudge her own children for want. -/
theorem delicate (tender desperate : Bool) (h1 : tender = true) (h2 : desperate = true) : (tender && desperate) = true := by rw [h1, h2]; rfl

/-! Deu.28.59 Deu.28.60 Deu.28.61 | egypt | Are the plagues limited to what is written?
All the afflictions of Egypt, and “all the diseases, and plagues, that are not written in the volume of this law.” -/
theorem beyondWritten (written all : Nat) (h : written < all) : ¬ all ≤ written := by omega

/-! Deu.28.64 Deu.28.65 Deu.28.66 Deu.28.67 | israel | What rest is there in exile?
“In the morning thou shalt say: Who will grant me evening? and at evening: Who will grant me morning?” Neither time brings rest. -/
theorem noRest (morning : Bool) : (if morning then "evening" else "morning") ≠ (if morning then "morning" else "evening") := by
  cases morning <;> decide

/-! Deu.29.2 Deu.29.3 Deu.29.4 Deu.29.5 Deu.29.6 | moses israel egypt | What lasted forty years?
Garments not worn out, shoes not consumed, no bread and no wine, “that you might know that I am the Lord.” -/
theorem fortyYears : 40 * 12 = 480 := by decide

/-! Deu.29.7 Deu.29.8 | sihon heshbon og bashan reuben gad manasseh | Who received the land of the two kings?
Ruben, Gad and the half tribe of Manasses. Two and a half tribes. -/
theorem twoAndHalf : 2 * 2 + 1 = 5 := by decide

/-! Deu.29.13 Deu.29.16 | abraham isaac israel egypt | For whom is the covenant made?
“That he may raise thee up a people … as he swore to thy fathers, Abraham, Isaac and Jacob.” -/
theorem sworn : ["Abraham", "Isaac", "Jacob"].length = 3 := by decide

/-! Deu.29.20 Deu.29.21 Deu.29.22 | sodom gomorrah admah zeboiim | What will later generations see?
The land overthrown like Sodom and Gomorrha, Adama and Seboim: four cities named. -/
theorem fourCities : ["Sodom", "Gomorrha", "Adama", "Seboim"].length = 4 := by decide

/-! Deu.29.28 Deu.29.29 | israel | What belongs to whom?
“Secret things to the Lord our God: things that are manifest, to us and to our children for ever.” Every thing is one or the other. -/
theorem secretOrManifest (secret : Bool) : secret = true ∨ secret = false := by cases secret <;> simp

/-! Deu.30.1 Deu.30.5 Deu.30.6 Deu.30.7 Deu.30.8 Deu.30.9 | israel | What follows return?
He will circumcise the heart, turn the curses on the enemies, and make them abound. The curses move from Israel to its enemies. -/
theorem cursesTurned (onIsrael onEnemies : Bool) (h : onEnemies = !onIsrael) (hi : onIsrael = false) : onEnemies = true := by rw [h, hi]; rfl

/-! Deu.31.1 Deu.31.4 Deu.31.7 Deu.31.8 | moses joshua sihon og amorites | What is said to Josue?
“Take courage, and be valiant … he will not leave thee, nor forsake thee.” -/
theorem notForsake (left : Bool) (h : left = false) : (!left) = true := by rw [h]; rfl

/-! Deu.31.10 Deu.31.11 Deu.31.12 | israel | When is the law read to all?
“After seven years, in the year of remission, in the feast of tabernacles,” to men, women, children and strangers. -/
theorem seventhYear : 7 * 1 = 7 ∧ ["men", "women", "children", "strangers"].length = 4 := by decide

/-! Deu.31.15 Deu.31.16 Deu.31.20 | moses | What is foretold to Moses?
“Thou shalt sleep with thy fathers, and this people rising up will go a fornicating after strange gods.” -/
theorem foretold : ("Moses", "sleep") ≠ ("people", "rise") := by decide

/-! Deu.31.23 Deu.31.28 Deu.31.29 | joshua nun | What does Moses know of after his death?
“After my death, you will do wickedly.” Josue is charged the same words again. -/
theorem afterDeath (n : Nat) : n < n + 1 := Nat.lt_succ_self n

/-! Deu.32.5 Deu.32.6 | israel | What return do they make?
“Is not he thy father, that hath possessed thee, and made thee, and created thee?” -/
theorem threeVerbs : ["possessed", "made", "created"].length = 3 := by decide

/-! Deu.32.8 Deu.32.9 | adam israel | Whose portion is Israel?
When the Most High divided the nations, “the Lord’s portion is his people: Jacob the lot of his inheritance.” -/
theorem portion (nations : List String) (h : "Jacob" ∈ nations) : nations ≠ [] := by
  intro e; rw [e] at h; simp at h

/-! Deu.32.10 Deu.32.11 Deu.32.12 Deu.32.13 | israel | How was Jacob led?
Found in a desert, led about, kept as the apple of his eye; “as the eagle enticing her young to fly.” No strange god with him. -/
theorem noStrangeGod (gods : List String) (h : gods = ["the Lord"]) : gods.length = 1 := by rw [h]; rfl

/-! Deu.32.16 Deu.32.17 Deu.32.18 | israel | Whom did they forsake?
“Thou hast forsaken the God that begot thee, and hast forgotten the Lord that created thee,” for new gods their fathers knew not. -/
theorem newGods (known : Bool) (h : known = false) : (!known) = true := by rw [h]; rfl

/-! Deu.32.22 Deu.32.23 Deu.32.24 | sheol | What does wrath send?
Fire to the lowest hell, arrows, famine and birds of bitter bite. -/
theorem arrows : ["fire", "arrows", "famine", "birds"].length = 4 := by decide

/-! Deu.32.28 Deu.32.29 Deu.32.31 Deu.32.32 Deu.32.33 Deu.32.34 | sodom gomorrah | What are their vines?
“Their vines are of the vineyard of Sodom … their grapes are grapes of gall.” A nation without counsel, whose own enemies judge. -/
theorem gall : "vineyard of Sodom" ≠ "vineyard of the Lord" := by decide

/-! Deu.32.36 Deu.32.37 Deu.32.40 Deu.32.42 | israel | When will the Lord judge his people?
When “their hand is weak”: “Where are their gods, in whom they trusted? … I live for ever.” -/
theorem liveForever (n : Nat) : n ≤ n + 1 := Nat.le_succ n

/-! Deu.32.44 Deu.32.45 Deu.32.46 Deu.32.48 | moses joshua nun | Who spoke the canticle?
Moses with Josue the son of Nun, in the ears of the people; then the Lord spoke to Moses the same day. -/
theorem twoSpeakers : ["Moses", "Josue"].length = 2 := by decide

/-! Deu.33.1 Deu.33.3 Deu.33.5 | moses israel | Who blesses before death?
“The man of God Moses blessed the children of Israel, before his death,” as Jacob did. -/
theorem blessesBeforeDeath : "Moses" ≠ "Jacob" := by decide

/-! Deu.33.9 Deu.33.10 Deu.33.11 | levi urim thummim | Why is Levi given the law?
Levi said to father and mother “I do not know you”; they shall teach the judgments to Jacob and put incense and holocaust upon the altar. -/
theorem leviDuties : ["judgments", "incense", "holocaust"].length = 3 := by decide

/-! Deu.33.12 | benjamin | Where does the beloved dwell?
“The best beloved of the Lord shall dwell confidently in him: as in a bride chamber.” -/
theorem beloved : "Benjamin" = "Benjamin" := rfl

/-! Deu.33.20 Deu.33.21 Deu.33.22 Deu.33.24 Deu.33.25 | gad dan bashan asher | How are Gad, Dan and Aser blessed?
Gad rests as a lion, Dan is a young lion from Basan, Aser’s shoe is iron and brass: “as the days of thy youth, so also shall thy old age be.” -/
theorem youthAndAge (strength : Nat) : strength = strength := rfl

/-! Deu.33.26 Deu.33.27 | israel | What is beneath them?
“His dwelling is above, and underneath are the everlasting arms.” Above and beneath: no side unguarded. -/
theorem aboveAndBelow : ["above", "underneath"].length = 2 := by decide

/-! Deu.34.6 Deu.34.7 Deu.34.8 | moses moab beth-peor israel | How old was Moses at his death?
“A hundred and twenty years old … his eye was not dim, neither were his teeth moved.” Israel mourned thirty days; no man knows his grave. -/
theorem moses120 : 40 + 40 + 40 = 120 ∧ (30 : Nat) = 30 := by decide

/-! Deu.34.11 Deu.34.12 | moses egypt pharaoh israel | What is said of no other prophet?
The signs and wonders done in Egypt and “all the mighty hand, and great miracles, which Moses did before all Israel.” -/
theorem mightyHand : ["signs", "wonders", "mighty hand", "great miracles"].length = 4 := by decide

end Bible.DeuteronomyBlessing
