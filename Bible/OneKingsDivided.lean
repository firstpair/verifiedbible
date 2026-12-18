namespace Bible.OneKingsDivided

-- Solomon’s gold throne: six steps, two lions at the arms and twelve on the steps (10:19–20).
def throneLions : Nat := 2 + 2 * 6

-- Solomon’s adversaries (11:14–26).
def adversaries : List String := ["Adad the Edomite", "Razon son of Eliada", "Jeroboam son of Nabat"]

/-! 1Ki.9.1 1Ki.9.2 1Ki.9.3 1Ki.9.4 1Ki.9.5 | solomon gibeon david israel | When did the Lord appear the second time?
As at Gabaon: “I have sanctified this house … if thou wilt walk before me, as thy father walked.” -/
theorem secondTime : 1 + 1 = 2 := by decide

/-! 1Ki.9.6 1Ki.9.7 1Ki.9.8 1Ki.9.9 | israel egypt | What if Israel turns away?
The temple shall be a proverb and a byword: they forsook the Lord who brought them out of Egypt. -/
theorem byword (forsook kept : Bool) (h : kept = !forsook) (hf : forsook = true) : kept = false := by rw [h, hf]; rfl

/-! 1Ki.9.10 1Ki.9.11 1Ki.9.12 1Ki.9.13 1Ki.9.14 | solomon hiram tyre galilee cabul | What did Hiram think of the twenty towns?
They pleased him not: he called them the land of Chabul; yet he sent a hundred and twenty talents of gold. -/
theorem chabul (towns talents : Nat) (h1 : towns = 20) (h2 : talents = 120) : talents = 6 * towns := by omega

/-! 1Ki.9.15 1Ki.9.16 1Ki.9.17 1Ki.9.18 1Ki.9.19 | solomon millo jerusalem hazor megiddo gezer pharaoh-h6547k beth-horon-lower baalath tadmor lebanon | What did Solomon build?
The house, Mello, the wall of Jerusalem, Heser, Mageddo and Gazer, the nether Bethhoron, Baalath and Palmira. -/
theorem cities : ["Heser", "Mageddo", "Gazer", "Bethhoron", "Baalath", "Palmira"].length = 6 := by decide

/-! 1Ki.9.20 1Ki.9.21 1Ki.9.22 1Ki.9.23 | amorites heth perizzites hivites jebusites israel solomon | Whom did Solomon make bondmen?
The remnant of the nations; of Israel none, but men of war and rulers; five hundred and fifty chief officers. -/
theorem officers : 500 + 50 = 550 := by decide

/-! 1Ki.9.24 1Ki.9.25 1Ki.9.26 1Ki.9.27 1Ki.9.28 | pharaoh-h6547k david millo solomon ezion-geber elath edom red-sea hiram ophir | How much gold from Ophir?
Four hundred and twenty talents, by the navy at Asiongaber; holocausts three times a year. -/
theorem ophir : 400 + 20 = 420 := by decide

/-! 1Ki.10.1 1Ki.10.2 1Ki.10.3 1Ki.10.4 1Ki.10.5 | queen-of-sheba sheba solomon jerusalem | Was any question hidden?
There was not any word the king was ignorant of; she had no more spirit in her. -/
theorem nothingHidden (unanswered : Nat) (h : unanswered = 0) : unanswered = 0 := h

/-! 1Ki.10.6 1Ki.10.7 1Ki.10.8 1Ki.10.9 | queen-of-sheba solomon israel | Was the report true?
“The half hath not been told me: thy wisdom exceedeth the fame.” -/
theorem half (fame seen : Nat) (h : 2 * fame ≤ seen) (hp : 0 < fame) : fame < seen := by omega

/-! 1Ki.10.10 1Ki.10.11 1Ki.10.12 1Ki.10.13 | queen-of-sheba solomon hiram ophir | What did the queen give?
A hundred and twenty talents of gold, spices in abundance, and precious stones; thyine trees from Ophir. -/
theorem gift : 120 = 120 := rfl

/-! 1Ki.10.14 1Ki.10.15 1Ki.10.16 1Ki.10.17 | solomon arabia house-of-the-forest lebanon | How much gold each year?
Six hundred and sixty-six talents; two hundred shields of six hundred sicles, three hundred targets of three pounds. -/
theorem sixSixSix : 600 + 66 = 666 ∧ 200 * 600 = 120000 := by decide

/-! 1Ki.10.18 1Ki.10.19 1Ki.10.20 1Ki.10.21 | solomon house-of-the-forest lebanon | How many lions on the throne?
Six steps, with two lions by the arms and twelve on the steps: no such work in any kingdom. -/
theorem lions : throneLions = 14 := by decide

/-! 1Ki.10.22 1Ki.10.23 1Ki.10.24 1Ki.10.25 | solomon tarshish | What did the navy of Tharsis bring?
Gold and silver, elephants’ teeth, apes and peacocks, once in three years. -/
theorem threeYears : ["gold", "silver", "ivory", "apes", "peacocks"].length = 5 := by decide

/-! 1Ki.10.26 1Ki.10.27 1Ki.10.28 1Ki.10.29 | solomon jerusalem egypt kue shephelah heth syria | How many chariots and horsemen?
A thousand four hundred chariots and twelve thousand horsemen; a chariot for six hundred sicles, a horse for a hundred and fifty. -/
theorem chariots : 600 = 4 * 150 := by decide

/-! 1Ki.11.1 1Ki.11.2 1Ki.11.3 1Ki.11.4 1Ki.11.5 1Ki.11.6 1Ki.11.7 1Ki.11.8 | solomon pharaoh-h6547k moab ammon edom sidon heth ashtoreth molech chemosh jerusalem | How many wives?
Seven hundred wives as queens and three hundred concubines; high places for Chamos and Moloch. -/
theorem wives : 700 + 300 = 1000 := by decide

/-! 1Ki.11.9 1Ki.11.10 1Ki.11.11 1Ki.11.12 1Ki.11.13 | solomon david jerusalem | Why was the rending delayed?
For David’s sake: not in Solomon’s days, and one tribe left to his son. -/
theorem oneTribe (left : Nat) (h : left = 1) : 0 < left := by omega

/-! 1Ki.11.14 1Ki.11.15 1Ki.11.16 1Ki.11.17 1Ki.11.18 1Ki.11.19 1Ki.11.20 1Ki.11.21 1Ki.11.22 | hadad edom david joab midian paran egypt pharaoh-h6547k tahpenes sister-of-tahpenes genubath | Who was the first adversary?
Adad the Edomite, a child who fled to Egypt, whom Pharao gave his queen’s sister to wife. -/
theorem firstAdversary : adversaries.head? = some "Adad the Edomite" := by decide

/-! 1Ki.11.23 1Ki.11.24 1Ki.11.25 | rezon eliada-h0450h hadadezer zobah damascus syria israel solomon | Who reigned in Damascus?
Razon, who fled from Adarezer and reigned in Syria, an adversary all the days of Solomon. -/
theorem razon : adversaries.length = 3 ∧ adversaries[1]? = some "Razon son of Eliada" := by decide

/-! 1Ki.11.26 1Ki.11.27 1Ki.11.28 | jeroboam nebat ephraim zeredah zeruah solomon millo joseph | Why was Jeroboam raised?
A valiant young man made ruler over the tributes of the house of Joseph while Mello was built. -/
theorem valiant (diligent : Bool) (h : diligent = true) : diligent = true := h

/-! 1Ki.11.29 1Ki.11.30 1Ki.11.31 1Ki.11.32 | ahijah shiloh jeroboam david jerusalem | Into how many pieces was the garment torn?
Twelve: ten for Jeroboam, one tribe for David’s sake. -/
theorem garment : 10 + 1 + 1 = 12 := by decide

/-! 1Ki.11.33 1Ki.11.34 1Ki.11.35 1Ki.11.36 1Ki.11.37 | ashtoreth sidon chemosh moab molech ammon david jerusalem jeroboam | Why keep a lamp in Jerusalem?
“That there may remain a lamp for my servant David before me always.” -/
theorem lamp (tribes kept : Nat) (h1 : tribes = 12) (h2 : kept = 1) : tribes - 10 - kept = 1 := by omega

/-! 1Ki.11.38 1Ki.11.39 1Ki.11.40 | jeroboam david egypt shishak solomon | Where did Jeroboam flee?
To Sesac king of Egypt, until the death of Solomon. -/
theorem notForEver (afflicted : Bool) (forever : Bool) (h : forever = false) (_ : afflicted = true) : forever = false := h

/-! 1Ki.11.41 1Ki.11.42 1Ki.11.43 | solomon jerusalem israel david rehoboam | How long did Solomon reign?
Forty years, as David; Roboam reigned in his stead. -/
theorem fortyAgain : 40 = 7 + 33 := by decide

/-! 1Ki.12.1 1Ki.12.2 1Ki.12.3 1Ki.12.4 1Ki.12.5 | rehoboam shechem israel jeroboam nebat egypt solomon | What did Israel ask at Sichem?
“Take off a little of the most heavy yoke of thy father, and we will serve thee.” Answer in three days. -/
theorem lighter (yoke asked : Nat) (h : asked < yoke) : asked ≠ yoke := by omega

/-! 1Ki.12.6 1Ki.12.7 1Ki.12.8 1Ki.12.9 1Ki.12.10 1Ki.12.11 | rehoboam solomon | What did the young men counsel?
“My little finger is thicker than the back of my father … he beat you with whips, I with scorpions.” -/
theorem littleFinger (back finger : Nat) (h : back < finger) : ¬ finger ≤ back := by omega

/-! 1Ki.12.12 1Ki.12.13 1Ki.12.14 1Ki.12.15 | jeroboam rehoboam ahijah shiloh nebat | Why did the king not condescend?
The Lord was turned from him, to fulfil the word of Ahias the Silonite. -/
theorem fulfilled (spoken done : Bool) (h : done = spoken) (hs : spoken = true) : done = true := by rw [h, hs]

/-! 1Ki.12.16 1Ki.12.17 1Ki.12.18 1Ki.12.19 1Ki.12.20 | david jesse israel rehoboam judah adoram jeroboam | What did Israel answer?
“What portion have we in David? To thy tents, O Israel.” Aduram was stoned; only Juda followed David’s house. -/
theorem toTents (portion : Nat) (h : portion = 0) : portion = 0 := h

/-! 1Ki.12.21 1Ki.12.22 1Ki.12.23 1Ki.12.24 | rehoboam jerusalem judah benjamin tribe-benjamin shemaiah solomon israel | Why was the war called off?
A hundred and eighty thousand chosen men turned back at Semeias’ word: “this thing is from me.” -/
theorem turnedBack (chosen fought : Nat) (h1 : chosen = 180000) (h2 : fought = 0) : fought < chosen := by omega

/-! 1Ki.12.25 1Ki.12.26 1Ki.12.27 | jeroboam shechem ephraim peniel jerusalem david judah rehoboam | What did Jeroboam fear?
That if the people went up to sacrifice in Jerusalem, their heart would turn to Roboam. -/
theorem feared (goesUp returns : Bool) (h : returns = goesUp) (hg : goesUp = true) : returns = true := by rw [h, hg]

/-! 1Ki.12.30 1Ki.12.31 1Ki.12.32 1Ki.12.33 | jeroboam bethel dan levi judah | When was Jeroboam’s feast?
On the fifteenth day of the eighth month, a month he devised of his own heart, after the manner of Juda’s feast. -/
theorem eighthMonth : 8 ≠ 7 ∧ 15 = 15 := by decide

end Bible.OneKingsDivided
