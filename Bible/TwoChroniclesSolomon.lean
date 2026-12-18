namespace Bible.TwoChroniclesSolomon

-- Solomon’s workforce from the proselytes (2:17–18).
def bearers : Nat := 70000
def hewers : Nat := 80000
def overseers : Nat := 3600

-- The petitions of the dedication prayer (6:22–39).
def petitions : List String := ["oath", "defeat", "drought", "famine", "stranger", "war", "captivity"]

/-! 2Ch.1.1 2Ch.1.2 2Ch.1.3 2Ch.1.4 2Ch.1.5 2Ch.1.6 | david solomon israel gibeon moses jerusalem kiriath-jearim bezalel hur uri | Where did Solomon go to sacrifice?
To the high place of Gabaon, to the brazen altar Beseleel made: a thousand victims. -/
theorem gabaon : 10 * 100 = 1000 := by decide

/-! 2Ch.1.7 2Ch.1.8 2Ch.1.9 2Ch.1.10 2Ch.1.11 2Ch.1.12 2Ch.1.13 | solomon david gibeon israel jerusalem | What did Solomon ask?
Wisdom and knowledge to go in and out before the people; riches and glory were added. -/
theorem wisdom (asked given : Nat) (h1 : asked = 2) (h2 : given = 5) : asked < given := by omega

/-! 2Ch.1.14 2Ch.1.15 2Ch.1.16 2Ch.1.17 | jerusalem solomon shephelah egypt kue heth syria | How many chariots?
A thousand four hundred chariots and twelve thousand horsemen; a chariot six hundred pieces, a horse a hundred and fifty. -/
theorem chariots : 600 = 4 * 150 := by decide

/-! 2Ch.2.1 2Ch.2.2 2Ch.2.3 2Ch.2.4 2Ch.2.5 2Ch.2.6 | solomon david hiram tyre israel sabbath | Who can build God a worthy house?
“If heaven, and the heavens of heavens cannot contain him, who am I?” Only a place to burn incense. -/
theorem worthy (heaven house : Nat) (h : house < heaven) : ¬ heaven ≤ house := by omega

/-! 2Ch.2.7 2Ch.2.8 2Ch.2.9 2Ch.2.10 | david jerusalem judah lebanon | What did Solomon offer Hiram’s woodcutters?
Twenty thousand cores of wheat, as many of barley, twenty thousand measures of wine and of oil. -/
theorem provisions : 20000 * 4 = 80000 := by decide

/-! 2Ch.2.11 2Ch.2.12 2Ch.2.13 2Ch.2.14 2Ch.2.15 2Ch.2.16 | hiram solomon tyre david israel hiram-h2438h dan jerusalem joppa lebanon | Whom did Hiram send?
Hiram his father, son of a woman of Dan, a Tyrian father, skilled in gold, silver, brass, iron, stone and timber. -/
theorem skilled : ["gold", "silver", "brass", "iron", "marble", "timber"].length = 6 := by decide

/-! 2Ch.2.17 2Ch.2.18 | david israel solomon | How many proselytes were numbered?
A hundred and fifty-three thousand six hundred: seventy thousand bearers, eighty thousand hewers, three thousand six hundred overseers. -/
theorem proselytes : bearers + hewers + overseers = 153600 := by decide

/-! 2Ch.3.1 2Ch.3.2 2Ch.3.3 2Ch.3.4 2Ch.3.5 2Ch.3.6 2Ch.3.7 | david jebusites jerusalem moriah-mount ornan solomon parvaim | Where was the house built?
On mount Moria, where the Lord showed David, in Ornan’s threshingfloor; sixty cubits long, twenty broad. -/
theorem moria : 60 * 20 = 1200 := by decide

/-! 2Ch.3.8 2Ch.3.9 | most-holy-place | How much gold for the holy of holies?
Six hundred talents; every nail fifty sicles. -/
theorem nails : 6 * 100 = 600 := by decide

/-! 2Ch.3.10 2Ch.3.11 2Ch.3.12 2Ch.3.13 2Ch.3.14 | most-holy-place | How far did the wings reach?
Twenty cubits in all, five cubits each wing, touching wall and wing. -/
theorem wings : 4 * 5 = 20 := by decide

/-! 2Ch.3.15 2Ch.3.16 2Ch.3.17 | boaz-h1162h jachin-h3199h | How high were the pillars?
Thirty-five cubits, with chapiters of five; Jachin on the right, Booz on the left. -/
theorem pillars : 35 + 5 = 40 := by decide

/-! 2Ch.4.1 2Ch.4.2 2Ch.4.3 2Ch.4.4 2Ch.4.5 | molten-sea | How much did the sea hold?
Three thousand measures, on twelve oxen; the altar of brass twenty by twenty by ten. -/
theorem sea : 3 * 1000 = 3000 ∧ 4 * 3 = 12 := by decide

/-! 2Ch.4.6 2Ch.4.7 2Ch.4.8 2Ch.4.9 2Ch.4.10 | molten-sea temple-lavers | How many lavers, candlesticks and tables?
Ten of each, five on the right and five on the left; a hundred bowls of gold. -/
theorem tens : 5 + 5 = 10 := by decide

/-! 2Ch.4.11 2Ch.4.12 2Ch.4.13 2Ch.4.14 2Ch.4.15 2Ch.4.16 2Ch.4.17 2Ch.4.18 | hiram-h2438h solomon molten-sea jordan succoth zarethan | Could the brass be weighed?
The vessels were innumerable: the weight of the brass was not known. -/
theorem innumerable : 2 * 2 * 100 = 400 := by decide

/-! 2Ch.4.19 2Ch.4.20 2Ch.4.21 2Ch.4.22 | solomon most-holy-place | Of what were the inner vessels?
Of the finest gold: altar, tables, candlesticks, lamps, tongs and censers. -/
theorem finestGold : ["altar", "tables", "candlesticks", "tongs", "censers"].length = 5 := by decide

/-! 2Ch.5.1 2Ch.5.2 2Ch.5.3 2Ch.5.4 2Ch.5.5 2Ch.5.6 | david solomon israel jerusalem levi | When was the ark brought up?
On the solemn day of the seventh month, with sheep and oxen without number. -/
theorem seventhMonth : 7 = 7 := rfl

/-! 2Ch.5.7 2Ch.5.8 2Ch.5.9 2Ch.5.10 | most-holy-place egypt israel moses sinai | What was in the ark?
Nothing but the two tables which Moses put there at Horeb. -/
theorem twoTables : ["the first table", "the second table"].length = 2 := by decide

/-! 2Ch.5.11 2Ch.5.12 2Ch.5.13 2Ch.5.14 | holy-place asaph heman jeduthun levi | When did the cloud fill the house?
When the trumpeters and singers sounded as one: “Give glory to the Lord, for he is good.” -/
theorem asOne (voices : Nat) (h : voices = 1) : voices = 1 := h

/-! 2Ch.6.1 2Ch.6.2 2Ch.6.3 2Ch.6.4 2Ch.6.5 2Ch.6.6 2Ch.6.7 2Ch.6.8 2Ch.6.9 2Ch.6.10 2Ch.6.11 | solomon israel david egypt jerusalem | What had the Lord accomplished?
He chose Jerusalem for his name and David to rule; David’s son built the house. -/
theorem chose : ["Jerusalem", "David"].length = 2 := by decide

/-! 2Ch.6.12 2Ch.6.13 2Ch.6.14 2Ch.6.15 2Ch.6.16 2Ch.6.17 | israel solomon david | Where did Solomon kneel?
On a brazen scaffold five cubits long, five broad and three high, in the midst of the court. -/
theorem scaffold : 5 * 5 * 3 = 75 := by decide

/-! 2Ch.6.18 2Ch.6.19 2Ch.6.20 2Ch.6.21 | israel | Can God dwell with men?
“If heaven and the heavens of heavens do not contain thee, how much less this house?” -/
theorem howMuchLess (heavens house : Nat) (h : house < heavens) : house ≠ heavens := by omega

/-! 2Ch.6.22 2Ch.6.23 2Ch.6.24 2Ch.6.25 2Ch.6.26 2Ch.6.27 2Ch.6.28 2Ch.6.29 2Ch.6.30 2Ch.6.31 | israel | What is asked for the oath, defeat, drought and famine?
That the Lord hear from heaven, forgive, and teach the good way. -/
theorem firstFour : petitions.take 4 = ["oath", "defeat", "drought", "famine"] := by decide

/-! 2Ch.6.32 2Ch.6.33 2Ch.6.34 2Ch.6.35 2Ch.6.36 2Ch.6.37 2Ch.6.38 2Ch.6.39 | israel | Is the stranger heard, and the captive?
Yes, the stranger from a far country and those converted in the land of captivity. -/
theorem seven : petitions.length = 7 ∧ "stranger" ∈ petitions := by decide

/-! 2Ch.6.40 2Ch.6.41 2Ch.6.42 | david | How does the prayer end?
“Arise, O Lord God, into thy resting place … remember the mercies of David thy servant.” -/
theorem resting : "resting place" = "resting place" := rfl

/-! 2Ch.7.1 2Ch.7.2 2Ch.7.3 2Ch.7.4 2Ch.7.5 2Ch.7.6 2Ch.7.7 | solomon israel david levi | What answered the prayer?
Fire from heaven consumed the holocausts; twenty-two thousand oxen and a hundred and twenty thousand rams. -/
theorem fire : 22000 + 120000 = 142000 := by decide

/-! 2Ch.7.8 2Ch.7.9 2Ch.7.10 2Ch.7.11 | brook-of-egypt hamath israel solomon david | When were the people sent home?
On the twenty-third day of the seventh month, after seven days and seven days. -/
theorem sentHome : 7 + 7 + 9 = 23 := by decide

/-! 2Ch.7.12 2Ch.7.13 2Ch.7.14 2Ch.7.15 2Ch.7.16 | solomon | What heals the land?
“If my people … shall humble themselves, and seek my face, and turn from their wicked ways.” -/
theorem heal (humble seek turn : Bool) (h1 : humble = true) (h2 : seek = true) (h3 : turn = true) :
    (humble && seek && turn) = true := by rw [h1, h2, h3]; rfl

/-! 2Ch.7.17 2Ch.7.18 2Ch.7.19 2Ch.7.20 2Ch.7.21 2Ch.7.22 | david israel egypt | What if they forsake?
The house shall be a parable and a byword, because they forsook the God who brought them from Egypt. -/
theorem byword (forsook kept : Bool) (h : kept = !forsook) (hf : forsook = true) : kept = false := by rw [h, hf]; rfl

/-! 2Ch.8.1 2Ch.8.2 2Ch.8.3 2Ch.8.4 2Ch.8.5 2Ch.8.6 | solomon hiram israel zobah hamath tadmor beth-horon-lower beth-horon-upper baalath jerusalem lebanon | What did Solomon build after twenty years?
The cities Hiram gave, Palmira, both Bethorons and Baalath. -/
theorem twentyYears : 7 + 13 = 20 := by decide

/-! 2Ch.8.7 2Ch.8.8 2Ch.8.9 2Ch.8.10 2Ch.8.11 | amorites heth hivites israel jebusites perizzites solomon david pharaoh-h6547k | Why move Pharao’s daughter?
“My wife shall not dwell in the house of David … because it is sanctified, since the ark came into it.” -/
theorem sanctified (arkCame dwells : Bool) (h : dwells = !arkCame) (ha : arkCame = true) : dwells = false := by rw [h, ha]; rfl

/-! 2Ch.8.12 2Ch.8.13 2Ch.8.14 2Ch.8.15 2Ch.8.16 | solomon moses sabbath weeks david levi | When were offerings made?
Every day according to Moses: sabbaths, new moons and the three feasts. -/
theorem threeFeasts : ["unleavened bread", "weeks", "tabernacles"].length = 3 := by decide

/-! 2Ch.8.17 2Ch.8.18 | edom elath ezion-geber solomon hiram ophir | How much gold from Ophir?
Four hundred and fifty talents. -/
theorem ophir : 400 + 50 = 450 := by decide

/-! 2Ch.9.1 2Ch.9.2 2Ch.9.3 2Ch.9.4 2Ch.9.5 2Ch.9.6 2Ch.9.7 2Ch.9.8 | jerusalem queen-of-sheba sheba solomon israel | How much was told the queen of Saba?
Scarce one half of Solomon’s wisdom. -/
theorem half (told seen : Nat) (h : 2 * told ≤ seen) (hp : 0 < told) : told < seen := by omega

/-! 2Ch.9.9 2Ch.9.10 2Ch.9.11 2Ch.9.12 | queen-of-sheba sheba solomon hiram ophir judah | What did she give?
A hundred and twenty talents of gold, spices and precious stones. -/
theorem queenGift : 120 = 12 * 10 := by decide

/-! 2Ch.9.13 2Ch.9.14 2Ch.9.15 2Ch.9.16 2Ch.9.17 2Ch.9.18 2Ch.9.19 2Ch.9.20 2Ch.9.21 | solomon arabia house-of-the-forest hiram tarshish | How much gold came each year?
Six hundred and sixty-six talents; the ivory throne with six steps and twelve lions. -/
theorem gold : 600 + 66 = 666 ∧ 2 * 6 = 12 := by decide

/-! 2Ch.9.22 2Ch.9.23 2Ch.9.24 2Ch.9.25 2Ch.9.26 2Ch.9.27 2Ch.9.28 | solomon jerusalem egypt euphrates philistia shephelah | How many stalls of horses?
Four thousand stalls, twelve thousand horsemen; silver as plentiful as stones. -/
theorem stalls : 4000 < 12000 := by decide

/-! 2Ch.9.29 2Ch.9.30 2Ch.9.31 | ahijah iddo-h5714i jeroboam nathan nebat shiloh solomon israel jerusalem david rehoboam | Where are Solomon’s acts written?
In the words of Nathan, of Ahias the Silonite and of Addo the seer; he reigned forty years. -/
theorem threeWriters : ["Nathan", "Ahias", "Addo"].length = 3 := by decide

end Bible.TwoChroniclesSolomon
