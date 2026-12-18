namespace Bible.TwoKingsHezekiah

-- The gods Rabsaces named as unable to deliver their lands (18:34).
def failedGods : List String := ["Emath", "Arphad", "Sepharvaim", "Ana", "Ava"]

-- Ezechias’ years: 25 at accession, 29 reigning; 15 added in sickness (18:2, 20:6).
def accession : Nat := 25
def reign : Nat := 29
def added : Nat := 15

/-! 2Ki.18.1 2Ki.18.2 2Ki.18.3 | hoshea elah-h0425i israel hezekiah ahaz judah abi zechariah-h2148c david | How long did Ezechias reign?
Twenty-five years old, twenty-nine years in Jerusalem, doing right as David. -/
theorem ezechias : accession + reign = 54 := by decide

/-! 2Ki.18.5 2Ki.18.6 2Ki.18.7 2Ki.18.8 | hezekiah israel judah moses assyria philistia gaza | Was there any like him?
After him there was none like him among the kings of Juda, nor before him. -/
theorem noneLike (before after : Nat) (h1 : before = 0) (h2 : after = 0) : before + after = 0 := by omega

/-! 2Ki.18.9 2Ki.18.10 2Ki.18.11 2Ki.18.12 | hezekiah hoshea elah-h0425i israel shalmaneser assyria samaria halah habor gozan media moses | When did Samaria fall?
In the sixth year of Ezechias, the ninth of Osee, after three years’ siege. -/
theorem samariaFell : 4 + 3 = 7 ∧ 6 + 3 = 9 := by decide

/-! 2Ki.18.13 2Ki.18.14 2Ki.18.15 2Ki.18.16 | hezekiah sennacherib assyria judah lachish | What did Ezechias pay?
Three hundred talents of silver and thirty of gold, stripping the doors of the temple. -/
theorem tribute : 300 + 30 = 330 := by decide

/-! 2Ki.18.17 2Ki.18.18 2Ki.18.19 2Ki.18.20 2Ki.18.21 2Ki.18.22 | assyria tartan rab-saris-h7249g rabshakeh lachish hezekiah jerusalem upper-pool washer-s-field eliakim hilkiah-h2518g shebna joah asaph-h0623h egypt | What did Rabsaces call Egypt?
A staff of a broken reed, which pierces the hand of him that leans upon it. -/
theorem brokenReed (leans pierced : Bool) (h : pierced = leans) (hl : leans = true) : pierced = true := by rw [h, hl]

/-! 2Ki.18.23 2Ki.18.24 2Ki.18.25 | assyria egypt | What wager did Rabsaces offer?
Two thousand horses, if thou be able to find riders for them. -/
theorem horses : 2 * 1000 = 2000 := by decide

/-! 2Ki.18.26 2Ki.18.27 | eliakim hilkiah-h2518g shebna joah rabshakeh aramaic hebrew | Why did Rabsaces refuse Syriac?
He would speak in the Jews’ tongue to the men on the wall. -/
theorem jewsTongue (language : String) (h : language = "the Jews’ language") : language ≠ "Syriac" := by subst h; decide

/-! 2Ki.18.28 2Ki.18.29 2Ki.18.30 2Ki.18.31 2Ki.18.32 | rabshakeh hezekiah assyria | What did Rabsaces promise?
Every man to eat of his own vine and fig tree, till he be taken to a land like his own. -/
theorem ownVine : ["vine", "fig tree", "cistern"].length = 3 := by decide

/-! 2Ki.18.33 2Ki.18.34 2Ki.18.35 | hamath arpad sepharvaim hena ivvah samaria assyria | Which gods did not deliver?
Those of Emath, Arphad, Sepharvaim, Ana and Ava. -/
theorem fiveGods : failedGods.length = 5 ∧ failedGods.Nodup := by decide

/-! 2Ki.18.36 2Ki.18.37 | eliakim hilkiah-h2518g shebna joah asaph-h0623h hezekiah rabshakeh | What did the people answer?
Not a word: the king had commanded it. They came with garments rent. -/
theorem notAWord (words : Nat) (h : words = 0) : words = 0 := h

/-! 2Ki.19.1 2Ki.19.2 2Ki.19.3 2Ki.19.4 2Ki.19.5 | hezekiah eliakim shebna isaiah amoz rabshakeh assyria | What kind of day was it?
“A day of tribulation … the children are come to the birth, and the woman in travail hath not strength.” -/
theorem noStrength (strength : Nat) (h : strength = 0) : strength = 0 := h

/-! 2Ki.19.6 2Ki.19.7 2Ki.19.8 2Ki.19.9 | isaiah rabshakeh assyria libnah lachish tirhakah cush | What did Isaias foretell?
A spirit and a report: he shall return to his own country and fall by the sword. -/
theorem report (heard returns : Bool) (h : returns = heard) (hh : heard = true) : returns = true := by rw [h, hh]

/-! 2Ki.19.10 2Ki.19.11 2Ki.19.12 2Ki.19.13 | hezekiah judah jerusalem assyria gozan haran rezeph eden-h5729 telassar hamath arpad sepharvaim hena ivvah | What did the letter say?
“Let not thy God deceive thee”: where are the kings of Emath, Arphad and Sepharvaim? -/
theorem threeKings : failedGods.take 3 = ["Emath", "Arphad", "Sepharvaim"] := by decide

/-! 2Ki.19.14 2Ki.19.15 2Ki.19.16 2Ki.19.17 2Ki.19.18 2Ki.19.19 | hezekiah israel assyria | What did Ezechias do with the letter?
He spread it before the Lord: “Their gods were not gods, but the works of men’s hands.” -/
theorem notGods (handmade divine : Bool) (h : divine = !handmade) (hh : handmade = true) : divine = false := by rw [h, hh]; rfl

/-! 2Ki.19.20 2Ki.19.21 2Ki.19.22 2Ki.19.23 2Ki.19.24 | isaiah amoz hezekiah sennacherib assyria jerusalem israel lebanon egypt | How did the daughter of Sion answer?
She despised and laughed at him; the daughter of Jerusalem wagged her head behind him. -/
theorem laughed : ["despised", "laughed", "wagged her head"].length = 3 := by decide

/-! 2Ki.19.25 2Ki.19.26 2Ki.19.27 2Ki.19.28 | assyria | What would be put in Sennacherib’s nose?
A ring, and a bit in his mouth, to bring him back the way he came. -/
theorem ringAndBit : ["ring", "bit"].length = 2 := by decide

/-! 2Ki.19.29 2Ki.19.30 2Ki.19.31 | judah jerusalem | What was the sign for Ezechias?
Eat this year what comes of itself, the second year what springs, the third year sow and reap. -/
theorem threeYears : [1, 2, 3].length = 3 := by decide

/-! 2Ki.19.32 2Ki.19.33 2Ki.19.34 | assyria david | Would an arrow be shot?
“He shall not come into this city, nor shoot an arrow into it, nor come before it with shield.” -/
theorem noArrow (arrows : Nat) (h : arrows = 0) : arrows = 0 := h

/-! 2Ki.19.35 2Ki.19.36 2Ki.19.37 | sennacherib assyria nineveh nisroch adrammelech sharezer ararat esarhaddon | How many died in the night?
A hundred and eighty-five thousand in the camp of the Assyrians. -/
theorem slain : 185000 = 100000 + 85000 := by decide

/-! 2Ki.20.1 2Ki.20.2 2Ki.20.3 | hezekiah isaiah amoz | What did Ezechias pray?
He turned his face to the wall and wept: “Remember how I have walked before thee in truth.” -/
theorem wall (turned : Bool) (h : turned = true) : turned = true := h

/-! 2Ki.20.4 2Ki.20.5 2Ki.20.6 2Ki.20.7 | isaiah hezekiah david assyria | How many years were added?
Fifteen, and a lump of figs laid on the boil. -/
theorem fifteen : added = 15 ∧ reign - added = 14 := by decide

/-! 2Ki.20.8 2Ki.20.9 2Ki.20.10 2Ki.20.11 | hezekiah isaiah ahaz | Which way did the shadow go?
Back ten lines on the dial of Achaz: going forward would have been easy. -/
theorem backward (lines : Nat) (h : lines = 10) : 0 < lines := by omega

/-! 2Ki.20.12 2Ki.20.13 2Ki.20.14 2Ki.20.15 | merodach-baladan baladan babylon hezekiah isaiah | What did the envoys see?
Everything in his treasures: there is nothing among my treasures that I have not shown them. -/
theorem shownAll (hidden : Nat) (h : hidden = 0) : hidden = 0 := h

/-! 2Ki.20.16 2Ki.20.17 2Ki.20.18 2Ki.20.19 | isaiah hezekiah babylon | What did Ezechias answer the judgment?
“The word of the Lord is good: only let peace and truth be in my days.” -/
theorem inMyDays (peace : Bool) (h : peace = true) : peace = true := h

/-! 2Ki.20.20 2Ki.20.21 | hezekiah judah manasseh-h4519h chronicles | What did Ezechias build?
A pool and a conduit, bringing water into the city. -/
theorem conduit : ["pool", "conduit"].length = 2 := by decide

end Bible.TwoKingsHezekiah
