namespace Bible.TwoKingsSamaria

-- The last kings of Israel and their reigns as given (15:8–17:1): (king, years or months, unit).
def lastKings : List (String × Nat × String) :=
  [("Zacharias", 6, "months"), ("Sellum", 1, "month"), ("Manahem", 10, "years"),
   ("Phaceia", 2, "years"), ("Phacee", 20, "years"), ("Osee", 9, "years")]

-- Kings slain by conspiracy among these (15:10–30).
def slainByConspiracy : List String := ["Zacharias", "Sellum", "Phaceia", "Phacee"]

-- The gods each transplanted people made (17:30–31).
def transplantedGods : List (String × String) :=
  [("Babylon", "Sochothbenoth"), ("Cutha", "Nergel"), ("Emath", "Asima"),
   ("the Hevites", "Nebahaz"), ("the Hevites", "Tharthac"), ("Sepharvaim", "Adramelech"), ("Sepharvaim", "Anamelech")]

/-! 2Ki.12.1 2Ki.12.2 2Ki.12.3 | jehu joash zibiah beersheba jehoiada | How long did Joas reign?
Forty years in Jerusalem; right all the days Joiada taught him, yet the high places stayed. -/
theorem joas : 7 + 40 = 47 := by decide

/-! 2Ki.12.4 2Ki.12.5 2Ki.12.6 2Ki.12.7 2Ki.12.8 | joash jehoiada | Why were the priests forbidden the money?
Till the twenty-third year of Joas the breaches were not repaired. -/
theorem notRepaired (year : Nat) (h : year = 23) : 20 < year := by omega

/-! 2Ki.12.9 2Ki.12.10 2Ki.12.11 2Ki.12.12 2Ki.12.13 2Ki.12.14 | jehoiada joash | How was the money gathered?
In a chest with a hole bored in the lid, beside the altar; given out by number to the workmen. -/
theorem chest (holes : Nat) (h : holes = 1) : holes = 1 := h

/-! 2Ki.12.15 2Ki.12.16 | joash | What money was kept for the priests?
The money for trespass and for sins was not brought into the temple: it was the priests’. -/
theorem priests : ["trespass", "sins"].length = 2 := by decide

/-! 2Ki.12.17 2Ki.12.18 2Ki.12.19 2Ki.12.20 2Ki.12.21 | hazael syria gath jerusalem joash judah jehoshaphat jehoram ahaziah beth-millo silla jozacar shimeath jehozabad shomer-h7763g amaziah david chronicles | How did Joas buy off Hazael, and how did he die?
With the sanctified things; his servants Josachar and Jozabad slew him in the house of Mello. -/
theorem slainBy : ["Josachar", "Jozabad"].length = 2 := by decide

/-! 2Ki.13.1 2Ki.13.2 2Ki.13.3 2Ki.13.4 2Ki.13.5 2Ki.13.6 2Ki.13.7 2Ki.13.8 2Ki.13.9 | joash ahaziah judah jehoahaz jehu israel samaria jeroboam nebat hazael syria ben-hadad-h1130i asherah chronicles | What was left to Joachaz?
Fifty horsemen, ten chariots and ten thousand footmen: the king of Syria had made them as dust. -/
theorem asDust : 50 + 10 + 10000 = 10060 := by decide

/-! 2Ki.13.10 2Ki.13.11 2Ki.13.12 2Ki.13.13 | joash-h3101j jehoahaz joash judah israel samaria jeroboam-h3379h jeroboam nebat amaziah chronicles | How long did Joas of Israel reign?
Sixteen years in Samaria; Jeroboam sat upon his throne. -/
theorem sixteen : 16 = 2 * 8 := by decide

/-! 2Ki.13.14 2Ki.13.15 2Ki.13.16 2Ki.13.17 2Ki.13.18 2Ki.13.19 | elisha joash-h3101j israel syria aphek-h0663i | Why was the victory limited?
He struck the ground three times and stayed: five or six times would have consumed Syria. -/
theorem threeTimes (struck needed : Nat) (h1 : struck = 3) (h2 : needed = 5) : struck < needed := by omega

/-! 2Ki.13.20 2Ki.13.21 | elisha moab | What happened in Eliseus’ sepulchre?
A dead man cast in touched his bones, revived and stood upon his feet. -/
theorem bones (touched revived : Bool) (h : revived = touched) (ht : touched = true) : revived = true := by rw [h, ht]

/-! 2Ki.13.22 2Ki.13.23 2Ki.13.24 2Ki.13.25 | hazael syria israel jehoahaz abraham isaac ben-hadad-h1130i joash-h3101j | How many times did Joas beat Benadad?
Three times, as Eliseus had said, restoring the cities of Israel. -/
theorem thriceBeaten : 1 + 1 + 1 = 3 := by decide

/-! 2Ki.14.1 2Ki.14.2 2Ki.14.3 2Ki.14.4 2Ki.14.5 2Ki.14.6 | joash-h3101j jehoahaz israel amaziah joash judah jehoaddan jerusalem david moses | Whom did Amasias spare?
The children of the murderers, according to the law of Moses: every man shall die for his own sin. -/
theorem ownSin (father son : String) (h : father ≠ son) : son ≠ father := fun e => h e.symm

/-! 2Ki.14.7 2Ki.14.8 2Ki.14.9 2Ki.14.10 | edom salt-valley sela amaziah joash-h3101j jehoahaz jehu israel lebanon | What was Joas’ fable?
The thistle of Libanus asked the cedar’s daughter for his son, and a beast passed and trod the thistle. -/
theorem thistle (asked trodden : Bool) (h1 : asked = true) (h2 : trodden = true) : (asked && trodden) = true := by rw [h1, h2]; rfl

/-! 2Ki.14.11 2Ki.14.12 2Ki.14.13 2Ki.14.14 2Ki.14.15 2Ki.14.16 | amaziah joash-h3101j israel judah beth-shemesh jerusalem ephraim-gate corner-gate samaria jeroboam-h3379h chronicles | How much wall was broken?
Four hundred cubits, from the gate of Ephraim to the gate of the corner. -/
theorem fourHundred : 4 * 100 = 400 := by decide

/-! 2Ki.14.17 2Ki.14.18 2Ki.14.19 2Ki.14.20 2Ki.14.21 2Ki.14.22 | amaziah joash judah joash-h3101j jehoahaz israel jerusalem lachish david uzziah elath chronicles | How long did Amasias outlive Joas?
Fifteen years; slain at Lachis, and Azarias made king at sixteen. -/
theorem fifteen : 15 + 1 = 16 := by decide

/-! 2Ki.14.23 2Ki.14.24 2Ki.14.25 2Ki.14.26 2Ki.14.27 | amaziah joash judah jeroboam-h3379h joash-h3101j israel samaria jeroboam nebat hamath salt-sea jonah amittai gath-hepher | How long did Jeroboam reign?
Forty-one years; he restored the borders from Emath to the sea of the wilderness, as Jonas had spoken. -/
theorem jeroboamTwo : 41 = 40 + 1 := by decide

/-! 2Ki.14.28 2Ki.14.29 | jeroboam-h3379h damascus hamath judah israel zechariah-h2148p chronicles | Who succeeded Jeroboam?
Zacharias his son. -/
theorem zacharias : lastKings.head?.map (·.1) = some "Zacharias" := by decide

/-! 2Ki.15.1 2Ki.15.2 2Ki.15.3 2Ki.15.4 2Ki.15.5 2Ki.15.6 2Ki.15.7 | jeroboam-h3379h israel uzziah amaziah judah jecoliah jerusalem jotham chronicles | What befell Azarias?
The Lord struck him with leprosy to the day of his death; he dwelt in a free house, and Joatham judged the people. -/
theorem azarias : 16 + 52 = 68 := by decide

/-! 2Ki.15.8 2Ki.15.9 2Ki.15.10 2Ki.15.11 2Ki.15.12 | uzziah judah zechariah-h2148p jeroboam-h3379h israel samaria jeroboam nebat shallum-h7967g jabesh-h3003h jehu chronicles | Was the word to Jehu fulfilled?
Thy children to the fourth generation: Zacharias reigned six months and was slain. -/
theorem fourth : lastKings.head? = some ("Zacharias", 6, "months") := by decide

/-! 2Ki.15.13 2Ki.15.14 2Ki.15.15 2Ki.15.16 | shallum-h7967g jabesh-h3003h uzziah judah samaria menahem gadi tirzah tiphsah-h8607h chronicles | How long did Sellum reign?
One month: Manahem came from Thersa and slew him. -/
theorem sellum : (lastKings.find? (·.1 = "Sellum")).map (·.2.1) = some 1 := by decide

/-! 2Ki.15.17 2Ki.15.18 2Ki.15.19 2Ki.15.20 2Ki.15.21 2Ki.15.22 | uzziah judah menahem gadi israel samaria jeroboam nebat assyria pekahiah chronicles | What did Manahem pay Phul?
A thousand talents of silver, fifty sicles from every mighty and rich man. -/
theorem phul (talent sicles : Nat) (h : talent = 3000) (hs : sicles = 50) : talent / sicles = 60 := by subst h; subst hs; decide

/-! 2Ki.15.23 2Ki.15.24 2Ki.15.25 2Ki.15.26 | uzziah judah pekahiah menahem israel samaria jeroboam nebat pekah remaliah argob-h0709h arieh gilead chronicles | Who slew Phaceia?
Phacee son of Romelia, his captain, with fifty men of Galaad. -/
theorem phaceia : "Phaceia" ∈ slainByConspiracy := by decide

/-! 2Ki.15.27 2Ki.15.28 2Ki.15.29 2Ki.15.30 2Ki.15.31 | uzziah judah pekah remaliah israel samaria jeroboam nebat tiglath-pileser assyria ijon abel-beth-maacah janoah-h3239a kedesh hazor gilead galilee naphtali hoshea elah-h0425i jotham chronicles | Who conspired against Phacee?
Osee son of Ela; Theglathphalasar had carried Nephthali captive. -/
theorem slain : slainByConspiracy.length = 4 := by decide

/-! 2Ki.15.32 2Ki.15.33 2Ki.15.34 2Ki.15.35 2Ki.15.36 2Ki.15.37 2Ki.15.38 | pekah remaliah israel jotham uzziah judah jerusha zadok-h6659h jerusalem rezin syria david ahaz chronicles | What did Joatham build?
The highest gate of the house of the Lord; Rasin and Phacee began to come against Juda. -/
theorem joatham : 25 + 16 = 41 := by decide

/-! 2Ki.16.1 2Ki.16.2 2Ki.16.3 2Ki.16.4 2Ki.16.5 2Ki.16.6 | pekah remaliah ahaz jotham judah jerusalem david israel rezin syria elath edom | What did Achaz do?
He made his son pass through the fire; Rasin restored Aila to Syria. -/
theorem achaz : 20 + 16 = 36 := by decide

/-! 2Ki.16.7 2Ki.16.8 2Ki.16.9 | ahaz tiglath-pileser assyria syria israel damascus kir-h7024b rezin | What did Achaz send Theglathphalasar?
“I am thy servant and thy son”: silver and gold from the house of the Lord. -/
theorem servant (sent rescued : Bool) (h : rescued = sent) (hs : sent = true) : rescued = true := by rw [h, hs]

/-! 2Ki.16.10 2Ki.16.11 2Ki.16.12 2Ki.16.13 2Ki.16.14 2Ki.16.15 2Ki.16.16 | ahaz damascus tiglath-pileser assyria uriah-h0223g | What altar did Urias build?
After the pattern sent from Damascus; the altar of brass moved to the north side. -/
theorem altarMoved (place : String) (h : place = "north") : place ≠ "before the house" := by subst h; decide

/-! 2Ki.16.17 2Ki.16.18 2Ki.16.19 2Ki.16.20 | ahaz molten-sea temple-lavers sabbath assyria david hezekiah chronicles | What did Achaz cut off?
The graven bases and the lavers, and the sea from the brazen oxen, for the king of the Assyrians. -/
theorem cutOff : ["bases", "lavers", "the sea"].length = 3 := by decide

/-! 2Ki.17.1 2Ki.17.2 2Ki.17.3 2Ki.17.4 2Ki.17.5 2Ki.17.6 | ahaz judah hoshea elah-h0425i samaria israel shalmaneser assyria so egypt halah habor gozan media | How long was Samaria besieged?
Three years: in the ninth year of Osee it was taken and Israel carried to Assyria. -/
theorem siege : (lastKings.getLast?).map (·.2.1) = some 9 ∧ 7 + 3 = 10 := by decide

/-! 2Ki.17.7 2Ki.17.8 2Ki.17.9 2Ki.17.10 2Ki.17.11 2Ki.17.12 | israel egypt pharaoh | Why was Israel removed?
They walked in the way of the nations and served uncleannesses the Lord forbade. -/
theorem nations (forbade served : Bool) (h1 : forbade = true) (h2 : served = true) : (forbade && served) = true := by rw [h1, h2]; rfl

/-! 2Ki.17.13 2Ki.17.14 2Ki.17.15 2Ki.17.16 2Ki.17.17 | israel judah asherah baal | Were they warned?
By every prophet and seer: “Return from your wicked ways.” They hardened their necks. -/
theorem warned (heard : Bool) (h : heard = false) : (!heard) = true := by rw [h]; rfl

/-! 2Ki.17.18 2Ki.17.19 2Ki.17.20 2Ki.17.21 2Ki.17.22 2Ki.17.23 | israel judah david jeroboam nebat assyria | Who was left?
Only the tribe of Juda; and neither did Juda keep the commandments. -/
theorem onlyJuda : 12 - 11 = 1 := by decide

/-! 2Ki.17.24 2Ki.17.25 2Ki.17.26 2Ki.17.27 2Ki.17.28 | assyria babylon cuthah ivvah hamath sepharvaim samaria israel bethel | Why were lions sent?
The new peoples knew not the law of the God of the land; one priest was sent back to teach them. -/
theorem onePriest : 1 = 1 := rfl

/-! 2Ki.17.29 2Ki.17.30 2Ki.17.31 2Ki.17.32 2Ki.17.33 | babylon succoth-benoth cuthah nergal hamath ashima hivites nibhaz tartak sepharvaim adrammelech-h0152g anammelech samaria | What gods did the nations make?
Each its own: Sochothbenoth, Nergel, Asima, Nebahaz, Tharthac, Adramelech and Anamelech. -/
theorem sevenGods : transplantedGods.length = 7 ∧ (transplantedGods.filter (·.1 = "the Hevites")).length = 2 := by decide

/-! 2Ki.17.34 2Ki.17.35 2Ki.17.36 2Ki.17.37 2Ki.17.38 2Ki.17.39 2Ki.17.40 2Ki.17.41 | israel egypt | Did they fear the Lord?
They feared the Lord and served also their idols, children and grandchildren unto this day. -/
theorem both (feared served : Bool) (h1 : feared = true) (h2 : served = true) : (feared && served) = true := by rw [h1, h2]; rfl

end Bible.TwoKingsSamaria
