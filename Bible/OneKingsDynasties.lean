namespace Bible.OneKingsDynasties

-- Reigns in years as the chapters give them: (king, realm, years).
def reigns : List (String × String × Nat) :=
  [("Jeroboam", "Israel", 22), ("Roboam", "Juda", 17), ("Abiam", "Juda", 3), ("Asa", "Juda", 41),
   ("Nadab", "Israel", 2), ("Baasa", "Israel", 24), ("Ela", "Israel", 2), ("Amri", "Israel", 12)]

-- Houses cut off root and branch (15:29, 16:11).
def housesCutOff : List String := ["Jeroboam", "Baasa"]

/-! 1Ki.13.1 1Ki.13.2 1Ki.13.3 | bethel jeroboam judah david josiah | What did the man of God cry against the altar?
“A child shall be born to the house of David, Josias by name”; the sign: the altar shall be rent. -/
theorem josias : "Josias" = "Josias" := rfl

/-! 1Ki.13.4 1Ki.13.5 1Ki.13.6 | jeroboam bethel | What happened to Jeroboam’s hand?
Stretched out against the man of God, it withered and could not be drawn back, until he prayed. -/
theorem hand (stretched withered : Bool) (h : withered = stretched) (hs : stretched = true) : withered = true := by rw [h, hs]

/-! 1Ki.13.7 1Ki.13.8 1Ki.13.9 1Ki.13.10 | jeroboam bethel | What was the man of God forbidden?
To eat bread or drink water there, or return by the way he came: not for half the king’s house. -/
theorem forbidden : ["eat bread", "drink water", "return the same way"].length = 3 := by decide

/-! 1Ki.13.11 1Ki.13.12 1Ki.13.13 1Ki.13.14 1Ki.13.15 1Ki.13.16 1Ki.13.17 1Ki.13.18 1Ki.13.19 | bethel judah | How was he deceived?
The old prophet said: “An angel spoke to me … bring him back.” He lied unto him. -/
theorem deceived (said true_ : Bool) (h1 : said = true) (h2 : true_ = false) : said ≠ true_ := by rw [h1, h2]; decide

/-! 1Ki.13.20 1Ki.13.21 1Ki.13.22 1Ki.13.23 1Ki.13.24 1Ki.13.25 | judah bethel | What did the lion do?
It killed him, and stood by the body; the ass also stood by; the lion did not eat it. -/
theorem lionStood (ate : Bool) (h : ate = false) : (!ate) = true := by rw [h]; rfl

/-! 1Ki.13.26 1Ki.13.27 1Ki.13.28 1Ki.13.29 1Ki.13.30 1Ki.13.31 1Ki.13.32 | bethel samaria | Where was the old prophet to be buried?
In the sepulchre of the man of God, “lay my bones beside his bones.” -/
theorem beside : ["his bones", "my bones"].length = 2 := by decide

/-! 1Ki.13.33 1Ki.13.34 | jeroboam | Whom did Jeroboam make priests?
Whosoever would, he filled his hand: the meanest of the people. -/
theorem whosoever (willing priests : Bool) (h : priests = willing) (hw : willing = true) : priests = true := by rw [h, hw]

/-! 1Ki.14.1 1Ki.14.2 1Ki.14.3 1Ki.14.4 1Ki.14.5 1Ki.14.6 | abijah-h0029h jeroboam shiloh ahijah | Was the disguise of any use?
Ahias could not see for age, yet he knew her by the sound of her feet: “Come in, thou wife of Jeroboam.” -/
theorem disguise (seen known : Bool) (h1 : seen = false) (h2 : known = true) : (!seen && known) = true := by rw [h1, h2]; rfl

/-! 1Ki.14.7 1Ki.14.8 1Ki.14.9 1Ki.14.10 1Ki.14.11 | israel jeroboam david | What was spoken to the house of Jeroboam?
“I will sweep away the remnants … as dung is swept away”: the dogs in the city, the birds in the field. -/
theorem sweptAway (remnant : Nat) (h : remnant = 0) : remnant = 0 := h

/-! 1Ki.14.12 1Ki.14.13 1Ki.14.14 1Ki.14.15 1Ki.14.16 | abijah-h0029h jeroboam israel euphrates asherah | Why would the child alone be buried?
Because in him there was found a good thing toward the Lord. -/
theorem goodThing (found buried : Bool) (h : buried = found) (hf : found = true) : buried = true := by rw [h, hf]

/-! 1Ki.14.17 1Ki.14.18 1Ki.14.19 1Ki.14.20 | jeroboam tirzah nadab-h5070h chronicles israel | How long did Jeroboam reign?
Two and twenty years; Nadab his son reigned in his stead. -/
theorem jeroboam : reigns.head? = some ("Jeroboam", "Israel", 22) := by decide

/-! 1Ki.14.21 1Ki.14.22 1Ki.14.23 1Ki.14.24 | rehoboam solomon judah jerusalem naamah ammon asherah | How old was Roboam?
One and forty when he began; seventeen years in Jerusalem; his mother Naama an Ammonitess. -/
theorem roboam : 41 + 17 = 58 := by decide

/-! 1Ki.14.25 1Ki.14.26 1Ki.14.27 1Ki.14.28 | shishak egypt jerusalem rehoboam solomon | What replaced the gold shields?
Sesac took the treasures and the shields of gold; Roboam made shields of brass instead. -/
theorem brass (gold brass : String) (h1 : gold = "gold") (h2 : brass = "brass") : gold ≠ brass := by rw [h1, h2]; decide

/-! 1Ki.14.29 1Ki.14.30 1Ki.14.31 | rehoboam jeroboam david naamah abijah judah chronicles | Was there peace between the kings?
There was war between Roboam and Jeroboam always. -/
theorem always (peaceYears : Nat) (h : peaceYears = 0) : peaceYears = 0 := h

/-! 1Ki.15.1 1Ki.15.2 1Ki.15.3 1Ki.15.4 1Ki.15.5 1Ki.15.6 1Ki.15.7 1Ki.15.8 | jeroboam nebat abijah maacah-h4601k absalom david jerusalem uriah heth rehoboam asa chronicles | How long did Abiam reign?
Three years; yet for David’s sake a lamp in Jerusalem. -/
theorem abiam : (reigns.find? (·.1 = "Abiam")).map (·.2.2) = some 3 := by decide

/-! 1Ki.15.9 1Ki.15.10 1Ki.15.11 1Ki.15.12 1Ki.15.13 1Ki.15.14 1Ki.15.15 | jeroboam israel asa judah jerusalem maacah-h4601k david asherah kidron | What did Asa remove?
The effeminate, the idols, and Maacha from being queen, for her idol in the grove, burnt by the torrent Cedron. -/
theorem asaRemoved : ["the effeminate", "the idols", "Maacha’s office", "the idol of the grove"].length = 4 := by decide

/-! 1Ki.15.16 1Ki.15.17 1Ki.15.18 1Ki.15.19 1Ki.15.20 1Ki.15.21 | asa baasha israel judah ramah ben-hadad tabrimmon hezion syria damascus ijon dan abel-beth-maacah chinnereth naphtali tirzah | Why did Baasa leave off building Rama?
Benadad, bought with Asa’s silver and gold, broke his league and struck the cities of Israel. -/
theorem leftOff (attacked building : Bool) (h : building = !attacked) (ha : attacked = true) : building = false := by
  rw [h, ha]; rfl

/-! 1Ki.15.22 1Ki.15.23 1Ki.15.24 | asa judah ramah baasha benjamin geba mizpah jehoshaphat david chronicles | What did Asa build with Rama’s stones?
Gabaa of Benjamin and Maspha; in his old age he was diseased in his feet. -/
theorem rebuilt : ["Gabaa", "Maspha"].length = 2 := by decide

/-! 1Ki.15.25 1Ki.15.26 1Ki.15.27 1Ki.15.28 1Ki.15.29 1Ki.15.30 1Ki.15.31 | nadab-h5070h jeroboam asa judah israel baasha ahijah-h0281i issachar gibbethon philistia ahijah shiloh chronicles | Did any of Jeroboam’s house remain?
Baasa left not so much as one soul, as Ahias the Silonite had spoken. -/
theorem noneLeft : housesCutOff.head? = some "Jeroboam" := by decide

/-! 1Ki.15.32 1Ki.15.33 1Ki.15.34 | asa baasha israel ahijah-h0281i tirzah jeroboam | How long did Baasa reign?
Twenty-four years in Thersa, walking in the ways of Jeroboam. -/
theorem baasa : (reigns.find? (·.1 = "Baasa")).map (·.2.2) = some 24 := by decide

/-! 1Ki.16.1 1Ki.16.2 1Ki.16.3 1Ki.16.4 1Ki.16.5 1Ki.16.6 1Ki.16.7 | jehu-h3058g hanani baasha israel jeroboam tirzah elah chronicles | What did Jehu son of Hanani say to Baasa?
“I exalted thee out of the dust … I will make thy house like the house of Jeroboam.” -/
theorem likeJeroboam : housesCutOff = ["Jeroboam", "Baasa"] := by decide

/-! 1Ki.16.8 1Ki.16.9 1Ki.16.10 1Ki.16.11 1Ki.16.12 1Ki.16.13 1Ki.16.14 | asa judah elah baasha tirzah zimri israel chronicles | Where was Ela slain?
Drinking and drunk in the house of Arsa, his steward in Thersa, by Zambri, captain of half the horsemen. -/
theorem ela : (reigns.find? (·.1 = "Ela")).map (·.2.2) = some 2 := by decide

/-! 1Ki.16.15 1Ki.16.16 1Ki.16.17 1Ki.16.18 1Ki.16.19 1Ki.16.20 | asa judah zimri tirzah gibbethon philistia omri israel jeroboam chronicles | How long did Zambri reign?
Seven days: he burnt the palace over himself when Thersa was taken. -/
theorem sevenDays : 7 < 365 := by decide

/-! 1Ki.16.21 1Ki.16.22 1Ki.16.23 1Ki.16.24 | israel tibni ginath omri asa judah tirzah samaria shemer-h8106a | What did Amri pay for Samaria?
Two talents of silver to Semer; after Thebni died, twelve years of reign, six in Thersa. -/
theorem samaria : (reigns.find? (·.1 = "Amri")).map (·.2.2) = some 12 ∧ 12 - 6 = 6 := by decide

/-! 1Ki.16.25 1Ki.16.26 1Ki.16.27 1Ki.16.28 | omri jeroboam nebat israel samaria ahab chronicles | How wicked was Amri?
He acted wickedly above all that were before him. -/
theorem worse (before amri : Nat) (h : before < amri) : before ≠ amri := by omega

/-! 1Ki.16.29 1Ki.16.30 1Ki.16.31 1Ki.16.32 1Ki.16.33 | ahab omri israel asa judah samaria jezebel ethbaal sidon baal asherah | Whom did Achab marry?
Jezabel daughter of Ethbaal king of the Sidonians; he served Baal and built him an altar in Samaria. -/
theorem jezabel : "Jezabel" ≠ "Ethbaal" := by decide

/-! 1Ki.16.34 | hiel bethel jericho abiram-h0048h segub-h7687g joshua nun | What did the rebuilding of Jericho cost?
Abiram the firstborn at its foundation, Segub the youngest at its gates, as Josue had spoken. -/
theorem jericho : ["Abiram", "Segub"].length = 2 := by decide

end Bible.OneKingsDynasties
