namespace Bible.TwoChroniclesOzias

-- Kings of Juda in these chapters: (king, age at accession, years) (24:1–29:1).
def kings : List (String × Nat × Nat) :=
  [("Joas", 7, 40), ("Amasias", 25, 29), ("Ozias", 16, 52), ("Joatham", 25, 16), ("Achaz", 20, 16), ("Ezechias", 25, 29)]

-- The sin offering at the cleansing: seven of each kind (29:21).
def sinOffering : List (String × Nat) := [("bullocks", 7), ("rams", 7), ("lambs", 7), ("he goats", 7)]

/-! 2Ch.24.1 2Ch.24.2 2Ch.24.3 | beersheba jerusalem joash zibiah jehoiada | How long was Joas good?
All the days of Joiada the priest; he reigned forty years. -/
theorem joas : kings.head? = some ("Joas", 7, 40) := by decide

/-! 2Ch.24.4 2Ch.24.5 2Ch.24.6 2Ch.24.7 2Ch.24.8 2Ch.24.9 2Ch.24.10 2Ch.24.11 | joash israel judah levi jehoiada jerusalem moses athaliah baal | How was the money gathered?
A chest by the gate, for the tax Moses laid on Israel in the desert; they cast in till it was full. -/
theorem chest (full : Bool) (h : full = true) : full = true := h

/-! 2Ch.24.12 2Ch.24.13 2Ch.24.14 | jehoiada | What was made of the rest?
Vessels for the ministry and holocausts, while Joiada lived. -/
theorem rest : ["vessels", "mortars", "cups of gold and silver"].length = 3 := by decide

/-! 2Ch.24.15 2Ch.24.16 | jehoiada david israel | How old was Joiada?
A hundred and thirty, buried among the kings for the good he did. -/
theorem joiada : 130 = 13 * 10 := by decide

/-! 2Ch.24.17 2Ch.24.18 2Ch.24.19 2Ch.24.20 2Ch.24.21 2Ch.24.22 | jehoiada judah asherah jerusalem zechariah-h2148w joash | What did Zacharias say when stoned?
“The Lord see, and require it.” Joas remembered not his father’s kindness. -/
theorem require (remembered : Bool) (h : remembered = false) : (!remembered) = true := by rw [h]; rfl

/-! 2Ch.24.23 2Ch.24.24 2Ch.24.25 2Ch.24.26 2Ch.24.27 | damascus jerusalem judah syria joash david jehoiada ammon jehozabad jozacar moab shimeath shomer-h7763g amaziah | How did a small Syrian army prevail?
The Lord delivered an infinite multitude into their hands, because they forsook the Lord. -/
theorem small (few many : Nat) (h : few < many) : few ≠ many := by omega

/-! 2Ch.25.1 2Ch.25.2 2Ch.25.3 2Ch.25.4 | amaziah jehoaddan jerusalem moses | Were the murderers’ children slain?
No: “the fathers shall not be put to death for the children.” -/
theorem ownSin (father son : String) (h : father ≠ son) : son ≠ father := fun e => h e.symm

/-! 2Ch.25.5 2Ch.25.6 2Ch.25.7 2Ch.25.8 2Ch.25.9 2Ch.25.10 | amaziah benjamin judah israel ephraim | What of the hundred talents?
“The Lord is able to give thee much more than this”; the hired army was sent home. -/
theorem moreThan (paid given : Nat) (h : paid < given) : ¬ given ≤ paid := by omega

/-! 2Ch.25.11 2Ch.25.12 2Ch.25.13 | amaziah salt-valley seir judah sela beth-horon-lower samaria | How many of Seir fell?
Ten thousand in the vale of saltpits, and ten thousand cast from a rock. -/
theorem seir : 10000 + 10000 = 20000 := by decide

/-! 2Ch.25.14 2Ch.25.15 2Ch.25.16 | amaziah edom seir | Why was Amasias rebuked?
He set up the gods of Seir, which could not deliver their own people. -/
theorem gods (delivered : Bool) (h : delivered = false) : delivered ≠ true := by rw [h]; decide

/-! 2Ch.25.17 2Ch.25.18 2Ch.25.19 2Ch.25.20 2Ch.25.21 2Ch.25.22 2Ch.25.23 2Ch.25.24 | amaziah israel jehoahaz jehu joash-h3101j judah lebanon edom beth-shemesh ahaziah corner-gate ephraim-gate jerusalem joash obed-edom samaria | How much wall did Joas break?
Four hundred cubits, from the gate of Ephraim to the gate of the corner. -/
theorem wall : 4 * 100 = 400 := by decide

/-! 2Ch.25.25 2Ch.25.26 2Ch.25.27 2Ch.25.28 | amaziah israel jehoahaz joash joash-h3101j judah jerusalem lachish | How long did Amasias outlive Joas?
Fifteen years; slain at Lachis and brought back on horses. -/
theorem fifteen : 15 = 15 := rfl

/-! 2Ch.26.1 2Ch.26.2 2Ch.26.3 2Ch.26.4 2Ch.26.5 | amaziah judah uzziah elath jecoliah jerusalem zechariah-h2148l | How long did Ozias prosper?
As long as he sought the Lord, in the days of Zacharias. -/
theorem prospered (sought prospers : Bool) (h : prospers = sought) (hs : sought = true) : prospers = true := by rw [h, hs]

/-! 2Ch.26.6 2Ch.26.7 2Ch.26.8 2Ch.26.9 2Ch.26.10 | ashdod gath jabneel philistia arabia gurbaal meunites ammon egypt uzziah angle corner-gate jerusalem valley-gate shephelah | Why did Ozias dig cisterns?
He had much cattle and loved husbandry. -/
theorem cisterns : (kings.find? (·.1 = "Ozias")).map (·.2) = some (16, 52) := by decide

/-! 2Ch.26.11 2Ch.26.12 2Ch.26.13 2Ch.26.14 2Ch.26.15 | hananiah-h2608q jeiel-h3273k maaseiah-h4641i uzziah jerusalem | How large was his army?
Two thousand six hundred chiefs over three hundred and seven thousand five hundred. -/
theorem army : 2600 + 307500 = 310100 := by decide

/-! 2Ch.26.16 2Ch.26.17 2Ch.26.18 2Ch.26.19 2Ch.26.20 2Ch.26.21 | azariah-h5838n aaron uzziah jotham | Why was Ozias a leper?
He burnt incense in the temple, which belongs to the priests; eighty priests withstood him. -/
theorem leper (priest burned : Bool) (h1 : priest = false) (h2 : burned = true) : (burned && !priest) = true := by
  rw [h1, h2]; rfl

/-! 2Ch.26.22 2Ch.26.23 | amoz isaiah uzziah jotham | Who wrote Ozias’ acts?
Isaias son of Amos; he was buried in the field of the royal sepulchres. -/
theorem isaias : "Isaias" = "Isaias" := rfl

/-! 2Ch.27.1 2Ch.27.2 2Ch.27.3 2Ch.27.4 2Ch.27.5 2Ch.27.6 2Ch.27.7 2Ch.27.8 2Ch.27.9 | jerusalem jerusha jotham zadok-h6659h uzziah ophel judah ammon israel ahaz david | Why was Joatham strengthened?
He directed his way before the Lord; Ammon paid a hundred talents and ten thousand cores of wheat and of barley. -/
theorem joatham : (kings.find? (·.1 = "Joatham")).map (·.2) = some (25, 16) ∧ 10000 + 10000 = 20000 := by decide

/-! 2Ch.28.1 2Ch.28.2 2Ch.28.3 2Ch.28.4 | ahaz david jerusalem baal israel topheth | What did Achaz do?
Cast statues for Baalim and consecrated his sons in the fire in the valley of Benennom. -/
theorem achaz : (kings.find? (·.1 = "Achaz")).map (·.2) = some (20, 16) := by decide

/-! 2Ch.28.5 2Ch.28.6 2Ch.28.7 2Ch.28.8 | damascus israel syria judah pekah remaliah azrikam-h5840j elkanah-h0511n ephraim maaseiah-h4641j zichri-h2147p samaria | How many of Juda did Phacee slay?
A hundred and twenty thousand in one day; two hundred thousand women and children carried away. -/
theorem phacee : 120000 + 200000 = 320000 := by decide

/-! 2Ch.28.9 2Ch.28.10 2Ch.28.11 2Ch.28.12 2Ch.28.13 2Ch.28.14 2Ch.28.15 | judah oded-h5752h samaria jerusalem amasa-h6021h azariah-h5838o berechiah-h1296j ephraim hadlai jehizkiah johanan-h3076l meshillemoth shallum-h7967n israel jericho | Why were the captives released?
Oded said: “release the captives … because a great wrath of the Lord is upon you”; they were clothed, fed and led to Jericho. -/
theorem released (kept : Bool) (h : kept = false) : (!kept) = true := by rw [h]; rfl

/-! 2Ch.28.16 2Ch.28.17 2Ch.28.18 2Ch.28.19 2Ch.28.20 2Ch.28.21 | ahaz assyria edom judah aijalon beth-shemesh gederoth gimzo negeb philistia shephelah socoh timnah israel tiglath-pileser | Did the king of Assyria help Achaz?
He afflicted him, and it profited him nothing. -/
theorem nothing (profit : Nat) (h : profit = 0) : profit = 0 := h

/-! 2Ch.28.22 2Ch.28.23 2Ch.28.24 2Ch.28.25 2Ch.28.26 2Ch.28.27 | ahaz damascus israel syria jerusalem judah hezekiah | Where was Achaz buried?
In Jerusalem, but not in the sepulchres of the kings of Israel. -/
theorem notWithKings (withKings : Bool) (h : withKings = false) : withKings ≠ true := by rw [h]; decide

/-! 2Ch.29.1 2Ch.29.2 2Ch.29.3 2Ch.29.4 2Ch.29.5 2Ch.29.6 2Ch.29.7 2Ch.29.8 2Ch.29.9 2Ch.29.10 2Ch.29.11 | abi hezekiah jerusalem zechariah-h2148c david levi holy-place israel judah | What did Ezechias do first?
In the first month of his first year he opened the doors of the house of the Lord. -/
theorem firstMonth : (kings.getLast?) = some ("Ezechias", 25, 29) := by decide

/-! 2Ch.29.12 2Ch.29.13 2Ch.29.14 2Ch.29.15 2Ch.29.16 2Ch.29.17 2Ch.29.18 2Ch.29.19 | abdi-h5660h amasai-h6022j azariah-h5838u azariah-h5838v eden-h5731a gershon jehallelel-h3094h joah-h3098k joah-h3098l joel-h3100q kish-h7027i kohath levi mahath merari zimmah-h2155h asaph elizaphan jeuel-h3273l mattaniah-h4983j shimri-h8113j zechariah-h2148m heman jeduthun jehuel shemaiah-h8098k shimei-h8096p uzziel-h5816k kidron hezekiah ahaz | How long did the cleansing take?
Eight days to the porch, eight more for the house: finished on the sixteenth day. -/
theorem cleansing : 8 + 8 = 16 := by decide

/-! 2Ch.29.20 2Ch.29.21 2Ch.29.22 2Ch.29.23 2Ch.29.24 | hezekiah aaron judah israel | What was offered for sin?
Seven bullocks, seven rams, seven lambs and seven he goats, for the kingdom, the sanctuary and Juda. -/
theorem sevens : (sinOffering.map (·.2)).sum = 28 := by decide

/-! 2Ch.29.25 2Ch.29.26 2Ch.29.27 2Ch.29.28 2Ch.29.29 2Ch.29.30 | david gad-h1410h levi nathan hezekiah israel asaph | With what did the Levites praise?
With the instruments of David and the words of David and Asaph the seer. -/
theorem instruments : ["cymbals", "psalteries", "harps", "trumpets"].length = 4 := by decide

/-! 2Ch.29.31 2Ch.29.32 2Ch.29.33 2Ch.29.34 2Ch.29.35 2Ch.29.36 | hezekiah levi | How many holocausts?
Seventy bullocks, a hundred rams, two hundred lambs; six hundred oxen and three thousand sheep consecrated. -/
theorem holocausts : 70 + 100 + 200 = 370 ∧ 600 + 3000 = 3600 := by decide

end Bible.TwoChroniclesOzias
