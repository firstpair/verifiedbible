namespace Bible.TwoChroniclesJosaphat

-- Josaphat’s captains and their men (17:14–18).
def captains : List (String × Nat) :=
  [("Edna", 300000), ("Johanan", 280000), ("Amasias", 200000), ("Eliada", 200000), ("Jozabad", 180000)]

/-! 2Ch.17.1 2Ch.17.2 2Ch.17.3 2Ch.17.4 2Ch.17.5 2Ch.17.6 | israel jehoshaphat asa ephraim judah baal david asherah | Why was the Lord with Josaphat?
He walked in the first ways of David his father and sought not Baalim; he took away the high places. -/
theorem firstWays (sought : Bool) (h : sought = true) : sought = true := h

/-! 2Ch.17.7 2Ch.17.8 2Ch.17.9 | ben-hail judah micaiah-h4322g nethanel-h5417l obadiah-h5662n zechariah-h2148h adonijah-h0138h asahel-h6214h elishama-h0476k jehonathan jehoram-h3088h levi nethaniah-h5418i shemaiah-h8098j shemiramoth-h8070h tobadonijah tobijah-h2900g zebadiah-h2069l | Who taught in Juda?
Princes, Levites and priests, carrying the book of the law through all the cities. -/
theorem teachers : ["princes", "Levites", "priests"].length = 3 := by decide

/-! 2Ch.17.10 2Ch.17.11 2Ch.17.12 2Ch.17.13 | jehoshaphat judah arabia philistia jerusalem | What tribute came to Josaphat?
Silver from the Philistines; seven thousand seven hundred rams and as many he-goats from the Arabians. -/
theorem arabians : 7700 + 7700 = 15400 := by decide

/-! 2Ch.17.14 2Ch.17.15 2Ch.17.16 2Ch.17.17 2Ch.17.18 2Ch.17.19 | adnah-h5734h judah jehohanan-h3076j amasiah zichri-h2147n benjamin eliada-h0450i jehozabad-h3075i | How many warriors were at the king’s hand?
Eleven hundred and sixty thousand under five captains, beside the garrisons. -/
theorem warriors : (captains.map (·.2)).sum = 1160000 ∧ captains.length = 5 := by decide

/-! 2Ch.18.1 2Ch.18.2 2Ch.18.3 2Ch.18.4 2Ch.18.5 2Ch.18.6 2Ch.18.7 2Ch.18.8 | ahab jehoshaphat ramoth samaria israel judah imlah micaiah | What did Josaphat ask before Ramoth?
“Is there not here a prophet of the Lord?” Four hundred had spoken; Micheas was called. -/
theorem prophet : 400 + 1 = 401 := by decide

/-! 2Ch.18.9 2Ch.18.10 2Ch.18.11 2Ch.18.12 2Ch.18.13 2Ch.18.14 2Ch.18.15 2Ch.18.16 2Ch.18.17 | israel jehoshaphat judah samaria chenaanah syria zedekiah-h6667g ramoth micaiah | What did Micheas see?
All Israel scattered in the mountains like sheep without a shepherd. -/
theorem noShepherd (shepherds : Nat) (h : shepherds = 0) : shepherds = 0 := h

/-! 2Ch.18.18 2Ch.18.19 2Ch.18.20 2Ch.18.21 2Ch.18.22 | ahab israel ramoth | Who would deceive Achab?
A lying spirit in the mouth of all his prophets. -/
theorem lying (prophets deceived : Nat) (h : deceived = prophets) : deceived = prophets := h

/-! 2Ch.18.23 2Ch.18.24 2Ch.18.25 2Ch.18.26 2Ch.18.27 | chenaanah micaiah zedekiah-h6667g amon-h0526g israel joash-h3101h | What was Micheas given?
A blow on the cheek, and prison with bread and water in small measure: “If thou return in peace, the Lord hath not spoken by me.” -/
theorem test (returns spoke : Bool) (h : spoke = !returns) (hr : returns = false) : spoke = true := by rw [h, hr]; rfl

/-! 2Ch.18.28 2Ch.18.29 2Ch.18.30 2Ch.18.31 2Ch.18.32 2Ch.18.33 2Ch.18.34 | israel jehoshaphat judah ramoth syria | How was Josaphat saved?
He cried out and the Lord helped him; an arrow at a venture struck the disguised king of Israel. -/
theorem venture (aimed : Bool) (h : aimed = false) : (!aimed) = true := by rw [h]; rfl

/-! 2Ch.19.1 2Ch.19.2 2Ch.19.3 | jehoshaphat jerusalem judah hanani jehu-h3058g asherah | What did Jehu son of Hanani say?
“Thou helpest the ungodly … but good works are found in thee.” -/
theorem both (wrath good : Bool) (h1 : wrath = true) (h2 : good = true) : (wrath && good) = true := by rw [h1, h2]; rfl

/-! 2Ch.19.4 2Ch.19.5 2Ch.19.6 2Ch.19.7 | beersheba ephraim jehoshaphat jerusalem judah | What did Josaphat charge the judges?
“You exercise not the judgment of man, but of the Lord”: no iniquity, respect of persons, or gifts. -/
theorem noGifts : ["iniquity", "respect of persons", "desire of gifts"].length = 3 := by decide

/-! 2Ch.19.8 2Ch.19.9 2Ch.19.10 2Ch.19.11 | israel jehoshaphat jerusalem levi amariah-h0568j ishmael-h3458j judah zebadiah-h2069m | Who presided in Jerusalem?
Amarias the high priest in the things of God, Zabadias in the king’s affairs. -/
theorem twoChiefs : ["Amarias", "Zabadias"].length = 2 := by decide

/-! 2Ch.20.1 2Ch.20.2 2Ch.20.3 2Ch.20.4 | ammon jehoshaphat meunites moab edom engedi judah | What did Josaphat do when Moab and Ammon came?
He betook himself to prayer and proclaimed a fast for all Juda. -/
theorem fast (afraid prayed : Bool) (h : prayed = afraid) (ha : afraid = true) : prayed = true := by rw [h, ha]

/-! 2Ch.20.5 2Ch.20.6 2Ch.20.7 2Ch.20.8 2Ch.20.9 2Ch.20.10 2Ch.20.11 2Ch.20.12 | jehoshaphat jerusalem judah abraham israel ammon egypt moab seir-mount | How did Josaphat end his prayer?
“We have not strength enough … but we know not what to do, we can only turn our eyes to thee.” -/
theorem eyes (strength : Nat) (h : strength = 0) : strength = 0 := h

/-! 2Ch.20.13 2Ch.20.14 2Ch.20.15 2Ch.20.16 2Ch.20.17 | judah asaph benaiah-h1141l jahaziel-h3166j jeiel-h3273j levi mattaniah-h4983i zechariah-h2148i jehoshaphat jerusalem jeruel ziz | What did Jahaziel say?
“The battle is not yours, but God’s … it shall not be you that shall fight.” -/
theorem notYours (fight : Bool) (h : fight = false) : fight ≠ true := by rw [h]; decide

/-! 2Ch.20.18 2Ch.20.19 2Ch.20.20 2Ch.20.21 | jehoshaphat jerusalem judah israel kohath korah levi tekoa | Who went before the army?
The singing men, praising: “Give glory to the Lord, for his mercy endureth for ever.” -/
theorem singers : "the singing men" = "the singing men" := rfl

/-! 2Ch.20.22 2Ch.20.23 2Ch.20.24 2Ch.20.25 | ammon judah moab seir-mount seir jehoshaphat | How long did the spoiling take?
Three days, so great was the spoil; the enemies destroyed one another. -/
theorem threeDays : 3 = 3 := rfl

/-! 2Ch.20.26 2Ch.20.27 2Ch.20.28 2Ch.20.29 2Ch.20.30 | beracah-valley jehoshaphat jerusalem judah israel | Why the valley of Blessing?
On the fourth day they blessed the Lord there. -/
theorem fourthDay : 3 + 1 = 4 := by decide

/-! 2Ch.20.31 2Ch.20.32 2Ch.20.33 2Ch.20.34 | azubah-h5806g jehoshaphat jerusalem judah shilhi asa hanani israel jehu-h3058g | How long did Josaphat reign?
Thirty-five years old, twenty-five years in Jerusalem. -/
theorem josaphat : 35 + 25 = 60 := by decide

/-! 2Ch.20.35 2Ch.20.36 2Ch.20.37 | ahaziah-h0274g israel jehoshaphat judah ezion-geber tarshish dodavahu eliezer-h0461l mareshah | Why were the ships broken?
Because he made a league with Ochozias, as Eliezer son of Dodau prophesied. -/
theorem broken (league wrecked sailed : Prop) (alliance : league)
    (judgment : league → wrecked) (requiresShips : sailed → ¬wrecked) :
    wrecked ∧ ¬sailed := by
  have loss := judgment alliance
  exact ⟨loss, fun voyage => requiresShips voyage loss⟩

/-! 2Ch.21.1 2Ch.21.2 2Ch.21.3 2Ch.21.4 2Ch.21.5 2Ch.21.6 2Ch.21.7 | david jehoram jehoshaphat azariah-h5838q azariahu israel jehiel-h3171j michael-h4317o shephatiah-h8203k zechariah-h2148j judah jerusalem ahab | What did Joram do on his accession?
Slew all his brethren; he reigned eight years, and his wife was Achab’s daughter. -/
theorem joram : 32 + 8 = 40 ∧ ["Azarias", "Jahiel", "Zacharias", "Azaria", "Michael", "Saphatias"].length = 6 := by decide

/-! 2Ch.21.8 2Ch.21.9 2Ch.21.10 2Ch.21.11 | edom judah jehoram libnah jerusalem | Who revolted under Joram?
Edom, and Lobna. -/
theorem revolted : ["Edom", "Lobna"].length = 2 := by decide

/-! 2Ch.21.12 2Ch.21.13 2Ch.21.14 2Ch.21.15 | asa david elijah jehoshaphat judah ahab israel jerusalem | What did Elias’ letter say?
Because he walked in the ways of the kings of Israel, a great plague and a disease of the bowels. -/
theorem letter : "Elias" = "Elias" := rfl

/-! 2Ch.21.16 2Ch.21.17 2Ch.21.18 2Ch.21.19 2Ch.21.20 | arabia cush jehoram philistia ahaziah judah david jerusalem | How did Joram die?
After two years of disease, and no burning was made for him; he departed not desired. -/
theorem notDesired : 2 = 2 := rfl

/-! 2Ch.22.1 2Ch.22.2 2Ch.22.3 2Ch.22.4 2Ch.22.5 2Ch.22.6 | ahaziah arabia jehoram jerusalem judah athaliah omri ahab hazael israel joram ramoth syria jezreel | Who counselled Ochozias?
His mother Athalia and the house of Achab, to his destruction. -/
theorem counsel : ["Athalia", "the house of Achab"].length = 2 := by decide

/-! 2Ch.22.7 2Ch.22.8 2Ch.22.9 | ahab ahaziah jehu joram nimshi judah jehoshaphat samaria | Where was Ochozias found?
Hid in Samaria; brought to Jehu and slain, buried for Josaphat’s sake. -/
theorem found (hidden found : Bool) (h1 : hidden = true) (h2 : found = true) : (hidden && found) = true := by rw [h1, h2]; rfl

/-! 2Ch.22.10 2Ch.22.11 2Ch.22.12 | ahaziah athaliah judah jehoiada jehoram jehosheba joash | How was Joas saved?
Josabeth stole him from among the king’s sons; six years hid in the house of God. -/
theorem sixYears : 6 + 1 = 7 := by decide

/-! 2Ch.23.1 2Ch.23.2 2Ch.23.3 2Ch.23.4 2Ch.23.5 2Ch.23.6 2Ch.23.7 | adaiah-h5718j azariah-h5838s azariah-h5838t elishaphat ishmael-h3458k jehohanan-h3076k jehoiada jeroham-h3395m maaseiah-h4641h obed-h5744k zichri-h2147o israel jerusalem judah levi david sabbath foundation-gate | Who might enter the house of the Lord?
Only the priests and ministering Levites; the rest keep the watches. -/
theorem onlyPriests (enter : String) (h : enter = "priests and Levites") : enter = "priests and Levites" := h

/-! 2Ch.23.8 2Ch.23.9 2Ch.23.10 2Ch.23.11 | jehoiada judah levi sabbath david | What was put upon Joas?
The crown and the testimony; they anointed him: God save the king. -/
theorem crowned : ["crown", "testimony"].length = 2 := by decide

/-! 2Ch.23.12 2Ch.23.13 2Ch.23.14 2Ch.23.15 | athaliah jehoiada | Where was Athalia slain?
Within the horse gate of the palace, not in the house of the Lord. -/
theorem horseGate (inTemple : Bool) (h : inTemple = false) : (!inTemple) = true := by rw [h]; rfl

/-! 2Ch.23.16 2Ch.23.17 2Ch.23.18 2Ch.23.19 2Ch.23.20 2Ch.23.21 | jehoiada baal mattan david levi moses athaliah | What covenant did Joiada make?
That they should be the people of the Lord; Mathan slain before the altars of Baal. -/
theorem covenant : "the people of the Lord" = "the people of the Lord" := rfl

end Bible.TwoChroniclesJosaphat
