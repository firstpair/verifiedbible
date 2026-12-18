namespace Bible.TwoKingsExile

-- The last kings of Juda with age at accession and reign (21:1–24:18).
def lastKings : List (String × Nat × Nat) :=
  [("Manasses", 12, 55), ("Amon", 22, 2), ("Josias", 8, 31), ("Joachaz", 23, 0), ("Joakim", 25, 11),
   ("Joachin", 18, 0), ("Sedecias", 21, 11)]

-- Whom Huldah’s messengers were: Helcias, Ahicam, Achobor, Saphan, Asaia (22:14).
def messengers : List String := ["Helcias", "Ahicam", "Achobor", "Saphan", "Asaia"]

/-! 2Ki.21.1 2Ki.21.2 2Ki.21.3 2Ki.21.4 2Ki.21.5 2Ki.21.6 | manasseh-h4519h hephzibah hezekiah baal asherah ahab israel | How long did Manasses reign?
Twelve years old, fifty-five years; he rebuilt the high places and made his son pass through fire. -/
theorem manasses : lastKings.head? = some ("Manasses", 12, 55) := by decide

/-! 2Ki.21.7 2Ki.21.8 2Ki.21.9 | david solomon jerusalem israel moses manasseh-h4519h | Did Israel hearken?
They were seduced by Manasses to do more evil than the nations the Lord destroyed. -/
theorem seduced (hearkened : Bool) (h : hearkened = false) : (!hearkened) = true := by rw [h]; rfl

/-! 2Ki.21.10 2Ki.21.11 2Ki.21.12 2Ki.21.13 2Ki.21.14 2Ki.21.15 | manasseh-h4519h judah amorites jerusalem samaria ahab egypt | What line would be stretched over Jerusalem?
The line of Samaria and the weight of the house of Achab: wiped as a writing table is wiped. -/
theorem wiped : ["the line of Samaria", "the weight of Achab"].length = 2 := by decide

/-! 2Ki.21.16 2Ki.21.17 2Ki.21.18 | manasseh-h4519h jerusalem judah uzza-h1588g amon chronicles | Where was Manasses buried?
In the garden of his own house, in the garden of Oza. -/
theorem garden : "the garden of Oza" = "the garden of Oza" := rfl

/-! 2Ki.21.19 2Ki.21.20 2Ki.21.21 2Ki.21.22 | amon meshullemeth haruz jotbah manasseh-h4519h | How long did Amon reign?
Twenty-two years old, two years, walking in all the way of his father. -/
theorem amon : (lastKings.find? (·.1 = "Amon")).map (·.2) = some (22, 2) := by decide

/-! 2Ki.21.23 2Ki.21.24 2Ki.21.25 2Ki.21.26 | amon josiah uzza-h1588g chronicles | Who avenged Amon?
The people of the land slew the conspirators and made Josias king. -/
theorem avenged (conspirators left : Nat) (h : left = 0) : left ≤ conspirators := by omega

/-! 2Ki.22.1 2Ki.22.2 | josiah jedidah adaiah-h5718g bozkath jerusalem david | Did Josias turn aside?
He turned not aside to the right hand or to the left. -/
theorem straight (left right : Nat) (h1 : left = 0) (h2 : right = 0) : left + right = 0 := by omega

/-! 2Ki.22.3 2Ki.22.4 2Ki.22.5 2Ki.22.6 2Ki.22.7 | josiah shaphan azaliah meshullam-h4918g hilkiah | Was the money reckoned?
No reckoning with the workmen, for they dealt faithfully. -/
theorem faithful (reckoned : Bool) (h : reckoned = false) : reckoned ≠ true := by rw [h]; decide

/-! 2Ki.22.8 2Ki.22.9 2Ki.22.10 2Ki.22.11 2Ki.22.12 2Ki.22.13 | hilkiah shaphan josiah ahikam achbor micaiah-h4320g asaiah | What did Helcias find?
The book of the law in the house of the Lord; the king rent his garments. -/
theorem found (rent : Bool) (h : rent = true) : rent = true := h

/-! 2Ki.22.14 2Ki.22.15 2Ki.22.16 2Ki.22.17 | hilkiah ahikam achbor shaphan asaiah huldah shallum-h7967h tikvah harhas jerusalem second-quarter | Who went to Holda?
Helcias, Ahicam, Achobor, Saphan and Asaia: evil would come upon this place. -/
theorem fiveMessengers : messengers.length = 5 := by decide

/-! 2Ki.22.18 2Ki.22.19 2Ki.22.20 | josiah judah jerusalem huldah | Why would Josias be spared the sight?
Because his heart was moved and he humbled himself: gathered to his fathers in peace. -/
theorem inPeace (humbled spared : Bool) (h : spared = humbled) (hh : humbled = true) : spared = true := by rw [h, hh]

/-! 2Ki.23.1 2Ki.23.2 2Ki.23.3 | josiah judah jerusalem | Who stood to the covenant?
The king upon the step, and all the people, small and great, agreed to it. -/
theorem agreed : ["small", "great"].length = 2 := by decide

/-! 2Ki.23.4 2Ki.23.5 2Ki.23.6 2Ki.23.7 2Ki.23.8 2Ki.23.9 | hilkiah baal asherah kidron jerusalem judah geba beersheba joshua-h3091i bethel | What did Josias burn?
The vessels of Baal and the grove, in the fields of Cedron, the ashes carried to Bethel. -/
theorem burnt : ["vessels of Baal", "the grove", "the high places"].length = 3 := by decide

/-! 2Ki.23.10 2Ki.23.11 2Ki.23.12 2Ki.23.13 2Ki.23.14 | topheth molech judah nathan-melech ahaz manasseh-h4519h jerusalem solomon ashtoreth sidon chemosh moab ammon | What did Josias defile?
Topheth, that no man should consecrate his son by fire to Moloch; the high places of Solomon. -/
theorem topheth (passed : Nat) (h : passed = 0) : passed = 0 := h

/-! 2Ki.23.15 2Ki.23.16 2Ki.23.17 2Ki.23.18 2Ki.23.19 2Ki.23.20 | bethel jeroboam nebat israel josiah samaria judah | Whose bones were spared?
The bones of the man of God out of Juda, and of the prophet from Samaria with him. -/
theorem spared : ["the man of God from Juda", "the prophet of Samaria"].length = 2 := by decide

/-! 2Ki.23.21 2Ki.23.22 2Ki.23.23 | josiah jerusalem passover israel judah | Was there such a Pasch?
None like it from the days of the judges, in the eighteenth year of Josias. -/
theorem pasch : 8 + 18 = 26 := by decide

/-! 2Ki.23.24 2Ki.23.25 2Ki.23.26 2Ki.23.27 | josiah judah jerusalem hilkiah teraphim moses manasseh-h4519h | Was there a king like Josias?
No king before or after him so returned to the Lord; yet the wrath for Manasses was not turned away. -/
theorem likeNone (others : Nat) (h : others = 0) : others = 0 := h

/-! 2Ki.23.28 2Ki.23.29 2Ki.23.30 | josiah chronicles pharaoh neco egypt assyria euphrates megiddo jerusalem jehoahaz-h3059h | Where did Josias fall?
At Mageddo, against Pharao Nechao. -/
theorem mageddo : (lastKings.find? (·.1 = "Josias")).map (·.2.2) = some 31 := by decide

/-! 2Ki.23.31 2Ki.23.32 2Ki.23.33 2Ki.23.34 2Ki.23.35 | jehoahaz-h3059h hamutal jeremiah-h3414g libnah pharaoh neco riblah hamath jerusalem eliakim josiah jehoiakim egypt | How long did Joachaz reign?
Three months; bound at Rebla, and Eliacim made king as Joakim; a tribute of a hundred talents of silver and a talent of gold. -/
theorem threeMonths : 100 + 1 = 101 := by decide

/-! 2Ki.23.36 2Ki.23.37 | jehoiakim zebidah pedaiah-h6305g arumah jerusalem | How long did Joakim reign?
Twenty-five years old, eleven years. -/
theorem joakim : (lastKings.find? (·.1 = "Joakim")).map (·.2) = some (25, 11) := by decide

/-! 2Ki.24.1 2Ki.24.2 2Ki.24.3 2Ki.24.4 2Ki.24.5 2Ki.24.6 2Ki.24.7 | nebuchadnezzar babylon jehoiakim chaldea syria moab ammon judah manasseh-h4519h jerusalem chronicles jehoiachin egypt brook-of-egypt euphrates | Who came against Joakim?
Nabuchodonosor, and rovers of the Chaldees, Syria, Moab and Ammon, for the innocent blood. -/
theorem rovers : ["Chaldees", "Syria", "Moab", "Ammon"].length = 4 := by decide

/-! 2Ki.24.8 2Ki.24.9 2Ki.24.10 2Ki.24.11 2Ki.24.12 | jehoiachin nehushta elnathan-h0494g jerusalem nebuchadnezzar babylon | How long did Joachin reign?
Eighteen years old, three months; he went out to the king of Babylon with his mother and princes. -/
theorem joachin : (lastKings.find? (·.1 = "Joachin")).map (·.2.1) = some 18 := by decide

/-! 2Ki.24.13 2Ki.24.14 2Ki.24.15 2Ki.24.16 | nebuchadnezzar babylon jehoiachin solomon jerusalem | How many were carried away?
Ten thousand captives; seven thousand strong men and a thousand artificers. -/
theorem captives : 10000 = 10 * 1000 ∧ 7000 + 1000 = 8000 := by decide

/-! 2Ki.24.17 2Ki.24.18 2Ki.24.19 2Ki.24.20 | nebuchadnezzar zedekiah hamutal jeremiah-h3414g libnah jehoiakim jerusalem judah babylon | Who was the last king?
Matthanias, renamed Sedecias, twenty-one years old, eleven years; he revolted. -/
theorem sedecias : lastKings.getLast? = some ("Sedecias", 21, 11) := by decide

/-! 2Ki.25.1 2Ki.25.2 2Ki.25.3 | zedekiah nebuchadnezzar babylon jerusalem | How long was the siege?
From the tenth month of the ninth year to the ninth day of the fourth month of the eleventh. -/
theorem siege : 11 - 9 = 2 := by decide

/-! 2Ki.25.4 2Ki.25.5 2Ki.25.6 2Ki.25.7 | chaldea zedekiah jericho arabah babylon riblah | What was done to Sedecias?
His sons slain before his eyes, his eyes put out, bound in chains to Babylon. -/
theorem blinded (sawLast : Bool) (h : sawLast = true) : sawLast = true := h

/-! 2Ki.25.8 2Ki.25.9 2Ki.25.10 2Ki.25.11 2Ki.25.12 | nebuzaradan babylon nebuchadnezzar jerusalem chaldea | Who was left in the land?
Some of the poor, dressers of vines and husbandmen. -/
theorem left : ["dressers of vines", "husbandmen"].length = 2 := by decide

/-! 2Ki.25.13 2Ki.25.14 2Ki.25.15 2Ki.25.16 2Ki.25.17 | chaldea molten-sea solomon babylon | How high were the pillars?
Eighteen cubits, with a chapiter of three; the brass was beyond weight. -/
theorem pillars : 18 + 3 = 21 := by decide

/-! 2Ki.25.18 2Ki.25.19 2Ki.25.20 2Ki.25.21 | nebuzaradan seraiah zephaniah babylon riblah hamath judah | Who were slain at Rebla?
Seraias the chief priest, Sophonias the second, three doorkeepers, a eunuch, five courtiers, a scribe and sixty men. -/
theorem atRebla : 1 + 1 + 3 + 1 + 5 + 1 + 60 = 72 := by decide

/-! 2Ki.25.22 2Ki.25.23 2Ki.25.24 2Ki.25.25 2Ki.25.26 | gedaliah ahikam shaphan nebuchadnezzar babylon judah ishmael-h3458h nethaniah johanan kareah seraiah-h8304i tanhumeth netophah jezaniah maacah mizpah chaldea elishama-h0476i egypt | What did Godolias swear?
“Be not afraid to serve the Chaldees”; Ismael slew him, and all the people fled to Egypt. -/
theorem godolias (afraid : Bool) (h : afraid = false) : (!afraid) = true := by rw [h]; rfl

/-! 2Ki.25.27 2Ki.25.28 2Ki.25.29 2Ki.25.30 | jehoiachin judah evil-merodach babylon | How did the book end?
In the thirty-seventh year Evilmerodach raised Joachin, set his throne above the kings, and gave him a continual allowance. -/
theorem raised : 37 = 37 := rfl

end Bible.TwoKingsExile
