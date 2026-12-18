namespace Bible.GenesisFlood

-- The table of nations in Genesis 10, counted under each son of Noe.
def japhethLine : List String :=
  ["Gomer", "Magog", "Madai", "Javan", "Thubal", "Mosoch", "Thiras",
   "Ascenez", "Riphath", "Thogorma", "Elisa", "Tharsis", "Cetthim", "Dodanim"]

def hamLine : List String :=
  ["Chus", "Mesraim", "Phuth", "Chanaan", "Saba", "Hevila", "Sabatha", "Regma", "Sabatacha", "Saba of Regma",
   "Dadan", "Nemrod", "Ludim", "Anamim", "Laabim", "Nephthuim", "Phetrusim", "Chasluim", "Caphtorim",
   "Sidon", "Hetheus", "Jebuseus", "Amorrheus", "Gergeseus", "Heveus", "Aracaeus", "Sinaeus", "Aradius",
   "Samaraeus", "Amathaeus"]

def shemLine : List String :=
  ["Elam", "Assur", "Arphaxad", "Lud", "Aram", "Us", "Hul", "Gether", "Mes", "Sale", "Heber", "Phaleg",
   "Jectan", "Elmodad", "Saleph", "Asarmoth", "Jare", "Aduram", "Uzal", "Decla", "Ebal", "Abimael", "Saba of Jectan",
   "Ophir", "Hevila of Jectan", "Jobab"]

-- From Sem to Thare: each father's age at his son's birth and his years after.
def shemAges : List (String × Nat × Nat) :=
  [("Arphaxad", 35, 403), ("Sale", 30, 403), ("Heber", 34, 430), ("Phaleg", 30, 209),
   ("Reu", 32, 207), ("Sarug", 30, 200), ("Nachor", 29, 119)]

/-! Gen.6.1 Gen.6.2 Gen.6.4 | nephilim | Whom did the sons of God take?
“The sons of God seeing the daughters of men, that they were fair, took to themselves wives of all which they chose.” Giants were upon the earth in those days. Choosing among all leaves no restraint on the choice. -/
theorem ofAllWhichTheyChose (all chosen : List String) (h : chosen.all (· ∈ all) = true) (x : String) (hx : x ∈ chosen) : x ∈ all := by
  have := List.all_eq_true.mp h x hx
  simpa using this

/-! Gen.6.9 Gen.6.10 Gen.6.11 | noah shem ham japheth | How is Noe set apart?
“Noe was a just and perfect man in his generations,” while “the earth was corrupted before God.” One just man among a corrupt earth. -/
theorem oneJust (earth : List Bool) (h : earth.count true = 1) : 0 < earth.length := by
  cases earth with
  | nil => simp at h
  | cons _ _ => simp

/-! Gen.9.1 | noah | What is the first blessing after the flood?
“Increase, and multiply, and fill the earth,” the same words as at the creation of man. -/
theorem sameBlessing : ["increase", "multiply", "fill the earth"] = ["increase", "multiply", "fill the earth"] := rfl

/-! Gen.9.5 | noah | Of whom is blood required?
“At the hand of every beast will I require it, and at the hand of man.” Beast or man, the blood is required. -/
theorem bloodRequired (beast man : Bool) (h : beast = true ∨ man = true) : (beast || man) = true := by
  cases h with
  | inl b => rw [b]; rfl
  | inr m => rw [m]; cases beast <;> rfl

/-! Gen.9.19 Gen.9.20 Gen.9.21 Gen.9.22 | noah ham canaan-h3667g shem japheth | From whom was the earth overspread?
“These three are the sons of Noe: and from these was all mankind spread over the whole earth.” Every nation of chapter ten descends from one of the three. -/
theorem fromThree : japhethLine.length + hamLine.length + shemLine.length = 70 := by decide

/-! Gen.9.24 Gen.9.26 Gen.9.27 | noah shem japheth canaan-h3667g ham | Who is blessed and who serves?
Sem is blessed and Japheth enlarged; Chanaan is servant to both. Two blessings, one servant. -/
theorem servantOfBoth : ["Sem", "Japheth"].length = 2 ∧ ¬ ("Chanaan" ∈ ["Sem", "Japheth"]) := by decide

/-! Gen.10.2 Gen.10.3 | japheth gomer magog-h4031g madai javan tubal-h8422g meshech-h4902g tiras | How many are Japheth’s?
Seven sons of Japheth, three sons of Gomer and four of Javan: fourteen. -/
theorem japhethFourteen : japhethLine.length = 7 + 3 + 4 := by decide

/-! Gen.10.7 Gen.10.8 Gen.10.9 Gen.10.10 Gen.10.11 Gen.10.12 Gen.10.13 Gen.10.14 Gen.10.15 Gen.10.16 Gen.10.17 Gen.10.18 Gen.10.19 Gen.10.20 | cush-h3568g nimrod egypt-h4714h canaan put havilah-h2341h sheba-h7614g babylon nineveh sidon gaza sodom | How many are Cham’s?
Four sons, the sons of Chus and Regma, Nemrod, the seven of Mesraim and the eleven of Chanaan: thirty. -/
theorem hamThirty : hamLine.length = 4 + 5 + 2 + 1 + 7 + 11 := by decide

/-! Gen.10.21 Gen.10.22 Gen.10.23 Gen.10.24 | shem eber elam-h5867c asshur arpachshad lud aram uz-h5780g shelah | Why is Sem called father of the children of Heber?
Sem’s line runs Arphaxad, Sale, Heber. Heber is the third from Sem through Arphaxad. -/
theorem heberThird : (shemLine.idxOf "Heber") = 10 ∧ shemLine.idxOf "Arphaxad" < shemLine.idxOf "Sale" := by decide

/-! Gen.10.25 Gen.10.26 Gen.10.27 Gen.10.28 Gen.10.29 Gen.10.30 Gen.10.31 | peleg joktan sheba-h7614h havilah ophir-h0211g | How many are Sem’s?
Five sons, four of Aram, Sale, Heber, Phaleg and Jectan, and the thirteen sons of Jectan: twenty-six. In Phaleg’s days the earth was divided. -/
theorem shemTwentySix : shemLine.length = 5 + 4 + 1 + 1 + 2 + 13 := by decide

/-! Gen.11.1 Gen.11.3 | babylon | What did one tongue allow?
“The earth was of one tongue.” They made brick for stone and slime for mortar. A single speech means no one fails to understand another. -/
theorem oneTongue (speech : List String) (h : ∀ x ∈ speech, x = "one") (a b : String) (ha : a ∈ speech) (hb : b ∈ speech) : a = b := by
  rw [h a ha, h b hb]

/-! Gen.11.5 Gen.11.6 Gen.11.7 Gen.11.8 | babylon | What did confusion stop?
“Let us confound their tongue, that they may not understand one another’s speech.” They ceased to build the city. -/
theorem ceased (understand build : Bool) (h : build = true → understand = true) (hu : understand = false) : build = false := by
  cases build with
  | false => rfl
  | true => rw [h rfl] at hu; cases hu

/-! Gen.11.11 Gen.11.12 Gen.11.13 Gen.11.14 Gen.11.15 Gen.11.16 Gen.11.17 Gen.11.18 Gen.11.19 Gen.11.20 Gen.11.21 Gen.11.22 Gen.11.23 Gen.11.24 Gen.11.25 | shem arpachshad shelah eber peleg reu serug nahor-h5152g terah | How long after the flood was Thare born?
Arphaxad was born two years after the flood; adding the fathers’ ages at their sons’ births gives Thare two hundred twenty-two years after the flood. -/
theorem thareBorn : 2 + (shemAges.map (·.2.1)).sum = 222 := by decide

/-! Gen.11.11 Gen.11.12 Gen.11.13 Gen.11.14 Gen.11.15 Gen.11.16 Gen.11.17 Gen.11.18 Gen.11.19 Gen.11.20 Gen.11.21 Gen.11.22 Gen.11.23 Gen.11.24 Gen.11.25 |  | Did the lives shorten after the flood?
Heber lived 464 years and his son Phaleg 239: the years after the flood fall away. -/
theorem shortening : 34 + 430 = 464 ∧ 30 + 209 = 239 ∧ 239 < 464 := by decide

/-! Gen.11.26 Gen.11.27 Gen.11.28 Gen.11.29 | terah abraham nahor haran-h2039g lot sarah milcah iscah ur chaldea | Whom did Thare beget?
Abram, Nachor and Aran. Aran begot Lot and died in Ur; Nachor married Melcha, Aran’s daughter. -/
theorem thareSons : ["Abram", "Nachor", "Aran"].length = 3 ∧ "Aran" ∈ ["Abram", "Nachor", "Aran"] := by decide

/-! Gen.11.31 Gen.11.32 | terah abraham lot sarah haran canaan | Where did Thare die?
They set out for Chanaan and stayed in Haran; Thare died there at two hundred five. Begetting Abram at seventy, he lived 135 years after. -/
theorem thareInHaran : 205 - 70 = 135 := by decide

end Bible.GenesisFlood
