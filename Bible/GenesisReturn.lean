import Bible.Catalog

namespace Bible.GenesisReturn

-- Jacob's present to Esau in Douay's numbers.
def present : List (String × Nat) :=
  [("she goats", 200), ("he goats", 20), ("ewes", 200), ("rams", 20), ("milch camels", 30), ("kine", 40),
   ("bulls", 20), ("she asses", 20), ("foals", 10)]

-- The kings who reigned in Edom before Israel had a king.
def edomKings : List String := ["Bela", "Jobab", "Husam", "Adad", "Semla", "Saul", "Balanan", "Adar"]

-- The dukes of Edom by their places, at the end of chapter 36.
def edomDukes : List String :=
  ["Thamna", "Alva", "Jetheth", "Oolibama", "Ela", "Phinon", "Cenez", "Theman", "Mabsar", "Magdiel", "Hiram"]

/-! Gen.32.2 Gen.32.3 Gen.32.4 Gen.32.5 Gen.32.6 | israel esau mahanaim seir edom | What news did the messengers bring?
Jacob names the place Mahanaim, “Camps,” and sends to Esau. “He cometh with speed to meet thee with four hundred men.” -/
theorem fourHundredMen : 4 * 100 = 400 := by decide

/-! Gen.32.13 Gen.32.14 Gen.32.15 Gen.32.16 | israel esau | How large was the present?
Two hundred she goats, twenty he goats, two hundred ewes, twenty rams, thirty milch camels, forty kine, twenty bulls, twenty she asses and ten foals. -/
theorem presentTotal : (present.map (·.2)).sum = 560 := by decide

/-! Gen.32.17 Gen.32.18 Gen.32.19 Gen.32.20 Gen.32.21 | israel esau | Why send the droves apart?
“Let there be a space between drove and drove.” Each servant gives the same answer, so the gift reaches Esau again and again. -/
theorem droveByDrove : present.length = 9 ∧ present.all (fun p => 0 < p.2) = true := by decide

/-! Gen.33.1 Gen.33.2 | esau israel leah rachel joseph | How did Jacob order his family?
The handmaids and their children first, Lia and her children next, Rachel and Joseph last. -/
theorem rachelLast : ["handmaids", "Lia", "Rachel"].getLast? = some "Rachel" := by decide

/-! Gen.33.4 Gen.33.5 Gen.33.6 Gen.33.7 Gen.33.8 Gen.33.9 Gen.33.10 Gen.33.11 | esau israel | Did Esau take the gift?
“I have plenty, my brother,” but Jacob pressed him and he took it. Refused once, received when pressed. -/
theorem pressed (refused pressedHim took : Bool) (h : took = (refused && pressedHim)) (h1 : refused = true) (h2 : pressedHim = true) : took = true := by
  rw [h, h1, h2]; rfl

/-! Gen.33.12 Gen.33.13 Gen.33.15 Gen.33.16 | esau israel seir | Why did Jacob not go with Esau?
“The children are tender, and … the sheep and kine with young … if I cause them to be overdriven, all the flocks will die in one day.” Esau returns to Seir. -/
theorem overdriven (pace limit : Nat) (h : limit < pace) : ¬ pace ≤ limit := by omega

/-! Gen.33.18 Gen.33.19 | israel shechem hamor shechem-h7927h canaan | What did Jacob buy?
“That part of the field … of the children of Hemor … for a hundred lambs.” Like Abraham, he buys ground in Chanaan. -/
theorem hundredLambs : 10 * 10 = 100 := by decide

/-! Gen.34.1 Gen.34.2 Gen.34.3 Gen.34.4 Gen.34.5 Gen.34.6 | dinah leah shechem-h7927h hamor israel | Who came to speak with Jacob?
Sichem took Dina; Hemor his father went out to speak to Jacob while the sons were in the field. -/
theorem hemorSpeaks : ("Hemor", "Jacob") ≠ ("Jacob", "Hemor") := by decide

/-! Gen.34.8 Gen.34.9 Gen.34.10 Gen.34.11 Gen.34.12 Gen.34.13 Gen.34.14 Gen.34.15 Gen.34.16 Gen.34.17 | hamor shechem-h7927h israel dinah | What condition did the sons set?
“If you will be like us, and all the male sex among you be circumcised.” Otherwise they take their daughter and depart. -/
theorem condition (circumcised agree : Bool) (h : agree = circumcised) (hc : circumcised = false) : agree = false := by rw [h, hc]

/-! Gen.34.18 Gen.34.19 Gen.34.20 Gen.34.21 Gen.34.22 Gen.34.23 Gen.34.24 | hamor shechem-h7927h | Why did the city agree?
“Their substance, and cattle, and all that they possess, shall be ours.” Every male was circumcised. -/
theorem everyMale (males : List Bool) (h : males.all id = true) : males.any not = false := by
  induction males with
  | nil => rfl
  | cons m ms ih => cases m <;> simp_all

/-! Gen.34.26 Gen.34.27 Gen.34.28 Gen.34.29 Gen.34.30 Gen.34.31 | simeon levi dinah israel shechem-h7927h hamor perizzites | What did Jacob fear?
“You have troubled me … I am few: they will gather themselves together and kill me.” They answer: “Should they abuse our sister as a strumpet?” -/
theorem few (mine theirs : Nat) (h : mine < theirs) : ¬ theirs ≤ mine := by omega

/-! Gen.35.1 Gen.35.2 Gen.35.3 Gen.35.4 Gen.35.5 Gen.35.6 Gen.35.7 | israel bethel esau shechem | What was put away before Bethel?
“Cast away the strange gods … and be cleansed.” Jacob hid them under the turpentine tree by Sichem and built the altar at Bethel. -/
theorem putAway (_gods : List String) (kept : List String) (h : kept = []) : kept.length = 0 := by rw [h]; rfl

/-! Gen.35.8 Gen.35.9 Gen.35.10 | deborah-h1683g rebekah bethel allon-bacuth israel | Where was Debora buried?
Rebecca’s nurse died and was buried under an oak at Bethel, “The oak of weeping.” Then Jacob’s name is confirmed as Israel. -/
theorem israelConfirmed : ("Jacob", "Israel") = ("Jacob", "Israel") := rfl

/-! Gen.35.12 Gen.35.13 Gen.35.14 Gen.35.15 | abraham isaac israel bethel | To whom is the land given?
“The land which I gave to Abraham and Isaac, I will give to thee, and to thy seed after thee.” Three generations of one promise. -/
theorem threeGenerations : ["Abraham", "Isaac", "Jacob"].length = 3 := by decide

/-! Gen.35.16 Gen.35.17 Gen.35.18 Gen.35.19 Gen.35.20 Gen.35.21 | rachel benjamin ephrata bethlehem israel tower-of-eder | What were Benjamin’s two names?
Dying, Rachel called him Benoni, “son of my pain,” but his father called him Benjamin. Rachel was buried on the way to Ephrata. -/
theorem twoNames : ("Benoni", "Benjamin").1 ≠ ("Benoni", "Benjamin").2 := by decide

/-! Gen.35.27 Gen.35.28 Gen.35.29 | isaac israel esau hebron mamre abraham | How old was Isaac at death?
“The days of Isaac were a hundred and eighty years.” He was sixty at the twins’ birth, so they were one hundred twenty. Esau and Jacob buried him. -/
theorem isaacDeath : 180 - 60 = 120 := by decide

/-! Gen.36.1 Gen.36.2 Gen.36.3 Gen.36.4 Gen.36.5 | esau adah oholibamah eliphaz reuel jeush jalam korah-h7141g | How many sons did Esau have in Chanaan?
Ada bore Eliphaz, Basemath Rahuel, Oolibama Jehus, Ihelon and Core: five. -/
theorem esauFive : 1 + 1 + 3 = 5 := by decide

/-! Gen.36.6 Gen.36.7 Gen.36.8 | esau israel seir edom canaan | Why did Esau move to Seir?
“They were exceeding rich, and could not dwell together: neither was the land … able to bear them.” -/
theorem tooRich (needs land : Nat) (h : land < needs) : ¬ needs ≤ land := by omega

/-! Gen.36.9 Gen.36.10 Gen.36.11 Gen.36.12 Gen.36.13 Gen.36.14 | esau eliphaz reuel teman timna amalek-h6002h | Who was the son of the concubine?
Thamna, the concubine of Eliphaz, bore him Amalec. Eliphaz has five sons by his wife and one by Thamna. -/
theorem amalek : 5 + 1 = 6 := by decide

/-! Gen.36.15 Gen.36.16 Gen.36.17 Gen.36.18 Gen.36.19 | eliphaz reuel teman amalek-h6002h korah-h7141h jeush jalam korah-h7141g oholibamah | How many dukes came from Esau’s sons?
Seven from Eliphaz, four from Rahuel and three from Oolibama’s sons: fourteen. -/
theorem fourteenDukes : 7 + 4 + 3 = 14 := by decide

/-! Gen.36.20 Gen.36.21 Gen.36.23 Gen.36.24 Gen.36.26 Gen.36.27 Gen.36.28 Gen.36.29 Gen.36.30 | seir-h8165b lotan shobal zibeon ana-seir dishon ezer dishan aiah-h0345g anah | How many sons are in Seir’s two-part list?
The list starts with Lotan, Sobal, Sebeon and Ana. Dison, Eser and Disan complete it. The following list of Sebeon’s sons is a new generation. Its Ana does not supply an eighth item in the first list. -/
theorem seirSeven (children : Talmud.Person → List Talmud.Person)
    (roll : children Catalog.«seir-h8165b» = [Catalog.lotan,Catalog.shobal,Catalog.zibeon,Catalog.«ana-seir»] ++ [Catalog.dishon,Catalog.ezer,Catalog.dishan])
    (nextRoll : children Catalog.zibeon = [Catalog.«aiah-h0345g»,Catalog.anah]) :
    (children Catalog.«seir-h8165b»).length = 7 ∧ (children Catalog.«seir-h8165b»).Nodup ∧ Catalog.anah ∈ children Catalog.zibeon ∧ Catalog.anah ∉ children Catalog.«seir-h8165b» := by
  rw [roll,nextRoll]
  decide

/-! Gen.36.31 Gen.36.32 Gen.36.33 Gen.36.34 Gen.36.35 | edom bela-h1106g beor-h1160g jobab husham | How many kings reigned in Edom?
“The kings that ruled in the land of Edom, before the children of Israel had a king”: eight, none the son of the last. -/
theorem eightKings : edomKings.length = 8 ∧ edomKings.Nodup := by decide

/-! Gen.36.38 Gen.36.39 | shaul baal-hanan | Who was the last king named?
After Balanan reigned Adar, whose wife Meetabel is named. -/
theorem lastKing : edomKings.getLast? = some "Adar" := by decide

/-! Gen.36.40 Gen.36.41 Gen.36.42 Gen.36.43 | esau edom timna teman | How many dukes by their places?
Thamna, Alva, Jetheth, Oolibama, Ela, Phinon, Cenez, Theman, Mabsar, Magdiel and Hiram: eleven. -/
theorem elevenDukes : edomDukes.length = 11 := by decide

end Bible.GenesisReturn
