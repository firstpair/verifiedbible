namespace Bible.GenesisEgypt

-- The souls of Jacob's house in Genesis 46, counted by mother as the text totals them.
def souls : List (String × Nat) := [("Lia", 33), ("Zelpha", 16), ("Rachel", 14), ("Bala", 7)]

-- Jacob's sons in the order of the blessing in Genesis 49.
def blessed : List String :=
  ["Ruben", "Simeon", "Levi", "Juda", "Zabulon", "Issachar", "Dan", "Gad", "Aser", "Nephtali", "Joseph", "Benjamin"]

/-! Gen.42.2 Gen.42.3 Gen.42.4 Gen.42.5 Gen.42.6 Gen.42.7 | israel joseph benjamin egypt canaan | How many brothers went down?
“The ten brethren of Joseph went down,” for Jacob kept Benjamin back. Eleven brothers, ten sent. -/
theorem tenWent : 11 - 1 = 10 := by decide

/-! Gen.42.9 Gen.42.10 Gen.42.11 Gen.42.12 Gen.42.13 Gen.42.14 Gen.42.15 Gen.42.16 Gen.42.17 Gen.42.18 Gen.42.19 Gen.42.20 | joseph benjamin | What proof did Joseph demand?
“You are spies.” They were in prison three days; one stays bound while the rest bring the youngest brother. -/
theorem oneStays : 10 - 1 = 9 := by decide

/-! Gen.42.21 Gen.42.22 Gen.42.23 Gen.42.24 | reuben joseph simeon | Why did the brothers think they suffered?
“We deserve to suffer these things, because we have sinned against our brother.” Ruben reminds them he had said so. Joseph binds Simeon before them. -/
theorem deserved (sinned suffer : Bool) (h : sinned = true → suffer = true) (hs : sinned = true) : suffer = true := h hs

/-! Gen.42.25 Gen.42.26 Gen.42.27 Gen.42.29 Gen.42.30 Gen.42.31 Gen.42.32 Gen.42.33 Gen.42.34 Gen.42.35 | joseph simeon israel egypt | What did they find in their sacks?
Each man’s money was returned in his sack. Found in one sack on the road, then in all of them at home. -/
theorem everySack (sacks : List Bool) (h : sacks.all id = true) (s : Bool) (hs : s ∈ sacks) : s = true := by
  simpa using List.all_eq_true.mp h s hs

/-! Gen.42.37 Gen.42.38 | reuben benjamin israel sheol | What did Ruben offer?
“Kill my two sons, if I bring him not again.” Jacob refuses: “My son shall not go down with you.” -/
theorem twoSons : (2 : Nat) = 2 := rfl

/-! Gen.43.1 Gen.43.2 Gen.43.6 Gen.43.7 Gen.43.8 | israel judah benjamin | Who stood surety for Benjamin?
Juda: “I take the boy upon me, require him at my hand.” Without Benjamin, they shall not see the man’s face. -/
theorem surety (comes seeFace : Bool) (h : seeFace = comes) (hc : comes = true) : seeFace = true := by rw [h, hc]

/-! Gen.43.10 Gen.43.11 Gen.43.12 Gen.43.13 Gen.43.14 Gen.43.15 | israel benjamin joseph egypt | What did they carry back?
“Take double money with you,” the present, and Benjamin. Twice the money: once to buy and once to return. -/
theorem doubleMoney (price : Nat) : price + price = 2 * price := by omega

/-! Gen.43.16 Gen.43.17 Gen.43.18 Gen.43.19 Gen.43.20 Gen.43.21 Gen.43.22 | joseph benjamin | Why were the brothers afraid at Joseph’s house?
“Because of the money, which we carried back the first time in our sacks, we are brought in.” -/
theorem afraid (money fear : Bool) (h : fear = money) (hm : money = true) : fear = true := by rw [h, hm]

/-! Gen.43.26 Gen.43.27 Gen.43.28 Gen.43.29 Gen.43.30 Gen.43.31 Gen.43.32 Gen.43.33 | joseph benjamin egypt hebrews | How were the brothers seated?
“According to their birthright, and according to their age. And they wondered very much.” Seated in order of birth. -/
theorem byAge : blessed.take 4 = ["Ruben", "Simeon", "Levi", "Juda"] := by decide

/-! Gen.44.1 Gen.44.2 Gen.44.3 Gen.44.4 Gen.44.5 Gen.44.6 | joseph benjamin | Where was the cup put?
“Put my silver cup in the sack’s mouth of the youngest.” -/
theorem youngest : blessed.getLast? = some "Benjamin" := by decide

/-! Gen.44.7 Gen.44.8 Gen.44.9 Gen.44.10 Gen.44.11 Gen.44.12 Gen.44.13 | benjamin | Where was the cup found?
He searched “beginning at the eldest and ending at the youngest, he found the cup in Benjamin’s sack”: the last searched. -/
theorem lastSearched : (["Ruben", "Simeon", "Levi", "Juda", "Benjamin"].reverse.head?) = some "Benjamin" := by decide

/-! Gen.44.14 Gen.44.15 Gen.44.17 Gen.44.18 Gen.44.19 Gen.44.20 Gen.44.21 Gen.44.22 Gen.44.23 | judah joseph benjamin | Who shall be a bondman?
“He that stole the cup, he shall be my bondman: and go you away free.” One is kept, the rest are free. -/
theorem oneKept (n : Nat) (h : 1 ≤ n) : n - 1 + 1 = n := by omega

/-! Gen.44.24 Gen.44.25 Gen.44.26 Gen.44.27 Gen.44.28 Gen.44.29 Gen.44.30 Gen.44.31 | judah israel benjamin sheol | What does Juda fear for his father?
“His life dependeth upon the life of him … he will die.” One loss already, a second would bring down his grey hairs. -/
theorem secondLoss (lost : Nat) (h : lost = 1) : lost + 1 = 2 := by omega

/-! Gen.44.33 Gen.44.34 | judah benjamin | What does Juda offer?
“I thy servant will stay instead of the boy … and let the boy go up with his brethren.” One for one. -/
theorem insteadOfTheBoy (kept : List String) (h : kept = ["Juda"]) : kept.length = 1 ∧ ¬ "Benjamin" ∈ kept := by
  subst h; decide

/-! Gen.45.1 Gen.45.2 Gen.45.4 Gen.45.5 Gen.45.6 Gen.45.7 Gen.45.8 | joseph egypt | How long would the famine last?
“It is two years since the famine began … and five years more remain.” God sent him before them. -/
theorem famineSeven : 2 + 5 = 7 := by decide

/-! Gen.45.9 Gen.45.10 Gen.45.11 Gen.45.12 Gen.45.13 | joseph israel goshen egypt | Where will Jacob dwell?
“Thou shalt dwell in the land of Gessen … there are yet five years of famine remaining.” -/
theorem fiveRemaining : 7 - 2 = 5 := by decide

/-! Gen.45.14 Gen.45.15 Gen.45.16 Gen.45.17 Gen.45.18 Gen.45.19 Gen.45.20 | joseph benjamin pharaoh-h6547h egypt canaan | What did Pharao send?
Wagons for the little ones and wives: “all the riches of Egypt shall be yours.” -/
theorem wagons : "wagons" ≠ "camels" := by decide

/-! Gen.45.21 Gen.45.22 | joseph benjamin | What did Benjamin receive?
Two robes each, but to Benjamin “three hundred pieces of silver with five robes of the best.” -/
theorem benjaminMore : 2 < 5 ∧ 300 > 20 := by decide

/-! Gen.45.25 Gen.45.26 Gen.45.27 Gen.45.28 | israel joseph canaan | When did Jacob believe?
He did not believe them until he saw the wagons; “It is enough for me, if Joseph my son be yet living.” -/
theorem sawWagons (told saw believed : Bool) (h : believed = saw) (hs : saw = true) (_ht : told = true) : believed = true := by rw [h, hs]

/-! Gen.46.6 Gen.46.7 | israel egypt canaan | Who went down?
Jacob and all his seed, his sons and grandsons, daughters and granddaughters. -/
theorem allSeed : souls.length = 4 := by decide

/-! Gen.46.8 Gen.46.9 Gen.46.10 Gen.46.11 Gen.46.12 Gen.46.13 Gen.46.14 Gen.46.15 | leah reuben simeon levi judah issachar zebulun dinah | How many souls from Lia?
“All the souls of her sons and daughters, thirty-three,” counting Jacob himself. -/
theorem liaThirtyThree : souls.head? = some ("Lia", 33) := by decide

/-! Gen.46.16 Gen.46.17 Gen.46.18 Gen.46.19 Gen.46.20 Gen.46.21 Gen.46.22 Gen.46.23 Gen.46.24 Gen.46.25 | gad asher zilpah joseph benjamin bilhah dan-h1835h naphtali | How many from the others?
Zelpha sixteen, Rachel fourteen and Bala seven. -/
theorem othersThirtySeven : 16 + 14 + 7 = 37 := by decide

/-! Gen.46.26 | israel | How many came with Jacob?
“Sixty-six,” besides the wives: seventy, less Jacob, Joseph and Joseph’s two sons. -/
theorem sixtySix : (souls.map (·.2)).sum = 70 ∧ 70 - 4 = 66 := by decide

/-! Gen.46.28 Gen.46.29 Gen.46.30 Gen.46.31 Gen.46.32 Gen.46.33 Gen.46.34 | judah joseph goshen israel egypt | Why ask for Gessen?
“Every shepherd is an abomination to the Egyptians.” Called shepherds, they will be set apart in Gessen. -/
theorem apart (shepherds settled : Bool) (h : settled = shepherds) (hs : shepherds = true) : settled = true := by rw [h, hs]

/-! Gen.47.1 Gen.47.2 Gen.47.3 Gen.47.4 Gen.47.5 Gen.47.6 | joseph pharaoh-h6547h goshen | How many brothers did Joseph present?
“Five men, the last of his brethren, he presented before the king.” -/
theorem fivePresented : 5 < 11 := by decide

/-! Gen.47.7 Gen.47.8 Gen.47.9 Gen.47.10 | israel pharaoh-h6547h | How old was Jacob before Pharao?
“The days of my pilgrimage are a hundred and thirty years, few, and evil.” Isaac lived to a hundred eighty. -/
theorem fewDays : 130 < 180 := by decide

/-! Gen.47.11 Gen.47.12 Gen.47.13 Gen.47.14 Gen.47.15 Gen.47.16 Gen.47.17 Gen.47.18 Gen.47.19 Gen.47.20 | joseph egypt canaan rameses | What did Egypt give for food?
First money, then cattle, then land and their own bodies. Three payments in succession. -/
theorem threePayments : ["money", "cattle", "land"].length = 3 := by decide

/-! Gen.47.22 Gen.47.23 Gen.47.24 Gen.47.25 Gen.47.26 | joseph pharaoh-h6547h | What share went to Pharao?
“The fifth part you shall give to the king: the other four you shall have.” The priests’ land was not sold. -/
theorem aFifth (harvest : Nat) : harvest / 5 ≤ harvest := Nat.div_le_self harvest 5

/-! Gen.47.27 Gen.47.28 Gen.47.29 Gen.47.30 Gen.47.31 | israel joseph egypt | How long did Jacob live in Egypt?
“He lived in it seventeen years: and all the days of his life came to a hundred and forty-seven years.” -/
theorem seventeen : 130 + 17 = 147 := by decide

/-! Gen.48.1 Gen.48.2 Gen.48.3 Gen.48.6 Gen.48.7 | joseph manasseh ephraim israel bethel rachel bethlehem | Whose are Ephraim and Manasses?
“Ephraim and Manasses shall be reputed to me as Ruben and Simeon.” Two grandsons counted as sons. -/
theorem asRubenSimeon : ["Ephraim", "Manasses"].length = ["Ruben", "Simeon"].length := by decide

/-! Gen.48.8 Gen.48.9 Gen.48.11 Gen.48.12 Gen.48.13 Gen.48.14 Gen.48.15 Gen.48.16 | israel joseph ephraim manasseh abraham isaac | How did Jacob lay his hands?
Crossing his hands, the right on Ephraim the younger. “I did not think to see thee: moreover God hath shewed me thy seed.” -/
theorem crossed (right left : String) (h1 : right = "Ephraim") (h2 : left = "Manasses") : right ≠ left := by
  rw [h1, h2]; decide

/-! Gen.48.18 Gen.48.20 Gen.48.21 Gen.48.22 | joseph ephraim manasseh israel amorites | Who was set first?
“He set Ephraim before Manasses.” Joseph gets a portion above his brethren. -/
theorem ephraimFirst : ["Ephraim", "Manasses"].head? = some "Ephraim" := by decide

/-! Gen.49.1 Gen.49.2 | israel | How many sons are blessed?
“Gather yourselves together … hear, O ye sons of Jacob.” Twelve blessings. -/
theorem twelveBlessed : blessed.length = 12 ∧ blessed.Nodup := by decide

/-! Gen.49.5 Gen.49.6 Gen.49.7 | simeon levi | What is said of Simeon and Levi?
“I will divide them in Jacob, and will scatter them in Israel.” Two brothers in one sentence. -/
theorem simeonLevi : (blessed.take 3).drop 1 = ["Simeon", "Levi"] := by decide

/-! Gen.49.8 Gen.49.9 Gen.49.11 Gen.49.12 | judah | Who shall praise Juda?
“Juda, thee shall thy brethren praise … a lion’s whelp.” His eyes redder than wine and teeth whiter than milk. -/
theorem judaFourth : blessed.idxOf "Juda" = 3 := by decide

/-! Gen.49.14 Gen.49.15 Gen.49.16 | issachar dan-h1835h | Which sons follow Zabulon?
Issachar, “a strong ass,” and Dan who “shall judge his people.” -/
theorem afterZabulon : (blessed.drop 5).take 2 = ["Issachar", "Dan"] := by decide

/-! Gen.49.18 Gen.49.19 Gen.49.20 Gen.49.21 | gad asher naphtali | Which handmaids’ sons come after Dan?
Gad, Aser and Nephtali. “I will look for thy salvation, O Lord.” -/
theorem handmaidsSons : (blessed.drop 7).take 3 = ["Gad", "Aser", "Nephtali"] := by decide

/-! Gen.49.23 Gen.49.25 Gen.49.26 Gen.49.27 | joseph benjamin | Who are blessed last?
Joseph, whom “they envied, that held darts,” and Benjamin, “a ravenous wolf.” -/
theorem lastTwo : blessed.drop 10 = ["Joseph", "Benjamin"] := by decide

/-! Gen.49.28 Gen.49.29 Gen.49.30 Gen.49.31 Gen.49.32 | israel abraham sarah isaac rebekah leah machpelah ephron heth | Who lies in the double cave?
Abraham and Sara, Isaac and Rebecca, and Lia: Jacob is to be the sixth. -/
theorem doubleCave : ["Abraham", "Sara", "Isaac", "Rebecca", "Lia"].length + 1 = 6 := by decide

/-! Gen.50.1 Gen.50.2 Gen.50.3 Gen.50.4 Gen.50.6 | joseph israel egypt pharaoh-h6547h | How long was Jacob mourned?
Forty days of embalming; “Egypt mourned for him seventy days.” -/
theorem mourning : 40 < 70 := by decide

/-! Gen.50.8 Gen.50.9 Gen.50.12 Gen.50.13 | joseph israel machpelah mamre atad | How long was the mourning at Atad?
They spent full seven days at the threshingfloor of Atad and buried him in the double cave. -/
theorem sevenDays : 70 + 7 = 77 := by decide

/-! Gen.50.15 Gen.50.16 Gen.50.17 Gen.50.18 Gen.50.19 Gen.50.20 | joseph | Did Joseph take revenge?
“You thought evil against me: but God turned it into good.” What was meant for evil becomes good. -/
theorem turnedToGood (meant result : Bool) (h1 : meant = false) (h2 : result = true) : meant ≠ result := by rw [h1, h2]; decide

/-! Gen.50.22 Gen.50.25 | joseph ephraim manasseh machir egypt | How long did Joseph live?
“A hundred and ten years.” He made them swear to carry his bones out of Egypt. Thirty at Pharao’s court, eighty years more. -/
theorem josephTotal : 30 + 80 = 110 := by decide

end Bible.GenesisEgypt
