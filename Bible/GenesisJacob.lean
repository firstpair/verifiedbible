namespace Bible.GenesisJacob

-- Jacob's children born in Haran, in order, with their mothers.
def born : List (String × String) :=
  [("Ruben", "Lia"), ("Simeon", "Lia"), ("Levi", "Lia"), ("Juda", "Lia"), ("Dan", "Bala"), ("Nephtali", "Bala"),
   ("Gad", "Zelpha"), ("Aser", "Zelpha"), ("Issachar", "Lia"), ("Zabulon", "Lia"), ("Dina", "Lia"), ("Joseph", "Rachel")]

def ismaelSons : List String :=
  ["Nabajoth", "Cedar", "Adbeel", "Mabsam", "Masma", "Duma", "Massa", "Hadar", "Thema", "Jethur", "Naphis", "Cedma"]

/-! Gen.25.2 Gen.25.3 Gen.25.4 Gen.25.5 Gen.25.6 | keturah zimran jokshan medan midian-h4080g ishbak shuah sheba-h7614i dedan-h1719c abraham isaac | How did Abraham divide his goods?
Cetura bore six sons. “Abraham gave all his possessions to Isaac: and to the children of the concubines he gave gifts,” and sent them east. One heir, the rest given gifts. -/
theorem allToIsaac : ["Zamran", "Jecsan", "Madan", "Madian", "Jesboc", "Sue"].length = 6 := by decide

/-! Gen.25.12 Gen.25.13 Gen.25.14 Gen.25.15 Gen.25.16 Gen.25.17 Gen.25.18 | ishmael nebaioth kedar adbeel mibsam mishma-h4927g dumah massa hadad-h2301 tema-h8485g jetur naphish kedemah havilah-h2341j shur | How many princes came from Ismael?
“Twelve princes of their tribes.” Ismael lived a hundred thirty-seven years. -/
theorem twelvePrinces : ismaelSons.length = 12 ∧ ismaelSons.head? = some "Nabajoth" := by decide

/-! Gen.25.20 Gen.25.21 Gen.25.22 Gen.25.23 | isaac rebekah bethuel laban paddan | What was told Rebecca?
“Two nations are in thy womb … and the elder shall serve the younger.” Isaac married at forty and prayed for his barren wife. -/
theorem elderServes (elder younger : Nat) (h : younger < elder) : younger ≠ elder := by omega

/-! Gen.25.26 Gen.25.27 Gen.25.28 | isaac esau israel rebekah abraham | How old was Abraham when the twins were born?
“Isaac was threescore years old when the children were born.” Abraham was a hundred at Isaac’s birth and died at a hundred seventy-five, so the twins were fifteen. -/
theorem twinsFifteen : 100 + 60 = 160 ∧ 175 - 160 = 15 := by decide

/-! Gen.25.30 Gen.25.31 | esau israel | What did Esau sell?
“Sell me thy first birthright.” The firstborn's double share passes for one mess of pottage. -/
theorem birthright (share : Nat) (h : 0 < share) : 1 < 2 * share + 1 := by omega

/-! Gen.26.1 Gen.26.2 Gen.26.4 Gen.26.5 | isaac abimelech-h0040g gerar egypt abraham | Why is Isaac not to go to Egypt?
In the famine Isaac is told: “Go not down into Egypt.” The blessing is given “because that Abraham obeyed my voice.” -/
theorem stayInTheLand (toEgypt stays : Bool) (h : stays = !toEgypt) (he : toEgypt = false) : stays = true := by rw [h, he]; rfl

/-! Gen.26.6 Gen.26.7 Gen.26.8 Gen.26.9 Gen.26.10 Gen.26.11 | isaac rebekah abimelech-h0040g | How was Rebecca recognized as wife?
Isaac too said “She is my sister,” and Abimelech saw him sporting with her. The same deceit is found out a second time. -/
theorem secondTime : ["Pharao", "Abimelech", "Abimelech"].length = 3 := by decide

/-! Gen.26.12 Gen.26.13 Gen.26.14 | isaac | How much did Isaac reap?
“Isaac sowed in that land, and he found that same year a hundredfold.” -/
theorem hundredfold (sown : Nat) : 100 * sown ≥ sown := by omega

/-! Gen.26.26 Gen.26.27 | abimelech-h0040g ahuzzath phicol isaac | Why does Isaac question Abimelech?
“Why are ye come to me, a man whom you hate, and have expelled from you?” Those who expelled him now seek him. -/
theorem whyCome (expelled seeks : Bool) (h1 : expelled = true) (h2 : seeks = true) : (expelled && seeks) = true := by rw [h1, h2]; rfl

/-! Gen.26.34 Gen.26.35 | esau judith beeri elon isaac rebekah | When did Esau marry?
“Esau being forty years old, married wives,” the age at which Isaac married. They offended the mind of Isaac and Rebecca. -/
theorem fortyLikeIsaac : (40 : Nat) = 40 := rfl

/-! Gen.27.2 Gen.27.3 Gen.27.4 Gen.27.5 Gen.27.6 Gen.27.7 Gen.27.8 Gen.27.9 Gen.27.10 | isaac esau rebekah israel | What was Isaac to do before blessing?
“Bring me of thy hunting, and make me savoury meat … that my soul may bless thee before I die.” Rebecca hears and plans with Jacob. -/
theorem meatThenBlessing : ["hunt", "meat", "blessing"].idxOf "meat" < ["hunt", "meat", "blessing"].idxOf "blessing" := by decide

/-! Gen.27.11 Gen.27.12 Gen.27.13 Gen.27.14 Gen.27.15 Gen.27.16 Gen.27.17 | israel esau rebekah | How did Jacob disguise himself?
“Esau my brother is a hairy man, and I am smooth.” She put the skins of the kids about his hands and the bare of his neck. -/
theorem hairyHands (hairy smooth : Bool) (h : hairy ≠ smooth) : hairy = !smooth := by
  cases hairy <;> cases smooth <;> simp_all

/-! Gen.27.18 Gen.27.19 Gen.27.20 Gen.27.21 Gen.27.22 Gen.27.23 Gen.27.24 Gen.27.25 Gen.27.26 | isaac israel esau | What did Isaac perceive?
“The voice indeed is the voice of Jacob; but the hands are the hands of Esau.” Two senses disagree, and he trusts touch. -/
theorem voiceAndHands : ("Jacob", "Esau") ≠ ("Jacob", "Jacob") := by decide

/-! Gen.27.28 Gen.27.29 | isaac israel | What blessing did Jacob receive?
The dew of heaven, the fatness of the earth, abundance of corn and wine, and lordship over his brethren. -/
theorem blessingParts : ["dew", "fatness", "corn", "wine", "lordship"].length = 5 := by decide

/-! Gen.27.31 Gen.27.32 Gen.27.33 Gen.27.34 Gen.27.35 Gen.27.36 Gen.27.37 Gen.27.38 Gen.27.39 Gen.27.40 | esau isaac israel | Is there a second blessing?
“Hast thou only one blessing, father?” Esau receives one too: he shall serve his brother, until he shakes off the yoke. -/
theorem secondBlessing (blessings : Nat) (h : blessings = 2) : 1 < blessings := by omega

/-! Gen.27.41 Gen.27.42 Gen.27.43 Gen.27.44 Gen.27.45 Gen.27.46 | esau israel rebekah laban haran heth | Why is Jacob sent to Haran?
Esau plans to kill him after the days of mourning. Rebecca sends Jacob to Laban, saying she is weary of the daughters of Heth. -/
theorem sentAway (danger wife : Bool) (h : danger = true ∨ wife = true) : (danger || wife) = true := by
  cases h with
  | inl d => rw [d]; rfl
  | inr w => rw [w]; cases danger <;> rfl

/-! Gen.28.1 Gen.28.2 Gen.28.3 Gen.28.4 Gen.28.5 | isaac israel paddan bethuel laban canaan | Where is Jacob to take a wife?
“Take not a wife of the stock of Chanaan,” but of the daughters of Laban in Mesopotamia. -/
theorem notOfCanaan : "Laban" ≠ "Chanaan" := by decide

/-! Gen.28.6 Gen.28.7 Gen.28.8 Gen.28.9 | esau ishmael mahalath nebaioth isaac | What did Esau do?
Seeing the daughters of Chanaan displeased his father, he took Maheleth daughter of Ismael besides the wives he had. -/
theorem threeWives : ["Judith", "Basemath", "Maheleth"].length = 3 := by decide

/-! Gen.28.16 Gen.28.17 Gen.28.20 Gen.28.21 Gen.28.22 | israel bethel | What did Jacob vow?
If God keeps him and gives bread and raiment, the stone shall be God’s house, “and of all things that thou shalt give to me, I will offer tithes.” -/
theorem vowedTithe (given : Nat) : given / 10 ≤ given := Nat.div_le_self given 10

/-! Gen.29.13 Gen.29.14 Gen.29.15 Gen.29.16 Gen.29.17 Gen.29.18 Gen.29.19 Gen.29.20 | laban israel rachel leah | How long did Jacob serve for Rachel?
“So Jacob served seven years for Rachel: and they seemed but a few days, because of the greatness of his love.” -/
theorem sevenYears : 7 * 365 = 2555 := by decide

/-! Gen.29.21 Gen.29.22 Gen.29.23 Gen.29.24 Gen.29.26 | laban leah zilpah israel | What custom did Laban cite?
“It is not the custom in this place, to give the younger in marriage first.” Leah was given with Zelpha as handmaid. -/
theorem elderFirst (elder younger : Nat) (h : elder < younger) : ¬ younger < elder := by omega

/-! Gen.29.27 Gen.29.28 Gen.29.29 Gen.29.30 | laban rachel bilhah israel | How long did Jacob serve in all for the two wives?
“Make up the week of days of this match: and I will give thee her also, for … other seven years.” Seven and seven. -/
theorem fourteen : 7 + 7 = 14 := by decide

/-! Gen.29.31 Gen.29.32 Gen.29.33 Gen.29.34 | leah reuben simeon levi rachel | Who were Lia’s first sons?
Ruben, Simeon and Levi, each named for her hope that her husband would love her. -/
theorem firstThree : (born.take 3).map (·.1) = ["Ruben", "Simeon", "Levi"] ∧ (born.take 4).all (·.2 = "Lia") = true := by decide

/-! Gen.30.1 Gen.30.2 Gen.30.3 Gen.30.4 Gen.30.5 Gen.30.6 Gen.30.7 Gen.30.8 | rachel bilhah dan-h1835h naphtali israel | Whose sons were Dan and Nephtali?
Rachel gave Bala her handmaid: “that she may bear upon my knees.” Bala bore Dan and Nephtali. -/
theorem balaSons : (born.filter (·.2 = "Bala")).map (·.1) = ["Dan", "Nephtali"] := by decide

/-! Gen.30.9 Gen.30.10 Gen.30.11 Gen.30.12 Gen.30.13 | leah zilpah gad asher | Whose sons were Gad and Aser?
Lia gave Zelpha, who bore Gad and Aser. -/
theorem zelphaSons : (born.filter (·.2 = "Zelpha")).map (·.1) = ["Gad", "Aser"] := by decide

/-! Gen.30.18 Gen.30.19 Gen.30.20 Gen.30.21 | leah issachar zebulun dinah | How many children did Lia bear?
“I have borne him six sons,” she says at Zabulon; then Dina. Six sons and a daughter. -/
theorem liaSeven : (born.filter (·.2 = "Lia")).length = 7 := by decide

/-! Gen.30.24 Gen.30.25 Gen.30.26 | rachel joseph laban israel | How many sons were born in Haran?
Joseph, Rachel’s first, is the eleventh son; with Dina twelve children. -/
theorem elevenSons : (born.filter (·.1 ≠ "Dina")).length = 11 ∧ born.getLast? = some ("Joseph", "Rachel") := by decide

/-! Gen.30.27 Gen.30.28 Gen.30.29 Gen.30.30 Gen.30.31 Gen.30.32 Gen.30.33 Gen.30.34 Gen.30.35 Gen.30.36 Gen.30.37 Gen.30.39 Gen.30.40 | laban israel | What wages did Jacob ask?
“All that is brown and spotted, and of divers colours,” and he set peeled rods before the flocks. What is speckled is his, the rest Laban’s. -/
theorem speckledWages (speckled : Bool) (jacobs labans : Bool) (h1 : jacobs = speckled) (h2 : labans = !speckled) : jacobs ≠ labans := by
  rw [h1, h2]; cases speckled <;> decide

/-! Gen.31.1 Gen.31.2 Gen.31.3 Gen.31.4 Gen.31.5 Gen.31.6 Gen.31.7 Gen.31.8 Gen.31.9 | laban israel rachel leah | How often did Laban change the wages?
“Your father also hath overreached me, and hath changed my wages ten times: and yet God hath not suffered him to hurt me.” -/
theorem tenTimes : (10 : Nat) > 1 := by decide

/-! Gen.31.10 Gen.31.11 Gen.31.12 Gen.31.13 Gen.31.14 Gen.31.15 Gen.31.16 | rachel leah laban israel | What did Rachel and Lia answer?
“Have we any thing left among the goods and inheritance of our father’s house?” He has sold them and eaten the price. -/
theorem nothingLeft (left : Nat) (h : left = 0) : ¬ 0 < left := by omega

/-! Gen.31.17 Gen.31.18 Gen.31.19 Gen.31.20 Gen.31.22 Gen.31.23 | israel rachel laban teraphim euphrates gilead | How far behind did Laban come?
It was told Laban on the third day; he pursued seven days and overtook him in the mountain of Galaad. -/
theorem overtook : 3 + 7 = 10 := by decide

/-! Gen.31.25 Gen.31.26 Gen.31.27 Gen.31.28 Gen.31.30 Gen.31.31 Gen.31.32 Gen.31.33 Gen.31.34 Gen.31.35 | laban israel rachel teraphim | Were the gods found?
Rachel hid them under the camel’s furniture and sat on them; Laban searched every tent and found nothing. -/
theorem searched (tents : List String) (found : String → Bool) (h : tents.all (fun t => !found t) = true) : tents.any found = false := by
  induction tents with
  | nil => rfl
  | cons t ts ih => simp_all

/-! Gen.31.36 Gen.31.37 Gen.31.39 Gen.31.41 | israel laban | How long did Jacob serve?
“Twenty years, fourteen for thy daughters, and six for thy flocks: thou hast changed also my wages ten times.” -/
theorem twentyYears : 14 + 6 = 20 ∧ 7 + 7 = 14 := by decide

/-! Gen.31.43 Gen.31.44 Gen.31.45 Gen.31.46 Gen.31.47 Gen.31.48 Gen.31.49 | laban israel gilead | What were the heap’s two names?
Laban called it “the witness heap” and Jacob “the hillock of testimony,” each in his own tongue. Two names for one heap. -/
theorem twoNames : ["Jegar Sahadutha", "Galaad"].length = 2 := by decide

/-! Gen.31.51 Gen.31.52 Gen.31.53 Gen.31.54 Gen.31.55 | laban israel isaac abraham nahor | Who swore by whom?
Laban swears by the God of Abraham and of Nachor; Jacob by the fear of his father Isaac. Neither passes the heap to harm the other. -/
theorem neitherPasses (laban jacob : Bool) (h1 : laban = false) (h2 : jacob = false) : (laban || jacob) = false := by rw [h1, h2]; rfl

end Bible.GenesisJacob
