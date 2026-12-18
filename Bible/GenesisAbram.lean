namespace Bible.GenesisAbram

-- Abraham's bargaining for Sodom: the numbers he names in turn.
def pleas : List Nat := [50, 45, 40, 30, 20, 10]

-- The ten nations promised in Genesis 15.
def tenNations : List String :=
  ["Cineans", "Cenezites", "Cedmonites", "Hethites", "Pherezites", "Raphaim", "Amorrhites", "Chanaanites",
   "Gergesites", "Jebusites"]

/-! Gen.12.4 Gen.12.6 Gen.12.7 Gen.12.8 Gen.12.9 | abraham lot haran shechem moreh bethel ai negeb canaan | How old was Abram at the call?
“Abram was seventy-five years old when he went forth from Haran.” He passes through Sichem and builds altars at Sichem and between Bethel and Hai. Thare had begotten him at seventy and died at 205, so Abram left sixty years before his father died. -/
theorem leftHaran : 70 + 75 = 145 ∧ 205 - 145 = 60 := by decide

/-! Gen.12.12 Gen.12.13 Gen.12.14 Gen.12.15 Gen.12.16 Gen.12.17 Gen.12.18 Gen.12.19 Gen.12.20 | abraham sarah pharaoh-h6547g egypt | Why did Abram call Sarai his sister?
“They will kill me, and keep thee.” Pharao takes her and is struck with plagues; he restores her. Taken and then restored, she is returned to her husband. -/
theorem restored (taken returned : Bool) (h : taken = true → returned = true) (ht : taken = true) : returned = true := h ht

/-! Gen.13.1 Gen.13.2 Gen.13.3 Gen.13.4 | abraham lot bethel ai negeb egypt | Where did Abram return?
“Unto the place where before he had pitched his tent, between Bethel and Hai.” He comes back to the altar he had made at first. -/
theorem samePlace : ("Bethel", "Hai") = ("Bethel", "Hai") := rfl

/-! Gen.13.6 Gen.13.7 Gen.13.8 Gen.13.9 | abraham lot | How was the strife ended?
“If thou wilt go to the left hand, I will take the right.” Of two directions, each takes the one the other does not. -/
theorem leftOrRight (lotLeft : Bool) : lotLeft ≠ !lotLeft := by cases lotLeft <;> decide

/-! Gen.13.13 Gen.13.14 Gen.13.15 Gen.13.16 Gen.13.18 | abraham lot sodom mamre hebron | How large is the promise?
“I will make thy seed as the dust of the earth: if any man be able to number the dust … he shall be able to number thy seed.” A seed that outnumbers any count cannot be bounded by a number. -/
theorem asTheDust (seed : Nat → Nat) (h : ∀ n, n < seed n) (n : Nat) : seed n ≠ n := by
  have := h n; omega

/-! Gen.14.1 Gen.14.2 | amraphel arioch-h0746a chedorlaomer tidal bera birsha shinab shemeber sodom gomorrah admah zeboiim zoar | How many kings fought?
Four kings against five: Amraphel, Arioch, Chodorlahomor and Thadal against the kings of Sodom, Gomorrha, Adama, Seboim and Segor. -/
theorem fourAgainstFive : 4 + 5 = 9 ∧ 4 < 5 := by decide

/-! Gen.14.4 Gen.14.5 Gen.14.6 | chedorlaomer rephaim zuzim emim | When did the revolt and the war come?
“They had served Chodorlahomor twelve years, and in the thirteenth year they revolted.” In the fourteenth he came. -/
theorem fourteenth : 12 + 1 = 13 ∧ 13 + 1 = 14 := by decide

/-! Gen.14.9 Gen.14.10 Gen.14.11 Gen.14.12 Gen.14.13 | lot sodom abraham mamre hebrews | Did the larger side win?
Four kings against five, and the five fled; the kings of Sodom and Gomorrha fell into the slime pits, and Lot was taken. Number alone does not decide the battle. -/
theorem fewerWon (four five : Nat) (h4 : four = 4) (h5 : five = 5) : four < five := by omega

/-! Gen.14.14 Gen.14.15 Gen.14.16 | abraham lot dan hobah damascus | How many went with Abram?
“He numbered of the servants born in his house, three hundred and eighteen well appointed.” With so few he rescued Lot. -/
theorem threeHundredEighteen : 300 + 18 = 318 := by decide

/-! Gen.14.17 Gen.14.18 Gen.14.19 Gen.14.20 | melchizedek abraham | What did Abram give Melchisedech?
“He gave him the tithes of all.” A tithe is a tenth of everything. -/
theorem tithe (all : Nat) : all / 10 * 10 ≤ all := Nat.div_mul_le_self all 10

/-! Gen.14.21 Gen.14.22 Gen.14.24 | abraham sodom aner eshcol mamre | What did Abram keep?
Nothing “from the woof thread unto the shoe latchet,” except what the young men ate and the shares of Aner, Escol and Mambre. -/
theorem keptNothing (spoil eaten shares : Nat) (h : eaten + shares ≤ spoil) : spoil - (eaten + shares) + (eaten + shares) = spoil := by
  omega

/-! Gen.15.1 Gen.15.3 Gen.15.4 Gen.15.5 | abraham eliezer-h0461g damascus | Who will be the heir?
“This shall not be thy heir: but he that shall come out of thy bowels.” Not the steward, but a son; and his seed as the stars. -/
theorem notTheSteward : "Eliezer" ≠ "son of Abram" := by decide

/-! Gen.15.7 Gen.15.8 Gen.15.9 Gen.15.10 Gen.15.11 | abraham ur chaldea | What did Abram divide?
A cow, a she goat and a ram of three years, a turtle and a pigeon: the three beasts are divided, the birds are not. -/
theorem divided : ["cow", "she goat", "ram"].length = 3 ∧ ["turtle", "pigeon"].length = 2 := by decide

/-! Gen.15.12 Gen.15.13 Gen.15.14 Gen.15.15 Gen.15.16 | abraham egypt | How long is the bondage?
“They shall … afflict them four hundred years … in the fourth generation they shall return.” Four generations of a hundred years make the four hundred. -/
theorem fourGenerations : 4 * 100 = 400 := by decide

/-! Gen.15.17 Gen.15.19 Gen.15.20 Gen.15.21 | abraham kenite kenizzites kadmonites heth perizzites rephaim amorites girgashite jebusites | How many nations are given?
A smoking furnace and a lamp pass between the pieces. Ten nations are named, from the Cineans to the Jebusites. -/
theorem tenGiven : tenNations.length = 10 := by decide

/-! Gen.16.1 Gen.16.2 Gen.16.4 Gen.16.6 | sarah hagar abraham egypt | Why did Agar flee?
Sarai gave Agar to Abram after ten years in Chanaan; Agar despised her mistress, and Sarai afflicted her. -/
theorem tenYears : 75 + 10 = 85 := by decide

/-! Gen.16.15 Gen.16.16 | hagar ishmael abraham | How old was Abram when Ismael was born?
“Abram was four score and six years old when Agar brought him forth Ismael,” one year after she was given at eighty-five. -/
theorem ishmaelBorn : 85 + 1 = 86 := by decide

/-! Gen.17.1 Gen.17.2 Gen.17.3 Gen.17.4 Gen.17.5 Gen.17.6 | abraham | Why is his name changed?
At ninety-nine: “Neither shall thy name be called any more Abram: but thou shalt be called Abraham: because I have made thee a father of many nations.” Thirteen years after Ismael’s birth. -/
theorem thirteenYears : 99 - 86 = 13 := by decide

/-! Gen.17.8 Gen.17.9 Gen.17.11 Gen.17.12 Gen.17.13 | abraham canaan | When is the child circumcised?
“An infant of eight days old shall be circumcised among you,” both the born in the house and the bought. Eight days is one more than a week. -/
theorem eighthDay : 7 + 1 = 8 := by decide

/-! Gen.17.16 Gen.17.18 Gen.17.19 Gen.17.20 Gen.17.21 | sarah ishmael isaac abraham | With whom is the covenant kept?
Ismael is blessed with twelve princes, but “my covenant I will establish with Isaac.” Isaac comes the next year, when Abraham is one hundred. -/
theorem nextYear : 99 + 1 = 100 ∧ ["Isaac"] ≠ ["Ismael"] := by decide

/-! Gen.17.22 Gen.17.23 Gen.17.24 Gen.17.25 Gen.17.26 Gen.17.27 | abraham ishmael | How old were they at their circumcision?
“Abraham was ninety and nine years old … And Ismael his son was full thirteen years old.” The same day, eighty-six years apart in age. -/
theorem sameDay : 99 - 13 = 86 := by decide

/-! Gen.18.6 | abraham sarah | How much flour did Sara knead?
“Temper together three measures of flour.” Three measures for three guests: one each. -/
theorem threeMeasures : 3 / 3 = 1 := by decide

/-! Gen.18.9 Gen.18.10 Gen.18.11 Gen.18.12 Gen.18.13 Gen.18.15 | sarah abraham | Why did Sara laugh?
“After I am grown old … shall I give myself to pleasure, my lord also being old?” Abraham was ninety-nine and Sara ten years younger. -/
theorem saraAge : 99 - 10 = 89 := by decide

/-! Gen.18.16 Gen.18.17 Gen.18.20 Gen.18.21 Gen.18.22 Gen.18.23 Gen.18.24 Gen.18.25 Gen.18.26 | abraham sodom gomorrah | Will the just perish with the wicked?
“Wilt thou destroy the just with the wicked? … far be it from thee.” Fifty just would spare the place. -/
theorem spareForFifty : pleas.head? = some 50 := by decide

/-! Gen.18.28 Gen.18.29 Gen.18.30 Gen.18.31 Gen.18.32 Gen.18.33 | abraham sodom | How far did Abraham bargain?
Fifty, forty-five, forty, thirty, twenty, ten: each plea is lower than the last. -/
theorem descending : pleas = [50, 45, 40, 30, 20, 10] ∧ pleas.getLast? = some 10 ∧ pleas.length = 6 := by decide

/-! Gen.19.1 Gen.19.2 Gen.19.3 Gen.19.4 Gen.19.5 Gen.19.6 Gen.19.7 Gen.19.8 Gen.19.9 Gen.19.10 Gen.19.11 | lot sodom | How many angels came to Sodom?
“The two angels came to Sodom in the evening.” Three came to Abraham; two went on. Lot shut the door, and the men of the city were struck blind. -/
theorem twoAngels : 3 - 1 = 2 := by decide

/-! Gen.19.12 Gen.19.13 Gen.19.14 Gen.19.15 Gen.19.16 Gen.19.17 Gen.19.18 Gen.19.19 | lot sodom a-wife-of-lot daughter1-of-lot daughter2-of-lot | How many were brought out?
Lot, his wife and two daughters: four went out; his sons-in-law thought he jested. -/
theorem fourOut : ["Lot", "wife", "elder daughter", "younger daughter"].length = 4 := by decide

/-! Gen.19.21 Gen.19.23 Gen.19.24 Gen.19.25 Gen.19.26 | lot zoar sodom gomorrah a-wife-of-lot | Who reached Segor?
Four went out, and the wife looked back and became a statue of salt: three remained. -/
theorem threeRemained : 4 - 1 = 3 := by decide

/-! Gen.19.27 Gen.19.28 Gen.19.29 | abraham sodom gomorrah lot | What did Abraham see?
“The ashes rose up from the earth as the smoke of a furnace.” God remembered Abraham and delivered Lot. -/
theorem remembered (forAbraham : Bool) (h : forAbraham = true) : (forAbraham || false) = true := by rw [h]; rfl

/-! Gen.19.30 Gen.19.31 Gen.19.32 Gen.19.34 Gen.19.35 Gen.19.36 Gen.19.37 Gen.19.38 | lot daughter1-of-lot daughter2-of-lot moab ben-ammi ammon zoar | Which peoples came from Lot?
The elder bore Moab, father of the Moabites; the younger Ammon, father of the Ammonites. Two daughters, two peoples. -/
theorem twoPeoples : [("elder", "Moab"), ("younger", "Ammon")].length = 2 := by decide

end Bible.GenesisAbram
