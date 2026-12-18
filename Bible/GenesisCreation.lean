namespace Bible.GenesisCreation

-- The works of the six days, numbered by day.
def works : List (Nat × String) :=
  [(1, "light"), (2, "firmament"), (3, "dry land"), (3, "herbs and trees"), (4, "lights"),
   (5, "fishes and fowl"), (6, "beasts"), (6, "man")]

-- Each patriarch before the flood: age at his son's birth, years after, and the total given.
structure Life where
  name : String
  atSon : Nat
  after : Nat
  total : Nat
  deriving DecidableEq

def lives : List Life :=
  [⟨"Adam", 130, 800, 930⟩, ⟨"Seth", 105, 807, 912⟩, ⟨"Enos", 90, 815, 905⟩, ⟨"Cainan", 70, 840, 910⟩,
   ⟨"Malaleel", 65, 830, 895⟩, ⟨"Jared", 162, 800, 962⟩, ⟨"Henoch", 65, 300, 365⟩,
   ⟨"Mathusala", 187, 782, 969⟩, ⟨"Lamech", 182, 595, 777⟩]

/-! Gen.1.1 |  | What comes before the first day?
“In the beginning God created heaven, and earth.” The heaven and earth are made before any work is numbered. Every numbered work falls on a day from one to six. -/
theorem sixDays : works.all (fun w => 1 ≤ w.1 && w.1 ≤ 6) = true := by decide

/-! Gen.1.13 |  | Which day has two works?
“And the evening and the morning were the third day.” The dry land and the herbs are both made on the third day, as beasts and man are on the sixth. -/
theorem thirdDayTwice : (works.filter (·.1 = 3)).length = 2 ∧ (works.filter (·.1 = 6)).length = 2 := by decide

/-! Gen.1.14 Gen.1.15 Gen.1.16 Gen.1.17 Gen.1.18 Gen.1.19 |  | What are the lights for?
“Let them be for signs, and for seasons, and for days and years.” Two great lights and the stars rule day and night, made on the fourth day after the light of the first. -/
theorem lightsAfterLight : (works.find? (·.2 = "lights")).map (·.1) = some 4 ∧ (works.find? (·.2 = "light")).map (·.1) = some 1 := by
  decide

/-! Gen.1.24 Gen.1.25 |  | Are the beasts made before man?
“Let the earth bring forth the living creature in its kind.” Cattle and creeping things come first on the sixth day; man is the last work in the list. -/
theorem manLast : works.getLast? = some (6, "man") ∧ works.idxOf (6, "beasts") < works.idxOf (6, "man") := by decide

/-! Gen.1.30 |  | What is given for food?
“To all beasts of the earth … every green herb to feed upon.” Herbs are given to man and to the beasts; flesh is not yet given. -/
theorem greenHerb (forMan forBeasts : Bool) (h : forMan = true ∧ forBeasts = true) : (forMan && forBeasts) = true := by
  rw [h.1, h.2]; rfl

/-! Gen.2.8 Gen.2.9 | eden | What trees are in the garden?
“The tree of life also in the midst of paradise: and the tree of knowledge of good and evil.” Two trees are named among all the trees fair to behold. -/
theorem twoTrees : ["tree of life", "tree of knowledge"].length = 2 ∧ "tree of life" ≠ "tree of knowledge" := by decide

/-! Gen.2.15 Gen.2.16 | adam eden | What is man set in paradise to do?
“To dress it, and to keep it.” Of every tree he may eat, save one. Of n trees, n − 1 are allowed. -/
theorem saveOne (n : Nat) (h : 1 ≤ n) : (n - 1) + 1 = n := by omega

/-! Gen.2.19 Gen.2.20 | adam | Is a helper found among the beasts?
Adam names every beast and fowl, “but for Adam there was not found a helper like himself.” Naming them all leaves none like him. -/
theorem noHelper (beasts : List String) (like : String → Bool) (h : beasts.all (fun b => !like b) = true) :
    beasts.any like = false := by
  induction beasts with
  | nil => rfl
  | cons b bs ih => simp_all

/-! Gen.2.22 Gen.2.23 | adam eve | Why is she called woman?
“She shall be called woman, because she was taken out of man.” The name follows from the rib taken from him. -/
theorem boneOfMyBones : ("woman", "man") ≠ ("man", "woman") := by decide

/-! Gen.2.25 | adam eve | Were they ashamed?
“They were both naked … and were not ashamed.” Shame comes in only after eating. -/
theorem notAshamed (ate : Bool) (h : ate = false) : (ate && true) = false := by rw [h]; rfl

/-! Gen.3.1 Gen.3.2 Gen.3.3 Gen.3.4 Gen.3.5 Gen.3.6 | eve | How does the serpent change the command?
God forbade one tree; the serpent asks “Why hath God commanded you, that you should not eat of every tree?” Forbidding one is not forbidding all, when there is more than one tree. -/
theorem oneNotAll (n : Nat) (h : 2 ≤ n) : 1 ≠ n := by omega

/-! Gen.3.8 Gen.3.9 Gen.3.10 Gen.3.11 Gen.3.12 Gen.3.13 | adam eve | Who is blamed?
Adam says “the woman … gave me,” the woman says “the serpent deceived me.” Each answer passes the fault one step along a chain of three. -/
theorem chainOfBlame : [("Adam", "woman"), ("woman", "serpent")].map (·.2) = ["woman", "serpent"] := by decide

/-! Gen.3.15 Gen.3.16 Gen.3.17 Gen.3.18 | adam eve | How many are sentenced?
The serpent, the woman and Adam each receive a sentence, in the reverse order of their speaking. -/
theorem reversed : ["serpent", "woman", "Adam"] = ["Adam", "woman", "serpent"].reverse := by decide

/-! Gen.3.20 Gen.3.21 Gen.3.22 Gen.3.23 | adam eve eden | Why is she called Eve?
“Because she was the mother of all the living.” Then they are clothed with skins and sent out, lest they eat of the tree of life. -/
theorem sentOut (inside ateLife : Bool) (h : inside = false) : (inside && ateLife) = false := by rw [h]; rfl

/-! Gen.4.1 Gen.4.2 Gen.4.3 | adam eve cain abel | Who was born first?
Cain is born, then “again she brought forth his brother Abel.” Cain is the tiller, Abel the shepherd. -/
theorem firstborn : ["Cain", "Abel"].head? = some "Cain" := by decide

/-! Gen.4.6 Gen.4.7 Gen.4.8 Gen.4.9 Gen.4.10 | cain abel | Is Cain his brother’s keeper?
“Am I my brother’s keeper?” The voice of the blood cries from the earth. Denial does not undo the deed. -/
theorem voiceOfBlood (slew denies : Bool) (h : slew = true) : (slew || denies) = true := by rw [h]; rfl

/-! Gen.4.12 Gen.4.13 Gen.4.14 Gen.4.15 Gen.4.16 | cain nod eden | Why is Cain marked?
“Whosoever shall kill Cain, shall be punished sevenfold.” A sign is set so that none who find him kill him. -/
theorem sevenfold (n : Nat) (h : 0 < n) : n < 7 * n := by omega

/-! Gen.4.17 Gen.4.18 Gen.4.19 Gen.4.20 Gen.4.21 Gen.4.22 | cain enoch-h2585g irad mehujael methushael lamech-h3929g adah-h5711g zillah jabal jubal tubal-cain naamah-h5279g | How many generations from Adam to Lamech’s sons?
Cain, Henoch, Irad, Maviael, Mathusael, Lamech, then Jabel, Jubal and Tubalcain: tents, the harp, brass and iron. -/
theorem cainsLine : ["Adam", "Cain", "Henoch", "Irad", "Maviael", "Mathusael", "Lamech"].length = 7 := by decide

/-! Gen.4.23 Gen.4.24 | lamech-h3929g adah-h5711g zillah | How is Lamech avenged?
“Sevenfold vengeance shall be taken for Cain: but for Lamech seventy times sevenfold.” -/
theorem seventySeven : 7 * 70 = 490 ∧ 7 < 7 * 70 := by decide

/-! Gen.4.25 Gen.4.26 | adam eve seth abel cain enosh | Who is given in Abel’s place?
“God hath given me another seed for Abel, whom Cain slew.” Seth, then Enos, in whose days men began to call upon the name of the Lord. -/
theorem anotherSeed : ["Adam", "Seth", "Enos"].length = 3 := by decide

/-! Gen.5.1 Gen.5.3 Gen.5.4 Gen.5.5 | adam seth | How long did Adam live?
“All the time that Adam lived came to nine hundred and thirty years.” One hundred thirty years and eight hundred more. -/
theorem adamTotal : 130 + 800 = 930 := by decide

/-! Gen.5.6 Gen.5.7 Gen.5.8 Gen.5.9 Gen.5.10 Gen.5.11 Gen.5.12 Gen.5.13 Gen.5.14 Gen.5.15 Gen.5.16 Gen.5.17 Gen.5.18 Gen.5.19 Gen.5.20 | seth enosh kenan mahalalel jared | Do the years add up for each father?
For every patriarch, his years before his son and after him make the total the text gives. -/
theorem yearsAddUp : lives.all (fun l => l.atSon + l.after = l.total) = true := by decide

/-! Gen.5.21 Gen.5.22 Gen.5.23 Gen.5.25 Gen.5.26 Gen.5.27 | enoch methuselah | Who lived shortest and who longest?
Henoch walked with God three hundred sixty-five years; Mathusala lived nine hundred sixty-nine, the most of any. -/
theorem shortestLongest : lives.all (fun l => 365 ≤ l.total && l.total ≤ 969) = true := by decide

/-! Gen.5.28 Gen.5.29 Gen.5.30 Gen.5.31 Gen.5.32 | lamech noah shem ham japheth | When did Mathusala die?
Adding the fathers’ ages at their sons’ births gives Noe’s birth in the year 1056 from Adam; the flood came in his six hundredth year, 1656. Mathusala, born in 687, died at 969, in 1656: the year of the flood. -/
theorem methuselahFlood :
    (lives.map (·.atSon)).sum = 1056 ∧ 1056 + 600 = 1656 ∧ ((lives.take 7).map (·.atSon)).sum + 969 = 1656 := by decide

end Bible.GenesisCreation
