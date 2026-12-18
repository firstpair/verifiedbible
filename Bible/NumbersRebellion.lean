namespace Bible.NumbersRebellion

-- The tribes of the twelve spies in the order of Numbers 13:5–16.
def spies : List String :=
  ["Ruben", "Simeon", "Juda", "Issachar", "Ephraim", "Benjamin",
   "Zabulon", "Manasses", "Dan", "Aser", "Nephtali", "Gad"]

-- The tribes of the census of Numbers 1.
def tribes : List String :=
  ["Ruben", "Simeon", "Gad", "Juda", "Issachar", "Zabulon",
   "Ephraim", "Manasses", "Benjamin", "Dan", "Aser", "Nephtali"]

/-! Num.13.1 Num.13.2 Num.13.3 Num.13.4 Num.13.5 Num.13.6 Num.13.7 Num.13.8 Num.13.9 Num.13.10 Num.13.11 Num.13.12 Num.13.13 Num.13.14 Num.13.15 Num.13.16 Num.13.17 | moses joshua caleb shaphat-h8202g igal-h3008g palti-h6406g gaddiel gaddi ammiel-h5988g nahbi geuel | Is every tribe of the census represented among the spies?
Moses sends one principal man from each tribe. Joseph’s tribe sends Gaddi for Manasses, and Osee, renamed Josue, comes from Ephraim. No spy comes from Levi. The spies’ tribes are exactly the twelve tribes of the census, each once. -/
theorem everyTribe : spies.Perm tribes ∧ spies.contains "Levi" = false := by decide

/-! Num.13.18 Num.13.19 Num.13.20 Num.13.21 Num.13.22 | moses zin hamath | How many reports can the spies’ questions allow?
They are to see whether the people are strong or weak and few or many. They are to see whether the land is good or bad, its cities walled or open, the ground fat or barren, and woody or without trees. Six questions with two answers each allow sixty-four reports. -/
theorem questions : 2 ^ 6 = 64 := rfl

/-! Num.13.27 Num.13.29 Num.13.33 Num.13.34 | moses aaron kadesh anak | Is the evil report consistent?
The spies say the land “devoureth its inhabitants,” yet that the inhabitants are very strong and giants beside whom they were like locusts. A land that devours its inhabitants would leave them weak. The two claims cannot both stand. -/
theorem contradictoryReport (devours strong : Prop) (weakens : devours → ¬ strong) :
    ¬ (devours ∧ strong) :=
  fun ⟨d, s⟩ => weakens d s

/-! Num.14.2 Num.14.3 Num.14.4 Num.14.5 Num.14.7 Num.14.8 Num.14.9 Num.14.10 | moses aaron joshua caleb | What do Josue and Caleb rest their case on?
The people want to appoint a captain and return to Egypt. Josue and Caleb say the land is very good. “If the Lord be favourable, he will bring us into it.” If he is with them, the people of the land are no cause for fear. -/
theorem ifFavourable (favourable bring noFear : Prop) (promise : favourable → bring)
    (withUs : favourable → noFear) (f : favourable) : bring ∧ noFear :=
  ⟨promise f, withUs f⟩

/-! Num.14.11 Num.14.12 Num.14.13 Num.14.14 Num.14.15 Num.14.16 Num.14.17 Num.14.18 Num.14.19 | moses egypt | How does Moses argue against destroying the people?
If the Lord kills them, the Egyptians and the inhabitants of the land will say he could not bring them in. That saying would detract from the strength of the Lord, which Moses asks to be magnified. If magnifying it requires that no one can say this, it requires that the people not be killed. -/
theorem intercession (kill nationsSay magnified : Prop) (report : kill → nationsSay)
    (glory : magnified → ¬ nationsSay) : magnified → ¬ kill :=
  fun m k => glory m (report k)

/-! Num.14.22 Num.14.23 Num.14.24 Num.14.26 Num.14.28 Num.14.29 Num.14.30 Num.14.31 Num.14.32 Num.14.33 Num.14.35 | moses aaron caleb joshua | Who among the numbered will enter the land?
All who were numbered from twenty years old and murmured shall not enter, except Caleb and Josue. Their children wander forty years and will enter. Anyone numbered at twenty or more would be at least sixty when the forty years end. -/
theorem exceptTwo {Person : Type} (numbered enters : Person → Prop) (caleb joshua : Person)
    (rule : ∀ p, numbered p → p ≠ caleb → p ≠ joshua → ¬ enters p)
    (p : Person) (h : numbered p) (hc : p ≠ caleb) (hj : p ≠ joshua) : ¬ enters p :=
  rule p h hc hj

/-! Num.14.29 Num.14.33 |  | How old is a numbered man when the wandering ends?
Those numbered were twenty years old and upward. Forty years later every one of them is at least sixty. -/
theorem sixty (age : Nat) (h : 20 ≤ age) : 60 ≤ age + 40 := by omega

/-! Num.14.39 Num.14.40 Num.14.41 Num.14.42 Num.14.43 Num.14.44 Num.14.45 | moses amalek canaan hormah | Why did the people fail when they went up?
Moses says, “Go not up, for the Lord is not with you.” The ark and Moses did not leave the camp. If success requires the Lord with them, and the ark’s staying behind means he is not, they cannot succeed. -/
theorem withoutArk (lordWith arkWent succeed : Prop) (needs : succeed → lordWith)
    (presence : lordWith → arkWent) (stayed : ¬ arkWent) : ¬ succeed :=
  fun s => stayed (presence (needs s))

/-! Num.15.1 Num.15.3 Num.15.4 Num.15.6 Num.15.7 Num.15.8 Num.15.10 Num.15.12 Num.15.5 Num.15.9 | moses | How much oil goes with each animal?
A lamb takes a tenth of flour with a fourth of a hin of oil, a ram two tenths with a third, and an ox three tenths with a half. With twelve log to the hin, the oil is three, four and six log. Both flour and oil increase from lamb to ram to ox. -/
theorem oilByAnimal : [12 / 4, 12 / 3, 12 / 2] = [3, 4, 6] ∧ [1, 2, 3].map (· * 1) = [1, 2, 3] := by decide

/-! Num.15.13 Num.15.14 Num.15.15 Num.15.16 Num.15.17 Num.15.18 Num.15.21 Num.15.41 | moses egypt | Does the law differ for the stranger?
“There shall be all one law and judgment both for you and for them who are strangers.” If the rule does not depend on origin, a born Israelite and a stranger receive the same ruling. -/
theorem oneLaw {Person Rule : Type} (origin : Person → Bool) (ruling : Bool → Rule)
    (same : ruling true = ruling false) (a b : Person) : ruling (origin a) = ruling (origin b) := by
  cases origin a <;> cases origin b <;> simp [same]

-- The offering for an ignorant sin, for the whole people or for one soul.
def ignorance (communal : Bool) : String := if communal then "calf and buck goat" else "she goat"

/-! Num.15.23 Num.15.26 Num.15.27 Num.15.24 Num.15.25 | moses | What does an ignorant sin require?
If the whole people sins ignorantly, a calf and a buck goat are offered, and the strangers are forgiven with them. If one soul sins ignorantly, he offers a she goat of a year old. -/
theorem ignorantSin : ignorance true = "calf and buck goat" ∧ ignorance false = "she goat" := by decide

/-! Num.15.33 Num.15.34 Num.15.35 Num.15.36 Num.15.32 | moses aaron | Why was the gatherer held in prison?
They put him in prison, “not knowing what they should do with him.” When the Lord spoke, he was stoned without the camp. The sentence followed the word and did not come before it. -/
theorem heldForWord : ["prison", "word", "stoning"].idxOf "word" < ["prison", "word", "stoning"].idxOf "stoning" := by
  decide

/-! Num.15.37 Num.15.40 Num.15.38 Num.15.39 | moses | What are the fringes for?
Seeing them, the people remember the precepts. Remembering, they do them. Doing them, they are holy to their God. -/
theorem fringes (see remember obey holy : Prop) (s : see) (r : see → remember) (d : remember → obey)
    (h : obey → holy) : holy :=
  h (d (r s))

/-! Num.16.1 Num.16.2 Num.16.3 Num.16.4 Num.16.5 Num.16.6 Num.16.7 Num.16.8 Num.16.9 Num.16.10 Num.16.11 | korah dathan abiram on-h0203 moses aaron | What does Core claim and what does Moses answer?
Core says the whole multitude is holy, so Moses and Aaron should not lift themselves up. Moses answers that the Lord will make known whom he chooses, by the censers. The Levites already have their service and now seek the priesthood. If the choice of the Lord decides who is holy, being one of the multitude does not settle it. -/
theorem chosenNotClaimed {Person : Type} (holy chosen : Person → Prop)
    (rule : ∀ p, holy p ↔ chosen p) (p : Person) (notChosen : ¬ chosen p) : ¬ holy p :=
  fun h => notChosen ((rule p).1 h)

/-! Num.16.15 Num.16.16 Num.16.17 Num.16.18 Num.16.19 Num.16.20 | moses aaron korah | How many censers stand before the Lord?
Moses says he has not taken from them so much as an ass. Each of the two hundred and fifty takes a censer, and Aaron holds his own. That is two hundred and fifty-one censers. -/
theorem censers : 250 + 1 = 251 := rfl

/-! Num.16.22 Num.16.23 Num.16.24 Num.16.25 Num.16.27 Num.16.28 Num.16.31 Num.16.34 | moses aaron korah dathan abiram | Does the judgment fall on all for one man’s sin?
They plead, “For one man’s sin shall thy wrath rage against all?” The people are told to separate from the tents of Core, Dathan and Abiron. The earth opens under those tents. If the judgment falls only on those in the tents, whoever has separated is spared. -/
theorem separated {Person : Type} (inTents struck : Person → Prop)
    (only : ∀ p, struck p → inTents p) (p : Person) (away : ¬ inTents p) : ¬ struck p :=
  fun s => away (only p s)

/-! Num.16.35 Num.16.36 Num.16.37 Num.16.38 Num.16.39 Num.16.40 | eleazar aaron | What becomes of the censers?
Fire destroys the two hundred and fifty who offered the incense. Eleazar beats their brazen censers into plates fastened to the altar. They are a warning that no one not of Aaron’s seed should offer incense. One plate is made from each censer, so there are as many plates as censers. -/
theorem plates (n : Nat) : (List.replicate n 1).sum = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]; omega

/-! Num.16.41 Num.16.42 Num.16.43 Num.16.44 Num.16.45 Num.16.46 Num.16.47 Num.16.48 Num.16.49 Num.16.50 | moses aaron | How many died in the plague after Core?
The people murmur that Moses and Aaron have killed the people of the Lord. Aaron stands with incense “between the dead and the living,” and the plague ceases. The slain are fourteen thousand seven hundred, besides those who perished with Core. Counting the two hundred and fifty burnt with the incense, that is 14,950. -/
theorem plague : 14 * 1000 + 700 = 14700 ∧ 14700 + 250 = 14950 := by decide

-- Whether a rod blossomed, for the twelve princes’ rods and Aaron’s.
def rods : List (String × Bool) := (List.replicate 12 ("prince", false)) ++ [("Aaron", true)]

/-! Num.17.1 Num.17.2 Num.17.3 Num.17.4 Num.17.5 Num.17.6 Num.17.7 Num.17.8 Num.17.9 Num.17.10 Num.17.11 Num.17.12 | moses aaron levi | How many rods blossomed?
The princes give twelve rods, and Aaron’s rod for Levi lies with them. On the next day Aaron’s rod has budded, blossomed and borne almonds. Exactly one rod out of thirteen blossomed, and it was Aaron’s. -/
theorem oneRod :
    rods.length = 13 ∧ (rods.filter (·.2)).map (·.1) = ["Aaron"] := by decide

-- Who may approach: 2 for the priests, 1 for the Levites, 0 for a stranger.
def access (priest levite : Bool) : Nat := if priest then 2 else if levite then 1 else 0

/-! Num.18.1 Num.18.2 Num.18.3 Num.18.4 Num.18.5 Num.18.6 Num.18.22 Num.18.23 | aaron levi | Who may come near the vessels of the sanctuary?
The Levites watch the charge of the tabernacle but may not come near the vessels of the sanctuary or the altar. Aaron and his sons keep the priesthood. A stranger may not join himself with them. Only a priest reaches the vessels. -/
theorem vessels (priest levite : Bool) : access priest levite = 2 ↔ priest = true := by
  cases priest <;> cases levite <;> decide

-- Who may eat: most holy things are for males in the sanctuary; firstfruits for the clean of the house.
def mayEat (mostHoly male clean : Bool) : Bool := if mostHoly then male else clean

/-! Num.18.9 Num.18.10 Num.18.11 Num.18.13 Num.18.19 | aaron | Who in the priest’s house may eat?
The most holy things are eaten in the sanctuary by males only. The firstfruits are for his sons and daughters, and whoever is clean in his house may eat them. A clean daughter may eat firstfruits but not the most holy things. -/
theorem daughter : mayEat false false true = true ∧ mayEat true false true = false := by decide

/-! Num.18.16 Num.3.47 |  | How many obols is a firstborn’s redemption?
A firstborn is redeemed after one month for five sicles, and a sicle is twenty obols. The redemption is a hundred obols. -/
theorem redemption : 5 * 20 = 100 := rfl

/-! Num.18.20 Num.18.21 Num.18.25 Num.18.28 Num.18.30 Num.18.26 | aaron levi | What part of the harvest reaches the priest?
The Levites receive the tithes of Israel and have no other portion in the land. They give a tenth of their tithe to Aaron. Of every hundred measures, ten go to the Levites and one to the priest. -/
theorem tithes (n : Nat) (h : n % 100 = 0) : n / 10 / 10 = n / 100 := by omega

end Bible.NumbersRebellion
