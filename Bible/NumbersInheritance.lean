namespace Bible.NumbersInheritance

/-! Num.19.1 Num.19.6 Num.19.7 Num.19.8 Num.19.10 | moses aaron eleazar | Who is unclean through the red cow?
The priest who casts cedar, hyssop and scarlet into the flame washes and is unclean until evening. So is the one who burns her, and so is the one who gathers her ashes. All three who handle the cow become unclean until the evening, though the ashes purify others. -/
theorem threeUnclean :
    (["priest", "burner", "gatherer"].map (fun _ => "until evening")).all (· == "until evening") = true ∧
      ["priest", "burner", "gatherer"].length = 3 := by
  decide

/-! Num.19.11 Num.19.18 Num.19.19 |  | On which days is the unclean sprinkled?
Whoever touches a corpse is unclean seven days. A clean man sprinkles him with hyssop on the third and the seventh day. Both sprinklings fall within the seven days, and the second is the last. -/
theorem sprinklings : [3, 7].all (· ≤ 7) = true ∧ [3, 7].getLast? = some 7 := by decide

/-! Num.20.14 Num.20.15 Num.20.16 Num.20.20 Num.20.17 Num.20.21 | moses edom egypt kadesh | What does Israel do when Edom refuses?
Moses reminds the king of Edom of the affliction in Egypt and asks to pass through. Edom answers, “Thou shalt not pass,” and comes out with a multitude. Israel turns away. If passage needs Edom’s consent and Edom refuses, Israel must go around. -/
theorem goAround (consent pass around : Prop) (needs : pass → consent) (refused : ¬ consent)
    (either : pass ∨ around) : around :=
  either.resolve_left (fun p => refused (needs p))

/-! Num.20.22 Num.20.23 Num.20.25 Num.20.26 Num.20.27 Num.20.28 Num.20.29 Num.20.24 | moses aaron eleazar hor-mount | Who wears the high priest’s vesture after mount Hor?
On mount Hor Moses strips Aaron of his vestments and vests Eleazar with them. Aaron dies on the top of the mountain. There is one set of vestments, so after Hor it is Eleazar, and not Aaron, who wears it. -/
theorem vesture : (["Aaron", "Eleazar"].getLast?, ["Aaron", "Eleazar"].length) = (some "Eleazar", 2) := by
  decide

/-! Num.21.3 Num.21.2 | hormah | Was the vow of Horma kept?
The Lord delivers the Chanaanite, and Israel destroys their cities and calls the place Horma. The vow bound them once the deliverance came. Destroying the cities after the deliverance keeps the vow. -/
theorem vowKept (delivered destroyed kept : Prop) (vow : delivered → destroyed) (meaning : destroyed → kept)
    (d : delivered) : kept :=
  meaning (vow d)

/-! Num.21.6 Num.21.7 Num.21.9 | moses | How does the plague of serpents end?
Fiery serpents bite the people. They confess, “We have sinned,” and ask Moses to pray. Moses makes a brazen serpent, and those who look on it are healed. The healing follows the confession, the prayer and the looking. -/
theorem serpents (confess pray look healed : Prop) (c : confess) (asks : confess → pray)
    (sign : pray → look → healed) (l : look) : healed :=
  sign (asks c) l

-- Stations of Numbers 21:10–20 in order.
def stations : List String := ["Oboth", "Jeabarim", "Mathana", "Nahaliel", "Bamoth", "Phasga"]

/-! Num.21.10 Num.21.11 Num.21.19 Num.21.20 | moab | Where does Nahaliel lie on the way?
They camp in Oboth and then in Jeabarim, facing Moab. They go from Mathana to Nahaliel, from Nahaliel to Bamoth, and on to the top of Phasga. Nahaliel comes between Mathana and Bamoth. -/
theorem nahaliel :
    stations.idxOf "Mathana" < stations.idxOf "Nahaliel" ∧
      stations.idxOf "Nahaliel" < stations.idxOf "Bamoth" := by
  decide

/-! Num.21.25 Num.21.27 Num.21.29 Num.21.30 Num.21.31 Num.21.32 Num.21.26 | sihon moab heshbon | Whose was Hesebon when Israel took it?
Sehon took Hesebon from the king of Moab, and Israel took it from Sehon. The proverb mourns, “Woe to thee Moab.” Moab lost the city before Israel came, so Israel took it from the Amorrhite and not from Moab. -/
theorem heshbon (owner : Nat → String) (before : owner 0 = "Moab") (sehon : owner 1 = "Sehon")
    (israel : owner 2 = "Israel") : owner 1 ≠ "Moab" ∧ owner 2 ≠ owner 0 := by
  rw [sehon, israel, before]; decide

/-! Num.21.33 Num.21.34 Num.21.35 | moses og bashan | Why need Moses not fear Og?
The Lord says, “Fear him not, for I have delivered him … into thy hand.” If the outcome is already given, fear of the battle has no ground. -/
theorem og (delivered victory : Prop) (promise : delivered → victory) (d : delivered) : victory :=
  promise d

/-! Num.22.2 Num.22.3 Num.22.4 Num.22.7 Num.22.8 Num.22.9 Num.22.10 Num.22.11 | balak balaam moab midian | What does Balac fear?
Balac sees what Israel did to the Amorrhite and says the people will eat up everything “as the ox is wont to eat the grass.” He sends the price of divination to Balaam to curse them. If Israel conquered the Amorrhite, who had defeated Moab, then Moab is weaker than Israel. -/
theorem balakFears (strength : String → Nat) (h₁ : strength "Moab" < strength "Amorrhite")
    (h₂ : strength "Amorrhite" < strength "Israel") : strength "Moab" < strength "Israel" := by
  omega

/-! Num.22.13 Num.22.14 Num.22.15 Num.22.16 Num.22.17 Num.22.18 Num.22.19 Num.22.34 Num.22.35 Num.22.37 Num.22.38 Num.22.39 | balaam balak | Can a reward change Balaam’s word?
Balac sends more and nobler princes and promises any honour. Balaam answers that even a house full of silver and gold cannot change the word of the Lord. If what he says is fixed whatever the reward, any two rewards yield the same word. -/
theorem fixedWord {Reward Word : Type} (say : Reward → Word) (word : Word) (fixed : ∀ r, say r = word)
    (r₁ r₂ : Reward) : say r₁ = say r₂ := by
  rw [fixed r₁, fixed r₂]

-- Ways left to turn aside at each place the angel stood.
def ways : List Nat := [2, 1, 0]

/-! Num.22.22 Num.22.23 Num.22.24 Num.22.25 Num.22.26 Num.22.27 Num.22.28 Num.22.29 Num.22.30 Num.22.31 | balaam | Why does the ass fall at the third place?
First the ass can turn into the field. Then, between the walls of the vineyards, she can only press against the wall. At the third place there is no way to turn to the right or to the left, so she falls under him. The ways left shrink at each place, and none is left the third time. -/
theorem threeStrikes : ways.length = 3 ∧ ways.getLast? = some 0 ∧ ways = [2, 1, 0] := by decide

/-! Num.22.40 Num.22.41 Num.23.1 Num.23.2 Num.23.3 Num.23.4 Num.23.5 Num.23.6 Num.23.14 Num.23.15 Num.23.16 Num.23.17 Num.23.29 Num.23.30 | balaam balak | How many animals are laid on the altars?
At each of three places Balaam has seven altars built, with a calf and a ram on every altar. Each place takes fourteen animals, and the three together take forty-two. -/
theorem altars : 7 * (1 + 1) = 14 ∧ 3 * 14 = 42 := by decide

/-! Num.23.7 Num.23.9 Num.23.11 Num.23.12 | balaam balak | Why does Balaam bless instead of cursing?
Balac brought him from Aram to curse, and Balaam blesses: “This people shall dwell alone.” He answers that he can speak only what the Lord commands. If speech must follow the command, and the command is to bless, he blesses. -/
theorem blesses (commanded spoken : String) (follows : spoken = commanded) (h : commanded = "bless") :
    spoken = "bless" := by
  rw [follows, h]

/-! Num.23.18 Num.23.19 Num.23.20 Num.23.21 Num.23.23 | balaam balak israel | Will God do what he has said?
“God is not a man, that he should lie, nor as the son of man, that he should be changed.” What he has said he will do, and the blessing cannot be hindered. If everything said is done, the blessing that is said is done. -/
theorem notAMan {Word : Type} (said done : Word → Prop) (truthful : ∀ w, said w → done w)
    (blessing : Word) (h : said blessing) : done blessing :=
  truthful blessing h

/-! Num.23.25 Num.23.26 Num.23.27 Num.23.28 Num.22.41 Num.23.13 Num.23.14 | balak balaam peor | How many places does Balac try?
After the high places of Baal and the top of Phasga, Balac says, “Neither curse, nor bless him.” Then he brings Balaam to the top of Phogor. That is three places, all different. -/
theorem threePlaces : ["Baal", "Phasga", "Phogor"].Nodup ∧ ["Baal", "Phasga", "Phogor"].length = 3 := by decide

/-! Num.24.1 Num.24.3 Num.24.4 Num.24.8 Num.24.15 Num.24.16 | balaam | Why does Balaam no longer seek divination?
Seeing that it pleased the Lord that he should bless Israel, he does not go to seek divination as before. If blessing is already settled, divination has nothing left to settle. -/
theorem noDivination (settled seek : Prop) (purpose : seek → ¬ settled) (s : settled) : ¬ seek :=
  fun k => purpose k s

/-! Num.24.17 Num.24.18 Num.24.19 Num.24.20 Num.24.22 | balaam israel amalek | Is the star near?
“I shall see him, but not now: I shall behold him, but not near.” If the rising of the star lies after the present, it is not now. -/
theorem notNow (now rising : Nat) (later : now < rising) : rising ≠ now := by omega

/-! Num.24.10 Num.24.11 Num.24.12 Num.24.13 Num.24.14 Num.24.25 | balaam balak | How many times did Balaam bless?
Balac strikes his hands together: “Thou hast blessed them three times.” Three times he was called to curse, and three times he blessed. No curse was spoken. -/
theorem threeBlessings : (List.replicate 3 "bless").count "curse" = 0 ∧ (List.replicate 3 "bless").length = 3 := by
  decide

/-! Num.25.3 Num.25.4 Num.25.7 Num.25.10 Num.25.11 Num.25.12 Num.25.13 Num.25.15 Num.25.16 Num.25.17 Num.25.18 | phinehas eleazar aaron cozbi zur-h6698h midian peor | To whom is the covenant of peace given?
Phinees, son of Eleazar, son of Aaron, turns away the wrath. The covenant of the priesthood is given “to him and his seed” for ever. Whoever descends from him is within the covenant. -/
theorem covenantOfPeace {Person : Type} (seed : Person → Prop) (covenant : Person → Prop)
    (given : ∀ p, seed p → covenant p) (p : Person) (h : seed p) : covenant p :=
  given p h

-- The order of heirs in Numbers 27:8–11.
def heirs : List String := ["son", "daughter", "brothers", "father's brothers", "next of kin"]

-- The first heir present.
def heir (present : String → Bool) : Option String := heirs.find? present

/-! Num.27.1 Num.27.2 Num.27.5 Num.27.7 Num.27.10 Num.27.8 Num.27.9 Num.27.11 | zelophehad moses eleazar | Who inherits from a man with daughters and no son?
The daughters of Salphaad stand before Moses and Eleazar. The law gives the inheritance to the son, then the daughter, then brothers, father’s brothers and the next of kin. Where there is no son but there are daughters, the daughters inherit. -/
theorem daughtersInherit : heir (fun h => h == "daughter" || h == "brothers") = some "daughter" := by decide

/-! Num.27.15 Num.27.16 Num.27.17 Num.27.19 Num.27.22 Num.27.23 | moses joshua eleazar | Why does Moses ask for a successor?
He asks for a man to go out and in before them, “lest the people of the Lord be as sheep without a shepherd.” Josue is set before Eleazar, and Moses lays hands on him. A people is scattered only when it has no one to lead it, so once Josue leads them they are not scattered. -/
theorem shepherd (led scattered : Prop) (joshua : led) (only : scattered → ¬ led) : ¬ scattered :=
  fun s => only s joshua

-- Whether a vow stands, by whether it was heard and whether it was annulled on that day.
def stands (heard annulledThatDay : Bool) : Bool := !(heard && annulledThatDay)

/-! Num.30.1 Num.30.5 Num.30.6 Num.30.8 Num.30.11 Num.30.12 Num.30.13 Num.30.16 | moses | When does a woman’s vow stand?
If her father or husband hears and holds his peace, she is bound. If he gainsays it as soon as he hears, the vow is void and the Lord is merciful to her. If he gainsays it later, he bears her iniquity. The vow is void only if he annuls it on the day he hears. -/
theorem vowStands (heard annulled : Bool) : stands heard annulled = false ↔ heard = true ∧ annulled = true := by
  cases heard <;> cases annulled <;> decide

/-! Num.32.2 Num.32.3 Num.32.4 Num.32.6 Num.32.7 Num.32.8 Num.32.10 Num.32.11 Num.32.12 Num.32.13 Num.32.14 Num.32.15 Num.32.16 Num.32.17 Num.32.18 Num.32.20 Num.32.23 Num.32.24 Num.32.25 Num.32.26 Num.32.27 Num.32.28 Num.32.31 | moses eleazar joshua reuben gad caleb | On what condition do Gad and Ruben receive Galaad?
They ask for the fertile land east of the Jordan. Moses compares them to their fathers who discouraged the people. They promise to go armed before Israel until all possess their inheritance. The land is theirs if they fulfil the promise, and if not, “your sin shall overtake you.” -/
theorem condition (fight receive sinOvertakes : Prop) (grant : fight → receive)
    (warning : ¬ fight → sinOvertakes) : receive ∨ sinOvertakes := by
  by_cases f : fight
  · exact .inl (grant f)
  · exact .inr (warning f)

-- The cities built by Gad and by Ruben in Numbers 32:34–38.
def gadCities : List String := ["Dibon", "Ataroth", "Aroer", "Etroth", "Sophan", "Jazer", "Jegbaa", "Bethnemra", "Betharan"]
def rubenCities : List String := ["Hesebon", "Eleale", "Cariathaim", "Nabo", "Baalmeon", "Sabama"]

/-! Num.32.33 Num.32.34 Num.32.35 Num.32.36 Num.32.37 Num.32.38 Num.32.39 Num.32.40 Num.32.41 Num.32.42 | moses gad reuben machir jair | How many cities do Gad and Ruben build?
Gad builds nine cities, from Dibon to Betharan. Ruben builds six, from Hesebon to Sabama, changing their names. No city is built by both. Machir takes Galaad, Jair the villages of Jair, and Nobe takes Canath. -/
theorem cities :
    gadCities.length = 9 ∧ rubenCities.length = 6 ∧ gadCities.all (fun c => !rubenCities.contains c) = true := by
  decide

/-! Num.33.52 Num.33.53 Num.33.54 |  | Does the lot override the size of a tribe?
The land is divided by lot, and to the more a larger part, to the fewer a lesser. If a share grows with the size of a family, a larger family never receives less. -/
theorem byNumber (share : Nat → Nat) (mono : ∀ a b, a ≤ b → share a ≤ share b) (few many : Nat)
    (h : few ≤ many) : share few ≤ share many :=
  mono few many h

/-! Num.34.1 Num.34.2 Num.34.4 Num.34.8 Num.34.9 Num.34.10 Num.34.13 Num.34.14 Num.34.15 | moses canaan | How many tribes receive land west of the Jordan?
The borders run from the Scorpion and Cadesbarne in the south to Emath and the village of Enan in the north. Ruben, Gad and half of Manasses have their land beyond the Jordan. Counted in half tribes, twenty-four less five leaves nineteen: nine tribes and a half. -/
theorem nineAndHalf : 24 - (2 + 2 + 1) = 19 ∧ 19 = 2 * 9 + 1 := by decide

-- The tribes of the princes who divide the land in Numbers 34:19–28.
def dividers : List String :=
  ["Juda", "Simeon", "Benjamin", "Dan", "Manasses", "Ephraim", "Zabulon", "Issachar", "Aser", "Nephtali"]

/-! Num.34.16 Num.34.17 Num.34.18 Num.34.19 Num.34.20 Num.34.21 Num.34.22 Num.34.23 Num.34.24 Num.34.25 Num.34.26 Num.34.27 Num.34.28 Num.34.29 | eleazar joshua caleb | Which tribes send princes to divide the land?
Eleazar and Josue divide the land with one prince of every tribe. The ten princes come from every tribe except Ruben and Gad, who have their land beyond the Jordan. Levi receives none. -/
theorem dividersTribes :
    dividers.length = 10 ∧ dividers.Nodup ∧
      ["Ruben", "Gad", "Levi"].all (fun t => !dividers.contains t) = true := by
  decide

/-! Num.35.2 Num.35.6 Num.35.7 Num.35.8 Num.35.9 | moses | How many cities do the Levites receive?
Six cities of refuge and forty-two others make forty-eight with their suburbs. Tribes with more give more. -/
theorem levitesCities : 6 + 42 = 48 := rfl

/-! Num.35.15 Num.35.16 Num.35.17 Num.35.18 Num.35.19 Num.35.20 Num.35.24 |  | What makes a slaying murder?
Striking with iron, a stone or wood so that the man dies is murder. So is pushing or throwing out of hatred. Without hatred and enmity the cause goes to the people. Any of the three instruments makes the striker guilty. -/
theorem instruments (weapon : String) (h : weapon ∈ ["iron", "stone", "wood"]) :
    weapon = "iron" ∨ weapon = "stone" ∨ weapon = "wood" := by
  simpa using h

/-! Num.35.26 Num.35.27 Num.35.31 Num.35.32 |  | Is the avenger guilty outside the city?
If the slayer is found beyond the limits of his city of refuge and the avenger strikes him, the avenger is not guilty. No ransom is taken for a murderer. The fugitive may not return before the high priest dies. Safety belongs only within the limits. -/
theorem outsideLimits (inside safe : Prop) (only : safe → inside) (out : ¬ inside) : ¬ safe :=
  fun p => out (only p)

-- The tribe that holds an inheritance after a marriage.
def holder (wifeTribe husbandTribe : String) : String := if wifeTribe = husbandTribe then wifeTribe else husbandTribe

/-! Num.36.1 Num.36.2 Num.36.3 Num.36.4 Num.36.5 Num.36.7 Num.36.8 Num.36.9 Num.36.10 Num.36.11 Num.36.12 | zelophehad machir joseph | Does the inheritance stay in Manasses?
The heads of Galaad fear that the daughters’ land will pass to another tribe and that the jubilee will not restore it. The answer is that they marry within their tribe. Maala, Thersa, Hegla, Melcha and Noa marry their father’s brothers’ sons, of Manasses. The land stays in the tribe exactly when the husband is of it. -/
theorem staysInTribe (husband : String) : holder "Manasses" husband = "Manasses" ↔ husband = "Manasses" := by
  unfold holder
  by_cases h : "Manasses" = husband
  · simp [h]
  · simp [h]

end Bible.NumbersInheritance
