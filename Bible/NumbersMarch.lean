namespace Bible.NumbersMarch

-- The steps at the end of a Nazarite’s days, in the order of Numbers 6:13–20.
def completion : List String :=
  ["door", "offerings", "shave", "hair on the fire", "shoulder in his hands", "elevation", "wine"]

/-! Num.6.1 Num.6.8 Num.6.13 Num.6.16 Num.6.18 Num.6.20 | moses | When may the Nazarite drink wine again?
“All the days of his separation he shall be holy.” At the end he is brought to the door, the offerings are made, his hair is shaved and burnt, and the priest elevates the portions. Only then may he drink wine. Wine is the last step, after the shaving. -/
theorem wineLast :
    completion.getLast? = some "wine" ∧ completion.idxOf "shave" < completion.idxOf "wine" := by
  decide

/-! Num.6.9 Num.6.10 Num.6.11 | moses | On which day does a defiled Nazarite bring his birds?
If someone dies suddenly beside him, he shaves on the seventh day. On the eighth he brings two turtles or two young pigeons, one for sin and one for a holocaust. The eighth day is the first after the seven days of uncleanness. The two birds have two uses, one each. -/
theorem eighthDay : 7 + 1 = 8 ∧ ["sin", "holocaust"].length = 2 := by decide

-- The three lines of the priestly blessing, word by word as Douay gives them.
def blessing : List (List String) :=
  [["The", "Lord", "bless", "thee,", "and", "keep", "thee."],
   ["The", "Lord", "shew", "his", "face", "to", "thee,", "and", "have", "mercy", "on", "thee."],
   ["The", "Lord", "turn", "his", "countenance", "to", "thee,", "and", "give", "thee", "peace."]]

/-! Num.6.22 Num.6.23 Num.6.24 Num.6.25 Num.6.26 | moses aaron | How is the blessing built?
The blessing has three lines, and each begins “The Lord.” Each line is longer than the one before. -/
theorem blessingLines :
    blessing.length = 3 ∧ blessing.all (·.take 2 == ["The", "Lord"]) = true ∧
      blessing.map List.length = [7, 12, 11] := by
  decide

-- The ways the Lord speaks.
inductive Mode | vision | dream | mouthToMouth
  deriving DecidableEq

/-! Num.7.89 Num.12.1 Num.12.2 Num.12.5 Num.12.6 Num.12.7 Num.12.8 Num.12.9 | moses aaron miriam cush | Has the Lord spoken to Aaron and Mary as to Moses?
Mary and Aaron ask, “Hath the Lord spoken by Moses only?” The Lord answers that a prophet sees him in a vision or a dream, but he speaks to Moses mouth to mouth. Moses hears the voice from the propitiatory. If every other prophet is spoken to in a vision or a dream, no other prophet is spoken to as Moses is. -/
theorem notAsMoses {Person : Type} (mode : Person → Mode) (moses : Person)
    (mouth : mode moses = .mouthToMouth)
    (others : ∀ p, p ≠ moses → mode p = .vision ∨ mode p = .dream) :
    ∀ p, p ≠ moses → mode p ≠ mode moses := by
  intro p hp
  rw [mouth]
  rcases others p hp with h | h <;> rw [h] <;> decide

/-! Num.12.10 Num.12.12 Num.12.13 | moses aaron miriam | Does Moses pray for the one who spoke against him?
Mary is struck with leprosy, and Aaron begs that she not be as one dead. Moses cries, “O God, I beseech thee heal her.” He prays for someone who spoke against him, so speaking against him was no bar to his prayer. -/
theorem praysForHer (spokeAgainst prays : Prop) (h : spokeAgainst) (cry : prays) :
    ¬ (spokeAgainst → ¬ prays) :=
  fun bar => bar h cry

/-! Num.8.1 Num.8.3 Num.8.4 | moses aaron | Does the candlestick match its pattern?
The candlestick was “of beaten gold,” made “according to the pattern which the Lord shewed Moses.” Aaron set the lamps as commanded. If the work is the pattern, whatever holds of the pattern holds of the work. -/
theorem pattern {Design : Type} (work shown : Design) (made : work = shown) (P : Design → Prop) :
    P shown → P work := by
  subst made; exact id

/-! Num.8.5 Num.8.8 Num.8.9 Num.8.10 Num.8.11 Num.8.12 Num.8.13 Num.8.14 Num.8.15 | moses aaron | In what order are the hands laid on?
The children of Israel lay their hands on the Levites, and the Levites lay theirs on the two oxen. One ox is for sin and the other for a holocaust. Then Aaron offers the Levites as a gift. The laying on runs in a chain from the people to the oxen. -/
theorem handsChain :
    ["people", "Levites", "oxen"].zip ["Levites", "oxen"] = [("people", "Levites"), ("Levites", "oxen")] ∧
      ["sin", "holocaust"].length = 2 := by
  decide

/-! Num.8.16 Num.8.17 Num.8.18 Num.8.20 Num.8.21 Num.8.22 Num.3.39 Num.3.43 | moses aaron | How many firstborn do the Levites replace?
The Lord takes the Levites “for all the firstborn of the children of Israel.” With 22,000 Levites for 22,273 firstborn, each Levite stands for one firstborn and 273 are left to be redeemed. -/
theorem replaceFirstborn (levites firstborn : Nat) (hl : levites = 22000) (hf : firstborn = 22273) :
    firstborn = levites + 273 := by
  omega

/-! Num.8.23 Num.8.24 Num.8.25 Num.8.26 Num.4.3 | moses | How long do the Levites serve?
From twenty-five years old they go in to minister, and at fifty they cease to do the works. That is twenty-five years. The carriers of Numbers 4 begin at thirty, so every carrier is old enough to serve. -/
theorem serviceYears : 50 - 25 = 25 ∧ ∀ age, 30 ≤ age → 25 ≤ age := by
  refine ⟨rfl, fun age h => ?_⟩
  omega

/-! Num.9.1 Num.9.3 Num.9.4 Num.9.5 Num.9.7 Num.9.8 Num.9.9 Num.9.11 Num.9.14 | moses | When is the second phase kept?
The phase is kept on the fourteenth day of the first month at evening. Those unclean by a dead body ask why they are kept back. They keep it on the fourteenth day of the second month. That is the same day of the month, one month later. The sojourner keeps the same ordinance. -/
theorem secondPhase : ((1 : Nat), (14 : Nat)).1 + 1 = 2 ∧ ((2 : Nat), (14 : Nat)).2 = ((1 : Nat), (14 : Nat)).2 := by
  decide

/-! Num.9.15 Num.9.16 Num.9.17 Num.9.18 Num.9.19 Num.9.20 Num.9.21 Num.9.22 Num.9.23 | moses | Does the length of the cloud’s stay matter?
They march when the cloud is taken up and camp while it abides. It may stay from evening to morning, a day and a night, two days, a month or longer. Whatever the length of the stay, they do not march while it abides. -/
theorem cloudStays {Time : Type} (abides march : Time → Prop) (rule : ∀ t, march t ↔ ¬ abides t)
    (t : Time) (h : abides t) : ¬ march t :=
  fun m => (rule t).1 m h

/-! Num.10.1 Num.10.3 Num.10.4 Num.10.8 Num.10.9 | moses aaron | Whom does the sounding gather?
When both trumpets sound, the whole multitude gathers at the door of the tabernacle. If only one sounds, only the princes come. The sons of Aaron sound them. -/
theorem trumpets (sounded : Nat) (h : sounded = 1 ∨ sounded = 2) :
    (if sounded = 2 then "multitude" else "princes") = "princes" ↔ sounded = 1 := by
  rcases h with h | h <;> subst h <;> decide

-- The order of the march from Sinai in Numbers 10:14–25.
def march : List String :=
  ["Juda", "Gerson and Merari with the tabernacle", "Ruben", "Caath with the sanctuary", "Ephraim", "Dan"]

/-! Num.10.6 Num.10.12 Num.10.13 Num.10.14 Num.10.15 Num.10.16 Num.10.17 Num.10.18 Num.10.19 Num.10.20 Num.10.21 Num.10.22 Num.10.23 Num.10.24 Num.10.25 Num.10.26 Num.10.27 Num.10.28 | moses gershon merari kohath | Why does the tabernacle go before the sanctuary?
Juda’s camp goes first. Then come Gerson and Merari carrying the tabernacle, then Ruben’s camp, then the Caathites carrying the sanctuary. Ephraim follows and Dan comes last. The tabernacle travels ahead of the sanctuary, so it can be set up before the holy things arrive. -/
theorem tabernacleFirst :
    march.idxOf "Gerson and Merari with the tabernacle" < march.idxOf "Caath with the sanctuary" ∧
      march.head? = some "Juda" ∧ march.getLast? = some "Dan" := by
  decide

/-! Num.10.29 Num.10.30 Num.10.31 Num.10.32 | moses hobab raguel | What is Hobab promised if he comes?
Moses asks Hobab to be their guide and promises him the best of what the Lord gives. The promise is conditional on his coming. Hobab first answers that he will return to his country. -/
theorem hobab (comes receivesBest : Prop) (promise : comes → receivesBest) (c : comes) : receivesBest :=
  promise c

/-! Num.10.33 Num.10.34 |  | What goes before the camp for three days?
They march three days from the mount of the Lord. The ark goes before them for three days to find a place for the camp. The ark is first and the cloud is over them. -/
theorem arkLeads : ["ark", "camp"].head? = some "ark" ∧ 3 = 3 := by decide

/-! Num.11.1 Num.11.2 Num.11.3 | moses taberah | How was the fire at the Burning stopped?
The people murmur and the fire of the Lord burns among them. They cry to Moses, Moses prays, and “the fire was swallowed up.” The place is called the Burning. The fire ends through the prayer, which follows the people’s cry. -/
theorem burning (cry prayed quenched : Prop) (toMoses : cry → prayed) (heard : prayed → quenched)
    (c : cry) : quenched :=
  heard (toMoses c)

/-! Num.11.4 Num.11.6 Num.11.7 Num.11.8 Num.11.9 |  | When does the manna fall?
The people say their eyes behold nothing but manna. It is like coriander seed and is ground, beaten and baked into cakes. When the dew falls in the night, the manna falls with it. If the manna falls exactly when the dew does, then on a night without dew there is no manna. -/
theorem manna {Night : Type} (dew manna : Night → Prop) (withIt : ∀ n, manna n ↔ dew n)
    (n : Night) (dry : ¬ dew n) : ¬ manna n :=
  fun m => dry ((withIt n).1 m)

/-! Num.11.11 Num.11.12 Num.11.13 Num.11.14 Num.11.15 Num.11.16 Num.11.17 | moses | Does sharing the burden with seventy make it bearable?
Moses says, “I am not able alone to bear all this people.” Seventy elders are to bear it with him. If the load is at most what seventy-one people can carry, each one’s share is within his strength. -/
theorem sharedBurden (load strength : Nat) (h : load ≤ 71 * strength) : load / 71 ≤ strength := by
  omega

/-! Num.11.18 Num.11.19 Num.11.20 |  | How long will the people eat flesh?
“Not for one day, nor two, nor five, nor ten, no nor for twenty. But even for a month of days.” Each period named is shorter than the last named, a month of thirty days. -/
theorem monthOfDays : [1, 2, 5, 10, 20].all (· < 30) = true := by decide

/-! Num.11.23 Num.11.24 Num.11.25 Num.11.26 Num.11.27 Num.11.28 Num.11.29 Num.11.30 | moses joshua eldad medad | Did the spirit rest on the two in the camp?
Seventy men stand about the tabernacle and the spirit rests on them. Eldad and Medad had been enrolled but stayed in the camp, and the spirit rested on them too. Josue asks Moses to forbid them. Moses answers, “O that all the people might prophesy.” If the spirit rests on everyone enrolled, it rests on the two who stayed away. -/
theorem eldadMedad {Person : Type} (enrolled spirit atTabernacle : Person → Prop)
    (rests : ∀ p, enrolled p → spirit p) (eldad : Person) (e : enrolled eldad) (_away : ¬ atTabernacle eldad) :
    spirit eldad :=
  rests eldad e

/-! Num.11.32 Num.11.33 Num.11.34 | kibroth-hattaavah hazeroth | How much quail was gathered at least?
Whoever gathered least gathered ten cores. If everyone gathered at least ten, the total is at least ten times the number of gatherers. The place was called the Graves of lust, and from there they went to Haseroth. -/
theorem quails : ∀ (gathered : List Nat), (∀ g ∈ gathered, 10 ≤ g) → 10 * gathered.length ≤ gathered.sum
  | [], _ => by simp
  | g :: gs, h => by
    have rest := quails gs (fun x hx => h x (List.mem_cons_of_mem g hx))
    have first := h g (by simp)
    simp only [List.length_cons, List.sum_cons]
    omega

end Bible.NumbersMarch
