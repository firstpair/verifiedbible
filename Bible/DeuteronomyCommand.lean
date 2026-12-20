import Bible.Catalog

namespace Bible.DeuteronomyCommand

-- The commandments of Deuteronomy 5 in order.
def decalogue : List String :=
  ["no strange gods", "no graven thing", "name not in vain", "sabbath", "honour parents",
   "not kill", "not commit adultery", "not steal", "not bear false witness", "not covet"]

/-! Deu.5.1 Deu.5.2 Deu.5.3 Deu.5.4 Deu.5.5 | moses israel sinai | With whom was the covenant made?
Moses summons Israel to hear the covenant at Horeb. The expression “with us” includes those living and present. Under that reading a claim that every participant belongs only to a past generation fails as soon as there is a living witness. -/
theorem withUs (assembly : Talmud.Person → Talmud.Person → Catalog.Entry → List Talmud.Person)
    (living bound : Talmud.Person → Prop)
    (word : ∀ p ∈ assembly Catalog.moses Catalog.israel Catalog.sinai, living p → bound p)
    (present : ∃ p ∈ assembly Catalog.moses Catalog.israel Catalog.sinai, living p) :
    ¬ (∀ p, bound p → ¬ living p) := by
  obtain ⟨p,m,h⟩ := present
  exact fun prior => prior p (word p m h) h

/-! Deu.5.6 Deu.5.7 Deu.5.8 Deu.5.9 Deu.5.10 Deu.5.11 Deu.5.12 Deu.5.13 Deu.5.14 Deu.5.15 | israel egypt | How are the commandments grounded?
The command begins with deliverance from Egypt. The reason given for rest in this account recalls that same bondage. Check the position of the sabbath command and the relation of the six workdays to the seventh. -/
theorem sixDays (fromLand remember : Talmud.Person → Catalog.Entry)
    (start : fromLand Catalog.israel = Catalog.egypt)
    (reason : remember Catalog.israel = Catalog.egypt)
    (work : List Nat)
    (days : work = [1,2,3,4,5,6]) :
    fromLand Catalog.israel = remember Catalog.israel ∧ decalogue[3]? = some "sabbath" ∧
  work.length + 1 = 7 ∧ 7 ∉ work := by
  rw [start,reason,days]
  decide

/-! Deu.5.17 Deu.5.18 Deu.5.19 Deu.5.20 Deu.5.21 | israel | Which commandments concern the neighbour?
Not kill, not commit adultery, not steal, not bear false witness, not covet: the last five in order. -/
theorem lastFive : decalogue.drop 5 = ["not kill", "not commit adultery", "not steal", "not bear false witness", "not covet"] := by decide

/-! Deu.5.22 Deu.5.23 Deu.5.26 | israel | How many commandments were spoken from the fire?
“These words the Lord spoke … out of the midst of the fire … adding nothing more.” Ten, no more. -/
theorem nothingMore : decalogue.length = 10 ∧ decalogue.Nodup := by decide

/-! Deu.5.28 Deu.5.29 Deu.5.30 Deu.5.31 Deu.5.32 Deu.5.33 | israel moses | Who stays at the mountain?
While Israel returns to the tents, Moses stays to receive the commandments. These two instructions cannot have the same destination. -/
theorem standThouHere (sent : Talmud.Person → String)
    (people : sent Catalog.israel = "tents")
    (teacher : sent Catalog.moses = "stand here") :
    sent Catalog.israel ≠ sent Catalog.moses := by
  rw [people,teacher]
  decide

/-! Deu.6.1 Deu.6.2 Deu.6.3 Deu.6.4 Deu.6.5 | israel | What is the first commandment of love?
Israel is commanded to love with the whole heart, soul and strength. Checking any two alone leaves one of the three requirements outstanding. -/
theorem threeWholes (whole : Talmud.Person → String → Prop)
    (heart : whole Catalog.israel "heart")
    (soul : whole Catalog.israel "soul") :
    (∀ part ∈ ["heart","soul","strength"], whole Catalog.israel part) ↔ whole Catalog.israel "strength" := by
  constructor
  · exact fun h => h _ (by decide)
  · intro strength part h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> assumption

/-! Deu.6.6 Deu.6.7 Deu.6.8 Deu.6.9 | israel | When are the words spoken?
The instruction about teaching the words gives two pairs. At home and on the journey are paired with lying down and rising. Derive the duties in all four situations from the two commands. -/
theorem everyTime (says : Talmud.Person → String → Prop)
    (place : says Catalog.israel "at home" ∧ says Catalog.israel "on the journey")
    (time : says Catalog.israel "lying down" ∧ says Catalog.israel "rising") :
    ∀ s ∈ ["at home","on the journey","lying down","rising"], says Catalog.israel s := by
  simp [place,time]

/-! Deu.6.10 Deu.6.11 Deu.6.12 Deu.6.13 Deu.6.14 Deu.6.15 Deu.6.16 Deu.6.17 Deu.6.18 Deu.6.19 | abraham isaac israel egypt massah | What warning comes with the land?
The gift promised to Abraham, Isaac and Jacob includes cisterns the recipients never dug. Receiving an improved property does not establish who built it. The warning recalls Egypt and the place of temptation. -/
theorem notBuilt (promise : List Talmud.Person)
    (line : promise = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (owns dug : Talmud.Person → String → Prop)
    (given : owns Catalog.israel "cistern")
    (another : ¬ dug Catalog.israel "cistern")
    (remember : Talmud.Person → List Catalog.Entry)
    (warnings : remember Catalog.israel = [Catalog.egypt,Catalog.massah]) :
    promise.Nodup ∧ (remember Catalog.israel).Nodup ∧ ¬ ∀ x, owns Catalog.israel x → dug Catalog.israel x := by
  rw [line,warnings]
  exact ⟨by decide,by decide,fun claim => another (claim _ given)⟩

/-! Deu.6.20 Deu.6.21 Deu.6.22 Deu.6.23 Deu.6.24 | israel egypt pharaoh | What answer is given to the son?
The answer to the son recounts bondage to Pharao in Egypt, then signs and deliverance. Bringing the people out precedes bringing them into the land. -/
theorem outToIn (serves : Talmud.Person → Catalog.Entry → Talmud.Person)
    (king : serves Catalog.israel Catalog.egypt = Catalog.pharaoh)
    (answer : Talmud.Person → List String)
    (events : answer Catalog.israel = ["bondage","signs","out","in"]) :
    serves Catalog.israel Catalog.egypt ≠ Catalog.israel ∧ (answer Catalog.israel).idxOf "out" < (answer Catalog.israel).idxOf "in" := by
  rw [king,events]
  decide

/-! Deu.7.1 Deu.7.2 Deu.7.3 Deu.7.4 Deu.7.5 Deu.20.17 | heth girgashite amorites canaan perizzites hivites jebusites | How many nations are named?
Record the seven named groups in order. Heth supplies the eponym of the first. Compare their separate keys with the shorter list in the instruction on war. The Gergezite is the additional entry here. -/
theorem sevenNations (nations : List (Sum Talmud.Person Catalog.Entry))
    (seven : nations = [.inl Catalog.heth,.inr Catalog.girgashite,.inr Catalog.amorites,.inr Catalog.canaan,.inr Catalog.perizzites,.inr Catalog.hivites,.inr Catalog.jebusites])
    (war : List (Sum Talmud.Person Catalog.Entry))
    (six : war = [.inl Catalog.heth,.inr Catalog.amorites,.inr Catalog.canaan,.inr Catalog.perizzites,.inr Catalog.hivites,.inr Catalog.jebusites]) :
    nations.Nodup ∧ nations.length = 7 ∧ nations.erase (.inr Catalog.girgashite) = war ∧ war.length = 6 := by
  rw [seven,six]
  decide

/-! Deu.7.8 Deu.7.9 Deu.7.10 | egypt pharaoh | To how many generations is mercy kept?
Deliverance from the hand of Pharao is traced to love and the oath. In the stated promise of mercy to a thousand generations, any generation numbered from one to a thousand lies within the range. The argument concerns the extent of the promise. -/
theorem thousandGenerations (king : Catalog.Entry → Talmud.Person)
    (bondage : king Catalog.egypt = Catalog.pharaoh)
    (mercy : Nat → Prop)
    (promise : ∀ n, 1 ≤ n → n ≤ 1000 → mercy n) :
    king Catalog.egypt = Catalog.pharaoh ∧ mercy 1 ∧ mercy 1000 := by
  exact ⟨bondage,promise _ (by decide) (by decide),promise _ (by decide) (by decide)⟩

/-! Deu.7.13 Deu.7.14 Deu.7.15 | egypt | What blessing is promised?
Corn, wine and oil are three products in a longer list. The promise also concerns the illnesses associated with Egypt. Under the stated removal of all of those illnesses, none can both belong to that set and remain. -/
theorem fruitful (fruit : List String)
    (named : fruit = ["corn","wine","oil"])
    (affliction : Catalog.Entry → String → Prop)
    (remains : String → Prop)
    (removed : ∀ x, affliction Catalog.egypt x → ¬ remains x) :
    fruit.length = 3 ∧ ¬ ∃ x, affliction Catalog.egypt x ∧ remains x := by
  rw [named]
  exact ⟨rfl,fun ⟨x,a,r⟩ => removed x a r⟩

/-! Deu.7.18 Deu.7.19 Deu.7.20 Deu.7.21 Deu.7.22 Deu.7.23 Deu.7.24 | pharaoh egypt | How will the nations be put out?
The command to remember Pharao precedes the promise of a gradual conquest. If the first stage removes some but fewer than all, a positive number remains. No particular fraction is given. -/
theorem littleByLittle (remember : Talmud.Person → Catalog.Entry → Prop)
    (past : remember Catalog.pharaoh Catalog.egypt)
    (first all : Nat)
    (some : 0 < first)
    (gradual : first < all) :
    remember Catalog.pharaoh Catalog.egypt ∧ 0 < all - first ∧ all - first < all := by
  exact ⟨past,by omega,by omega⟩

/-! Deu.8.1 Deu.8.2 Deu.8.3 Deu.8.4 Deu.8.5 Deu.8.6 | israel | What did the manna teach?
The account distinguishes the provision of manna from the wider lesson that bread alone is insufficient. Apply the teaching to the years in the desert without treating food and the word as interchangeable. -/
theorem notBreadAlone (needs feeds : Talmud.Person → String → Prop)
    (manna : feeds Catalog.israel "manna")
    (word : needs Catalog.israel "word") :
    feeds Catalog.israel "manna" ∧ ¬ ∀ x, needs Catalog.israel x → x = "bread" := by
  exact ⟨manna,fun h => (by decide : "word" ≠ "bread") (h _ word)⟩

/-! Deu.8.14 Deu.8.15 Deu.8.16 Deu.8.17 | israel egypt | Why the affliction in the wilderness?
The account of the journey from Egypt places provision of water and manna before the later prosperity. If those gifts were necessary and did not come from the traveler’s own hand, the claim of sole credit is refuted. -/
theorem atTheLast (departed : Talmud.Person → Catalog.Entry)
    (past : departed Catalog.israel = Catalog.egypt)
    (necessary own : String → Prop)
    (given : necessary "water" ∧ necessary "manna")
    (rock : ¬ own "water") :
    departed Catalog.israel = Catalog.egypt ∧ ¬ ∀ x, necessary x → own x := by
  exact ⟨past,fun h => rock (h _ given.1)⟩

/-! Deu.9.1 Deu.9.2 Deu.9.3 Deu.9.4 Deu.9.5 Deu.9.6 Deu.9.7 Deu.9.8 | israel egypt jordan abraham isaac sinai anak | Was the land given for their justice?
Moses recalls the sons of Enac and the passage of the Jordan. The stated reasons for the gift include the oath to Abraham, Isaac and Jacob. The reminder of rebellion at Horeb after leaving Egypt challenges the claim that the gift proves the recipients’ own justice. -/
theorem notForJustice (leaves crosses : Talmud.Person → Catalog.Entry)
    (past : leaves Catalog.israel = Catalog.egypt)
    (river : crosses Catalog.israel = Catalog.jordan)
    (fathers : List Talmud.Person)
    (oath : fathers = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (provoked : Talmud.Person → Catalog.Entry → Prop)
    (calf : provoked Catalog.israel Catalog.sinai)
    (given just : Talmud.Person → Prop)
    (grant : given Catalog.israel)
    (test : provoked Catalog.israel Catalog.sinai → ¬ just Catalog.israel) :
    leaves Catalog.israel ≠ crosses Catalog.israel ∧ Catalog.anak ∉ fathers ∧ ¬ (given Catalog.israel → just Catalog.israel) := by
  rw [past,river,oath]
  exact ⟨by decide,by decide,fun h => test calf (h grant)⟩

/-! Deu.9.11 Deu.9.12 Deu.9.13 Deu.9.14 Deu.9.15 Deu.9.16 Deu.9.17 | israel egypt moses | What became of the first tables?
The first forty days end with two tables. Moses is sent down to the people brought out of Egypt. In the account of the calf he breaks both tables. Calculate how many of this pair remain intact. -/
theorem broken (fromLand : Talmud.Person → Catalog.Entry)
    (past : fromLand Catalog.israel = Catalog.egypt)
    (given brokenAt : Talmud.Person → Nat)
    (two : given Catalog.moses = 2)
    (both : brokenAt Catalog.moses = given Catalog.moses)
    (start finish : Nat)
    (duration : finish = start + 40) :
    fromLand Catalog.israel = Catalog.egypt ∧ finish - start = 40 ∧ brokenAt Catalog.moses = 2 ∧ given Catalog.moses - brokenAt Catalog.moses = 0 := by
  exact ⟨past,by omega,by omega,by omega⟩

/-! Deu.9.20 Deu.9.21 Deu.9.22 Deu.9.23 Deu.9.24 | moses aaron taberah massah kibroth-hattaavah kadesh sinai | Where else did they provoke him?
The account of intercession for Aaron is followed by a list of four further occasions of rebellion. The fourth, Cadesbarne, comes after the three named in the preceding verse. None of these is Horeb. -/
theorem fourPlaces (intercedes : Talmud.Person → Talmud.Person → Prop)
    (prayer : intercedes Catalog.moses Catalog.aaron)
    (events : List Catalog.Entry)
    (order : events = [Catalog.taberah,Catalog.massah,Catalog.«kibroth-hattaavah»,Catalog.kadesh]) :
    intercedes Catalog.moses Catalog.aaron ∧ events.Nodup ∧ events.length = 4 ∧ events[3]? = some Catalog.kadesh ∧ Catalog.sinai ∉ events := by
  rw [order]
  exact ⟨prayer,by decide⟩

/-! Deu.9.25 Deu.9.26 Deu.9.27 | israel egypt moses abraham isaac | What did Moses plead?
Moses pleads for the people brought out of Egypt and recalls three servants by name. The directory records the last under Israel, the name also given to Jacob. -/
theorem patriarchs (fromLand : Talmud.Person → Catalog.Entry)
    (past : fromLand Catalog.israel = Catalog.egypt)
    (plea : Talmud.Person → List Talmud.Person)
    (names : plea Catalog.moses = [Catalog.abraham,Catalog.isaac,Catalog.israel]) :
    (plea Catalog.moses).length = 3 ∧ ((plea Catalog.moses).map fromLand).getLast? = some Catalog.egypt ∧ (plea Catalog.moses).Nodup := by
  rw [names]
  exact ⟨rfl,congrArg some past,by decide⟩

/-! Deu.10.1 Deu.10.2 Deu.10.3 Deu.10.4 Deu.10.5 |  | Where were the second tables put?
The second pair bears the same ten words as the first. If both sets are read in order, the replacement preserves the position of every commandment. -/
theorem asBefore (first second : List String)
    (original : first = decalogue)
    (again : second = first) :
    second.length = 10 ∧ ∀ i : Nat, second[i]? = first[i]? := by
  rw [again,original]
  exact ⟨by decide,fun _ => rfl⟩

/-! Deu.9.9 Deu.10.10 Deu.10.11 Deu.10.12 Deu.10.13 Deu.10.14 Deu.10.15 | moses israel | How long did Moses stand the second time?
Moses compares the duration of this stay with the first forty days and nights. The equality concerns duration. It gives the same length even when the dates of the two ascents differ. -/
theorem secondForty (start finish : Talmud.Person → Nat → Nat)
    (first : finish Catalog.moses 1 = start Catalog.moses 1 + 40)
    (again : finish Catalog.moses 2 - start Catalog.moses 2 = finish Catalog.moses 1 - start Catalog.moses 1)
    (addresses : Talmud.Person → Talmud.Person → Prop)
    (hear : addresses Catalog.moses Catalog.israel) :
    addresses Catalog.moses Catalog.israel ∧ finish Catalog.moses 2 = start Catalog.moses 2 + 40 := by
  exact ⟨hear,by omega⟩

/-! Gen.46.15 Gen.46.18 Gen.46.22 Gen.46.25 Gen.46.26 Gen.46.27 Deu.10.21 Deu.10.22 | israel leah zilpah rachel bilhah egypt | How many went down to Egypt?
Compare the seventy in the recollection of Egypt with the four family totals in Genesis. The total includes Jacob under the convention used for the first group. The comparison is of stated totals, without assigning a number to the later multitude. -/
theorem seventySouls (groups : Talmud.Person → List (Talmud.Person × Nat))
    (counts : groups Catalog.israel = [(Catalog.leah,33),(Catalog.zilpah,16),(Catalog.rachel,14),(Catalog.bilhah,7)])
    (entered : Catalog.Entry → Nat)
    (recap : entered Catalog.egypt = 70) :
    ((groups Catalog.israel).map Prod.fst).Nodup ∧ ((groups Catalog.israel).map Prod.snd).sum = entered Catalog.egypt := by
  rw [counts,recap]
  decide

/-! Deu.11.2 Deu.11.3 Deu.11.4 Deu.11.5 Deu.11.6 Deu.11.7 | pharaoh egypt red-sea dathan eliab-h0446h abiram reuben israel | What had their eyes seen?
The address distinguishes what the listeners witnessed from what their children learned afterward. The examples include Pharao’s army at the Red Sea and the fate of Dathan and Abiron in the line of Ruben. -/
theorem yourEyes (army : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (sea : army Catalog.pharaoh = (Catalog.egypt,Catalog.«red-sea»))
    (father : Talmud.Person → Talmud.Person)
    (d : father Catalog.dathan = Catalog.«eliab-h0446h»)
    (a : father Catalog.abiram = Catalog.«eliab-h0446h»)
    (stock : Talmud.Person → Talmud.Person)
    (r : stock Catalog.«eliab-h0446h» = Catalog.reuben)
    (saw : Talmud.Person → Bool → Prop)
    (hearers : saw Catalog.israel false)
    (children : ¬ saw Catalog.israel true) :
    (army Catalog.pharaoh).1 ≠ (army Catalog.pharaoh).2 ∧ stock (father Catalog.dathan) = stock (father Catalog.abiram) ∧
  stock (father Catalog.abiram) = Catalog.reuben ∧ ¬ (saw Catalog.israel false → saw Catalog.israel true) := by
  rw [sea,d,a,r]
  exact ⟨by decide,rfl,rfl,fun h => children (h hearers)⟩

/-! Deu.11.8 Deu.11.9 Deu.11.10 Deu.11.11 Deu.11.12 Deu.11.13 Deu.11.14 Deu.11.15 Deu.11.16 Deu.11.17 Deu.11.18 Deu.11.19 | egypt canaan israel | Where are the words laid up?
The land watered by rain is contrasted with the gardens of Egypt. The instruction then moves from heart and mind to hand and eyes, and extends to teaching the children in both the home and the journey. -/
theorem layUp (water : Catalog.Entry → String)
    (old : water Catalog.egypt = "irrigation")
    (newLand : water Catalog.canaan = "rain")
    (memory : Talmud.Person → List String)
    (signs : memory Catalog.israel = ["heart and mind","hands","eyes"])
    (teach : String → Prop)
    (times : teach "home" ∧ teach "way") :
    water Catalog.egypt ≠ water Catalog.canaan ∧ (memory Catalog.israel).length = 3 ∧ ∀ p ∈ ["home","way"], teach p := by
  rw [old,newLand,signs]
  exact ⟨by decide,rfl,by simp [times]⟩

/-! Deu.11.25 | israel | Who shall stand against them?
Under the promise concerning the places the people tread, a successful opponent cannot be found at a place inside that domain. -/
theorem noneStand (treads : Talmud.Person → Catalog.Entry → Prop)
    (stands : Catalog.Entry → Talmud.Person → Prop)
    (promise : ∀ p, treads Catalog.israel p → ∀ x, ¬ stands p x) :
    ¬ ∃ p x, treads Catalog.israel p ∧ stands p x := by
  exact fun ⟨p,x,h,a⟩ => promise p h x a

/-! Deu.12.1 Deu.12.2 Deu.12.3 Deu.12.4 Deu.12.5 Deu.12.6 Deu.12.7 Deu.12.8 Deu.12.9 Deu.12.10 Deu.12.11 Deu.12.12 | israel jordan tribe-levi | Where are the offerings brought?
After the Jordan crossing and the promised rest, offerings are to be brought to the one chosen place. The instruction includes rejoicing with the Levite. Under that rule a tithe and a vow cannot be assigned different destinations. -/
theorem onePlace (after : Talmud.Person → Catalog.Entry)
    (river : after Catalog.israel = Catalog.jordan)
    (place : String → Catalog.Entry)
    (chosen : Catalog.Entry)
    (rule : ∀ gift ∈ ["victim","tithe","vow","firstfruits"], place gift = chosen)
    (shares : Catalog.Entry → Catalog.Entry → Prop)
    (levite : shares Catalog.«tribe-levi» chosen) :
    after Catalog.israel = Catalog.jordan ∧ place "tithe" = place "vow" ∧ shares Catalog.«tribe-levi» (place "tithe") := by
  rw [rule "tithe" (by decide),rule "vow" (by decide)]
  exact ⟨river,rfl,levite⟩

/-! Deu.12.17 Deu.12.18 Deu.12.19 Deu.12.20 | tribe-levi | What may not be eaten in the towns?
The tithe, firstborn, vows and firstfruits belong to the meal at the chosen place, where the Levite is included. The permission to eat ordinary flesh in town cannot be extended to every meal. -/
theorem notInTowns (localMeal : String → Prop)
    (ordinary : localMeal "ordinary")
    (sacred : ∀ g ∈ ["tithe","firstborn","vow","firstfruits"], ¬ localMeal g)
    (includeAt : Catalog.Entry → String → Prop)
    (levite : includeAt Catalog.«tribe-levi» "chosen place") :
    includeAt Catalog.«tribe-levi» "chosen place" ∧ localMeal "ordinary" ∧ ¬ ∀ g, localMeal g := by
  exact ⟨levite,ordinary,fun all => sacred "tithe" (by decide) (all _)⟩

/-! Deu.12.25 Deu.12.26 Deu.12.27 Deu.12.28 Deu.12.29 | israel | Why keep these things?
The promised good extends to the children after the hearers. When it is stated for every following generation, the next one is included, with no final generation specified. -/
theorem forEver (good : Talmud.Person → Nat → Prop)
    (promise : ∀ n, good Catalog.israel n)
    (n : Nat) :
    ∃ later, n < later ∧ good Catalog.israel later := by
  exact ⟨n+1,Nat.lt_succ_self _,promise _⟩

end Bible.DeuteronomyCommand
