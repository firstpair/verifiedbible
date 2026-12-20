import Bible.Catalog

namespace Bible.NumbersRebellion

-- The tribes of the twelve spies in the order of Numbers 13:5–16.
def spies : List String :=
  ["Ruben", "Simeon", "Juda", "Issachar", "Ephraim", "Benjamin",
   "Zabulon", "Manasses", "Dan", "Aser", "Nephtali", "Gad"]

-- The tribes of the census of Numbers 1.
def tribes : List String :=
  ["Ruben", "Simeon", "Gad", "Juda", "Issachar", "Zabulon",
   "Ephraim", "Manasses", "Benjamin", "Dan", "Aser", "Nephtali"]

/-! Num.13.1 Num.13.2 Num.13.3 Num.13.4 Num.13.5 Num.13.6 Num.13.7 Num.13.8 Num.13.9 Num.13.10 Num.13.11 Num.13.12 Num.13.13 Num.13.14 Num.13.15 Num.13.16 Num.13.17 | moses israel hazeroth paran canaan joshua nun ephraim manasseh | Is every tribe of the census represented among the spies?
From Haseroth the journey leads to Pharan, where Moses sends the scouts into Chanaan. Osee, whom Moses calls Josue, represents Ephraim. Manasses and Ephraim appear separately. The list of scouts’ tribes is a permutation of the census list. -/
theorem everyTribe (send : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (route : send Catalog.moses Catalog.israel Catalog.hazeroth Catalog.paran Catalog.canaan)
    (sire : Talmud.Person → Talmud.Person)
    (father : sire Catalog.joshua = Catalog.nun)
    (house : Talmud.Person → Talmud.Person)
    (line : house Catalog.joshua = Catalog.ephraim) :
    send Catalog.moses Catalog.israel Catalog.hazeroth Catalog.paran Catalog.canaan ∧ sire Catalog.joshua = Catalog.nun ∧ house Catalog.joshua ≠ Catalog.manasseh ∧ spies.Perm tribes ∧ spies.contains "Levi" = false := by
  rw [line]
  exact ⟨route,father,by decide⟩

/-! Num.13.18 Num.13.19 Num.13.20 Num.13.21 Num.13.22 | moses canaan negeb zin beth-rehob hamath | How many reports can the spies’ questions allow?
Moses asks about people, population, land, cities, soil and trees. Counting each as a separate choice of two answers gives sixty-four possible combinations. The journey from the south towards Rohob concerns the same land. -/
theorem questions (view : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (route : view Catalog.moses Catalog.canaan = [Catalog.negeb,Catalog.zin,Catalog.«beth-rehob»])
    (entrance : Catalog.Entry → Catalog.Entry)
    (site : entrance Catalog.«beth-rehob» = Catalog.hamath)
    (questions : Talmud.Person → List String)
    (six : questions Catalog.moses = ["strength","number","land","walls","soil","trees"]) :
    (view Catalog.moses Catalog.canaan).getLast?.map entrance = some Catalog.hamath ∧ (questions Catalog.moses).Nodup ∧ 2 ^ (questions Catalog.moses).length = 64 := by
  rw [route,six]
  exact ⟨congrArg some site,by decide⟩

/-! Num.13.27 Num.13.28 Num.13.29 Num.13.30 Num.13.31 Num.13.32 Num.13.33 Num.13.34 | israel moses aaron kadesh paran anak nephilim canaan | Is the evil report consistent?
The report reaches Moses and Aaron at Cades in Pharan. The scouts describe formidable inhabitants, including the sons of Enac. A contradiction with the claim that the land devours its inhabitants requires a further premise that no formidable population could remain there. -/
theorem contradictoryReport (report : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (told : report Catalog.israel Catalog.moses Catalog.aaron Catalog.kadesh)
    (region : Catalog.Entry → Catalog.Entry)
    (place : region Catalog.kadesh = Catalog.paran)
    (giants : Talmud.Person → Catalog.Entry)
    (clan : giants Catalog.anak = Catalog.nephilim)
    (devours : Catalog.Entry → Prop)
    (strong : Catalog.Entry → Prop) :
    report Catalog.israel Catalog.moses Catalog.aaron Catalog.kadesh ∧ region Catalog.kadesh = Catalog.paran ∧
    (¬ (devours Catalog.canaan ∧ strong (giants Catalog.anak)) ↔ (devours Catalog.canaan → ¬ strong Catalog.nephilim)) := by
  rw [clan]
  exact ⟨told,place,fun h a b => h ⟨a,b⟩,fun h p => h p.1 p.2⟩

/-! Num.14.2 Num.14.3 Num.14.4 Num.14.5 Num.14.6 Num.14.7 Num.14.8 Num.14.9 Num.14.10 | israel egypt moses aaron caleb jephunneh joshua nun | What do Josue and Caleb rest their case on?
Israel speaks of returning to Egypt. While Moses and Aaron fall on their faces the two scouts argue for entering. Their case is conditional on favor. Derive courage and entry under the stated condition. -/
theorem ifFavourable (returnTo : Talmud.Person → Catalog.Entry → Prop)
    (plan : returnTo Catalog.israel Catalog.egypt)
    (prostrate : Talmud.Person → Prop)
    (both : prostrate Catalog.moses ∧ prostrate Catalog.aaron)
    (father : Talmud.Person → Talmud.Person)
    (p : father Catalog.caleb = Catalog.jephunneh ∧ father Catalog.joshua = Catalog.nun)
    (favor : Prop)
    (enter courage : Talmud.Person → Prop)
    (promise : favor → enter Catalog.israel)
    (trust : favor → courage Catalog.israel) :
    returnTo Catalog.israel Catalog.egypt ∧ prostrate Catalog.aaron ∧ prostrate Catalog.moses ∧ father Catalog.caleb ≠ father Catalog.joshua ∧ (favor → enter Catalog.israel ∧ courage Catalog.israel) := by
  rw [p.1,p.2]
  exact ⟨plan,both.2,both.1,by decide,fun h => ⟨promise h,trust h⟩⟩

/-! Num.14.11 Num.14.12 Num.14.13 Num.14.14 Num.14.15 Num.14.16 Num.14.17 Num.14.18 Num.14.19 | moses egypt | How does Moses argue against destroying the people?
Moses anticipates the inference that Egypt might draw from the destruction of the people. If that inference conflicts with the honor of the one who delivered them, the request to uphold that honor also argues against their destruction. -/
theorem intercession (intercede : Talmud.Person → Prop)
    (accuse : Catalog.Entry → Prop)
    (destroy honor : Prop)
    (appeal : intercede Catalog.moses → honor)
    (report : destroy → accuse Catalog.egypt)
    (glory : honor → ¬ accuse Catalog.egypt) :
    intercede Catalog.moses → ¬ destroy := by
  exact fun h d => glory (appeal h) (report d)

/-! Num.14.22 Num.14.23 Num.14.24 Num.14.25 Num.14.26 Num.14.27 Num.14.28 Num.14.29 Num.14.30 Num.14.31 Num.14.32 Num.14.33 Num.14.34 Num.14.35 Num.14.36 Num.14.37 Num.14.38 | moses aaron israel egypt red-sea amalek canaan caleb joshua | Who among the numbered will enter the land?
The word to Moses and Aaron distinguishes two named exceptions among those numbered. Restrict the claim to this group. The movement towards the Red Sea follows the warning about the inhabitants of the valley. -/
theorem exceptTwo (word : Talmud.Person → Talmud.Person → Prop)
    (report : word Catalog.moses Catalog.aaron)
    (route : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (turn : route Catalog.israel Catalog.egypt = Catalog.«red-sea»)
    (valley : List Catalog.Entry)
    (peoples : valley = [Catalog.amalek,Catalog.canaan])
    (numbered enters : Talmud.Person → Prop)
    (law : word Catalog.moses Catalog.aaron → ∀ p, numbered p → p ≠ Catalog.caleb → p ≠ Catalog.joshua → ¬ enters p) :
    route Catalog.israel Catalog.egypt ∉ valley ∧ ∀ p, numbered p → enters p → p ∈ [Catalog.caleb,Catalog.joshua] := by
  rw [turn,peoples]
  refine ⟨by decide,?_⟩
  intro p n e
  have h := law report p n
  simp
  grind

/-! Num.14.29 Num.14.30 Num.14.31 Num.14.32 Num.14.33 Num.14.36 Num.14.37 Num.14.38 | caleb jephunneh joshua nun | How old is a numbered man when the wandering ends?
Forty years added to a count beginning at twenty gives at least sixty. The two exceptions are distinguished by their fathers. No birth date for Caleb or Josue is inferred from this lower bound. -/
theorem sixty (age : Nat)
    (h : 20 ≤ age)
    (father : Talmud.Person → Talmud.Person)
    (a : father Catalog.caleb = Catalog.jephunneh)
    (b : father Catalog.joshua = Catalog.nun) :
    60 ≤ age + 40 ∧ father Catalog.caleb ≠ father Catalog.joshua := by
  rw [a,b]
  exact ⟨by omega,by decide⟩

/-! Num.14.39 Num.14.40 Num.14.41 Num.14.42 Num.14.43 Num.14.44 Num.14.45 | moses israel hormah amalek canaan | Why did the people fail when they went up?
Moses and the ark remain behind when Israel advances. The opposing peoples come down and the pursuit reaches Horma. Read the required condition for success as the one Moses has just denied. -/
theorem withoutArk (stays : Talmud.Person → Prop)
    (camp : stays Catalog.moses)
    (encounter : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (fight : encounter Catalog.israel Catalog.hormah = [Catalog.amalek,Catalog.canaan])
    (withLord win : Talmud.Person → Prop)
    (needs : win Catalog.israel → withLord Catalog.israel)
    (warning : ¬ withLord Catalog.israel) :
    stays Catalog.moses ∧ (encounter Catalog.israel Catalog.hormah).Nodup ∧ ¬ win Catalog.israel := by
  rw [fight]
  exact ⟨camp,by decide,fun h => warning (needs h)⟩

/-! Num.15.1 Num.15.2 Num.15.3 Num.15.4 Num.15.5 Num.15.6 Num.15.7 Num.15.8 Num.15.9 Num.15.10 Num.15.12 | moses israel | How much oil goes with each animal?
Express the directions from Moses to Israel in twelfths of a hin. A quarter, a third and a half give increasing quantities of oil for the lamb, ram and calf. -/
theorem oilByAnimal (oil : Talmud.Person → Talmud.Person → List Nat)
    (amount : oil Catalog.moses Catalog.israel = [12/4,12/3,12/2]) :
    oil Catalog.moses Catalog.israel = [3,4,6] ∧ (oil Catalog.moses Catalog.israel).sum = 13 := by
  rw [amount]
  decide

/-! Num.15.13 Num.15.14 Num.15.15 Num.15.16 Num.15.17 Num.15.18 Num.15.21 Num.15.41 | moses israel egypt | Does the law differ for the stranger?
Moses addresses Israel about the native and the stranger. The instruction recalls delivery from Egypt. On the premise that the same offering rule holds for both, a change of status cannot change the obligation. -/
theorem oneLaw (speaks : Talmud.Person → Talmud.Person → Prop)
    (word : speaks Catalog.moses Catalog.israel)
    (fromSite : Talmud.Person → Catalog.Entry)
    (exodus : fromSite Catalog.israel = Catalog.egypt)
    (due : Bool → Prop)
    (one : speaks Catalog.moses Catalog.israel → (due true ↔ due false)) :
    fromSite Catalog.israel = Catalog.egypt ∧ ∀ a b, due a → due b := by
  refine ⟨exodus,?_⟩
  intro a b
  cases a <;> cases b <;> simp [one word]

-- The offering for an ignorant sin, for the whole people or for one soul.
def ignorance (communal : Bool) : String := if communal then "calf and buck goat" else "she goat"

/-! Num.15.22 Num.15.23 Num.15.24 Num.15.25 Num.15.26 Num.15.27 Num.15.28 Num.15.29 | moses israel | What does an ignorant sin require?
An unintentional failure by the assembly requires a calf and a buck goat. Moses distinguishes this from an individual’s offering. The classification can be recovered from which of the two offerings was prescribed. -/
theorem ignorantSin (rule : Talmud.Person → Talmud.Person → Bool → String)
    (case : ∀ b, rule Catalog.moses Catalog.israel b = ignorance b)
    (assembly : Bool) :
    rule Catalog.moses Catalog.israel assembly = "calf and buck goat" ↔ assembly = true := by
  rw [case]
  cases assembly <;> decide

/-! Num.15.32 Num.15.33 Num.15.34 Num.15.35 Num.15.36 | moses aaron israel | Why was the gatherer held in prison?
The man is brought to Moses and Aaron. Because the decision is pending, custody begins before the answer. Israel acts only after the answer. Custody and execution are different events. -/
theorem heldForWord (custody : Talmud.Person → Talmud.Person → Nat)
    (answer act : Talmud.Person → Nat)
    (wait : custody Catalog.moses Catalog.aaron < answer Catalog.moses)
    (later : answer Catalog.moses < act Catalog.israel) :
    act Catalog.israel - custody Catalog.moses Catalog.aaron ≥ 2 ∧ ¬ act Catalog.israel < answer Catalog.moses := by
  omega

/-! Num.15.37 Num.15.38 Num.15.39 Num.15.40 Num.15.41 | moses israel | What are the fringes for?
Moses gives Israel a visible reminder. Treat each step from seeing to remembering to acting as a separate premise. Under that chain a failure to act rules out a completed response to the reminder. -/
theorem fringes (seesFringeBy : Talmud.Person → Talmud.Person → Prop)
    (remember act : Talmud.Person → Prop)
    (one : seesFringeBy Catalog.moses Catalog.israel → remember Catalog.israel)
    (two : remember Catalog.israel → act Catalog.israel) :
    ¬ act Catalog.israel → ¬ seesFringeBy Catalog.moses Catalog.israel := by
  exact fun n s => n (two (one s))

/-! Num.16.1 Num.16.2 Num.16.3 Num.16.4 Num.16.5 Num.16.6 Num.16.7 Num.16.8 Num.16.9 Num.16.10 Num.16.11 Num.16.12 Num.16.13 Num.16.14 | korah izhar kohath levi dathan eliab-h0446h abiram on-h0203 peleth-h6431g reuben israel moses aaron | What does Core claim and what does Moses answer?
Core traces his line through Isaar and Caath to Levi. Dathan and Abiron are sons of Eliab, and Hon is a son of Pheleth. The claim that the congregation is holy does not identify the one chosen to approach. A distinction between Core’s group and Aaron matters in Moses’ proposed test. -/
theorem chosenNotClaimed (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.korah = Catalog.izhar ∧ father Catalog.izhar = Catalog.kohath ∧ father Catalog.kohath = Catalog.levi)
    (brothers : father Catalog.dathan = Catalog.«eliab-h0446h» ∧ father Catalog.abiram = Catalog.«eliab-h0446h»)
    (other : father Catalog.«on-h0203» = Catalog.«peleth-h6431g»)
    (house : Talmud.Person → Talmud.Person)
    (group : house Catalog.«on-h0203» = Catalog.reuben)
    (claim : Talmud.Person → Talmud.Person → Prop)
    (holy : claim Catalog.korah Catalog.israel)
    (test : Talmud.Person → Talmud.Person → Prop)
    (apart : test Catalog.moses Catalog.aaron ∧ ¬ test Catalog.moses Catalog.korah) :
    father (father (father Catalog.korah)) = Catalog.levi ∧ father Catalog.dathan = father Catalog.abiram ∧ father Catalog.«on-h0203» ≠ father Catalog.dathan ∧ house Catalog.«on-h0203» ≠ Catalog.levi ∧
    ¬ (claim Catalog.korah Catalog.israel → ∀ x, test Catalog.moses x ↔ test Catalog.moses Catalog.aaron) := by
  rw [line.1,line.2.1,line.2.2,brothers.1,brothers.2,other,group]
  exact ⟨rfl,rfl,by decide,by decide,fun h => apart.2 ((h holy _).2 apart.1)⟩

/-! Num.16.15 Num.16.16 Num.16.17 Num.16.18 Num.16.19 Num.16.20 | moses korah aaron | How many censers stand before the Lord?
Count the 250 censers in the company and Aaron’s one separately, following the wording given to Core. On that convention Aaron is outside the company count. -/
theorem censers (call : Talmud.Person → Talmud.Person → Nat)
    (company : call Catalog.moses Catalog.korah = 250)
    (alone : call Catalog.moses Catalog.aaron = 1) :
    call Catalog.moses Catalog.korah + call Catalog.moses Catalog.aaron = 251 ∧ call Catalog.moses Catalog.aaron < call Catalog.moses Catalog.korah := by
  omega

/-! Num.16.22 Num.16.23 Num.16.24 Num.16.25 Num.16.26 Num.16.27 Num.16.28 Num.16.29 Num.16.30 Num.16.31 Num.16.32 Num.16.33 Num.16.34 | moses israel korah dathan abiram | Does the judgment fall on all for one man’s sin?
Moses warns Israel away from the tents of Core, Dathan and Abiron. If the judgment in this episode is confined to the tents and even one person heeds the warning, it cannot strike every member of the community. -/
theorem separated (warn : Talmud.Person → Talmud.Person → List Talmud.Person)
    (order : warn Catalog.moses Catalog.israel = [Catalog.korah,Catalog.dathan,Catalog.abiram])
    (belongs : Talmud.Person → Talmud.Person → Prop)
    (near : Talmud.Person → Talmud.Person → Prop)
    (struck : Talmud.Person → Prop)
    (heeds : ∃ x, belongs x Catalog.israel ∧ ∀ p ∈ warn Catalog.moses Catalog.israel, ¬ near x p)
    (limit : ∀ x, struck x → ∃ p ∈ [Catalog.korah,Catalog.dathan,Catalog.abiram], near x p) :
    ¬ ∀ x, belongs x Catalog.israel → struck x := by
  rw [order] at heeds
  obtain ⟨x,h,k⟩ := heeds
  intro all
  obtain ⟨p,m,g⟩ := limit x (all _ h)
  exact k p m g

/-! Num.16.35 Num.16.36 Num.16.37 Num.16.38 Num.16.39 Num.16.40 | eleazar aaron moses korah israel | What becomes of the censers?
Moses has Eleazar, son of Aaron, take the censers for a covering of the altar. If each of the censers in Core’s company supplies a piece, the number of pieces preserves the number of censers. The result is a memorial to Israel. -/
theorem plates (father : Talmud.Person → Talmud.Person)
    (p : father Catalog.eleazar = Catalog.aaron)
    (instruct : Talmud.Person → Talmud.Person → Prop)
    (order : instruct Catalog.moses Catalog.eleazar)
    (censers plates : Talmud.Person → Nat)
    (count : censers Catalog.korah = 250)
    (each : plates Catalog.israel = censers Catalog.korah) :
    instruct Catalog.moses Catalog.eleazar ∧ father Catalog.eleazar ≠ Catalog.korah ∧ plates Catalog.israel = 250 := by
  rw [p,each,count]
  exact ⟨order,by decide,rfl⟩

/-! Num.16.41 Num.16.42 Num.16.43 Num.16.44 Num.16.45 Num.16.46 Num.16.47 Num.16.48 Num.16.49 Num.16.50 | moses aaron israel korah | How many died in the plague after Core?
Moses sends Aaron between the living and the dead. The 14,700 counted in this plague exclude the earlier deaths. Adding only the 250 incense bearers gives a lower bound for the combined losses. -/
theorem plague (send : Talmud.Person → Talmud.Person → Prop)
    (order : send Catalog.moses Catalog.aaron)
    (plague earlier : Talmud.Person → Nat)
    (report : plague Catalog.israel = 14700)
    (lower : 250 ≤ earlier Catalog.korah) :
    send Catalog.moses Catalog.aaron ∧ 14950 ≤ plague Catalog.israel + earlier Catalog.korah ∧ earlier Catalog.korah ≠ 0 := by
  exact ⟨order,by omega,by omega⟩

-- Whether a rod blossomed, for the twelve princes’ rods and Aaron’s.
def rods : List (String × Bool) := (List.replicate 12 ("prince", false)) ++ [("Aaron", true)]

/-! Num.17.1 Num.17.2 Num.17.3 Num.17.4 Num.17.5 Num.17.6 Num.17.7 Num.17.8 Num.17.9 Num.17.10 Num.17.11 Num.17.12 Num.17.13 | moses israel aaron tribe-levi levi | How many rods blossomed?
In Douay, Latin and Italian the twelve rods are counted besides Aaron’s. Hebrew and Russian describe his rod among the rods. Compare the two possible counts. On either count, if only Aaron’s bears almonds the number of flowering rods remains one. -/
theorem oneRod (showRods : Talmud.Person → Talmud.Person → Prop)
    (showed : showRods Catalog.moses Catalog.israel)
    (tribe : Talmud.Person → Catalog.Entry)
    (levite : tribe Catalog.aaron = Catalog.«tribe-levi»)
    (house : Catalog.Entry → Talmud.Person)
    (line : house Catalog.«tribe-levi» = Catalog.levi) :
    showRods Catalog.moses Catalog.israel ∧ house (tribe Catalog.aaron) = Catalog.levi ∧ rods.length = 13 ∧ rods.tail.length = 12 ∧
    (rods.filter Prod.snd).map Prod.fst = ["Aaron"] ∧ (rods.tail.filter Prod.snd).map Prod.fst = ["Aaron"] := by
  rw [levite,line]
  exact ⟨showed,rfl,by decide⟩

-- Who may approach: 2 for the priests, 1 for the Levites, 0 for a stranger.
def access (priest levite : Bool) : Nat := if priest then 2 else if levite then 1 else 0

/-! Num.18.1 Num.18.2 Num.18.3 Num.18.4 Num.18.5 Num.18.6 Num.18.7 Num.18.8 Num.18.9 Num.18.10 Num.18.11 Num.18.12 Num.18.13 Num.18.14 Num.18.15 Num.18.16 Num.18.17 Num.18.18 Num.18.19 Num.18.20 Num.18.21 Num.18.22 Num.18.23 | levi aaron israel tribe-levi | Who may come near the vessels of the sanctuary?
The Levites assist Aaron in the service assigned for Israel. The passage still bars a Levite helper from the priestly vessels. In the three-level model that highest access requires priestly status. -/
theorem vessels (help : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (work : help Catalog.levi Catalog.aaron Catalog.israel)
    (member : Talmud.Person → Catalog.Entry → Bool)
    (enrolled : member Catalog.levi Catalog.«tribe-levi» = true)
    (priest : Bool) :
    help Catalog.levi Catalog.aaron Catalog.israel ∧ access false (member Catalog.levi Catalog.«tribe-levi») = 1 ∧ (access priest true = 2 ↔ priest = true) := by
  rw [enrolled]
  exact ⟨work,rfl,by cases priest <;> decide⟩

-- Who may eat: most holy things are for males in the sanctuary; firstfruits for the clean of the house.
def mayEat (mostHoly male clean : Bool) : Bool := if mostHoly then male else clean

/-! Num.18.9 Num.18.10 Num.18.11 Num.18.12 Num.18.13 Num.18.14 Num.18.15 Num.18.16 Num.18.17 Num.18.18 Num.18.19 | israel aaron | Who in the priest’s house may eat?
Among the offerings of Israel the firstfruits are distinguished from the most holy offerings. Within the stated model a clean daughter may eat the former and is excluded from the latter. -/
theorem daughter (offer : Talmud.Person → Talmud.Person → Prop)
    (gift : offer Catalog.israel Catalog.aaron)
    (mostHoly : Bool) :
    offer Catalog.israel Catalog.aaron ∧ mayEat mostHoly false true = true ↔ mostHoly = false := by
  simp [gift]
  cases mostHoly <;> decide

/-! Num.18.16 Num.3.47 |  | How many obols is a firstborn’s redemption?
A firstborn is redeemed after one month for five sicles, and a sicle is twenty obols. The redemption is a hundred obols. -/
theorem redemption : 5 * 20 = 100 := rfl

/-! Num.18.20 Num.18.21 Num.18.22 Num.18.23 Num.18.24 Num.18.25 Num.18.26 Num.18.27 Num.18.28 Num.18.29 Num.18.30 Num.18.31 Num.18.32 | israel levi moses aaron | What part of the harvest reaches the priest?
Moses directs the Levites to give a tenth of the tithe they receive from Israel. With a harvest measured in whole hundreds of the chosen unit, Aaron’s share is exactly one hundredth. -/
theorem tithes (amount : Talmud.Person → Nat)
    (full : amount Catalog.israel % 100 = 0)
    (share : Talmud.Person → Talmud.Person → Nat)
    (tithe : amount Catalog.levi = amount Catalog.israel / 10)
    (rule : share Catalog.moses Catalog.aaron = amount Catalog.levi / 10) :
    100 * share Catalog.moses Catalog.aaron = amount Catalog.israel ∧ share Catalog.moses Catalog.aaron = amount Catalog.israel / 100 := by
  omega

end Bible.NumbersRebellion
