import Bible.Catalog

namespace Bible.NumbersCensus

-- The twelve tribes as counted in the desert of Sinai, in the order of Numbers 1.
def sinai : List (String × Nat) :=
  [("Ruben", 46500), ("Simeon", 59300), ("Gad", 45650), ("Juda", 74600),
   ("Issachar", 54400), ("Zabulon", 57400), ("Ephraim", 40500), ("Manasses", 32200),
   ("Benjamin", 35400), ("Dan", 62700), ("Aser", 41500), ("Nephtali", 53400)]

-- The same tribes as counted in the plains of Moab, in the order of Numbers 26.
def moab : List (String × Nat) :=
  [("Ruben", 43730), ("Simeon", 22200), ("Gad", 40500), ("Juda", 76500),
   ("Issachar", 64300), ("Zabulon", 60500), ("Manasses", 52700), ("Ephraim", 32500),
   ("Benjamin", 45600), ("Dan", 64400), ("Aser", 53400), ("Nephtali", 45400)]

-- The count of a tribe in a census, zero if it is not listed.
def count (census : List (String × Nat)) (tribe : String) : Nat :=
  ((census.find? (·.1 == tribe)).map (·.2)).getD 0

-- The four camps of Numbers 2, east, south, west and north, each with its three tribes.
def camps : List (List String) :=
  [["Juda", "Issachar", "Zabulon"], ["Ruben", "Simeon", "Gad"],
   ["Ephraim", "Manasses", "Benjamin"], ["Dan", "Aser", "Nephtali"]]

-- The tribes of the twelve princes in the order of their days in Numbers 7.
def princesDays : List String :=
  ["Juda", "Issachar", "Zabulon", "Ruben", "Simeon", "Gad",
   "Ephraim", "Manasses", "Benjamin", "Dan", "Aser", "Nephtali"]

/-! Num.1.1 Num.1.2 Num.1.3 Num.1.4 Num.1.5 Num.1.6 Num.1.7 Num.1.8 Num.1.9 Num.1.10 Num.1.11 Num.1.12 Num.1.13 Num.1.14 Num.1.15 Num.1.16 Num.1.17 Num.1.18 Num.1.19 Num.1.20 Num.1.21 Num.1.22 Num.1.23 Num.1.24 Num.1.25 Num.1.26 Num.1.27 Num.1.28 Num.1.29 Num.1.30 Num.1.31 Num.1.32 Num.1.33 Num.1.34 Num.1.35 Num.1.36 Num.1.37 Num.1.38 Num.1.39 Num.1.40 Num.1.41 Num.1.42 Num.1.43 Num.1.44 Num.1.45 Num.1.46 | moses aaron israel sinai-wilderness egypt reuben simeon gad judah issachar zebulun ephraim manasseh benjamin dan asher naphtali | Do the twelve tribal counts add up to the stated total?
In the wilderness of Sinai, after the departure from Egypt, Moses and Aaron enumerate Israel. Pair the twelve named census divisions in verse order with their counts. The resulting list covers each division once and sums to 603,550. Dan uses the joint entry for the tribe and its territory. -/
theorem firstCensus (number : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (counted : number Catalog.moses Catalog.aaron Catalog.israel Catalog.«sinai-wilderness»)
    (fromLand : Talmud.Person → Catalog.Entry)
    (origin : fromLand Catalog.israel = Catalog.egypt)
    (heads : List (Sum Talmud.Person Catalog.Entry))
    (order : heads = [.inl Catalog.reuben,.inl Catalog.simeon,.inl Catalog.gad,.inl Catalog.judah,.inl Catalog.issachar,.inl Catalog.zebulun,.inl Catalog.ephraim,.inl Catalog.manasseh,.inl Catalog.benjamin,.inr Catalog.dan,.inl Catalog.asher,.inl Catalog.naphtali]) :
    let roll := heads.zip (sinai.map Prod.snd)
    number Catalog.moses Catalog.aaron Catalog.israel Catalog.«sinai-wilderness» ∧ fromLand Catalog.israel ≠ Catalog.«sinai-wilderness» ∧
    (roll.map Prod.fst).Nodup ∧ roll.length = 12 ∧ (roll.map Prod.snd).sum = 603550 := by
  rw [order,origin]
  exact ⟨counted,by decide⟩

/-! Gen.35.23 Gen.35.24 Gen.35.25 Gen.35.26 Num.1.47 Num.1.48 Num.1.49 Num.1.50 Num.1.51 Num.1.52 Num.1.53 Num.1.54 | moses israel reuben simeon gad judah issachar zebulun ephraim manasseh benjamin dan asher naphtali tribe-levi levi joseph | How are there still twelve tribes without Levi?
The Levites “were not numbered with them,” but appointed over the tabernacle. Joseph is counted as two tribes, Ephraim and Manasses. Removing Levi and Joseph from Jacob’s twelve sons and adding Joseph’s two sons leaves twelve. -/
theorem twelveWithoutLevi (counted : Talmud.Person → Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (list : counted Catalog.moses Catalog.israel = [.inl Catalog.reuben,.inl Catalog.simeon,.inl Catalog.gad,.inl Catalog.judah,.inl Catalog.issachar,.inl Catalog.zebulun,.inl Catalog.ephraim,.inl Catalog.manasseh,.inl Catalog.benjamin,.inr Catalog.dan,.inl Catalog.asher,.inl Catalog.naphtali])
    (care : Catalog.Entry → String)
    (tabernacle : care Catalog.«tribe-levi» = "tent") :
    let heads := counted Catalog.moses Catalog.israel
    heads.length = 12 - 2 + 2 ∧ .inl Catalog.levi ∉ heads ∧ .inl Catalog.joseph ∉ heads ∧ .inl Catalog.ephraim ∈ heads ∧ .inl Catalog.manasseh ∈ heads ∧ care Catalog.«tribe-levi» = "tent" := by
  rw [list,tabernacle]
  decide

/-! Num.2.1 Num.2.2 Num.2.3 Num.2.4 Num.2.5 Num.2.6 Num.2.7 Num.2.8 Num.2.9 Num.2.10 Num.2.11 Num.2.12 Num.2.13 Num.2.14 Num.2.15 Num.2.16 Num.2.17 Num.2.18 Num.2.19 Num.2.20 Num.2.21 Num.2.22 Num.2.23 Num.2.24 Num.2.25 Num.2.26 Num.2.27 Num.2.28 Num.2.29 Num.2.30 Num.2.31 Num.2.32 Num.2.33 Num.2.34 | moses aaron israel judah issachar zebulun reuben simeon gad ephraim manasseh benjamin dan asher naphtali | Do the four camps add up to the census?
Juda’s camp on the east numbers 186,400, Ruben’s on the south 151,450, Ephraim’s on the west 108,100 and Dan’s on the north 157,600. Each camp total is the sum of its three tribes as counted in Numbers 1. The four together give 603,550 again. -/
theorem campTotals (group : Talmud.Person → Talmud.Person → Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (order : group Catalog.moses Catalog.aaron Catalog.israel = [.inl Catalog.judah,.inl Catalog.issachar,.inl Catalog.zebulun,.inl Catalog.reuben,.inl Catalog.simeon,.inl Catalog.gad,.inl Catalog.ephraim,.inl Catalog.manasseh,.inl Catalog.benjamin,.inr Catalog.dan,.inl Catalog.asher,.inl Catalog.naphtali]) :
    (group Catalog.moses Catalog.aaron Catalog.israel).length = camps.flatten.length ∧
    camps.map (fun c => (c.map (count sinai)).sum) = [186400,151450,108100,157600] ∧
    [186400,151450,108100,157600].sum = 603550 := by
  rw [order]
  decide

/-! Num.1.5 Num.1.6 Num.1.7 Num.1.8 Num.1.9 Num.1.10 Num.1.11 Num.1.12 Num.1.13 Num.1.14 Num.1.15 Num.1.20 Num.1.21 Num.1.22 Num.1.23 Num.1.24 Num.1.25 Num.1.26 Num.1.27 Num.1.28 Num.1.29 Num.1.30 Num.1.31 Num.1.32 Num.1.33 Num.1.34 Num.1.35 Num.1.36 Num.1.37 Num.1.38 Num.1.39 Num.1.40 Num.1.41 Num.1.42 Num.1.43 Num.1.44 Num.1.45 Num.1.46 Num.2.3 Num.2.4 Num.2.5 Num.2.6 Num.2.7 Num.2.8 Num.2.9 Num.2.10 Num.2.11 Num.2.12 Num.2.13 Num.2.14 Num.2.15 Num.2.16 Num.2.17 Num.2.18 Num.2.19 Num.2.20 Num.2.21 Num.2.22 Num.2.23 Num.2.24 Num.2.25 Num.2.26 Num.2.27 Num.2.28 Num.2.29 Num.2.30 Num.2.31 Num.2.32 Num.2.33 Num.2.34 | judah issachar zebulun reuben simeon gad ephraim manasseh benjamin dan asher naphtali | Does every tribe camp exactly once?
The four divisions move the first two groups of three in front of one another. The last two groups stay in their census order. Check both the permutation of the labels and the absence of a repeated tribal key. -/
theorem campsCoverCensus (camp roll : List (Sum Talmud.Person Catalog.Entry))
    (a : camp = [.inl Catalog.judah,.inl Catalog.issachar,.inl Catalog.zebulun,.inl Catalog.reuben,.inl Catalog.simeon,.inl Catalog.gad,.inl Catalog.ephraim,.inl Catalog.manasseh,.inl Catalog.benjamin,.inr Catalog.dan,.inl Catalog.asher,.inl Catalog.naphtali])
    (b : roll = [.inl Catalog.reuben,.inl Catalog.simeon,.inl Catalog.gad,.inl Catalog.judah,.inl Catalog.issachar,.inl Catalog.zebulun,.inl Catalog.ephraim,.inl Catalog.manasseh,.inl Catalog.benjamin,.inr Catalog.dan,.inl Catalog.asher,.inl Catalog.naphtali]) :
    camp.Perm roll ∧ camp.Nodup ∧ camps.flatten.Perm (sinai.map Prod.fst) := by
  rw [a,b]
  decide

/-! Num.3.1 Num.3.2 Num.3.3 Num.3.4 | moses sinai aaron nadab abihu eleazar ithamar sinai-wilderness | How many sons of Aaron remain in the priesthood?
The account connects the speech to Moses at Sinai with Aaron’s four sons. After the deaths of Nadab and Abiu in the wilderness, the remaining pair serves before Aaron. -/
theorem aaronsSons (speech : Talmud.Person → Catalog.Entry)
    (site : speech Catalog.moses = Catalog.sinai)
    (sons : Talmud.Person → List Talmud.Person)
    (family : sons Catalog.aaron = [Catalog.nadab,Catalog.abihu,Catalog.eleazar,Catalog.ithamar])
    (dead : Catalog.Entry → List Talmud.Person)
    (loss : dead Catalog.«sinai-wilderness» = [Catalog.nadab,Catalog.abihu]) :
    speech Catalog.moses ≠ Catalog.«sinai-wilderness» ∧ (sons Catalog.aaron).filter (fun p => p ∉ dead Catalog.«sinai-wilderness») = [Catalog.eleazar,Catalog.ithamar] := by
  rw [site,family,loss]
  decide

/-! Num.3.5 Num.3.6 Num.3.7 Num.3.8 Num.3.9 Num.3.10 Num.3.11 Num.3.12 Num.3.13 Num.3.14 Num.3.15 Num.3.16 Num.3.17 Num.3.18 Num.3.19 Num.3.20 Num.3.21 Num.3.22 Num.3.23 Num.3.24 Num.3.25 Num.3.26 Num.3.27 Num.3.28 Num.3.29 Num.3.30 Num.3.31 Num.3.32 Num.3.33 Num.3.34 Num.3.35 Num.3.36 Num.3.37 Num.3.38 Num.3.39 Num.3.40 Num.3.41 Num.3.42 Num.3.43 Num.3.44 Num.3.45 | levi gershon kohath merari moses aaron tribe-levi | Do the Levite clans add up to the stated total?
The numbers for the families of Gerson, Caath and Merari total 22,300. Compare the stated total of 22,000. The difference of 300 is a separate issue from the excess of Israel’s firstborn over the stated total. -/
theorem levitesTotal (clans : Talmud.Person → List (Talmud.Person × Nat))
    (parts : clans Catalog.levi = [(Catalog.gershon,7500),(Catalog.kohath,8600),(Catalog.merari,6200)])
    (recorded : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (sum : recorded Catalog.moses Catalog.aaron Catalog.«tribe-levi» = 22000) :
    (clans Catalog.levi).map Prod.fst = [Catalog.gershon,Catalog.kohath,Catalog.merari] ∧ ((clans Catalog.levi).map Prod.snd).sum = recorded Catalog.moses Catalog.aaron Catalog.«tribe-levi» + 300 := by
  rw [parts,sum]
  decide

/-! Num.3.40 Num.3.41 Num.3.42 Num.3.43 Num.3.44 Num.3.45 Num.3.46 Num.3.47 Num.3.48 Num.3.49 Num.3.50 Num.3.51 | israel levi moses aaron | How much ransom is paid for the excess firstborn?
The firstborn number 22,273 and the Levites 22,000. The 273 above the Levites are redeemed at five sicles a head, which gives the stated 1,365 sicles. A sicle is twenty obols, so that is 27,300 obols. -/
theorem ransom (total : Talmud.Person → Nat)
    (first : total Catalog.israel = 22273)
    (sub : total Catalog.levi = 22000)
    (payment : Talmud.Person → Talmud.Person → Nat)
    (five : payment Catalog.moses Catalog.aaron = (total Catalog.israel - total Catalog.levi) * 5) :
    total Catalog.israel - total Catalog.levi = 273 ∧ payment Catalog.moses Catalog.aaron = 1365 ∧ payment Catalog.moses Catalog.aaron * 20 = 27300 := by
  omega

/-! Num.4.1 Num.4.2 Num.4.3 Num.4.4 Num.4.5 Num.4.6 Num.4.7 Num.4.8 Num.4.9 Num.4.10 Num.4.11 Num.4.12 Num.4.13 Num.4.14 Num.4.15 Num.4.16 Num.4.17 Num.4.18 Num.4.19 Num.4.20 Num.4.21 Num.4.22 Num.4.23 Num.4.24 Num.4.25 Num.4.26 Num.4.27 Num.4.28 Num.4.29 Num.4.30 Num.4.31 Num.4.32 Num.4.33 Num.4.34 Num.4.35 Num.4.36 Num.4.37 Num.4.38 Num.4.39 Num.4.40 Num.4.41 Num.4.42 Num.4.43 Num.4.44 Num.4.45 Num.4.46 Num.4.47 Num.4.48 Num.4.49 | moses aaron levi kohath gershon merari eleazar ithamar | Do the working Levites add up?
Of those from thirty to fifty years old, Caath has 2,750, Gerson 2,630 and Merari 3,200. The total of 8,580 is the sum of the three. The years of service are the twenty from thirty to fifty. -/
theorem workingLevites (recorded : Talmud.Person → Talmud.Person → Talmud.Person → List (Talmud.Person × Nat))
    (work : recorded Catalog.moses Catalog.aaron Catalog.levi = [(Catalog.kohath,2750),(Catalog.gershon,2630),(Catalog.merari,3200)])
    (supervise : Talmud.Person → Talmud.Person)
    (one : supervise Catalog.kohath = Catalog.eleazar)
    (two : supervise Catalog.gershon = Catalog.ithamar)
    (three : supervise Catalog.merari = Catalog.ithamar) :
    ((recorded Catalog.moses Catalog.aaron Catalog.levi).map Prod.snd).sum = 8580 ∧ supervise Catalog.gershon = supervise Catalog.merari ∧ supervise Catalog.kohath ≠ supervise Catalog.merari ∧ 50 - 30 = 20 := by
  rw [work,one,two,three]
  decide

/-! Num.4.15 Num.7.1 Num.7.2 Num.7.3 Num.7.4 Num.7.5 Num.7.6 Num.7.7 Num.7.8 Num.7.9 | moses levi gershon merari kohath ithamar | How are the wagons and oxen shared out?
The princes give six wagons and twelve oxen, one wagon for two princes. Gerson receives two wagons and four oxen, Merari four wagons and eight oxen. Caath receives none, because its sons carry on their shoulders. Every wagon has two oxen and nothing is left over. -/
theorem wagons (gift : Talmud.Person → Talmud.Person → Talmud.Person → Nat × Nat)
    (first : gift Catalog.moses Catalog.levi Catalog.gershon = (2,4))
    (second : gift Catalog.moses Catalog.levi Catalog.merari = (4,8))
    (third : gift Catalog.moses Catalog.levi Catalog.kohath = (0,0))
    (overseer : Talmud.Person → Talmud.Person)
    (g : overseer Catalog.gershon = Catalog.ithamar)
    (m : overseer Catalog.merari = Catalog.ithamar) :
    let teams := [Catalog.gershon,Catalog.merari,Catalog.kohath].map (gift Catalog.moses Catalog.levi)
    (teams.map Prod.fst).sum = 6 ∧ (teams.map Prod.snd).sum = 12 ∧ (∀ t ∈ teams, t.2 = 2 * t.1) ∧ overseer Catalog.gershon = overseer Catalog.merari := by
  simp only [List.map_cons,List.map_nil,first,second,third,g,m]
  decide

/-! Num.2.3 Num.2.4 Num.2.5 Num.2.6 Num.2.7 Num.2.8 Num.2.9 Num.2.10 Num.2.11 Num.2.12 Num.2.13 Num.2.14 Num.2.15 Num.2.16 Num.2.17 Num.2.18 Num.2.19 Num.2.20 Num.2.21 Num.2.22 Num.2.23 Num.2.24 Num.2.25 Num.2.26 Num.2.27 Num.2.28 Num.2.29 Num.2.30 Num.2.31 Num.7.10 Num.7.11 Num.7.12 Num.7.13 Num.7.14 Num.7.15 Num.7.16 Num.7.17 Num.7.18 Num.7.19 Num.7.20 Num.7.21 Num.7.22 Num.7.23 Num.7.24 Num.7.25 Num.7.26 Num.7.27 Num.7.28 Num.7.29 Num.7.30 Num.7.31 Num.7.32 Num.7.33 Num.7.34 Num.7.35 Num.7.36 Num.7.37 Num.7.38 Num.7.39 Num.7.40 Num.7.41 Num.7.42 Num.7.43 Num.7.44 Num.7.45 Num.7.46 Num.7.47 Num.7.48 Num.7.49 Num.7.50 Num.7.51 Num.7.52 Num.7.53 Num.7.54 Num.7.55 Num.7.56 Num.7.57 Num.7.58 Num.7.59 Num.7.60 Num.7.61 Num.7.62 Num.7.63 Num.7.64 Num.7.65 Num.7.66 Num.7.67 Num.7.68 Num.7.69 Num.7.70 Num.7.71 Num.7.72 Num.7.73 Num.7.74 Num.7.75 Num.7.76 Num.7.77 Num.7.78 Num.7.79 Num.7.80 Num.7.81 Num.7.82 Num.7.83 | nahshon nethanel eliab-h0446g elizur shelumiel eliasaph elishama gamaliel abidan ahiezer pagiel ahira | In which order do the princes bring their gifts?
The recorded order of the offerings is the camp order. The list of twelve princes in that order also gives each of them exactly one day. The first and last princes are Nahasson and Ahira. -/
theorem princesFollowCamps (princes : List Talmud.Person)
    (roll : princes = [Catalog.nahshon,Catalog.nethanel,Catalog.«eliab-h0446g»,Catalog.elizur,Catalog.shelumiel,Catalog.eliasaph,Catalog.elishama,Catalog.gamaliel,Catalog.abidan,Catalog.ahiezer,Catalog.pagiel,Catalog.ahira]) :
    princesDays = camps.flatten ∧ princes.Nodup ∧ princes.length = princesDays.length ∧ princes.head? = some Catalog.nahshon ∧ princes.getLast? = some Catalog.ahira := by
  rw [roll]
  decide

/-! Num.7.84 Num.7.85 Num.7.86 Num.7.87 Num.7.88 Num.7.13 Num.7.14 Num.7.15 Num.7.16 Num.7.17 | israel nahshon amminadab | Do the totals of the dedication match each day’s gift?
Israel’s twelve daily gifts follow the quantities in the first gift of Nahasson son of Aminadab. Sum the weights of the silver vessels and gold mortars separately. Each day brings two oxen and five of each smaller kind named in the peace offering. -/
theorem dedication (first : Talmud.Person → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (prince : first Catalog.israel = Catalog.nahshon)
    (parent : father Catalog.nahshon = Catalog.amminadab)
    (gifts : List (Nat × Nat))
    (daily : gifts = List.replicate 12 (130+70,10)) :
    father (first Catalog.israel) = Catalog.amminadab ∧ (gifts.map Prod.fst).sum = 2400 ∧ (gifts.map Prod.snd).sum = 120 ∧ gifts.length * 2 = 24 ∧ gifts.length * 5 = 60 := by
  rw [prince,parent,daily]
  decide

/-! Num.1.46 Num.26.1 Num.26.2 Num.26.3 Num.26.4 Num.26.5 Num.26.6 Num.26.7 Num.26.8 Num.26.9 Num.26.10 Num.26.11 Num.26.12 Num.26.13 Num.26.14 Num.26.15 Num.26.16 Num.26.17 Num.26.18 Num.26.19 Num.26.20 Num.26.21 Num.26.22 Num.26.23 Num.26.24 Num.26.25 Num.26.26 Num.26.27 Num.26.28 Num.26.29 Num.26.30 Num.26.31 Num.26.32 Num.26.33 Num.26.34 Num.26.35 Num.26.36 Num.26.37 Num.26.38 Num.26.39 Num.26.40 Num.26.41 Num.26.42 Num.26.43 Num.26.44 Num.26.45 Num.26.46 Num.26.47 Num.26.48 Num.26.49 Num.26.50 Num.26.51 Num.26.52 Num.26.53 Num.26.55 Num.26.56 Num.26.57 Num.26.58 Num.26.59 Num.26.60 Num.26.61 Num.26.62 | moses eleazar israel reuben simeon gad judah issachar zebulun manasseh ephraim benjamin dan asher naphtali joseph | Do the tribes of the second census add up?
The twelve divisions in the plains of Moab include both sons of Joseph. The order of Manasses and Ephraim is reversed from the first census. The drop in the total is 1,820. -/
theorem secondCensus (atMoab : Talmud.Person → Talmud.Person → Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (order : atMoab Catalog.moses Catalog.eleazar Catalog.israel = [.inl Catalog.reuben,.inl Catalog.simeon,.inl Catalog.gad,.inl Catalog.judah,.inl Catalog.issachar,.inl Catalog.zebulun,.inl Catalog.manasseh,.inl Catalog.ephraim,.inl Catalog.benjamin,.inr Catalog.dan,.inl Catalog.asher,.inl Catalog.naphtali])
    (sons : Talmud.Person → List Talmud.Person)
    (two : sons Catalog.joseph = [Catalog.manasseh,Catalog.ephraim]) :
    let roll := atMoab Catalog.moses Catalog.eleazar Catalog.israel
    ((roll.drop 6).take 2) = (sons Catalog.joseph).map Sum.inl ∧ roll.Nodup ∧ roll.length = moab.length ∧
    (moab.map Prod.snd).sum = 601730 ∧ (sinai.map Prod.snd).sum - (moab.map Prod.snd).sum = 1820 := by
  rw [order,two]
  decide

/-! Num.26.12 Num.26.13 Num.26.14 Num.1.22 Num.1.23 Num.25.14 | zimri-h2174g salu tribe-simeon simeon | Which tribe lost the most between the two counts?
Simeon’s loss of 37,100 exceeds every other decline. Zambri son of Salu is assigned to that tribe. The two counts alone cannot tell how much of the decline came from the episode at Phogor. -/
theorem simeonLost (tribe : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (line : father Catalog.«zimri-h2174g» = Catalog.salu)
    (origin : tribe Catalog.«zimri-h2174g» = Catalog.«tribe-simeon»)
    (house : tribe Catalog.simeon = Catalog.«tribe-simeon») :
    father Catalog.«zimri-h2174g» = Catalog.salu ∧ tribe Catalog.«zimri-h2174g» = tribe Catalog.simeon ∧ count sinai "Simeon" - count moab "Simeon" = 37100 ∧
    ∀ t ∈ sinai.map Prod.fst, t ≠ "Simeon" → count sinai t - count moab t < 37100 := by
  rw [origin,house]
  exact ⟨line,by decide⟩

/-! Num.3.39 Num.26.57 Num.26.58 Num.26.59 Num.26.60 Num.26.61 Num.26.62 Num.26.63 Num.26.64 Num.26.65 | levi sinai-wilderness moab-plains israel | Did the Levites grow between the two counts?
The Levites from one month upward were 22,000 at Sinai and 23,000 in Moab, a gain of a thousand. In both counts they were not reckoned with the children of Israel. -/
theorem levitesGrew (tally : Talmud.Person → Catalog.Entry → Nat)
    (old : tally Catalog.levi Catalog.«sinai-wilderness» = 22000)
    (new : tally Catalog.levi Catalog.«moab-plains» = 23000)
    (other : Talmud.Person → Talmud.Person → Prop)
    (apart : other Catalog.levi Catalog.israel) :
    other Catalog.levi Catalog.israel ∧ tally Catalog.levi Catalog.«moab-plains» - tally Catalog.levi Catalog.«sinai-wilderness» = 1000 ∧ tally Catalog.levi Catalog.«sinai-wilderness» < tally Catalog.levi Catalog.«moab-plains» := by
  exact ⟨apart,by omega,by omega⟩

/-! Num.28.1 Num.28.2 Num.28.3 Num.28.4 Num.28.5 Num.28.6 Num.28.7 Num.28.8 | moses israel sinai holy-place | How many lambs does the continual holocaust need in a week?
Moses tells Israel the regular offering established at Sinai. Each lamb requires a quarter hin in the sanctuary. Over two days the four quarters make one hin, and over a week the two daily lambs total fourteen. -/
theorem continual (give : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (lambs : give Catalog.moses Catalog.israel Catalog.sinai = 2)
    (quarters : Catalog.Entry → Nat)
    (wine : quarters Catalog.«holy-place» = give Catalog.moses Catalog.israel Catalog.sinai) :
    7 * give Catalog.moses Catalog.israel Catalog.sinai = 14 ∧ 2 * quarters Catalog.«holy-place» = 4 ∧ (2 * quarters Catalog.«holy-place») / 4 = 1 := by
  omega

/-! Num.28.9 Num.28.10 Num.28.11 Num.28.12 Num.28.13 Num.28.14 |  | What does a sabbath add to the daily offering?
The sabbath adds two lambs to the perpetual holocaust, so four lambs are offered that day. -/
theorem sabbathLambs : 2 + 2 = 4 := rfl

/-! Num.28.11 Num.28.12 Num.28.13 Num.28.16 Num.28.17 Num.28.18 Num.28.19 Num.28.20 Num.28.21 Num.28.22 Num.28.23 Num.28.24 Num.28.25 Num.28.27 Num.28.28 Num.28.29 Num.28.30 Num.28.31 Num.29.2 Num.29.3 Num.29.4 Num.29.5 Num.29.6 Num.29.7 Num.29.8 Num.29.9 Num.29.10 Num.29.11 |  | How much flour do the festival holocausts need?
A calf takes three tenths of flour, a ram two tenths and a lamb one tenth. The new moon, the unleavened bread and the firstfruits each offer two calves, one ram and seven lambs, which take fifteen tenths. The seventh month’s first and tenth days have one calf, which takes twelve tenths. -/
theorem flour : 2 * 3 + 1 * 2 + 7 * 1 = 15 ∧ 1 * 3 + 1 * 2 + 7 * 1 = 12 := by decide

/-! Num.28.16 Num.28.17 Num.28.18 Num.28.19 Num.28.20 Num.28.21 Num.28.22 Num.28.23 Num.28.24 Num.28.25 |  | How many animals are offered during the unleavened bread?
Each of the seven days brings two calves, one ram, seven lambs and a goat. Over the week that is fourteen calves, seven rams, forty-nine lambs and seven goats. -/
theorem unleavenedWeek : (7 * 2, 7 * 1, 7 * 7, 7 * 1) = (14, 7, 49, 7) := rfl

-- The calves of the seven days of Tabernacles, from thirteen down to seven.
def tabernaclesCalves : List Nat := [13, 12, 11, 10, 9, 8, 7]

/-! Num.29.12 Num.29.13 Num.29.14 Num.29.15 Num.29.16 Num.29.17 Num.29.18 Num.29.19 Num.29.20 Num.29.21 Num.29.22 Num.29.23 Num.29.24 Num.29.25 Num.29.26 Num.29.27 Num.29.28 Num.29.29 Num.29.30 Num.29.32 Num.29.33 Num.29.34 Num.29.35 Num.29.36 Num.29.37 Num.29.38 Num.29.39 |  | How many calves are offered at Tabernacles?
The calves fall by one each day, from thirteen on the first day to seven on the seventh. Together that is seventy. With two rams and fourteen lambs a day, the week has fourteen rams and ninety-eight lambs. The eighth day adds one calf, one ram and seven lambs. -/
theorem tabernacles :
    tabernaclesCalves.sum = 70 ∧ tabernaclesCalves = (List.range 7).map (13 - ·) ∧
      7 * 2 = 14 ∧ 7 * 14 = 98 ∧ tabernaclesCalves.sum + 1 = 71 := by
  decide

/-! Num.31.1 Num.31.2 Num.31.3 Num.31.4 Num.31.5 Num.31.6 Num.31.7 Num.31.8 Num.31.9 Num.31.10 Num.31.11 Num.31.12 Num.31.13 Num.31.14 Num.31.15 Num.31.17 Num.31.19 Num.31.21 Num.31.24 Num.31.25 Num.31.26 | moses phinehas eleazar balaam beor israel midian evi rekem-h7552g zur-h6698h hur-h2354h reba | How many men went to war against Madian?
The twelve thousand are drawn from Israel’s tribes. Moses sends Phinees son of Eleazar. Count separately the five named rulers of Madian and Balaam son of Beor, mentioned after them. -/
theorem midianArmy (send : Talmud.Person → Talmud.Person → Prop)
    (priest : send Catalog.moses Catalog.phinehas)
    (father : Talmud.Person → Talmud.Person)
    (one : father Catalog.phinehas = Catalog.eleazar)
    (two : father Catalog.balaam = Catalog.beor)
    (forces : Talmud.Person → Nat)
    (twelve : forces Catalog.israel = 12 * 1000)
    (kings : Catalog.Entry → List Talmud.Person)
    (five : kings Catalog.midian = [Catalog.evi,Catalog.«rekem-h7552g»,Catalog.«zur-h6698h»,Catalog.«hur-h2354h»,Catalog.reba]) :
    forces Catalog.israel = 12000 ∧ send Catalog.moses Catalog.phinehas ∧ father Catalog.phinehas ≠ father Catalog.balaam ∧ (kings Catalog.midian ++ [Catalog.balaam]).Nodup ∧ (kings Catalog.midian).length = 5 := by
  rw [twelve,one,two,five]
  exact ⟨rfl,priest,by decide⟩

-- The spoil of Numbers 31: sheep, oxen, asses and persons.
def spoil : List Nat := [675000, 72000, 61000, 32000]

/-! Num.31.25 Num.31.26 Num.31.27 Num.31.28 Num.31.29 Num.31.30 Num.31.31 Num.31.32 Num.31.33 Num.31.34 Num.31.35 Num.31.36 Num.31.37 Num.31.38 Num.31.39 Num.31.40 Num.31.41 Num.31.42 Num.31.43 Num.31.44 Num.31.45 Num.31.46 Num.31.47 | moses eleazar israel levi | Do the shares of the spoil match the stated numbers?
Moses and Eleazar divide the stated amounts between the fighters and the rest of Israel. Compare the tribute from the first half with the Levites’ share from the other half. Each category divides exactly and the second amount is ten times the first. -/
theorem spoilShares (share : Talmud.Person → Talmud.Person → List Nat)
    (priest : share Catalog.moses Catalog.eleazar = spoil.map (· / 2 / 500))
    (levites : share Catalog.israel Catalog.levi = spoil.map (· / 2 / 50)) :
    spoil.map (· / 2) = [337500,36000,30500,16000] ∧ share Catalog.moses Catalog.eleazar = [675,72,61,32] ∧ share Catalog.israel Catalog.levi = (share Catalog.moses Catalog.eleazar).map (· * 10) ∧ spoil.all (· % 1000 = 0) = true := by
  rw [priest,levites]
  decide

/-! Num.31.48 Num.31.49 Num.31.50 Num.31.51 Num.31.52 Num.31.53 Num.31.54 | israel moses eleazar | Was any fighting man lost?
The officers reckoned the men under them, “and not so much as one was wanting.” Twelve thousand went out and twelve thousand were counted, so none was missing. They brought 16,750 sicles of gold as a memorial. -/
theorem noneWanting (reported : Talmud.Person → Talmud.Person → Nat)
    (missing : 12000 - reported Catalog.israel Catalog.moses = 0)
    (noMore : reported Catalog.israel Catalog.moses ≤ 12000)
    (received : Talmud.Person → Talmud.Person → Nat)
    (gift : received Catalog.moses Catalog.eleazar = 16750) :
    reported Catalog.israel Catalog.moses = 12000 ∧ received Catalog.moses Catalog.eleazar = 16750 := by
  omega

end Bible.NumbersCensus
