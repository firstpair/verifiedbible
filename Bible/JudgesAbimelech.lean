import Bible.Catalog

namespace Bible.JudgesAbimelech

-- The trees offered the kingship in Joatham's parable, with the reason each refused.
def offered : List String := ["olive", "fig", "vine", "bramble"]

-- The minor judges of Judges 10 and 12 with their years.
def minorJudges : List (String × Nat) := [("Thola", 23), ("Jair", 22), ("Jephte", 6), ("Abesan", 7), ("Ahialon", 10), ("Abdon", 8)]

/-! Jdg.9.1 Jdg.9.2 Jdg.9.3 | shechem gideon abimelech | What did Abimelech ask Sichem?
Abimelech appeals to his mother’s family in Sichem. In the two alternatives he presents, choosing one man instead of Gideon’s seventy sons reduces the number of rulers by sixty-nine. No conclusion about which arrangement is better follows from that arithmetic. -/
theorem oneOrSeventy (rulers : Catalog.Entry → Talmud.Person → Nat)
    (allSons : rulers Catalog.shechem Catalog.gideon = 70)
    (one : rulers Catalog.shechem Catalog.abimelech = 1) :
    rulers Catalog.shechem Catalog.gideon = rulers Catalog.shechem Catalog.abimelech + 69 ∧
  rulers Catalog.shechem Catalog.abimelech < rulers Catalog.shechem Catalog.gideon := by
  omega

/-! Jdg.8.30 Jdg.8.31 Jdg.9.4 Jdg.9.5 Jdg.9.6 | abimelech gideon jotham-h3147g ophrah shechem beth-millo | How many brothers did Abimelech kill?
The account at Ephra gives seventy slain and names Joatham as a survivor. If the slain are seventy distinct sons and neither the survivor nor Abimelech is among them, at least seventy-two sons are required. This exposes the counting difficulty with the earlier seventy. -/
theorem joathamRemained (father : Talmud.Person → Talmud.Person)
    (one : father Catalog.abimelech = Catalog.gideon)
    (two : father Catalog.«jotham-h3147g» = Catalog.gideon)
    (dead : Catalog.Entry → List Talmud.Person)
    (sons : ∀ p,p ∈ dead Catalog.ophrah → father p = Catalog.gideon)
    (count : (dead Catalog.ophrah).length = 70)
    (distinct : (dead Catalog.ophrah).Nodup)
    (hidden : Catalog.«jotham-h3147g» ∉ dead Catalog.ophrah)
    (killer : Catalog.abimelech ∉ dead Catalog.ophrah)
    (king : Catalog.Entry → Talmud.Person)
    (city : king Catalog.shechem = Catalog.abimelech)
    (fort : king Catalog.«beth-millo» = Catalog.abimelech) :
    let all := [king Catalog.shechem,Catalog.«jotham-h3147g»] ++ dead Catalog.ophrah
  king Catalog.shechem = king Catalog.«beth-millo» ∧ all.Nodup ∧ all.length = 72 ∧
  ∀ p,p ∈ all → father p = Catalog.gideon := by
  rw [city,fort]
  refine ⟨rfl,?_,by simp [count],?_⟩
  · simp [killer,hidden,distinct,show Catalog.abimelech ≠ Catalog.«jotham-h3147g» by decide]
  · intro p h
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at h
    rcases h with (rfl|rfl|h)|h
    · exact one
    · exact two
    · contradiction
    · exact sons _ h

/-! Jdg.9.7 Jdg.9.8 Jdg.9.9 Jdg.9.10 Jdg.9.11 Jdg.9.12 Jdg.9.13 | jotham-h3147g gerizim-mount shechem | Which trees refused the crown?
In Joatham’s address from Garizim to Sichem, the olive will not leave its oil, the fig its sweetness or the vine its wine. Removing those three candidates leaves the bramble. -/
theorem threeRefused (speech : Talmud.Person → Catalog.Entry → Catalog.Entry → List (String × String))
    (reply : speech Catalog.«jotham-h3147g» Catalog.«gerizim-mount» Catalog.shechem = [("olive","oil"),("fig","sweetness"),("vine","wine")]) :
    let refusals := speech Catalog.«jotham-h3147g» Catalog.«gerizim-mount» Catalog.shechem
  refusals.map Prod.fst = offered.take 3 ∧ offered.drop refusals.length = ["bramble"] ∧
  (refusals.map Prod.snd).Nodup := by
  rw [reply]
  decide

/-! Jdg.9.14 Jdg.9.15 | lebanon | Who accepted?
The last candidate offers shelter on condition of good faith. Failure of the condition brings fire, reaching even the cedars of Libanus. -/
theorem bramble (sincere : Bool)
    (burn : Catalog.Entry → Bool)
    (threat : burn Catalog.lebanon = !sincere) :
    offered.getLast? = some "bramble" ∧ (burn Catalog.lebanon = true ↔ sincere = false) := by
  rw [threat]
  cases sincere <;> decide

/-! Jdg.9.16 Jdg.9.17 Jdg.9.18 Jdg.9.19 Jdg.9.20 Jdg.9.21 | jotham-h3147g gideon midian abimelech shechem beth-millo beeroth | What is Joatham’s condition?
If you dealt well with Jerobaal, rejoice in Abimelech; if unjustly, let fire come out from each to consume the other. -/
theorem mutualFire (well : Bool) : (if well then "rejoice" else "fire") = "fire" ↔ well = false := by cases well <;> decide

/-! Jdg.9.22 Jdg.9.23 Jdg.9.24 Jdg.9.25 | abimelech israel gideon shechem | How long did Abimelech reign before the evil spirit came?
After three years the alliance between Abimelech and Sichem breaks down. They share responsibility for the blood of Gideon’s sons, although their roles differ. Count the reign in years without assuming a length for each calendar year. -/
theorem threeYears (years : Talmud.Person → Talmud.Person → Nat)
    (reign : years Catalog.abimelech Catalog.israel = 3)
    (liable : Sum Talmud.Person Catalog.Entry → Talmud.Person → Prop)
    (did : liable (.inl Catalog.abimelech) Catalog.gideon)
    (helped : liable (.inr Catalog.shechem) Catalog.gideon)
    (start finish : Nat)
    (span : finish = start + years Catalog.abimelech Catalog.israel) :
    finish - start = 3 ∧
  ∀ p,p ∈ [.inl Catalog.abimelech,.inr Catalog.shechem] → liable p Catalog.gideon := by
  refine ⟨by omega,?_⟩
  intro p h
  simp only [List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl|rfl|h
  · exact did
  · exact helped
  · contradiction

/-! Jdg.9.26 Jdg.9.27 Jdg.9.28 Jdg.9.29 | gaal ebed abimelech gideon shechem hamor zebul | What did Gaal boast?
Gaal son of Obed contests the authority of Abimelech son of Jerobaal. He names Zebul as the ruler appointed over Emor’s people in Sichem. The speaker, appointing king and appointee are distinct. -/
theorem boast (father : Talmud.Person → Talmud.Person)
    (first : father Catalog.gaal = Catalog.ebed)
    (second : father Catalog.abimelech = Catalog.gideon)
    (officer : Talmud.Person → Catalog.Entry → Talmud.Person → Talmud.Person)
    (rule : officer Catalog.abimelech Catalog.shechem Catalog.hamor = Catalog.zebul) :
    father Catalog.gaal ≠ father Catalog.abimelech ∧ [Catalog.gaal,Catalog.abimelech,officer Catalog.abimelech Catalog.shechem Catalog.hamor].Nodup := by
  rw [first,second,rule]
  decide

/-! Jdg.9.30 Jdg.9.31 Jdg.9.32 Jdg.9.33 | gaal ebed zebul abimelech shechem | What did Zebul advise?
Zebul warns Abimelech of Gaal’s move. He recommends a night advance followed by an attack at sunrise. Distinguish the time of the warning from the time of the proposed assault. -/
theorem nightThenMorning (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.gaal = Catalog.ebed)
    (warning march : Talmud.Person → Talmud.Person → Nat)
    (attack : Talmud.Person → Catalog.Entry → Nat)
    (early : warning Catalog.zebul Catalog.abimelech < march Catalog.abimelech Catalog.gaal)
    (late : march Catalog.abimelech Catalog.gaal < attack Catalog.abimelech Catalog.shechem) :
    father Catalog.gaal ≠ Catalog.zebul ∧ warning Catalog.zebul Catalog.abimelech + 2 ≤ attack Catalog.abimelech Catalog.shechem := by
  rw [son]
  exact ⟨by decide,by omega⟩

/-! Jdg.9.34 Jdg.9.35 Jdg.9.36 Jdg.9.37 Jdg.9.38 | abimelech shechem gaal zebul diviners-oak ebed | What did Gaal see?
Abimelech sets out in four companies. Gaal singles out one approaching by the oak. Even allowing just that one positive identification, three companies remain unaccounted for by that report. -/
theorem fourAmbushes (forces : Talmud.Person → Catalog.Entry → Nat)
    (four : forces Catalog.abimelech Catalog.shechem = 4)
    (saw : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (report : saw Catalog.gaal Catalog.zebul Catalog.«diviners-oak» = 1)
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.gaal = Catalog.ebed) :
    forces Catalog.abimelech Catalog.shechem - saw Catalog.gaal Catalog.zebul Catalog.«diviners-oak» = 3 ∧ father Catalog.gaal ≠ Catalog.zebul := by
  rw [four,report,son]
  decide

/-! Jdg.9.39 Jdg.9.40 Jdg.9.41 | abimelech arumah zebul gaal shechem | Where did Abimelech stay?
Abimelech stays in Ruma. Zebul expels Gaal, who can no longer live in Sichem. The expulsion tells us nothing about a move by Gaal to Ruma. -/
theorem gaalDriven (lives : Talmud.Person → Catalog.Entry → Prop)
    (king : lives Catalog.abimelech Catalog.arumah)
    (expels : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (action : expels Catalog.zebul Catalog.gaal Catalog.shechem)
    (effect : ∀ p x,expels Catalog.zebul p x → ¬ lives p x) :
    lives Catalog.abimelech Catalog.arumah ∧ ¬ lives Catalog.gaal Catalog.shechem := by
  exact ⟨king,effect _ _ action⟩

/-! Jdg.9.34 Jdg.9.42 Jdg.9.43 Jdg.9.44 Jdg.9.45 | abimelech | What did Abimelech do to Sichem?
Compare the four companies at the earlier ambush with three on the following day. Abimelech’s own company assaults the city, leaving two to pursue in the fields. -/
theorem threeCompanies (before after city : Talmud.Person → Nat)
    (one : before Catalog.abimelech = 4)
    (two : after Catalog.abimelech = 3)
    (own : city Catalog.abimelech = 1) :
    before Catalog.abimelech = after Catalog.abimelech + 1 ∧ after Catalog.abimelech - city Catalog.abimelech = 2 := by
  omega

/-! Jdg.9.46 Jdg.9.47 Jdg.9.48 Jdg.9.49 | abimelech zalmon-mount shechem | How many died in the tower of Sichem?
The attackers follow Abimelech with branches from mount Selmon. A thousand men and women together die in the stronghold. This is one combined total. At least one group must number five hundred or more. -/
theorem thousand (branches : Talmud.Person → Catalog.Entry)
    (source : branches Catalog.abimelech = Catalog.«zalmon-mount»)
    (men women : Catalog.Entry → Nat)
    (total : men Catalog.shechem + women Catalog.shechem = 1000) :
    branches Catalog.abimelech ≠ Catalog.shechem ∧ (500 ≤ men Catalog.shechem ∨ 500 ≤ women Catalog.shechem) := by
  rw [source]
  exact ⟨by decide,by omega⟩

/-! Jdg.9.50 Jdg.9.51 Jdg.9.52 Jdg.9.53 Jdg.9.54 Jdg.9.55 | abimelech thebez israel | How did Abimelech die?
A woman drops a piece of millstone on Abimelech at Thebes. At his request the armourbearer then strikes him. Israel’s forces go home after his death. The second blow does not erase the first. -/
theorem byAWoman (attack : Talmud.Person → Catalog.Entry → List String)
    (blows : attack Catalog.abimelech Catalog.thebez = ["woman","armourbearer"])
    (injury death returnHome : Talmud.Person → Nat)
    (first : injury Catalog.abimelech < death Catalog.abimelech)
    (next : death Catalog.abimelech ≤ returnHome Catalog.israel) :
    (attack Catalog.abimelech Catalog.thebez).head? ≠ (attack Catalog.abimelech Catalog.thebez).getLast? ∧
  "woman" ∈ attack Catalog.abimelech Catalog.thebez ∧ injury Catalog.abimelech < returnHome Catalog.israel := by
  rw [blows]
  exact ⟨by decide,by decide,by omega⟩

/-! Jdg.9.16 Jdg.9.17 Jdg.9.18 Jdg.9.19 Jdg.9.20 Jdg.9.21 Jdg.9.56 Jdg.9.57 | jotham-h3147g gideon midian beeroth shechem beth-millo abimelech | Was the curse fulfilled?
Joatham flees to Bera after speaking for Gideon’s house. The conditional curse threatens fire from Abimelech against Sichem and Mello and also in the other direction. The final reckoning names Abimelech and Sichem. Recall Gideon’s earlier deliverance from Madian. -/
theorem repaid (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.«jotham-h3147g» = Catalog.gideon)
    (against fled : Talmud.Person → Catalog.Entry)
    (rescued : against Catalog.gideon = Catalog.midian)
    (flight : fled Catalog.«jotham-h3147g» = Catalog.beeroth)
    (towns : List Catalog.Entry)
    (two : towns = [Catalog.shechem,Catalog.«beth-millo»])
    (fire : Sum Talmud.Person Catalog.Entry → Sum Talmud.Person Catalog.Entry → Prop)
    (warning : ∀ x,x ∈ towns → fire (.inl Catalog.abimelech) (.inr x) ∧ fire (.inr x) (.inl Catalog.abimelech)) :
    against (father Catalog.«jotham-h3147g») = Catalog.midian ∧ fled Catalog.«jotham-h3147g» ∉ towns ∧
  fire (.inl Catalog.abimelech) (.inr Catalog.shechem) ∧ fire (.inr Catalog.shechem) (.inl Catalog.abimelech) := by
  rw [son,rescued,flight,two]
  exact ⟨rfl,by decide,warning _ (by rw [two]; decide)⟩

/-! Jdg.10.1 Jdg.10.2 | abimelech tola-h8439h puah-h6312h dodo-h1734g issachar shamir ephraim ephraim-mount israel | How long did Thola judge?
Thola succeeds Abimelech and judges twenty-three years. Compare his tribal origin in Issachar with his home in mount Ephraim. The eastern genealogy names Dodo after Phua where the Douay describes a relationship to Abimelech. -/
theorem thola (next : Talmud.Person → Talmud.Person)
    (order : next Catalog.abimelech = Catalog.«tola-h8439h»)
    (line : Talmud.Person → List Talmud.Person)
    (kin : line Catalog.«tola-h8439h» = [Catalog.«puah-h6312h»,Catalog.«dodo-h1734g»])
    (house : Talmud.Person → Talmud.Person)
    (tribe : house Catalog.«tola-h8439h» = Catalog.issachar)
    (region : Catalog.Entry → Talmud.Person × Catalog.Entry)
    (seat : region Catalog.shamir = (Catalog.ephraim,Catalog.«ephraim-mount»))
    (years : Talmud.Person → Talmud.Person → Nat)
    (term : years Catalog.«tola-h8439h» Catalog.israel = 23) :
    minorJudges.head? = some ("Thola",years (next Catalog.abimelech) Catalog.israel) ∧
  house (next Catalog.abimelech) ≠ (region Catalog.shamir).1 ∧ (line (next Catalog.abimelech)).Nodup := by
  rw [order,term,tribe,seat,kin]
  decide

/-! Jdg.10.3 Jdg.10.4 Jdg.10.5 | gileadites jair-h2971i israel gilead havvoth-jair kamon | How many sons had Jair?
Jair the Galaadite has thirty sons, thirty mounts and thirty towns during a judgeship of twenty-two years. His burial is in Camon. A one-to-one distribution would use all the mounts and places. -/
theorem jair (judge : Catalog.Entry → Talmud.Person)
    (who : judge Catalog.gileadites = Catalog.«jair-h2971i»)
    (years : Talmud.Person → Talmud.Person → Nat)
    (term : years Catalog.«jair-h2971i» Catalog.israel = 22)
    (sons rides : Talmud.Person → Nat)
    (a : sons Catalog.«jair-h2971i» = 30)
    (b : rides Catalog.«jair-h2971i» = 30)
    (towns : Catalog.Entry → Catalog.Entry → Nat)
    (c : towns Catalog.gilead Catalog.«havvoth-jair» = 30)
    (grave : Talmud.Person → Catalog.Entry)
    (buried : grave Catalog.«jair-h2971i» = Catalog.kamon) :
    let j := judge Catalog.gileadites
  minorJudges[1]?.map Prod.snd = some (years j Catalog.israel) ∧
  sons j = rides j ∧ rides j = towns Catalog.gilead Catalog.«havvoth-jair» ∧ grave j ≠ Catalog.«havvoth-jair» := by
  dsimp only
  rw [who,term,a,b,c,buried]
  decide

/-! Jdg.10.6 Jdg.10.7 | israel baal ashtaroth-h6252g syria sidon moab ammon philistia | How many groups of gods does the passage name?
Baalim and Astaroth precede five groups identified by region or people. The final two are also named as the powers to which Israel is delivered, in reverse order. -/
theorem sevenGods (served captors : Talmud.Person → List Catalog.Entry)
    (seven : served Catalog.israel = [Catalog.baal,Catalog.«ashtaroth-h6252g»,Catalog.syria,Catalog.sidon,Catalog.moab,Catalog.ammon,Catalog.philistia])
    (two : captors Catalog.israel = [Catalog.philistia,Catalog.ammon]) :
    (served Catalog.israel).length = 7 ∧ (served Catalog.israel).Nodup ∧
  ((served Catalog.israel).drop 5).reverse = captors Catalog.israel := by
  rw [seven,two]
  decide

/-! Jdg.10.10 Jdg.10.11 Jdg.10.12 Jdg.10.13 Jdg.10.14 | israel egypt amorites ammon philistia sidon amalek canaan maon-judges moab | What did the Lord answer?
The Lord recalls earlier deliverances. Six groups agree across the lists. The Douay ends with Chanaan, the Hebrew with Maon and the Russian with Moab. The alternatives occupy one position. -/
theorem noMore (early : Talmud.Person → List Catalog.Entry)
    (common : early Catalog.israel = [Catalog.egypt,Catalog.amorites,Catalog.ammon,Catalog.philistia,Catalog.sidon,Catalog.amalek])
    (last : List Catalog.Entry)
    (readings : last = [Catalog.canaan,Catalog.«maon-judges»,Catalog.moab]) :
    last.Nodup ∧ ∀ x,x ∈ last → (early Catalog.israel ++ [x]).length = 7 ∧ (early Catalog.israel ++ [x]).Nodup := by
  rw [common,readings]
  decide

/-! Jdg.10.15 Jdg.10.16 Jdg.10.17 Jdg.10.18 | israel ammon ramoth gilead | What did the princes of Galaad promise?
Israel meets Ammon at Maspha of Galaad. Apply the princes’ promise to any two men who might both claim to be first. If the office has one holder, the condition singles out at most one claimant. -/
theorem firstIsHead (camp : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (here : camp Catalog.israel Catalog.ammon = Catalog.ramoth)
    (first : Catalog.Entry → Talmud.Person → Prop)
    (head : Catalog.Entry → Talmud.Person)
    (promise : ∀ p,first Catalog.ammon p → head Catalog.gilead = p)
    (x y : Talmud.Person)
    (a : first Catalog.ammon x)
    (b : first Catalog.ammon y) :
    camp Catalog.israel Catalog.ammon = Catalog.ramoth ∧ x = y := by
  exact ⟨here,(promise _ a).symm.trans (promise _ b)⟩

/-! Jdg.11.1 Jdg.11.2 Jdg.11.3 | jephthah gilead-h1568i gileadites tob | Why was Jephte cast out?
Jephte’s brothers exclude him on account of his mother. He leaves for Tob. The text still calls him a Galaadite and names Galaad as his father. The refusal to share the inheritance does not remove that kinship. -/
theorem castOut (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.jephthah = Catalog.«gilead-h1568i»)
    (people fled : Talmud.Person → Catalog.Entry)
    (line : people Catalog.jephthah = Catalog.gileadites)
    (home : fled Catalog.jephthah = Catalog.tob)
    (inherit : Talmud.Person → Talmud.Person → Prop)
    (excluded : ¬ inherit Catalog.jephthah Catalog.«gilead-h1568i») :
    people Catalog.jephthah ≠ fled Catalog.jephthah ∧ ¬ (∀ x,inherit x (father x)) := by
  rw [line,home]
  exact ⟨by decide,fun f => excluded (by rw [← son]; exact f _)⟩

/-! Jdg.11.4 Jdg.11.5 Jdg.11.6 Jdg.11.7 Jdg.11.8 Jdg.11.9 Jdg.11.10 Jdg.11.11 Jdg.11.32 Jdg.11.33 | gilead tob jephthah israel ramoth ammon | On what terms did Jephte return?
The elders go to Tob and invite Jephte back to face Ammon. At Maspha the people already appoint him head. The later victory cannot be a necessary earlier event for this appointment. -/
theorem prince (invite : Catalog.Entry → Catalog.Entry → Talmud.Person)
    (call : invite Catalog.gilead Catalog.tob = Catalog.jephthah)
    (made : Talmud.Person → Catalog.Entry → Talmud.Person → Nat)
    (win : Talmud.Person → Catalog.Entry → Nat)
    (before : made Catalog.israel Catalog.ramoth Catalog.jephthah < win Catalog.jephthah Catalog.ammon) :
    ¬ win (invite Catalog.gilead Catalog.tob) Catalog.ammon ≤ made Catalog.israel Catalog.ramoth (invite Catalog.gilead Catalog.tob) := by
  rw [call]
  omega

/-! Jdg.11.12 Jdg.11.13 Jdg.11.14 Jdg.11.15 Jdg.11.16 Jdg.11.17 Jdg.11.18 | ammon arnon jabbok jordan israel egypt red-sea kadesh edom moab jephthah | What was Jephte’s first argument?
Ammon claims the land from the Arnon to the Jaboc and Jordan. Jephte denies taking the land of Moab or Ammon. His reply traces the way from Egypt to Cades and the detour around Edom and Moab, preserving the Arnon as a boundary. -/
theorem didNotTake (claim : Catalog.Entry → List Catalog.Entry)
    (bounds : claim Catalog.ammon = [Catalog.arnon,Catalog.jabbok,Catalog.jordan])
    (road : Talmud.Person → List Catalog.Entry)
    (stages : road Catalog.israel = [Catalog.egypt,Catalog.«red-sea»,Catalog.kadesh,Catalog.edom,Catalog.moab,Catalog.arnon])
    (took : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (reply : ¬ took Catalog.jephthah Catalog.israel Catalog.moab ∧ ¬ took Catalog.jephthah Catalog.israel Catalog.ammon) :
    (road Catalog.israel).getLast? = (claim Catalog.ammon).head? ∧
  ∃ x,x ∈ road Catalog.israel ∧ ¬ took Catalog.jephthah Catalog.israel x := by
  rw [stages,bounds]
  exact ⟨rfl,_,by decide,reply.1⟩

/-! Jdg.11.13 Jdg.11.19 Jdg.11.20 Jdg.11.21 Jdg.11.22 Jdg.11.23 Jdg.11.24 | sihon heshbon jahaz israel amorites ammon arnon jabbok jordan | How does Jephte distinguish the claimed territory from the people dispossessed?
The account locates Sehon in Hesebon and his resistance at Jasa. It names the Amorites as the people dispossessed. Compare the territory claimed by Ammon with the territory attributed to Sehon, keeping the boundaries separate from the question of title. -/
theorem chamos (seat battle : Talmud.Person → Catalog.Entry)
    (city : seat Catalog.sihon = Catalog.heshbon)
    (fight : battle Catalog.sihon = Catalog.jahaz)
    (fromWhom : Talmud.Person → Catalog.Entry)
    (conquest : fromWhom Catalog.israel = Catalog.amorites)
    (area : Catalog.Entry → List Catalog.Entry)
    (a : area Catalog.ammon = [Catalog.arnon,Catalog.jabbok,Catalog.jordan])
    (b : area Catalog.amorites = [Catalog.arnon,Catalog.jabbok,Catalog.jordan]) :
    area (fromWhom Catalog.israel) = area Catalog.ammon ∧ fromWhom Catalog.israel ≠ Catalog.ammon ∧
  seat Catalog.sihon ≠ battle Catalog.sihon := by
  rw [conquest,a,b,city,fight]
  decide

/-! Jdg.11.27 Jdg.11.28 | israel ammon jephthah | Who wrongs whom?
Jephte distinguishes the claim against Israel from his charge against Ammon. Let the first direction denote a wrong done by Israel and the reverse a wrong done by Ammon. On his account the accusations run in opposite directions and only the latter holds. The king rejects his message. -/
theorem notTrespass (accuses : Talmud.Person → Catalog.Entry → Bool → Prop)
    (first : ¬ accuses Catalog.israel Catalog.ammon true)
    (second : accuses Catalog.israel Catalog.ammon false)
    (heard : Catalog.Entry → Talmud.Person → Prop)
    (refused : ¬ heard Catalog.ammon Catalog.jephthah) :
    ¬ (accuses Catalog.israel Catalog.ammon true ↔ accuses Catalog.israel Catalog.ammon false) ∧ ¬ heard Catalog.ammon Catalog.jephthah := by
  exact ⟨fun h => first (h.mpr second),refused⟩

/-! Jdg.11.29 Jdg.11.30 Jdg.11.31 Jdg.11.32 Jdg.11.33 | jephthah manasseh gilead ramoth ammon aroer-h6177g minnith abel-keramim israel aroer | How many cities were struck?
Jephte passes through Galaad, Manasses and Maspha to Ammon. Aroer, Mennith and Abel of the vineyards mark the campaign. The three names alone cannot enumerate all twenty cities. -/
theorem twentyCities (route : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (way : route Catalog.jephthah Catalog.manasseh = [Catalog.gilead,Catalog.ramoth,Catalog.ammon])
    (limits : List Catalog.Entry)
    (named : limits = [Catalog.«aroer-h6177g»,Catalog.minnith,Catalog.«abel-keramim»])
    (cities : Talmud.Person → Catalog.Entry → Nat)
    (total : cities Catalog.israel Catalog.ammon = 20) :
    (route Catalog.jephthah Catalog.manasseh).getLast? = some Catalog.ammon ∧
  Catalog.aroer ∉ limits ∧ limits.length + 17 = cities Catalog.israel Catalog.ammon := by
  rw [way,named,total]
  decide

/-! Jdg.11.34 Jdg.11.35 Jdg.11.36 | jephthah ammon ramoth | Who came out first?
Jephte returns to Maspha after victory over Ammon. His daughter is the first to meet him and his only child. Every choice of another child from that household fails. The argument makes no claim that his vow was commanded. -/
theorem onlyDaughter (children : Talmud.Person → List Talmud.Person)
    (daughter : Talmud.Person)
    (only : children Catalog.jephthah = [daughter])
    (met : Talmud.Person → Catalog.Entry → Catalog.Entry → Talmud.Person)
    (first : met Catalog.jephthah Catalog.ammon Catalog.ramoth = daughter) :
    ∀ p,p ∈ children Catalog.jephthah ↔ p = met Catalog.jephthah Catalog.ammon Catalog.ramoth := by
  simp [only,first]

/-! Jdg.11.37 Jdg.11.38 Jdg.11.39 Jdg.11.40 | jephthah gileadites israel | How long did she mourn?
The daughter receives two months with her companions. The annual lament of the daughters of Israel lasts four days each year. Keep months and days separate. Across any two successive years the custom contributes eight more days. -/
theorem twoMonths (ofPeople : Talmud.Person → Catalog.Entry)
    (line : ofPeople Catalog.jephthah = Catalog.gileadites)
    (months : Talmud.Person → Nat)
    (away : months Catalog.jephthah = 2)
    (days : Talmud.Person → Nat)
    (annual : days Catalog.israel = 4)
    (n : Nat) :
    ofPeople Catalog.jephthah = Catalog.gileadites ∧ months Catalog.jephthah = 2 ∧
  (n+2)*days Catalog.israel = n*days Catalog.israel + 8 := by
  rw [line,away,annual]
  exact ⟨rfl,rfl,by omega⟩

/-! Jdg.12.1 Jdg.12.2 Jdg.12.3 Jdg.12.4 | jephthah ephraim ammon gilead manasseh zaphon | Why did Ephraim fight Jephte?
Ephraim claims it was never called against Ammon. Jephte replies that he called and received no help. The two reports cannot both describe a call in the same sense. The text also locates Galaad between Ephraim and Manasses. -/
theorem calledNotCame (called helped : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (claim answer : Prop)
    (they : claim ↔ ¬ called Catalog.jephthah Catalog.ephraim Catalog.ammon)
    (he : answer ↔ called Catalog.jephthah Catalog.ephraim Catalog.ammon ∧ ¬ helped Catalog.ephraim Catalog.jephthah Catalog.ammon)
    (between : Catalog.Entry → List Talmud.Person)
    (pair : between Catalog.gilead = [Catalog.ephraim,Catalog.manasseh])
    (toward : Talmud.Person → Catalog.Entry)
    (direction : toward Catalog.ephraim = Catalog.zaphon) :
    ¬ (claim ∧ answer) ∧ toward Catalog.ephraim ≠ Catalog.gilead ∧ Catalog.manasseh ∈ between Catalog.gilead := by
  rw [direction,pair]
  exact ⟨fun h => (they.mp h.1) (he.mp h.2).1,by decide,by decide⟩

/-! Jdg.12.7 | gileadites jephthah israel gilead | How long did Jephte judge?
Jephte the Galaadite judges Israel for six years and is buried in Galaad. Among the six listed terms his is the shortest. -/
theorem jephte (who : Catalog.Entry → Talmud.Person)
    (man : who Catalog.gileadites = Catalog.jephthah)
    (term : Talmud.Person → Talmud.Person → Nat)
    (six : term Catalog.jephthah Catalog.israel = 6)
    (grave : Talmud.Person → Catalog.Entry)
    (there : grave Catalog.jephthah = Catalog.gilead) :
    grave (who Catalog.gileadites) = Catalog.gilead ∧ minorJudges[2]? = some ("Jephte",term Catalog.jephthah Catalog.israel) ∧
  ∀ p ∈ minorJudges,term Catalog.jephthah Catalog.israel ≤ p.2 := by
  rw [man,there,six]
  decide

/-! Jdg.12.8 Jdg.12.9 Jdg.12.10 | ibzan bethlehem israel | How many children had Abesan?
Abesan of Bethlehem sends out thirty daughters and brings in thirty wives for his sons. His own children number sixty. Counting the incoming wives a second time as daughters would inflate the total. -/
theorem abesan (home : Talmud.Person → Catalog.Entry)
    (place : home Catalog.ibzan = Catalog.bethlehem)
    (sons daughters wives : Talmud.Person → Nat)
    (male : sons Catalog.ibzan = 30)
    (female : daughters Catalog.ibzan = sons Catalog.ibzan)
    (incoming : wives Catalog.ibzan = sons Catalog.ibzan)
    (years : Talmud.Person → Talmud.Person → Nat)
    (term : years Catalog.ibzan Catalog.israel = 7) :
    home Catalog.ibzan = Catalog.bethlehem ∧ minorJudges[3]?.map Prod.snd = some (years Catalog.ibzan Catalog.israel) ∧
  sons Catalog.ibzan + daughters Catalog.ibzan = 60 ∧ wives Catalog.ibzan = daughters Catalog.ibzan := by
  rw [place,term,female,incoming,male]
  decide

/-! Jos.10.12 Jdg.12.11 Jdg.12.12 | elon-h0356j zebulun aijalon-zebulun israel aijalon | How long did Ahialon judge?
The judge belongs to Zabulon and serves ten years. The Hebrew names the town of burial in Zabulon. Its key is distinct from the valley where the moon stood still. -/
theorem ahialon (tribe : Talmud.Person → Talmud.Person)
    (line : tribe Catalog.«elon-h0356j» = Catalog.zebulun)
    (grave : Talmud.Person → Talmud.Person → Catalog.Entry)
    (burial : grave Catalog.«elon-h0356j» Catalog.zebulun = Catalog.«aijalon-zebulun»)
    (term : Talmud.Person → Talmud.Person → Nat)
    (ten : term Catalog.«elon-h0356j» Catalog.israel = 10) :
    minorJudges[4]? = some ("Ahialon",term Catalog.«elon-h0356j» Catalog.israel) ∧
  grave Catalog.«elon-h0356j» (tribe Catalog.«elon-h0356j») ≠ Catalog.aijalon := by
  rw [line,burial,ten]
  decide

/-! Jdg.12.13 Jdg.12.14 Jdg.12.15 | abdon-h5658h hillel ephraim amalek pirathon israel | How many rode Abdon’s ass colts?
Abdon son of Illel has forty sons and thirty grandsons. Seventy mounts suffice for one each. His eight years bring the sum of the six recorded terms to seventy-six, without any assumption about gaps between them. -/
theorem abdon (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.«abdon-h5658h» = Catalog.hillel)
    (tomb : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry)
    (place : tomb Catalog.«abdon-h5658h» Catalog.ephraim Catalog.amalek = Catalog.pirathon)
    (sons grandsons : Talmud.Person → Nat)
    (first : sons Catalog.«abdon-h5658h» = 40)
    (second : grandsons Catalog.«abdon-h5658h» = 30)
    (term : Talmud.Person → Talmud.Person → Nat)
    (last : term Catalog.«abdon-h5658h» Catalog.israel = 8) :
    father Catalog.«abdon-h5658h» ≠ Catalog.«abdon-h5658h» ∧ tomb Catalog.«abdon-h5658h» Catalog.ephraim Catalog.amalek = Catalog.pirathon ∧
  sons Catalog.«abdon-h5658h» + grandsons Catalog.«abdon-h5658h» = 70 ∧
  ((minorJudges.take 5).map Prod.snd).sum + term Catalog.«abdon-h5658h» Catalog.israel = 76 := by
  rw [son,place,first,second,last]
  decide

end Bible.JudgesAbimelech
