import Bible.Catalog
import VerifiedTalmud.CalebsSuburbsOfHebron

namespace Bible.FieldsAndCities

open Talmud

/-! Jos.15.13 Jos.15.14 Jdg.1.10 Jdg.1.20 | caleb hebron sheshai ahiman talmai-h8526g judah anak | How many of the sons of Enac are named in both accounts of Hebron?
Joshua and Judges name Sesai, Ahiman and Tholmai. Judges attributes the action to Juda as well as recounting Caleb’s part. Count one for each distinct person as in the discussion of Caleb. -/
theorem sons (given : Talmud.Person → Catalog.Entry → List Talmud.Person)
    (one : given Catalog.caleb Catalog.hebron = [Catalog.sheshai,Catalog.ahiman,Catalog.«talmai-h8526g»])
    (two : given Catalog.judah Catalog.hebron = [Catalog.sheshai,Catalog.ahiman,Catalog.«talmai-h8526g»])
    (family : Talmud.Person → List Talmud.Person)
    (sons : family Catalog.anak = given Catalog.caleb Catalog.hebron)
    (count : Talmud.Person → Nat)
    (a : count Catalog.sheshai = 1)
    (b : count Catalog.ahiman = 1) :
    let c := count Catalog.«talmai-h8526g»
  family Catalog.anak = given Catalog.judah Catalog.hebron ∧ (family Catalog.anak).Nodup ∧
  (CalebsSuburbsOfHebron.sonsOfAnak (count Catalog.sheshai) (count Catalog.ahiman) c = 3 ↔ c = 1) := by
  rw [sons,one,two]
  refine ⟨rfl,by decide,?_,(CalebsSuburbsOfHebron.textualCase _ _ _).2 a b⟩
  intro h
  unfold CalebsSuburbsOfHebron.sonsOfAnak at h
  omega

/-! Jos.15.13 Jos.20.7 Jos.21.11 Jos.21.12 Jos.21.13 Jdg.1.20 | caleb hebron moses | How can Hebron be given to Caleb and serve as a city of refuge?
The narrative records Moses’ promise and distinguishes fields and villages from the city given to the sons of Aaron. Apply the discussion’s criterion to a parcel at Hebron. City status rules out that parcel as Caleb’s portion even if marked as outlying. -/
theorem fields (portion : Talmud.Person → Catalog.Entry → Bool)
    (outlying refuge : Catalog.Entry → Bool)
    (rule : portion Catalog.caleb Catalog.hebron = CalebsSuburbsOfHebron.calebsPart (outlying Catalog.hebron) (refuge Catalog.hebron))
    (promise : Talmud.Person → Talmud.Person → Catalog.Entry)
    (word : promise Catalog.moses Catalog.caleb = Catalog.hebron) :
    (portion Catalog.caleb (promise Catalog.moses Catalog.caleb) = true ↔
  outlying Catalog.hebron = true ∧ refuge Catalog.hebron = false) ∧
  (refuge Catalog.hebron = true → portion Catalog.caleb Catalog.hebron ≠ true) := by
  rw [word,rule,(CalebsSuburbsOfHebron.consequence _ _).2]
  refine ⟨Iff.rfl,?_⟩
  intro h k
  exact Bool.noConfusion (h.symm.trans (((CalebsSuburbsOfHebron.consequence _ _).2.mp k).2))

/-! Jos.15.15 Jos.15.16 Jos.15.17 Jos.15.18 Jos.15.19 Jdg.1.11 Jdg.1.12 Jdg.1.13 Jdg.1.14 Jdg.1.15 | debir othniel kenaz achsah caleb negeb | How is the gift of watered ground related to the promise at Dabir?
Caleb promises Axa to the taker of Cariath-Sepher. Othoniel son of Cenez takes it. Axa’s later request concerns the dry land and brings upper and lower springs. Distinguish the two fathers and both parts of the water grant. -/
theorem springs (taker : Catalog.Entry → Talmud.Person)
    (won : taker Catalog.debir = Catalog.othniel)
    (father husband : Talmud.Person → Talmud.Person)
    (kin : father Catalog.othniel = Catalog.kenaz)
    (daughter : father Catalog.achsah = Catalog.caleb)
    (vow : husband Catalog.achsah = taker Catalog.debir)
    (waters : Talmud.Person → Talmud.Person → Catalog.Entry → List String)
    (grant : waters Catalog.caleb Catalog.achsah Catalog.negeb = ["upper","lower"]) :
    father (husband Catalog.achsah) ≠ father Catalog.achsah ∧
  (waters (father Catalog.achsah) Catalog.achsah Catalog.negeb).length = 2 ∧
  (waters (father Catalog.achsah) Catalog.achsah Catalog.negeb).Nodup := by
  rw [vow,won,kin,daughter,grant]
  decide

/-! Jos.21.4 Jos.21.5 Jos.21.9 Jos.21.10 Jos.21.16 Jos.21.17 Jos.21.18 Jos.21.19 Jos.21.20 Jos.21.21 Jos.21.22 Jos.21.23 Jos.21.24 Jos.21.25 Jos.21.26 | judah simeon benjamin tribe-ephraim tribe-dan tribe-manasseh ephraim manasseh dan aaron kohath | Why do the two lots of Caath give twenty-three cities altogether?
Juda and Simeon jointly supply nine cities, Benjamin four. These go to the sons of Aaron. The rest of Caath receive four from Ephraim, four from Dan and two from the half tribe of Manasses. -/
theorem kohath (first : List Talmud.Person → Nat)
    (nine : first [Catalog.judah,Catalog.simeon] = 9)
    (four : first [Catalog.benjamin] = 4)
    (others : Catalog.Entry → Nat)
    (west : others Catalog.«tribe-ephraim» = 4)
    (mid : others Catalog.«tribe-dan» = 4)
    (half : others Catalog.«tribe-manasseh» = 2)
    (tribe : Talmud.Person → Catalog.Entry)
    (one : tribe Catalog.ephraim = Catalog.«tribe-ephraim»)
    (two : tribe Catalog.manasseh = Catalog.«tribe-manasseh»)
    (region : Catalog.Entry → Catalog.Entry)
    (dan : region Catalog.«tribe-dan» = Catalog.dan)
    (share : Talmud.Person → Nat)
    (priest : share Catalog.aaron = first [Catalog.judah,Catalog.simeon] + first [Catalog.benjamin])
    (rest : share Catalog.kohath = others (tribe Catalog.ephraim) + others Catalog.«tribe-dan» + others (tribe Catalog.manasseh)) :
    region Catalog.«tribe-dan» = Catalog.dan ∧ share Catalog.aaron + share Catalog.kohath = 23 ∧ share Catalog.aaron - share Catalog.kohath = 3 := by
  rw [priest,rest,one,two]
  exact ⟨dan,by omega,by omega⟩

/-! Jos.21.6 Jos.21.7 Jos.21.27 Jos.21.28 Jos.21.29 Jos.21.30 Jos.21.31 Jos.21.32 Jos.21.33 Jos.21.34 Jos.21.35 Jos.21.36 Jos.21.37 Jos.21.38 | gershon manasseh issachar asher naphtali merari zebulun reuben gad tribe-manasseh bashan tribe-gad | Which families receive cities from both sides of the Jordan?
Gerson receives two in Basan and eleven from the three western tribes. Merari receives four from Zabulon and eight from Ruben and Gad. Compare their totals and their eastern shares. -/
theorem otherLots (cities : Talmud.Person → Talmud.Person → Nat)
    (half : cities Catalog.gershon Catalog.manasseh = 2)
    (i : cities Catalog.gershon Catalog.issachar = 4)
    (a : cities Catalog.gershon Catalog.asher = 4)
    (n : cities Catalog.gershon Catalog.naphtali = 3)
    (z : cities Catalog.merari Catalog.zebulun = 4)
    (r : cities Catalog.merari Catalog.reuben = 4)
    (g : cities Catalog.merari Catalog.gad = 4)
    (lot : Talmud.Person → Catalog.Entry)
    (place : Catalog.Entry → Catalog.Entry)
    (east : lot Catalog.manasseh = Catalog.«tribe-manasseh»)
    (part : place Catalog.«tribe-manasseh» = Catalog.bashan)
    (tribe : lot Catalog.gad = Catalog.«tribe-gad») :
    let north := cities Catalog.gershon Catalog.manasseh
  let south := cities Catalog.merari Catalog.reuben + cities Catalog.merari Catalog.gad
  place (lot Catalog.manasseh) = Catalog.bashan ∧ lot Catalog.gad = Catalog.«tribe-gad» ∧ south = 4 * north ∧
  north + cities Catalog.gershon Catalog.issachar + cities Catalog.gershon Catalog.asher + cities Catalog.gershon Catalog.naphtali = 13 ∧
  south + cities Catalog.merari Catalog.zebulun = 12 := by
  rw [east,part,tribe]
  exact ⟨rfl,rfl,by omega,by omega,by omega⟩

/-! Jos.20.7 Jos.20.8 Jos.20.9 Jos.21.13 Jos.21.19 Jos.21.21 Jos.21.26 Jos.21.27 Jos.21.32 Jos.21.33 Jos.21.36 Jos.21.37 Jos.21.38 Jos.21.39 Num.35.6 Num.35.7 | aaron hebron kohath shechem gershon golan kedesh merari bezer ramoth | How do the six cities of refuge fit the four lots of Levi?
Match each refuge to its Levitical lot. Deduct one, one, two and two from the four grants. The remaining total is the forty-two additional cities of Numbers. -/
theorem refuges (refuge : Talmud.Person → List Catalog.Entry)
    (p : refuge Catalog.aaron = [Catalog.hebron])
    (q : refuge Catalog.kohath = [Catalog.shechem])
    (r : refuge Catalog.gershon = [Catalog.golan,Catalog.kedesh])
    (s : refuge Catalog.merari = [Catalog.bezer,Catalog.ramoth])
    (total : Talmud.Person → Nat)
    (a : total Catalog.aaron = 13)
    (k : total Catalog.kohath = 10)
    (g : total Catalog.gershon = 13)
    (m : total Catalog.merari = 12) :
    let lots := [Catalog.aaron,Catalog.kohath,Catalog.gershon,Catalog.merari]
  (lots.flatMap refuge).Nodup ∧ (lots.flatMap refuge).length = 6 ∧
  (lots.map (fun x => total x - (refuge x).length)).sum = 42 := by
  simp only [List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,p,q,r,s,a,k,g,m]
  decide

end Bible.FieldsAndCities
