import Bible.Catalog
import Bible.FieldsAndCities
import VerifiedTalmud.CalebsSuburbsOfHebron

namespace Bible.LeviticalTowns

open Talmud

/-! 1Ch.6.55 1Ch.6.56 1Ch.6.57 Jos.21.11 Jos.21.12 Jos.21.13 | caleb hebron | Who can receive the fields of a city assigned for refuge?
The two accounts both distinguish the outlying land granted to Caleb from the city given to the sons of Aaron. Under Abaye’s rule the fields can be Caleb’s share while the city itself is excluded. -/
theorem fields (portion : Talmud.Person → Catalog.Entry → Bool)
    (fields town : Catalog.Entry → Bool)
    (allocation : portion Catalog.caleb Catalog.hebron = CalebsSuburbsOfHebron.calebsPart (fields Catalog.hebron) (town Catalog.hebron)) :
    portion Catalog.caleb Catalog.hebron = true ↔ fields Catalog.hebron = true ∧ town Catalog.hebron = false := by
  rw [allocation]
  exact (CalebsSuburbsOfHebron.consequence _ _).2

/-! 1Ch.6.54 1Ch.6.55 1Ch.6.56 1Ch.6.57 1Ch.6.58 1Ch.6.59 1Ch.6.60 Jos.21.9 Jos.21.10 Jos.21.11 Jos.21.12 Jos.21.13 Jos.21.14 Jos.21.15 Jos.21.16 Jos.21.17 Jos.21.18 Jos.21.19 | aaron hebron libnah jattir eshtemoa holon debir ain juttah beth-shemesh gibeon geba anathoth alemeth-h5964g ashan | Which names differ in the lot of Aaron?
Ain, Jeta and Gabaon occur only in the Joshua list of this lot. Asan occurs only in Chronicles. Almon and Almath use the same key. Hebron is counted once in each register. -/
theorem aaron (j c : Talmud.Person → List Catalog.Entry)
    (first : j Catalog.aaron = [Catalog.hebron,Catalog.libnah,Catalog.jattir,Catalog.eshtemoa,Catalog.holon,
       Catalog.debir,Catalog.ain,Catalog.juttah,Catalog.«beth-shemesh»,Catalog.gibeon,
       Catalog.geba,Catalog.anathoth,Catalog.«alemeth-h5964g»])
    (second : c Catalog.aaron = [Catalog.hebron,Catalog.libnah,Catalog.jattir,Catalog.eshtemoa,Catalog.holon,
       Catalog.debir,Catalog.ashan,Catalog.«beth-shemesh»,Catalog.geba,Catalog.«alemeth-h5964g»,
       Catalog.anathoth]) :
    let early := j Catalog.aaron
    let late := c Catalog.aaron
    early.length = 13 ∧ late.length = 11 ∧ early.Nodup ∧ late.Nodup ∧
    early.filter (fun x => !late.contains x) = [Catalog.ain,Catalog.juttah,Catalog.gibeon] ∧
    late.filter (fun x => !early.contains x) = [Catalog.ashan] ∧
    (early.filter (fun x => late.contains x)).length = 10 := by
  rw [first,second]
  decide

/-! 1Ch.6.61 1Ch.6.66 1Ch.6.67 1Ch.6.68 1Ch.6.69 1Ch.6.70 Jos.21.20 Jos.21.21 Jos.21.22 Jos.21.23 Jos.21.24 Jos.21.25 Jos.21.26 | kohath shechem gezer kibzaim beth-horon-lower eltekeh gibbethon aijalon gath-rimmon taanach ibleam | Can the eight entries for the remaining Caathites be matched in Joshua?
All eight keys recur. Eltheco and Gabathon are the other two in Joshua. The comparison uses the index assignment of the second Gethremmon to the place listed with Thanac. -/
theorem kohath (j c : Talmud.Person → List Catalog.Entry)
    (first : j Catalog.kohath = [Catalog.shechem,Catalog.gezer,Catalog.kibzaim,Catalog.«beth-horon-lower»,
       Catalog.eltekeh,Catalog.gibbethon,Catalog.aijalon,Catalog.«gath-rimmon»,Catalog.taanach,
       Catalog.ibleam])
    (second : c Catalog.kohath = [Catalog.shechem,Catalog.gezer,Catalog.kibzaim,Catalog.«beth-horon-lower»,
       Catalog.aijalon,Catalog.«gath-rimmon»,Catalog.taanach,Catalog.ibleam]) :
    let early := j Catalog.kohath
    let late := c Catalog.kohath
    early.length = 10 ∧ late.length = 8 ∧ early.Nodup ∧ late.Nodup ∧
    early.filter (fun x => !late.contains x) = [Catalog.eltekeh,Catalog.gibbethon] ∧
    late.filter (fun x => !early.contains x) = [] ∧
    (early.filter (fun x => late.contains x)).length = 8 := by
  rw [first,second]
  decide

/-! 1Ch.6.62 1Ch.6.71 1Ch.6.72 1Ch.6.73 1Ch.6.74 1Ch.6.75 1Ch.6.76 Jos.21.27 Jos.21.28 Jos.21.29 Jos.21.30 Jos.21.31 Jos.21.32 Jos.21.33 | gershon golan ashtaroth kishion daberath jarmuth-h3412h en-gannim mishal abdon helkath rehob kedesh hammath kartan remeth kiriathaim-h7156i | Do equal totals imply identical lists for Gerson?
Both lists name thirteen. Eleven keys agree. The index keeps Jaramoth and Carthan distinct from Ramoth in Issachar and Cariathaim in Nephtali. A difference of keys alone leaves the historical identifications open. -/
theorem gershon (j c : Talmud.Person → List Catalog.Entry)
    (first : j Catalog.gershon = [Catalog.golan,Catalog.ashtaroth,Catalog.kishion,Catalog.daberath,
       Catalog.«jarmuth-h3412h»,Catalog.«en-gannim»,Catalog.mishal,Catalog.abdon,Catalog.helkath,
       Catalog.rehob,Catalog.kedesh,Catalog.hammath,Catalog.kartan])
    (second : c Catalog.gershon = [Catalog.golan,Catalog.ashtaroth,Catalog.kishion,Catalog.daberath,Catalog.remeth,
       Catalog.«en-gannim»,Catalog.mishal,Catalog.abdon,Catalog.helkath,Catalog.rehob,
       Catalog.kedesh,Catalog.hammath,Catalog.«kiriathaim-h7156i»]) :
    let early := j Catalog.gershon
    let late := c Catalog.gershon
    early.length = 13 ∧ late.length = 13 ∧ early.Nodup ∧ late.Nodup ∧
    early.filter (fun x => !late.contains x) = [Catalog.«jarmuth-h3412h»,Catalog.kartan] ∧
    late.filter (fun x => !early.contains x) = [Catalog.remeth,Catalog.«kiriathaim-h7156i»] ∧
    (early.filter (fun x => late.contains x)).length = 11 := by
  rw [first,second]
  decide

/-! 1Ch.6.63 1Ch.6.77 1Ch.6.78 1Ch.6.79 1Ch.6.80 1Ch.6.81 Jos.21.34 Jos.21.35 Jos.21.36 Jos.21.37 Jos.21.38 | merari jokneam kitron dimnah nahalol bezer jahaz kedemoth mephaath ramoth mahanaim heshbon jazer chesulloth | How do the lists of Merari compare across the Jordan?
The eight names east of the river have the same sequence of keys. On the other side, Remmono is indexed with Damna. Three western keys occur only in Joshua’s list and one only in Chronicles. -/
theorem merari (j c : Talmud.Person → List Catalog.Entry)
    (first : j Catalog.merari = [Catalog.jokneam,Catalog.kitron,Catalog.dimnah,Catalog.nahalol,Catalog.bezer,
       Catalog.jahaz,Catalog.kedemoth,Catalog.mephaath,Catalog.ramoth,Catalog.mahanaim,
       Catalog.heshbon,Catalog.jazer])
    (second : c Catalog.merari = [Catalog.dimnah,Catalog.chesulloth,Catalog.bezer,Catalog.jahaz,Catalog.kedemoth,
       Catalog.mephaath,Catalog.ramoth,Catalog.mahanaim,Catalog.heshbon,Catalog.jazer]) :
    let early := j Catalog.merari
    let late := c Catalog.merari
    early.length = 12 ∧ late.length = 10 ∧ early.Nodup ∧ late.Nodup ∧
    early.filter (fun x => !late.contains x) = [Catalog.jokneam,Catalog.kitron,Catalog.nahalol] ∧
    late.filter (fun x => !early.contains x) = [Catalog.chesulloth] ∧
    (early.filter (fun x => late.contains x)).length = 9 ∧ early.drop 4 = late.drop 2 := by
  rw [first,second]
  decide

/-! 1Ch.6.54 1Ch.6.55 1Ch.6.56 1Ch.6.57 1Ch.6.58 1Ch.6.59 1Ch.6.60 1Ch.6.61 1Ch.6.62 1Ch.6.63 1Ch.6.64 1Ch.6.65 1Ch.6.66 1Ch.6.67 1Ch.6.68 1Ch.6.69 1Ch.6.70 1Ch.6.71 1Ch.6.72 1Ch.6.73 1Ch.6.74 1Ch.6.75 1Ch.6.76 1Ch.6.77 1Ch.6.78 1Ch.6.79 1Ch.6.80 1Ch.6.81 Jos.20.7 Jos.20.8 Jos.20.9 Jos.21.19 Jos.21.26 Jos.21.33 Jos.21.38 Jos.21.39 | hebron shechem golan kedesh bezer ramoth libnah jattir eshtemoa holon debir ashan beth-shemesh geba alemeth-h5964g anathoth gezer kibzaim beth-horon-lower aijalon gath-rimmon taanach ibleam ashtaroth kishion daberath remeth en-gannim mishal abdon helkath rehob hammath kiriathaim-h7156i dimnah chesulloth jahaz kedemoth mephaath mahanaim heshbon jazer | Do the six missing places correspond to the six cities of refuge?
The assigned totals add to forty-eight. The names printed in Chronicles give forty-two. The gap of six cannot be explained by removing the cities of refuge. All six of those cities are present among the forty-two. -/
theorem six (awards printed : List Nat)
    (refuges named : List Catalog.Entry)
    (promised : awards = [13,10,13,12])
    (listed : printed = [11,8,13,10])
    (r : refuges = [Catalog.hebron,Catalog.shechem,Catalog.golan,Catalog.kedesh,Catalog.bezer,
       Catalog.ramoth])
    (n : named = [Catalog.hebron,Catalog.libnah,Catalog.jattir,Catalog.eshtemoa,Catalog.holon,
       Catalog.debir,Catalog.ashan,Catalog.«beth-shemesh»,Catalog.geba,Catalog.«alemeth-h5964g»,
       Catalog.anathoth,Catalog.shechem,Catalog.gezer,Catalog.kibzaim,
       Catalog.«beth-horon-lower»,Catalog.aijalon,Catalog.«gath-rimmon»,Catalog.taanach,
       Catalog.ibleam,Catalog.golan,Catalog.ashtaroth,Catalog.kishion,Catalog.daberath,
       Catalog.remeth,Catalog.«en-gannim»,Catalog.mishal,Catalog.abdon,Catalog.helkath,
       Catalog.rehob,Catalog.kedesh,Catalog.hammath,Catalog.«kiriathaim-h7156i»,Catalog.dimnah,
       Catalog.chesulloth,Catalog.bezer,Catalog.jahaz,Catalog.kedemoth,Catalog.mephaath,
       Catalog.ramoth,Catalog.mahanaim,Catalog.heshbon,Catalog.jazer]) :
    awards.sum = 48 ∧ printed.sum = named.length ∧ named.length = 42 ∧
    awards.sum - named.length = refuges.length ∧ named.Nodup ∧
    (named.filter (fun x => refuges.contains x)) = refuges ∧
    (named.filter (fun x => !refuges.contains x)).length = 36 := by
  rw [promised,listed,r,n]
  decide

/-! 1Ch.6.54 1Ch.6.55 1Ch.6.56 1Ch.6.57 1Ch.6.58 1Ch.6.59 1Ch.6.60 1Ch.6.61 1Ch.6.62 1Ch.6.63 1Ch.6.64 1Ch.6.65 1Ch.6.66 1Ch.6.67 1Ch.6.68 1Ch.6.69 1Ch.6.70 1Ch.6.71 1Ch.6.72 1Ch.6.73 1Ch.6.74 1Ch.6.75 1Ch.6.76 1Ch.6.77 1Ch.6.78 1Ch.6.79 1Ch.6.80 1Ch.6.81 Jos.20.7 Jos.20.8 Jos.20.9 Jos.21.19 Jos.21.26 Jos.21.33 Jos.21.38 Jos.21.39 Num.35.6 Num.35.7 | aaron hebron kohath shechem gershon golan kedesh merari bezer ramoth | Which two counts give forty-two and what distinguishes them?
In Joshua the forty-two are counted after setting the refuge cities aside. In Chronicles the same number is the sum of the four lists before taking out any refuge city. Taking out the same numbers in each family leaves thirty-six. -/
theorem fortyTwo (refuge : Talmud.Person → List Catalog.Entry)
    (p : refuge Catalog.aaron = [Catalog.hebron])
    (q : refuge Catalog.kohath = [Catalog.shechem])
    (r : refuge Catalog.gershon = [Catalog.golan,Catalog.kedesh])
    (s : refuge Catalog.merari = [Catalog.bezer,Catalog.ramoth])
    (total printed : Talmud.Person → Nat)
    (a : total Catalog.aaron = 13)
    (k : total Catalog.kohath = 10)
    (g : total Catalog.gershon = 13)
    (m : total Catalog.merari = 12)
    (la : printed Catalog.aaron = 11)
    (lk : printed Catalog.kohath = 8)
    (lg : printed Catalog.gershon = 13)
    (lm : printed Catalog.merari = 10) :
    let lots := [Catalog.aaron,Catalog.kohath,Catalog.gershon,Catalog.merari]
    let fewer := fun (count : Talmud.Person → Nat) => lots.map (fun x => count x - (refuge x).length)
    (fewer total).sum = (lots.map printed).sum ∧ (fewer total).sum = 42 ∧
    (fewer printed).sum = 36 ∧ (fewer total).sum - (fewer printed).sum = (lots.flatMap refuge).length := by
  obtain ⟨_,count,early⟩ := FieldsAndCities.refuges refuge p q r s total a k g m
  refine ⟨early.trans ?_,early,?_,?_⟩
  · simp only [List.map_cons,List.map_nil,la,lk,lg,lm]
    rfl
  · simp only [List.map_cons,List.map_nil,p,q,r,s,la,lk,lg,lm]
    rfl
  · dsimp only
    rw [early,count]
    simp only [List.map_cons,List.map_nil,p,q,r,s,la,lk,lg,lm]
    rfl

end Bible.LeviticalTowns
