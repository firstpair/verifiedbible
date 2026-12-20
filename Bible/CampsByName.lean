import Bible.Catalog
import Bible.Itinerary

namespace Bible.CampsByName

open Itinerary

/-! Num.33.1 Num.33.2 Num.33.3 Num.33.4 Num.33.5 Num.33.6 Num.33.7 | moses aaron israel egypt rameses succoth-h5523h etham pi-hahiroth baal-zephon migdol | Which place starts the written itinerary?
Moses records Israel’s departure from Egypt under his own and Aaron’s leadership. At the first change of direction Phihahiroth is the camp. Beelsephon and Magdal describe its location and do not add two further stops. -/
theorem departure (record : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (start : record Catalog.moses Catalog.aaron Catalog.israel Catalog.egypt = [Catalog.rameses,Catalog.«succoth-h5523h»,Catalog.etham,Catalog.«pi-hahiroth»])
    (landmarks : Catalog.Entry → List Catalog.Entry)
    (near : landmarks Catalog.«pi-hahiroth» = [Catalog.«baal-zephon»,Catalog.migdol]) :
    let first := record Catalog.moses Catalog.aaron Catalog.israel Catalog.egypt
  first.map (·.slug) = places.take 4 ∧ first.head? = some Catalog.rameses ∧
  (landmarks Catalog.«pi-hahiroth»).all (fun k => !first.contains k) = true := by
  rw [start,near]
  decide

/-! Num.33.3 Num.33.5 Num.33.6 Num.33.7 Num.33.8 Num.33.9 Num.33.10 Num.33.11 Num.33.12 Num.33.13 Num.33.14 Num.33.15 Num.33.16 Num.33.17 Num.33.18 Num.33.19 Num.33.20 Num.33.21 Num.33.22 Num.33.23 Num.33.24 Num.33.25 Num.33.26 Num.33.27 Num.33.28 Num.33.29 Num.33.30 Num.33.31 Num.33.32 Num.33.33 Num.33.34 Num.33.35 Num.33.36 Num.33.37 Num.33.41 Num.33.42 Num.33.43 Num.33.44 Num.33.45 Num.33.46 Num.33.47 Num.33.48 | rameses succoth-h5523h etham pi-hahiroth marah elim red-sea sin dophkah alush rephidim sinai-wilderness kibroth-hattaavah hazeroth rithmah rimmon-perez libnah-h3841g rissah kehelathah shepher-mount haradah makheloth tahath-h8480g terah-h8646h mithkah hashmonah moseroth bene-jaakan hor-haggidgad jotbathah abronah ezion-geber kadesh hor-mount zalmonah punon oboth iye-abarim dibon diblathaim abarim-mountains moab-plains | Can every camp be recovered in order from the directory entries and verse numbers?
Pair each place with its first verse in this itinerary. Projecting the directory keys back to strings gives the entire five-edition route. The 42 entries are distinct and give 41 consecutive pairs. The longer interval in the verse numbers at Hor covers Aaron’s death and the notice about Arad. -/
theorem entries (camps : List (Catalog.Entry × Nat))
    (order : camps = [(Catalog.rameses,3),
        (Catalog.«succoth-h5523h»,5),
        (Catalog.etham,6),
        (Catalog.«pi-hahiroth»,7),
        (Catalog.marah,8),
        (Catalog.elim,9),
        (Catalog.«red-sea»,10),
        (Catalog.sin,11),
        (Catalog.dophkah,12),
        (Catalog.alush,13),
        (Catalog.rephidim,14),
        (Catalog.«sinai-wilderness»,15),
        (Catalog.«kibroth-hattaavah»,16),
        (Catalog.hazeroth,17),
        (Catalog.rithmah,18),
        (Catalog.«rimmon-perez»,19),
        (Catalog.«libnah-h3841g»,20),
        (Catalog.rissah,21),
        (Catalog.kehelathah,22),
        (Catalog.«shepher-mount»,23),
        (Catalog.haradah,24),
        (Catalog.makheloth,25),
        (Catalog.«tahath-h8480g»,26),
        (Catalog.«terah-h8646h»,27),
        (Catalog.mithkah,28),
        (Catalog.hashmonah,29),
        (Catalog.moseroth,30),
        (Catalog.«bene-jaakan»,31),
        (Catalog.«hor-haggidgad»,32),
        (Catalog.jotbathah,33),
        (Catalog.abronah,34),
        (Catalog.«ezion-geber»,35),
        (Catalog.kadesh,36),
        (Catalog.«hor-mount»,37),
        (Catalog.zalmonah,41),
        (Catalog.punon,42),
        (Catalog.oboth,43),
        (Catalog.«iye-abarim»,44),
        (Catalog.dibon,45),
        (Catalog.diblathaim,46),
        (Catalog.«abarim-mountains»,47),
        (Catalog.«moab-plains»,48)]) :
    (camps.map fun row => (row.1.slug,row.2)) = route ∧
  (camps.map Prod.fst).Nodup ∧ camps.length = 42 ∧
  (camps.zip camps.tail).length = 41 := by
  rw [order]
  decide

/-! Num.33.7 Num.33.8 Num.33.9 Num.33.10 Num.33.11 Num.33.12 Num.33.13 Num.33.14 Num.33.15 | pi-hahiroth marah elim red-sea sin dophkah alush rephidim sinai-wilderness | Is camping beside the Red Sea the same leg as the crossing?
The return to the shore comes after Mara and Elim. Read the consecutive pairs around the crossing. The shore camp is four legs before the arrival at Raphidim where the account says there is no water to drink. -/
theorem crossing (segment : List Catalog.Entry)
    (way : segment = [Catalog.«pi-hahiroth»,Catalog.marah,Catalog.elim,Catalog.«red-sea»,Catalog.sin,Catalog.dophkah,Catalog.alush,Catalog.rephidim,Catalog.«sinai-wilderness»]) :
    (segment.map (·.slug)) = (places.drop 3).take 9 ∧
  (Catalog.«pi-hahiroth»,Catalog.marah) ∈ segment.zip segment.tail ∧
  (Catalog.«pi-hahiroth»,Catalog.«red-sea») ∉ segment.zip segment.tail ∧
  segment.idxOf Catalog.«red-sea» + 4 = segment.idxOf Catalog.rephidim := by
  rw [way]
  decide

/-! Num.33.35 Num.33.36 Num.33.37 Num.33.38 Num.33.39 Num.33.40 Num.33.41 | kadesh zin hor-mount edom arad negeb canaan israel aaron egypt ezion-geber zalmonah | What separates the departure from Hor from the arrival?
Cades in the wilderness of Sin precedes Hor by Edom. Aaron dies at the age of 123 in the fortieth year after Israel leaves Egypt. Between the arrival and departure the notice of the Chanaanite ruler of Arad in the south adds no new camp. -/
theorem atHor (district : Catalog.Entry → Catalog.Entry)
    (desert : district Catalog.kadesh = Catalog.zin)
    (border : district Catalog.«hor-mount» = Catalog.edom)
    (south : district Catalog.arad = Catalog.negeb)
    (heard : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (news : heard Catalog.canaan Catalog.arad Catalog.israel)
    (death : Talmud.Person → Catalog.Entry → Catalog.Entry × Nat × Nat)
    (whenAt : death Catalog.aaron Catalog.egypt = (Catalog.«hor-mount»,40,123)) :
    district Catalog.kadesh ≠ district Catalog.«hor-mount» ∧ district Catalog.arad ≠ district Catalog.kadesh ∧
  heard Catalog.canaan Catalog.arad Catalog.israel ∧ (death Catalog.aaron Catalog.egypt).2 = (40,123) ∧
  (places.drop 31).take 4 = [Catalog.«ezion-geber».slug,Catalog.kadesh.slug,(death Catalog.aaron Catalog.egypt).1.slug,Catalog.zalmonah.slug] ∧
  Catalog.arad.slug ∉ places := by
  rw [desert,border,south,whenAt]
  exact ⟨by decide,by decide,news,by decide⟩

/-! Num.33.41 Num.33.42 Num.33.43 Num.33.44 Num.33.45 Num.33.46 | iye-abarim iyim dibon moab zalmonah punon oboth diblathaim | How does the short name at departure affect the count of camps?
The two forms for Ijeabarim in consecutive Hebrew verses are distinct keys. Douay repeats the name. Reading the shorter form as the departure from the same stop joins the leg from Oboth to the leg toward Dibongab. -/
theorem oneCamp (stop : Catalog.Entry → Nat)
    (atBorder : stop Catalog.«iye-abarim» = 38)
    (short : stop Catalog.iyim = stop Catalog.«iye-abarim»)
    (next : stop Catalog.dibon = 39)
    (border : Catalog.Entry → Catalog.Entry)
    (land : border Catalog.«iye-abarim» = Catalog.moab) :
    stop Catalog.iyim + 1 = stop Catalog.dibon ∧ Catalog.iyim ≠ Catalog.«iye-abarim» ∧ border Catalog.«iye-abarim» = Catalog.moab ∧
  (places.drop 34).take 6 = [Catalog.zalmonah.slug,Catalog.punon.slug,Catalog.oboth.slug,Catalog.«iye-abarim».slug,Catalog.dibon.slug,Catalog.diblathaim.slug] ∧
  Catalog.iyim.slug ∉ places := by
  rw [short,atBorder,next,land]
  decide

/-! Num.33.46 Num.33.47 Num.33.48 Num.33.49 Num.33.50 Num.33.51 Num.35.1 Num.36.13 | abarim-mountains nebo-mount nebo moab-plains beth-jeshimoth shittim moses israel jordan jericho canaan | Does the last leg take the travelers across the Jordan?
The mountains of Abarim face Nabo. The summit is indexed separately. From the range Israel reaches the plains of Moab by the Jordan, opposite Jericho. The camp stretches from Bethsimoth to Ablesatim. The command to cross into Chanaan is still prospective. -/
theorem bank (summit opposite : Catalog.Entry → Catalog.Entry)
    (top : summit Catalog.«abarim-mountains» = Catalog.«nebo-mount»)
    (faces : opposite Catalog.«abarim-mountains» = Catalog.nebo)
    (edge : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (ends : edge Catalog.«moab-plains» = (Catalog.«beth-jeshimoth»,Catalog.shittim))
    (atRiver : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (word : atRiver Catalog.moses Catalog.israel Catalog.jordan = (Catalog.«moab-plains»,Catalog.jericho))
    (enter : Talmud.Person → Catalog.Entry)
    (command : enter Catalog.israel = Catalog.canaan) :
    legs.getLast? = some (Catalog.«abarim-mountains».slug,(atRiver Catalog.moses Catalog.israel Catalog.jordan).1.slug) ∧
  (edge Catalog.«moab-plains»).1 ≠ (edge Catalog.«moab-plains»).2 ∧
  [enter Catalog.israel,(atRiver Catalog.moses Catalog.israel Catalog.jordan).2,summit Catalog.«abarim-mountains»,opposite Catalog.«abarim-mountains»].all
    (fun p => !places.contains p.slug) = true := by
  rw [word,ends,command,top,faces]
  decide

end Bible.CampsByName
