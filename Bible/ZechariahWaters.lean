import Bible.Catalog
import Bible.Zechariah
import Bible.ZechariahAgreements

namespace Bible.ZechariahWaters

/-! Zec.9.1 Zec.9.2 Zec.9.3 Zec.9.4 Zec.9.5 Zec.9.6 Zec.9.7 Amo.1.8 | israel hadrach philistia ekron jebusites judah damascus hamath tyre sidon ashkelon gaza ashdod | Which three sites in the Philistine oracle already occur in Amos’s warning about the coast?
The address to the tribes of Israel moves from Hadrach, Damascus and Emath to Tyre and Sidon before giving four cities. Compare those four with the three cities named after Gaza in Amos 1:8. The last of Zechariah’s analogies compares Accaron to a Jebusite. -/
theorem coastal (oracle : Talmud.Person → Catalog.Entry → Prop)
    (likens : Catalog.Entry → Catalog.Entry → Prop)
    (governor : Talmud.Person → Prop)
    (land : oracle Catalog.israel Catalog.hadrach)
    (coast : oracle Catalog.israel Catalog.philistia)
    (comparison : likens Catalog.ekron Catalog.jebusites)
    (rule : governor Catalog.judah) :
    let first := [Catalog.hadrach,Catalog.damascus,Catalog.hamath,Catalog.tyre,Catalog.sidon]
    let cities := [Catalog.ashkelon,Catalog.gaza,Catalog.ekron,Catalog.ashdod]
    let others := [Catalog.ashdod,Catalog.ashkelon,Catalog.ekron]
    oracle Catalog.israel Catalog.hadrach ∧ oracle Catalog.israel Catalog.philistia ∧ likens Catalog.ekron Catalog.jebusites ∧ governor Catalog.judah ∧
    (first ++ cities).Nodup ∧ cities.filter (fun c => !others.contains c) = [Catalog.gaza] := by
  exact ⟨land,coast,comparison,rule,by decide,by decide⟩

/-! Zec.9.10 Zec.9.13 | ephraim jerusalem gentile euphrates judah greece | How can the proclamation of peace and the bending of Judah as a bow belong in the same argument?
The oracle takes the chariot from Ephraim and the horse from Jerusalem, with peace addressed to the nations and a reach from the river to the end of the earth. Later the bow stands for Judah and the sons of Sion are raised against Greece. Applying a ban on a material weapon to the people in the image would require another premise. -/
theorem bow (removedFrom : Talmud.Person → Prop)
    (horseGone peace limit : Catalog.Entry → Prop)
    (bow : Talmud.Person → Prop)
    (against : Catalog.Entry → Catalog.Entry → Prop)
    (chariot : removedFrom Catalog.ephraim)
    (horse : horseGone Catalog.jerusalem)
    (word : peace Catalog.gentile)
    (river : limit Catalog.euphrates)
    (image : bow Catalog.judah)
    (sons : against Catalog.jerusalem Catalog.greece) :
    removedFrom Catalog.ephraim ∧ horseGone Catalog.jerusalem ∧ limit Catalog.euphrates ∧ against Catalog.jerusalem Catalog.greece ∧
    ¬ (peace Catalog.gentile → ¬ ∃ p, bow p) := by
  exact ⟨chariot,horse,river,sons,fun h => h word ⟨_,image⟩⟩

/-! Zec.10.3 Zec.10.6 Zec.10.7 Zec.11.14 Zec.12.1 Zec.12.2 | judah joseph ephraim israel | Does the promise to strengthen two houses imply that their brotherhood cannot be broken?
The flock of Judah and the house of Joseph receive promises of help. Ephraim is the comparison for courage. When the second staff is broken the text names Judah and Israel. These are different descriptions of the parties. A common benefit alone gives no rule of permanent unity. -/
theorem staff (helped brave : Talmud.Person → Prop)
    (united : Talmud.Person → Talmud.Person → Prop)
    (strength : helped Catalog.judah)
    (rescue : helped Catalog.joseph)
    (comparison : brave Catalog.ephraim)
    (cut : ¬ united Catalog.judah Catalog.israel) :
    brave Catalog.ephraim ∧ ¬ (helped Catalog.judah → helped Catalog.joseph → united Catalog.judah Catalog.israel) := by
  exact ⟨comparison,fun h => cut (h strength rescue)⟩

/-! Zec.10.10 Zec.10.11 Zec.11.1 Zec.11.2 Zec.11.3 | egypt assyria gilead lebanon bashan jordan nile | Which destination in the return oracle reappears in the lament for the forest?
Egypt and Assyria are the origins. Galaad and Lebanon are the destinations. The sea crossing and the depths of the river belong to the return. The next oracle names the cedars, oaks and the pride of the Jordan. Only Lebanon belongs to both geographical lists. -/
theorem cedars :
    let origins := [Catalog.egypt,Catalog.assyria]
    let destinations := [Catalog.gilead,Catalog.lebanon]
    let loss := [(Catalog.lebanon,"cedars"),(Catalog.bashan,"oaks"),(Catalog.jordan,"pride")]
    let rivers := [Catalog.nile,Catalog.jordan]
    (origins ++ destinations).Nodup ∧ destinations.filter (loss.map Prod.fst).contains = [Catalog.lebanon] ∧
    rivers.filter (loss.map Prod.fst).contains = [Catalog.jordan] := by
  decide

/-! Zec.12.1 Zec.12.2 Zec.12.3 Zec.12.4 Zec.12.5 Zec.12.6 Zec.12.7 Zec.12.8 Zec.12.9 Zec.12.10 Zec.13.1 | israel judah david jerusalem | Do the house of David and the inhabitants of Jerusalem remain distinct recipients of the later promise?
The burden on Israel moves from siege to protection. Judah’s tents are saved so that neither the house nor the city may boast against Judah. Both groups named in the promise of prayer appear again when the fountain is opened. Model their members without assuming the groups disjoint. -/
theorem fountain (house : Talmud.Person → Nat → Prop)
    (city : Catalog.Entry → Nat → Prop)
    (saved burden : Talmud.Person → Prop)
    (spirit water : Nat → Prop)
    (oracle : burden Catalog.israel)
    (tents : saved Catalog.judah)
    (grace : ∀ n, house Catalog.david n ∨ city Catalog.jerusalem n → spirit n)
    (flow : ∀ n, house Catalog.david n ∨ city Catalog.jerusalem n → water n) :
    burden Catalog.israel ∧ saved Catalog.judah ∧ ∀ n, house Catalog.david n ∨ city Catalog.jerusalem n → spirit n ∧ water n := by
  exact ⟨oracle,tents,fun n h => ⟨grace n h,flow n h⟩⟩

/-! Zec.12.10 Zec.12.11 Zec.12.12 Zec.12.13 | david nathan-h5416g levi shimei-h8096g | Do different verse boundaries change the order of the four mourning families?
All five texts place the house of David first. The house of Nathan follows in the same verse in Hebrew and Russian and opens the next verse in English, Latin and Italian. The house of Levi and the family of Semei follow in all five. -/
theorem family :
    let west := [(Catalog.david,12),(Catalog.«nathan-h5416g»,13),(Catalog.levi,13),(Catalog.«shimei-h8096g»,13)]
    let east := [(Catalog.david,12),(Catalog.«nathan-h5416g»,12),(Catalog.levi,13),(Catalog.«shimei-h8096g»,13)]
    west.map Prod.fst = east.map Prod.fst ∧ (west.map Prod.fst).Nodup ∧
    ((west.zip east).filter (fun p => p.1.2 != p.2.2)).map (fun p => p.1.1) = [Catalog.«nathan-h5416g»] := by
  decide

/-! Zec.13.5 | adam | Is the husbandman’s example named alike in every translation?
The three Western editions have Adam or Adamo. Russian describes an unspecified man. These four readings suffice to disprove uniform naming without settling the interpretation of the Hebrew noun. -/
theorem farmer :
    let lines := [("Adam is my example",some Catalog.adam),("Adam exemplum meum",some Catalog.adam),("Adamo è stato il mio modello",some Catalog.adam),("некто",none)]
    (lines.filterMap Prod.snd).length = 3 ∧ (lines.filterMap Prod.snd).eraseDups = [Catalog.adam] ∧
    lines.any (fun p => p.2.isNone) = true := by
  decide

/-! Zec.14.2 Zec.14.4 Zec.14.5 Amo.1.1 | olives-mount jerusalem azal uzziah judah amos | Does the comparison with an earlier flight give the site of the future escape the same date?
The mountain faces Jerusalem on the east. The valley reaches the point indexed as Azal. The comparison names an earthquake under Ozias king of Judah. Amos also dates his words by an earthquake in that reign. If the comparison refers to that event, precede the remembered flight by two years to locate the words of Amos. -/
theorem quake (faces reaches : Catalog.Entry → Catalog.Entry → Prop)
    (king : Talmud.Person → Talmud.Person → Prop)
    (date : Talmud.Person → Nat)
    (quake remembered : Nat)
    (east : faces Catalog.«olives-mount» Catalog.jerusalem)
    (valley : reaches Catalog.«olives-mount» Catalog.azal)
    (reign : king Catalog.uzziah Catalog.judah)
    (two : date Catalog.amos + 2 = quake)
    (reading : remembered = quake) :
    king Catalog.uzziah Catalog.judah ∧ (∃ mountain, faces mountain Catalog.jerusalem ∧ reaches mountain Catalog.azal) ∧ remembered - date Catalog.amos = 2 := by
  refine ⟨reign,⟨_,east,valley⟩,?_⟩
  omega

/-! Zec.14.8 | jerusalem | If Jerusalem’s summer outflow to the eastern sea exceeds its winter outflow by three units, by how much does the total increase?
Divide each season’s water equally between the seas in whole units. With the same source throughout, the change in the total is twice the change in one arm. The numerical example is conditional. -/
theorem equal (summer winter : Catalog.Entry → Nat)
    (east west coldEast coldWest : Nat)
    (hot : east + west = summer Catalog.jerusalem ∧ east = west)
    (cold : coldEast + coldWest = winter Catalog.jerusalem ∧ coldEast = coldWest)
    (rise : east = coldEast + 3) :
    summer Catalog.jerusalem = winter Catalog.jerusalem + 6 ∧ west = coldWest + 3 := by
  omega

/-! Zec.14.10 Zec.14.11 | geba arabah ain-h5871g jerusalem benjamin-gate-h1144m corner-gate tower-of-hananel | Do the two ends of the outer span belong to the list of landmarks inside Jerusalem?
The regional line extends from the hill indexed as Geba toward Remmon, with the plain indexed as the Arabah. The second description uses gates and the tower of Hananeel. The entries distinguish these two scales. -/
theorem gates :
    let outside := [Catalog.geba,Catalog.arabah,Catalog.«ain-h5871g»]
    let city := (Catalog.jerusalem,[Catalog.«benjamin-gate-h1144m»,Catalog.«corner-gate»,Catalog.«tower-of-hananel»])
    outside.filter city.2.contains = [] ∧ (List.cons city.1 city.2).Nodup ∧ outside.Nodup := by
  decide

/-! Zec.14.12 Zec.14.14 Zec.14.16 Zec.14.17 Zec.14.18 Zec.14.19 Zec.14.21 | judah jerusalem egypt | Under the warning about rain, what happens if Egypt has rain?
After the battle, surviving families are to go up year by year to the feast in Jerusalem. Apply the general warning to Egypt. This implication requires taking the warning about rain to include that family. The reference to Judah’s participation in the battle is a separate premise. -/
theorem egypt (battle : Talmud.Person → Catalog.Entry → Prop)
    (visit : Catalog.Entry → Catalog.Entry → Prop)
    (rain : Catalog.Entry → Prop)
    (fight : battle Catalog.judah Catalog.jerusalem)
    (warning : ∀ family, ¬ visit family Catalog.jerusalem → ¬ rain family) :
    battle Catalog.judah Catalog.jerusalem ∧ (rain Catalog.egypt → visit Catalog.egypt Catalog.jerusalem) := by
  exact ⟨fight,Zechariah.rainWarning _ _ (warning _)⟩

end Bible.ZechariahWaters
