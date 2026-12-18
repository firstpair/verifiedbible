import Bible.Catalog

namespace Bible.ShipNames

/-! Gen.7.13 Gen.9.18 | noah shem ham japheth canaan-h3667g | Does the notice of Cham’s son add a fourth brother to the ark party?
The sons named at entry and departure are Sem, Cham and Japheth. Noe is their father. Chanaan occurs in the statement of parentage. He is outside this list of brothers. -/
theorem brothers :
    [Catalog.noah, Catalog.shem, Catalog.ham, Catalog.japheth].Nodup ∧
    Catalog.«canaan-h3667g» ∉ [Catalog.shem, Catalog.ham, Catalog.japheth] := by
  decide

/-! Gen.8.4 Gen.8.5 | ararat | Did the ark rest before the tops of the mountains appeared?
The Douay text calls the mountains Armenia. The directory uses Ararat. Rest in month seven precedes the sight of the tops in month ten, independently of the day of the month. -/
theorem rest (monthOfRest : Catalog.Entry → Nat) (visible : Nat)
    (rested : monthOfRest Catalog.ararat = 7) (tops : visible = 10) :
    monthOfRest Catalog.ararat < visible := by
  rw [rested, tops]
  decide

/-! Exo.2.3 Exo.2.5 Exo.2.6 Exo.2.9 Exo.2.10 | nile pharaoh-h6547i daughter-of-pharaoh-h6547o moses hebrews | How does the child at the river enter the royal household?
The princess recognizes a Hebrew child and later adopts him. The family link to Pharao belongs to her. The three premises give one witness for the discovery, kinship and adoption without making the king the rescuer. -/
theorem basket (daughter adopts : Talmud.Person → Talmud.Person → Prop)
    (finds : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (kin : daughter Catalog.«daughter-of-pharaoh-h6547o» Catalog.«pharaoh-h6547i»)
    (river : finds Catalog.«daughter-of-pharaoh-h6547o» Catalog.nile Catalog.hebrews)
    (home : adopts Catalog.«daughter-of-pharaoh-h6547o» Catalog.moses) :
    ∃ p, daughter p Catalog.«pharaoh-h6547i» ∧ finds p Catalog.nile Catalog.hebrews ∧
      adopts p Catalog.moses := by
  exact ⟨_, kin, river, home⟩

/-! Num.24.24 | italy assyria eber hebrews | Does victory over the named peoples guarantee survival?
The Douay galleys come from Italy. The Hebrew names Eber where the English has Hebrews. The two keys record that correspondence, without making the ancestor a combatant. Even victory over both targets is followed by the attackers’ end. -/
theorem galleys (render : Talmud.Person → Catalog.Entry)
    (overcomes : Catalog.Entry → Catalog.Entry → Prop) (survives : Catalog.Entry → Prop)
    (reading : render Catalog.eber = Catalog.hebrews)
    (first : overcomes Catalog.italy Catalog.assyria)
    (second : overcomes Catalog.italy (render Catalog.eber))
    (endOfFleet : ¬survives Catalog.italy) :
    ¬(∀ p, overcomes p Catalog.assyria → overcomes p Catalog.hebrews → survives p) := by
  rw [reading] at second
  exact fun rule => endOfFleet (rule _ first second)

/-! Jdg.5.17 | asher dan gilead jordan | Does the song give the three groups one station?
The verse distinguishes Galaad beyond the Jordan, Dan with the ships and Aser at the havens. The Aser key supplies a tribal label through the ancestor. The three descriptions are different even if some activities could occur together. -/
theorem stations (position : Catalog.Entry → String) (tribe : Talmud.Person → String)
    (east : position Catalog.gilead = "beyond Jordan")
    (boats : position Catalog.dan = "ships") (coast : tribe Catalog.asher = "havens") :
    [position Catalog.gilead, position Catalog.dan, tribe Catalog.asher].Nodup := by
  rw [east, boats, coast]
  decide

/-! 1Ki.5.8 1Ki.5.9 | hiram solomon lebanon | Who determines where the timber floats are landed?
Hiram undertakes transport from Libanus to a place designated by Solomon. If the indicated port changes, a delivery following that instruction must change with it. -/
theorem timber (designates : Talmud.Person → Catalog.Entry)
    (lands : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (agreement : lands Catalog.hiram Catalog.lebanon = designates Catalog.solomon)
    (port : Catalog.Entry) (other : port ≠ designates Catalog.solomon) :
    lands Catalog.hiram Catalog.lebanon ≠ port := by
  rw [agreement]
  exact Ne.symm other

/-! 1Ki.9.26 1Ki.9.27 1Ki.9.28 | ezion-geber elath red-sea ophir solomon | Does the location of the shipyard identify the source of the gold?
Asiongaber is near Ailath on the Red Sea. The 420 talents are brought from Ophir. Each of the three geographical labels used to locate the yard differs from the cargo source. -/
theorem goldSource :
    Catalog.ophir ∉ [Catalog.«ezion-geber», Catalog.elath, Catalog.«red-sea»] := by
  decide

/-! 1Ki.10.22 Jon.1.3 | tarshish joppa jonah | Can a common destination identify the ship?
The royal voyage and the ship Jonas boards at Joppe share the destination Tharsis in the Douay text. Two distinct vessels can have that destination even if only one carries Jonas. -/
theorem destination : ∃ route : Bool → Catalog.Entry, ∃ aboard : Talmud.Person → Bool → Prop,
    route true = Catalog.tarshish ∧ route false = Catalog.tarshish ∧
    aboard Catalog.jonah true ∧ ¬aboard Catalog.jonah false := by
  exact ⟨fun _ => Catalog.tarshish, fun _ ship => ship = true, rfl, rfl, rfl, by decide⟩

/-! 1Ki.22.49 1Ki.22.50 2Ch.20.35 2Ch.20.36 | jehoshaphat ahaziah-h0274g ahab judah | Must the agreement and the rejected request have the same object?
Chronicles describes joint construction. Kings reports refusal of a request to send servants. The Judah key marks the kingdom through its ancestral label. Agreement on building and refusal on staffing force a distinction between the two proposals in this model. -/
theorem proposals (Proposal : Type) (build crew : Proposal)
    (accepts : Talmud.Person → Talmud.Person → Proposal → Prop)
    (partnership : accepts Catalog.jehoshaphat Catalog.«ahaziah-h0274g» build)
    (refusal : ¬accepts Catalog.jehoshaphat Catalog.«ahaziah-h0274g» crew) :
    build ≠ crew := by
  intro same
  rw [same] at partnership
  exact refusal partnership

/-! 1Ki.22.50 2Ch.20.35 | ahaziah-h0274g ahab jehoshaphat judah | Which king is the son and which is his partner?
Ochozias is identified through Achab, Josaphat through Juda. These are distinct roles. Reading the second relation as a regnal label avoids treating the ancestor Juda as Josaphat’s father. -/
theorem kings (father realmKey : Talmud.Person → Talmud.Person)
    (parent : father Catalog.«ahaziah-h0274g» = Catalog.ahab)
    (realm : realmKey Catalog.jehoshaphat = Catalog.judah) :
    father Catalog.«ahaziah-h0274g» ≠ realmKey Catalog.jehoshaphat := by
  rw [parent, realm]
  decide

/-! 2Ch.20.37 | eliezer-h0461l dodavahu mareshah jehoshaphat | Which Eliezer speaks after the building of the ships?
The speaker is the son of Dodau of Maresa. These identifying relations pick out a witness to the warning addressed to Josaphat. -/
theorem warning (son warns : Talmud.Person → Talmud.Person → Prop)
    (fromTown : Talmud.Person → Catalog.Entry → Prop)
    (kin : son Catalog.«eliezer-h0461l» Catalog.dodavahu)
    (town : fromTown Catalog.dodavahu Catalog.mareshah)
    (speech : warns Catalog.«eliezer-h0461l» Catalog.jehoshaphat) :
    ∃ p f, son p f ∧ fromTown f Catalog.mareshah ∧ warns p Catalog.jehoshaphat := by
  exact ⟨_, _, kin, town, speech⟩

/-! Isa.43.14 | babylon chaldea | Does glorying in ships protect the Chaldeans?
The address concerns Babylon. The Chaldeans who glory in their ships are themselves brought down. Taking the regional key for its people supplies a counterexample to protection by maritime prestige. -/
theorem prestige (boasts : Catalog.Entry → Prop) (broughtLowAt : Catalog.Entry → Catalog.Entry → Prop)
    (ships : boasts Catalog.chaldea) (fall : broughtLowAt Catalog.chaldea Catalog.babylon) :
    ¬(∀ p port, boasts p → ¬broughtLowAt p port) := by
  exact fun rule => rule Catalog.chaldea Catalog.babylon ships fall

/-! Ezk.27.5 Ezk.27.6 | hermon-mount lebanon bashan tyre | Do the planks, masts and oars of Tyre have a common source?
The inventory gives fir from Sanir, cedars from Libanus and oak from Basan. The directory follows Deuteronomy 3:9 in indexing Sanir with Hermon. -/
theorem shipyard (source : String → Catalog.Entry)
    (planks : source "planks" = Catalog.«hermon-mount»)
    (masts : source "masts" = Catalog.lebanon)
    (oars : source "oars" = Catalog.bashan) :
    [source "planks", source "masts", source "oars"].Nodup := by
  rw [planks, masts, oars]
  decide

/-! Ezk.27.8 Ezk.27.9 | sidon arvad tyre gebal | Are the rowers, pilots and craftsmen one list?
The Hebrew and Russian readings name Arvad beside Sidon where the Douay text has Arabians. In the Arvad reading, the rowers’ two place names omit both Tyre, whose wise men pilot the vessel, and Gebal, whose men work on its equipment. -/
theorem crew :
    Catalog.tyre ∉ [Catalog.sidon, Catalog.arvad] ∧
    Catalog.gebal ∉ [Catalog.sidon, Catalog.arvad] := by
  decide

/-! Ezk.30.9 | cush egypt | Whose confidence is shaken on the day of Egypt?
Messengers go out by ship to Ethiopia. The land whose day is announced and the land receiving the alarm occupy distinct positions in this warning. -/
theorem alarm (target : Catalog.Entry → Catalog.Entry)
    (message : target Catalog.egypt = Catalog.cush) :
    target Catalog.egypt ≠ Catalog.egypt := by
  rw [message]
  decide

/-! Dan.11.30 | romans | Can the arrival of the galleys and the Romans leave the campaign unchanged?
The Douay account connects the encounter with a reverse and return. With both links in place, continued advance without return is excluded. -/
theorem reversal (arrives : Catalog.Entry → Prop) (repulsed returns : Prop)
    (fleet : arrives Catalog.romans) (impact : arrives Catalog.romans → repulsed)
    (retreat : repulsed → returns) : ¬¬returns := by
  exact fun stays => stays (retreat (impact fleet))

/-! 1Ma.13.27 1Ma.13.28 1Ma.13.29 1Ma.13.30 | simon-thasi modin-ma | Where are the ships that sailors can see?
Simon’s carved ships belong to the memorial at Modin. Visibility from the sea does not imply that the object seen is afloat. -/
theorem carvings (Object : Type) (work : Talmud.Person → Catalog.Entry → Object)
    (visible afloat : Object → Prop)
    (seen : visible (work Catalog.«simon-thasi» Catalog.«modin-ma»))
    (fixed : ¬afloat (work Catalog.«simon-thasi» Catalog.«modin-ma»)) :
    ¬(∀ p, visible p → afloat p) := by
  exact fun claim => fixed (claim _ seen)

/-! 1Ma.15.37 2Ma.14.1 | tryphon orthosias demetrius-seleucus tripolis | Are the two reported movements through the same port?
Tryphon escapes by ship to Orthosias. The report about Demetrius names Tripolis. Comparing the place references leaves the timings of the two accounts open. -/
theorem ports (port : Talmud.Person → Catalog.Entry)
    (escape : port Catalog.tryphon = Catalog.orthosias)
    (arrival : port Catalog.«demetrius-seleucus» = Catalog.tripolis) :
    port Catalog.tryphon ≠ port Catalog.«demetrius-seleucus» := by
  rw [escape, arrival]
  decide

/-! 2Ma.12.8 2Ma.12.9 | jamnites jabneel jerusalem | How far away was the harbour fire visible?
The Jamnites’ harbour is indexed at Jamnia. Its fire was visible at Jerusalem, 240 furlongs away. This gives a lower bound on the reach of the light in that direction. -/
theorem fire (harbour : Catalog.Entry → Catalog.Entry) (distance : Catalog.Entry → Catalog.Entry → Nat)
    (reach : Nat) (town : harbour Catalog.jamnites = Catalog.jabneel)
    (span : distance Catalog.jabneel Catalog.jerusalem = 240)
    (visible : distance (harbour Catalog.jamnites) Catalog.jerusalem ≤ reach) : 240 ≤ reach := by
  rw [town, span] at visible
  exact visible

/-! Mat.4.21 Mat.4.22 | james john-g2491h zebedee jesus | What makes the two men in the boat brothers?
The two brothers have the same named father, Zebedee. The call finds both sons with him. -/
theorem brothersInBoat (father : Talmud.Person → Talmud.Person)
    (james : father Catalog.james = Catalog.zebedee)
    (john : father Catalog.«john-g2491h» = Catalog.zebedee) :
    father Catalog.james = father Catalog.«john-g2491h» ∧ Catalog.james ≠ Catalog.«john-g2491h» := by
  exact ⟨james.trans john.symm, by decide⟩

/-! Mat.15.39 Mrk.8.10 | magadan | Does one directory link require identical wording?
Matthew has Magedan and Mark has Dalmanutha. Linking both to one entry does not equate the printed names or establish exact archaeological identity. -/
theorem coasts (index : String → Catalog.Entry)
    (matthew : index "Magedan" = Catalog.magadan)
    (mark : index "Dalmanutha" = Catalog.magadan) :
    index "Magedan" = index "Dalmanutha" ∧ "Magedan" ≠ "Dalmanutha" := by
  exact ⟨matthew.trans mark.symm, by decide⟩

/-! Luk.8.26 Luk.8.37 | galilee gerasa jesus | Does crossing back make the two directions identical?
The country of the Gerasens is opposite Galilee. Reversing the ordered endpoints gives a different leg of the journey. -/
theorem crossing :
    (Catalog.galilee, Catalog.gerasa) ≠ (Catalog.gerasa, Catalog.galilee) := by
  decide

/-! Jhn.6.17 Jhn.6.23 Jhn.6.24 | capernaum rakkath | Where do the other boats come from, and where do the people go?
The other boats come from Tiberias. The people embark and seek Jesus at Capharnaum. The origin of the boats is distinct from the destination of the search. -/
theorem otherBoats (origin destinationPlace : Catalog.Entry)
    (tiberias : origin = Catalog.rakkath) (search : destinationPlace = Catalog.capernaum) :
    origin ≠ destinationPlace := by
  rw [tiberias, search]
  decide

/-! Act.20.13 Act.20.14 | paul assos | Can land and sea travellers meet without following the same route?
Paul plans to go by land while his companions sail. Both journeys end at Assos, where he joins them. Agreement of endpoints therefore need not determine the mode of travel. -/
theorem rendezvous (overland : Talmud.Person → Catalog.Entry)
    (plan : overland Catalog.paul = Catalog.assos) :
    ∃ finish : Bool → Catalog.Entry, finish true = overland Catalog.paul ∧
      finish false = Catalog.assos ∧ ¬(∀ a b, finish a = finish b → a = b) := by
  refine ⟨fun _ => Catalog.assos, plan.symm, rfl, ?_⟩
  intro unique
  exact Bool.noConfusion (unique true false rfl)

/-! Act.21.3 | cyprus syria tyre | Does sighting Cyprus identify it as the unloading port?
The travellers leave Cyprus on the left and sail into Syria. The cargo is to be unloaded at Tyre. The sighted island is distinct from both named destinations. -/
theorem cargo :
    Catalog.cyprus ∉ [Catalog.syria, Catalog.tyre] := by
  decide

/-! Gen.49.13 Jdg.5.17 | zebulun sidon asher dan gilead jordan | Does a reference to the shore single out a tribe?
Zabulon’s blessing reaches toward Sidon. In the song, Galaad stays beyond the Jordan and Aser by the shore. Using the names of the tribal ancestors as labels, the two shore descriptions defeat a unique identification. -/
theorem shore (bySea : Talmud.Person → Prop) (beyond : Catalog.Entry → Catalog.Entry → Prop)
    (extent : Talmud.Person → Catalog.Entry)
    (blessing : bySea Catalog.zebulun ∧ extent Catalog.zebulun = Catalog.sidon)
    (song : beyond Catalog.gilead Catalog.jordan ∧ bySea Catalog.asher) :
    ¬(∀ a b, bySea a → bySea b → a = b) ∧ beyond Catalog.gilead Catalog.jordan := by
  refine ⟨?_, song.1⟩
  intro unique
  exact (by decide : Catalog.zebulun ≠ Catalog.asher) (unique _ _ blessing.1 song.2)

/-! 1Ki.9.26 2Ch.8.17 | solomon ezion-geber elath edom red-sea | What geographical description do the two accounts share?
Both put the coastal site of Solomon’s activity in Edom on the Red Sea. Taking the place identifications as premises, the accounts agree on the region and the sea. -/
theorem coastline (region coast : Catalog.Entry → Catalog.Entry)
    (kings : region Catalog.«ezion-geber» = Catalog.edom ∧ coast Catalog.«ezion-geber» = Catalog.«red-sea»)
    (chronicles : region Catalog.elath = Catalog.edom ∧ coast Catalog.elath = Catalog.«red-sea») :
    region Catalog.«ezion-geber» = region Catalog.elath ∧
    coast Catalog.«ezion-geber» = coast Catalog.elath := by
  exact ⟨kings.1.trans chronicles.1.symm, kings.2.trans chronicles.2.symm⟩

/-! 2Ch.20.35 2Ch.20.36 | jehoshaphat ahaziah-h0274g israel judah | Do the partners in shipbuilding rule the same kingdom?
The directory uses ancestral keys for the two kingdoms. Here Israel and Juda label the realms of Ochozias and Josaphat. Neither ancestor is a party to the agreement. -/
theorem realms (kingdom : Talmud.Person → Talmud.Person)
    (south : kingdom Catalog.jehoshaphat = Catalog.judah)
    (north : kingdom Catalog.«ahaziah-h0274g» = Catalog.israel) :
    kingdom Catalog.jehoshaphat ≠ kingdom Catalog.«ahaziah-h0274g» := by
  rw [south, north]
  decide

/-! 2Ch.2.16 | lebanon joppa jerusalem | Which part of the timber route is promised by sea?
The floats go from Libanus to Joppe. The recipient is responsible for the next leg to Jerusalem. A continuous route can change hands at the port. -/
theorem floats (sea onward : Catalog.Entry → Catalog.Entry → Prop)
    (delivery : sea Catalog.lebanon Catalog.joppa) (collection : onward Catalog.joppa Catalog.jerusalem) :
    ∃ port, sea Catalog.lebanon port ∧ onward port Catalog.jerusalem := by
  exact ⟨Catalog.joppa, delivery, collection⟩

/-! 2Ma.12.3 2Ma.12.4 2Ma.12.5 2Ma.12.6 | joppa machabeus | How precise is the death toll in the account of Judas at Joppe?
The narrative gives a lower bound of two hundred dead. Both two hundred and two hundred and one satisfy that bound, so the number alone cannot determine an exact toll. -/
theorem report (possible : Talmud.Person → Catalog.Entry → Nat → Prop)
    (bound : ∀ n, possible Catalog.machabeus Catalog.joppa n ↔ 200 ≤ n) :
    ∃ x y, possible Catalog.machabeus Catalog.joppa x ∧
      possible Catalog.machabeus Catalog.joppa y ∧ x ≠ y := by
  exact ⟨200, 201, (bound _).mpr (by decide), (bound _).mpr (by decide), by decide⟩

/-! Mat.14.28 Mat.14.29 Mat.14.30 Mat.14.31 Mat.14.32 | peter jesus | Who comes toward whom, and who reaches out?
Peter moves toward Jesus. When Peter begins to sink, Jesus reaches for him. Treating the two actions as one ordered pair would exchange the persons. -/
theorem rescue :
    (Catalog.peter, Catalog.jesus) ≠ (Catalog.jesus, Catalog.peter) := by
  decide

/-! Mrk.6.45 Mrk.6.53 | bethsaida chinnereth | Which place is the goal and which is the reported landfall?
The command names Bethsaida. The landing is described by the region of Genezareth. The difference in labels alone does not decide whether the route changed. -/
theorem orders (goal arrival : Catalog.Entry)
    (command : goal = Catalog.bethsaida) (landing : arrival = Catalog.chinnereth) :
    goal ≠ arrival := by
  rw [command, landing]
  decide

/-! Act.28.13 Act.28.14 Act.28.15 Act.28.16 | puteoli rome forum-of-appius three-taverns paul | Did the welcome precede arrival in Rome?
The travellers stop in Puteoli, meet people from Rome on the way and then enter Rome. If both meetings fall between the stop and arrival, both precede the endpoint without choosing their order. -/
theorem meetings (time : Catalog.Entry → Nat)
    (forum : time Catalog.puteoli < time Catalog.«forum-of-appius» ∧
      time Catalog.«forum-of-appius» < time Catalog.rome)
    (taverns : time Catalog.puteoli < time Catalog.«three-taverns» ∧
      time Catalog.«three-taverns» < time Catalog.rome) :
    time Catalog.puteoli < time Catalog.rome ∧
    max (time Catalog.«forum-of-appius») (time Catalog.«three-taverns») < time Catalog.rome := by
  omega

end Bible.ShipNames
