import Bible.Catalog

namespace Bible.FishingAccounts

/-! Exo.7.18 Exo.7.21 Isa.19.8 | egypt nile | Which river connects the prediction, its fulfilment and the lament for fishers?
The fish die and the Egyptians lose their drinking water as predicted. The later oracle describes fishers mourning on the river. The Nile key links the scenes without requiring a single date. -/
theorem river (predicted occurred : Catalog.Entry → Catalog.Entry → Prop)
    (mourn : Catalog.Entry → Prop)
    (word : predicted Catalog.egypt Catalog.nile)
    (event : occurred Catalog.egypt Catalog.nile)
    (nets : mourn Catalog.nile) : ∃ r, predicted Catalog.egypt r ∧ occurred Catalog.egypt r ∧ mourn r := by
  exact ⟨_,word,event,nets⟩

/-! Num.11.5 | egypt | What price does the recollection attach to fish in Egypt?
The remembered fish cost the speakers nothing. Under that reported price, scaling up the number of portions leaves the purchase price zero. The claim concerns the recollection alone. -/
theorem price (cost : Catalog.Entry → Nat)
    (free : cost Catalog.egypt = 0)
    (portions : Nat) : portions * cost Catalog.egypt = 0 := by
  rw [free,Nat.mul_zero]

/-! 1Ki.4.33 | lebanon solomon | Does the description of Solomon’s subjects stop at trees?
The cedar of Libanus and the hyssop mark the range of plants. Fish appear among the animals discussed by the same speaker. The location qualifies the cedar alone. -/
theorem cedar (trees : Talmud.Person → Catalog.Entry → Prop)
    (fish : Talmud.Person → Prop)
    (plant : trees Catalog.solomon Catalog.lebanon)
    (animal : fish Catalog.solomon) : ∃ p, trees p Catalog.lebanon ∧ fish p := by
  exact ⟨_,plant,animal⟩

/-! 2Ch.33.14 | david judah ophel fish-gate gihon-spring | Which landmarks delimit the work outside the city of David?
The wall west of Gihon runs from the Fish Gate around to Ophel. David identifies the city, and Juda gives the wider setting of the appointments. The two names serve different functions from the wall landmarks. -/
theorem wall : [Catalog.«fish-gate».slug,Catalog.ophel.slug,Catalog.«gihon-spring».slug,Catalog.david.slug,Catalog.judah.slug].eraseDups.length = 5 := by
  decide

/-! Neh.3.3 Zep.1.10 | senaah fish-gate second-quarter | Is the gate built by the sons of Asnaa also a source of the cry?
Nehemias places the family at the Fish Gate. Sophonias locates a cry there and howling in the Second. The two sounds have separate locations. -/
theorem gate (built : Talmud.Person → Catalog.Entry → Prop)
    (cry : Catalog.Entry → Prop)
    (sons : built Catalog.senaah Catalog.«fish-gate»)
    (sound : cry Catalog.«fish-gate») : ∃ p, built Catalog.senaah p ∧ cry p ∧ p ≠ Catalog.«second-quarter» := by
  exact ⟨_,sons,sound,by decide⟩

/-! Neh.12.38 | ephraim-gate yeshanah-gate fish-gate tower-of-hananel tower-of-the-hundred sheep-gate guard-gate | How many gates lie on the route when the towers are counted separately?
The procession passes the gate of Ephraim, the old gate and the Fish Gate. Two towers intervene before the flock gate and the final watch gate. Removing the two towers leaves five gate entries. -/
theorem procession : [Catalog.«ephraim-gate»,Catalog.«yeshanah-gate»,Catalog.«fish-gate»,Catalog.«tower-of-hananel»,Catalog.«tower-of-the-hundred»,Catalog.«sheep-gate»,Catalog.«guard-gate»].filter (fun p => p != Catalog.«tower-of-hananel» && p != Catalog.«tower-of-the-hundred») = [Catalog.«ephraim-gate»,Catalog.«yeshanah-gate»,Catalog.«fish-gate»,Catalog.«sheep-gate»,Catalog.«guard-gate»] := by
  decide

/-! Tob.6.1 Tob.6.2 Tob.6.3 Tob.6.6 Tob.6.7 | tobias-younger tigris raphael rages-media media tobias | Where does the younger Tobias lodge, and where are the provisions to last until?
He spends the night by the Tigris. The fish provides food for the way to Rages in the land of the Medes. The traveller who asks Raphael about the remedies has his own entry alongside the shared spelling Tobias. -/
theorem traveller (lodges : Talmud.Person → Catalog.Entry → Prop)
    (asks : Talmud.Person → Talmud.Person → Prop)
    (provisioned : Talmud.Person → Catalog.Entry → Prop)
    (region : Catalog.Entry → Catalog.Entry)
    (night : lodges Catalog.«tobias-younger» Catalog.tigris)
    (question : asks Catalog.«tobias-younger» Catalog.raphael)
    (journey : provisioned Catalog.«tobias-younger» Catalog.«rages-media»)
    (medes : region Catalog.«rages-media» = Catalog.media) :
    ∃ p bank city, lodges p bank ∧ asks p Catalog.raphael ∧ provisioned p city ∧ region city = Catalog.media ∧ p.slug ≠ Catalog.tobias.slug ∧ bank ≠ city := by
  exact ⟨_,_,_,night,question,journey,medes,by decide,by decide⟩

/-! Tob.11.4 Tob.11.13 Tob.12.3 | tobias tobias-younger raphael gabelus-tob | Who receives the instruction and who receives the money?
Raphael speaks to the younger Tobias, who acts on the instruction concerning the fish. The later account credits the guide with receiving the money of Gabelus. The speaker in the first scene is the collector in the second. -/
theorem guide (instructs collects : Talmud.Person → Talmud.Person → Prop)
    (gall : instructs Catalog.raphael Catalog.«tobias-younger»)
    (money : collects Catalog.raphael Catalog.«gabelus-tob») : ∃ guide p, instructs guide p ∧ collects guide Catalog.«gabelus-tob» ∧ p.slug ≠ Catalog.tobias.slug := by
  exact ⟨_,_,gall,money,by decide⟩

/-! Sng.7.4 | heshbon bath-rabbim lebanon damascus | Which locations belong to the eyes and which to the tower?
The fishpools in Hesebon stand by the gate indexed as Bath Rabbim. The tower of Libanus looks toward Damascus. These comparisons use disjoint pairs of place keys. -/
theorem pools : ∀ p ∈ [Catalog.heshbon,Catalog.«bath-rabbim»], p ∉ [Catalog.lebanon,Catalog.damascus] := by
  simp [Catalog.heshbon,Catalog.«bath-rabbim»,Catalog.lebanon,Catalog.damascus]

/-! Ezk.32.2 | egypt hophra | Who is addressed through the aquatic comparison?
The lament names the royal office and Egypt. The directory identifies the ruler as Hophra. With that identification the animal comparison is addressed to a king of the country. -/
theorem lament (king : Talmud.Person → Catalog.Entry → Prop)
    (addressed : Talmud.Person → Prop)
    (office : king Catalog.hophra Catalog.egypt)
    (image : addressed Catalog.hophra) : ∃ p, king p Catalog.egypt ∧ addressed p := by
  exact ⟨_,office,image⟩

/-! Ezk.47.10 | engedi eneglaim great-sea | Does the comparison with the great sea supply a third endpoint?
Fishers spread nets between Engaddi and Engallim. The great sea supplies a comparison for the abundance and kinds of fish. It falls outside the pair of endpoints. -/
theorem nets : Catalog.«great-sea» ∉ [Catalog.engedi,Catalog.eneglaim] ∧ Catalog.engedi ≠ Catalog.eneglaim := by
  decide

/-! Mat.4.18 Mrk.1.16 Mrk.1.17 Jhn.21.1 | jesus chinnereth | Do the Galilee and Tiberias accounts share a shoreline key?
The first two passages place Jesus by the sea of Galilee as he calls fishermen. The later appearance is by the sea of Tiberias. Both designations lead to the Chinnereth entry. -/
theorem shore (calls appears : Talmud.Person → Catalog.Entry → Prop)
    (first : calls Catalog.jesus Catalog.chinnereth)
    (later : appears Catalog.jesus Catalog.chinnereth) : ∃ p sea, calls p sea ∧ appears p sea := by
  exact ⟨_,_,first,later⟩

/-! Mat.14.16 Mat.14.17 Mat.15.32 Mat.15.33 Mat.15.34 Mrk.8.1 | jesus | How do the answers about bread differ between the two feedings?
Jesus tells the disciples to feed the crowd in the first scene. Compassion for the waiting crowd introduces the later exchange. Five loaves in the first inventory and seven in the second give a difference of two. -/
theorem loaves (reported : Talmud.Person → Nat → Nat)
    (first : reported Catalog.jesus 1 = 5)
    (later : reported Catalog.jesus 2 = 7) : reported Catalog.jesus 2 - reported Catalog.jesus 1 = 2 := by
  omega

/-! Jhn.6.5 Jhn.6.6 Jhn.6.7 Jhn.6.8 Jhn.6.9 Jhn.6.10 Jhn.6.11 | jesus philip-g5376g andrew peter | Who estimates the cost and who reports the boy’s provisions?
Jesus questions Philip, who estimates that two hundred pennyworth would fail. Andrew is introduced as Simon Peter’s brother and reports the bread and fish before Jesus distributes them. The estimate and the inventory come from different disciples. -/
theorem inventory (asks brother : Talmud.Person → Talmud.Person → Prop)
    (cost : asks Catalog.jesus Catalog.«philip-g5376g»)
    (kin : brother Catalog.andrew Catalog.peter) : ∃ p q, asks Catalog.jesus p ∧ brother q Catalog.peter ∧ p ≠ q := by
  exact ⟨_,_,cost,kin,by decide⟩

/-! Jhn.21.2 | peter thomas nathanael cana galilee zebedee | Does the father’s name add another person to the company?
Three men are named individually. Nathanael is identified by Cana of Galilee. The sons of Zebedee and two others complete the description. The father’s name occurs outside the three individual names. -/
theorem company (origin : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (home : origin Catalog.nathanael Catalog.cana Catalog.galilee) : ∃ p, origin p Catalog.cana Catalog.galilee ∧ [Catalog.peter,Catalog.thomas,p].eraseDups.length = 3 ∧ Catalog.zebedee ∉ [Catalog.peter,Catalog.thomas,p] := by
  exact ⟨_,home,by decide,by decide⟩

/-! Jhn.21.10 Jhn.21.11 Jhn.21.12 Jhn.21.13 Jhn.21.14 | jesus peter | Who draws the catch ashore after the request for fish?
Jesus asks for some of the catch. Peter draws the net ashore with 153 large fish before the invitation to eat. The two actions belong to different people. -/
theorem catchCount (asks : Talmud.Person → Prop)
    (landed : Talmud.Person → Nat)
    (request : asks Catalog.jesus)
    (net : landed Catalog.peter = 153) : ∃ p q, asks p ∧ landed q = 153 ∧ p ≠ q := by
  exact ⟨_,_,request,net,by decide⟩

end Bible.FishingAccounts
