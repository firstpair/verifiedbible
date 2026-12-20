import Bible.Catalog


namespace Bible.GenesisWells

/-! Gen.1.2 Gen.1.3 Gen.1.4 Gen.1.5 |  | Can a name be given before the light appears in this sequence?
Index the narrative acts of calling forth light, dividing, naming and counting the day. At least two steps separate the first act and the naming. -/
theorem morning (light divide name count : Nat) (a : light < divide) (b : divide < name) (c : name < count) :
    2 ≤ name - light ∧ 3 ≤ count - light := by
  omega

/-! Gen.1.6 Gen.1.7 Gen.1.8 Gen.1.9 Gen.1.10 |  | Does gathering the lower waters change the upper division?
Model the separation by two lists. Regrouping the lower waters without adding or losing items preserves both the upper list and the total count. -/
theorem shore (upper lower gathered : List Nat) (h : lower.Perm gathered) :
    (upper ++ lower).length = (upper ++ gathered).length ∧ (upper ++ gathered).take upper.length = upper := by
  simp [h.length_eq]

/-! Gen.1.20 Gen.1.21 Gen.1.22 Gen.1.23 |  | Which creatures receive the charge to multiply?
Represent the creatures of the waters and the birds as two lists. A charge addressed to the combined company applies separately to every member of each list and conversely. -/
theorem creatures (water birds : List String) (charged : String → Prop) :
    (∀ c ∈ water ++ birds, charged c) ↔ (∀ c ∈ water, charged c) ∧ (∀ c ∈ birds, charged c) := by
  simp only [List.mem_append]
  constructor
  · exact fun h => ⟨fun c hc => h c (.inl hc),fun c hc => h c (.inr hc)⟩
  · rintro ⟨w,b⟩ c (hc | hc)
    · exact w c hc
    · exact b c hc

/-! Gen.2.4 Gen.2.5 Gen.2.6 Gen.2.7 |  | Is rainfall necessary for the ground to be wet in this scene?
Allow rain and the rising spring as sources. In the absence of rain the spring alone decides the result, before there is a farmer. -/
theorem spring (rain spring : Bool) (dry : rain = false) : (rain || spring) = true ↔ spring = true := by
  simp [dry]

/-! Gen.16.7 Gen.16.8 Gen.16.9 Gen.16.10 Gen.16.11 | hagar shur sarah | Does naming the person fled answer both questions?
Agar answers that she has fled from Sarai. The question where she will go is distinct. On the road to Sur, the response names no destination. The command to return comes after her answer. -/
theorem questions (reply : Talmud.Person → Talmud.Person × Option Catalog.Entry)
    (road : Talmud.Person → Catalog.Entry)
    (atSpring : road Catalog.hagar = Catalog.shur)
    (word : reply Catalog.hagar = (Catalog.sarah,none)) :
    (reply Catalog.hagar).1 = Catalog.sarah ∧ (reply Catalog.hagar).2 ≠ some (road Catalog.hagar) ∧ ¬ ∃ p, (reply Catalog.hagar).2 = some p := by
  rw [atSpring,word]
  simp

/-! Gen.24.62 Gen.24.63 Gen.24.64 Gen.24.65 Gen.24.66 Gen.24.67 | isaac beer-lahai-roi negeb rebekah sarah | When can Rebecca identify the approaching man?
Isaac comes from the well in the south. Rebecca sees a man approach. The servant’s reply identifies the man before she enters the tent of Sara. -/
theorem recognition (sees master : Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (tent : Talmud.Person → Talmud.Person)
    (well : origin Catalog.isaac = (Catalog.«beer-lahai-roi»,Catalog.negeb))
    (reply : sees Catalog.rebekah = master Catalog.rebekah)
    (identity : master Catalog.rebekah = Catalog.isaac)
    (entry : tent Catalog.rebekah = Catalog.sarah) :
    origin (sees Catalog.rebekah) = (Catalog.«beer-lahai-roi»,Catalog.negeb) ∧ tent Catalog.rebekah ≠ sees Catalog.rebekah := by
  rw [reply,identity,entry,well]
  decide

/-! Gen.29.7 Gen.29.8 Gen.29.9 Gen.29.10 Gen.29.11 Gen.29.12 | rebekah israel laban rachel | Does moving the stone establish that all flocks had arrived?
Jacob moves the stone when Rachel arrives with Laban’s sheep. The customary rule states what follows a gathering. It cannot on its own establish that all flocks had gathered from the removal of the stone. -/
theorem stone (moves : Talmud.Person → Prop)
    (son daughter : Talmud.Person → Talmud.Person)
    (one : son Catalog.rebekah = Catalog.israel)
    (two : daughter Catalog.laban = Catalog.rachel)
    (act : moves Catalog.israel) :
    moves (son Catalog.rebekah) ∧ daughter Catalog.laban ≠ son Catalog.rebekah ∧
    ¬ (∀ gathered : Prop, (gathered → moves Catalog.israel) → moves Catalog.israel → gathered) := by
  rw [one,two]
  exact ⟨act,by decide,fun h => h False (fun x => x.elim) act⟩

/-! Gen.16.12 Gen.16.13 Gen.16.14 | beer-lahai-roi kadesh bered-h1260g | Can the well be located by one endpoint alone?
Place Cades before Barad on a road with the well of the living one between them. Positive distance on both legs is equivalent to two strict inequalities, even with truncated subtraction. -/
theorem landmarks (pos : Catalog.Entry → Nat) :
    0 < pos Catalog.«beer-lahai-roi» - pos Catalog.kadesh ∧ 0 < pos Catalog.«bered-h1260g» - pos Catalog.«beer-lahai-roi» ↔
    pos Catalog.kadesh < pos Catalog.«beer-lahai-roi» ∧ pos Catalog.«beer-lahai-roi» < pos Catalog.«bered-h1260g» := by
  omega

/-! Gen.18.1 Gen.18.2 Gen.18.3 Gen.18.4 Gen.18.5 | abraham mamre | Does washing precede departure?
At Mambre, Abraham invites his visitors to wash and rest before continuing. In this proposed order even a wash that ends as the rest begins must precede departure. -/
theorem rest (wash : Talmud.Person → Nat)
    (rest depart : Catalog.Entry → Nat)
    (first : wash Catalog.abraham ≤ rest Catalog.mamre)
    (next : rest Catalog.mamre < depart Catalog.mamre) :
    wash Catalog.abraham < depart Catalog.mamre := by
  omega

/-! Gen.21.25 Gen.21.26 Gen.21.27 | abraham abimelech-h0040g | Could this be the first report even if the seizure happened earlier?
Abraham’s complaint concerns a well taken by Abimelech’s servants. Separate the date of the seizure from the date of notice. With first notice today, a positive delay means the event predates today. -/
theorem report (seizure today : Nat)
    (notice : Talmud.Person → Talmud.Person → Nat)
    (first : notice Catalog.abraham Catalog.«abimelech-h0040g» = today) :
    0 < notice Catalog.abraham Catalog.«abimelech-h0040g» - seizure ↔ seizure < today := by
  omega

/-! Gen.21.28 Gen.21.29 Gen.21.30 Gen.21.31 Gen.21.32 | abraham abimelech-h0040g beersheba | What does accepting the seven lambs establish?
Abraham sets seven ewe lambs apart and asks Abimelech to receive them as testimony about digging the well. The stated evidentiary rule establishes the digging. Possession of the whole district needs a further premise. -/
theorem testimony (gift : Talmud.Person → Talmud.Person → Nat)
    (count : gift Catalog.abraham Catalog.«abimelech-h0040g» = 7)
    (dug : Talmud.Person → Catalog.Entry → Prop)
    (accept : Talmud.Person → Nat → Prop)
    (rule : accept Catalog.«abimelech-h0040g» 7 → dug Catalog.abraham Catalog.beersheba)
    (receipt : accept Catalog.«abimelech-h0040g» (gift Catalog.abraham Catalog.«abimelech-h0040g»)) :
    dug Catalog.abraham Catalog.beersheba ∧ ¬ ∀ control : Prop, dug Catalog.abraham Catalog.beersheba → control := by
  rw [count] at receipt
  have h := rule receipt
  exact ⟨h,fun all => all False h⟩

structure Offer where
  drink : Bool
  camels : Bool

def sign (o : Offer) := o.drink && o.camels

/-! Gen.24.10 Gen.24.11 Gen.24.12 Gen.24.13 Gen.24.14 | nahor mesopotamia abraham isaac | Is a drink for the traveller enough?
Abraham’s servant reaches Nachor’s city in Mesopotamia seeking a wife for Isaac. Once the traveller’s drink is granted, the offer to water the camels decides the sign. -/
theorem test (town : Talmud.Person → Catalog.Entry)
    (city : town Catalog.nahor = Catalog.mesopotamia)
    (mission : Talmud.Person → Talmud.Person)
    (forSon : mission Catalog.abraham = Catalog.isaac)
    (offer : Talmud.Person → Bool) :
    town Catalog.nahor = Catalog.mesopotamia ∧ (sign ⟨true,offer (mission Catalog.abraham)⟩ = true ↔ offer Catalog.isaac = true) := by
  rw [forSon]
  exact ⟨city,Iff.rfl⟩

/-! Gen.24.10 Gen.24.15 Gen.24.16 Gen.24.17 Gen.24.18 Gen.24.19 Gen.24.20 Gen.24.21 | rebekah bethuel nahor milcah abraham | When have all ten camels been served?
The account identifies Rebecca, daughter of Bathuel, before describing her work at the well. The ten camels are the ones taken from Abraham. Compare the number served with the total under a bound excluding double counting. -/
theorem drawing (served herd : Talmud.Person → Nat)
    (father : Talmud.Person → Talmud.Person)
    (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (line : father Catalog.rebekah = Catalog.bethuel)
    (family : parents Catalog.bethuel = (Catalog.nahor,Catalog.milcah))
    (total : herd Catalog.abraham = 10)
    (bound : served Catalog.rebekah ≤ herd Catalog.abraham) :
    parents (father Catalog.rebekah) = (Catalog.nahor,Catalog.milcah) ∧ (herd Catalog.abraham - served Catalog.rebekah = 0 ↔ served Catalog.rebekah = 10) := by
  rw [line]
  exact ⟨family,by omega⟩

/-! Gen.24.15 Gen.24.22 Gen.24.23 Gen.24.24 Gen.24.25 Gen.24.26 Gen.24.27 | rebekah bethuel nahor milcah abraham | Which part of the invitation concerns the travellers?
At the well the servant learns the names of Rebecca’s family and asks about lodging. Straw and hay answer the animals’ need. With these given, room for the travellers remains the condition. -/
theorem lodging (father : Talmud.Person → Talmud.Person)
    (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (one : father Catalog.rebekah = Catalog.bethuel)
    (two : parents Catalog.bethuel = (Catalog.nahor,Catalog.milcah))
    (roomForParty : Talmud.Person → Prop)
    (straw hay : Prop)
    (hs : straw)
    (hh : hay) :
    parents (father Catalog.rebekah) = (Catalog.nahor,Catalog.milcah) ∧
    (straw ∧ hay ∧ roomForParty Catalog.abraham ↔ roomForParty Catalog.abraham) := by
  rw [one]
  exact ⟨two,⟨fun h => h.2.2,fun h => ⟨hs,hh,h⟩⟩⟩

/-! Gen.24.28 Gen.24.29 Gen.24.30 Gen.24.31 Gen.24.32 Gen.24.33 | rebekah laban | Can laying out bread precede the errand while eating follows it?
Laban responds to Rebecca’s account and receives the servant. Bread is laid out before the servant explains his errand. His condition on eating puts the meal strictly later. -/
theorem meal (account reception : Talmud.Person → Nat)
    (served speech eat : Nat)
    (heard : account Catalog.rebekah ≤ reception Catalog.laban)
    (home : reception Catalog.laban ≤ served)
    (wait : served < speech)
    (order : speech < eat) :
    account Catalog.rebekah < eat ∧ served < eat ∧ eat ≠ served := by
  omega

/-! Gen.24.12 Gen.24.13 Gen.24.14 Gen.24.42 Gen.24.43 Gen.24.44 Gen.24.45 Gen.24.46 | abraham rebekah | Does the retelling preserve the servant’s test?
The servant describes his prayer to the God of Abraham and Rebecca’s offer. Agreement about the drink and about the camels is sufficient for the same result under the proposed test. -/
theorem retelling (request reply : Talmud.Person → Offer)
    (d : (request Catalog.abraham).drink = (reply Catalog.rebekah).drink)
    (c : (request Catalog.abraham).camels = (reply Catalog.rebekah).camels) :
    sign (request Catalog.abraham) = sign (reply Catalog.rebekah) := by
  unfold sign
  rw [d,c]

/-! Gen.25.7 Gen.25.8 Gen.25.9 Gen.25.10 Gen.25.11 | abraham isaac ishmael machpelah sarah ephron zohar heth mamre beer-lahai-roi | Can Isaac’s blessing be placed before the burial?
Isaac and Ismael bury Abraham with Sara in the cave bought from the children of Heth, in the field of Ephron son of Seor facing Mambre. The account then places the blessing of Isaac and his dwelling by the well. Compare narrative order without assigning an exact date to the blessing. -/
theorem burial (mourners : Talmud.Person → List Talmud.Person)
    (sons : mourners Catalog.abraham = [Catalog.isaac,Catalog.ishmael])
    (grave : Talmud.Person → Catalog.Entry)
    (buried : grave Catalog.abraham = Catalog.machpelah)
    (wife : grave Catalog.sarah = Catalog.machpelah)
    (field : Catalog.Entry → Talmud.Person × Talmud.Person × Talmud.Person × Catalog.Entry)
    (place : field Catalog.machpelah = (Catalog.ephron,Catalog.zohar,Catalog.heth,Catalog.mamre))
    (home : Talmud.Person → Catalog.Entry)
    (rest : home Catalog.isaac = Catalog.«beer-lahai-roi»)
    (death burial blessing : Nat)
    (h : death ≤ burial)
    (k : burial < blessing) :
    field (grave Catalog.abraham) = field (grave Catalog.sarah) ∧ (field (grave Catalog.sarah)).1 = Catalog.ephron ∧
    (∃ p ∈ mourners Catalog.abraham, home p = Catalog.«beer-lahai-roi») ∧ burial < blessing ∧ blessing - death = (burial - death) + (blessing - burial) := by
  rw [buried,wife,place,sons]
  exact ⟨rfl,rfl,⟨_,by decide,rest⟩,k,by omega⟩

/-! Gen.26.15 Gen.26.16 Gen.26.17 Gen.26.18 | isaac abraham philistia gerar abimelech-h0040g | Which names survive the reopening?
The Philistines stop up wells from Abraham’s time. After Abimelech sends Isaac away, Isaac camps in the valley of Gerara and reopens wells. Assigning the old name at each reopened well preserves the ordered list even for a selection of those wells. -/
theorem restored (called : Talmud.Person → Nat → String)
    (opened : List Nat)
    (rule : ∀ w ∈ opened, called Catalog.isaac w = called Catalog.abraham w)
    (district : Catalog.Entry → Catalog.Entry)
    (region : district Catalog.philistia = Catalog.gerar)
    (campAfterDismissal : Talmud.Person → Talmud.Person → Catalog.Entry)
    (order : campAfterDismissal Catalog.«abimelech-h0040g» Catalog.isaac = Catalog.gerar) :
    district Catalog.philistia = campAfterDismissal Catalog.«abimelech-h0040g» Catalog.isaac ∧ ∀ selected : List Nat, selected ⊆ opened → selected.map (called Catalog.isaac) = selected.map (called Catalog.abraham) := by
  rw [region,order]
  exact ⟨rfl,fun _ h => List.map_congr_left (fun w hw => rule w (h hw))⟩

def wells : List (String × Bool) :=
  [("Calumny", true), ("Enmity", true), ("Latitude", false)]

/-! Gen.26.19 Gen.26.20 Gen.26.21 Gen.26.22 | isaac gerar esek sitnah rehoboth-h7344g | Which well breaks the sequence of disputes?
The first two wells in the account of Isaac and the herdsmen of Gerara are disputed. At the third there is room. Filter both the Hebrew name keys and the Douay glosses by the absence of a quarrel. -/
theorem room (ledger : Talmud.Person → Catalog.Entry → List (Catalog.Entry × Bool))
    (record : ledger Catalog.isaac Catalog.gerar = [(Catalog.esek,true),(Catalog.sitnah,true),(Catalog.«rehoboth-h7344g»,false)]) :
    ((ledger Catalog.isaac Catalog.gerar).filter (fun pair => !pair.2)).map Prod.fst = [Catalog.«rehoboth-h7344g»] ∧
    (wells.filter (fun pair => !pair.2)).map Prod.fst = ["Latitude"] := by
  rw [record]
  decide

/-! Gen.26.23 Gen.26.24 Gen.26.25 | isaac abraham beersheba | Does the well belong to the same campsite as the altar?
Isaac goes up to Bersabee and hears the promise invoking Abraham. The tent stands where the altar was built. The servants dig where the tent stands. -/
theorem camp (altar tent well : Talmud.Person → Catalog.Entry)
    (promise : Talmud.Person → Talmud.Person)
    (word : promise Catalog.isaac = Catalog.abraham)
    (arrive : altar Catalog.isaac = Catalog.beersheba)
    (a : altar Catalog.isaac = tent Catalog.isaac)
    (b : tent Catalog.isaac = well Catalog.isaac) :
    promise Catalog.isaac ≠ Catalog.isaac ∧ well Catalog.isaac = Catalog.beersheba ∧ altar Catalog.isaac = well Catalog.isaac := by
  rw [word,← b,← a,arrive]
  decide

/-! Gen.26.28 Gen.26.29 Gen.26.30 Gen.26.31 Gen.26.32 Gen.26.33 | isaac abundance-well beersheba | Does the same day determine the hour of the report?
The agreement and the servants’ report about the well fall on the same day. Bersabee is the city and Abundance is the name of the well in Douay. Hours within the day can distinguish two events that share a date. -/
theorem sameDay (day : Talmud.Person → Catalog.Entry → Nat)
    (date : day Catalog.isaac Catalog.«abundance-well» = day Catalog.isaac Catalog.beersheba) :
    Catalog.«abundance-well» ≠ Catalog.beersheba ∧ ∃ a b : Nat, a / 24 = day Catalog.isaac Catalog.beersheba ∧ b / 24 = day Catalog.isaac Catalog.«abundance-well» ∧ a < b := by
  rw [date]
  exact ⟨by decide,24 * day Catalog.isaac Catalog.beersheba,24 * day Catalog.isaac Catalog.beersheba + 1,by omega⟩

/-! Gen.29.1 Gen.29.2 Gen.29.3 Gen.29.4 Gen.29.5 Gen.29.6 Gen.29.9 | israel haran laban nahor rachel | Do the three resting flocks exhaust the gathering?
Jacob asks the shepherds of Haran about Laban of Nachor’s family and hears that Rachel is approaching. With three flocks already resting there, a distinct arriving flock would require at least four in all. -/
theorem flocks (asks : Talmud.Person → Catalog.Entry × Talmud.Person)
    (query : asks Catalog.israel = (Catalog.haran,Catalog.laban))
    (family : Talmud.Person → Talmud.Person)
    (house : family Catalog.laban = Catalog.nahor)
    (herd : Talmud.Person → Nat)
    (present : List Nat)
    (three : present.length = 3)
    (arrives : herd Catalog.rachel ∉ present) :
    family (asks Catalog.israel).2 = Catalog.nahor ∧ (List.cons (herd Catalog.rachel) present).length = 4 ∧
    ∃ f, f ∈ List.cons (herd Catalog.rachel) present ∧ f ∉ present := by
  rw [query]
  exact ⟨house,by simp [three],⟨_,List.mem_cons_self,arrives⟩⟩

end Bible.GenesisWells
