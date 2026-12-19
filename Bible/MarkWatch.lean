import Bible.Catalog

namespace Bible.MarkWatch

/-! Mrk.6.1 Mrk.6.2 Mrk.6.3 Mrk.6.4 | jesus mary james-g2385i joses-g2500g jude simon-g4613h | What can the neighbours name about Jesus while questioning the source of his teaching?
His hearers identify the carpenter, name Mary and list James, Joseph, Jude and Simon. They also mention sisters without naming them. The counted names describe the family language in the question and leave the number of sisters and precise degrees of kinship open. -/
theorem home (mother : Talmud.Person → Talmud.Person)
    (calledBrother : Talmud.Person → Talmud.Person → Prop)
    (son : mother Catalog.jesus = Catalog.mary)
    (first : calledBrother Catalog.«james-g2385i» Catalog.jesus ∧ calledBrother Catalog.«joses-g2500g» Catalog.jesus)
    (next : calledBrother Catalog.jude Catalog.jesus ∧ calledBrother Catalog.«simon-g4613h» Catalog.jesus) :
    let names := [Catalog.«james-g2385i»,Catalog.«joses-g2500g»,Catalog.jude,Catalog.«simon-g4613h»]
  mother Catalog.jesus = Catalog.mary ∧ names.Nodup ∧ names.length = 4 ∧ ∀ p ∈ names, calledBrother p Catalog.jesus := by
  exact ⟨son,by decide,rfl,by simp [first.1,first.2,next.1,next.2]⟩

/-! Mrk.6.4 Mrk.6.5 Mrk.6.6 | jesus | Does the report of unbelief rule out any healing in the town?
After speaking about honour at home Jesus cures a few sick people and continues teaching in the surrounding villages. Taking the stated exception seriously precludes a zero count even when all the other works under discussion are excluded. -/
theorem few (cures otherWorks : Talmud.Person → Nat)
    (few : 0 < cures Catalog.jesus)
    (excepted : otherWorks Catalog.jesus = 0) :
    cures Catalog.jesus + otherWorks Catalog.jesus = cures Catalog.jesus ∧ cures Catalog.jesus + otherWorks Catalog.jesus ≠ 0 := by
  omega

/-! Mrk.6.7 Mrk.6.8 Mrk.6.9 Mrk.6.10 |  | How many companies leave if the twelve go out two at a time?
An exhaustive division into pairs gives six companies. The equipment rule allows sandals and a staff while excluding a second coat for any traveller. Twelve coats would be an upper bound across all pairs. The charge to stay in one house applies within each place visited. -/
theorem pairs (pairs coats : Nat)
    (twelve : 2 * pairs = 12)
    (oneEach : coats ≤ 2 * pairs) : pairs = 6 ∧ coats ≤ 12 := by
  omega

/-! Mrk.6.10 Mrk.6.11 Mrk.6.12 Mrk.6.13 |  | How do the instructions distinguish staying with hosts and leaving a place of refusal?
The command to remain concerns a house entered in a place of welcome. The testimony of dust concerns departure where the messengers are refused. Both can occur in a single mission of preaching, anointing and healing if the places differ. -/
theorem testimony (received stay dust : Nat → Prop)
    (welcome : ∀ i, received i → stay i)
    (refused : ∀ i, ¬ received i → dust i)
    (a b : Nat)
    (route : received a ∧ ¬ received b) : a ≠ b ∧ stay a ∧ dust b := by
  grind

/-! Mrk.6.14 Mrk.6.15 Mrk.6.16 | herod john elijah | Does Herod choose the identification with Elias?
The reports include John raised, Elias and a prophet. Herod repeats the name of John and links it to his own earlier command. The repetition selects one of the proposals. This models the king’s belief without treating the identification as established. -/
theorem rumours (thinks orderedDeath : Talmud.Person → Talmud.Person → Prop)
    (claim : thinks Catalog.herod Catalog.john)
    (earlier : orderedDeath Catalog.herod Catalog.john) :
    ∃ p, p ≠ Catalog.elijah ∧ thinks Catalog.herod p ∧ orderedDeath Catalog.herod p := by
  exact ⟨Catalog.john,by decide,claim,earlier⟩

/-! Mrk.6.17 Mrk.6.18 Mrk.6.19 Mrk.6.20 | philip-g5376h herod herodias john | Who is involved in John’s objection and who wants to put him to death?
Mark names Philip as Herod’s brother. John objects to Herod’s marriage to Herodias. She wishes to kill John while Herod, who had him bound, listens to him. Holding a prisoner and wanting him dead are distinct roles in this account. -/
theorem chains (brother wife rebukes holds seeksDeath : Talmud.Person → Talmud.Person → Prop)
    (kin : brother Catalog.«philip-g5376h» Catalog.herod)
    (marriage : wife Catalog.herodias Catalog.herod)
    (word : rebukes Catalog.john Catalog.herod)
    (prison : holds Catalog.herod Catalog.john)
    (design : seeksDeath Catalog.herodias Catalog.john) :
    ∃ p q, p ≠ q ∧ brother Catalog.«philip-g5376h» p ∧ wife q p ∧ rebukes Catalog.john p ∧ holds p Catalog.john ∧ seeksDeath q Catalog.john := by
  exact ⟨Catalog.herod,Catalog.herodias,by decide,kin,marriage,word,prison,design⟩

/-! Mrk.6.21 Mrk.6.22 Mrk.6.23 Mrk.6.24 Mrk.6.25 | herod galilee salome-g2266h herodias john | Who supplies the content of the request at the birthday supper?
Herod has invited leading men of Galilee and makes an offer to his guests’ entertainer. His promise mentions half a kingdom. The request for John’s head passes from Herodias to her daughter and from the daughter to the king. The index supplies the name Salome for the daughter. -/
theorem petition (host : Talmud.Person → Catalog.Entry → Prop)
    (offer : Talmud.Person → Talmud.Person → Prop)
    (asksFor : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (dinner : host Catalog.herod Catalog.galilee)
    (oath : offer Catalog.herod Catalog.«salome-g2266h»)
    (advice : asksFor Catalog.herodias Catalog.«salome-g2266h» Catalog.john)
    (demand : asksFor Catalog.«salome-g2266h» Catalog.herod Catalog.john) :
    host Catalog.herod Catalog.galilee ∧ ∃ p, offer Catalog.herod p ∧ asksFor Catalog.herodias p Catalog.john ∧ asksFor p Catalog.herod Catalog.john := by
  exact ⟨dinner,_,oath,advice,demand⟩

/-! Mrk.6.25 Mrk.6.26 Mrk.6.27 Mrk.6.28 Mrk.6.29 | salome-g2266h herodias john | Which two chains of custody follow the order in the prison?
The oath and the guests explain the king’s decision despite his grief. The executioner delivers the head to the daughter, who gives it to her mother. The disciples take the body for burial. The second route cannot be reconstructed by giving the last recipient of the dish custody of the body as well. -/
theorem dish (dish : Talmud.Person → Nat)
    (buriedByDisciples : Talmud.Person → Prop)
    (before : dish Catalog.«salome-g2266h» < dish Catalog.herodias)
    (burial : buriedByDisciples Catalog.john) :
    dish Catalog.herodias ≠ dish Catalog.«salome-g2266h» ∧ buriedByDisciples Catalog.john := by
  exact ⟨Nat.ne_of_gt before,burial⟩

/-! Mrk.6.30 Mrk.6.31 Mrk.6.32 Mrk.6.33 Mrk.6.34 | jesus | How does the crowd get ahead of the boat?
The apostles report to Jesus, who proposes rest away from the stream of visitors. The crowd recognizes the departure and runs by land. To arrive earlier despite setting off no earlier, those on foot must have a shorter journey in time. Distances and speeds cannot be recovered separately. -/
theorem foot (leave travel : Talmud.Person → Nat)
    (start duration : Nat)
    (saw : leave Catalog.jesus ≤ start)
    (ahead : start + duration < leave Catalog.jesus + travel Catalog.jesus) :
    duration < travel Catalog.jesus ∧ start < leave Catalog.jesus + travel Catalog.jesus := by
  omega

/-! Mrk.6.35 Mrk.6.36 Mrk.6.37 Mrk.6.38 |  | Is the cost of bread the answer to the question about provisions already available?
The disciples propose sending the crowd to buy food and then ask about spending two hundred pence. The reply calls for an inventory. They find five loaves and two fishes. No price per loaf follows from the two counts and the proposed expenditure. -/
theorem inventory (loaves fish budget : Nat)
    (found : loaves = 5 ∧ fish = 2)
    (proposal : budget = 200) :
    loaves + fish = 7 ∧ ∃ p q, p ≠ q ∧ p * loaves ≤ budget ∧ q * loaves ≤ budget := by
  rcases found with ⟨rfl,rfl⟩
  subst budget
  exact ⟨rfl,1,2,by decide,by decide,by decide⟩

/-! Mrk.6.39 Mrk.6.40 Mrk.6.41 Mrk.6.42 Mrk.6.43 Mrk.6.44 | jesus | How tightly do hundreds and fifties determine the number of ranks?
Jesus has the crowd seated and distributes the bread and fish. Model the five thousand men as filling ranks of either stated size, with at least one of each. The twelve baskets concern the leftovers. Under this seating assumption the number of ranks lies between 51 and 99 inclusive. -/
theorem ranks (seats : Talmud.Person → Nat)
    (hundreds fifties baskets : Nat)
    (meal : seats Catalog.jesus = 5000 ∧ baskets = 12)
    (groups : 100 * hundreds + 50 * fifties = seats Catalog.jesus)
    (both : 0 < hundreds ∧ 0 < fifties) :
    51 ≤ hundreds + fifties ∧ hundreds + fifties ≤ 99 ∧ baskets < hundreds + fifties := by
  omega

/-! Mrk.6.45 Mrk.6.46 Mrk.6.47 Mrk.6.48 | jesus bethsaida | Where are Jesus and the disciples before the fourth watch?
Jesus directs them toward Bethsaida, dismisses the crowd and goes to pray. That evening he is on land while the boat is out at sea. The contrary wind explains the labour at the oars. Seeing their difficulty precedes his approach about the fourth watch. -/
theorem rowing (directs : Talmud.Person → Catalog.Entry → Prop)
    (onLand aboard sees approaches : Talmud.Person → Nat → Prop)
    (late watch : Nat)
    (order : directs Catalog.jesus Catalog.bethsaida)
    (apart : onLand Catalog.jesus late ∧ ¬ aboard Catalog.jesus late)
    (row : ∃ t, late ≤ t ∧ t ≤ watch ∧ sees Catalog.jesus t)
    (came : approaches Catalog.jesus watch) :
    directs Catalog.jesus Catalog.bethsaida ∧ (∃ t, onLand Catalog.jesus t ∧ ¬ aboard Catalog.jesus t ∧ t ≤ watch) ∧ approaches Catalog.jesus watch := by
  obtain ⟨t,h,k,_⟩ := row
  exact ⟨order,⟨_,apart.1,apart.2,Nat.le_trans h k⟩,came⟩

/-! Mrk.6.48 Mrk.6.49 Mrk.6.50 Mrk.6.51 Mrk.6.52 | jesus | Does seeing Jesus on the sea suffice for recognition?
All saw him, yet the company took him for an apparition and cried out. He spoke, joined them in the ship and the wind ceased. Their astonishment is connected with the earlier loaves. The initial sight therefore gives a counterexample to immediate recognition. -/
theorem recognize (see know : Talmud.Person → Nat → Prop)
    (first boards calm : Nat)
    (sight : see Catalog.jesus first)
    (mistake : ¬ know Catalog.jesus first)
    (wind : first < boards ∧ boards ≤ calm) :
    ∃ t, t < calm ∧ see Catalog.jesus t ∧ ¬ know Catalog.jesus t := by
  exact ⟨_,Nat.lt_of_lt_of_le wind.1 wind.2,sight,mistake⟩

/-! Mrk.6.45 Mrk.6.53 Mrk.6.54 | jesus bethsaida chinnereth | Do the directions for the crossing and the report of the landing use the same place name?
English, Latin, Italian, Russian and Greek pair a form of Bethsaida in the instruction with a form of Genezareth at the landing. The two directory keys distinguish the place names. Nothing here rules out a route along the same shore. -/
theorem shore (directs arrives : Talmud.Person → Catalog.Entry)
    (aim : directs Catalog.jesus = Catalog.bethsaida)
    (port : arrives Catalog.jesus = Catalog.chinnereth) :
    let readings := [("Bethsaida","Genezareth"),("Bethsaidam","Genesareth"),("Betsaida","Genesaret"),
   ("Вифсаиде","Геннисаретскую"),("βηθσαιδαν","γενησαρετ")]
  directs Catalog.jesus ≠ arrives Catalog.jesus ∧ readings.length = 5 ∧ readings.all (fun p => p.1 != p.2) = true := by
  rw [aim,port]
  decide

/-! Mrk.6.54 Mrk.6.55 Mrk.6.56 Mrk.5.27 Mrk.5.28 Mrk.5.29 | woman-twelve-years | What expands at the landing compared with the earlier touch of the garment?
Earlier a single woman comes through the crowd to touch Jesus’ garment. At Genezareth those who recognize him bring sick people on beds and ask for even the hem. The closing rule applies to those who touch. An inference about every person brought would need a premise connecting arrival to contact. -/
theorem fringe (brought touches well : Talmud.Person → Prop)
    (one : touches Catalog.«woman-twelve-years»)
    (allTouched : ∀ p, touches p → well p) :
    well Catalog.«woman-twelve-years» ∧ ((∀ p, brought p → touches p) → ∀ p, brought p → well p) := by
  exact ⟨allTouched _ one,fun h p b => allTouched _ (h p b)⟩

end Bible.MarkWatch
