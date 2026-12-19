import Bible.Catalog

namespace Bible.IsaiahRoad

/-! Isa.32.1 Isa.32.2 Isa.32.3 Isa.32.4 |  | Which needs are supplied by the figure of the just ruler?
Shelter from wind, water in drought and the shade of a rock illustrate distinct uses. Clear sight, hearing and speech follow. If a candidate provides wind protection alone, that leaves the water and shade comparisons unfulfilled. -/
theorem shelter (wind water shade fulfills : Nat → Prop)
    (image : ∀ p, fulfills p → wind p ∧ water p ∧ shade p) :
    ∀ p, wind p ∧ (¬ water p ∨ ¬ shade p) → ¬ fulfills p := by
  grind

/-! Isa.32.5 Isa.32.6 Isa.32.7 Isa.32.8 |  | What removes the title of prince from someone who deprives the thirsty of drink?
The text corrects the titles given to the foolish and deceitful. It contrasts plans against the needy with plans worthy of the prince. Taking the treatment of the thirsty as a test, acclaim cannot overcome a failure on that very point. -/
theorem titles (worthy withholds acclaimed : Nat → Prop)
    (test : ∀ p, withholds p → ¬ worthy p) : ∀ p, acclaimed p ∧ withholds p → ¬ worthy p := by
  exact fun p h => test p h.2

/-! Isa.32.9 Isa.32.10 Isa.32.11 Isa.32.12 Isa.32.13 Isa.32.14 |  | What turns the confident women’s attention to mourning?
The loss of vintage and gathering threatens a fruitful vineyard. Thorns enter even the rejoicing city and houses are deserted. Treating present security as a guarantee through the next gathering would rule out the change announced here. -/
theorem vintage (confident mourning : Nat → Prop)
    (now later : Nat)
    (delay : now < later)
    (call : confident now)
    (loss : mourning later) : ¬ (∀ t, confident t → ∀ u, t < u → ¬ mourning u) := by
  grind

/-! Isa.32.14 Isa.32.15 Isa.32.16 Isa.32.17 Isa.32.18 |  | By what steps does the passage move from wilderness to security?
Abandonment lasts until the pouring out of the spirit. Judgment and justice dwell in the changed land, and the work and service of justice are peace and security. In that sequence absence of either effect would interrupt the promised change. -/
theorem wilderness (spirit changed justice peace security : Prop)
    (land : spirit → changed)
    (dwelling : changed → justice)
    (work : justice → peace ∧ security) : ¬ peace ∨ ¬ security → ¬ spirit := by
  grind

/-! Isa.32.18 Isa.32.19 Isa.32.20 |  | Is the blessing of those sowing upon the waters a promise that no hail falls?
Peaceful dwelling and sowing with ox and ass frame a line about hail and a lowered city. Reading the blessing as excluding hail everywhere would make the two images inconsistent. Both can occur in different parts of the same account. -/
theorem sowing (sowing hail blessed : Nat → Prop)
    (water forest : Nat)
    (seed : sowing water)
    (weather : hail forest)
    (promise : ∀ p, sowing p → blessed p) :
    blessed water ∧ ¬ (blessed water → ∀ p, ¬ hail p) := by
  grind

/-! Isa.33.1 Isa.33.2 Isa.33.3 Isa.33.4 |  | When does the spoiler become the one spoiled?
The warning marks the completion of spoiling as the point of reversal. The prayer for help and the picture of spoil gathered like locusts follow. The first action need not still be in progress for the second to affect its author. -/
theorem spoiler (starts finishes suffers : Nat)
    (course : starts < finishes)
    (thenSpoiled : finishes ≤ suffers) : starts < suffers ∧ ¬ suffers < finishes := by
  omega

/-! Isa.33.5 Isa.33.6 Isa.33.7 Isa.33.8 Isa.33.9 | jerusalem sharon arabah bashan carmel-mount lebanon | Which places named after the broken agreement are described as shaken?
Sion is filled with judgment and justice. In the subsequent lament the roads are empty, Libanus suffers and Saron is likened to desert, indexed as Arabah. Basan and Carmel are the pair explicitly shaken. Separating the descriptions prevents making the whole list a single shaken pair. -/
theorem shaken (filled : Catalog.Entry → Prop)
    (likeDesert : Catalog.Entry → Catalog.Entry → Prop)
    (sion : filled Catalog.jerusalem)
    (change : likeDesert Catalog.sharon Catalog.arabah) :
    let shaken := [Catalog.bashan,Catalog.«carmel-mount»]
  filled Catalog.jerusalem ∧ likeDesert Catalog.sharon Catalog.arabah ∧ Catalog.lebanon ∉ shaken ∧ Catalog.sharon ∉ shaken := by
  exact ⟨sion,change,by decide⟩

/-! Isa.33.10 Isa.33.11 Isa.33.12 Isa.33.13 Isa.33.14 | jerusalem | Does the summons to hear stop with those near Sion?
Breath is compared to a consuming fire as the people become ashes. Those far off are commanded to hear and the near to know, while sinners in Sion tremble. Distance alone fails as a reason to exclude a hearer. -/
theorem fire (far called : Nat → Prop)
    (fear : Catalog.Entry → Prop)
    (cry : fear Catalog.jerusalem)
    (command : ∀ p, far p → called p)
    (distant : ∃ p, far p) : fear Catalog.jerusalem ∧ ¬ (∀ p, called p → ¬ far p) := by
  grind

/-! Isa.33.14 Isa.33.15 Isa.33.16 |  | What becomes of the promised bread and water if someone accepts a bribe?
The description joins justice and truthful speech to refusing bribes, bloodshed and evil. Such a person is promised a secure dwelling, bread and water. Accepting a bribe defeats the listed qualification. The implication alone leaves the actual water supply undecided. -/
theorem bribes :
    ∃ qualifies takesBribe water : Prop, (qualifies → ¬ takesBribe) ∧ (qualifies → water) ∧ takesBribe ∧ water := by
  exact ⟨False,True,True,False.elim,False.elim,trivial,trivial⟩

/-! Isa.33.17 Isa.33.18 Isa.33.19 Isa.33.20 | jerusalem | What does the tent of Sion retain even as the threatening people disappear from sight?
Sight of the king and distant land precedes the promise of a quiet dwelling. The tent has stakes that stay in place and cords that remain intact. Removing one stake or breaking one cord would defeat that combined description. -/
theorem tent (stake cord : Catalog.Entry → Nat → Prop)
    (fixed intact : Nat → Prop)
    (pins : ∀ i, stake Catalog.jerusalem i → fixed i)
    (ropes : ∀ i, cord Catalog.jerusalem i → intact i) :
    ¬ ∃ i, (stake Catalog.jerusalem i ∧ ¬ fixed i) ∨ (cord Catalog.jerusalem i ∧ ¬ intact i) := by
  grind

/-! Isa.33.20 Isa.33.21 Isa.33.22 | jerusalem | Do the wide streams of the city imply passage for a large vessel?
The broad rivers in the account of Sion admit neither an oared ship nor a great galley. The next line identifies the judge, lawgiver and king who saves. Even one place with this combination of breadth and exclusions refutes a guarantee of navigation based on width alone. -/
theorem galleys (broad oars galley : Catalog.Entry → Prop)
    (streams : broad Catalog.jerusalem)
    (exclusion : ¬ oars Catalog.jerusalem ∧ ¬ galley Catalog.jerusalem) :
    ¬ (∀ c, broad c → oars c ∨ galley c) := by
  grind

/-! Isa.33.23 Isa.33.24 |  | What can the disabled rigging prevent, and who can nevertheless take spoil?
The loosened tackle leaves the mast unable to support the flag. Even the lame take spoil, and the closing assurance concerns weakness and forgiveness. The capacity to hoist the flag is unnecessary for receiving a share in this division. -/
theorem rigging (loose hoist : Prop)
    (receives lame : Nat → Prop)
    (tackle : loose)
    (failure : loose → ¬ hoist)
    (division : ∃ p, lame p ∧ receives p) : ¬ hoist ∧ ¬ (∀ p, receives p → hoist) := by
  grind

/-! Isa.34.1 Isa.34.2 Isa.34.3 Isa.34.4 Isa.34.5 Isa.34.6 | gentile bozrah edom | Can the naming of Bosra in Edom restrict the audience of the opening summons?
The opening calls the Gentiles and the whole earth to listen. The account passes from heaven and the nations to a victim at Bosra and slaughter in Edom. A named site for the judgment leaves the wider summons in force. -/
theorem scope (called site : Catalog.Entry → Prop)
    (inLand : Catalog.Entry → Catalog.Entry → Prop)
    (hear : called Catalog.gentile)
    (victim : site Catalog.bozrah ∧ inLand Catalog.bozrah Catalog.edom) :
    inLand Catalog.bozrah Catalog.edom ∧ site Catalog.bozrah ∧ ¬ (∀ c, called c → c = Catalog.bozrah) := by
  exact ⟨victim.2,victim.1,fun h => (by decide : Catalog.gentile ≠ Catalog.bozrah) (h _ hear)⟩

/-! Isa.34.6 Isa.34.7 Isa.34.8 Isa.34.9 Isa.34.10 | bozrah edom jerusalem | Is the place of burning identical to the city whose judgment is recalled?
The sacrifice in Bosra belongs to the description of Edom. Recompense concerns Sion. The change of streams to pitch continues the description of the afflicted land. The cause named in the reckoning and the place of the burning have different entries. -/
theorem pitch (sacrificeFor : Catalog.Entry → Catalog.Entry → Prop)
    (pitch : Catalog.Entry → Prop)
    (site : Catalog.Entry → Catalog.Entry → Prop)
    (event : site Catalog.bozrah Catalog.edom)
    (cause : sacrificeFor Catalog.bozrah Catalog.jerusalem)
    (waters : pitch Catalog.edom) :
    ∃ c r, site c r ∧ sacrificeFor c Catalog.jerusalem ∧ pitch r ∧ r ≠ Catalog.jerusalem := by
  exact ⟨_,_,event,cause,waters,by decide⟩

/-! Isa.34.11 Isa.34.12 Isa.34.13 Isa.34.14 Isa.34.15 |  | How can creatures possess the land when the nobles have vanished?
Thorns grow in the houses, princes are absent and animals settle and breed. An inhabited lair alongside empty halls gives a counterexample to the supposition that absence of nobles entails absence of every inhabitant. -/
theorem ruins (prince creature present : Nat → Prop)
    (empty : ∀ p, prince p → ¬ present p)
    (nest : ∃ x, creature x ∧ present x) : ∃ x, creature x ∧ present x ∧ ¬ prince x := by
  grind

/-! Isa.34.15 Isa.34.16 Isa.34.17 |  | What would count as a missing entry in the command to search the book?
The reader is invited to compare the listed creatures with the gathering. The land is divided by lot. If every listed creature is gathered and every gathered one has a portion, none of the listed can lack a portion. -/
theorem lot (listed gathered portion : Nat → Prop)
    (book : ∀ x, listed x → gathered x)
    (lot : ∀ x, gathered x → portion x) : ¬ ∃ x, listed x ∧ ¬ portion x := by
  grind

/-! Isa.35.1 Isa.35.2 Isa.35.3 Isa.35.4 Isa.33.9 | lebanon sharon bashan carmel-mount | Which three names recur when the desert receives beauty?
Libanus, Carmel and Saron appeared in the lament. Now the three supply images of glory for the blossoming ground and encouragement for the fainthearted. Basan from the earlier list is absent from the second. -/
theorem flower :
    let earlier := [Catalog.lebanon,Catalog.sharon,Catalog.bashan,Catalog.«carmel-mount»]
  let later := [Catalog.lebanon,Catalog.«carmel-mount»,Catalog.sharon]
  earlier.filter (fun c => c ∉ later) = [Catalog.bashan] ∧ later.all (fun c => earlier.contains c) = true := by
  decide

/-! Isa.35.3 Isa.35.4 Isa.35.5 Isa.35.6 Isa.35.7 |  | How do the changes of bodily capacity and of terrain correspond?
The weak are encouraged. Eyes and ears open, the lame leap, the tongue speaks and water springs up where land was dry. The parallels compare a former deprivation with a later capacity. They do not posit that either change physically causes the other. -/
theorem springs (walks wet : Bool → Prop)
    (limbs : ¬ walks false ∧ walks true)
    (land : ¬ wet false ∧ wet true) : ∀ t, walks t ↔ wet t := by
  intro t
  cases t <;> grind

/-! Isa.35.8 Isa.35.9 Isa.35.10 | way-of-holiness jerusalem | What can be inferred about a redeemed traveller on the holy way?
No dangerous animal enters this way. The delivered walk there and return with praise to Sion. For any such traveller the road and the city supply two different relations, transit and destination. -/
theorem road (redeemed harmful : Nat → Prop)
    (walks arrives : Nat → Catalog.Entry → Prop)
    (route : ∀ p, redeemed p → walks p Catalog.«way-of-holiness»)
    (safe : ∀ p, harmful p → ¬ walks p Catalog.«way-of-holiness»)
    (arrival : ∀ p, redeemed p → arrives p Catalog.jerusalem) :
    ∀ p, redeemed p → ¬ harmful p ∧ walks p Catalog.«way-of-holiness» ∧ arrives p Catalog.jerusalem := by
  grind

/-! Isa.36.1 Isa.36.2 2Ki.18.13 2Ki.18.17 | hezekiah sennacherib assyria judah lachish jerusalem upper-pool washer-s-field rabshakeh tartan rab-saris-h7249g | How can both accounts agree about the conduit without giving the same list of envoys?
In Ezechias’s fourteenth year Sennacherib of Assyria takes fortified cities of Juda. The mission from Lachis to Jerusalem reaches the upper pool by the fuller’s field. Rabsaces is common to both lists. Fourth Kings names two additional officers. The comparison concerns mentions and leaves the size of the army open. -/
theorem delegation :
    let campaign := (Catalog.hezekiah,14,Catalog.sennacherib,Catalog.assyria,Catalog.judah)
  let route := (Catalog.lachish,Catalog.jerusalem,Catalog.«upper-pool»,Catalog.«washer-s-field»)
  let isaias := (campaign,route,[Catalog.rabshakeh])
  let kings := (campaign,route,[Catalog.tartan,Catalog.«rab-saris-h7249g»,Catalog.rabshakeh])
  isaias.1 = kings.1 ∧ isaias.2.1 = kings.2.1 ∧ kings.2.2.filter (fun p => isaias.2.2.contains p) = isaias.2.2 ∧ kings.2.2.length = isaias.2.2.length + 2 := by
  decide

/-! Isa.36.3 Isa.36.21 Isa.36.22 2Ki.18.18 2Ki.18.37 | eliakim hilkiah-h2518g shebna joah asaph-h0623h hezekiah rabshakeh | Can the officials keep silence and still transmit the message?
Eliacim son of Helcias, Sobna and Joahe son of Asaph go out to the envoy. They obey the order against answering, then report the words of Rabsaces to Ezechias. Speech to the king need not be a reply to the envoy. -/
theorem officials :
    let officers := [(Catalog.eliakim,some Catalog.«hilkiah-h2518g»),(Catalog.shebna,none),(Catalog.joah,some Catalog.«asaph-h0623h»)]
  ∃ speaksTo : Talmud.Person → Talmud.Person → Prop, ∀ o ∈ officers, speaksTo o.1 Catalog.hezekiah ∧ ¬ speaksTo o.1 Catalog.rabshakeh := by
  exact ⟨fun _ p => p = Catalog.hezekiah,fun _ _ => ⟨rfl,by exact (by decide : Catalog.rabshakeh ≠ Catalog.hezekiah)⟩⟩

/-! Isa.36.4 Isa.36.5 Isa.36.6 Isa.36.7 | rabshakeh assyria hezekiah judah jerusalem pharaoh-h6547l egypt | What is the force of comparing reliance on Pharao to leaning on a broken reed?
Rabsaces relays the challenge from Assyria to Ezechias. In his comparison, leaning on Egypt through Pharao injures the one seeking support. His alternative argument about the altar in Jerusalem concerns the order given to Juda. Reporting that order does not prove his interpretation of it. -/
theorem reed (speaksFor : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (orders : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (leansOn : Talmud.Person → Catalog.Entry → Prop)
    (hurt : Prop)
    (envoy : speaksFor Catalog.rabshakeh Catalog.assyria Catalog.hezekiah)
    (altar : orders Catalog.hezekiah Catalog.judah Catalog.jerusalem)
    (reed : leansOn Catalog.«pharaoh-h6547l» Catalog.egypt → hurt) :
    speaksFor Catalog.rabshakeh Catalog.assyria Catalog.hezekiah ∧ orders Catalog.hezekiah Catalog.judah Catalog.jerusalem ∧ (¬ hurt → ¬ leansOn Catalog.«pharaoh-h6547l» Catalog.egypt) := by
  grind

/-! Isa.36.8 Isa.36.9 Isa.36.10 | assyria egypt | Why does the offer of two thousand horses fail to settle the military question?
The Assyrian challenges the hearers to find riders and taunts their reliance on Egypt. If each horse requires a different rider and fewer than two thousand are found, even accepting every horse leaves an unmanned remainder. The claim of authority to attack is a separate assertion. -/
theorem riders (offer : Catalog.Entry → Nat)
    (trusted : Catalog.Entry → Prop)
    (riders : Nat)
    (number : offer Catalog.assyria = 2000)
    (taunt : riders < 2000)
    (reliance : trusted Catalog.egypt) :
    trusted Catalog.egypt ∧ 0 < offer Catalog.assyria - riders ∧ offer Catalog.assyria - riders + riders = 2000 := by
  exact ⟨reliance,by omega⟩

/-! Isa.36.11 Isa.36.12 Isa.36.13 2Ki.18.26 | eliakim shebna joah rabshakeh assyria judah | Whose ability to understand Syriac motivates the request at the wall?
The three officials tell Rabsaces that they understand Syriac and ask him to avoid the language of Juda within earshot of the wall. The Assyrian envoy instead cries aloud in that language. His choice widens the audience if a hearer on the wall lacks Syriac. -/
theorem language (syriac vernacular : Talmud.Person → Prop)
    (callsFor : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (three : syriac Catalog.eliakim ∧ syriac Catalog.shebna ∧ syriac Catalog.joah)
    (voice : callsFor Catalog.rabshakeh Catalog.assyria Catalog.judah)
    (wall : ∃ p, vernacular p ∧ ¬ syriac p) :
    callsFor Catalog.rabshakeh Catalog.assyria Catalog.judah ∧ ∃ p, vernacular p ∧ p ∉ [Catalog.eliakim,Catalog.shebna,Catalog.joah] := by
  obtain ⟨p,h,n⟩ := wall
  refine ⟨voice,p,h,?_⟩
  simp
  grind

/-! Isa.36.14 Isa.36.15 Isa.36.16 Isa.36.17 | hezekiah assyria | Which endpoint limits the Assyrian promise about drinking from one’s own cistern?
The speech urges the people to disregard Ezechias and promises use of each vine, fig tree and cistern until removal. If the king of Assyria sets the day of departure, a household may lose access on that very day while all earlier days satisfy the promise. -/
theorem cistern (reject : Talmud.Person → Prop)
    (departure : Catalog.Entry → Nat)
    (offer : reject Catalog.hezekiah) :
    reject Catalog.hezekiah ∧ ∃ drink : Nat → Prop, (∀ d, d < departure Catalog.assyria → drink d) ∧ ¬ drink (departure Catalog.assyria) := by
  exact ⟨offer,fun d => d < departure Catalog.assyria,fun _ h => h,Nat.lt_irrefl _⟩

/-! Isa.36.18 Isa.36.19 Isa.36.20 | assyria hezekiah hamath arpad sepharvaim samaria jerusalem | Do the four failures listed by the envoy entail a fifth at Jerusalem?
The king of Assyria challenges the confidence urged by Ezechias. Emath, Arphad, Sepharvaim and Samaria supply his comparisons. A model can grant the four failures while allowing Jerusalem to be delivered. A further premise about the cases would be necessary. -/
theorem analogy (challenges : Catalog.Entry → Talmud.Person → Prop)
    (message : challenges Catalog.assyria Catalog.hezekiah) :
    challenges Catalog.assyria Catalog.hezekiah ∧ ∃ delivered : Catalog.Entry → Prop, (∀ c ∈ [Catalog.hamath,Catalog.arpad,Catalog.sepharvaim,Catalog.samaria], ¬ delivered c) ∧ delivered Catalog.jerusalem := by
  refine ⟨message,fun c => c = Catalog.jerusalem,?_,rfl⟩
  intro c hc h
  subst c
  exact (by decide : Catalog.jerusalem ∉ [Catalog.hamath,Catalog.arpad,Catalog.sepharvaim,Catalog.samaria]) hc

/-! Isa.37.1 Isa.37.2 Isa.37.3 Isa.37.4 Isa.37.5 | hezekiah eliakim isaiah shebna amoz rabshakeh assyria | Which officials return in the king’s request for prayer?
After hearing the report Ezechias sends Eliacim, Sobna and priestly elders to Isaias son of Amos. The request concerns the words spoken by Rabsaces for Assyria. Its recipient is also the prophet whom the servants reach. -/
theorem appeal (sends : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (voiceOf : Talmud.Person → Catalog.Entry → Prop)
    (service : sends Catalog.hezekiah Catalog.eliakim Catalog.isaiah ∧ sends Catalog.hezekiah Catalog.shebna Catalog.isaiah)
    (line : son Catalog.isaiah Catalog.amoz)
    (speech : voiceOf Catalog.rabshakeh Catalog.assyria) :
    voiceOf Catalog.rabshakeh Catalog.assyria ∧ ∃ p, son p Catalog.amoz ∧ sends Catalog.hezekiah Catalog.eliakim p ∧ sends Catalog.hezekiah Catalog.shebna p := by
  exact ⟨speech,_,line,service⟩

/-! Isa.37.5 Isa.37.6 Isa.37.7 Isa.37.8 Isa.37.9 | isaiah hezekiah assyria rabshakeh lachish libnah tirhakah cush | Can the report about Tharaca be equated with the words sent to Ezechias?
Isaias answers the servants of Ezechias concerning Assyria. Rabsaces returns to find the king at Lobna after the move from Lachis. The king hears about Tharaca of Ethiopia and sends a fresh message. The account places hearing before the new dispatch, leaving the exact identification of the predicted report open. -/
theorem messages (answers : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (returnsTo : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (hears : Talmud.Person → Catalog.Entry → Nat)
    (sends : Talmud.Person → Nat)
    (word : answers Catalog.isaiah Catalog.hezekiah Catalog.assyria)
    (change : returnsTo Catalog.rabshakeh Catalog.lachish Catalog.libnah)
    (news : hears Catalog.tirhakah Catalog.cush < sends Catalog.hezekiah) :
    answers Catalog.isaiah Catalog.hezekiah Catalog.assyria ∧ returnsTo Catalog.rabshakeh Catalog.lachish Catalog.libnah ∧ hears Catalog.tirhakah Catalog.cush ≠ sends Catalog.hezekiah := by
  exact ⟨word,change,Nat.ne_of_lt news⟩

/-! Isa.37.10 Isa.37.11 Isa.37.12 Isa.37.13 Isa.36.19 Isa.36.20 | assyria hezekiah judah jerusalem hamath arpad sepharvaim samaria gozan haran rezeph eden-h5729 telassar hena ivvah | Which three place names are repeated in both challenges about deliverance?
The letter to Ezechias of Juda threatens Jerusalem with Assyria’s victories. Gozam, Haram, Reseph and the children of Eden in Thalassar precede the question about kings. Emath, Arphad and Sepharvaim repeat the first challenge. Ana and Ava occur only in the second list. -/
theorem twoLists :
    let challenge := (Catalog.assyria,Catalog.hezekiah,Catalog.judah,Catalog.jerusalem)
  let earlier := [Catalog.hamath,Catalog.arpad,Catalog.sepharvaim,Catalog.samaria]
  let later := [Catalog.gozan,Catalog.haran,Catalog.rezeph,Catalog.«eden-h5729»,Catalog.telassar,Catalog.hamath,Catalog.arpad,Catalog.sepharvaim,Catalog.hena,Catalog.ivvah]
  later.filter (fun p => earlier.contains p) = [Catalog.hamath,Catalog.arpad,Catalog.sepharvaim] ∧ challenge.2.2.2 ∉ later ∧ challenge.2.2.2 ∉ earlier := by
  decide

/-! Isa.37.14 Isa.37.15 Isa.37.16 Isa.37.17 Isa.37.18 Isa.37.19 Isa.37.20 | hezekiah israel sennacherib assyria | What part of Sennacherib’s evidence does the prayer concede?
Ezechias reads and spreads the letter before the God of Israel. He acknowledges the Assyrian destruction of lands and the burning of handmade gods. His prayer denies that such objects are gods. The concession therefore supplies no instance of the destruction of the living God. -/
theorem letter (praysToGodOf : Talmud.Person → Talmud.Person → Prop)
    (threatensFor : Talmud.Person → Catalog.Entry → Prop)
    (burned handmade divine : Nat → Prop)
    (prayer : praysToGodOf Catalog.hezekiah Catalog.israel)
    (letter : threatensFor Catalog.sennacherib Catalog.assyria)
    (concession : ∃ x, burned x ∧ handmade x)
    (distinction : ∀ x, handmade x → ¬ divine x) :
    praysToGodOf Catalog.hezekiah Catalog.israel ∧ threatensFor Catalog.sennacherib Catalog.assyria ∧ ∃ x, burned x ∧ ¬ divine x := by
  grind

/-! Isa.37.21 Isa.37.22 Isa.37.23 | isaiah amoz hezekiah sennacherib israel assyria jerusalem | Who receives the answer and against whom is its rebuke directed?
Isaias son of Amos sends to Ezechias an answer from the God of Israel concerning Sennacherib of Assyria. Jerusalem appears as the mocking daughter in the response. The king addressed by the messenger and the king reproached in the message are distinct. -/
theorem response (son : Talmud.Person → Talmud.Person → Prop)
    (fromGodOf : Talmud.Person → Prop)
    (sends : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (mocks : Catalog.Entry → Talmud.Person → Prop)
    (line : son Catalog.isaiah Catalog.amoz)
    (reply : sends Catalog.isaiah Catalog.hezekiah Catalog.sennacherib)
    (source : fromGodOf Catalog.israel)
    (realm : rules Catalog.sennacherib Catalog.assyria)
    (daughter : mocks Catalog.jerusalem Catalog.sennacherib) :
    son Catalog.isaiah Catalog.amoz ∧ fromGodOf Catalog.israel ∧ ∃ a b, sends Catalog.isaiah a b ∧ rules b Catalog.assyria ∧ mocks Catalog.jerusalem b ∧ a ≠ b := by
  exact ⟨line,source,_,_,reply,realm,daughter,by decide⟩

/-! Isa.37.24 Isa.37.25 Isa.37.26 Isa.37.27 | lebanon egypt | Which claim about water is being quoted in the answer?
The ascent of Libanus, cutting of trees, digging for water and drying of rivers are parts of a boast. Egypt is the parallel Hebrew reading for the rivers. The reply invokes an earlier purpose. Quoting the two feats can be represented without granting exclusive credit for either one. -/
theorem boaster (claimsAscent claimsDrying : Catalog.Entry → Prop)
    (trees : claimsAscent Catalog.lebanon)
    (rivers : claimsDrying Catalog.egypt) :
    ∃ creditedAlone : Catalog.Entry → Prop, claimsAscent Catalog.lebanon ∧ claimsDrying Catalog.egypt ∧ ¬ creditedAlone Catalog.lebanon ∧ ¬ creditedAlone Catalog.egypt := by
  exact ⟨fun _ => False,trees,rivers,id,id⟩

/-! Isa.37.28 Isa.37.29 Isa.37.33 Isa.37.34 | assyria | What does taking the same way back do to the order of the stages?
The reply names going out, coming in and a forced return by the way of approach. The king of Assyria is denied entry. If the stages of his approach form a list, reversing the outward and homeward journeys together gives the same round trip. -/
theorem reverse (approach : Catalog.Entry → List Catalog.Entry) :
    let path := approach Catalog.assyria
  (path ++ path.reverse).reverse = path ++ path.reverse := by
  simp

/-! Isa.37.30 Isa.37.31 Isa.37.32 | judah jerusalem | Which year in the sign resumes sowing and vineyard planting?
The first year uses spontaneous growth and the second fruit. Sowing and planting resume in the third as the remnant of Juda puts down roots and comes forth from Jerusalem. Counting the present year first puts the third only two year-steps ahead. -/
theorem third (remains : Talmud.Person → Catalog.Entry → Prop)
    (now second third : Nat)
    (roots : remains Catalog.judah Catalog.jerusalem)
    (next : second = now + 1)
    (thenPlant : third = second + 1) :
    remains Catalog.judah Catalog.jerusalem ∧ third - now = 2 := by
  exact ⟨roots,by omega⟩

/-! Isa.37.33 Isa.37.34 Isa.37.35 | david assyria | How much stronger is the assurance than the denial of entry alone?
The list excludes an arrow, the approach of a shield and the digging of a trench along with entry by the king of Assyria. The assurance mentions David. A model of a shot fired from outside shows why the arrow clause adds information. -/
theorem noArrow (sakeOf : Talmud.Person → Prop)
    (reason : sakeOf Catalog.david) :
    sakeOf Catalog.david ∧ ∃ enters shoots : Catalog.Entry → Prop, ¬ enters Catalog.assyria ∧ shoots Catalog.assyria := by
  exact ⟨reason,fun _ => False,fun _ => True,id,trivial⟩

/-! Isa.37.36 Isa.37.37 Isa.37.38 2Ki.19.35 2Ki.19.36 2Ki.19.37 | assyria sennacherib nineveh adrammelech ararat sharezer esarhaddon | Which of the three sons succeeds Sennacherib after his return to Ninive?
Both accounts give 185,000 deaths in the Assyrian camp and Sennacherib’s return. Adramelech and Sarasar flee after killing him. Ararat and the land of the Armenians use the same place entry here. Asarhaddon succeeds. The successor is outside the pair who flee. -/
theorem succession (returned : Talmud.Person → Catalog.Entry → Prop)
    (losses : Catalog.Entry → Nat)
    (camp : losses Catalog.assyria = 185000)
    (home : returned Catalog.sennacherib Catalog.nineveh) :
    let flight := [(Catalog.adrammelech,Catalog.ararat),(Catalog.sharezer,Catalog.ararat)]
  losses Catalog.assyria = 185000 ∧ returned Catalog.sennacherib Catalog.nineveh ∧ Catalog.esarhaddon ∉ flight.map Prod.fst ∧ flight.map Prod.snd = [Catalog.ararat,Catalog.ararat] := by
  exact ⟨camp,home,by decide⟩

/-! Isa.38.1 Isa.38.2 Isa.38.3 Isa.38.4 Isa.38.5 Isa.38.6 2Ki.20.6 | isaiah amoz hezekiah david assyria | How is the second message distinguished from the first warning of death?
Isaias son of Amos tells Ezechias to put his house in order. After prayer and tears the message invokes David, adds fifteen years and promises protection against Assyria. The two messages have different times and the extension is measured from the former limit. -/
theorem years (son : Talmud.Person → Talmud.Person → Prop)
    (warn pray reply : Talmud.Person → Nat)
    (oldLimit newLimit : Nat)
    (deliverFrom : Catalog.Entry → Prop)
    (line : son Catalog.isaiah Catalog.amoz)
    (king : warn Catalog.isaiah < pray Catalog.hezekiah ∧ pray Catalog.hezekiah < reply Catalog.isaiah)
    (godOf : Talmud.Person → Prop)
    (father : godOf Catalog.david)
    (extension : newLimit = oldLimit + 15)
    (city : deliverFrom Catalog.assyria) :
    son Catalog.isaiah Catalog.amoz ∧ godOf Catalog.david ∧ deliverFrom Catalog.assyria ∧ warn Catalog.isaiah < reply Catalog.isaiah ∧ newLimit - oldLimit = 15 := by
  exact ⟨line,father,city,by omega⟩

/-! Isa.38.7 Isa.38.8 2Ki.20.9 2Ki.20.10 2Ki.20.11 | hezekiah ahaz | How far apart are the two proposed positions on the dial of Achaz?
Ezechias asks for the backward movement. Isaiah gives ten lines. Fourth Kings also describes the alternative of advancing ten. Measured from the same starting mark the two proposed endpoints are twenty marks apart on a signed scale. -/
theorem dial (position : Talmud.Person → Int)
    (back ahead : Int)
    (choosesBack : Talmud.Person → Prop)
    (request : choosesBack Catalog.hezekiah)
    (sign : back = position Catalog.ahaz - 10)
    (alternative : ahead = position Catalog.ahaz + 10) :
    choosesBack Catalog.hezekiah ∧ ahead - back = 20 ∧ back < position Catalog.ahaz := by
  exact ⟨request,by omega⟩

/-! Isa.38.9 Isa.38.10 Isa.38.11 Isa.38.12 Isa.38.13 | hezekiah judah | When does the king write about expecting the end of his days?
The heading places the writing of Ezechias king of Juda after recovery. The account quotes earlier fears through the tent, the weaver and the lion. A remembered expectation of death can therefore precede the restored health of the writer. -/
theorem writing (rules : Talmud.Person → Talmud.Person → Prop)
    (feared healed wrote : Talmud.Person → Nat)
    (title : rules Catalog.hezekiah Catalog.judah)
    (illness : feared Catalog.hezekiah < healed Catalog.hezekiah)
    (heading : healed Catalog.hezekiah ≤ wrote Catalog.hezekiah) :
    rules Catalog.hezekiah Catalog.judah ∧ feared Catalog.hezekiah < wrote Catalog.hezekiah := by
  exact ⟨title,by omega⟩

/-! Isa.38.14 Isa.38.15 Isa.38.16 Isa.38.17 |  | Does rescue erase the fact of earlier bitterness?
The cry like a swallow and the meditation like a dove lead to a plea for life. In acknowledging deliverance the writer still calls his bitterness great. If rescue removes the danger going forward, the earlier distress need not be denied. -/
theorem bitterness (bitter escaped : Nat → Prop)
    (before now : Nat)
    (trial : bitter before)
    (rescue : escaped now)
    (order : before < now) : escaped now ∧ ∃ t, t < now ∧ bitter t := by
  exact ⟨rescue,before,order,trial⟩

/-! Isa.38.18 Isa.38.19 Isa.38.20 Isa.38.21 Isa.38.22 | isaiah hezekiah | What two different questions are answered by the last notes on the illness?
The living praise, teach their children and promise songs in the house of the Lord. The order of Isaias concerns figs for the wound. The question of Ezechias concerns a sign of return to the house. Mentioning both gives no rule identifying the remedy with the sign. -/
theorem figs (orders asks : Talmud.Person → Nat → Prop)
    (fig sign : Nat)
    (wound : orders Catalog.isaiah fig)
    (house : asks Catalog.hezekiah sign) : ∃ a b, a ≠ b ∧ orders a fig ∧ asks b sign := by
  exact ⟨_,_,by decide,wound,house⟩

/-! Isa.39.1 Isa.39.2 Isa.39.3 Isa.39.4 | merodach-baladan baladan babylon hezekiah isaiah | What does the king’s report to Isaias add to the list of treasures shown?
Merodach Baladan son of Baladan sends from Babylon after hearing of Ezechias’s recovery. The inventory is followed by an unqualified answer to Isaias that nothing in the treasures was withheld. That answer covers any item satisfying the inventory predicate. -/
theorem treasures (son : Talmud.Person → Talmud.Person → Prop)
    (mission : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (answers : Talmud.Person → Talmud.Person → Prop)
    (treasure shown : Nat → Prop)
    (line : son Catalog.«merodach-baladan» Catalog.baladan)
    (envoys : mission Catalog.«merodach-baladan» Catalog.babylon Catalog.hezekiah)
    (reply : answers Catalog.hezekiah Catalog.isaiah)
    (none : ¬ ∃ i, treasure i ∧ ¬ shown i) :
    son Catalog.«merodach-baladan» Catalog.baladan ∧ mission Catalog.«merodach-baladan» Catalog.babylon Catalog.hezekiah ∧ answers Catalog.hezekiah Catalog.isaiah ∧ ∀ i, treasure i → shown i := by
  grind

/-! Isa.39.5 Isa.39.6 Isa.39.7 Isa.39.8 | hezekiah isaiah babylon | Why does the king’s response about his own days leave the warning unanswered?
Isaias announces removal of the possessions and service by descendants at Babylon. Ezechias speaks of peace in his days. Even if that peace covers every remaining day of his reign, it can coexist with later loss. -/
theorem myDays (speaks : Talmud.Person → Talmud.Person → Prop)
    (ends : Talmud.Person → Nat)
    (removal : Catalog.Entry → Nat)
    (answer : speaks Catalog.hezekiah Catalog.isaiah)
    (later : ends Catalog.hezekiah < removal Catalog.babylon) :
    speaks Catalog.hezekiah Catalog.isaiah ∧ ∃ peace : Nat → Prop, (∀ d, d ≤ ends Catalog.hezekiah → peace d) ∧ ¬ peace (removal Catalog.babylon) := by
  exact ⟨answer,fun d => d ≤ ends Catalog.hezekiah,fun _ h => h,Nat.not_le.mpr later⟩

end Bible.IsaiahRoad
