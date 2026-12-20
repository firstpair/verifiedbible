import Bible.Catalog

namespace Bible.TwoKingsHezekiah

-- The gods Rabsaces named as unable to deliver their lands (18:34).
def failedGods : List String := ["Emath", "Arphad", "Sepharvaim", "Ana", "Ava"]

-- Ezechias’ years: 25 at accession, 29 reigning; 15 added in sickness (18:2, 20:6).
def accession : Nat := 25
def reign : Nat := 29
def added : Nat := 15

/-! 2Ki.18.1 2Ki.18.2 2Ki.18.3 | judah hezekiah israel hoshea elah-h0425i ahaz abi zechariah-h2148c jerusalem david | How long did Ezechias reign?
Ezechias, son of Achaz and Abi, begins in Osee’s third year. Abi is the daughter of Zacharias. The stated accession age and reign sum to fifty-four. The model distinguishes descent from the comparison with David. -/
theorem ezechias (king father mother model : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Nat)
    (age : Talmud.Person → Nat)
    (duration : Talmud.Person → Catalog.Entry → Nat)
    (crowns : king Catalog.judah = Catalog.hezekiah ∧ king Catalog.israel = Catalog.hoshea)
    (line : father Catalog.hoshea = Catalog.«elah-h0425i» ∧ father Catalog.hezekiah = Catalog.ahaz)
    (maternal : mother Catalog.hezekiah = Catalog.abi ∧ father Catalog.abi = Catalog.«zechariah-h2148c»)
    (start : date Catalog.hezekiah Catalog.hoshea = 3)
    (span : age Catalog.hezekiah = accession ∧ duration Catalog.hezekiah Catalog.jerusalem = reign)
    (standard : model Catalog.hezekiah = Catalog.david) :
    date (king Catalog.judah) (king Catalog.israel) = 3 ∧ father (king Catalog.judah) ≠ father (king Catalog.israel) ∧ father (mother (king Catalog.judah)) = Catalog.«zechariah-h2148c» ∧ model Catalog.hezekiah ≠ father Catalog.hezekiah ∧ age (king Catalog.judah) + duration (king Catalog.judah) Catalog.jerusalem = 54 := by
  rw [crowns.1,crowns.2,line.1,line.2,maternal.1,standard,span.1,span.2]
  exact ⟨start,by decide,maternal.2,by decide,rfl⟩

/-! 2Ki.18.1 2Ki.18.4 2Ki.18.5 2Ki.18.6 2Ki.18.7 2Ki.18.8 | hezekiah judah israel moses assyria philistia gaza | Was there any like him?
Among the kings of Juda the comparison concerns trust in the God of Israel. Ezechias keeps the law of Moses yet breaks the bronze serpent Moses had made when Israel burns incense to it. The same notice reports his refusal to serve Assyria and his advance to Gaza. -/
theorem noneLike (trusts king keeps : Talmud.Person → Talmud.Person → Prop)
    (made incense broke : Talmud.Person → Nat → Prop)
    (serves : Talmud.Person → Catalog.Entry → Prop)
    (advance : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (rank : king Catalog.hezekiah Catalog.judah ∧ trusts Catalog.hezekiah Catalog.israel)
    (unique : ∀ p, king p Catalog.judah → trusts p Catalog.israel → p = Catalog.hezekiah)
    (law : keeps Catalog.hezekiah Catalog.moses)
    (object : Nat)
    (serpent : made Catalog.moses object ∧ incense Catalog.israel object ∧ broke Catalog.hezekiah object)
    (war : ¬ serves Catalog.hezekiah Catalog.assyria ∧ advance Catalog.hezekiah Catalog.philistia = Catalog.gaza) :
    (∀ p, king p Catalog.judah ∧ trusts p Catalog.israel ↔ p = Catalog.hezekiah) ∧ (∃ x, made Catalog.moses x ∧ incense Catalog.israel x ∧ broke Catalog.hezekiah x) ∧ keeps Catalog.hezekiah Catalog.moses ∧ ¬ serves Catalog.hezekiah Catalog.assyria ∧ advance Catalog.hezekiah Catalog.philistia = Catalog.gaza := by
  refine ⟨fun p => ⟨fun h => unique p h.1 h.2,?_⟩,⟨object,serpent⟩,law,war⟩
  rintro rfl
  exact rank

/-! 2Ki.18.9 2Ki.18.10 2Ki.18.11 2Ki.18.12 | hoshea elah-h0425i assyria shalmaneser samaria hezekiah israel halah habor gozan media moses | When did Samaria fall?
From year four to six for Ezechias, and seven to nine for Osee, both inclusive counts give three years. The two dating systems stay three years apart. Salmanasar begins the siege. The account links exile to rejection of the covenant given through Moses. -/
theorem samariaFell (father : Talmud.Person → Talmud.Person)
    (ruler : Catalog.Entry → Talmud.Person)
    (dates : Talmud.Person → Catalog.Entry → Nat × Nat)
    (attacks : Talmud.Person → Catalog.Entry → Prop)
    (exile : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (obeys : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.hoshea = Catalog.«elah-h0425i»)
    (north : ruler Catalog.assyria = Catalog.shalmaneser ∧ attacks Catalog.shalmaneser Catalog.samaria)
    (first : dates Catalog.hezekiah Catalog.samaria = (4,6))
    (second : dates Catalog.hoshea Catalog.samaria = (7,9))
    (sites : exile Catalog.israel Catalog.assyria = [Catalog.halah,Catalog.habor,Catalog.gozan,Catalog.media])
    (failure : ¬ obeys Catalog.israel Catalog.moses) :
    let a := dates Catalog.hezekiah Catalog.samaria
  let b := dates Catalog.hoshea Catalog.samaria
  a.2 + 1 - a.1 = 3 ∧ b.2 + 1 - b.1 = 3 ∧ b.1 - a.1 = b.2 - a.2 ∧ father Catalog.hoshea = Catalog.«elah-h0425i» ∧ attacks (ruler Catalog.assyria) Catalog.samaria ∧ (exile Catalog.israel Catalog.assyria).Nodup ∧ ¬ obeys Catalog.israel Catalog.moses := by
  rw [first,second,north.1,sites]
  exact ⟨rfl,rfl,rfl,line,north.2,by decide,failure⟩

/-! 2Ki.18.13 2Ki.18.14 2Ki.18.15 2Ki.18.16 | assyria sennacherib judah hezekiah lachish | What did Ezechias pay?
In Ezechias’ fourteenth year Sennacherib takes fortified cities of Juda. At Lachis the assessment is three hundred talents of silver and thirty of gold. The ten-to-one ratio compares weights, with no exchange rate implied. -/
theorem tribute (king : Catalog.Entry → Talmud.Person)
    (invades : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (assessment : Talmud.Person → Talmud.Person → Catalog.Entry → Nat × Nat)
    (ruler : king Catalog.assyria = Catalog.sennacherib)
    (attack : invades Catalog.sennacherib Catalog.judah Catalog.hezekiah = 14)
    (amount : assessment Catalog.sennacherib Catalog.hezekiah Catalog.lachish = (300,30)) :
    let metals := assessment (king Catalog.assyria) Catalog.hezekiah Catalog.lachish
  invades (king Catalog.assyria) Catalog.judah Catalog.hezekiah = 14 ∧ metals.1 = 10 * metals.2 ∧ metals.1 + metals.2 = 330 := by
  rw [ruler,amount]
  exact ⟨attack,rfl,rfl⟩

/-! 2Ki.18.17 2Ki.18.18 2Ki.18.19 2Ki.18.20 2Ki.18.21 2Ki.18.22 | assyria lachish jerusalem tartan rab-saris-h7249g rabshakeh upper-pool washer-s-field hezekiah eliakim shebna joah hilkiah-h2518g asaph-h0623h egypt pharaoh-h6547l judah | What did Rabsaces call Egypt?
Three officers from Lachis face three officials of Ezechias by the upper pool at the fuller’s field. Rabsaces compares reliance on Pharaoh to leaning on a broken reed. The warning belongs to his speech. -/
theorem brokenReed (sends : Catalog.Entry → Catalog.Entry → Catalog.Entry → List Talmud.Person)
    (receives : Talmud.Person → List Talmud.Person)
    (station : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (leans : Talmud.Person → Talmud.Person → Prop)
    (pierces : Talmud.Person → Prop)
    (reports : Talmud.Person → Prop → Prop)
    (party : sends Catalog.assyria Catalog.lachish Catalog.jerusalem = [Catalog.tartan,Catalog.«rab-saris-h7249g»,Catalog.rabshakeh])
    (spot : station Catalog.rabshakeh = (Catalog.«upper-pool»,Catalog.«washer-s-field»))
    (court : receives Catalog.hezekiah = [Catalog.eliakim,Catalog.shebna,Catalog.joah])
    (line : father Catalog.eliakim = Catalog.«hilkiah-h2518g» ∧ father Catalog.joah = Catalog.«asaph-h0623h»)
    (egypt : king Catalog.egypt = Catalog.«pharaoh-h6547l»)
    (warning : reports Catalog.rabshakeh (leans Catalog.judah Catalog.«pharaoh-h6547l» → pierces Catalog.judah)) :
    let envoys := sends Catalog.assyria Catalog.lachish Catalog.jerusalem
  envoys.length = (receives Catalog.hezekiah).length ∧ (∀ p ∈ envoys, p ∉ receives Catalog.hezekiah) ∧ Catalog.rabshakeh ∈ envoys ∧ station Catalog.rabshakeh = (Catalog.«upper-pool»,Catalog.«washer-s-field») ∧ father Catalog.eliakim ≠ father Catalog.joah ∧ reports Catalog.rabshakeh (leans Catalog.judah (king Catalog.egypt) → pierces Catalog.judah) := by
  rw [party,court,line.1,line.2,egypt]
  exact ⟨rfl,by decide,by decide,spot,by decide,warning⟩

/-! 2Ki.18.23 2Ki.18.24 2Ki.18.25 | assyria egypt | What wager did Rabsaces offer?
The Assyrian challenge offers two thousand horses if riders can be supplied. A shortfall of even one rider defeats that condition. The appeal to Egyptian chariots and horsemen is part of the challenge. -/
theorem horses (offer : Catalog.Entry → Nat)
    (relies : Catalog.Entry → Prop)
    (riders : Nat)
    (qualifies : Prop)
    (number : offer Catalog.assyria = 2000)
    (condition : qualifies ↔ offer Catalog.assyria ≤ riders)
    (claim : relies Catalog.egypt) :
    relies Catalog.egypt ∧ (¬ qualifies ↔ riders ≤ 1999) := by
  rw [condition,number]
  exact ⟨claim,by omega⟩

/-! 2Ki.18.26 2Ki.18.27 2Ki.18.28 | eliakim hilkiah-h2518g shebna joah rabshakeh | Why did Rabsaces refuse Syriac?
Eliacim, Sobna and Joahe ask for Syriac, which they understand. Rabsaces calls out in the Jews’ language to reach those on the wall. The language requested and the language spoken differ. -/
theorem jewsTongue (father : Talmud.Person → Talmud.Person)
    (request : List Talmud.Person → Talmud.Person → String)
    (speech : Talmud.Person → String)
    (understand : Talmud.Person → String → Prop)
    (line : father Catalog.eliakim = Catalog.«hilkiah-h2518g»)
    (appeal : request [Catalog.eliakim,Catalog.shebna,Catalog.joah] Catalog.rabshakeh = "Syriac")
    (understood : ∀ p ∈ [Catalog.eliakim,Catalog.shebna,Catalog.joah], understand p "Syriac")
    (cry : speech Catalog.rabshakeh = "Jews’ language") :
    let three := [Catalog.eliakim,Catalog.shebna,Catalog.joah]
  father Catalog.eliakim = Catalog.«hilkiah-h2518g» ∧ request three Catalog.rabshakeh ≠ speech Catalog.rabshakeh ∧ ∀ p ∈ three, understand p (request three Catalog.rabshakeh) := by
  dsimp only
  rw [appeal,cry]
  exact ⟨line,by decide,understood⟩

/-! 2Ki.18.28 2Ki.18.29 2Ki.18.30 2Ki.18.31 2Ki.18.32 | rabshakeh assyria hezekiah | What did Rabsaces promise?
Speaking for the Assyrian king, Rabsaces asks the people to ignore Ezechias and offers each his own vine, fig tree and water until removal. The promise gives no guarantee of permanent residence. -/
theorem ownVine (speaksFor : Talmud.Person → Catalog.Entry)
    (ignore : Talmud.Person → Talmud.Person)
    (offers : Talmud.Person → List String)
    (moves : Nat → Prop)
    (stay : Nat → Prop)
    (voice : speaksFor Catalog.rabshakeh = Catalog.assyria ∧ ignore Catalog.rabshakeh = Catalog.hezekiah)
    (goods : offers Catalog.rabshakeh = ["vine","fig tree","water"])
    (future : ∃ t, moves t)
    (departure : ∀ t, moves t → ¬ stay t) :
    speaksFor Catalog.rabshakeh = Catalog.assyria ∧ ignore Catalog.rabshakeh = Catalog.hezekiah ∧ (offers Catalog.rabshakeh).Nodup ∧ ¬ (∀ t, stay t) := by
  obtain ⟨t,h⟩ := future
  rw [goods]
  exact ⟨voice.1,voice.2,by decide,fun f => departure t h (f t)⟩

/-! 2Ki.18.33 2Ki.18.34 2Ki.18.35 | assyria hamath arpad sepharvaim hena ivvah samaria jerusalem | Which gods did not deliver?
Rabsaces names five places in his challenge about their gods. Samaria is the city he claims they failed to deliver. Jerusalem is the city under threat. Neither city is one of the five in the list. -/
theorem fiveGods (places : Catalog.Entry → List Catalog.Entry)
    (test target : Catalog.Entry → Catalog.Entry)
    (catalog : places Catalog.assyria = [Catalog.hamath,Catalog.arpad,Catalog.sepharvaim,Catalog.hena,Catalog.ivvah])
    (cities : test Catalog.assyria = Catalog.samaria ∧ target Catalog.assyria = Catalog.jerusalem) :
    let five := places Catalog.assyria
  five.length = failedGods.length ∧ five.Nodup ∧ test Catalog.assyria ∉ five ∧ target Catalog.assyria ∉ five ∧ target Catalog.assyria ≠ test Catalog.assyria := by
  rw [catalog,cities.1,cities.2]
  decide

/-! 2Ki.18.36 2Ki.18.37 | hezekiah rabshakeh eliakim shebna joah hilkiah-h2518g asaph-h0623h | What did the people answer?
The people obey the king by giving Rabsaces no answer. The three officials then report his words to Ezechias. Silence before one hearer coexists with a report to another. -/
theorem notAWord (father : Talmud.Person → Talmud.Person)
    (reports : Talmud.Person → Talmud.Person → List Talmud.Person)
    (orders : Talmud.Person → Talmud.Person → Prop)
    (answers : Talmud.Person → Nat)
    (command : orders Catalog.hezekiah Catalog.rabshakeh)
    (obey : ∀ k p, orders k p → answers p = 0)
    (recorded : reports Catalog.hezekiah Catalog.rabshakeh = [Catalog.eliakim,Catalog.shebna,Catalog.joah])
    (line : father Catalog.eliakim = Catalog.«hilkiah-h2518g» ∧ father Catalog.joah = Catalog.«asaph-h0623h») :
    answers Catalog.rabshakeh = 0 ∧ (reports Catalog.hezekiah Catalog.rabshakeh).length = 3 ∧ (reports Catalog.hezekiah Catalog.rabshakeh).Nodup ∧ father Catalog.eliakim ≠ father Catalog.joah ∧ ¬ (answers Catalog.rabshakeh = 0 → reports Catalog.hezekiah Catalog.rabshakeh = []) := by
  rw [recorded,line.1,line.2,obey _ _ command]
  decide

/-! 2Ki.19.1 2Ki.19.2 2Ki.19.3 2Ki.19.4 2Ki.19.5 | isaiah amoz hezekiah eliakim shebna rabshakeh assyria | What kind of day was it?
Ezechias sends Eliacim, Sobna and priests to Isaias son of Amos. In the image of childbirth the time has arrived and strength fails. The appeal for prayer concerns the remnant after the Assyrian envoy’s words. -/
theorem noStrength (father : Talmud.Person → Talmud.Person)
    (named : Talmud.Person → Talmud.Person → List Talmud.Person)
    (sender : Talmud.Person → Catalog.Entry)
    (due strength : Prop)
    (birth : Prop)
    (line : father Catalog.isaiah = Catalog.amoz)
    (appeal : named Catalog.hezekiah Catalog.isaiah = [Catalog.eliakim,Catalog.shebna])
    (envoy : sender Catalog.rabshakeh = Catalog.assyria)
    (image : due ∧ ¬ strength)
    (need : birth → strength) :
    (named Catalog.hezekiah Catalog.isaiah).Nodup ∧ father Catalog.isaiah = Catalog.amoz ∧ sender Catalog.rabshakeh = Catalog.assyria ∧ ¬ (due → birth) := by
  rw [appeal]
  exact ⟨by decide,line,envoy,fun h => image.2 (need (h image.1))⟩

/-! 2Ki.19.6 2Ki.19.7 2Ki.19.8 2Ki.19.9 | isaiah assyria rabshakeh lachish libnah cush tirhakah hezekiah | What did Isaias foretell?
Isaias predicts return and death by the sword after a report. Rabsaces finds the Assyrian king at Lobna after Lachis. News of Theraca king of Ethiopia prompts a fresh message to Ezechias. The two reports are kept distinct. -/
theorem report (predicts : Talmud.Person → Catalog.Entry → Prop)
    (heard returns sword : Prop)
    (stations : Talmud.Person → Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (ruler : Catalog.Entry → Talmud.Person)
    (letterAboutTo : Talmud.Person → Talmud.Person → Prop)
    (word : predicts Catalog.isaiah Catalog.assyria)
    (meaning : predicts Catalog.isaiah Catalog.assyria → heard → returns ∧ sword)
    (route : stations Catalog.rabshakeh Catalog.assyria = (Catalog.lachish,Catalog.libnah))
    (news : ruler Catalog.cush = Catalog.tirhakah ∧ letterAboutTo Catalog.tirhakah Catalog.hezekiah) :
    let camps := stations Catalog.rabshakeh Catalog.assyria
  camps.1 ≠ camps.2 ∧ letterAboutTo (ruler Catalog.cush) Catalog.hezekiah ∧ (heard → returns ∧ sword) := by
  rw [route,news.1]
  exact ⟨by decide,news.2,meaning word⟩

/-! 2Ki.18.34 2Ki.19.10 2Ki.19.11 2Ki.19.12 2Ki.19.13 | assyria hezekiah judah jerusalem gozan haran rezeph eden-h5729 telassar hamath arpad sepharvaim hena ivvah | What did the letter say?
The letter threatens Ezechias over Jerusalem. The first list mentions the children of Eden at Thelassar. The questions about kings repeat, in order, the five places from the earlier challenge about gods. -/
theorem threeKings (letter : Catalog.Entry → Talmud.Person → Talmud.Person → Catalog.Entry)
    (earlier now : List Catalog.Entry)
    (first : List Catalog.Entry)
    (home : Catalog.Entry → Catalog.Entry)
    (threat : letter Catalog.assyria Catalog.hezekiah Catalog.judah = Catalog.jerusalem)
    (peoples : first = [Catalog.gozan,Catalog.haran,Catalog.rezeph,Catalog.«eden-h5729»])
    (site : home Catalog.«eden-h5729» = Catalog.telassar)
    (gods : earlier = [Catalog.hamath,Catalog.arpad,Catalog.sepharvaim,Catalog.hena,Catalog.ivvah])
    (kings : now = [Catalog.hamath,Catalog.arpad,Catalog.sepharvaim,Catalog.hena,Catalog.ivvah]) :
    earlier = now ∧ now.length = 5 ∧ (∀ p ∈ first, p ∉ now) ∧ Catalog.«eden-h5729» ∈ first ∧ home Catalog.«eden-h5729» ∉ first ∧ letter Catalog.assyria Catalog.hezekiah Catalog.judah ∉ now := by
  rw [gods,kings,peoples,site,threat]
  decide

/-! 2Ki.19.14 2Ki.19.15 2Ki.19.16 2Ki.19.17 2Ki.19.18 2Ki.19.19 | assyria sennacherib hezekiah israel | What did Ezechias do with the letter?
Ezechias spreads the letter before the Lord. He grants the destruction of other peoples’ gods, then denies that destruction of handmade objects proves the defeat of the God of Israel. -/
theorem notGods (ruler : Catalog.Entry → Talmud.Person)
    (prays : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (handmade destroyed divine : Nat → Prop)
    (target : Nat)
    (king : ruler Catalog.assyria = Catalog.sennacherib)
    (letter : prays Catalog.hezekiah Catalog.israel Catalog.sennacherib)
    (concession : destroyed target ∧ handmade target)
    (distinction : ∀ x, handmade x → ¬ divine x) :
    prays Catalog.hezekiah Catalog.israel (ruler Catalog.assyria) ∧ (∃ x, destroyed x ∧ ¬ divine x) ∧ ¬ (∀ x, destroyed x → divine x) := by
  have h := distinction _ concession.2
  rw [king]
  exact ⟨letter,⟨_,concession.1,h⟩,fun f => h (f _ concession.1)⟩

/-! 2Ki.19.20 2Ki.19.21 2Ki.19.22 2Ki.19.23 2Ki.19.24 | isaiah amoz assyria sennacherib hezekiah jerusalem israel carmel-lebanon lebanon egypt | How did the daughter of Sion answer?
Isaias son of Amos sends the answer to Ezechias. The daughter of Jerusalem mocks Sennacherib, who reproached the Holy One of Israel. The Douay boast names Carmel of Libanus and enclosed waters. The Russian text explicitly names the rivers of Egypt. -/
theorem laughed (father : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (answer : Talmud.Person → Talmud.Person → Talmud.Person)
    (mock : Catalog.Entry → Talmud.Person)
    (reproach : Talmud.Person → Talmud.Person)
    (forest rivers : Talmud.Person → Catalog.Entry)
    (mountain : Catalog.Entry → Catalog.Entry)
    (line : father Catalog.isaiah = Catalog.amoz)
    (who : king Catalog.assyria = Catalog.sennacherib)
    (oracle : answer Catalog.isaiah Catalog.hezekiah = Catalog.sennacherib ∧ mock Catalog.jerusalem = Catalog.sennacherib)
    (charge : reproach Catalog.sennacherib = Catalog.israel)
    (west : forest Catalog.sennacherib = Catalog.«carmel-lebanon» ∧ mountain Catalog.«carmel-lebanon» = Catalog.lebanon)
    (east : rivers Catalog.sennacherib = Catalog.egypt) :
    father Catalog.isaiah = Catalog.amoz ∧ answer Catalog.isaiah Catalog.hezekiah = mock Catalog.jerusalem ∧ mock Catalog.jerusalem = king Catalog.assyria ∧ reproach (mock Catalog.jerusalem) = Catalog.israel ∧ mountain (forest (king Catalog.assyria)) ≠ rivers (king Catalog.assyria) := by
  rw [oracle.1,oracle.2,who,west.1,west.2,east]
  exact ⟨line,rfl,rfl,charge,by decide⟩

/-! 2Ki.19.25 2Ki.19.26 2Ki.19.27 2Ki.19.28 |  | What would be put in Sennacherib’s nose?
The ring in the nose and bit at the lips are paired with a return by the same road. Traversing the outward and reverse routes preserves equal lengths and exchanges their endpoints. -/
theorem ringAndBit (inward outward : List Catalog.Entry)
    (restraints : List String)
    (items : restraints = ["ring","bit"])
    (back : outward = inward.reverse) :
    restraints.Nodup ∧ restraints.length = 2 ∧ inward.length = outward.length ∧ inward.head? = outward.getLast? ∧ inward.getLast? = outward.head? := by
  rw [items,back]
  simp

/-! 2Ki.19.29 2Ki.19.30 2Ki.19.31 | hezekiah judah jerusalem | What was the sign for Ezechias?
Ezechias receives a three-year sign. Growth comes of itself the first two years. Sowing and reaping resume in the third. What remains of Juda takes root and bears fruit, and the remnant goes out from Jerusalem. -/
theorem threeYears (years : Talmud.Person → List Bool)
    (fromCity : Talmud.Person → Catalog.Entry)
    (sign : years Catalog.hezekiah = [false,false,true])
    (remnant : fromCity Catalog.judah = Catalog.jerusalem) :
    (years Catalog.hezekiah).take 2 = [false,false] ∧ (years Catalog.hezekiah)[2]? = some true ∧ (years Catalog.hezekiah).count true = 1 ∧ fromCity Catalog.judah = Catalog.jerusalem := by
  rw [sign]
  exact ⟨rfl,rfl,by decide,remnant⟩

/-! 2Ki.19.32 2Ki.19.33 2Ki.19.34 | david assyria | Would an arrow be shot?
The promise for David’s sake rules out entering the city, shooting an arrow, approaching with shield or raising a mound. Any one of these would contradict the promised defense. -/
theorem noArrow (defended : Talmud.Person → Prop)
    (enters shield mound : Catalog.Entry → Prop)
    (arrows : Catalog.Entry → Nat)
    (promise : defended Catalog.david)
    (terms : defended Catalog.david → ¬ enters Catalog.assyria ∧ arrows Catalog.assyria = 0 ∧ ¬ shield Catalog.assyria ∧ ¬ mound Catalog.assyria) :
    ¬ (enters Catalog.assyria ∨ 0 < arrows Catalog.assyria ∨ shield Catalog.assyria ∨ mound Catalog.assyria) := by
  obtain ⟨a,b,c,d⟩ := terms promise
  simp [a,b,c,d]

/-! 2Ki.19.35 2Ki.19.36 2Ki.19.37 | assyria sennacherib nineveh nisroch adrammelech sharezer ararat esarhaddon | How many died in the night?
The account distinguishes the 185,000 struck in the Assyrian camp from the later death of Sennacherib in Ninive. Two sons kill him and flee to the land called Ararat in Hebrew. Another son succeeds him. -/
theorem slain (ruler : Catalog.Entry → Talmud.Person)
    (losses : Catalog.Entry → Nat)
    (returns shrine : Talmud.Person → Catalog.Entry)
    (killers : Talmud.Person → List Talmud.Person)
    (flight : Talmud.Person → Catalog.Entry)
    (heir : Talmud.Person → Talmud.Person)
    (camp : losses Catalog.assyria = 185000)
    (king : ruler Catalog.assyria = Catalog.sennacherib ∧ returns Catalog.sennacherib = Catalog.nineveh)
    (temple : shrine Catalog.sennacherib = Catalog.nisroch)
    (attack : killers Catalog.sennacherib = [Catalog.adrammelech,Catalog.sharezer])
    (escape : flight Catalog.adrammelech = Catalog.ararat ∧ flight Catalog.sharezer = Catalog.ararat)
    (nextKing : heir Catalog.sennacherib = Catalog.esarhaddon) :
    let p := ruler Catalog.assyria
  losses Catalog.assyria = 100000 + 85000 ∧ shrine p = Catalog.nisroch ∧ (killers p).length = 2 ∧ heir p ∉ killers p ∧ ∀ s ∈ killers p, flight s = Catalog.ararat ∧ flight s ≠ returns p := by
  rw [king.1,camp]
  dsimp only
  rw [attack,king.2,nextKing]
  refine ⟨rfl,temple,rfl,by decide,?_⟩
  simp [escape.1,escape.2] <;> decide

/-! 2Ki.20.1 2Ki.20.2 2Ki.20.3 | isaiah amoz hezekiah | What did Ezechias pray?
Isaias son of Amos brings the warning of death. Ezechias turns his face to the wall, prays and weeps. The same person receives the warning and appeals for remembrance. -/
theorem wall (father warns : Talmud.Person → Talmud.Person)
    (turned prays weeps : Talmud.Person → Prop)
    (line : father Catalog.isaiah = Catalog.amoz)
    (warning : warns Catalog.isaiah = Catalog.hezekiah)
    (acts : turned Catalog.hezekiah ∧ prays Catalog.hezekiah ∧ weeps Catalog.hezekiah) :
    ∃ p, father p = Catalog.amoz ∧ turned (warns p) ∧ prays (warns p) ∧ weeps (warns p) := by
  refine ⟨_,line,?_⟩
  rw [warning]
  exact acts

/-! 2Ki.18.2 2Ki.20.4 2Ki.20.5 2Ki.20.6 2Ki.20.7 | isaiah hezekiah david assyria | How many years were added?
Isaias brings a promise of fifteen more years and a visit to the temple on the third day. Figs are laid on the boil. If the added years are counted inside the stated twenty-nine, fourteen are left in the remainder. The calculation alone does not date the illness. -/
theorem fifteen (extension : Talmud.Person → Talmud.Person → Nat)
    (visit : Talmud.Person → Nat)
    (defense : Talmud.Person → Catalog.Entry → Prop)
    (orders : Talmud.Person → String → Talmud.Person → Prop)
    (message : extension Catalog.isaiah Catalog.hezekiah = added ∧ visit Catalog.hezekiah = 3)
    (city : defense Catalog.david Catalog.assyria)
    (remedy : orders Catalog.isaiah "figs" Catalog.hezekiah) :
    extension Catalog.isaiah Catalog.hezekiah = 15 ∧ reign - extension Catalog.isaiah Catalog.hezekiah = 14 ∧ visit Catalog.hezekiah = 3 ∧ defense Catalog.david Catalog.assyria ∧ orders Catalog.isaiah "figs" Catalog.hezekiah := by
  rw [message.1]
  exact ⟨rfl,rfl,message.2,city,remedy⟩

/-! 2Ki.20.8 2Ki.20.9 2Ki.20.10 2Ki.20.11 | hezekiah isaiah ahaz | Which way did the shadow go?
Isaias offers two directions. Ezechias asks for the shadow to go back ten steps on the dial of Achaz. In signed step coordinates the two possible endpoints are twenty steps apart. -/
theorem backward (step forward : Talmud.Person → Int)
    (asks : Talmud.Person → Talmud.Person → Int)
    (afterSign : Talmud.Person → Int)
    (request : asks Catalog.hezekiah Catalog.isaiah = -10)
    (alternative : forward Catalog.ahaz = step Catalog.ahaz + 10)
    (motion : afterSign Catalog.ahaz = step Catalog.ahaz + asks Catalog.hezekiah Catalog.isaiah) :
    afterSign Catalog.ahaz < step Catalog.ahaz ∧ forward Catalog.ahaz - afterSign Catalog.ahaz = 20 := by
  rw [motion,request,alternative]
  omega

/-! 2Ki.20.12 2Ki.20.13 2Ki.20.14 2Ki.20.15 | babylon merodach-baladan baladan hezekiah isaiah | What did the envoys see?
The king of Babylon, son of Baladan, sends letters and a gift after the illness. In his answer to Isaias, Ezechias claims he showed every treasure. This rules out any hidden item within that collection. -/
theorem shownAll (king : Catalog.Entry → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (sent : Talmud.Person → Talmud.Person → Prop)
    (treasure shown : Talmud.Person → Nat → Prop)
    (reply : Talmud.Person → Talmud.Person → Prop)
    (line : king Catalog.babylon = Catalog.«merodach-baladan» ∧ father Catalog.«merodach-baladan» = Catalog.baladan)
    (visit : sent Catalog.«merodach-baladan» Catalog.hezekiah)
    (account : reply Catalog.hezekiah Catalog.isaiah)
    (content : reply Catalog.hezekiah Catalog.isaiah → ∀ n, treasure Catalog.hezekiah n → shown Catalog.hezekiah n) :
    father (king Catalog.babylon) = Catalog.baladan ∧ sent (king Catalog.babylon) Catalog.hezekiah ∧ ¬ ∃ n, treasure Catalog.hezekiah n ∧ ¬ shown Catalog.hezekiah n := by
  rw [line.1]
  refine ⟨line.2,visit,?_⟩
  rintro ⟨n,t,h⟩
  exact h (content account n t)

/-! 2Ki.20.16 2Ki.20.17 2Ki.20.18 2Ki.20.19 | isaiah hezekiah babylon | What did Ezechias answer the judgment?
The word about a future removal of the treasures to Babylon and Ezechias’ wish for peace in his own days have different time scopes. In a model with a later removal, peace during the reign need not imply peace for all time. -/
theorem inMyDays (warns : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (ownDays peace : Nat → Prop)
    (later : Nat)
    (word : warns Catalog.isaiah Catalog.hezekiah Catalog.babylon)
    (wish : ∀ t, ownDays t → peace t)
    (future : ¬ peace later) :
    warns Catalog.isaiah Catalog.hezekiah Catalog.babylon ∧ ¬ ownDays later ∧ ¬ (∀ t, peace t) := by
  exact ⟨word,fun h => future (wish _ h),fun h => future (h _)⟩

/-! 2Ki.20.20 2Ki.20.21 | judah hezekiah manasseh-h4519h | What did Ezechias build?
The annals of Juda name the pool and conduit and state their purpose, bringing water into the city. Manasses succeeds his father. The two works belong to the earlier king. -/
theorem conduit (king father heir : Talmud.Person → Talmud.Person)
    (works : Talmud.Person → List String)
    (water : Talmud.Person → Prop)
    (entry : king Catalog.judah = Catalog.hezekiah)
    (projects : works Catalog.hezekiah = ["pool","conduit"] ∧ water Catalog.hezekiah)
    (line : father Catalog.«manasseh-h4519h» = Catalog.hezekiah ∧ heir Catalog.hezekiah = Catalog.«manasseh-h4519h») :
    let p := king Catalog.judah
  (works p).length = 2 ∧ (works p).Nodup ∧ water p ∧ father (heir p) = p ∧ heir p ≠ p := by
  rw [entry]
  dsimp only
  rw [projects.1,line.2]
  exact ⟨rfl,by decide,projects.2,line.1,by decide⟩

end Bible.TwoKingsHezekiah
