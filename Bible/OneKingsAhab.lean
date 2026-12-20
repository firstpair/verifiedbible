import Bible.Catalog

namespace Bible.OneKingsAhab

-- The battles with Benadad (chapter 20): (place, Syrians slain).
def aphek : Nat := 100000
def wallFell : Nat := 27000

/-! 1Ki.20.1 1Ki.20.2 1Ki.20.3 1Ki.20.4 1Ki.20.5 1Ki.20.6 | syria ben-hadad-ahab samaria israel ahab | What did Benadad demand?
At the siege of Samaria Benadad of Syria first demands silver, gold, wives and children from Achab of Israel. His second message extends the search to the houses of the servants. -/
theorem demands (king : Catalog.Entry → Talmud.Person)
    (rules : Talmud.Person → Talmud.Person)
    (besieges : Talmud.Person → Catalog.Entry → Prop)
    (homes : Talmud.Person → Talmud.Person → Bool → List String)
    (north : king Catalog.syria = Catalog.«ben-hadad-ahab»)
    (city : besieges Catalog.«ben-hadad-ahab» Catalog.samaria)
    (south : rules Catalog.israel = Catalog.ahab)
    (first : homes Catalog.«ben-hadad-ahab» Catalog.ahab false = ["king"])
    (next : homes Catalog.«ben-hadad-ahab» Catalog.ahab true = ["king","servants"]) :
    besieges (king Catalog.syria) Catalog.samaria ∧ "servants" ∉ homes (king Catalog.syria) (rules Catalog.israel) false ∧ "servants" ∈ homes (king Catalog.syria) (rules Catalog.israel) true := by
  rw [north,south,first,next]
  exact ⟨city,by decide,by decide⟩

/-! 1Ki.20.7 1Ki.20.8 1Ki.20.9 1Ki.20.10 1Ki.20.11 1Ki.20.12 | israel ben-hadad-ahab samaria | What did Achab answer the boast?
The elders of Israel reject the second demand. Benadad boasts about Samaria before the outcome. Achab’s answer distinguishes preparing for battle from having won it. -/
theorem girded (boasts : Talmud.Person → Catalog.Entry → Prop)
    (rejects : Talmud.Person → Talmud.Person → Prop)
    (prepared won : Talmud.Person → Prop)
    (reply : rejects Catalog.israel Catalog.«ben-hadad-ahab»)
    (threat : boasts Catalog.«ben-hadad-ahab» Catalog.samaria)
    (begun : prepared Catalog.«ben-hadad-ahab»)
    (openCase : ¬ won Catalog.«ben-hadad-ahab») :
    rejects Catalog.israel Catalog.«ben-hadad-ahab» ∧ ¬ ∀ p, boasts p Catalog.samaria → prepared p → won p := by
  exact ⟨reply,fun h => openCase (h _ threat begun)⟩

/-! 1Ki.20.13 1Ki.20.14 1Ki.20.15 1Ki.20.16 1Ki.20.17 1Ki.20.18 1Ki.20.19 1Ki.20.20 1Ki.20.21 | israel ahab samaria ben-hadad-ahab syria | How few went out first?
The first company numbers 232. With the seven thousand mustered afterward the total reaches 7,232. Achab is the king addressed at Samaria. Benadad escapes when the Syrians flee. -/
theorem few (king : Talmud.Person → Talmud.Person)
    (escapesAsKingOf : Talmud.Person → Catalog.Entry → Prop)
    (company : Catalog.Entry → Nat × Nat)
    (leader : king Catalog.israel = Catalog.ahab)
    (muster : company Catalog.samaria = (232,7000))
    (flight : escapesAsKingOf Catalog.«ben-hadad-ahab» Catalog.syria) :
    king Catalog.israel ≠ Catalog.«ben-hadad-ahab» ∧ (company Catalog.samaria).1 + (company Catalog.samaria).2 = 7232 ∧ (company Catalog.samaria).1 < (company Catalog.samaria).2 ∧ escapesAsKingOf Catalog.«ben-hadad-ahab» Catalog.syria := by
  rw [leader,muster]
  exact ⟨by decide,rfl,by decide,flight⟩

/-! 1Ki.20.22 1Ki.20.23 1Ki.20.24 1Ki.20.25 | syria israel | What did the Syrians say of Israel’s gods?
The Syrians reason that Israel will be weaker on the plains. Their proposal depends on a difference between terrain types. Equal predictions for both would defeat that reasoning. -/
theorem hills (predicts : Catalog.Entry → Talmud.Person → Bool → Bool)
    (hill : predicts Catalog.syria Catalog.israel true = false)
    (plain : predicts Catalog.syria Catalog.israel false = true) :
    ¬ ∀ a b, predicts Catalog.syria Catalog.israel a = predicts Catalog.syria Catalog.israel b := by
  intro h
  have same := h true false
  rw [hill,plain] at same
  contradiction

/-! 1Ki.20.26 1Ki.20.27 1Ki.20.28 1Ki.20.29 1Ki.20.30 | israel syria aphek-h0663i ben-hadad-ahab | How many Syrians fell at Aphec?
The first count records a hundred thousand Syrian footmen. The wall of Aphec falls on 27,000 of those left. These disjoint counts give 127,000 people affected. Benadad escapes into the city. -/
theorem fell (battle : Talmud.Person → Catalog.Entry → Nat)
    (wall : Catalog.Entry → Nat)
    (refuge : Talmud.Person → Catalog.Entry)
    (field : battle Catalog.israel Catalog.syria = aphek)
    (city : wall Catalog.«aphek-h0663i» = wallFell)
    (flight : refuge Catalog.«ben-hadad-ahab» = Catalog.«aphek-h0663i») :
    battle Catalog.israel Catalog.syria + wall (refuge Catalog.«ben-hadad-ahab») = 127000 ∧ wall Catalog.«aphek-h0663i» < battle Catalog.israel Catalog.syria := by
  rw [field,flight,city]
  decide

/-! 1Ki.20.31 1Ki.20.32 1Ki.20.33 1Ki.20.34 | israel ben-hadad-ahab samaria damascus | What did Achab do with Benadad?
The king of Israel calls Benadad his brother and releases him by covenant. Benadad offers streets in Damascus in parallel with the earlier arrangement in Samaria. -/
theorem brother (callsBrother releases : Talmud.Person → Talmud.Person → Prop)
    (streets : Bool → Catalog.Entry)
    (word : callsBrother Catalog.israel Catalog.«ben-hadad-ahab»)
    (promise : streets false = Catalog.samaria ∧ streets true = Catalog.damascus)
    (peace : releases Catalog.israel Catalog.«ben-hadad-ahab») :
    (∃ p, callsBrother Catalog.israel p ∧ releases Catalog.israel p) ∧ streets false ≠ streets true := by
  rw [promise.1,promise.2]
  exact ⟨⟨_,word,peace⟩,by decide⟩

/-! 1Ki.20.35 1Ki.20.36 1Ki.20.37 1Ki.20.38 |  | Why did the lion kill the man?
The first man refuses to strike the prophet. Another strikes and wounds him. A single person at a single encounter cannot satisfy the two opposite descriptions. -/
theorem refused (strikes : Nat → Prop)
    (first second : Nat)
    (no : ¬ strikes first)
    (yes : strikes second) :
    first ≠ second := by
  grind

/-! 1Ki.20.39 1Ki.20.40 1Ki.20.41 1Ki.20.42 1Ki.20.43 | israel samaria | What was the prophet’s parable?
The king judges the invented case of a lost captive. The prophet applies that sentence to the king of Israel for releasing the man entrusted to him. He returns to Samaria. -/
theorem lifeForLife (returns : Talmud.Person → Catalog.Entry)
    (judges : Talmud.Person → Prop → Prop)
    (answer released : Prop)
    (story : judges Catalog.israel answer)
    (sentence : judges Catalog.israel answer → released → answer)
    (actual : released)
    (home : returns Catalog.israel = Catalog.samaria) :
    answer ∧ returns Catalog.israel = Catalog.samaria := by
  exact ⟨sentence story actual,home⟩

/-! 1Ki.21.1 1Ki.21.2 1Ki.21.3 1Ki.21.4 | naboth jezreel ahab samaria | Why would Naboth not sell?
Naboth of Jezrahel refuses to give Achab the vineyard inherited from his fathers. The offer of a better vineyard or money does not produce a sale. -/
theorem inheritance (home seat : Talmud.Person → Catalog.Entry)
    (offer : Talmud.Person → Talmud.Person → Bool → Prop)
    (consent : Talmud.Person → Talmud.Person → Prop)
    (origin : home Catalog.naboth = Catalog.jezreel)
    (court : seat Catalog.ahab = Catalog.samaria)
    (choice : ∀ money, offer Catalog.ahab Catalog.naboth money)
    (refusal : ¬ consent Catalog.naboth Catalog.ahab) :
    home Catalog.naboth ≠ seat Catalog.ahab ∧ ¬ ∀ p q, offer p q true → offer p q false → consent q p := by
  rw [origin,court]
  exact ⟨by decide,fun h => refusal (h _ _ (choice _) (choice _))⟩

/-! 1Ki.21.5 1Ki.21.6 1Ki.21.7 1Ki.21.8 1Ki.21.9 1Ki.21.10 | jezebel ahab israel naboth jezreel | What did Jezabel write?
Jezabel writes in Achab’s name and seals with his ring. The letters order the elders in Naboth’s town to produce two accusers. The writer is different from the Israelite king named in the seal. -/
theorem twoWitnesses (nameOn king : Talmud.Person → Talmud.Person)
    (town : Talmud.Person → Catalog.Entry)
    (accusers : Catalog.Entry → Nat)
    (signedBy : nameOn Catalog.jezebel = Catalog.ahab)
    (rule : king Catalog.israel = Catalog.ahab)
    (place : town Catalog.naboth = Catalog.jezreel)
    (pair : accusers Catalog.jezreel = 2) :
    nameOn Catalog.jezebel = king Catalog.israel ∧ nameOn Catalog.jezebel ≠ Catalog.jezebel ∧ accusers (town Catalog.naboth) = 2 := by
  rw [signedBy,rule,place,pair]
  decide

/-! 1Ki.21.11 1Ki.21.12 1Ki.21.13 1Ki.21.14 1Ki.21.15 1Ki.21.16 | jezebel jezreel naboth ahab | Who stoned Naboth?
The elders of Jezrahel carry out Jezabel’s orders. She learns of Naboth’s death and sends Achab to possess the vineyard. The notice of death precedes possession. -/
theorem stoned (command : Talmud.Person → Catalog.Entry → Prop)
    (death told takes : Talmud.Person → Nat)
    (order : command Catalog.jezebel Catalog.jezreel)
    (report : death Catalog.naboth < told Catalog.jezebel)
    (after : told Catalog.jezebel < takes Catalog.ahab) :
    command Catalog.jezebel Catalog.jezreel ∧ death Catalog.naboth < takes Catalog.ahab := by
  grind

/-! 1Ki.21.17 1Ki.21.18 1Ki.21.19 1Ki.21.20 | elijah tishbe ahab israel samaria naboth | Where would the dogs lick Achab’s blood?
Elias the Thesbite is sent to Achab, king of Israel in Samaria. In the announced judgment, the place where dogs lick Naboth’s blood supplies the place mentioned for Achab. This comparison concerns the wording of the warning. -/
theorem samePlace (king : Talmud.Person → Talmud.Person)
    (town seat predicted : Talmud.Person → Catalog.Entry)
    (sent : Talmud.Person → Talmud.Person → Prop)
    (prophet : town Catalog.elijah = Catalog.tishbe)
    (mission : sent Catalog.elijah Catalog.ahab)
    (court : king Catalog.israel = Catalog.ahab ∧ seat Catalog.ahab = Catalog.samaria)
    (reply : predicted Catalog.ahab = predicted Catalog.naboth) :
    town Catalog.elijah = Catalog.tishbe ∧ sent Catalog.elijah (king Catalog.israel) ∧ seat (king Catalog.israel) = Catalog.samaria ∧ predicted (king Catalog.israel) = predicted Catalog.naboth := by
  grind

/-! 1Ki.21.21 1Ki.21.22 1Ki.21.23 1Ki.21.24 1Ki.21.25 1Ki.21.26 | jeroboam nebat baasha ahijah-h0281i israel ahab jezebel jezreel amorites | Was there another like Achab?
The sentence compares Achab’s house with those of Jeroboam son of Nabat and Baasa son of Ahias. The conduct compared with that of the Amorrhites and the warning about Jezabel at Jezrahel concern the same royal household. -/
theorem noneLike (father king : Talmud.Person → Talmud.Person)
    (likePeople : Talmud.Person → Catalog.Entry → Prop)
    (site : Talmud.Person → Catalog.Entry)
    (wives : Talmud.Person → Talmud.Person)
    (line : father Catalog.jeroboam = Catalog.nebat ∧ father Catalog.baasha = Catalog.«ahijah-h0281i»)
    (house : king Catalog.israel = Catalog.ahab ∧ wives Catalog.ahab = Catalog.jezebel)
    (warning : site Catalog.jezebel = Catalog.jezreel)
    (way : likePeople Catalog.ahab Catalog.amorites) :
    [Catalog.jeroboam,Catalog.baasha].map father = [Catalog.nebat,Catalog.«ahijah-h0281i»] ∧ site (wives (king Catalog.israel)) = Catalog.jezreel ∧ likePeople (king Catalog.israel) Catalog.amorites := by
  rw [house.1,house.2]
  exact ⟨by simp [line.1,line.2],warning,way⟩

/-! 1Ki.21.27 1Ki.21.28 1Ki.21.29 | elijah tishbe ahab | Why was the evil deferred?
Elias of Thesbe receives the explanation for the delay. Because Achab humbled himself, the judgment on his house is assigned to his son’s days. Delay is compatible with a sentence still in force. -/
theorem deferred (town : Talmud.Person → Catalog.Entry)
    (humble : Talmud.Person → Prop)
    (days : Talmud.Person → Bool → Prop)
    (thesbite : town Catalog.elijah = Catalog.tishbe)
    (response : humble Catalog.ahab)
    (word : humble Catalog.ahab → ¬ days Catalog.ahab false ∧ days Catalog.ahab true) :
    town Catalog.elijah = Catalog.tishbe ∧ ¬ days Catalog.ahab false ∧ ∃ later, days Catalog.ahab later := by
  exact ⟨thesbite,(word response).1,true,(word response).2⟩

/-! 1Ki.22.1 1Ki.22.2 1Ki.22.3 1Ki.22.4 1Ki.22.5 1Ki.22.6 1Ki.22.7 1Ki.22.8 1Ki.22.9 | judah jehoshaphat israel syria ramoth gilead micaiah imlah | Was there another prophet?
Josaphat of Juda asks whether there is another prophet to consult about Ramoth Galaad. The account says “about four hundred”. Micheas son of Jemla stands outside that group. His inclusion increases the count by one without making the estimate exact. -/
theorem oneLeft (king father : Talmud.Person → Talmud.Person)
    (peace : Talmud.Person → Catalog.Entry → Nat)
    (district : Catalog.Entry → Catalog.Entry)
    (consulted : List Talmud.Person)
    (reign : king Catalog.judah = Catalog.jehoshaphat)
    (truce : peace Catalog.israel Catalog.syria = 3)
    (site : district Catalog.ramoth = Catalog.gilead)
    (line : father Catalog.micaiah = Catalog.imlah)
    (another : Catalog.micaiah ∉ consulted) :
    king Catalog.judah = Catalog.jehoshaphat ∧ district Catalog.ramoth = Catalog.gilead ∧ 0 < peace Catalog.israel Catalog.syria ∧ (∃ p, father p = Catalog.imlah ∧ p ∉ consulted ∧ (consulted ++ [p]).length = consulted.length + 1) := by
  rw [truce]
  exact ⟨reign,site,by decide,⟨_,line,another,by simp⟩⟩

/-! 1Ki.22.10 1Ki.22.11 1Ki.22.12 1Ki.22.13 1Ki.22.14 | judah jehoshaphat israel samaria zedekiah-h6667g chenaanah syria micaiah ramoth gilead | What did Sedecias make?
At Samaria before Israel and Josaphat of Juda, Sedecias son of Chanaana presents iron horns and promises victory over Syria. Micheas is asked to agree about the march to Ramoth Galaad. His pledge is to speak what he is given. -/
theorem horns (king father : Talmud.Person → Talmud.Person)
    (court : Talmud.Person → Talmud.Person → Catalog.Entry)
    (horns : Talmud.Person → Catalog.Entry → String)
    (answer : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (judah : king Catalog.judah = Catalog.jehoshaphat)
    (gate : court Catalog.israel Catalog.jehoshaphat = Catalog.samaria)
    (line : father Catalog.«zedekiah-h6667g» = Catalog.chenaanah)
    (sign : horns Catalog.«zedekiah-h6667g» Catalog.syria = "iron")
    (place : answer Catalog.micaiah Catalog.ramoth = Catalog.gilead) :
    court Catalog.israel (king Catalog.judah) = Catalog.samaria ∧ (∃ p, father p = Catalog.chenaanah ∧ horns p Catalog.syria = "iron" ∧ p ≠ Catalog.micaiah) ∧ answer Catalog.micaiah Catalog.ramoth = Catalog.gilead := by
  rw [judah]
  exact ⟨gate,⟨_,line,sign,by decide⟩,place⟩

/-! 1Ki.22.15 1Ki.22.16 1Ki.22.17 1Ki.22.18 | ramoth gilead micaiah israel jehoshaphat | What did Micheas see?
The question concerns the march to Ramoth Galaad. Micheas sees Israel scattered like sheep without a shepherd. The king repeats to Josaphat what he had said about the prophet’s answer. -/
theorem noShepherd (district : Catalog.Entry → Catalog.Entry)
    (vision : Talmud.Person → Talmud.Person → Option Talmud.Person)
    (tells : Talmud.Person → Talmud.Person → Prop)
    (site : district Catalog.ramoth = Catalog.gilead)
    (flock : vision Catalog.micaiah Catalog.israel = none)
    (reply : tells Catalog.israel Catalog.jehoshaphat) :
    district Catalog.ramoth = Catalog.gilead ∧ tells Catalog.israel Catalog.jehoshaphat ∧ ¬ ∃ p, vision Catalog.micaiah Catalog.israel = some p := by
  rw [flock]
  exact ⟨site,reply,by simp⟩

/-! 1Ki.22.19 1Ki.22.20 1Ki.22.21 1Ki.22.22 1Ki.22.23 | israel ahab ramoth gilead | Who would deceive Achab?
In the vision the aim is that Achab go up and fall at Ramoth Galaad. One spirit proposes to speak in the mouths of all the king’s prophets. Agreement within that group is compatible with common deception. -/
theorem lyingSpirit (king : Talmud.Person → Talmud.Person)
    (district : Catalog.Entry → Catalog.Entry)
    (prophet deceived : Talmud.Person → Nat → Prop)
    (throne : king Catalog.israel = Catalog.ahab)
    (site : district Catalog.ramoth = Catalog.gilead)
    (voice : ∀ i, prophet Catalog.ahab i → deceived Catalog.ahab i) :
    district Catalog.ramoth = Catalog.gilead ∧ ¬ ∃ i, prophet (king Catalog.israel) i ∧ ¬ deceived (king Catalog.israel) i := by
  rw [throne]
  exact ⟨site,fun ⟨i,p,d⟩ => d (voice i p)⟩

/-! 1Ki.22.24 1Ki.22.25 1Ki.22.26 1Ki.22.27 1Ki.22.28 | zedekiah-h6667g chenaanah micaiah amon-h0526g joash-h3101h king-joash-father israel | What was Micheas’ test?
Sedecias son of Chanaana strikes Micheas. The king orders him sent to Ammon and Joas, called son of Amalech in Douay. Micheas makes a return in peace a disproof of his message. Failure to return alone would not prove the message. -/
theorem test (father : Talmud.Person → Talmud.Person)
    (sentTo : Talmud.Person → List Talmud.Person)
    (returns speaks : Talmud.Person → Prop)
    (line : father Catalog.«zedekiah-h6667g» = Catalog.chenaanah)
    (guards : sentTo Catalog.micaiah = [Catalog.«amon-h0526g»,Catalog.«joash-h3101h»])
    (printed : father Catalog.«joash-h3101h» = Catalog.«king-joash-father»)
    (challenge : returns Catalog.israel → ¬ speaks Catalog.micaiah) :
    father Catalog.«zedekiah-h6667g» = Catalog.chenaanah ∧ (∃ p ∈ sentTo Catalog.micaiah, father p = Catalog.«king-joash-father») ∧ (speaks Catalog.micaiah → ¬ returns Catalog.israel) := by
  rw [guards]
  exact ⟨line,⟨Catalog.«joash-h3101h»,by decide,printed⟩,fun h r => challenge r h⟩

/-! 1Ki.22.29 1Ki.22.30 1Ki.22.31 1Ki.22.32 1Ki.22.33 | ramoth gilead judah jehoshaphat israel syria | Whom were the captains to fight?
At Ramoth Galaad the Syrian captains are to fight only the king of Israel. They turn toward Josaphat, then stop when they recognize him as someone else. The order does not make the king of Juda their target. -/
theorem kingOnly (king : Talmud.Person → Talmud.Person)
    (district : Catalog.Entry → Catalog.Entry)
    (target : Catalog.Entry → Talmud.Person → Prop)
    (place : district Catalog.ramoth = Catalog.gilead)
    (judah : king Catalog.judah = Catalog.jehoshaphat)
    (other : king Catalog.israel ≠ Catalog.jehoshaphat)
    (orders : ∀ p, target Catalog.syria p → p = king Catalog.israel) :
    district Catalog.ramoth = Catalog.gilead ∧ ¬ target Catalog.syria (king Catalog.judah) := by
  grind

/-! 1Ki.22.34 1Ki.22.35 1Ki.22.36 1Ki.22.37 1Ki.22.38 | syria israel samaria | Who struck the king?
An unnamed archer shoots at a venture during the fighting with Syria. The king of Israel dies that evening. The chariot is washed in the pool of Samaria. The account does not identify the archer with a named commander. -/
theorem venture (shot : Catalog.Entry → Talmud.Person → Prop)
    (died : Talmud.Person → Prop)
    (washed : Talmud.Person → Catalog.Entry)
    (aimed : Talmud.Person → Prop)
    (strike : shot Catalog.syria Catalog.israel)
    (loss : died Catalog.israel)
    (pool : washed Catalog.israel = Catalog.samaria)
    (chance : ¬ aimed Catalog.israel) :
    washed Catalog.israel = Catalog.samaria ∧ ¬ ∀ p, shot Catalog.syria p → died p → aimed p := by
  exact ⟨pool,fun h => chance (h _ strike loss)⟩

/-! 1Ki.22.39 1Ki.22.40 | ahab israel ahaziah-h0274g | What did Achab build?
The closing notice attributes the ivory house to Achab and records the accession of Ochozias. Builder and successor are distinct people. -/
theorem ivory (building : Talmud.Person → String)
    (nextKing : Talmud.Person → Talmud.Person → Talmud.Person)
    (made : building Catalog.ahab = "ivory house")
    (son : nextKing Catalog.israel Catalog.ahab = Catalog.«ahaziah-h0274g») :
    ∃ p, building p = "ivory house" ∧ nextKing Catalog.israel p ≠ p := by
  exact ⟨_,made,by rw [son]; decide⟩

/-! 1Ki.22.41 1Ki.22.42 1Ki.22.43 1Ki.22.44 1Ki.22.45 1Ki.22.46 | jehoshaphat asa azubah-h5806g shilhi ahab israel judah jerusalem | How long did Josaphat reign?
Asa’s son Josaphat begins in the fourth year of Achab of Israel, aged thirty-five. The recorded twenty-five years in Jerusalem give a sum of sixty. Azuba, daughter of Salai, is his mother. -/
theorem josaphat (father mother : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (age : Talmud.Person → Nat)
    (span : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (line : father Catalog.jehoshaphat = Catalog.asa ∧ mother Catalog.jehoshaphat = Catalog.«azubah-h5806g» ∧ father Catalog.«azubah-h5806g» = Catalog.shilhi)
    (whenAt : date Catalog.jehoshaphat Catalog.ahab Catalog.israel = 4)
    (years : age Catalog.jehoshaphat = 35 ∧ span Catalog.jehoshaphat Catalog.judah Catalog.jerusalem = 25) :
    ∃ p, father p = Catalog.asa ∧ father (mother p) = Catalog.shilhi ∧ date p Catalog.ahab Catalog.israel = 4 ∧ age p + span p Catalog.judah Catalog.jerusalem = 60 := by
  exact ⟨_,line.1,by rw [line.2.1,line.2.2],whenAt,by omega⟩

/-! 1Ki.22.47 1Ki.22.48 1Ki.22.49 1Ki.22.50 1Ki.22.51 | jehoshaphat asa ahaziah-h0274g ahab edom ophir tarshish ezion-geber david jehoram | Did the ships reach Ophir?
Josaphat’s ships are wrecked at Asiongaber before they can bring gold from Ophir. Hebrew calls them ships of Tharsis. The destination and that designation have different functions. Josaphat declines the offer of Ochozias son of Achab. -/
theorem broken (father nextKing : Talmud.Person → Talmud.Person)
    (buried : Talmud.Person → Talmud.Person)
    (appointed : Catalog.Entry → Prop)
    (destination kind wreck : Talmud.Person → Catalog.Entry)
    (arrived : Talmud.Person → Catalog.Entry → Prop)
    (accepts : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.jehoshaphat = Catalog.asa ∧ father Catalog.«ahaziah-h0274g» = Catalog.ahab)
    (region : ¬ appointed Catalog.edom)
    (plan : destination Catalog.jehoshaphat = Catalog.ophir ∧ kind Catalog.jehoshaphat = Catalog.tarshish)
    (loss : wreck Catalog.jehoshaphat = Catalog.«ezion-geber» ∧ ¬ arrived Catalog.jehoshaphat Catalog.ophir)
    (declined : ¬ accepts Catalog.jehoshaphat Catalog.«ahaziah-h0274g»)
    (endLife : buried Catalog.jehoshaphat = Catalog.david ∧ nextKing Catalog.jehoshaphat = Catalog.jehoram) :
    father Catalog.jehoshaphat = Catalog.asa ∧ ¬ appointed Catalog.edom ∧ destination Catalog.jehoshaphat ≠ kind Catalog.jehoshaphat ∧ wreck Catalog.jehoshaphat ≠ destination Catalog.jehoshaphat ∧ ¬ arrived Catalog.jehoshaphat (destination Catalog.jehoshaphat) ∧ (∃ p, father p = Catalog.ahab ∧ ¬ accepts Catalog.jehoshaphat p) ∧ buried Catalog.jehoshaphat = Catalog.david ∧ nextKing Catalog.jehoshaphat = Catalog.jehoram := by
  rw [plan.1,plan.2,loss.1]
  exact ⟨line.1,region,by decide,by decide,loss.2,⟨_,line.2,declined⟩,endLife⟩

/-! 1Ki.22.52 1Ki.22.53 1Ki.22.54 | ahaziah-h0274g ahab jeroboam nebat jehoshaphat judah israel samaria baal | How did Ochozias reign?
Ochozias son of Achab begins in the seventeenth year of Josaphat of Juda and reigns two years over Israel in Samaria. He follows Jeroboam son of Nabat and serves Baal. -/
theorem ochozias (father : Talmud.Person → Talmud.Person)
    (date : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (follows : Talmud.Person → Talmud.Person → Prop)
    (serves : Talmud.Person → Catalog.Entry → Prop)
    (line : father Catalog.«ahaziah-h0274g» = Catalog.ahab ∧ father Catalog.jeroboam = Catalog.nebat)
    (start : date Catalog.«ahaziah-h0274g» Catalog.jehoshaphat Catalog.judah = 17)
    (count : years Catalog.«ahaziah-h0274g» Catalog.israel Catalog.samaria = 2)
    (ways : follows Catalog.«ahaziah-h0274g» Catalog.jeroboam ∧ serves Catalog.«ahaziah-h0274g» Catalog.baal) :
    ∃ p, father p = Catalog.ahab ∧ date p Catalog.jehoshaphat Catalog.judah = 17 ∧ years p Catalog.israel Catalog.samaria = 2 ∧ serves p Catalog.baal ∧ ∃ q, father q = Catalog.nebat ∧ follows p q := by
  exact ⟨_,line.1,start,count,ways.2,_,line.2,ways.1⟩

end Bible.OneKingsAhab
