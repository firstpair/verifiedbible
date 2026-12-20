import Bible.Catalog

namespace Bible.TwoKingsElisha

-- The three captains of fifty sent to Elias, and whether fire fell on them (1:9–14).
def captains : List (Nat × Bool) := [(1, true), (2, true), (3, false)]

-- The stations of Elias’ last journey (2:1–6).
def stations : List String := ["Galgal", "Bethel", "Jericho", "the Jordan"]

/-! 1Ki.22.53 2Ki.1.1 2Ki.1.2 2Ki.1.3 2Ki.1.4 | moab israel ahab ahaziah-h0274g samaria baal-zebub ekron elijah tishbe | Why must Ochozias die?
After Achab’s death Moab revolts against Israel. Ochozias falls in Samaria and sends to consult Beelzebub at Accaron. Elias the Thesbite intercepts the messengers and announces that the king will die. -/
theorem noGodInIsrael (rebels : Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (town origin : Talmud.Person → Catalog.Entry)
    (asks warns : Talmud.Person → Talmud.Person → Prop)
    (willRise : Talmud.Person → Prop)
    (loss : rebels Catalog.moab Catalog.israel Catalog.ahab)
    (fall : town Catalog.«ahaziah-h0274g» = Catalog.samaria)
    (mission : asks Catalog.«ahaziah-h0274g» Catalog.«baal-zebub» ∧ town Catalog.«baal-zebub» = Catalog.ekron)
    (prophet : origin Catalog.elijah = Catalog.tishbe ∧ warns Catalog.elijah Catalog.«ahaziah-h0274g»)
    (word : ∀ p, warns Catalog.elijah p → ¬ willRise p) :
    rebels Catalog.moab Catalog.israel Catalog.ahab ∧ origin Catalog.elijah = Catalog.tishbe ∧ (∃ p, asks p Catalog.«baal-zebub» ∧ town p ≠ town Catalog.«baal-zebub» ∧ ¬ willRise p) := by
  rw [mission.2]
  exact ⟨loss,prophet.1,⟨_,mission.1,by rw [fall]; decide,word _ prophet.2⟩⟩

/-! 2Ki.1.5 2Ki.1.6 2Ki.1.7 2Ki.1.8 | ahaziah-h0274g elijah tishbe israel baal-zebub ekron | How was Elias known?
Ochozias identifies Elias the Thesbite from the description of a hairy man with a leather girdle. Their report concerns the embassy sent from Israel to Beelzebub at Accaron. -/
theorem hairy (identifies : Talmud.Person → List String → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (consult : Talmud.Person → Talmud.Person → Catalog.Entry)
    (description : identifies Catalog.«ahaziah-h0274g» ["hairy","leather girdle"] = Catalog.elijah)
    (prophet : origin Catalog.elijah = Catalog.tishbe)
    (errand : consult Catalog.israel Catalog.«baal-zebub» = Catalog.ekron) :
    origin (identifies Catalog.«ahaziah-h0274g» ["hairy","leather girdle"]) ≠ consult Catalog.israel Catalog.«baal-zebub» := by
  rw [description,prophet,errand]
  decide

/-! 2Ki.1.9 2Ki.1.10 2Ki.1.11 2Ki.1.12 2Ki.1.13 2Ki.1.14 | elijah | Which captains did the fire consume?
The third captain kneels before Elias and asks for his life and those of his fifty. Fire consumed the first two companies. Including each captain gives 102 people in those two groups and 51 in the last. -/
theorem thirdSpared (pleads : Nat → Talmud.Person → Prop)
    (third : pleads 3 Catalog.elijah) :
    pleads 3 Catalog.elijah ∧ (captains.filter (·.2)).length * 51 = 102 ∧ (captains.filter (fun p => !p.2)).map (·.1) = [3] := by
  exact ⟨third,by decide,by decide⟩

/-! 2Ki.1.15 2Ki.1.16 2Ki.1.17 2Ki.1.18 | elijah ahaziah-h0274g baal-zebub ekron israel joram judah jehoram jehoshaphat | Who reigned after Ochozias?
Elias repeats the sentence about consulting Beelzebub of Accaron. Ochozias leaves no son. His brother Joram succeeds him in Israel. The other Joram, son of Josaphat, supplies the regnal date in Juda. -/
theorem noSon (warns : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (king father : Talmud.Person → Talmud.Person)
    (brother : Talmud.Person → Talmud.Person)
    (sons : Talmud.Person → Nat)
    (year : Talmud.Person → Nat)
    (message : warns Catalog.elijah Catalog.«ahaziah-h0274g» Catalog.«baal-zebub» Catalog.ekron)
    (death : sons Catalog.«ahaziah-h0274g» = 0)
    (succession : king Catalog.israel = Catalog.joram ∧ brother Catalog.«ahaziah-h0274g» = Catalog.joram)
    (other : king Catalog.judah = Catalog.jehoram ∧ father Catalog.jehoram = Catalog.jehoshaphat ∧ year Catalog.jehoram = 2) :
    warns Catalog.elijah Catalog.«ahaziah-h0274g» Catalog.«baal-zebub» Catalog.ekron ∧ sons Catalog.«ahaziah-h0274g» = 0 ∧ brother Catalog.«ahaziah-h0274g» = king Catalog.israel ∧ king Catalog.israel ≠ king Catalog.judah ∧ father (king Catalog.judah) = Catalog.jehoshaphat ∧ year (king Catalog.judah) = 2 := by
  rw [succession.1,other.1]
  exact ⟨message,death,succession.2,by decide,other.2⟩

/-! 2Ki.2.1 2Ki.2.2 2Ki.2.3 2Ki.2.4 2Ki.2.5 2Ki.2.6 | elijah elisha gilgal-h1537h bethel jericho jordan | Did Eliseus stay behind?
Eliseus refuses to leave Elias three times. The route has four stations and three legs, beginning at Galgal and ending at the Jordan. -/
theorem notLeave (walk : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (way : walk Catalog.elijah Catalog.elisha = [Catalog.«gilgal-h1537h»,Catalog.bethel,Catalog.jericho,Catalog.jordan]) :
    (walk Catalog.elijah Catalog.elisha).length = stations.length ∧ (walk Catalog.elijah Catalog.elisha).tail.length = 3 ∧ (walk Catalog.elijah Catalog.elisha).getLast? = some Catalog.jordan ∧ (walk Catalog.elijah Catalog.elisha).Nodup := by
  rw [way]
  decide

/-! 2Ki.2.7 2Ki.2.8 2Ki.2.9 2Ki.2.10 | elijah elisha jordan | What did Eliseus ask?
After the crossing Eliseus asks Elias for a double share. Elias makes the grant depend on seeing the departure. Under the two clauses of his answer the condition is both necessary and sufficient. -/
theorem doublePortion (cross : Talmud.Person → Talmud.Person → Catalog.Entry)
    (sees gets : Talmud.Person → Talmud.Person → Prop)
    (way : cross Catalog.elijah Catalog.elisha = Catalog.jordan)
    (yes : sees Catalog.elisha Catalog.elijah → gets Catalog.elisha Catalog.elijah)
    (no : ¬ sees Catalog.elisha Catalog.elijah → ¬ gets Catalog.elisha Catalog.elijah) :
    cross Catalog.elijah Catalog.elisha = Catalog.jordan ∧ (gets Catalog.elisha Catalog.elijah ↔ sees Catalog.elisha Catalog.elijah) := by
  grind

/-! 2Ki.2.11 2Ki.2.12 2Ki.2.13 2Ki.2.14 2Ki.2.15 | elisha elijah israel jordan jericho | What did Eliseus see?
Eliseus cries out about the chariot of Israel. At the Jordan he uses the mantle of Elias. Douay, Latin and Italian explicitly report an initial failure to divide. Hebrew and Russian leave that result unstated. All report the division and crossing after the repeated blow. The witnesses at Jericho recognize the spirit of Elias. -/
theorem mantle (mantle cry : Talmud.Person → Talmud.Person)
    (river witnesses : Talmud.Person → Catalog.Entry)
    (first : Bool → Option Bool)
    (second : Bool → Bool)
    (cloak : mantle Catalog.elisha = Catalog.elijah)
    (word : cry Catalog.elisha = Catalog.israel)
    (whereAt : river Catalog.elisha = Catalog.jordan ∧ witnesses Catalog.elisha = Catalog.jericho)
    (west : first false = some false)
    (east : first true = none)
    (last : ∀ b, second b = true) :
    mantle Catalog.elisha ≠ cry Catalog.elisha ∧ river Catalog.elisha ≠ witnesses Catalog.elisha ∧ first false ≠ first true ∧ first true ≠ some false ∧ second false = second true := by
  rw [cloak,word,whereAt.1,whereAt.2,west,east,last,last]
  decide

/-! 2Ki.2.15 2Ki.2.16 2Ki.2.17 2Ki.2.18 | jericho elijah | How long did the fifty search?
Fifty men search for three days and return to Jericho without finding Elias. The search refutes the claim that someone in this party found him, without establishing where he was. -/
theorem notFound (returned : Catalog.Entry)
    (days count : Nat)
    (found : Nat → Talmud.Person → Prop)
    (back : returned = Catalog.jericho)
    (party : days = 3 ∧ count = 50)
    (unsuccessful : ∀ i < count, ¬ found i Catalog.elijah) :
    returned = Catalog.jericho ∧ days = 3 ∧ ¬ ∃ i < 50, found i Catalog.elijah := by
  rw [party.2] at unsuccessful
  exact ⟨back,party.1,fun ⟨i,h,f⟩ => unsuccessful i h f⟩

/-! 2Ki.2.18 2Ki.2.19 2Ki.2.20 2Ki.2.21 2Ki.2.22 | elisha jericho | How were the waters of Jericho healed?
At Jericho Eliseus puts salt from a new vessel into the source. The townsmen describe the waters as bad beforehand. The closing line describes them as healed afterward. -/
theorem healed (spring : Talmud.Person → Catalog.Entry)
    (bad : Catalog.Entry → Bool → Prop)
    (whereAt : spring Catalog.elisha = Catalog.jericho)
    (before : bad Catalog.jericho false)
    (after : ¬ bad Catalog.jericho true) :
    bad (spring Catalog.elisha) false ∧ ¬ bad (spring Catalog.elisha) true := by
  rw [whereAt]
  exact ⟨before,after⟩

/-! 2Ki.2.23 2Ki.2.24 2Ki.2.25 | bethel carmel-mount samaria | How many boys were torn?
The attack occurs on the way to Bethel. The narrative gives two bears and forty-two victims without distributing the victims between the bears. The later route goes by Carmel to Samaria. -/
theorem fortyTwo (way : List Catalog.Entry)
    (route : way = [Catalog.bethel,Catalog.«carmel-mount»,Catalog.samaria])
    (a b : Nat)
    (count : a + b = 42) :
    way.Nodup ∧ (21 ≤ a ∨ 21 ≤ b) ∧ (a = b → a = 21) := by
  rw [route]
  exact ⟨by decide,by omega,by omega⟩

/-! 2Ki.3.1 2Ki.3.2 2Ki.3.3 | israel joram ahab samaria judah jehoshaphat jeroboam nebat baal | Was Joram like his father?
Joram son of Achab rules Israel from Samaria in the eighteenth year of Josaphat of Juda. He removes the image of Baal but continues in the way of Jeroboam son of Nabat. These two judgments can hold together. -/
theorem notLikeAhab (king father : Talmud.Person → Talmud.Person)
    (seat : Talmud.Person → Catalog.Entry)
    (removed : Talmud.Person → Catalog.Entry → Prop)
    (walks : Talmud.Person → Talmud.Person → Prop)
    (north : king Catalog.israel = Catalog.joram ∧ father Catalog.joram = Catalog.ahab ∧ seat Catalog.joram = Catalog.samaria)
    (south : king Catalog.judah = Catalog.jehoshaphat)
    (line : father Catalog.jeroboam = Catalog.nebat)
    (acted : removed Catalog.joram Catalog.baal ∧ walks Catalog.joram Catalog.jeroboam) :
    king Catalog.israel ≠ king Catalog.judah ∧ father (king Catalog.israel) = Catalog.ahab ∧ seat (king Catalog.israel) = Catalog.samaria ∧ (∃ p, father p = Catalog.nebat ∧ removed (king Catalog.israel) Catalog.baal ∧ walks (king Catalog.israel) p) := by
  rw [north.1,south]
  exact ⟨by decide,north.2.1,north.2.2,⟨_,line,acted⟩⟩

/-! 2Ki.3.4 2Ki.3.5 2Ki.3.6 2Ki.3.7 2Ki.3.8 | moab mesha-h4338 israel ahab joram samaria judah jehoshaphat edom | What tribute did Mesa pay?
Mesa of Moab sends equal counts of lambs and rams to Israel. He revolts after the death of Achab. Joram sets out from Samaria, and Josaphat of Juda joins the route by Edom. -/
theorem tribute (king : Catalog.Entry → Talmud.Person)
    (tribute : Talmud.Person → Talmud.Person → Nat × Nat)
    (after : Talmud.Person → Talmud.Person → Prop)
    (departs : Talmud.Person → Catalog.Entry)
    (ally : Talmud.Person → Talmud.Person)
    (way : Talmud.Person → Talmud.Person → Catalog.Entry)
    (moab : king Catalog.moab = Catalog.«mesha-h4338»)
    (flock : tribute Catalog.«mesha-h4338» Catalog.israel = (100000,100000))
    (revolt : after Catalog.«mesha-h4338» Catalog.ahab)
    (court : departs Catalog.joram = Catalog.samaria ∧ ally Catalog.judah = Catalog.jehoshaphat)
    (road : way Catalog.joram Catalog.jehoshaphat = Catalog.edom) :
    let stock := tribute (king Catalog.moab) Catalog.israel
  stock.1 = stock.2 ∧ stock.1 + stock.2 = 200000 ∧ after (king Catalog.moab) Catalog.ahab ∧ departs Catalog.joram ≠ way Catalog.joram (ally Catalog.judah) := by
  rw [moab,flock,court.1,court.2,road]
  exact ⟨rfl,rfl,revolt,by decide⟩

/-! 2Ki.3.9 2Ki.3.10 2Ki.3.11 2Ki.3.12 2Ki.3.13 2Ki.3.14 | israel judah edom moab jehoshaphat elisha shaphat elijah | Why would Eliseus answer?
The three kings run short of water on their march against Moab. Eliseus son of Saphat, once in the service of Elias, says he would have disregarded the king of Israel without regard for Josaphat of Juda. Regard is a necessary condition in that statement. -/
theorem forJosaphat (king father served : Talmud.Person → Talmud.Person)
    (march : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry)
    (regards answers : Talmud.Person → Talmud.Person → Prop)
    (road : march Catalog.israel Catalog.judah Catalog.edom = Catalog.moab)
    (south : king Catalog.judah = Catalog.jehoshaphat)
    (prophet : father Catalog.elisha = Catalog.shaphat ∧ served Catalog.elisha = Catalog.elijah)
    (condition : ¬ regards Catalog.elisha Catalog.jehoshaphat → ¬ answers Catalog.elisha Catalog.israel) :
    march Catalog.israel Catalog.judah Catalog.edom = Catalog.moab ∧ (∃ p, father p = Catalog.shaphat ∧ served p = Catalog.elijah ∧ (answers p Catalog.israel → regards p (king Catalog.judah))) := by
  rw [south]
  exact ⟨road,Catalog.elisha,prophet.1,prophet.2,by grind⟩

/-! 2Ki.3.15 2Ki.3.16 2Ki.3.17 2Ki.3.18 2Ki.3.19 2Ki.3.20 | edom elisha moab | How did the water come?
Eliseus distinguishes seeing wind or rain from receiving water. In the morning water arrives by way of Edom. The promise of victory over Moab is a second part of the message. -/
theorem noRain (wind rain full : Prop)
    (fromLand : Catalog.Entry)
    (announces : Talmud.Person → Catalog.Entry → Prop)
    (sky : ¬ wind ∧ ¬ rain)
    (channel : full ∧ fromLand = Catalog.edom)
    (word : announces Catalog.elisha Catalog.moab) :
    announces Catalog.elisha Catalog.moab ∧ fromLand = Catalog.edom ∧ ¬ (full → wind ∨ rain) := by
  grind

/-! 2Ki.3.21 2Ki.3.22 2Ki.3.23 2Ki.3.24 2Ki.3.25 2Ki.3.26 2Ki.3.27 | moab israel kir edom | Why did the Moabites think the kings had fought?
Moab sees red water in the sunlight and mistakes it for blood. Israel rises against the approaching force. At the end of the campaign the king takes seven hundred swordsmen in an unsuccessful attempt to break through toward Edom. The Hebrew index names Kir. -/
theorem redWater (seesRed isBlood : Catalog.Entry → Prop)
    (resists : Talmud.Person → Catalog.Entry → Prop)
    (sortie : Catalog.Entry → Catalog.Entry → Nat)
    (breaksThrough : Catalog.Entry → Catalog.Entry → Prop)
    (lastTown : Catalog.Entry → Catalog.Entry)
    (morning : seesRed Catalog.moab ∧ ¬ isBlood Catalog.moab)
    (fight : resists Catalog.israel Catalog.moab)
    (city : lastTown Catalog.moab = Catalog.kir)
    (men : sortie Catalog.moab Catalog.edom = 700 ∧ ¬ breaksThrough Catalog.moab Catalog.edom) :
    ¬ (∀ p, seesRed p → isBlood p) ∧ resists Catalog.israel Catalog.moab ∧ lastTown Catalog.moab = Catalog.kir ∧ ¬ (∀ p, 0 < sortie p Catalog.edom → breaksThrough p Catalog.edom) := by
  exact ⟨fun h => morning.2 (h _ morning.1),fight,city,fun h => men.2 (h Catalog.moab (by omega))⟩

/-! 2Ki.4.1 2Ki.4.2 2Ki.4.3 2Ki.4.4 2Ki.4.5 2Ki.4.6 2Ki.4.7 | elisha widow-prophet | How much oil was there?
Eliseus tells the widow to borrow empty vessels, sell the oil, settle the debt and live on the remainder. The vessels are all full when the oil stops. Given proceeds sufficient for the debt, the debt and the remainder recover the sale amount. -/
theorem vesselsFilled (advises : Talmud.Person → Talmud.Person → Prop)
    (borrowed filled sale debt : Talmud.Person → Nat)
    (word : advises Catalog.elisha Catalog.«widow-prophet»)
    (full : filled Catalog.«widow-prophet» = borrowed Catalog.«widow-prophet»)
    (enough : debt Catalog.«widow-prophet» ≤ sale Catalog.«widow-prophet») :
    ∃ p, advises Catalog.elisha p ∧ borrowed p - filled p = 0 ∧ debt p + (sale p - debt p) = sale p := by
  exact ⟨_,word,by omega,by omega⟩

/-! 2Ki.4.8 2Ki.4.9 2Ki.4.10 2Ki.4.11 2Ki.4.12 2Ki.4.13 2Ki.4.14 2Ki.4.15 2Ki.4.16 2Ki.4.17 | woman-shunem shunem shunammites elisha gehazi | What did the great woman of Sunam receive?
The woman of Sunam prepares a room for Eliseus. Giezi points out that she has no son. The later birth answers that lack. The four furnishings belong to the room prepared before that conversation. -/
theorem chamber (home : Talmud.Person → Catalog.Entry)
    (people : Talmud.Person → Catalog.Entry)
    (room : Talmud.Person → Talmud.Person → List String)
    (observes : Talmud.Person → Talmud.Person → Prop)
    (sons : Talmud.Person → Bool → Nat)
    (place : home Catalog.«woman-shunem» = Catalog.shunem ∧ people Catalog.«woman-shunem» = Catalog.shunammites)
    (gift : room Catalog.«woman-shunem» Catalog.elisha = ["bed","table","stool","candlestick"])
    (word : observes Catalog.gehazi Catalog.«woman-shunem»)
    (change : sons Catalog.«woman-shunem» false = 0 ∧ sons Catalog.«woman-shunem» true = 1) :
    ∃ w, home w = Catalog.shunem ∧ people w = Catalog.shunammites ∧ (room w Catalog.elisha).length = 4 ∧ observes Catalog.gehazi w ∧ sons w false < sons w true := by
  exact ⟨_,place.1,place.2,by rw [gift]; rfl,word,by omega⟩

/-! 2Ki.4.18 2Ki.4.19 2Ki.4.20 2Ki.4.21 2Ki.4.22 2Ki.4.23 2Ki.4.24 | woman-shunem | What did the child say?
The child complains of his head. He is carried to his mother and dies at noon. She puts him on the bed in the prophet’s room before setting out. -/
theorem noon (brought died laid left : Talmud.Person → Nat)
    (noon : Nat)
    (time : died Catalog.«woman-shunem» = noon)
    (first : brought Catalog.«woman-shunem» ≤ died Catalog.«woman-shunem»)
    (thenAt : died Catalog.«woman-shunem» ≤ laid Catalog.«woman-shunem»)
    (before : laid Catalog.«woman-shunem» < left Catalog.«woman-shunem») :
    brought Catalog.«woman-shunem» ≤ noon ∧ noon < left Catalog.«woman-shunem» := by
  grind

/-! 2Ki.4.25 2Ki.4.26 2Ki.4.27 2Ki.4.28 2Ki.4.29 2Ki.4.30 2Ki.4.31 | woman-shunem shunammites carmel-mount gehazi | Did the staff wake the child?
The woman of Sunam reaches Carmel. Giezi goes on ahead with the staff but reports that the child has not awakened. Using the staff alone is therefore insufficient in this case. -/
theorem staff (people goesTo : Talmud.Person → Catalog.Entry)
    (staff wakes : Talmud.Person → Talmud.Person → Prop)
    (mother : people Catalog.«woman-shunem» = Catalog.shunammites ∧ goesTo Catalog.«woman-shunem» = Catalog.«carmel-mount»)
    (sent : staff Catalog.gehazi Catalog.«woman-shunem»)
    (silence : ¬ wakes Catalog.gehazi Catalog.«woman-shunem») :
    (∃ w, people w = Catalog.shunammites ∧ goesTo w = Catalog.«carmel-mount») ∧ ¬ ∀ p w, staff p w → wakes p w := by
  exact ⟨⟨_,mother⟩,fun all => silence (all _ _ sent)⟩

/-! 2Ki.4.32 2Ki.4.33 2Ki.4.34 2Ki.4.35 2Ki.4.36 2Ki.4.37 | elisha gehazi woman-shunem shunammites | How did the child revive?
After Eliseus prays, the child warms, makes seven movements and opens his eyes. Eliseus calls Giezi, who summons the Sunamitess. The mother takes up her son. -/
theorem sevenTimes (calls : Talmud.Person → Talmud.Person)
    (people : Talmud.Person → Catalog.Entry)
    (count : Talmud.Person → Nat)
    (eyesOpen : Talmud.Person → Prop)
    (first : calls Catalog.elisha = Catalog.gehazi)
    (second : calls Catalog.gehazi = Catalog.«woman-shunem»)
    (mother : people Catalog.«woman-shunem» = Catalog.shunammites)
    (child : count Catalog.«woman-shunem» = 7 ∧ eyesOpen Catalog.«woman-shunem») :
    let w := calls (calls Catalog.elisha)
  people w = Catalog.shunammites ∧ count w = 7 ∧ eyesOpen w := by
  rw [first,second]
  exact ⟨mother,child⟩

/-! 2Ki.4.38 2Ki.4.39 2Ki.4.40 2Ki.4.41 | elisha gilgal-h1537h | What healed the pottage?
At Galgal wild gourds make the pottage inedible. Eliseus orders meal added. The account describes danger before that intervention and none afterward. -/
theorem deathInPot (whereAt : Talmud.Person → Catalog.Entry)
    (harmful : Catalog.Entry → Bool → Prop)
    (town : whereAt Catalog.elisha = Catalog.«gilgal-h1537h»)
    (before : harmful Catalog.«gilgal-h1537h» false)
    (after : ¬ harmful Catalog.«gilgal-h1537h» true) :
    ∃ p, p = whereAt Catalog.elisha ∧ harmful p false ∧ ¬ harmful p true := by
  exact ⟨_,town.symm,before,after⟩

/-! 2Ki.4.42 2Ki.4.43 2Ki.4.44 | baal-shalishah | How many were fed?
A man from Baalsalisa brings twenty barley loaves among his firstfruits. There are five diners per loaf by the two counts. Food remains, so the ratio does not state a ration actually eaten. -/
theorem twentyLoaves (loaves : Catalog.Entry → Nat)
    (diners remaining : Nat)
    (gift : loaves Catalog.«baal-shalishah» = 20)
    (people : diners = 100)
    (more : 0 < remaining) :
    diners = 5 * loaves Catalog.«baal-shalishah» ∧ diners > loaves Catalog.«baal-shalishah» ∧ remaining ≠ 0 := by
  omega

/-! 2Ki.5.1 2Ki.5.2 2Ki.5.3 2Ki.5.4 2Ki.5.5 2Ki.5.6 2Ki.5.7 2Ki.5.8 | samaria elisha syria naaman israel | Why did the king of Israel rend his garments?
The young captive speaks of a prophet in Samaria. The king of Syria sends Naaman with a letter to the king of Israel. The recipient cannot himself cure Naaman. Addressing the king and seeking help from the prophet are distinct steps. -/
theorem amIGod (prophetIn : Catalog.Entry → Talmud.Person)
    (commander : Catalog.Entry → Talmud.Person)
    (writes : Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (heals : Talmud.Person → Talmud.Person → Prop)
    (advice : prophetIn Catalog.samaria = Catalog.elisha)
    (army : commander Catalog.syria = Catalog.naaman)
    (letter : writes Catalog.syria Catalog.israel Catalog.naaman)
    (protest : ¬ heals Catalog.israel Catalog.naaman) :
    prophetIn Catalog.samaria ≠ Catalog.israel ∧ writes Catalog.syria Catalog.israel (commander Catalog.syria) ∧ ¬ (∀ p, writes Catalog.syria Catalog.israel p → heals Catalog.israel p) := by
  rw [advice,army]
  exact ⟨by decide,letter,fun h => protest (h _ letter)⟩

/-! 2Ki.5.8 2Ki.5.9 2Ki.5.10 2Ki.5.11 2Ki.5.12 2Ki.5.13 2Ki.5.14 | elisha naaman jordan damascus abana pharpar israel | How often did Naaman wash?
Eliseus sends Naaman to the Jordan. Naaman objects by naming two rivers of Damascus. The seven immersions reported in Israel are all in the prescribed river. -/
theorem sevenWashings (orders : Talmud.Person → Talmud.Person → Catalog.Entry)
    (rivers : Catalog.Entry → List Catalog.Entry)
    (washed : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (message : orders Catalog.elisha Catalog.naaman = Catalog.jordan)
    (objection : rivers Catalog.damascus = [Catalog.abana,Catalog.pharpar])
    (action : washed Catalog.naaman Catalog.israel = List.replicate 7 Catalog.jordan) :
    (washed Catalog.naaman Catalog.israel).length = 7 ∧ ∀ stream ∈ washed Catalog.naaman Catalog.israel, stream = orders Catalog.elisha Catalog.naaman ∧ stream ∉ rivers Catalog.damascus := by
  rw [action,message,objection]
  decide

/-! 2Ki.5.15 2Ki.5.16 2Ki.5.17 2Ki.5.18 2Ki.5.19 | naaman israel elisha rimmon-h7417a | What did Naaman carry home?
After Eliseus declines the gift, Naaman asks to take two mule loads of earth from Israel. His request about the house of Remmon is a separate matter. The text gives a requested quantity rather than a shipping receipt. -/
theorem earth (asked : Talmud.Person → Talmud.Person → Nat)
    (accepts : Talmud.Person → Talmud.Person → Prop)
    (mentions : Talmud.Person → Catalog.Entry → Prop)
    (soil : asked Catalog.naaman Catalog.israel = 2)
    (gift : ¬ accepts Catalog.elisha Catalog.naaman)
    (house : mentions Catalog.naaman Catalog.«rimmon-h7417a») :
    ∃ p, 1 < asked p Catalog.israel ∧ ¬ accepts Catalog.elisha p ∧ mentions p Catalog.«rimmon-h7417a» := by
  exact ⟨Catalog.naaman,by omega,gift,house⟩

/-! 2Ki.5.20 2Ki.5.21 2Ki.5.22 2Ki.5.23 2Ki.5.24 2Ki.5.25 2Ki.5.26 2Ki.5.27 | gehazi elisha naaman syria ephraim ephraim-mount | What did Giezi take?
Giezi, the servant of Eliseus, claims that two visitors have arrived from Mount Ephraim. He asks Naaman the Syrian for one talent and two changes of clothing. The silver doubles. The number of changes stays the same. -/
theorem gehazi (serves : Talmud.Person → Talmud.Person)
    (country mount : Talmud.Person → Catalog.Entry)
    (claims : Talmud.Person → Catalog.Entry)
    (asks gets : Talmud.Person → Talmud.Person → Nat × Nat)
    (service : serves Catalog.gehazi = Catalog.elisha)
    (origin : country Catalog.naaman = Catalog.syria)
    (place : mount Catalog.ephraim = Catalog.«ephraim-mount» ∧ claims Catalog.gehazi = Catalog.«ephraim-mount»)
    (request : asks Catalog.gehazi Catalog.naaman = (1,2))
    (gift : gets Catalog.gehazi Catalog.naaman = (2,2)) :
    serves Catalog.gehazi = Catalog.elisha ∧ country Catalog.naaman = Catalog.syria ∧ claims Catalog.gehazi = mount Catalog.ephraim ∧ (gets Catalog.gehazi Catalog.naaman).1 = 2 * (asks Catalog.gehazi Catalog.naaman).1 ∧ (gets Catalog.gehazi Catalog.naaman).2 = (asks Catalog.gehazi Catalog.naaman).2 := by
  rw [place.1,place.2,request,gift]
  exact ⟨service,origin,rfl,rfl,rfl⟩

/-! 2Ki.6.1 2Ki.6.2 2Ki.6.3 2Ki.6.4 2Ki.6.5 2Ki.6.6 2Ki.6.7 | elisha jordan | How did the axe head swim?
The borrowed iron falls into the water at the Jordan. Eliseus asks where it fell and casts wood there. The account describes the iron floating afterward. Sinking and floating refer to successive stages. -/
theorem swam (goesTo : Talmud.Person → Catalog.Entry)
    (fallen thrown : Catalog.Entry)
    (floats : Bool → Prop)
    (river : goesTo Catalog.elisha = Catalog.jordan)
    (place : fallen = Catalog.jordan ∧ thrown = fallen)
    (change : ¬ floats false ∧ floats true) :
    thrown = goesTo Catalog.elisha ∧ ¬ (floats true → floats false) := by
  grind

/-! 2Ki.6.8 2Ki.6.9 2Ki.6.10 2Ki.6.11 2Ki.6.12 2Ki.6.13 2Ki.6.14 | elisha israel syria dothan | Who told the king of Israel the Syrians’ counsel?
An officer of Syria says Eliseus tells the king of Israel what is said in the private chamber. The search party is sent to Dothan. The informant need not be one of the Syrian officers. -/
theorem privyChamber (reports : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (station : Talmud.Person → Catalog.Entry)
    (warns : reports Catalog.elisha Catalog.israel Catalog.syria)
    (whereAt : station Catalog.elisha = Catalog.dothan) :
    ∃ p, reports p Catalog.israel Catalog.syria ∧ station p = Catalog.dothan := by
  exact ⟨_,warns,whereAt⟩

/-! 2Ki.6.15 2Ki.6.16 2Ki.6.17 | elisha | Were there more with them?
Eliseus says those with them outnumber their opponents. The opening of the servant’s eyes concerns what he can see, without supplying an exact count. -/
theorem moreWithUs (friends enemies : Talmud.Person → Nat)
    (promise : enemies Catalog.elisha < friends Catalog.elisha) :
    ∃ extra : Nat, 0 < extra ∧ friends Catalog.elisha = enemies Catalog.elisha + extra := by
  exact ⟨friends Catalog.elisha - enemies Catalog.elisha,by omega,by omega⟩

/-! 2Ki.6.18 2Ki.6.19 2Ki.6.20 2Ki.6.21 2Ki.6.22 2Ki.6.23 | elisha syria samaria israel | What was done with the blinded army?
Eliseus leads the Syrians to Samaria. He tells the king of Israel to feed them and let them go. The banquet and release give an instance of capture without execution. -/
theorem fed (leads : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (feeds frees kills : Talmud.Person → Catalog.Entry → Prop)
    (city : leads Catalog.elisha Catalog.syria = Catalog.samaria)
    (order : ¬ kills Catalog.israel Catalog.syria)
    (feast : feeds Catalog.israel Catalog.syria ∧ frees Catalog.israel Catalog.syria) :
    ∃ people, leads Catalog.elisha people = Catalog.samaria ∧ feeds Catalog.israel people ∧ frees Catalog.israel people ∧ ¬ kills Catalog.israel people := by
  exact ⟨_,city,feast.1,feast.2,order⟩

/-! 2Ki.6.24 2Ki.6.25 2Ki.6.26 2Ki.6.27 2Ki.6.28 2Ki.6.29 | syria ben-hadad-h1130h israel samaria | How dear was an ass’s head?
Benadad of Syria besieges Samaria. The prices given are eighty pieces of silver for an ass’s head and five for a quarter of a cabe of pigeon’s dung. Sixteen compares the two prices as quoted. -/
theorem famine (king : Catalog.Entry → Talmud.Person)
    (attacks : Talmud.Person → Talmud.Person → Catalog.Entry)
    (cost : Catalog.Entry → Nat × Nat)
    (syrian : king Catalog.syria = Catalog.«ben-hadad-h1130h»)
    (siege : attacks Catalog.«ben-hadad-h1130h» Catalog.israel = Catalog.samaria)
    (prices : cost Catalog.samaria = (80,5)) :
    let p := cost (attacks (king Catalog.syria) Catalog.israel)
  p.1 = 16 * p.2 ∧ 0 < p.2 := by
  rw [syrian,siege,prices]
  decide

/-! 2Ki.6.30 2Ki.6.31 2Ki.6.32 2Ki.6.33 | elisha shaphat | What did the king swear?
The king threatens to take the head of Eliseus son of Saphat that day. A messenger arrives at the house, where the prophet has told the elders to hold the door. A threat alone does not establish its execution. -/
theorem swore (father : Talmud.Person → Talmud.Person)
    (threatened warned : Talmud.Person → Prop)
    (line : father Catalog.elisha = Catalog.shaphat)
    (oath : threatened Catalog.elisha)
    (door : warned Catalog.elisha) :
    ∃ p, father p = Catalog.shaphat ∧ threatened p ∧ warned p := by
  exact ⟨_,line,oath,door⟩

end Bible.TwoKingsElisha
