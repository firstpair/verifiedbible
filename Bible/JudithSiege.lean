import Bible.Catalog

namespace Bible.JudithSiege

-- Holofernes’ army (7:2).
def footmen : Nat := 120000
def horsemen : Nat := 22000

/-! Jdt.1.1 Jdt.1.2 Jdt.1.3 Jdt.1.4 | media arphaxad-judith ecbatana | By how much does a gate at Ecbatana rise above the wall?
Arphaxad of Media builds Ecbatana. The height of each gate matches the towers, so the difference between gate and wall heights equals the width of the wall. All three measures are in cubits. -/
theorem walls (king : Catalog.Entry → Talmud.Person)
    (builder : Catalog.Entry → Talmud.Person)
    (medes : king Catalog.media = Catalog.«arphaxad-judith»)
    (city : builder Catalog.ecbatana = Catalog.«arphaxad-judith»)
    (breadth wall tower gate : Nat)
    (wide : breadth = 70)
    (high : wall = 30)
    (tall : tower = 100)
    (level : gate = tower) :
    builder Catalog.ecbatana = king Catalog.media ∧ gate = wall + breadth ∧ wall < gate := by
  exact ⟨city.trans medes.symm, by omega, by omega⟩

/-! Jdt.1.5 Jdt.1.6 | assyria nabuchodonosor-judith nineveh arphaxad-judith ragua elicians erioch euphrates tigris jadason | Who fought on the plain of Ragua, and which waterways locate it?
The twelfth-year victory belongs to the king of Assyria at Ninive. Erioch is named with the plain. The Tigris is the second of its three rivers. -/
theorem twelfth (king : Catalog.Entry → Talmud.Person)
    (atCity : Talmud.Person → Catalog.Entry)
    (defeated : Talmud.Person → Talmud.Person → Catalog.Entry → Nat → Prop)
    (rivers : Catalog.Entry → List Catalog.Entry)
    (plain : Talmud.Person → Catalog.Entry)
    (reign : king Catalog.assyria = Catalog.«nabuchodonosor-judith»)
    (seat : atCity Catalog.«nabuchodonosor-judith» = Catalog.nineveh)
    (victory : defeated Catalog.«nabuchodonosor-judith» Catalog.«arphaxad-judith» Catalog.ragua 12)
    (localKing : king Catalog.elicians = Catalog.erioch)
    (site : plain Catalog.erioch = Catalog.ragua)
    (riverNames : rivers Catalog.ragua = [Catalog.euphrates,Catalog.tigris,Catalog.jadason]) :
    atCity (king Catalog.assyria) = Catalog.nineveh ∧ defeated (king Catalog.assyria) Catalog.«arphaxad-judith» (plain (king Catalog.elicians)) 12 ∧
    (rivers (plain (king Catalog.elicians))).length = 3 ∧ (rivers Catalog.ragua)[1]? = some Catalog.tigris := by
  rw [reign,localKing,site,riverNames]
  exact ⟨seat,victory,rfl,rfl⟩

/-! Jdt.1.7 Jdt.1.8 Jdt.1.9 Jdt.1.10 Jdt.1.11 Jdt.1.12 | assyria nabuchodonosor-judith cilicia damascus lebanon galilee samaria jerusalem jesse-land jordan cush | How far did the common refusal extend?
The survey starts with Cilicia and Damascus and reaches past the Jordan to Jerusalem and the land of Jesse up to the border of Ethiopia. The answer applies to addressees along that whole route. -/
theorem refused (king : Catalog.Entry → Talmud.Person)
    (sent refused : Talmud.Person → Catalog.Entry → Prop)
    (reign : king Catalog.assyria = Catalog.«nabuchodonosor-judith»)
    (mission : ∀ p ∈ [Catalog.cilicia,Catalog.damascus,Catalog.lebanon,Catalog.galilee,Catalog.samaria,Catalog.jerusalem,Catalog.«jesse-land»], sent Catalog.«nabuchodonosor-judith» p)
    (beyond : Catalog.Entry → Catalog.Entry → Prop)
    (endAt : Catalog.Entry → Catalog.Entry)
    (river : beyond Catalog.jerusalem Catalog.jordan)
    (border : endAt Catalog.«jesse-land» = Catalog.cush)
    (reply : ∀ p, sent Catalog.«nabuchodonosor-judith» p → refused Catalog.«nabuchodonosor-judith» p) :
    refused (king Catalog.assyria) Catalog.cilicia ∧
    (∃ p, beyond p Catalog.jordan ∧ refused (king Catalog.assyria) p) ∧
    ∃ p, endAt p = Catalog.cush ∧ refused (king Catalog.assyria) p := by
  rw [reign]
  exact ⟨reply _ (mission _ (by decide)), ⟨Catalog.jerusalem, river, reply _ (mission _ (by decide))⟩, ⟨Catalog.«jesse-land», border, reply _ (mission _ (by decide))⟩⟩

/-! Jdt.2.1 Jdt.2.2 Jdt.2.3 Jdt.2.4 Jdt.2.5 Jdt.2.6 | assyria nabuchodonosor-judith holofernes | Is the expedition limited to the kingdoms that refused the king?
The order covers every western kingdom. Special attention to the earlier refusal leaves no exception for a western kingdom that did comply. -/
theorem allEarth (king general : Catalog.Entry → Talmud.Person)
    (west refused : Catalog.Entry → Prop)
    (orders : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (ruler : king Catalog.assyria = Catalog.«nabuchodonosor-judith»)
    (commander : general Catalog.assyria = Catalog.holofernes)
    (charge : ∀ p, west p → orders Catalog.«nabuchodonosor-judith» Catalog.holofernes p) :
    ∀ p, west p ∧ ¬ refused p → orders (king Catalog.assyria) (general Catalog.assyria) p := by
  rw [ruler,commander]
  exact fun p h => charge p h.1

/-! Jdt.2.7 Jdt.2.8 Jdt.2.9 Jdt.2.10 Jdt.2.11 | holofernes assyria | What is the first muster before the march?
The Assyrian force assembled by Holofernes includes ten men on foot per mounted archer. Their subtotal excludes the unnumbered animals and supplies. -/
theorem provisions (muster : Talmud.Person → Catalog.Entry → Nat × Nat)
    (order : muster Catalog.holofernes Catalog.assyria = (120000,12000)) :
    let force := muster Catalog.holofernes Catalog.assyria
    force.1 = 10 * force.2 ∧ force.1 + force.2 = 132000 := by
  rw [order]
  decide

/-! Jdt.2.12 Jdt.2.13 Jdt.2.14 Jdt.2.15 Jdt.2.16 Jdt.2.17 Jdt.2.18 | assyria cilicia euphrates mesopotamia mambre-torrent japheth-coast damascus | Where does the river crossing fall in the march to Damascus?
After the Assyrian border and the heights by Cilicia comes the Euphrates crossing. The account moves from the torrent of Mambre to the coast of Japheth, the seizure of the Madianites and the burning of the harvest near Damascus. -/
theorem madian (stage : Catalog.Entry → Nat)
    (captivity : Nat)
    (outward : stage Catalog.assyria < stage Catalog.cilicia)
    (cross : stage Catalog.cilicia < stage Catalog.euphrates)
    (into : stage Catalog.euphrates < stage Catalog.mesopotamia)
    (torrent : stage Catalog.mesopotamia ≤ stage Catalog.«mambre-torrent»)
    (coast : stage Catalog.«mambre-torrent» < stage Catalog.«japheth-coast»)
    (taken : stage Catalog.«japheth-coast» < captivity)
    (harvest : captivity < stage Catalog.damascus) :
    stage Catalog.assyria < stage Catalog.«mambre-torrent» ∧ stage Catalog.euphrates < captivity ∧ stage Catalog.«mambre-torrent» < stage Catalog.damascus := by
  omega

/-! Jdt.3.1 Jdt.3.2 Jdt.3.3 Jdt.3.4 Jdt.3.5 Jdt.3.6 | mesopotamia cilicia holofernes nabuchodonosor-judith | Which two rulers figure in the ambassadors’ offer?
Provincial envoys offer service to Nabuchodonosor and subjection to Holofernes. Their words encompass both generations. -/
theorem serve (sends : Catalog.Entry → Talmud.Person → Prop)
    (pledges : Catalog.Entry → Talmud.Person → Bool → Prop)
    (embassies : ∀ p ∈ [Catalog.mesopotamia,Catalog.cilicia], sends p Catalog.holofernes)
    (offer : ∀ p, sends p Catalog.holofernes → ∀ child, pledges p Catalog.«nabuchodonosor-judith» child) :
    pledges Catalog.cilicia Catalog.«nabuchodonosor-judith» true ∧ pledges Catalog.mesopotamia Catalog.«nabuchodonosor-judith» false := by
  exact ⟨offer _ (embassies _ (by decide)) _, offer _ (embassies _ (by decide)) _⟩

/-! Jdt.3.7 Jdt.3.8 Jdt.3.9 Jdt.3.10 Jdt.3.11 Jdt.3.12 |  | Does a ceremonial welcome secure the cities?
Garlands, music and dances accompany the reception. The destruction that follows gives a counterexample to the claim that every city offering a welcome is spared. -/
theorem notMitigated (City : Type)
    (welcomed spared destroyed : City → Prop)
    (city : City)
    (greeting : welcomed city)
    (ruin : destroyed city)
    (incompatible : ∀ p, destroyed p → ¬ spared p) :
    ¬ (∀ p, welcomed p → spared p) := by
  exact fun guarantee => incompatible city ruin (guarantee city greeting)

/-! Jdt.3.13 Jdt.3.14 Jdt.3.15 | nabuchodonosor-judith holofernes mesopotamia | Where does the order to assemble the troops fall in the itinerary?
Nabuchodonosor’s commander passes through Mesopotamia before the stay in Gabaa. The order to gather the forces falls within that thirty-day stay. -/
theorem thirtyDays (commands : Talmud.Person → Talmud.Person → Prop)
    (king : commands Catalog.«nabuchodonosor-judith» Catalog.holofernes)
    (passage : Talmud.Person → Catalog.Entry → Nat)
    (arrival order departure : Nat)
    (route : passage Catalog.holofernes Catalog.mesopotamia < arrival)
    (stay : departure = arrival + 30)
    (within : arrival ≤ order ∧ order < departure) :
    ∃ officer, commands Catalog.«nabuchodonosor-judith» officer ∧ passage officer Catalog.mesopotamia < order ∧ order - arrival < 30 := by
  exact ⟨Catalog.holofernes, king, by omega, by omega⟩

/-! Jdt.4.1 Jdt.4.2 Jdt.4.3 Jdt.4.4 Jdt.4.5 Jdt.4.6 | israel jericho jerusalem eliachim-judith dothan | Which of the mountain approaches must be watched?
Israel’s preparations reach Jericho. Eliachim’s order also applies to a narrow ascent by Dothain when it offers a way into Jerusalem. -/
theorem prepared (mobilised : Talmud.Person → Catalog.Entry → Prop)
    (narrow : Catalog.Entry → Prop)
    (access : Catalog.Entry → Catalog.Entry → Prop)
    (ordered obeyed : Talmud.Person → Catalog.Entry → Prop)
    (reach : mobilised Catalog.israel Catalog.jericho)
    (letter : ∀ p, access p Catalog.jerusalem → narrow p → ordered Catalog.«eliachim-judith» p)
    (action : ∀ p, ordered Catalog.«eliachim-judith» p → obeyed Catalog.israel p) :
    ∃ who, mobilised who Catalog.jericho ∧ (access Catalog.dothan Catalog.jerusalem → narrow Catalog.dothan → obeyed who Catalog.dothan) := by
  exact ⟨Catalog.israel,reach,fun way pass => action _ (letter _ way pass)⟩

/-! Jdt.4.7 Jdt.4.8 Jdt.4.9 | israel | Who joins in the common appeal for protection?
Parents fast and pray while the priests bring children before the temple. The two generations thus participate in distinct ways. -/
theorem humbled (parentsFast childrenProstrate represented : Talmud.Person → Prop)
    (fast : parentsFast Catalog.israel)
    (altar : childrenProstrate Catalog.israel)
    (together : ∀ p, parentsFast p ∧ childrenProstrate p → represented p) :
    ∃ p, p = Catalog.israel ∧ represented p := by
  exact ⟨_, rfl, together _ ⟨fast,altar⟩⟩

/-! Jdt.4.10 Jdt.4.11 Jdt.4.12 Jdt.4.13 Jdt.4.14 Jdt.4.15 Jdt.4.16 | eliachim-judith moses israel | What does Eliachim infer from the example of Moses?
Eliachim appeals to victory by prayer and makes a conditional promise to Israel. The people’s persistence supplies the condition in his appeal. -/
theorem moses (cites : Talmud.Person → Talmud.Person → Prop)
    (persists heard : Talmud.Person → Prop)
    (precedent : cites Catalog.«eliachim-judith» Catalog.moses)
    (appeal : ∀ p, cites p Catalog.moses → persists Catalog.israel → heard Catalog.israel)
    (response : persists Catalog.israel) :
    heard Catalog.israel := by
  exact appeal _ precedent response

/-! Jdt.5.1 Jdt.5.2 Jdt.5.3 Jdt.5.4 Jdt.5.5 Jdt.5.6 Jdt.5.7 Jdt.5.8 Jdt.5.9 | assyria holofernes achior-judith israel mesopotamia egypt | Which journey does Achior put before the Assyrian general?
Achior answers Holofernes about Israel. In his account they leave Mesopotamia for Charan, then reach Egypt during a famine. The four hundred years in Egypt extend beyond both moves. -/
theorem oneGod (general : Catalog.Entry → Talmud.Person)
    (answers : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (arrive : Talmud.Person → Catalog.Entry → Nat)
    (harran depart : Nat)
    (chief : general Catalog.assyria = Catalog.holofernes)
    (report : answers Catalog.«achior-judith» Catalog.holofernes Catalog.israel)
    (first : arrive Catalog.israel Catalog.mesopotamia < harran)
    (famine : harran < arrive Catalog.israel Catalog.egypt)
    (duration : depart = arrive Catalog.israel Catalog.egypt + 400) :
    answers Catalog.«achior-judith» (general Catalog.assyria) Catalog.israel ∧ arrive Catalog.israel Catalog.mesopotamia + 400 < depart := by
  rw [chief]
  exact ⟨report,by omega⟩

/-! Jdt.5.10 Jdt.5.11 Jdt.5.12 Jdt.5.13 Jdt.5.14 Jdt.5.15 Jdt.5.16 | egypt red-sea sinai | Where does Achior place the change from bitter springs to drinking water?
The pursuit starts after the departure from Egypt. After the dry crossing, the route reaches Sinai. The sweetened springs provide drink and the account gives forty years for the food from heaven. -/
theorem forty (order : Catalog.Entry → Nat)
    (springs : Catalog.Entry → Prop)
    (years : Nat)
    (flight : order Catalog.egypt < order Catalog.«red-sea»)
    (desert : order Catalog.«red-sea» < order Catalog.sinai)
    (drink : springs Catalog.sinai)
    (food : years = 40) :
    ∃ place, springs place ∧ order Catalog.egypt < order place ∧ order Catalog.«red-sea» < order place ∧ years = 4 * 10 := by
  exact ⟨Catalog.sinai,drink,by omega,desert,food⟩

/-! Jdt.5.17 Jdt.5.18 Jdt.5.19 Jdt.5.20 Jdt.5.21 Jdt.5.22 Jdt.5.23 Jdt.5.24 Jdt.5.25 | jebusites heshbon jerusalem | What condition does Achior say must be investigated before an attack?
The speech recalls earlier victories over the Jebusites and at Hesebon and the later return to Jerusalem. Achior gives opposite forecasts for the two outcomes of the enquiry into wrongdoing. -/
theorem onlyIfSin (overcame holds : Catalog.Entry → Prop)
    (record : overcame Catalog.jebusites ∧ overcame Catalog.heshbon)
    (returning : holds Catalog.jerusalem)
    (fault victory : Prop)
    (yes : holds Catalog.jerusalem → fault → victory)
    (no : holds Catalog.jerusalem → ¬ fault → ¬ victory) :
    (overcame Catalog.jebusites ∧ overcame Catalog.heshbon) ∧ (victory ↔ fault) := by
  refine ⟨record, ?_, yes returning⟩
  exact fun win => Classical.byContradiction fun clean => no returning clean win

/-! Jdt.5.26 Jdt.5.27 Jdt.5.28 Jdt.5.29 | achior-judith israel nabuchodonosor-judith holofernes | What is the disagreement between Achior and the officers?
Achior allows that Israel can resist the king. Holofernes’ officers reject that possibility. The two claims cannot both be accepted as sound. -/
theorem boast (resists : Talmud.Person → Talmud.Person → Prop)
    (affirms officersDeny : Talmud.Person → Prop → Prop)
    (warning : affirms Catalog.«achior-judith» (resists Catalog.israel Catalog.«nabuchodonosor-judith»))
    (objection : officersDeny Catalog.holofernes (resists Catalog.israel Catalog.«nabuchodonosor-judith»)) :
    ¬ ((∀ p, affirms Catalog.«achior-judith» p → p) ∧ (∀ p, officersDeny Catalog.holofernes p → ¬ p)) := by
  exact fun h => h.2 _ objection (h.1 _ warning)

/-! Jdt.6.1 Jdt.6.2 Jdt.6.3 Jdt.6.4 Jdt.6.5 Jdt.6.6 | nabuchodonosor-judith holofernes assyria israel achior-judith | What does the threat imply if Achior survives?
Holofernes claims that if the Assyrian force destroys Israel, Achior will die with them. Taking the threat as a conditional, his survival would exclude that outcome. -/
theorem sentence (general : Talmud.Person → Talmud.Person)
    (army : Talmud.Person → Catalog.Entry)
    (fallsTo : Talmud.Person → Catalog.Entry → Prop)
    (dies : Talmud.Person → Prop)
    (service : general Catalog.«nabuchodonosor-judith» = Catalog.holofernes)
    (force : army Catalog.holofernes = Catalog.assyria)
    (threat : fallsTo Catalog.israel (army (general Catalog.«nabuchodonosor-judith»)) → dies Catalog.«achior-judith») :
    ¬ dies Catalog.«achior-judith» → ¬ fallsTo Catalog.israel Catalog.assyria := by
  rw [service,force] at threat
  exact fun survives fall => survives (threat fall)

/-! Jdt.6.7 Jdt.6.8 Jdt.6.9 Jdt.6.10 Jdt.6.11 Jdt.6.12 Jdt.6.13 | holofernes achior-judith bethulia assyria israel ozias-bethulia charmi-judith tribe-simeon | Who actually brings Achior to the rulers of Bethulia?
Holofernes orders the delivery but the Assyrians leave Achior bound. Israel’s people release him and take him to Bethulia, where Ozias of Simeon and Charmi rule. -/
theorem loosed (sends : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (abandons : Catalog.Entry → Talmud.Person → Prop)
    (brings : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (rulers : Catalog.Entry → List Talmud.Person)
    (tribe : Talmud.Person → Catalog.Entry)
    (order : sends Catalog.holofernes Catalog.«achior-judith» Catalog.bethulia)
    (ropes : abandons Catalog.assyria Catalog.«achior-judith»)
    (release : ∀ p, sends Catalog.holofernes p Catalog.bethulia → abandons Catalog.assyria p → brings Catalog.israel p Catalog.bethulia)
    (leaders : rulers Catalog.bethulia = [Catalog.«ozias-bethulia»,Catalog.«charmi-judith»])
    (family : tribe Catalog.«ozias-bethulia» = Catalog.«tribe-simeon») :
    brings Catalog.israel Catalog.«achior-judith» Catalog.bethulia ∧ ∃ leader ∈ rulers Catalog.bethulia, tribe leader = Catalog.«tribe-simeon» := by
  rw [leaders]
  exact ⟨release _ order ropes, Catalog.«ozias-bethulia», by decide, family⟩

/-! Jdt.6.14 Jdt.6.15 Jdt.6.16 Jdt.6.17 Jdt.6.18 Jdt.6.19 Jdt.6.20 Jdt.6.21 | israel ozias-bethulia achior-judith | When does Ozias receive Achior relative to the prayers?
Israel’s daylight prayer ends, Ozias gives Achior a supper and the people gather again for the night’s prayer. The meal lies between the two assemblies. -/
theorem lowly (day night : Talmud.Person → Nat)
    (supper : Talmud.Person → Talmud.Person → Nat)
    (fast : day Catalog.israel < supper Catalog.«ozias-bethulia» Catalog.«achior-judith»)
    (afterwards : supper Catalog.«ozias-bethulia» Catalog.«achior-judith» < night Catalog.israel) :
    day Catalog.israel + 2 ≤ night Catalog.israel ∧ supper Catalog.«ozias-bethulia» Catalog.«achior-judith» ≠ day Catalog.israel := by
  omega

/-! Jdt.7.1 Jdt.7.2 Jdt.7.3 Jdt.7.4 Jdt.7.5 | holofernes bethulia israel dothan belma chelmon | What subtotal does the account give at Bethulia?
The line facing Dothain extends from Belma to Chelmon. The two numbered contingents under Holofernes total 142,000, before adding the unnumbered recruits from the provinces. -/
theorem army (besieges : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (front : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (attack : besieges Catalog.holofernes Catalog.bethulia Catalog.israel)
    (limits : front Catalog.dothan = (Catalog.belma,Catalog.chelmon))
    (recruits total : Nat)
    (strength : total = footmen + horsemen + recruits) :
    (∃ p, besieges p Catalog.bethulia Catalog.israel) ∧ (front Catalog.dothan).1 ≠ (front Catalog.dothan).2 ∧ total ≥ 142000 ∧ (total = 142000 ↔ recruits = 0) := by
  rw [limits]
  unfold footmen horsemen at strength
  exact ⟨⟨_,attack⟩,by decide,by omega,by omega⟩

/-! Jdt.7.6 Jdt.7.7 Jdt.7.8 Jdt.7.9 Jdt.7.10 Jdt.7.11 Jdt.7.23 | bethulia holofernes israel | Why did cutting the aqueduct leave another source to guard?
Israel could still draw a little from the nearby springs. Holofernes posts a hundred men at each. For any positive number of springs a full twenty days of guard gives at least two thousand guard-days. The remaining water at Bethulia falls short of one day’s ration. -/
theorem twentyDays (springs stock : Catalog.Entry → Nat)
    (guards : Talmud.Person → Nat)
    (ration : Talmud.Person → Nat)
    (nearby : 0 < springs Catalog.bethulia)
    (posts : guards Catalog.holofernes = 100 * springs Catalog.bethulia)
    (shortage : stock Catalog.bethulia < ration Catalog.israel) :
    guards Catalog.holofernes * 20 = 2000 * springs Catalog.bethulia ∧
    2000 ≤ guards Catalog.holofernes * 20 ∧ ¬ (5 * ration Catalog.israel ≤ stock Catalog.bethulia) := by
  omega

/-! Jdt.7.12 Jdt.7.13 Jdt.7.14 Jdt.7.15 Jdt.7.16 Jdt.7.17 Jdt.7.18 Jdt.7.19 Jdt.7.20 Jdt.7.21 Jdt.7.22 | ozias-bethulia holofernes assyria | What leads the people to ask Ozias to surrender?
The assembly ranks life in captivity above death from thirst and asks Ozias to yield to the Assyrian army commanded by Holofernes. The request follows from the stated preference and their rule for acting on it. -/
theorem better (army : Talmud.Person → Catalog.Entry)
    (ask : Talmud.Person → Catalog.Entry → Prop)
    (captive dying : Nat)
    (preference : dying < captive)
    (proposal : dying < captive → ask Catalog.«ozias-bethulia» (army Catalog.holofernes))
    (force : army Catalog.holofernes = Catalog.assyria) :
    ask Catalog.«ozias-bethulia» Catalog.assyria ∧ ¬ captive ≤ dying := by
  rw [← force]
  exact ⟨proposal preference, by omega⟩

/-! Jdt.7.23 Jdt.7.24 Jdt.7.25 | ozias-bethulia | Does the five-day pledge require the city to surrender even if help comes?
Ozias promises action if no aid arrives during the wait. A decision to hold out at the end of five days would require help if he keeps that promise. The pledge alone gives no order to surrender once help has come. -/
theorem fiveDays (delay : Talmud.Person → Nat)
    (wait : delay Catalog.«ozias-bethulia» = 5)
    (aid yieldCity : Nat → Prop)
    (pledge : ¬ aid (delay Catalog.«ozias-bethulia») → yieldCity (delay Catalog.«ozias-bethulia»)) :
     (¬ yieldCity 5 → aid 5) ∧ ¬ (∀ a y : Prop, (¬ a → y) → a → y) := by
  rw [wait] at pledge
  exact ⟨fun hold => Classical.byContradiction fun h => hold (pledge h), fun h => h True False (fun n => n trivial) trivial⟩

/-! Jdt.8.1 Jdt.8.2 Jdt.8.3 Jdt.8.4 Jdt.8.5 Jdt.8.6 Jdt.8.7 Jdt.8.8 | judith-douay merari-judith idox-judith joseph-judith ozias-judith elai-judith jamnor-judith gedeon-judith raphaim-judith achitob-judith melehias-judith enan-judith nathanias-judith salathiel-judith simeon-judith ruben-judith manasses-judith bethulia israel | Where do the husband and the two names near the end of Judith’s ancestry fit?
The fifteen ancestors run from Merari through Simeon to Ruben. Manasses is the husband who died at Bethulia. The three years and six months of widowhood amount to forty-two months in a twelve-month reckoning. Judith makes exceptions to her fast for the feasts of Israel. -/
theorem widow (line : Talmud.Person → List Talmud.Person)
    (ancestry : line Catalog.«judith-douay» = [Catalog.«merari-judith»,Catalog.«idox-judith»,Catalog.«joseph-judith»,Catalog.«ozias-judith»,Catalog.«elai-judith»,
       Catalog.«jamnor-judith»,Catalog.«gedeon-judith»,Catalog.«raphaim-judith»,Catalog.«achitob-judith»,Catalog.«melehias-judith»,
       Catalog.«enan-judith»,Catalog.«nathanias-judith»,Catalog.«salathiel-judith»,Catalog.«simeon-judith»,Catalog.«ruben-judith»])
    (husband : Talmud.Person → Talmud.Person)
    (diedAt : Talmud.Person → Catalog.Entry)
    (months : Talmud.Person → Nat)
    (exceptsFeasts : Talmud.Person → Talmud.Person → Prop)
    (married : husband Catalog.«judith-douay» = Catalog.«manasses-judith»)
    (burial : diedAt Catalog.«manasses-judith» = Catalog.bethulia)
    (elapsed : months Catalog.«judith-douay» = 3 * 12 + 6)
    (fast : exceptsFeasts Catalog.«judith-douay» Catalog.israel) :
    (line Catalog.«judith-douay»).length = 15 ∧ (line Catalog.«judith-douay»).drop 13 = [Catalog.«simeon-judith»,Catalog.«ruben-judith»] ∧
    husband Catalog.«judith-douay» ∉ line Catalog.«judith-douay» ∧ diedAt (husband Catalog.«judith-douay») = Catalog.bethulia ∧
    ∃ p, months p = 42 ∧ exceptsFeasts p Catalog.israel := by
  rw [ancestry,married,burial]
  exact ⟨rfl, rfl, by decide, rfl, Catalog.«judith-douay», elapsed, fast⟩

/-! Jdt.8.9 Jdt.8.10 Jdt.8.11 Jdt.8.12 Jdt.8.13 Jdt.8.14 Jdt.8.15 Jdt.8.16 Jdt.8.17 | chabri-judith charmi-judith ozias-bethulia assyria | Which part of the five-day arrangement does Judith challenge?
She summons Chabri and Charmi to discuss Ozias’s proposed surrender to Assyria. Judith objects to putting a deadline on mercy. On that principle the same objection would apply to a longer deadline. -/
theorem noDeadline (summoned : List Talmud.Person)
    (elders : summoned = [Catalog.«chabri-judith»,Catalog.«charmi-judith»])
    (setsLimit : Talmud.Person → Catalog.Entry → Nat → Prop)
    (acceptable : Nat → Prop)
    (pledge : setsLimit Catalog.«ozias-bethulia» Catalog.assyria 5)
    (rebuke : ∀ n, setsLimit Catalog.«ozias-bethulia» Catalog.assyria n → ¬ acceptable n) :
    Catalog.«ozias-bethulia» ∉ summoned ∧ ¬ acceptable 5 ∧
    ¬ ∃ n, 5 < n ∧ setsLimit Catalog.«ozias-bethulia» Catalog.assyria n ∧ acceptable n := by
  rw [elders]
  refine ⟨by decide, rebuke _ pledge, ?_⟩
  rintro ⟨n, _, bound, allowed⟩
  exact rebuke n bound allowed

/-! Jdt.8.18 Jdt.8.19 Jdt.8.20 Jdt.8.21 Jdt.8.22 Jdt.8.23 Jdt.8.24 Jdt.8.25 Jdt.8.26 Jdt.8.27 | abraham isaac israel moses | Can trial alone establish that a person was unfaithful?
Judith names Abraham, Isaac, Jacob and Moses as examples. A single faithful person who underwent trial refutes the proposed inference. -/
theorem proved (tried faithful : Talmud.Person → Prop)
    (examples : ∀ p ∈ [Catalog.abraham,Catalog.isaac,Catalog.israel,Catalog.moses], tried p ∧ faithful p) :
    ¬ (∀ p, tried p → ¬ faithful p) ∧ tried Catalog.israel ∧ faithful Catalog.moses := by
  obtain ⟨a,b⟩ := examples Catalog.abraham (by decide)
  exact ⟨fun h => h _ a b, (examples _ (by decide)).1, (examples _ (by decide)).2⟩

/-! Jdt.8.28 Jdt.8.29 Jdt.8.30 Jdt.8.31 Jdt.8.32 Jdt.8.33 Jdt.8.34 | ozias-bethulia israel judith-douay | Does keeping the plan secret preclude prayer for Judith?
She asks Ozias and the elders to pray for Israel within the five days and for her until she sends word, while leaving the plan undisclosed. -/
theorem noInquiry (praysFor enquires : Talmud.Person → Talmud.Person → Prop)
    (people : praysFor Catalog.«ozias-bethulia» Catalog.israel)
    (petition : praysFor Catalog.«ozias-bethulia» Catalog.«judith-douay»)
    (silence : ¬ enquires Catalog.«ozias-bethulia» Catalog.«judith-douay») :
    ∃ p, praysFor p Catalog.israel ∧ ¬ (∀ q, praysFor p q → enquires p q) := by
  exact ⟨_, people, fun h => silence (h _ petition)⟩

end Bible.JudithSiege
