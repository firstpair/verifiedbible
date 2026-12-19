import Bible.Catalog

namespace Bible.MachabeesCampaigns

/-! 1Ma.5.1 1Ma.5.2 1Ma.5.3 1Ma.5.4 1Ma.5.5 | esau israel machabeus idumea acrabathane bean | How does the report of new hostility relate to the earlier ambushes?
News of the restored sanctuary provokes violence against the house of Jacob. Judas fights descendants of Esau in Idumea and at Acrabathane and remembers the earlier ambushes by the children of Bean before burning their towers. The recollection brings an earlier grievance into the present campaign. -/
theorem ambush (targets : Talmud.Person → Talmud.Person → Prop)
    (fightsAt : Talmud.Person → Catalog.Entry → Prop)
    (ambush towers : Catalog.Entry → Nat)
    (remembers : Talmud.Person → Catalog.Entry → Nat)
    (danger : targets Catalog.esau Catalog.israel)
    (places : fightsAt Catalog.machabeus Catalog.idumea ∧ fightsAt Catalog.machabeus Catalog.acrabathane)
    (past : ambush Catalog.bean < remembers Catalog.machabeus Catalog.bean)
    (action : remembers Catalog.machabeus Catalog.bean < towers Catalog.bean) :
    ∃ p g, targets Catalog.esau Catalog.israel ∧ (fightsAt p Catalog.idumea ∧ fightsAt p Catalog.acrabathane) ∧ ambush g < towers g := by
  exact ⟨_,Catalog.bean,danger,places,by omega⟩

/-! 1Ma.5.6 1Ma.5.7 1Ma.5.8 1Ma.5.9 1Ma.5.10 1Ma.5.11 1Ma.5.12 | timotheus-raphon ammon gazer-ammon judea israel gilead datheman machabeus | Did defeat in the country of Ammon end the threat from Timotheus?
After victories and the capture of Gazer Judas returns to Judea. The plea from the Israelites in Galaad who fled to Datheman names Timotheus as captain again. Within this account the same commander can suffer defeat and still be reported as a threat. -/
theorem newThreat (defeated : Talmud.Person → Catalog.Entry → Prop)
    (returnedFrom : Catalog.Entry → Catalog.Entry → Prop)
    (refuge : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (warningTo : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (loss : defeated Catalog.«timotheus-raphon» Catalog.ammon)
    (march : returnedFrom Catalog.«gazer-ammon» Catalog.judea)
    (escape : refuge Catalog.israel Catalog.gilead Catalog.datheman)
    (letter : warningTo Catalog.machabeus Catalog.«timotheus-raphon» Catalog.datheman) :
    ∃ p c, defeated p Catalog.ammon ∧ returnedFrom Catalog.«gazer-ammon» Catalog.judea ∧ refuge Catalog.israel Catalog.gilead c ∧ warningTo Catalog.machabeus p c := by
  exact ⟨_,_,loss,march,escape,letter⟩

/-! 1Ma.5.13 1Ma.5.14 1Ma.5.15 1Ma.5.16 | galilee tubin machabeus acco tyre sidon | Why does the assembly face more than one request for relief?
The first letter reports the losses and captivity at Tubin. Before its reading is finished, messengers from Galilee report opposition from Ptolemais, Tyre and Sidon. The council called after Judas hears them has evidence from both sources already before it. -/
theorem reports (readEnd arrived : Catalog.Entry → Nat)
    (council : Talmud.Person → Nat)
    (opposed : Catalog.Entry → Catalog.Entry → Prop)
    (overlap : arrived Catalog.galilee < readEnd Catalog.tubin)
    (meeting : readEnd Catalog.tubin ≤ council Catalog.machabeus)
    (ports : opposed Catalog.acco Catalog.galilee ∧ opposed Catalog.tyre Catalog.galilee ∧ opposed Catalog.sidon Catalog.galilee) :
    ∃ c, arrived c < council Catalog.machabeus ∧ opposed Catalog.acco c ∧ opposed Catalog.tyre c ∧ opposed Catalog.sidon c := by
  exact ⟨Catalog.galilee,by omega,ports⟩

/-! 1Ma.5.17 1Ma.5.18 1Ma.5.19 1Ma.5.20 | simon-thasi galilee machabeus gilead jonathan-apphus joseph-zacharias zacharias-joseph judea azarias-captain | How many men are counted in the two relief forces before the guard at home is included?
Judas assigns Simon to Galilee and goes with Jonathan to Galaad. Joseph son of Zacharias and Azarias remain in Judea under a prohibition on starting a war. The stated allocations add to eleven thousand. Any positive home guard increases the total beyond that number. -/
theorem assignments (force : Talmud.Person → Catalog.Entry → Nat)
    (joins son : Talmud.Person → Talmud.Person → Prop)
    (guards : Talmud.Person → Catalog.Entry → Prop)
    (home : Nat)
    (allotment : force Catalog.«simon-thasi» Catalog.galilee = 3000 ∧ force Catalog.machabeus Catalog.gilead = 8000)
    (brother : joins Catalog.«jonathan-apphus» Catalog.machabeus)
    (kin : son Catalog.«joseph-zacharias» Catalog.«zacharias-joseph»)
    (guard : guards Catalog.«joseph-zacharias» Catalog.judea ∧ guards Catalog.«azarias-captain» Catalog.judea) :
    ∃ a b, joins Catalog.«jonathan-apphus» b ∧ son Catalog.«joseph-zacharias» Catalog.«zacharias-joseph» ∧ (guards Catalog.«joseph-zacharias» Catalog.judea ∧ guards Catalog.«azarias-captain» Catalog.judea) ∧ force a Catalog.galilee + force b Catalog.gilead = 11000 ∧ (0 < home → 11000 < force a Catalog.galilee + force b Catalog.gilead + home) := by
  exact ⟨Catalog.«simon-thasi»,_,brother,kin,guard,by omega,by omega⟩

/-! 1Ma.5.20 1Ma.5.21 1Ma.5.22 1Ma.5.23 | simon-thasi acco galilee judea arbatis | How does the number allotted to Simon differ from the number reported fallen?
Simon pursues the enemy to Ptolemais and brings families from Galilee and Arbatis to Judea. The allotment is three thousand while the enemy losses are described as almost three thousand. On the reading that almost falls short, the second number is strictly smaller. -/
theorem galilee (pursues : Talmud.Person → Catalog.Entry → Prop)
    (escorts : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (sent : Talmud.Person → Nat)
    (fallen : Nat)
    (gate : pursues Catalog.«simon-thasi» Catalog.acco)
    (families : escorts Catalog.«simon-thasi» Catalog.galilee Catalog.judea ∧ escorts Catalog.«simon-thasi» Catalog.arbatis Catalog.judea)
    (force : sent Catalog.«simon-thasi» = 3000)
    (almost : fallen < 3000) :
    ∃ p, pursues p Catalog.acco ∧ (escorts p Catalog.galilee Catalog.judea ∧ escorts p Catalog.arbatis Catalog.judea) ∧ fallen < sent p := by
  exact ⟨_,gate,families,by omega⟩

/-! 1Ma.5.24 1Ma.5.25 1Ma.5.26 1Ma.5.27 1Ma.5.28 | machabeus jordan jonathan-apphus nabutheans gilead bosor-galaad barasa alima casphor mageth carnaim | Which place in the news beyond the Jordan becomes the immediate destination?
Judas and Jonathan cross the Jordan and travel three days in the desert. The Nabutheans’ report about Galaad names six cities and also mentions others. The turn to Bosor takes the army to one of the six. The list need not be exhaustive. -/
theorem sixCities (crosses marches : Talmud.Person → Catalog.Entry → Prop)
    (reports : Catalog.Entry → Catalog.Entry → Prop)
    (river : crosses Catalog.machabeus Catalog.jordan ∧ crosses Catalog.«jonathan-apphus» Catalog.jordan)
    (news : reports Catalog.nabutheans Catalog.gilead)
    (turn : marches Catalog.machabeus Catalog.«bosor-galaad») :
    ∃ p c, crosses p Catalog.jordan ∧ crosses Catalog.«jonathan-apphus» Catalog.jordan ∧ reports Catalog.nabutheans Catalog.gilead ∧ marches p c ∧ c ∈ [Catalog.barasa,Catalog.«bosor-galaad»,Catalog.alima,Catalog.casphor,Catalog.mageth,Catalog.carnaim] := by
  exact ⟨_,_,river.1,river.2,news,turn,by decide⟩

/-! 1Ma.5.29 1Ma.5.30 1Ma.5.31 1Ma.5.32 1Ma.5.33 1Ma.5.34 | machabeus timotheus-raphon | How does the cry already coming from the fortress affect the order of the relief action?
After a night march Judas sees ladders and engines in use. The battle has begun when he calls for aid to the defenders and attacks from behind in three companies. Recognition by the host of Timotheus precedes its flight and the report of nearly eight thousand fallen. -/
theorem rear (assault : Nat)
    (arrives flees : Talmud.Person → Nat)
    (recognises : Talmud.Person → Talmud.Person → Nat)
    (inProgress : assault < arrives Catalog.machabeus)
    (rear : arrives Catalog.machabeus ≤ recognises Catalog.«timotheus-raphon» Catalog.machabeus)
    (panic : recognises Catalog.«timotheus-raphon» Catalog.machabeus < flees Catalog.«timotheus-raphon») :
    assault < recognises Catalog.«timotheus-raphon» Catalog.machabeus ∧ arrives Catalog.machabeus < flees Catalog.«timotheus-raphon» := by
  omega

/-! 1Ma.5.26 1Ma.5.35 1Ma.5.36 | machabeus maspha-galaad gilead barasa bosor-galaad alima casphor mageth carnaim casbon | How can the city lists be compared without treating similar spellings as identical?
The march of Judas from Maspha covers Casbon, Mageth, Bosor and other cities of Galaad. At least Mageth and Bosor occur under the same keys in the earlier list. This overlap can be shown without identifying Casbon with Casphor. -/
theorem overlap (march : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (start : march Catalog.machabeus Catalog.«maspha-galaad» Catalog.gilead) :
    ∃ p, march p Catalog.«maspha-galaad» Catalog.gilead ∧ ∃ a b, a ≠ b ∧ (a ∈ [Catalog.barasa,Catalog.«bosor-galaad»,Catalog.alima,Catalog.casphor,Catalog.mageth,Catalog.carnaim] ∧ a ∈ [Catalog.casbon,Catalog.mageth,Catalog.«bosor-galaad»]) ∧ (b ∈ [Catalog.barasa,Catalog.«bosor-galaad»,Catalog.alima,Catalog.casphor,Catalog.mageth,Catalog.carnaim] ∧ b ∈ [Catalog.casbon,Catalog.mageth,Catalog.«bosor-galaad»]) := by
  exact ⟨_,start,Catalog.mageth,Catalog.«bosor-galaad»,by decide⟩

/-! 1Ma.5.37 1Ma.5.38 1Ma.5.39 1Ma.5.40 1Ma.5.41 1Ma.5.42 1Ma.5.43 1Ma.5.44 | timotheus-raphon raphon arabia machabeus carnaim | Which branch of the prediction at the torrent is tested by the battle?
Beyond the torrent opposite Raphon, Timotheus has hired Arabian support. He predicts defeat if Judas crosses first and victory if Judas stays in fear. Judas stations scribes, crosses first and routs the force that retreats to Carnaim. The crossing selects the first prediction and excludes the proposed delay. -/
theorem torrent (posted hires takes : Talmud.Person → Catalog.Entry → Prop)
    (crossesFirst waits prevails : Talmud.Person → Prop)
    (camp : posted Catalog.«timotheus-raphon» Catalog.raphon ∧ hires Catalog.«timotheus-raphon» Catalog.arabia)
    (forecast : crossesFirst Catalog.machabeus → prevails Catalog.machabeus)
    (alternative : waits Catalog.machabeus → ¬ prevails Catalog.machabeus)
    (passage : crossesFirst Catalog.machabeus)
    (city : takes Catalog.machabeus Catalog.carnaim) :
    ∃ a b, (posted a Catalog.raphon ∧ hires a Catalog.arabia) ∧ prevails b ∧ ¬ waits b ∧ takes b Catalog.carnaim := by
  exact ⟨_,_,camp,forecast passage,fun w => alternative w (forecast passage),city⟩

/-! 1Ma.5.45 1Ma.5.46 1Ma.5.47 1Ma.5.48 1Ma.5.49 1Ma.5.50 1Ma.5.51 | machabeus israel gilead judah ephron-town | What prevents a peaceful detour around Ephron?
Judas gathers the Israelites in Galaad for the return to Juda. The only route runs through the fortified city. When the gates are blocked, the requested peaceful passage fails and the army takes the city by assault. Given the stated route constraint, bypassing the city cannot explain their progress. -/
theorem passage (leads : Talmud.Person → Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (throughCity detour : Catalog.Entry → Prop)
    (progress : Prop)
    (returnTrip : leads Catalog.machabeus Catalog.israel Catalog.gilead Catalog.judah)
    (route : progress → throughCity Catalog.«ephron-town» ∨ detour Catalog.«ephron-town»)
    (blocked : ¬ detour Catalog.«ephron-town»)
    (pass : progress) :
    ∃ p c, leads p Catalog.israel Catalog.gilead Catalog.judah ∧ throughCity c ∧ ¬ detour c := by
  exact ⟨_,_,returnTrip,(route pass).resolve_right blocked,blocked⟩

/-! 1Ma.5.24 1Ma.5.52 1Ma.5.53 1Ma.5.54 | machabeus jordan jonathan-apphus beth-shean judah jerusalem | How does the second Jordan notice locate the return relative to the outward journey?
Judas and Jonathan cross before the desert journey. On the return the party crosses to the plain opposite Bethsan. Judas brings up the rear into Juda before thanksgiving on Sion. The two crossings of the same river occupy different positions in the itinerary. -/
theorem twice (outward : Talmud.Person → Catalog.Entry → Nat)
    (returning : Catalog.Entry → Catalog.Entry → Nat)
    (arrival : Talmud.Person → Talmud.Person → Nat)
    (offering : Catalog.Entry → Nat)
    (together : outward Catalog.machabeus Catalog.jordan = outward Catalog.«jonathan-apphus» Catalog.jordan)
    (later : outward Catalog.machabeus Catalog.jordan < returning Catalog.jordan Catalog.«beth-shean»)
    (home : returning Catalog.jordan Catalog.«beth-shean» < arrival Catalog.machabeus Catalog.judah)
    (thanks : arrival Catalog.machabeus Catalog.judah ≤ offering Catalog.jerusalem) :
    outward Catalog.«jonathan-apphus» Catalog.jordan < returning Catalog.jordan Catalog.«beth-shean» ∧ returning Catalog.jordan Catalog.«beth-shean» < offering Catalog.jerusalem := by
  omega

/-! 1Ma.5.17 1Ma.5.18 1Ma.5.19 1Ma.5.55 1Ma.5.56 1Ma.5.57 1Ma.5.58 | simon-thasi acco galilee machabeus gilead jonathan-apphus joseph-zacharias zacharias-joseph azarias-captain jabneel | Why is the march on Jamnia a breach of the charge to guard Judea?
While Simon is by Ptolemais in Galilee and Judas and Jonathan are in Galaad, Joseph son of Zacharias and Azarias seek a name by marching out. If the prohibition holds until the brothers return, a sortie during their absence contradicts compliance. -/
theorem breach (byCity : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (away : Talmud.Person → Catalog.Entry → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (sortie : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (obey : Prop)
    (west : byCity Catalog.«simon-thasi» Catalog.acco Catalog.galilee)
    (east : away Catalog.machabeus Catalog.gilead ∧ away Catalog.«jonathan-apphus» Catalog.gilead)
    (kin : son Catalog.«joseph-zacharias» Catalog.«zacharias-joseph»)
    (order : obey → away Catalog.machabeus Catalog.gilead → ¬ sortie Catalog.«joseph-zacharias» Catalog.«azarias-captain» Catalog.jabneel)
    (march : sortie Catalog.«joseph-zacharias» Catalog.«azarias-captain» Catalog.jabneel) :
    ∃ a b, byCity a Catalog.acco Catalog.galilee ∧ away Catalog.«jonathan-apphus» Catalog.gilead ∧ son b Catalog.«zacharias-joseph» ∧ ¬ obey := by
  exact ⟨_,_,west,east.2,kin,fun h => order h east.1 march⟩

/-! 1Ma.5.54 1Ma.5.58 1Ma.5.59 1Ma.5.60 1Ma.5.61 1Ma.5.62 1Ma.5.63 1Ma.5.64 | gorgias joseph-zacharias azarias-captain judea judah israel machabeus | Does the report of a safe return extend to every company of Israel?
Gorgias drives Joseph and Azarias back to Judea and about two thousand of Israel fall. The praise of the men of Juda follows the contrast with those who disobeyed Judas. The party that returns without losing a man cannot be the party in which those losses are counted. -/
theorem twoCompanies (routs : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (honouredBy : Talmud.Person → Talmud.Person → Prop)
    (loss : Talmud.Person → Nat)
    (flight : routs Catalog.gorgias Catalog.«joseph-zacharias» Catalog.«azarias-captain» Catalog.judea)
    (acclaim : honouredBy Catalog.judah Catalog.israel)
    (safe : loss Catalog.machabeus = 0)
    (fallen : 0 < loss Catalog.«joseph-zacharias») :
    ∃ a b, routs Catalog.gorgias a Catalog.«azarias-captain» Catalog.judea ∧ honouredBy Catalog.judah Catalog.israel ∧ loss b < loss a ∧ b ≠ a := by
  exact ⟨_,Catalog.machabeus,flight,acclaim,by omega,by grind⟩

/-! 1Ma.5.65 1Ma.5.66 1Ma.5.67 1Ma.5.68 | machabeus esau hebron samaria ashdod judah | Does a later victory exclude losses by those fighting without advice?
Judas attacks the descendants of Esau at Chebron, travels through Samaria and turns toward Azotus before returning to Juda. Priests who venture out unadvisedly fall on that campaign. A commander’s return can coexist with such losses. -/
theorem south (attacks : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (route : Talmud.Person → Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (priestLoss : Talmud.Person → Nat)
    (south : attacks Catalog.machabeus Catalog.esau Catalog.hebron)
    (west : route Catalog.machabeus Catalog.samaria Catalog.ashdod Catalog.judah)
    (loss : 0 < priestLoss Catalog.machabeus) :
    ¬ ∀ p, attacks p Catalog.esau Catalog.hebron → route p Catalog.samaria Catalog.ashdod Catalog.judah → priestLoss p = 0 := by
  exact fun h => (Nat.ne_of_gt loss) (h _ south west)

/-! 1Ma.6.1 1Ma.6.2 1Ma.6.3 1Ma.6.4 | alexander-macedon philip-macedon macedonia greece elymais persia antiochus-illustrious babylon | What distinguishes the earlier depositor of treasure from the later would-be plunderer?
Alexander, son of Philip the Macedonian and ruler in Greece, is named in the report of riches at Elymais in Persia. Antiochus seeks the treasure, fails when his design becomes known and retreats toward Babylonia. Their connection to one temple gives them different roles. -/
theorem elymais (son : Talmud.Person → Talmud.Person → Prop)
    (origin reign deposits seeks takes retreatsToward : Talmud.Person → Catalog.Entry → Prop)
    (region : Catalog.Entry → Catalog.Entry → Prop)
    (family : son Catalog.«alexander-macedon» Catalog.«philip-macedon» ∧ origin Catalog.«philip-macedon» Catalog.macedonia)
    (king : reign Catalog.«alexander-macedon» Catalog.greece)
    (city : region Catalog.elymais Catalog.persia)
    (wealth : deposits Catalog.«alexander-macedon» Catalog.elymais)
    (attempt : seeks Catalog.«antiochus-illustrious» Catalog.elymais)
    (failure : ¬ takes Catalog.«antiochus-illustrious» Catalog.elymais)
    (flight : retreatsToward Catalog.«antiochus-illustrious» Catalog.babylon) :
    ∃ a b c, a ≠ b ∧ (son a Catalog.«philip-macedon» ∧ origin Catalog.«philip-macedon» Catalog.macedonia) ∧ reign a Catalog.greece ∧ region c Catalog.persia ∧ deposits a c ∧ seeks b c ∧ ¬ takes b c ∧ retreatsToward b Catalog.babylon := by
  exact ⟨_,_,_,by decide,family,king,city,wealth,attempt,failure,flight⟩

/-! 1Ma.6.5 1Ma.6.6 1Ma.6.7 1Ma.6.8 1Ma.6.9 | persia judah lysias-regent jerusalem beth-zur | How does the report from Juda contradict the king’s expectation?
In Persia he hears of the flight of Lysias, the spoils won by the Jews, the cleared altar at Jerusalem and the fortification of the sanctuary and Bethsura. A scheme requiring an undefeated force or an undefended sanctuary is incompatible with those reports. Fear and illness follow. -/
theorem report (hearsOf : Catalog.Entry → Talmud.Person → Prop)
    (fledBeforeHouse : Talmud.Person → Talmud.Person → Prop)
    (walled : Catalog.Entry → Prop)
    (news : hearsOf Catalog.persia Catalog.judah)
    (defeat : fledBeforeHouse Catalog.«lysias-regent» Catalog.judah)
    (works : walled Catalog.jerusalem ∧ walled Catalog.«beth-zur») :
    ∃ h, hearsOf Catalog.persia h ∧ walled Catalog.«beth-zur» ∧ ¬ (¬ fledBeforeHouse Catalog.«lysias-regent» h ∨ ¬ walled Catalog.jerusalem) := by
  exact ⟨_,news,works.2,fun h => h.elim (· defeat) (· works.1)⟩

/-! 1Ma.6.9 1Ma.6.10 1Ma.6.11 1Ma.6.12 1Ma.6.13 | jerusalem judah | What does the dying king himself connect with the floods of sorrow?
His sleeplessness and anxiety lead to a contrast with his former prosperity. He recalls taking treasure in Jerusalem and sending destruction against Juda. Treating the explanation as his own attribution makes the argument about what he acknowledges, with no inference to a universal cause of illness. -/
theorem floods (recallsPlunder attributesPlunder : Catalog.Entry → Prop)
    (recallsHarm attributesHarm : Talmud.Person → Prop)
    (confession : recallsPlunder Catalog.jerusalem ∧ recallsHarm Catalog.judah)
    (account : recallsPlunder Catalog.jerusalem → recallsHarm Catalog.judah → attributesPlunder Catalog.jerusalem ∧ attributesHarm Catalog.judah) :
    ¬ (¬ attributesPlunder Catalog.jerusalem ∨ ¬ attributesHarm Catalog.judah) := by
  grind

/-! 1Ma.6.14 1Ma.6.15 1Ma.6.16 1Ma.6.17 1Ma.6.55 | antiochus-illustrious philip-regent antiochus-eupator lysias-regent | Who receives the dying king’s regalia and who actually installs the young king?
The older Antiochus entrusts Philip with the regalia and his son’s upbringing. After the death in year 149, Lysias installs that son as Eupator. The subject of the installation is the one entrusted to Philip, yet the two officials have different keys. -/
theorem regents (entrusts : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (installs : Talmud.Person → Talmud.Person → Prop)
    (dies : Talmud.Person → Nat)
    (charge : entrusts Catalog.«antiochus-illustrious» Catalog.«philip-regent» Catalog.«antiochus-eupator»)
    (year : dies Catalog.«antiochus-illustrious» = 149)
    (action : installs Catalog.«lysias-regent» Catalog.«antiochus-eupator») :
    ∃ k a b s, k ≠ s ∧ a ≠ b ∧ dies k = 149 ∧ entrusts k a s ∧ installs b s := by
  exact ⟨_,_,_,_,by decide,by decide,year,charge,action⟩

/-! 1Ma.6.16 1Ma.6.18 1Ma.6.19 1Ma.6.20 1Ma.6.21 1Ma.6.22 1Ma.6.23 1Ma.6.24 1Ma.6.25 | antiochus-illustrious machabeus israel | Does the siege after the succession put every Israelite on the same side?
Judas organizes the siege in year 150 against the garrison threatening Israel. Some Israelites join the escapees and invoke service to the former king and injuries from their own people. The change of year from the king’s death is one, and the presence of these petitioners refutes unanimity in support of the siege. -/
theorem petitioners (death siege : Talmud.Person → Nat)
    (ofHouse : Talmud.Person → Nat → Prop)
    (supports : Nat → Talmud.Person → Prop)
    (year : death Catalog.«antiochus-illustrious» = 149)
    (action : siege Catalog.machabeus = 150)
    (party : ∃ p, ofHouse Catalog.israel p ∧ ¬ supports p Catalog.machabeus) :
    siege Catalog.machabeus = death Catalog.«antiochus-illustrious» + 1 ∧ ¬ ∀ p, ofHouse Catalog.israel p → supports p Catalog.machabeus := by
  obtain ⟨p,h,n⟩ := party
  exact ⟨by omega, fun u => n (u p h)⟩

/-! 1Ma.6.26 1Ma.6.27 1Ma.6.28 1Ma.6.29 1Ma.6.30 1Ma.6.31 1Ma.6.32 1Ma.6.33 | jerusalem beth-zur idumea machabeus bethzacharam | What change of position follows the appeal to intervene at Jerusalem and Bethsura?
The appeal is followed by a levy that includes hired troops from the islands of the sea. After the advance through Idumea and the burning of siege engines at Bethsura, Judas leaves the castle and faces the king’s army at Bethzacharam. The position of that meeting differs from each site in the appeal. -/
theorem diversion (appeal march : Catalog.Entry → Catalog.Entry → Prop)
    (faces : Talmud.Person → Catalog.Entry → Prop)
    (islandTroops : Prop)
    (warning : appeal Catalog.jerusalem Catalog.«beth-zur»)
    (arrival : islandTroops ∧ march Catalog.idumea Catalog.«beth-zur»)
    (move : faces Catalog.machabeus Catalog.bethzacharam) :
    ∃ c d, appeal Catalog.jerusalem c ∧ (islandTroops ∧ march Catalog.idumea c) ∧ faces Catalog.machabeus d ∧ d ≠ c ∧ d ≠ Catalog.jerusalem := by
  exact ⟨_,_,warning,arrival,move,by decide⟩

/-! 1Ma.6.30 1Ma.6.34 1Ma.6.35 1Ma.6.36 1Ma.6.37 1Ma.6.38 | india | How many horsemen are left for the wings on the stated distribution?
The account describes thirty-two elephants, each with a tower, fighters and an Indian driver. Five hundred horsemen and a thousand armoured men are assigned to each. Counting those detachments as disjoint leaves four thousand of twenty thousand horsemen for the wings. The text gives no equal division between wings. -/
theorem wings (driverOrigin : Catalog.Entry → Prop)
    (beasts horse leftWing rightWing : Nat)
    (driver : driverOrigin Catalog.india)
    (size : beasts = 32 ∧ horse = 20000)
    (allocation : 500 * beasts + leftWing + rightWing = horse) :
    ∃ r, driverOrigin r ∧ leftWing + rightWing = 4000 ∧ 1000 * beasts = 32000 := by
  exact ⟨_,driver,by omega,by omega⟩

/-! 1Ma.6.39 1Ma.6.40 1Ma.6.41 1Ma.6.42 | machabeus | Does the spectacle of the royal advance imply immunity from loss?
The armour reflects the sun across the mountains and the noise of the ordered ranks alarms the inhabitants. The approach of Judas is followed by six hundred fallen in the opposing force. That loss rules out equating an intimidating display with an unscathed advance. -/
theorem display (approaches : Talmud.Person → Prop)
    (alarms : Prop)
    (loss : Nat)
    (display : alarms)
    (action : approaches Catalog.machabeus)
    (fallen : loss = 600) : ¬ (alarms → approaches Catalog.machabeus → loss = 0) := by
  grind

structure ElephantReport where
    actor : Talmud.Person
    royalHarness : Bool
    thoughtKingPresent : Bool
    beastDied : Bool
    actorDied : Bool
    kingPresent : Bool

def ElephantReport.account (r : ElephantReport) :=
    (r.actor, r.royalHarness, r.thoughtKingPresent, r.beastDied, r.actorDied)

/-! 1Ma.6.43 1Ma.6.44 1Ma.6.45 1Ma.6.46 1Ma.6.47 | eleazar-saura saura | Does killing the elephant prove the king was riding it?
Eleazar son of Saura sees the royal harness and height and supposes the king is there. He kills the animal, dies under it and the force withdraws. Holding the observation, belief and deaths fixed still allows either truth value for the rider’s presence. -/
theorem elephant (p : Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (identified : p = Catalog.«eleazar-saura»)
    (kin : father p = Catalog.saura) :
    ∃ a b : ElephantReport, a.actor = Catalog.«eleazar-saura» ∧ father a.actor = Catalog.saura ∧ a.account = b.account ∧ a.account = (p,true,true,true,true) ∧ a.kingPresent ≠ b.kingPresent := by
  exact ⟨⟨p,true,true,true,true,true⟩,⟨p,true,true,true,true,false⟩,identified,kin,rfl,rfl,show true ≠ false by decide⟩

/-! 1Ma.6.48 1Ma.6.49 1Ma.6.50 1Ma.6.51 1Ma.6.52 1Ma.6.53 1Ma.6.54 | judea jerusalem beth-zur | Which constraint affects both Bethsura and the defenders at the sanctuary?
The campaign against Judea and Jerusalem finds Bethsura short of food in the rest year. A garrison goes in. Despite counter-engines, the sanctuary defenders disperse as the remaining stores run out. The two distinct sites share the shortage even though the outcomes are described differently. -/
theorem shortage (campaign : Catalog.Entry → Catalog.Entry → Prop)
    (short garrison scatter : Catalog.Entry → Prop)
    (advance : campaign Catalog.judea Catalog.jerusalem)
    (town : short Catalog.«beth-zur» ∧ garrison Catalog.«beth-zur»)
    (sanctuary : short Catalog.jerusalem ∧ scatter Catalog.jerusalem) :
    ∃ a b, a ≠ b ∧ campaign Catalog.judea b ∧ (short a ∧ garrison a) ∧ short b ∧ scatter b := by
  exact ⟨_,_,by decide,advance,town,sanctuary⟩

/-! 1Ma.6.55 1Ma.6.56 1Ma.6.57 1Ma.6.58 1Ma.6.59 1Ma.6.60 | lysias-regent philip-regent persia media antiochus-illustrious antiochus-eupator | What urgency beyond dwindling provisions enters the peace proposal?
Lysias hears that Philip has returned from Persia and Media seeking authority under the elder Antiochus’s charge concerning the younger. The need to attend to the kingdom joins supply trouble and the strength of the site. Restoring the people’s laws offers a way to end the siege while the succession remains contested. -/
theorem otherFront (learns : Talmud.Person → Talmud.Person → Prop)
    (returns : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (appoints : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (urgent : Talmud.Person → Prop)
    (news : learns Catalog.«lysias-regent» Catalog.«philip-regent»)
    (army : returns Catalog.«philip-regent» Catalog.persia Catalog.media)
    (claim : appoints Catalog.«antiochus-illustrious» Catalog.«philip-regent» Catalog.«antiochus-eupator»)
    (reason : ∀ p, learns Catalog.«lysias-regent» p → returns p Catalog.persia Catalog.media → appoints Catalog.«antiochus-illustrious» p Catalog.«antiochus-eupator» → urgent Catalog.«lysias-regent») :
    ∃ p, learns Catalog.«lysias-regent» p ∧ urgent Catalog.«lysias-regent» := by
  exact ⟨_,news,reason _ news army claim⟩

/-! 1Ma.6.60 1Ma.6.61 1Ma.6.62 1Ma.6.63 | jerusalem philip-regent antioch | Why does mutual acceptance of terms fail to settle whether they were kept?
The oath is followed by departure from the stronghold. On seeing Sion the king breaks the oath and orders demolition. He then returns to Antioch and fights Philip. Jerusalem is a case where acceptance precedes a breach before the subsequent contest for the capital. -/
theorem oath (oath breach : Catalog.Entry → Nat)
    (fights : Talmud.Person → Catalog.Entry → Nat)
    (sequence : oath Catalog.jerusalem < breach Catalog.jerusalem)
    (returnTrip : breach Catalog.jerusalem < fights Catalog.«philip-regent» Catalog.antioch) :
    ∃ c, oath c + 2 ≤ fights Catalog.«philip-regent» Catalog.antioch := by
  exact ⟨Catalog.jerusalem,by omega⟩

/-! 1Ma.7.1 1Ma.7.2 1Ma.7.3 1Ma.7.4 | demetrius-seleucus seleucus rome antiochus-eupator lysias-regent | Does the accession account require a personal encounter with the two captives?
Demetrius son of Seleucus comes from Rome to a coastal city in year 151. The army seizes Antiochus Eupator and Lysias. The refusal to see them precedes their deaths and the enthronement of Demetrius. The coastal city remains unnamed here. -/
theorem coastalCity (son refuses : Talmud.Person → Talmud.Person → Prop)
    (fromCity : Talmud.Person → Catalog.Entry → Nat)
    (seized slain : Talmud.Person → Prop)
    (kin : son Catalog.«demetrius-seleucus» Catalog.seleucus)
    (journey : fromCity Catalog.«demetrius-seleucus» Catalog.rome = 151)
    (first : seized Catalog.«antiochus-eupator» ∧ refuses Catalog.«demetrius-seleucus» Catalog.«antiochus-eupator» ∧ slain Catalog.«antiochus-eupator»)
    (second : seized Catalog.«lysias-regent» ∧ refuses Catalog.«demetrius-seleucus» Catalog.«lysias-regent» ∧ slain Catalog.«lysias-regent») :
    ∃ k a b, son k Catalog.seleucus ∧ fromCity k Catalog.rome = 151 ∧ a ≠ b ∧ (seized a ∧ refuses k a ∧ slain a) ∧ seized b ∧ refuses k b ∧ slain b := by
  exact ⟨_,_,_,kin,journey,by decide,first,second⟩

/-! 1Ma.7.5 1Ma.7.6 1Ma.7.7 1Ma.7.8 1Ma.7.9 1Ma.7.10 1Ma.7.11 | alcimus israel machabeus bacchides-river judah | Which two appointments answer the accusation against Judas?
Alcimus leads petitioners from Israel and seeks the high priesthood. He gains that office. Bacchides, ruling beyond the great river, is sent to investigate Judas. When they arrive in Juda, their large force makes Judas distrust their words of peace. Office and investigative commission can be tracked separately. -/
theorem accusation (leads accuses examines entersDistrict : Talmud.Person → Talmud.Person → Prop)
    (priest beyondRiver : Talmud.Person → Prop)
    (charge : leads Catalog.alcimus Catalog.israel ∧ accuses Catalog.alcimus Catalog.machabeus)
    (post : priest Catalog.alcimus)
    (envoy : beyondRiver Catalog.«bacchides-river» ∧ examines Catalog.«bacchides-river» Catalog.machabeus)
    (arrival : entersDistrict Catalog.«bacchides-river» Catalog.judah) :
    ∃ a b, a ≠ b ∧ (leads a Catalog.israel ∧ accuses a Catalog.machabeus) ∧ priest a ∧ (beyondRiver b ∧ examines b Catalog.machabeus) ∧ entersDistrict b Catalog.judah := by
  exact ⟨_,_,by decide,charge,post,envoy,arrival⟩

/-! 1Ma.7.12 1Ma.7.13 1Ma.7.14 1Ma.7.15 1Ma.7.16 1Ma.7.17 1Ma.7.18 | assideans alcimus bacchides-river israel aaron jerusalem | Which guarantee fails for the Assideans?
Scribes seek justice from Alcimus and Bacchides. The Assideans of Israel rely on priestly descent from Aaron and a promise of safety. Sixty deaths in one day, interpreted through the lament over Jerusalem, contradict a rule of safety based on that combination. -/
theorem brokenOath (approach among trusts : Catalog.Entry → Talmud.Person → Prop)
    (ancestry : Talmud.Person → Talmud.Person → Prop)
    (promise : Talmud.Person → Catalog.Entry → Prop)
    (loss : Catalog.Entry → Nat)
    (lament : Catalog.Entry → Prop)
    (delegation : approach Catalog.assideans Catalog.alcimus ∧ approach Catalog.assideans Catalog.«bacchides-river»)
    (people : among Catalog.assideans Catalog.israel)
    (ground : ancestry Catalog.alcimus Catalog.aaron ∧ promise Catalog.alcimus Catalog.assideans ∧ trusts Catalog.assideans Catalog.alcimus)
    (deaths : loss Catalog.assideans = 60)
    (citation : lament Catalog.jerusalem) :
    ∃ g, (approach g Catalog.alcimus ∧ approach g Catalog.«bacchides-river») ∧ among g Catalog.israel ∧ lament Catalog.jerusalem ∧ ¬ ∀ p, ancestry p Catalog.aaron → promise p g → trusts g p → loss g = 0 := by
  refine ⟨_,delegation,people,citation,?_⟩
  intro h
  have e := h _ ground.1 ground.2.1 ground.2.2
  omega

/-! 1Ma.7.19 1Ma.7.20 1Ma.7.21 1Ma.7.22 1Ma.7.23 1Ma.7.24 1Ma.7.25 | bacchides-river jerusalem bethzecha alcimus israel machabeus judah | Who first returns to the king and who goes later after losing ground?
Bacchides moves from Jerusalem to Bethzecha, kills fugitives and leaves troops with Alcimus. After the harm done to Israel and Judas’s response in the borders of Juda, Alcimus returns to accuse him. The departure of the first official precedes the second appeal. -/
theorem twoReturns (move : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (leavesWith harmsHouse actsIn : Talmud.Person → Talmud.Person → Prop)
    (goes : Talmud.Person → Nat)
    (intervenes : Talmud.Person → Talmud.Person → Nat)
    (journey : move Catalog.«bacchides-river» Catalog.jerusalem Catalog.bethzecha)
    (charge : leavesWith Catalog.«bacchides-river» Catalog.alcimus)
    (conflict : harmsHouse Catalog.alcimus Catalog.israel ∧ actsIn Catalog.machabeus Catalog.judah)
    (first : goes Catalog.«bacchides-river» < intervenes Catalog.machabeus Catalog.alcimus)
    (second : intervenes Catalog.machabeus Catalog.alcimus < goes Catalog.alcimus) :
    ∃ a b, move a Catalog.jerusalem Catalog.bethzecha ∧ leavesWith a b ∧ (harmsHouse b Catalog.israel ∧ actsIn Catalog.machabeus Catalog.judah) ∧ goes a < goes b := by
  exact ⟨_,_,journey,charge,conflict,by omega⟩

/-! 1Ma.7.26 1Ma.7.27 1Ma.7.28 1Ma.7.29 1Ma.7.30 1Ma.7.31 1Ma.7.32 | nicanor-ma israel jerusalem machabeus capharsalama david | Can a peaceful greeting coexist with a design to seize the other party?
Nicanor comes to Jerusalem under orders against Israel. He exchanges greetings with Judas while seizure is prepared. Discovery ends the meetings and leads to battle near Capharsalama, then flight to the city of David. The greeting alone cannot guarantee good faith. -/
theorem greeting (enemy greets plansSeizure retreatsToQuarterOf : Talmud.Person → Talmud.Person → Prop)
    (visits fights : Talmud.Person → Catalog.Entry → Prop)
    (task : enemy Catalog.«nicanor-ma» Catalog.israel ∧ visits Catalog.«nicanor-ma» Catalog.jerusalem)
    (meeting : greets Catalog.«nicanor-ma» Catalog.machabeus)
    (plot : plansSeizure Catalog.«nicanor-ma» Catalog.machabeus)
    (outcome : fights Catalog.«nicanor-ma» Catalog.capharsalama ∧ retreatsToQuarterOf Catalog.«nicanor-ma» Catalog.david) :
    ∃ a, (enemy a Catalog.israel ∧ visits a Catalog.jerusalem) ∧ (fights a Catalog.capharsalama ∧ retreatsToQuarterOf a Catalog.david) ∧ ¬ ∀ b, greets a b → ¬ plansSeizure a b := by
  exact ⟨_,task,outcome,fun h => h _ meeting plot⟩

/-! 1Ma.7.33 1Ma.7.34 1Ma.7.35 1Ma.7.36 1Ma.7.37 1Ma.7.38 | machabeus nicanor-ma jerusalem | Which two conditions attach to Nicanor’s threat against the house of prayer?
The priests on Sion show offerings for the king. Nicanor demands Judas and his army and threatens burning on a safe return if they are withheld. The priests’ prayer answers the threat. Taken on its own terms the threat can be fulfilled without burning if return fails or delivery takes place. -/
theorem threat (returns delivered : Talmud.Person → Prop)
    (burn : Talmud.Person → Catalog.Entry → Prop) :
    ((¬ delivered Catalog.machabeus → returns Catalog.«nicanor-ma» → burn Catalog.«nicanor-ma» Catalog.jerusalem) ∧ ¬ burn Catalog.«nicanor-ma» Catalog.jerusalem) ↔ ((delivered Catalog.machabeus ∨ ¬ returns Catalog.«nicanor-ma») ∧ ¬ burn Catalog.«nicanor-ma» Catalog.jerusalem) := by
  grind

/-! 1Ma.7.39 1Ma.7.40 1Ma.7.41 1Ma.7.42 | nicanor-ma jerusalem bethoron-pass syria machabeus adarsa sennacherib | Does the prayer at Adarsa give the strength of Nicanor’s Syrian reinforcements?
Nicanor leaves Jerusalem for Bethoron and receives Syrian troops. Judas has three thousand at Adarsa and recalls the loss of 185,000 in Sennacherib’s earlier army. The difference of 182,000 compares two figures in the prayer scene, neither of which counts the new reinforcements. -/
theorem precedent (march : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (aid : Talmud.Person → Catalog.Entry → Prop)
    (camp : Talmud.Person → Catalog.Entry → Nat)
    (earlierLoss : Talmud.Person → Nat)
    (route : march Catalog.«nicanor-ma» Catalog.jerusalem Catalog.«bethoron-pass»)
    (troops : aid Catalog.«nicanor-ma» Catalog.syria)
    (now : camp Catalog.machabeus Catalog.adarsa = 3000)
    (thenCount : earlierLoss Catalog.sennacherib = 185000) :
    ∃ p, march p Catalog.jerusalem Catalog.«bethoron-pass» ∧ aid p Catalog.syria ∧ camp Catalog.machabeus Catalog.adarsa + 182000 = earlierLoss Catalog.sennacherib := by
  exact ⟨_,route,troops,by omega⟩

/-! 1Ma.7.43 1Ma.7.44 1Ma.7.45 1Ma.7.46 1Ma.7.47 | nicanor-ma adazer gezer judea jerusalem | Why does the pursuit involve more than the original pair of armies?
Nicanor falls first and his men flee. The pursuit from Adazer toward Gazara is signalled by trumpets and people from towns of Judea join it. The display of the spoils of victory opposite Jerusalem follows the flight and intervention from the towns. -/
theorem signals (death display : Talmud.Person → Nat)
    (chase : Catalog.Entry → Catalog.Entry → Nat)
    (towns : Catalog.Entry → Nat)
    (shown : Talmud.Person → Catalog.Entry → Prop)
    (first : death Catalog.«nicanor-ma» < chase Catalog.adazer Catalog.gezer)
    (signals : chase Catalog.adazer Catalog.gezer ≤ towns Catalog.judea)
    (later : towns Catalog.judea < display Catalog.«nicanor-ma»)
    (place : shown Catalog.«nicanor-ma» Catalog.jerusalem) :
    ∃ p, shown p Catalog.jerusalem ∧ death p < towns Catalog.judea ∧ chase Catalog.adazer Catalog.gezer < display p := by
  exact ⟨_,place,by omega,by omega⟩

/-! 1Ma.7.43 1Ma.7.47 1Ma.7.48 1Ma.7.49 1Ma.7.50 | nicanor-ma adar judah | What recurs each year after the death of Nicanor?
The people rejoice and the annual observance is fixed to the thirteenth of Adar, the battle date. The immediately following quiet in Juda is explicitly short. A matching anniversary therefore coexists with the end of that interval of peace. -/
theorem adar (battle : Talmud.Person → Catalog.Entry → Nat)
    (annual : Catalog.Entry → Nat)
    (quiet : Talmud.Person → Nat → Prop)
    (day : battle Catalog.«nicanor-ma» Catalog.adar = 13)
    (rule : annual Catalog.adar = 13)
    (brief : ∃ t, ¬ quiet Catalog.judah t) :
    annual Catalog.adar = battle Catalog.«nicanor-ma» Catalog.adar ∧ ¬ ∀ t, quiet Catalog.judah t := by
  grind

end Bible.MachabeesCampaigns
