import Bible.Catalog

namespace Bible.JeremiahDeed

/-! Jer.31.1 Jer.31.2 Jer.31.3 Jer.31.4 Jer.31.5 | israel samaria | What would count as an early harvest in the restored vineyards?
The pledge to the families of Israel leads from rest after the sword to rebuilding and planting on the mountains of Samaria. Once the appointed vintage follows planting, abstaining before that date excludes gathering on the day of planting too. -/
theorem vintage (plants : Talmud.Person → Catalog.Entry → Nat)
    (due : Nat)
    (gathers : Nat → Prop)
    (season : plants Catalog.israel Catalog.samaria < due)
    (rule : ∀ n, n < due → ¬ gathers n) :
    ¬ gathers (plants Catalog.israel Catalog.samaria) ∧ (∀ n, gathers n → plants Catalog.israel Catalog.samaria < n) := by
  grind

/-! Jer.31.6 Jer.31.7 Jer.31.8 Jer.31.9 | ephraim-mount jerusalem gentile israel ephraim | Who can cross in the returning company?
Watchmen on Mount Ephraim call for ascent to Sion. Nations hear the plea for Israel’s remnant, which includes the blind and the lame. The straight route through torrents is promised to the whole company. The designation of Ephraim as firstborn excludes no such traveller. -/
theorem rightWay (calls : Catalog.Entry → Catalog.Entry → Prop)
    (hears : Catalog.Entry → Talmud.Person → Prop)
    (firstborn : Talmud.Person → Prop)
    (returns stumbles impaired : Nat → Prop)
    (summons : calls Catalog.«ephraim-mount» Catalog.jerusalem ∧ hears Catalog.gentile Catalog.israel)
    (kin : firstborn Catalog.ephraim)
    (road : ∀ p, returns p → ¬ stumbles p)
    (company : ∃ p, returns p ∧ impaired p) :
    calls Catalog.«ephraim-mount» Catalog.jerusalem ∧ hears Catalog.gentile Catalog.israel ∧ firstborn Catalog.ephraim ∧ ∃ p, impaired p ∧ ¬ stumbles p := by
  grind

/-! Jer.31.10 Jer.31.11 Jer.31.12 | israel jerusalem | What must remain together when the news is relayed to distant islands?
The one who scattered Israel will gather and guard the flock, having freed Jacob from a stronger hand. The destination is Sion and the company is compared to a watered garden. Losing the identity of the agent would weaken the message. -/
theorem islandNews (scatters gathers keeps : Nat → Talmud.Person → Prop)
    (brings : Nat → Catalog.Entry → Prop)
    (report : ∃ a, scatters a Catalog.israel ∧ gathers a Catalog.israel ∧ keeps a Catalog.israel ∧ brings a Catalog.jerusalem) :
    ∃ a, keeps a Catalog.israel ∧ brings a Catalog.jerusalem ∧ scatters a Catalog.israel ∧ gathers a Catalog.israel := by
  obtain ⟨a,s,g,k,b⟩ := report
  exact ⟨a,k,b,s,g⟩

/-! Jer.31.12 Jer.31.13 Jer.31.14 |  | Can the promise of dancing specify a change of condition without denying earlier sorrow?
The watered garden and abundance are followed by the dance of young and old. Comfort after sorrow requires at least two times if sorrow and joy in this account are mutually exclusive at one instant. -/
theorem dance (sorrow joy : Nat → Prop)
    (a b : Nat)
    (past : sorrow a)
    (future : joy b)
    (separate : ∀ n, sorrow n → ¬ joy n) : a ≠ b := by
  grind

/-! Jer.31.15 Jer.31.16 Jer.31.17 | rachel ramah | Why can a command to cease from tears follow the report of Rachel refusing consolation?
The directory records Rama for the cry rendered on high in English. Rachel’s children are absent at the moment of mourning. The promised return to their own borders locates their presence at another time. The promise can supply a reason for hope without erasing the first report. -/
theorem rachel (cry : Talmud.Person → Catalog.Entry → Nat)
    (present : Talmud.Person → Nat → Prop)
    (home : Nat)
    (loss : ¬ present Catalog.rachel (cry Catalog.rachel Catalog.ramah))
    (hope : present Catalog.rachel home)
    (order : cry Catalog.rachel Catalog.ramah ≤ home) :
    cry Catalog.rachel Catalog.ramah < home := by
  grind

/-! Jer.31.18 Jer.31.19 Jer.31.20 | ephraim | Which steps in Ephraim’s account follow conversion?
The comparison to an untrained calf precedes the plea to be turned. Repentance follows conversion and shame follows instruction. The two ordered pairs provide no order between conversion and instruction by themselves. -/
theorem calf (turned penance taught shame : Talmud.Person → Nat)
    (first : turned Catalog.ephraim < penance Catalog.ephraim)
    (second : taught Catalog.ephraim < shame Catalog.ephraim) :
    ¬ (penance Catalog.ephraim ≤ taught Catalog.ephraim ∧ shame Catalog.ephraim ≤ turned Catalog.ephraim) := by
  omega

/-! Jer.31.21 Jer.31.22 | israel | What practical information does directing the heart to the way supply?
Israel is to mark the road once taken and return to the cities. The following saying addresses the wandering daughter. In a route model the marked sequence can be traversed homeward in reverse without losing the original order for a later journey. -/
theorem roadHome (road : Talmud.Person → List Catalog.Entry) :
    ((road Catalog.israel).reverse).reverse = road Catalog.israel ∧ (road Catalog.israel).reverse.length = (road Catalog.israel).length := by
  simp

/-! Jer.31.23 Jer.31.24 Jer.31.25 Jer.31.26 | israel judah | Does the blessing in Juda exclude either workers of the soil or keepers of flocks?
After the address in the name of Israel’s God the restored towns include both. The promise to fill the hungry covers a worker in either occupation when hungry. The narrator’s waking marks the end of the report. -/
theorem weary (blesses : Talmud.Person → Talmud.Person → Prop)
    (farmer herder hungry filled : Nat → Prop)
    (word : blesses Catalog.israel Catalog.judah)
    (gift : ∀ x, hungry x → filled x) :
    blesses Catalog.israel Catalog.judah ∧ ∀ x, (farmer x ∨ herder x) ∧ hungry x → filled x := by
  grind

/-! Jer.31.27 Jer.31.28 Jer.31.29 Jer.31.30 | israel judah | What change in attribution is expressed by setting aside the proverb about fathers and children?
The watcher who uprooted will plant the two houses. The accompanying account assigns the effect of eating sour grapes to the eater. Giving the child the effect of the father’s act alone would violate a rule requiring the child’s own act. -/
theorem sourGrape (planted : Talmud.Person → Prop)
    (eats affected : Nat → Prop)
    (houses : planted Catalog.israel ∧ planted Catalog.judah)
    (own : ∀ i, affected i → eats i) :
    planted Catalog.israel ∧ planted Catalog.judah ∧ ∀ f c, eats f ∧ ¬ eats c → ¬ affected c := by
  grind

/-! Jer.31.31 Jer.31.32 Jer.31.33 Jer.31.34 | egypt israel judah | Which part of the new covenant is universal within the two houses?
The former covenant is placed at the coming out of Egypt. In the new description the law is written within and knowledge extends from least to greatest. Consequently no neighbour belonging to either named house is an exception to knowing. -/
theorem writing (old : Catalog.Entry → Prop)
    (member : Talmud.Person → Nat → Prop)
    (knows : Nat → Prop)
    (departure : old Catalog.egypt)
    (allKnow : ∀ x, member Catalog.israel x ∨ member Catalog.judah x → knows x) :
    old Catalog.egypt ∧ ¬ ∃ x, (member Catalog.israel x ∨ member Catalog.judah x) ∧ ¬ knows x := by
  grind

/-! Jer.31.35 Jer.31.36 Jer.31.37 | israel | Which inference about Israel follows from the printed condition concerning the sea and the lights?
The sun, moon, stars and roaring sea introduce a conditional about ordinances failing. The next condition joins measuring heaven with searching the foundations. Reading the two implications literally, a retained people excludes a joint success of the latter two feats. This uses contraposition only. -/
theorem ordinances (fail measured searched : Prop)
    (ceases castAway : Talmud.Person → Prop)
    (order : fail → ceases Catalog.israel)
    (test : measured ∧ searched → castAway Catalog.israel) :
    ¬ ceases Catalog.israel ∧ ¬ castAway Catalog.israel → ¬ fail ∧ (¬ measured ∨ ¬ searched) := by
  grind

/-! Jer.31.38 Jer.31.39 Jer.31.40 | tower-of-hananel corner-gate gareb-h1619h goah kidron horse-gate | What features flank the measuring line before and after the hills?
The survey begins with the tower and corner gate, goes on to Gareb and Goatha and reaches the torrent Cedron and horse gate. The city’s promise of permanence follows that circuit. This check retains the order of the named points without giving distances. -/
theorem survey :
    let boundary := [Catalog.«tower-of-hananel»,Catalog.«corner-gate»,Catalog.«gareb-h1619h»,Catalog.goah,Catalog.kidron,Catalog.«horse-gate»]
  boundary.take 2 = [Catalog.«tower-of-hananel»,Catalog.«corner-gate»] ∧ (boundary.drop 2).take 2 = [Catalog.«gareb-h1619h»,Catalog.goah] ∧ boundary.drop 4 = [Catalog.kidron,Catalog.«horse-gate»] := by
  exact ⟨rfl,rfl,rfl⟩

/-! Jer.32.1 Jer.32.2 Jer.32.3 Jer.32.4 Jer.32.5 | zedekiah nebuchadnezzar jeremiah judah babylon jerusalem chaldea | What does the date of the imprisonment imply about the two regnal counters?
Jeremias is held by Sedecias of Juda while Babylon besieges Jerusalem. Sedecias’s tenth year is Nabuchodonosor’s eighteenth. Counting in equal units from the start of each reign gives an offset of eight. The unsuccessful fight with the Chaldeans belongs to the prediction. -/
theorem prison (starts : Talmud.Person → Nat)
    (held : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (siege : Catalog.Entry → Catalog.Entry → Prop)
    (defeatBy : Catalog.Entry → Prop)
    (date : starts Catalog.zedekiah + 10 = starts Catalog.nebuchadnezzar + 18)
    (setting : held Catalog.zedekiah Catalog.jeremiah Catalog.judah ∧ siege Catalog.babylon Catalog.jerusalem)
    (oracle : defeatBy Catalog.chaldea) :
    starts Catalog.zedekiah = starts Catalog.nebuchadnezzar + 8 ∧ held Catalog.zedekiah Catalog.jeremiah Catalog.judah ∧ siege Catalog.babylon Catalog.jerusalem ∧ defeatBy Catalog.chaldea := by
  grind

/-! Jer.32.6 Jer.32.7 Jer.32.8 | hanamel jeremiah anathoth benjamin shallum-h7967r hilkiah-h2518m father-of-hilkiah | Which part of the kinship index is an inference beyond the name on the offer?
Hanameel son of Sellum offers Jeremias the field in Anathoth in Benjamin. The index supplies an unnamed common ancestor for the two fathers. On that family tree both lines reach the same grandparent. The offer itself does not supply a personal name for that ancestor. -/
theorem kinsman (father : Talmud.Person → Talmud.Person)
    (offer : Talmud.Person → Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (word : offer Catalog.hanamel Catalog.jeremiah Catalog.anathoth Catalog.benjamin)
    (seller : father Catalog.hanamel = Catalog.«shallum-h7967r»)
    (prophet : father Catalog.jeremiah = Catalog.«hilkiah-h2518m»)
    (tree : father Catalog.«shallum-h7967r» = Catalog.«father-of-hilkiah» ∧ father Catalog.«hilkiah-h2518m» = Catalog.«father-of-hilkiah») :
    offer Catalog.hanamel Catalog.jeremiah Catalog.anathoth Catalog.benjamin ∧ father (father Catalog.hanamel) = father (father Catalog.jeremiah) := by
  grind

/-! Jer.32.8 Jer.32.9 Jer.32.10 | hanamel anathoth | When can the price be expressed as seventeen identical units of silver?
The Douay payment for Hanameel’s field in Anathoth is seven staters and ten pieces. With both quantities valued in one scale, calling this seventeen pieces is exact if and only if a stater and a piece have equal value. The record of weighing and sealing supplies no exchange rate. -/
theorem price (stater piece : Nat)
    (price : Talmud.Person → Catalog.Entry → Nat)
    (paid : price Catalog.hanamel Catalog.anathoth = 7 * stater + 10 * piece) :
    price Catalog.hanamel Catalog.anathoth = 17 * piece ↔ stater = piece := by
  omega

/-! Jer.32.10 Jer.32.11 Jer.32.12 Jer.32.13 Jer.32.14 | baruch neriah mahseiah israel hanamel judah | Which two documents go to Baruch and who sees the handover?
The sealed and open writings are put in an earthen vessel for long preservation. Baruch son of Neri son of Maasias receives them before Hanameel, subscribers and Jews in the court. The instructions in Israel’s name distinguish custodian from witness. -/
theorem custody :
    let keeper := (Catalog.baruch,Catalog.neriah,Catalog.mahseiah)
  let archive := (Catalog.israel, keeper, [true,false], (Catalog.hanamel,Catalog.judah))
  archive.2.1.1 = Catalog.baruch ∧ archive.2.2.1.length = 2 ∧ archive.2.2.2.1.slug ≠ archive.2.1.1.slug := by
  decide

/-! Jer.32.14 Jer.32.15 Jer.32.16 Jer.32.17 Jer.32.18 Jer.32.19 | israel baruch neriah | Is the question about buying a field raised before or after delivery?
The deed is entrusted to Baruch son of Neri with a promise of future purchases to Israel. The prayer to the maker and judge of all follows this handover. Any witnessing required before delivery must therefore precede the prayer. -/
theorem prayer (delivery : Talmud.Person → Talmud.Person → Nat)
    (purchase : Talmud.Person → Prop)
    (witness prayer : Nat)
    (promise : purchase Catalog.israel)
    (ordered : witness ≤ delivery Catalog.baruch Catalog.neriah ∧ delivery Catalog.baruch Catalog.neriah < prayer) :
    purchase Catalog.israel ∧ witness < prayer := by
  grind

/-! Jer.32.20 Jer.32.21 Jer.32.22 Jer.32.23 Jer.32.24 Jer.32.25 | israel egypt chaldea | Why does the command to buy seem surprising in the prayer?
Israel came out of Egypt, possessed the promised land and disobeyed. Present siege works point to the Chaldeans taking the city. Yet the field purchase is commanded in that situation. The command cannot require present freedom from the threat of conquest. -/
theorem possession (came : Talmud.Person → Catalog.Entry → Prop)
    (threat : Catalog.Entry → Prop)
    (buy : Prop)
    (past : came Catalog.israel Catalog.egypt)
    (present : threat Catalog.chaldea ∧ buy) :
    came Catalog.israel Catalog.egypt ∧ ¬ (buy → ¬ threat Catalog.chaldea) := by
  grind

/-! Jer.32.26 Jer.32.27 Jer.32.28 Jer.32.29 | jeremiah nebuchadnezzar babylon chaldea | Does the answer to the purchaser retract the siege prediction?
The reply to Jeremias invokes power over all flesh and again announces delivery to Nabuchodonosor of Babylon and entry by the Chaldeans. The purchase and that announcement are affirmed together, contrary to a proposed incompatibility. -/
theorem reply (buys : Talmud.Person → Prop)
    (takes : Talmud.Person → Catalog.Entry → Prop)
    (enters : Catalog.Entry → Prop)
    (transaction : buys Catalog.jeremiah)
    (reply : takes Catalog.nebuchadnezzar Catalog.babylon ∧ enters Catalog.chaldea) :
    ¬ (buys Catalog.jeremiah → ¬ takes Catalog.nebuchadnezzar Catalog.babylon ∨ ¬ enters Catalog.chaldea) := by
  grind

/-! Jer.32.30 Jer.32.31 Jer.32.32 Jer.32.33 Jer.32.34 Jer.32.35 | israel jerusalem judah topheth | Why is the conduct in the valley counted against the people?
Charges against Israel and Juda in Jerusalem include ignoring instruction, defiling the house and setting up high places. The last act at Topheth is explicitly disclaimed as a command. The existence of an installation cannot prove authorization. -/
theorem uncommanded (charged did ordered : Talmud.Person → Catalog.Entry → Prop)
    (charges : charged Catalog.israel Catalog.jerusalem ∧ charged Catalog.judah Catalog.jerusalem)
    (valley : did Catalog.judah Catalog.topheth ∧ ¬ ordered Catalog.judah Catalog.topheth) :
    charged Catalog.israel Catalog.jerusalem ∧ charged Catalog.judah Catalog.jerusalem ∧ ¬ ∀ p c, did p c → ordered p c := by
  grind

/-! Jer.32.36 Jer.32.37 Jer.32.38 Jer.32.39 Jer.32.40 Jer.32.41 Jer.32.42 | babylon israel | Does gathering from many lands require many future ways?
The answer to the report of delivery to Babylon promises Israel a common heart and way, continuing through the covenant. People gathered from different places can agree in the way given them without erasing their distinct origins. -/
theorem oneHeart (land : Nat → Catalog.Entry)
    (way : Nat → Nat)
    (belongs : Talmud.Person → Nat → Prop)
    (a b : Nat)
    (different : land a = Catalog.babylon ∧ land b ≠ Catalog.babylon)
    (both : belongs Catalog.israel a ∧ belongs Catalog.israel b)
    (one : ∀ x y, belongs Catalog.israel x → belongs Catalog.israel y → way x = way y) :
    a ≠ b ∧ way a = way b := by
  grind

/-! Jer.32.42 Jer.32.43 Jer.32.44 | chaldea benjamin jerusalem judah shephelah negeb | How wide is the promise that fields will be bought again?
A land said to be delivered to the Chaldeans will see money paid, deeds witnessed and sealed across Benjamin, Jerusalem, Juda, the plain and the south. The last two districts are covered even without supplying names of individual buyers. -/
theorem deeds (given : Catalog.Entry → Prop)
    (sale : String → Nat → Prop)
    (present : given Catalog.chaldea)
    (future : ∀ c ∈ [Catalog.benjamin.slug,Catalog.jerusalem.slug,Catalog.judah.slug,Catalog.shephelah.slug,Catalog.negeb.slug], ∃ n, sale c n) :
    given Catalog.chaldea ∧ (∃ n, sale Catalog.shephelah.slug n) ∧ ∃ m, sale Catalog.negeb.slug m := by
  exact ⟨present,future _ (by simp),future _ (by simp)⟩

/-! Jer.33.1 Jer.33.2 Jer.33.3 | jeremiah | What distinguishes the second word from a release order?
Jeremias is still in the court of the prison when invited to call and receive an answer. Two distinct messages can fall before the same release. The second message then witnesses continued custody after the first. -/
theorem second (first next free : Talmud.Person → Nat)
    (second : first Catalog.jeremiah < next Catalog.jeremiah)
    (inside : next Catalog.jeremiah < free Catalog.jeremiah) :
    first Catalog.jeremiah + 2 ≤ free Catalog.jeremiah := by
  omega

/-! Jer.33.4 Jer.33.5 Jer.33.6 Jer.33.7 Jer.33.8 Jer.33.9 | chaldea jerusalem judah israel | Does the promise to rebuild concern different houses from those brought low in the fighting?
The answer names the houses of Juda during the fight with the Chaldeans, then healing and restoration for both Juda and Israel. Even holding Jerusalem fixed, damage and renewal fit an account with two times. -/
theorem houses (ruined rebuilt : Catalog.Entry → Talmud.Person → Nat)
    (attack : Catalog.Entry → Nat)
    (order : attack Catalog.chaldea ≤ ruined Catalog.jerusalem Catalog.judah)
    (repair : ruined Catalog.jerusalem Catalog.judah < rebuilt Catalog.jerusalem Catalog.judah)
    (both : rebuilt Catalog.jerusalem Catalog.judah = rebuilt Catalog.jerusalem Catalog.israel) :
    attack Catalog.chaldea < rebuilt Catalog.jerusalem Catalog.israel := by
  omega

/-! Jer.33.10 Jer.33.11 Jer.33.12 Jer.33.13 | benjamin shephelah negeb judah jerusalem | What does the hand of the counter signify in a formerly silent region?
Along with renewed wedding voices in Juda and Jerusalem there are again shepherds making flocks pass under the counting hand. A single positive tally in Benjamin, the plain or the south disproves an empty inventory across all the listed regions. -/
theorem counter (count : String → Nat)
    (flock : 0 < count Catalog.benjamin.slug ∨ 0 < count Catalog.shephelah.slug ∨ 0 < count Catalog.negeb.slug) :
    ¬ (∀ r ∈ [Catalog.judah.slug,Catalog.jerusalem.slug,Catalog.benjamin.slug,Catalog.shephelah.slug,Catalog.negeb.slug], count r = 0) := by
  simp
  omega

/-! Jer.33.14 Jer.33.15 Jer.33.16 Jer.33.17 Jer.33.18 | jerusalem judah david israel levi | How many continued lines of service does the pledge require?
The promise to Israel and Juda of a just branch and security in Jerusalem proceeds to David’s throne and Levitical offerings. For any date it supplies a bearer for each office without requiring the same individual to hold both. -/
theorem offices (secure : Catalog.Entry → Talmud.Person → Prop)
    (king : Talmud.Person → Talmud.Person → Nat → Nat → Prop)
    (serves : Talmud.Person → Nat → Nat → Prop)
    (city : secure Catalog.jerusalem Catalog.judah)
    (royal : ∀ t, ∃ k, king Catalog.david Catalog.israel t k)
    (priests : ∀ t, ∃ p, serves Catalog.levi t p) :
    secure Catalog.jerusalem Catalog.judah ∧ ∀ t, ∃ k p, king Catalog.david Catalog.israel t k ∧ serves Catalog.levi t p := by
  refine ⟨city,?_⟩
  intro t
  obtain ⟨k,h⟩ := royal t
  obtain ⟨p,g⟩ := priests t
  exact ⟨k,p,h,g⟩

/-! Jer.33.19 Jer.33.20 Jer.33.21 Jer.33.22 | jeremiah david levi | Does the comparison with stars and sea sand supply a common finite ceiling?
Jeremias is told of the covenant of day and night and the multiplication of David’s line and the Levites. Reading the image as surpassing any proposed finite count, no single proposed bound works for both. This is a conditional interpretation of the comparison. -/
theorem sand (hears : Talmud.Person → Prop)
    (size : Talmud.Person → Nat → Nat)
    (message : hears Catalog.jeremiah)
    (growth : ∀ n, ∃ t, n < size Catalog.david t ∧ n < size Catalog.levi t) :
    hears Catalog.jeremiah ∧ ¬ ∃ b, ∀ t, size Catalog.david t ≤ b ∨ size Catalog.levi t ≤ b := by
  refine ⟨message,?_⟩
  rintro ⟨b,all⟩
  obtain ⟨t,h,g⟩ := growth b
  have lim := all t
  omega

/-! Jer.33.23 Jer.33.24 Jer.33.25 Jer.33.26 | jeremiah abraham isaac israel david | Whose descendants serve as rulers and whose descendants are ruled?
The report of rejection is answered by a promise of return and mercy. In the wording addressed to Jeremias, David identifies the line of rulers. Abraham, Isaac and Jacob identify those over whom they rule. The two positions in that relation should remain ordered. -/
theorem lineage (heard : Talmud.Person → Prop)
    (rules : Talmud.Person → Talmud.Person → Prop)
    (message : heard Catalog.jeremiah)
    (line : ∀ p ∈ [Catalog.abraham,Catalog.isaac,Catalog.israel], rules Catalog.david p) :
    heard Catalog.jeremiah ∧ rules Catalog.david Catalog.abraham ∧ rules Catalog.david Catalog.isaac ∧ rules Catalog.david Catalog.israel := by
  exact ⟨message,line _ (by simp),line _ (by simp),line _ (by simp)⟩

end Bible.JeremiahDeed
