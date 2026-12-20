import Bible.Catalog

namespace Bible.TwoKingsJehu

-- The prices Eliseus foretold for the morrow at the gate of Samaria (7:1, 7:16).
def flourForSicle : Nat := 1
def barleyForSicle : Nat := 2

-- Jehu’s messengers: sent and returned (9:17–20).
def riders : List (Nat × Bool) := [(1, false), (2, false)]

/-! 2Ki.7.1 2Ki.7.2 2Ki.7.16 | elisha samaria | What did Eliseus foretell?
Eliseus predicts a bushel of fine flour or two bushels of barley for the same stater at the gate of Samaria. The report after the flight gives the same two quantities. -/
theorem prices (prediction : Talmud.Person → Catalog.Entry → Nat × Nat)
    (sale : Catalog.Entry → Nat × Nat)
    (word : prediction Catalog.elisha Catalog.samaria = (flourForSicle,barleyForSicle))
    (market : sale Catalog.samaria = (1,2)) :
    prediction Catalog.elisha Catalog.samaria = sale Catalog.samaria ∧ (sale Catalog.samaria).2 = 2 * (sale Catalog.samaria).1 := by
  rw [word,market]
  decide

/-! 2Ki.7.3 2Ki.7.4 2Ki.7.5 2Ki.7.6 2Ki.7.7 2Ki.7.8 | syria israel heth egypt | Why did the Syrians flee?
The Syrians hear a noise and think Israel has hired the kings of the Hethites and the Egyptians. They abandon the camp. The report of what they believed gives no independent confirmation of the supposed allies. -/
theorem fled (believe : Catalog.Entry → Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (leftCamp : Catalog.Entry → Prop)
    (fear : believe Catalog.syria Catalog.israel = [.inl Catalog.heth,.inr Catalog.egypt])
    (flight : leftCamp Catalog.syria) :
    (believe Catalog.syria Catalog.israel).Nodup ∧ (believe Catalog.syria Catalog.israel).length = 2 ∧ leftCamp Catalog.syria := by
  rw [fear]
  exact ⟨by decide,rfl,flight⟩

/-! 2Ki.7.9 2Ki.7.10 2Ki.7.11 | syria | Why did the lepers tell?
The men decide to report the abandoned Syrian camp before morning. Their argument makes silence until daylight culpable. They report the news to the gatekeepers. -/
theorem goodTidings (empty : Catalog.Entry → Prop)
    (wait tell guilty : Prop)
    (camp : empty Catalog.syria)
    (warning : empty Catalog.syria → wait → guilty)
    (choice : ¬ wait → tell) :
    ¬ guilty → tell := by
  grind

/-! 2Ki.7.12 2Ki.7.13 2Ki.7.14 2Ki.7.15 2Ki.7.16 | israel syria jordan | Was the camp a stratagem?
The king of Israel suspects a trap. Five remaining horses are mentioned in the proposal. Douay says two are brought. The search follows the discarded goods as far as the Jordan, and the Syrian camp is then plundered. -/
theorem noStratagem (sends : Talmud.Person → Nat)
    (trace : Catalog.Entry → Catalog.Entry)
    (available : Nat)
    (proposal : available = 5)
    (actual : sends Catalog.israel = 2)
    (road : trace Catalog.syria = Catalog.jordan) :
    trace Catalog.syria = Catalog.jordan ∧ sends Catalog.israel < available ∧ available - sends Catalog.israel = 3 := by
  grind

/-! 2Ki.7.17 2Ki.7.18 2Ki.7.19 2Ki.7.20 | samaria | What became of the lord who doubted?
The officer at the gate of Samaria sees the new prices but is trampled. The prediction distinguishes seeing the food from eating it. -/
theorem sawNotAte (sees eats : Catalog.Entry → Prop)
    (report : sees Catalog.samaria ∧ ¬ eats Catalog.samaria) :
    ¬ ∀ place, sees place → eats place := by
  exact fun rule => report.2 (rule _ report.1)

/-! 2Ki.8.1 2Ki.8.2 2Ki.8.3 2Ki.8.4 2Ki.8.5 2Ki.8.6 | elisha woman-shunem philistia gehazi | Was the Sunamitess’ land restored?
The woman whose son Eliseus restored lives in Philistia for seven years. Giezi recognizes her before the king. The order includes the revenues since her departure as well as the land itself. -/
theorem restored (lives : Talmud.Person → Catalog.Entry)
    (away : Talmud.Person → Nat)
    (helped recognizes : Talmud.Person → Talmud.Person → Prop)
    (order : Talmud.Person → List String)
    (child : helped Catalog.elisha Catalog.«woman-shunem»)
    (absence : lives Catalog.«woman-shunem» = Catalog.philistia ∧ away Catalog.«woman-shunem» = 7)
    (witness : recognizes Catalog.gehazi Catalog.«woman-shunem»)
    (decree : order Catalog.«woman-shunem» = ["land","revenues"]) :
    ∃ p, helped Catalog.elisha p ∧ lives p = Catalog.philistia ∧ away p = 7 ∧ recognizes Catalog.gehazi p ∧ "revenues" ∈ order p ∧ order p ≠ ["land"] := by
  refine ⟨_,child,absence.1,absence.2,witness,?_,?_⟩ <;> rw [decree] <;> decide

/-! 2Ki.8.7 2Ki.8.8 2Ki.8.9 2Ki.8.10 | syria ben-hadad-h1130h elisha hazael damascus | What did Hazael bring?
Benadad of Syria sends Hazael to Eliseus with forty camel loads of goods from Damascus. The answer about recovering from the illness is distinct from what Eliseus has seen about the king’s death. -/
theorem fortyCamels (king : Catalog.Entry → Talmud.Person)
    (sent : Talmud.Person → Talmud.Person → Talmud.Person)
    (loads : Talmud.Person → Catalog.Entry → Nat)
    (recovery death : Talmud.Person → Prop)
    (court : king Catalog.syria = Catalog.«ben-hadad-h1130h»)
    (envoy : sent Catalog.«ben-hadad-h1130h» Catalog.elisha = Catalog.hazael)
    (offering : loads Catalog.hazael Catalog.damascus = 40)
    (message : recovery Catalog.«ben-hadad-h1130h» ∧ death Catalog.«ben-hadad-h1130h») :
    loads (sent (king Catalog.syria) Catalog.elisha) Catalog.damascus = 40 ∧ ¬ ∀ p, recovery p → ¬ death p := by
  rw [court,envoy]
  exact ⟨offering,fun all => all _ message.1 message.2⟩

/-! 2Ki.8.11 2Ki.8.12 2Ki.8.13 2Ki.8.14 2Ki.8.15 | elisha hazael israel syria | Why did Eliseus weep?
Eliseus weeps over the harm he foresees for Israel. The man he identifies as a future king of Syria is the man who succeeds after the wet cloth is spread over the king’s face. -/
theorem wept (foresees : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (names : Talmud.Person → Catalog.Entry → Talmud.Person)
    (successor : Catalog.Entry → Talmud.Person)
    (sorrow : foresees Catalog.elisha Catalog.hazael Catalog.israel)
    (word : names Catalog.elisha Catalog.syria = Catalog.hazael)
    (result : successor Catalog.syria = Catalog.hazael) :
    names Catalog.elisha Catalog.syria = successor Catalog.syria ∧ foresees Catalog.elisha (successor Catalog.syria) Catalog.israel := by
  grind

/-! 2Ki.8.16 2Ki.8.17 2Ki.8.18 2Ki.8.19 | israel joram ahab judah jehoram jehoshaphat jerusalem david | Why was Juda not destroyed?
The two kings called Joram have different fathers. The son of Josaphat rules Juda for eight years in Jerusalem. The passage recalls the promise of a lamp to David. -/
theorem lamp (king father : Talmud.Person → Talmud.Person)
    (years : Talmud.Person → Catalog.Entry → Nat)
    (promise : Talmud.Person → Talmud.Person → Prop)
    (north : king Catalog.israel = Catalog.joram ∧ father Catalog.joram = Catalog.ahab)
    (south : king Catalog.judah = Catalog.jehoram ∧ father Catalog.jehoram = Catalog.jehoshaphat)
    (span : years Catalog.jehoram Catalog.jerusalem = 8)
    (lamp : promise Catalog.david Catalog.judah) :
    father (king Catalog.israel) ≠ father (king Catalog.judah) ∧ years (king Catalog.judah) Catalog.jerusalem = 8 ∧ promise Catalog.david Catalog.judah := by
  rw [north.1,south.1,north.2,south.2]
  exact ⟨by decide,span,lamp⟩

/-! 2Ki.8.20 2Ki.8.21 2Ki.8.22 2Ki.8.23 2Ki.8.24 | edom judah libnah jehoram zair david ahaziah | Who revolted under Joram?
Edom and Lobna revolt from Juda. Seira is the place of Joram’s campaign. The notice closes with his burial in David’s city and the accession of Ochozias. -/
theorem revolted (revolt : Catalog.Entry → Talmud.Person → Prop)
    (atWar : Talmud.Person → Catalog.Entry)
    (burial nextKing : Talmud.Person → Talmud.Person)
    (unrest : revolt Catalog.edom Catalog.judah ∧ revolt Catalog.libnah Catalog.judah)
    (campaign : atWar Catalog.jehoram = Catalog.zair)
    (endLife : burial Catalog.jehoram = Catalog.david ∧ nextKing Catalog.jehoram = Catalog.ahaziah) :
    (∀ site ∈ [Catalog.edom,Catalog.libnah], revolt site Catalog.judah) ∧ atWar Catalog.jehoram ≠ Catalog.libnah ∧ burial Catalog.jehoram = Catalog.david ∧ nextKing Catalog.jehoram = Catalog.ahaziah := by
  rw [campaign]
  exact ⟨by simp [unrest.1,unrest.2],by decide,endLife⟩

/-! 2Ki.8.25 2Ki.8.26 2Ki.8.27 2Ki.8.28 2Ki.8.29 | israel joram ahab judah ahaziah jehoram athaliah omri jerusalem syria hazael ramoth gilead jezreel | How long did Ochozias reign?
Ochozias son of Joram of Juda reigns one year. His mother is Athalia of Amri’s line. He joins Joram son of Achab against Hazael at Ramoth Galaad and visits the wounded king at Jezrahel. -/
theorem oneYear (king father mother : Talmud.Person → Talmud.Person)
    (line : Talmud.Person → Talmud.Person)
    (years : Talmud.Person → Catalog.Entry → Nat)
    (enemy : Catalog.Entry → Talmud.Person)
    (site : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (visit : Talmud.Person → Talmud.Person → Catalog.Entry)
    (north : king Catalog.israel = Catalog.joram ∧ father Catalog.joram = Catalog.ahab)
    (south : king Catalog.judah = Catalog.ahaziah ∧ father Catalog.ahaziah = Catalog.jehoram)
    (birth : mother Catalog.ahaziah = Catalog.athaliah ∧ line Catalog.athaliah = Catalog.omri)
    (reign : years Catalog.ahaziah Catalog.jerusalem = 1)
    (war : enemy Catalog.syria = Catalog.hazael ∧ site Catalog.joram Catalog.hazael = (Catalog.ramoth,Catalog.gilead))
    (recovery : visit Catalog.ahaziah Catalog.joram = Catalog.jezreel) :
    father (king Catalog.israel) ≠ father (king Catalog.judah) ∧ line (mother (king Catalog.judah)) = Catalog.omri ∧ years (king Catalog.judah) Catalog.jerusalem = 1 ∧ (site (king Catalog.israel) (enemy Catalog.syria)).1 ≠ visit (king Catalog.judah) (king Catalog.israel) := by
  rw [north.1,south.1,north.2,south.2,birth.1,birth.2,reign,war.1,war.2,recovery]
  decide

/-! 2Ki.9.1 2Ki.9.2 2Ki.9.3 2Ki.9.4 2Ki.9.5 2Ki.9.6 | elisha ramoth gilead jehu jehoshaphat-h3092j nimshi israel | How was Jehu anointed?
Eliseus sends a disciple to Ramoth Galaad. Jehu is identified by two generations, Josaphat and Namsi. The anointing in the inner chamber is for the throne of Israel. -/
theorem anointed (father : Talmud.Person → Talmud.Person)
    (dispatch : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (anointed : Talmud.Person → Talmud.Person → Prop)
    (order : dispatch Catalog.elisha = (Catalog.ramoth,Catalog.gilead))
    (line : father Catalog.jehu = Catalog.«jehoshaphat-h3092j» ∧ father Catalog.«jehoshaphat-h3092j» = Catalog.nimshi)
    (office : anointed Catalog.jehu Catalog.israel) :
    dispatch Catalog.elisha = (Catalog.ramoth,Catalog.gilead) ∧ ∃ p, father (father p) = Catalog.nimshi ∧ anointed p Catalog.israel := by
  exact ⟨order,Catalog.jehu,by rw [line.1,line.2],office⟩

/-! 2Ki.9.7 2Ki.9.8 2Ki.9.9 2Ki.9.10 | jeroboam nebat baasha ahijah-h0281i ahab israel jezebel jezreel | What was Jehu to do?
The commission compares the house of Achab in Israel with the houses of Jeroboam son of Nabat and Baasa son of Ahias. The sentence about Jezabel specifies the field of Jezrahel. -/
theorem likeHouses (father : Talmud.Person → Talmud.Person)
    (fate : Talmud.Person → Talmud.Person → Nat)
    (field : Talmud.Person → Catalog.Entry)
    (line : father Catalog.jeroboam = Catalog.nebat ∧ father Catalog.baasha = Catalog.«ahijah-h0281i»)
    (one : fate Catalog.ahab Catalog.israel = fate Catalog.jeroboam Catalog.israel)
    (two : fate Catalog.ahab Catalog.israel = fate Catalog.baasha Catalog.israel)
    (word : field Catalog.jezebel = Catalog.jezreel) :
    father Catalog.jeroboam ≠ father Catalog.baasha ∧ fate Catalog.jeroboam Catalog.israel = fate Catalog.baasha Catalog.israel ∧ field Catalog.jezebel = Catalog.jezreel := by
  rw [line.1,line.2]
  exact ⟨by decide,one.symm.trans two,word⟩

/-! 2Ki.9.11 2Ki.9.12 2Ki.9.13 | jehu israel | What did the captains do?
The captains lay their garments under Jehu. The trumpet and the proclamation follow the private anointing as king of Israel. -/
theorem garments (anoint garments announce : Talmud.Person → Talmud.Person → Nat)
    (first : anoint Catalog.jehu Catalog.israel < garments Catalog.jehu Catalog.israel)
    (second : garments Catalog.jehu Catalog.israel < announce Catalog.jehu Catalog.israel) :
    anoint Catalog.jehu Catalog.israel < announce Catalog.jehu Catalog.israel := by
  exact Nat.lt_trans first second

/-! 2Ki.9.14 2Ki.9.15 2Ki.9.16 2Ki.9.17 2Ki.9.18 2Ki.9.19 2Ki.9.20 | jehu jehoshaphat-h3092j nimshi israel joram judah ahaziah syria hazael ramoth gilead jezreel | How did the watchman know Jehu?
Joram of Israel is recovering at Jezrahel after the fighting with Hazael at Ramoth Galaad. Ochozias of Juda visits him. Neither rider returns. The watchman recognizes Jehu by his driving. The earlier notice names his father and grandfather. -/
theorem furiously (king father : Talmud.Person → Talmud.Person)
    (kingOf : Catalog.Entry → Talmud.Person)
    (wounded : Talmud.Person → Talmud.Person → Catalog.Entry × Catalog.Entry)
    (visits : Talmud.Person → Talmud.Person → Catalog.Entry)
    (driver : Talmud.Person)
    (line : father Catalog.jehu = Catalog.«jehoshaphat-h3092j» ∧ father Catalog.«jehoshaphat-h3092j» = Catalog.nimshi)
    (royal : king Catalog.israel = Catalog.joram ∧ king Catalog.judah = Catalog.ahaziah)
    (war : kingOf Catalog.syria = Catalog.hazael ∧ wounded Catalog.joram Catalog.hazael = (Catalog.ramoth,Catalog.gilead))
    (guest : visits Catalog.ahaziah Catalog.joram = Catalog.jezreel)
    (recognized : driver = Catalog.jehu) :
    father (father driver) = Catalog.nimshi ∧ (wounded (king Catalog.israel) (kingOf Catalog.syria)).1 ≠ visits (king Catalog.judah) (king Catalog.israel) ∧ (riders.filter (·.2)).length = 0 := by
  rw [recognized,line.1,line.2,royal.1,royal.2,war.1,war.2,guest]
  decide

/-! 2Ki.9.21 2Ki.9.22 2Ki.9.23 2Ki.9.24 2Ki.9.25 2Ki.9.26 | israel joram judah ahaziah ahab jezebel naboth jezreel jehu bidkar | What peace could there be?
Joram and Ochozias meet Jehu in Naboth’s field. Jehu names Jezabel in his answer to Joram and reminds Badacer of the word against Achab. The command to cast the body there connects father and son in the same field. -/
theorem noPeace (king father mother : Talmud.Person → Talmud.Person)
    (field : Talmud.Person → Catalog.Entry)
    (orders : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (meets : Talmud.Person → Talmud.Person → Catalog.Entry)
    (royal : king Catalog.israel = Catalog.joram ∧ king Catalog.judah = Catalog.ahaziah)
    (line : father Catalog.joram = Catalog.ahab ∧ mother Catalog.joram = Catalog.jezebel)
    (site : field Catalog.naboth = Catalog.jezreel)
    (meeting : meets Catalog.joram Catalog.ahaziah = field Catalog.naboth)
    (command : orders Catalog.jehu Catalog.bidkar Catalog.joram = Catalog.jezreel) :
    father (king Catalog.israel) = Catalog.ahab ∧ mother (king Catalog.israel) = Catalog.jezebel ∧ meets (king Catalog.israel) (king Catalog.judah) = orders Catalog.jehu Catalog.bidkar (king Catalog.israel) := by
  rw [royal.1,royal.2,meeting,site,command]
  exact ⟨line.1,line.2,rfl⟩

/-! 2Ki.8.25 2Ki.9.27 2Ki.9.28 2Ki.9.29 | judah ahaziah joram ahab jehu beth-haggan gur megiddo ibleam david jerusalem | Where did Ochozias die?
Jehu pursues Ochozias on the road by the garden house. He is wounded at the ascent of Gaver near Jeblaam, dies at Mageddo and is buried at Jerusalem. The accession notices give the twelfth and eleventh years of Joram son of Achab respectively. -/
theorem mageddo (king father : Talmud.Person → Talmud.Person)
    (chase : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (near : Catalog.Entry → Catalog.Entry)
    (burial : Talmud.Person → Catalog.Entry)
    (date : Bool → Talmud.Person → Talmud.Person → Nat)
    (royal : king Catalog.judah = Catalog.ahaziah ∧ father Catalog.joram = Catalog.ahab)
    (route : chase Catalog.jehu Catalog.ahaziah = [Catalog.«beth-haggan»,Catalog.gur,Catalog.megiddo])
    (hill : near Catalog.gur = Catalog.ibleam)
    (city : burial Catalog.ahaziah = burial Catalog.david ∧ burial Catalog.david = Catalog.jerusalem)
    (first : date false Catalog.ahaziah Catalog.joram = 12)
    (later : date true Catalog.ahaziah Catalog.joram = 11) :
    near Catalog.gur = Catalog.ibleam ∧ (chase Catalog.jehu (king Catalog.judah)).getLast? = some Catalog.megiddo ∧ Catalog.megiddo ≠ burial Catalog.ahaziah ∧ father Catalog.joram = Catalog.ahab ∧ date false Catalog.ahaziah Catalog.joram = date true Catalog.ahaziah Catalog.joram + 1 := by
  rw [royal.1,route,city.1,city.2,first,later]
  exact ⟨hill,rfl,by decide,royal.2,rfl⟩

/-! 2Ki.9.30 2Ki.9.31 2Ki.9.32 2Ki.9.33 | jezebel jehu zimri jezreel | How did Jezabel meet Jehu?
At Jezrahel Jezabel invokes Zambri when addressing Jehu. This is a comparison to an earlier killer of a king. The two or three eunuchs in the window are a separate group. -/
theorem thrown (addresses invokes : Talmud.Person → Talmud.Person)
    (city : Talmud.Person → Catalog.Entry)
    (n : Nat)
    (speaker : addresses Catalog.jezebel = Catalog.jehu ∧ invokes Catalog.jezebel = Catalog.zimri)
    (arrival : city Catalog.jehu = Catalog.jezreel)
    (attendants : n = 2 ∨ n = 3) :
    city (addresses Catalog.jezebel) = Catalog.jezreel ∧ addresses Catalog.jezebel ≠ invokes Catalog.jezebel ∧ 1 < n ∧ n < 4 := by
  rw [speaker.1,speaker.2]
  exact ⟨arrival,by decide,by omega,by omega⟩

/-! 2Ki.9.34 2Ki.9.35 2Ki.9.36 2Ki.9.37 | elijah tishbe jehu jezebel jezreel | What was left of Jezabel?
The searchers find the skull, feet and parts of the hands. Jehu relates this to the word of Elias the Thesbite about Jezabel in the field of Jezrahel. -/
theorem remains (origin : Talmud.Person → Catalog.Entry)
    (quotes : Talmud.Person → Talmud.Person)
    (field : Talmud.Person → Talmud.Person → Catalog.Entry)
    (remains : Talmud.Person → List String)
    (who : origin Catalog.elijah = Catalog.tishbe ∧ quotes Catalog.jehu = Catalog.elijah)
    (word : field Catalog.elijah Catalog.jezebel = Catalog.jezreel)
    (found : remains Catalog.jezebel = ["skull","feet","hands"]) :
    origin (quotes Catalog.jehu) = Catalog.tishbe ∧ field (quotes Catalog.jehu) Catalog.jezebel = Catalog.jezreel ∧ (remains Catalog.jezebel).length = 3 := by
  rw [who.2,who.1,word,found]
  decide

/-! 2Ki.10.1 2Ki.10.2 2Ki.10.3 2Ki.10.4 2Ki.10.5 2Ki.10.6 2Ki.10.7 | jehu samaria ahab jezreel | How many sons of Achab?
Jehu’s letters go to Samaria. Seventy sons of Achab are counted there. Their heads are sent to Jezrahel in baskets. The story gives no number of baskets. -/
theorem seventy (letters : Talmud.Person → Catalog.Entry)
    (sons : Talmud.Person → Catalog.Entry → Nat)
    (sent : Catalog.Entry → Catalog.Entry → Nat)
    (destination : letters Catalog.jehu = Catalog.samaria)
    (count : sons Catalog.ahab Catalog.samaria = 70)
    (report : sent Catalog.samaria Catalog.jezreel = sons Catalog.ahab Catalog.samaria) :
    sent (letters Catalog.jehu) Catalog.jezreel = 70 ∧ letters Catalog.jehu ≠ Catalog.jezreel := by
  rw [destination,report,count]
  decide

/-! 2Ki.10.7 2Ki.10.8 2Ki.10.9 2Ki.10.10 2Ki.10.11 | jehu jezreel elijah ahab | Did any word fall?
At Jezrahel Jehu orders two heaps. Their sizes are unspecified. If equal, each contains thirty-five. Jehu presents the fall of Achab’s house as fulfillment of what Elias spoke. -/
theorem noneFell (speaks : Talmud.Person → Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (word : speaks Catalog.jehu Catalog.jezreel Catalog.elijah Catalog.ahab)
    (a b : Nat)
    (heaps : a + b = 70) :
    speaks Catalog.jehu Catalog.jezreel Catalog.elijah Catalog.ahab ∧ (a = b → a = 35) ∧ (35 ≤ a ∨ 35 ≤ b) := by
  grind

/-! 2Ki.10.12 2Ki.10.13 2Ki.10.14 | jehu beth-eked samaria judah ahaziah | How many of Ochozias’ brethren?
On the way to Samaria Jehu meets the kinsmen of Ochozias of Juda near the shepherds’ cabin. The text counts forty-two captured and none spared. -/
theorem fortyTwo (road : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (king : Talmud.Person → Talmud.Person)
    (captured spared : Talmud.Person → Nat)
    (way : road Catalog.jehu = (Catalog.«beth-eked»,Catalog.samaria))
    (ruler : king Catalog.judah = Catalog.ahaziah)
    (count : captured Catalog.ahaziah = 42 ∧ spared Catalog.ahaziah = 0) :
    (road Catalog.jehu).1 ≠ (road Catalog.jehu).2 ∧ captured (king Catalog.judah) - spared (king Catalog.judah) = 42 := by
  rw [way,ruler,count.1,count.2]
  decide

/-! 2Ki.10.14 2Ki.10.15 2Ki.10.16 2Ki.10.17 | jonadab rechab jehu samaria elijah ahab | What did Jehu ask Jonadab?
Jonadab son of Rechab answers Jehu and gives his hand. They ride together to Samaria. The account of Achab’s household again recalls Elias. -/
theorem rightHeart (father : Talmud.Person → Talmud.Person)
    (hand : Talmud.Person → Talmud.Person → Prop)
    (rides : Talmud.Person → Talmud.Person → Catalog.Entry)
    (word : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.jonadab = Catalog.rechab)
    (reply : hand Catalog.jonadab Catalog.jehu)
    (trip : rides Catalog.jehu Catalog.jonadab = Catalog.samaria)
    (oracle : word Catalog.elijah Catalog.ahab) :
    word Catalog.elijah Catalog.ahab ∧ ∃ p, father p = Catalog.rechab ∧ hand p Catalog.jehu ∧ rides Catalog.jehu p = Catalog.samaria := by
  exact ⟨oracle,_,line,reply,trip⟩

/-! 2Ki.10.18 2Ki.10.19 2Ki.10.20 2Ki.10.21 2Ki.10.22 2Ki.10.23 2Ki.10.24 | jonadab rechab jehu ahab baal israel | What was Jehu’s device?
Jehu announces in Israel that he will serve Baal more than Achab did. The narrator calls this a device. Together with Jonadab son of Rechab, he checks who is present, and he posts eighty guards outside. -/
theorem device (father : Talmud.Person → Talmud.Person)
    (claimsMore : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (checks : Talmud.Person → Talmud.Person → Prop)
    (guards : Talmud.Person → Talmud.Person → Nat)
    (line : father Catalog.jonadab = Catalog.rechab)
    (announcement : claimsMore Catalog.jehu Catalog.ahab Catalog.baal)
    (search : checks Catalog.jehu Catalog.jonadab)
    (watchmen : guards Catalog.jehu Catalog.israel = 80) :
    claimsMore Catalog.jehu Catalog.ahab Catalog.baal ∧ (∃ p, father p = Catalog.rechab ∧ checks Catalog.jehu p) ∧ 0 < guards Catalog.jehu Catalog.israel := by
  exact ⟨announcement,⟨_,line,search⟩,by omega⟩

/-! 2Ki.10.25 2Ki.10.26 2Ki.10.27 2Ki.10.28 | jehu baal israel | What became of Baal’s temple?
Jehu orders the destruction of Baal’s shrine. Its change of use is included in the conclusion about the suppression of Baal’s worship in Israel. -/
theorem destroyed (destroys : Talmud.Person → Catalog.Entry → Prop)
    (shrine : Talmud.Person → Catalog.Entry → Bool → Prop)
    (orders : destroys Catalog.jehu Catalog.baal)
    (before : shrine Catalog.israel Catalog.baal false)
    (after : ¬ shrine Catalog.israel Catalog.baal true) :
    destroys Catalog.jehu Catalog.baal ∧ ¬ (shrine Catalog.israel Catalog.baal false → shrine Catalog.israel Catalog.baal true) := by
  grind

/-! 2Ki.10.29 2Ki.10.30 2Ki.10.31 | jeroboam nebat jehu ahab israel bethel dan | How far did Jehu’s zeal go?
Jehu is commended for carrying out the judgment on Achab. Four generations of his sons are promised the throne of Israel. The account still faults him for following Jeroboam son of Nabat at Bethel and Dan. -/
theorem fourthGeneration (father : Talmud.Person → Talmud.Person)
    (judgment follows : Talmud.Person → Talmud.Person → Prop)
    (sites : Talmud.Person → List Catalog.Entry)
    (generations : Talmud.Person → Talmud.Person → Nat)
    (line : father Catalog.jeroboam = Catalog.nebat)
    (deed : judgment Catalog.jehu Catalog.ahab)
    (promise : generations Catalog.jehu Catalog.israel = 4)
    (criticism : follows Catalog.jehu Catalog.jeroboam ∧ sites Catalog.jeroboam = [Catalog.bethel,Catalog.dan]) :
    judgment Catalog.jehu Catalog.ahab ∧ generations Catalog.jehu Catalog.israel = 4 ∧ (∃ p, father p = Catalog.nebat ∧ follows Catalog.jehu p ∧ (sites p).Nodup ∧ (sites p).length = 2) := by
  refine ⟨deed,promise,Catalog.jeroboam,line,criticism.1,?_,?_⟩ <;> rw [criticism.2] <;> decide

/-! 2Ki.10.32 2Ki.10.33 2Ki.10.34 2Ki.10.35 2Ki.10.36 | jehu israel samaria jehoahaz aroer arnon hazael jordan gilead bashan gad reuben manasseh | How long did Jehu reign?
Jehu reigns twenty-eight years in Samaria before Joachaz succeeds. Hazael strikes east of the Jordan, from Aroer on the Arnon through Galaad and Basan. The list of tribal names concerns the territory east of the river. -/
theorem jehu (years : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (nextKing : Talmud.Person → Talmud.Person)
    (river : Catalog.Entry → Catalog.Entry)
    (strikes : Talmud.Person → Catalog.Entry → List Catalog.Entry)
    (tribes : Catalog.Entry → List Talmud.Person)
    (span : years Catalog.jehu Catalog.israel Catalog.samaria = 28)
    (heir : nextKing Catalog.jehu = Catalog.jehoahaz)
    (course : river Catalog.aroer = Catalog.arnon)
    (land : strikes Catalog.hazael Catalog.jordan = [Catalog.aroer,Catalog.gilead,Catalog.bashan])
    (people : tribes Catalog.gilead = [Catalog.gad,Catalog.reuben,Catalog.manasseh]) :
    years Catalog.jehu Catalog.israel Catalog.samaria = 4 * 7 ∧ nextKing Catalog.jehu ≠ Catalog.jehu ∧ (∃ place ∈ strikes Catalog.hazael Catalog.jordan, river place = Catalog.arnon) ∧ (tribes Catalog.gilead).Nodup ∧ (tribes Catalog.gilead).length = 3 := by
  rw [span,heir,land,people]
  exact ⟨rfl,by decide,⟨Catalog.aroer,by decide,course⟩,by decide,rfl⟩

/-! 2Ki.11.1 2Ki.11.2 2Ki.11.3 | jehosheba jehoram ahaziah joash athaliah | How was Joas saved?
Josaba, daughter of Joram and sister of Ochozias, conceals Joas while Athalia rules. His survival disproves the inference that the attempt on the royal house eliminated every child. -/
theorem hidden (father : Talmud.Person → Talmud.Person)
    (sister : Talmud.Person → Talmud.Person → Prop)
    (hides : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (alive : Talmud.Person → Prop)
    (kin : father Catalog.jehosheba = Catalog.jehoram ∧ sister Catalog.jehosheba Catalog.ahaziah)
    (son : father Catalog.joash = Catalog.ahaziah)
    (rescue : hides Catalog.jehosheba Catalog.joash Catalog.athaliah = 6)
    (life : alive Catalog.joash) :
    ∃ p q, father p = Catalog.jehoram ∧ sister p Catalog.ahaziah ∧ father q = Catalog.ahaziah ∧ hides p q Catalog.athaliah = 6 ∧ alive q := by
  exact ⟨_,_,kin.1,kin.2,son,rescue,life⟩

/-! 2Ki.11.4 2Ki.11.5 2Ki.11.6 2Ki.11.7 2Ki.11.8 2Ki.11.9 2Ki.11.10 2Ki.11.11 2Ki.11.12 | jehoiada cherethite sur messa-watch david | How was the guard divided?
Joiada divides the incoming watch into three groups. Sur is one post and Douay also names the house of Messa. The two departing divisions have their own instructions. David’s weapons are issued to the captains. -/
theorem thirds (guard : Talmud.Person → Catalog.Entry)
    (posts : Talmud.Person → List Catalog.Entry)
    (arms : Talmud.Person → Talmud.Person)
    (commander : guard Catalog.jehoiada = Catalog.cherethite)
    (watch : posts Catalog.jehoiada = [Catalog.sur,Catalog.«messa-watch»])
    (stock : arms Catalog.jehoiada = Catalog.david)
    (each total : Nat)
    (parts : total = 3 * each) :
    guard Catalog.jehoiada = Catalog.cherethite ∧ (posts Catalog.jehoiada).Nodup ∧ arms Catalog.jehoiada = Catalog.david ∧ total - each = 2 * each := by
  rw [watch]
  exact ⟨commander,by decide,stock,by omega⟩

/-! 2Ki.11.13 2Ki.11.14 2Ki.11.15 2Ki.11.16 | jehoiada athaliah | What did Athalia cry?
Athalia cries conspiracy when she sees the king. Joiada orders her taken outside the temple. The order about where to act precludes killing her inside. -/
theorem conspiracy (outside : Talmud.Person → Prop)
    (orders : Talmud.Person → Talmud.Person → Prop)
    (order : orders Catalog.jehoiada Catalog.athaliah)
    (rule : ∀ p, orders Catalog.jehoiada p → outside p) :
    ∃ p, orders Catalog.jehoiada p ∧ outside p := by
  exact ⟨_,order,rule _ order⟩

/-! 2Ki.11.17 2Ki.11.18 2Ki.11.19 2Ki.11.20 2Ki.11.21 | jehoiada joash baal mattan cherethite pelethites athaliah | What covenant did Joiada make?
Joiada makes a covenant with the king and the people. Mathan is slain before Baal’s altars. The Cerethi and Phelethi accompany the king into the palace. Joas is seven years old at accession after Athalia’s death. -/
theorem covenant (binds : Talmud.Person → Talmud.Person → Prop)
    (priest : Catalog.Entry → Talmud.Person)
    (escort : Talmud.Person → List Catalog.Entry)
    (after : Talmud.Person → Talmud.Person)
    (age : Talmud.Person → Nat)
    (agreement : binds Catalog.jehoiada Catalog.joash)
    (altar : priest Catalog.baal = Catalog.mattan)
    (troops : escort Catalog.joash = [Catalog.cherethite,Catalog.pelethites])
    (royal : after Catalog.athaliah = Catalog.joash ∧ age Catalog.joash = 7) :
    binds Catalog.jehoiada (after Catalog.athaliah) ∧ priest Catalog.baal ≠ after Catalog.athaliah ∧ (escort (after Catalog.athaliah)).Nodup ∧ age (after Catalog.athaliah) = 7 := by
  rw [royal.1,altar,troops]
  exact ⟨agreement,by decide,by decide,royal.2⟩

end Bible.TwoKingsJehu
