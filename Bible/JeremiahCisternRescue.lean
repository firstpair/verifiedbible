import Bible.Catalog

namespace Bible.JeremiahCisternRescue

/-! Jer.38.1 | shephatiah-h8203o mattan-h4977h gedaliah-h1436j pashhur-h6583k jehucal shelemiah pashhur-h6583j malchiah jeremiah | Where does Phassur appear twice in the list of those who heard Jeremias?
The second listener is Gedelias son of Phassur. The fourth is Phassur son of Melchias. Keeping listeners and fathers in separate columns preserves that difference and the two other patronymics. -/
theorem listeners :
    let audience := [(Catalog.«shephatiah-h8203o»,Catalog.«mattan-h4977h»),(Catalog.«gedaliah-h1436j»,Catalog.«pashhur-h6583k»),(Catalog.jehucal,Catalog.shelemiah),(Catalog.«pashhur-h6583j»,Catalog.malchiah)]
  let record := (Catalog.jeremiah,audience)
  (record.2.map Prod.snd)[1]? = some Catalog.«pashhur-h6583k» ∧ (record.2.map Prod.fst)[3]? = some Catalog.«pashhur-h6583j» ∧ Catalog.«pashhur-h6583k».slug ≠ Catalog.«pashhur-h6583j».slug := by
  decide

/-! Jer.38.2 Jer.38.3 Jer.38.4 Jer.38.5 | chaldea babylon zedekiah | Can the officials’ charge about morale answer the advice to leave the city?
They hear a promise of life to those going over to the Chaldeans before the capture by Babylon. Sedecias hands the speaker over. A demoralizing effect by itself does not refute the conditional about survival. -/
theorem effect (goesTo : Nat → Catalog.Entry → Prop)
    (fallsTo : Catalog.Entry → Prop)
    (handsOver : Talmud.Person → Prop)
    (lives : Nat → Prop)
    (weakens : Prop)
    (advice : ∀ i, goesTo i Catalog.chaldea → lives i)
    (events : fallsTo Catalog.babylon ∧ handsOver Catalog.zedekiah ∧ weakens) :
     (∃ i, goesTo i Catalog.chaldea) → fallsTo Catalog.babylon ∧ handsOver Catalog.zedekiah ∧ weakens ∧ ∃ i, lives i := by
  grind

/-! Jer.38.5 Jer.38.6 Jer.38.7 | malchiah-hammelech hammelech jeremiah-cistern jeremiah | Does the absence of water imply that the bottom was firm?
The cistern associated with Melchias son of Amelech is where Jeremias sinks in mire. A dry water reading and actual sinking in the same place defeat such a test of firmness. Abdemelech hears of the event while the king sits at Benjamin gate. -/
theorem mire (son : Talmud.Person → Talmud.Person → Prop)
    (named : Catalog.Entry → Talmud.Person → Prop)
    (water : Catalog.Entry → Prop)
    (sinks : Talmud.Person → Catalog.Entry → Prop)
    (place : son Catalog.«malchiah-hammelech» Catalog.hammelech ∧ named Catalog.«jeremiah-cistern» Catalog.«malchiah-hammelech»)
    (event : ¬ water Catalog.«jeremiah-cistern» ∧ sinks Catalog.jeremiah Catalog.«jeremiah-cistern») :
    son Catalog.«malchiah-hammelech» Catalog.hammelech ∧ named Catalog.«jeremiah-cistern» Catalog.«malchiah-hammelech» ∧ ¬ (∀ c, ¬ water c → ¬ sinks Catalog.jeremiah c) := by
  grind

/-! Jer.38.7 Jer.38.8 Jer.38.9 Jer.38.10 | ebed-melech cush zedekiah benjamin-gate jeremiah jeremiah-cistern | What is the route of the appeal to save the prisoner from hunger?
Abdemelech the Ethiopian hears of the cistern, approaches Sedecias at the gate of Benjamin and obtains an order to lift Jeremias. The place of the king and the place of the prisoner have different roles in one request. -/
theorem appeal (fromLand : Talmud.Person → Catalog.Entry → Prop)
    (asks : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (orders : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (origin : fromLand Catalog.«ebed-melech» Catalog.cush)
    (plea : asks Catalog.«ebed-melech» Catalog.zedekiah Catalog.«benjamin-gate»)
    (answer : orders Catalog.zedekiah Catalog.«ebed-melech» Catalog.jeremiah Catalog.«jeremiah-cistern») :
    ∃ rescuer, fromLand rescuer Catalog.cush ∧ asks rescuer Catalog.zedekiah Catalog.«benjamin-gate» ∧ orders Catalog.zedekiah rescuer Catalog.jeremiah Catalog.«jeremiah-cistern» := by
  exact ⟨Catalog.«ebed-melech»,origin,plea,answer⟩

/-! Jer.38.10 Jer.38.11 Jer.38.12 Jer.38.13 | ebed-melech cush jeremiah jeremiah-cistern | Which part of the rescue has to happen before the upward pull?
The Douay reports an order for thirty helpers. Abdemelech takes the men, lowers rags by cords, and tells Jeremias to place the padding under his arms. Obedience intervenes between lowering the rags and raising the prisoner. The account gives no load per helper. -/
theorem padding (helpers lower : Talmud.Person → Nat)
    (pads : Talmud.Person → Nat)
    (lift : Talmud.Person → Catalog.Entry → Nat)
    (origin : Talmud.Person → Catalog.Entry → Prop)
    (team : origin Catalog.«ebed-melech» Catalog.cush ∧ helpers Catalog.«ebed-melech» = 30)
    (order : lower Catalog.«ebed-melech» < pads Catalog.jeremiah ∧ pads Catalog.jeremiah < lift Catalog.jeremiah Catalog.«jeremiah-cistern») :
    origin Catalog.«ebed-melech» Catalog.cush ∧ helpers Catalog.«ebed-melech» = 30 ∧ lower Catalog.«ebed-melech» + 2 ≤ lift Catalog.jeremiah Catalog.«jeremiah-cistern» := by
  grind

/-! Jer.38.13 Jer.38.14 Jer.38.15 Jer.38.16 Jer.38.28 | ebed-melech jeremiah jeremiah-cistern jerusalem zedekiah | Is getting out of the cistern equivalent to getting out of prison?
After the rescue by Abdemelech, Jeremias remains in the entry until Jerusalem falls. Sedecias summons him to a confidential interview and promises not to surrender him to those seeking his life. Extraction alone cannot certify freedom from custody. -/
theorem custody (freesFrom : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (heldUntil : Talmud.Person → Catalog.Entry → Prop)
    (swears : Talmud.Person → Talmud.Person → Prop)
    (lift : freesFrom Catalog.«ebed-melech» Catalog.jeremiah Catalog.«jeremiah-cistern»)
    (record : heldUntil Catalog.jeremiah Catalog.jerusalem ∧ swears Catalog.zedekiah Catalog.jeremiah) :
    swears Catalog.zedekiah Catalog.jeremiah ∧ ¬ (∀ p, freesFrom Catalog.«ebed-melech» p Catalog.«jeremiah-cistern» → ¬ heldUntil p Catalog.jerusalem) := by
  grind

/-! Jer.38.17 Jer.38.18 | jeremiah zedekiah israel babylon chaldea | Does the king’s choice determine whether the city burns in this private answer?
Jeremias speaks to Sedecias in the name of the God of Israel. Going to Babylon’s princes is paired with safety from fire. Staying brings delivery to the Chaldeans and burning. Together the branches give an equivalence for the fate of the city. -/
theorem branches (speaks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (goes : Talmud.Person → Catalog.Entry → Prop)
    (delivered : Catalog.Entry → Prop)
    (burns : Prop)
    (word : speaks Catalog.jeremiah Catalog.zedekiah Catalog.israel)
    (outward : goes Catalog.zedekiah Catalog.babylon → ¬ burns)
    (refusal : ¬ goes Catalog.zedekiah Catalog.babylon → delivered Catalog.chaldea ∧ burns) :
    speaks Catalog.jeremiah Catalog.zedekiah Catalog.israel ∧ (goes Catalog.zedekiah Catalog.babylon ↔ ¬ burns) ∧ (burns → delivered Catalog.chaldea) := by
  grind

/-! Jer.38.19 Jer.38.20 Jer.38.21 Jer.38.22 Jer.38.23 | zedekiah judah chaldea jeremiah babylon | Does the feared betrayal by defectors figure in the warning about refusing to leave?
Sedecias fears Judeans already among the Chaldeans. Jeremias denies that handover. The danger described for refusal concerns the royal household taken to Babylon, with the mire image now used for the king’s false friends. -/
theorem fear (fears : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (denies : Talmud.Person → Talmud.Person → Prop)
    (goes : Talmud.Person → Prop)
    (exile : Talmud.Person → Catalog.Entry → Prop)
    (objection : fears Catalog.zedekiah Catalog.judah Catalog.chaldea)
    (reply : denies Catalog.jeremiah Catalog.zedekiah)
    (other : ¬ goes Catalog.zedekiah → exile Catalog.judah Catalog.babylon) :
    ¬ exile Catalog.judah Catalog.babylon → goes Catalog.zedekiah ∧ fears Catalog.zedekiah Catalog.judah Catalog.chaldea ∧ denies Catalog.jeremiah Catalog.zedekiah := by
  grind

/-! Jer.38.24 Jer.38.25 Jer.38.26 Jer.38.27 Jer.38.28 Jer.37.19 | jeremiah zedekiah jonathan-h3083n jerusalem | What can the princes know after questioning Jeremias?
Sedecias directs him to report his petition about Jonathan’s house. The earlier petition provides a true item to report. Repeating that item to the princes need not disclose the whole conversation preceding the fall of Jerusalem. -/
theorem answer (petition : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (remains : Talmud.Person → Catalog.Entry → Prop)
    (said heard : Nat → Prop)
    (item other : Nat)
    (context : petition Catalog.jeremiah Catalog.zedekiah Catalog.«jonathan-h3083n» ∧ remains Catalog.jeremiah Catalog.jerusalem)
    (report : said item ∧ heard item)
    (secret : said other ∧ ¬ heard other) :
    petition Catalog.jeremiah Catalog.zedekiah Catalog.«jonathan-h3083n» ∧ remains Catalog.jeremiah Catalog.jerusalem ∧ item ≠ other ∧ ¬ (∀ i, said i → heard i) := by
  grind

/-! Jer.39.1 Jer.39.2 | nebuchadnezzar babylon jerusalem zedekiah judah | How far apart are the two numbered months of the siege?
Nabuchodonosor of Babylon comes against Jerusalem in the tenth month of Sedecias’s ninth year over Juda. The breach falls in the fourth month of year eleven. In a twelve-month model the month indices differ by eighteen. This ignores any intercalation and makes no claim about the number of days. -/
theorem siege :
    let attack := (Catalog.nebuchadnezzar,Catalog.babylon,Catalog.jerusalem,9,10)
  let breach := (Catalog.zedekiah,Catalog.judah,11,4,5)
  let serial := fun y m : Nat => 12*y + m
  serial breach.2.2.1 breach.2.2.2.1 - serial attack.2.2.2.1 attack.2.2.2.2 = 18 := by
  rfl

/-! Jer.39.3 Jer.39.13 | nergal-sar-ezer-h5371h samgar nebu-sar-sekim rab-saris nergal-sar-ezer rab-mag babylon nebuzaradan nebushazban | Which directory keys recur in the gate list and the later dispatch?
The list at the gate and the dispatch of Babylonian officials share Rabsares, Rebmag and one of the two indexed Neregel readings. This compares identifiers, including titles, without deriving a headcount from the punctuation of the compound names. -/
theorem princes :
    let gate := [Catalog.«nergal-sar-ezer-h5371h»,Catalog.samgar,Catalog.«nebu-sar-sekim»,Catalog.«rab-saris»,Catalog.«nergal-sar-ezer»,Catalog.«rab-mag»]
  let dispatch := (Catalog.babylon,[Catalog.nebuzaradan,Catalog.nebushazban,Catalog.«rab-saris»,Catalog.«nergal-sar-ezer»,Catalog.«rab-mag»])
  gate.filter (fun p => (dispatch.2.map (fun q => q.slug)).contains p.slug) = [Catalog.«rab-saris»,Catalog.«nergal-sar-ezer»,Catalog.«rab-mag»] := by
  decide

/-! Jer.39.4 Jer.39.5 Jer.39.6 Jer.39.7 | zedekiah judah arabah jericho chaldea riblah babylon nebuchadnezzar hamath | Where does the route of Sedecias change from flight to forced movement?
The king of Juda heads toward the desert. The Chaldeans catch him by Jericho, then take him to Nabuchodonosor at Reblatha in Emath. Judgment, the killing of his sons and blinding precede the final transport toward Babylon. -/
theorem flight :
    let flight := (Catalog.zedekiah,Catalog.judah,[Catalog.arabah,Catalog.jericho])
  let pursuit := (Catalog.chaldea,[Catalog.jericho,Catalog.riblah,Catalog.babylon])
  let court := (Catalog.nebuchadnezzar,Catalog.riblah,Catalog.hamath)
  flight.2.2.getLast? = pursuit.2.head? ∧ pursuit.2[1]? = some court.2.1 ∧ pursuit.2.getLast? = some Catalog.babylon := by
  exact ⟨rfl,rfl,rfl⟩

/-! Jer.39.8 Jer.39.9 Jer.39.10 | chaldea jerusalem nebuzaradan judah babylon | Who remains to receive the vineyards and cisterns after the burning of Jerusalem?
The Chaldeans burn the houses. Nabuzardan sends people to Babylon yet leaves some poor in Juda and gives them vineyards and cisterns. This is a direct exception to the claim that he removed everyone. -/
theorem cisterns (burns : Catalog.Entry → Catalog.Entry → Prop)
    (sends : Talmud.Person → Nat → Catalog.Entry → Prop)
    (gives : Talmud.Person → Nat → Talmud.Person → Prop)
    (destruction : burns Catalog.chaldea Catalog.jerusalem)
    (remaining : ∃ i, gives Catalog.nebuzaradan i Catalog.judah ∧ ¬ sends Catalog.nebuzaradan i Catalog.babylon) :
    burns Catalog.chaldea Catalog.jerusalem ∧ ¬ (∀ i, sends Catalog.nebuzaradan i Catalog.babylon) := by
  grind

/-! Jer.39.11 Jer.39.12 Jer.39.13 Jer.39.14 | nebuchadnezzar babylon nebuzaradan jeremiah gedaliah ahikam shaphan | How does the king’s protective order reach the household receiving Jeremias?
Nabuchodonosor of Babylon instructs Nabuzardan to take care of Jeremias. The officials send for him and entrust him to Godolias son of Ahicam son of Saphan. The chain of custody and the two steps of descent are independent relations. -/
theorem charge (orders : Talmud.Person → Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (handsTo : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (charge : orders Catalog.nebuchadnezzar Catalog.babylon Catalog.nebuzaradan Catalog.jeremiah)
    (transfer : handsTo Catalog.nebuzaradan Catalog.jeremiah Catalog.gedaliah)
    (line : father Catalog.gedaliah = Catalog.ahikam ∧ father Catalog.ahikam = Catalog.shaphan) :
    orders Catalog.nebuchadnezzar Catalog.babylon Catalog.nebuzaradan Catalog.jeremiah ∧ ∃ p, handsTo Catalog.nebuzaradan Catalog.jeremiah p ∧ father p = Catalog.ahikam ∧ father (father p) = Catalog.shaphan := by
  exact ⟨charge,Catalog.gedaliah,transfer,line.1,by rw [line.1,line.2]⟩

/-! Jer.39.15 Jer.39.16 Jer.39.17 Jer.39.18 Jer.38.7 Jer.38.8 Jer.38.9 Jer.38.10 | ebed-melech jeremiah cush israel | Whose life is promised in the word that reaches Jeremias while he is still confined?
Abdemelech the Ethiopian had sought the prophet’s rescue. Now a message in the name of Israel’s God promises the rescuer his life amid the calamity. The two directions of help reverse the personal roles while the danger to the city remains. -/
theorem rescuer (pleads : Talmud.Person → Talmud.Person → Prop)
    (fromLand : Talmud.Person → Catalog.Entry → Prop)
    (tells : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (trusts lives : Talmud.Person → Prop)
    (earlier : pleads Catalog.«ebed-melech» Catalog.jeremiah ∧ fromLand Catalog.«ebed-melech» Catalog.cush)
    (later : tells Catalog.jeremiah Catalog.«ebed-melech» Catalog.israel)
    (trust : trusts Catalog.«ebed-melech»)
    (promise : trusts Catalog.«ebed-melech» → lives Catalog.«ebed-melech») :
    ∃ p, pleads p Catalog.jeremiah ∧ fromLand p Catalog.cush ∧ tells Catalog.jeremiah p Catalog.israel ∧ lives p := by
  exact ⟨Catalog.«ebed-melech»,earlier.1,earlier.2,later,promise trust⟩

/-! Jer.40.1 Jer.40.2 Jer.40.3 Jer.40.4 Jer.40.5 Jer.40.6 | judah jerusalem babylon nebuzaradan jeremiah ramah gedaliah ahikam shaphan mizpah | Why do Rama and Masphath both belong in an account of the prophet’s release?
Nabuzardan finds Jeremias in chains among deportees from Jerusalem and Juda bound for Babylon and releases him at Rama. A choice follows. The prophet goes to Godolias son of Ahicam son of Saphan at Masphath. The destination of the convoy cannot be substituted for the destination chosen. -/
theorem released :
    let convoy := (Catalog.judah,Catalog.jerusalem,Catalog.babylon)
  let release := (Catalog.nebuzaradan,Catalog.jeremiah,Catalog.ramah)
  let choice := (Catalog.jeremiah,(Catalog.gedaliah,Catalog.ahikam,Catalog.shaphan),Catalog.mizpah)
  release.2.1 = choice.1 ∧ release.2.2 ≠ choice.2.2 ∧ convoy.2.2 ≠ choice.2.2 := by
  decide

/-! Jer.40.7 Jer.40.8 | babylon gedaliah ahikam mizpah ephai netophah jezaniah maacah ishmael-h3458h nethaniah johanan kareah jonathan-h3129l seraiah-h8304i tanhumeth | Which two visitors to Masphath have the same father in the list?
On hearing about Babylon’s appointment of Godolias son of Ahicam, the captains come to him. Johanan and Jonathan are paired as sons of Caree. The families of Ophi and Jezonias are also identified with Netophathi and Maachati. Grouping only the four explicitly paired sons by father recovers the brothers. -/
theorem captains :
    let host := (Catalog.babylon,Catalog.gedaliah,Catalog.ahikam,Catalog.mizpah)
  let homes := [(Catalog.ephai,Catalog.netophah),(Catalog.jezaniah,Catalog.maacah)]
  let pairs := [(Catalog.«ishmael-h3458h»,Catalog.nethaniah),(Catalog.johanan,Catalog.kareah),(Catalog.«jonathan-h3129l»,Catalog.kareah),(Catalog.«seraiah-h8304i»,Catalog.tanhumeth)]
  host.2.2.2 = Catalog.mizpah ∧ homes.length = 2 ∧ ((pairs.filter (fun p => p.2.slug == Catalog.kareah.slug)).map Prod.fst) = [Catalog.johanan,Catalog.«jonathan-h3129l»] := by
  decide

/-! Jer.40.9 Jer.40.10 Jer.40.11 Jer.40.12 | babylon gedaliah ahikam shaphan chaldea mizpah moab ammon edom judah | Where do the returning groups meet the governor and what brings them back?
Godolias undertakes to answer the Chaldeans at Masphath while the others gather their produce. News of Babylon’s appointment of the son of Ahicam son of Saphan brings Jews back to Juda from Moab, Ammon and Edom. Three named origins lead to the same meeting point. -/
theorem harvest (appointed : Catalog.Entry → Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (answers : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (comes : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (office : appointed Catalog.babylon Catalog.gedaliah Catalog.ahikam Catalog.shaphan)
    (task : answers Catalog.gedaliah Catalog.chaldea Catalog.mizpah)
    (home : ∀ c ∈ [Catalog.moab,Catalog.ammon,Catalog.edom], comes Catalog.judah c Catalog.mizpah) :
    appointed Catalog.babylon Catalog.gedaliah Catalog.ahikam Catalog.shaphan ∧ answers Catalog.gedaliah Catalog.chaldea Catalog.mizpah ∧ comes Catalog.judah Catalog.moab Catalog.mizpah ∧ comes Catalog.judah Catalog.ammon Catalog.mizpah ∧ comes Catalog.judah Catalog.edom Catalog.mizpah := by
  exact ⟨office,task,home _ (by simp),home _ (by simp),home _ (by simp)⟩

/-! Jer.40.13 Jer.40.14 Jer.40.15 Jer.40.16 | johanan kareah mizpah judah gedaliah ahikam baalis ammon ishmael-h3458h nethaniah | Does the governor’s refusal establish that Baalis sent nobody?
Johanan son of Caree warns Godolias at Masphath and asks privately to act for the remnant of Juda. The allegation concerns Baalis of Ammon and Ismahel son of Nathanias. Recording the report and its rejection keeps the alleged sender separate from what the governor accepts. -/
theorem warning :
    let warning := (Catalog.johanan,Catalog.kareah,Catalog.mizpah,Catalog.judah)
  let recipient := (Catalog.gedaliah,Catalog.ahikam)
  let claim := (Catalog.baalis,Catalog.ammon,Catalog.«ishmael-h3458h»,Catalog.nethaniah)
  ∃ believes : Talmud.Person → Talmud.Person → Prop, ∃ sends : Talmud.Person → Talmud.Person → Prop, ¬ believes recipient.1 warning.1 ∧ sends claim.1 claim.2.2.1 := by
  exact ⟨fun _ _ => False,fun _ _ => True,id,trivial⟩

/-! Jer.41.1 Jer.41.2 Jer.41.3 Jer.41.4 | ishmael-h3458h gedaliah mizpah judah chaldea nethaniah elishama-h0476i ahikam shaphan babylon | What does a shared meal fail to establish about safety at Masphath?
In the seventh month Ismahel son of Nathanias son of Elisama eats with the governor appointed by Babylon. The ensuing killing of Godolias son of Ahicam son of Saphan, and of Judeans and Chaldeans, defeats any rule making a shared meal assurance of safety. -/
theorem meal (dines : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (kills : Talmud.Person → Talmud.Person → Prop)
    (danger : String → Prop)
    (meal : dines Catalog.«ishmael-h3458h» Catalog.gedaliah Catalog.mizpah)
    (act : kills Catalog.«ishmael-h3458h» Catalog.gedaliah)
    (victims : danger Catalog.judah.slug ∧ danger Catalog.chaldea.slug) :
    let guest := (Catalog.«ishmael-h3458h»,Catalog.nethaniah,Catalog.«elishama-h0476i»)
  let host := (Catalog.gedaliah,Catalog.ahikam,Catalog.shaphan,Catalog.babylon)
  danger Catalog.judah.slug ∧ danger Catalog.chaldea.slug ∧ ¬ (dines guest.1 host.1 Catalog.mizpah → ¬ kills guest.1 host.1) := by
  dsimp
  grind

/-! Jer.41.4 Jer.41.5 Jer.41.6 Jer.41.7 Jer.41.8 | shechem shiloh samaria mizpah ishmael-h3458h nethaniah gedaliah ahikam | How many of the eighty pilgrims are outside the group spared for their stores?
The pilgrims come from Sichem, Silo and Samaria. At Masphath Ismahel son of Nathanias invokes the dead Godolias son of Ahicam. Ten plead that they have hidden supplies. Removing those ten leaves seventy in this group, separate from the victims at the meal. -/
theorem eighty :
    let pilgrims := ([Catalog.shechem,Catalog.shiloh,Catalog.samaria],80)
  let encounter := (Catalog.mizpah,(Catalog.«ishmael-h3458h»,Catalog.nethaniah),(Catalog.gedaliah,Catalog.ahikam),10)
  pilgrims.1.length = 3 ∧ pilgrims.2 - encounter.2.2.2 = 70 := by
  exact ⟨rfl,rfl⟩

/-! Jer.41.7 Jer.41.8 Jer.41.9 | asa ishmael-h3458h baasha israel nethaniah gedaliah | Who made the pit and who later filled it?
The account attributes construction to Asa in fear of Baasa king of Israel. Ismahel son of Nathanias later fills it with victims connected to the killing of Godolias. The same pit has two events and different agents. The count of eighty need not be assigned to its contents. -/
theorem pit (made filled : Talmud.Person → Nat → Prop)
    (pit : Nat)
    (before : made Catalog.asa pit)
    (after : filled Catalog.«ishmael-h3458h» pit) :
    let occasion := (Catalog.baasha,Catalog.israel)
  let attacker := (Catalog.«ishmael-h3458h»,Catalog.nethaniah,Catalog.gedaliah)
  occasion.1 ≠ Catalog.asa ∧ attacker.1 ≠ Catalog.asa ∧ ∃ p, made Catalog.asa p ∧ filled attacker.1 p := by
  exact ⟨by decide,by decide,pit,before,after⟩

/-! Jer.41.10 Jer.41.11 Jer.41.12 | nebuzaradan gedaliah ahikam ishmael-h3458h nethaniah mizpah gibeon ammon johanan kareah | Where is the movement toward Ammon intercepted?
The remnant entrusted by Nabuzardan to Godolias son of Ahicam is taken from Masphath by Ismahel. Johanan hears of the act. Near the great waters of Gabaon the pursuing party finds Ismahel son of Nathanias before the intended destination. -/
theorem pursuit :
    let custody := (Catalog.nebuzaradan,Catalog.gedaliah,Catalog.ahikam)
  let captiveRoute := (Catalog.«ishmael-h3458h»,Catalog.nethaniah,[Catalog.mizpah,Catalog.gibeon,Catalog.ammon])
  let pursuit := (Catalog.johanan,Catalog.kareah,Catalog.gibeon)
  custody.2.1 ≠ captiveRoute.1 ∧ captiveRoute.2.2[1]? = some pursuit.2.2 ∧ captiveRoute.2.2.getLast? ≠ some pursuit.2.2 := by
  decide

/-! Jer.41.12 Jer.41.13 Jer.41.14 Jer.41.15 Jer.41.16 | johanan kareah gibeon mizpah gedaliah ahikam ishmael-h3458h nethaniah ammon | Does the escape of Ismahel with eight companions imply that the captives followed him?
At Gabaon the captives from Masphath rejoice at seeing Johanan son of Caree and turn to him. Ismahel son of Nathanias escapes to Ammon. The recovered group after the murder of Godolias son of Ahicam and the nine in the escape party have distinct leaders. -/
theorem eight :
    let rescue := (Catalog.johanan,Catalog.kareah,Catalog.gibeon,Catalog.mizpah,(Catalog.gedaliah,Catalog.ahikam))
  let flight := (Catalog.«ishmael-h3458h»,Catalog.nethaniah,Catalog.ammon,8)
  rescue.1 ≠ flight.1 ∧ rescue.2.2.1 ≠ flight.2.2.1 ∧ 1 + flight.2.2.2 = 9 := by
  decide

/-! Jer.41.17 Jer.41.18 | ishmael-h3458h gedaliah geruth-chimham egypt bethlehem chaldea nethaniah ahikam babylon judah | Why distinguish the stop near Bethlehem from entry into Egypt?
They fear the Chaldeans because Ismahel son of Nathanias killed Godolias son of Ahicam, the governor Babylon appointed over Juda. Chamaam near Bethlehem is the stop and Egypt the intended destination. A plan does not require that destination already to have been reached. -/
theorem sojourn (killed : Talmud.Person → Talmud.Person → Prop)
    (present intended : Catalog.Entry → Prop)
    (death : killed Catalog.«ishmael-h3458h» Catalog.gedaliah)
    (stop : present Catalog.«geruth-chimham» ∧ intended Catalog.egypt ∧ ¬ present Catalog.egypt) :
    let setting := (Catalog.bethlehem,Catalog.chaldea,Catalog.nethaniah,Catalog.ahikam,Catalog.babylon,Catalog.judah)
  killed Catalog.«ishmael-h3458h» Catalog.gedaliah ∧ present Catalog.«geruth-chimham» ∧ setting.1 ≠ Catalog.egypt ∧ ¬ (∀ c, intended c → present c) := by
  exact ⟨death,stop.1,by decide,fun h => stop.2.2 (h _ stop.2.1)⟩

end Bible.JeremiahCisternRescue
