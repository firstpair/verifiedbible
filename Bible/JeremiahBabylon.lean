import Bible.Catalog

namespace Bible.JeremiahBabylon

/-! Jer.50.1 Jer.50.2 Jer.50.3 | jeremiah babylon chaldea bel merodach | What has to travel when the word against Babylon becomes public?
Jeremias’s message concerns Babylon in the land of the Chaldeans. The call to publish it includes the overthrow of Bel and Merodach. A complete relay of this part cannot omit either deity merely because both occur in one notice. -/
theorem announcement (about : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (announced : Catalog.Entry → Prop)
    (heading : about Catalog.jeremiah Catalog.babylon Catalog.chaldea)
    (relay : ∀ x ∈ [Catalog.bel,Catalog.merodach], announced x) :
    about Catalog.jeremiah Catalog.babylon Catalog.chaldea ∧ announced Catalog.bel ∧ announced Catalog.merodach := by
  exact ⟨heading,relay _ (by simp),relay _ (by simp)⟩

/-! Jer.50.4 Jer.50.5 Jer.50.6 Jer.50.7 Jer.50.8 | jerusalem israel babylon judah chaldea | How do the questions about a lost flock acquire a direction?
Israel and Juda together ask the way to Sion, faces turned there. The departure is out of Babylon and Chaldea. A shared destination can be preserved under either the city or the regional description of the point of departure. -/
theorem faces :
    let route := fun people : Talmud.Person => fun start : Catalog.Entry => (people,start,Catalog.jerusalem)
  (route Catalog.israel Catalog.babylon).2.2 = (route Catalog.judah Catalog.chaldea).2.2 ∧ (route Catalog.israel Catalog.babylon).2.1 ≠ (route Catalog.judah Catalog.chaldea).2.1 := by
  exact ⟨rfl,by decide⟩

/-! Jer.50.9 Jer.50.10 Jer.50.11 Jer.50.12 Jer.50.13 | babylon chaldea | How is the direction of plunder reversed?
The pillagers who rejoiced over their spoil are themselves made prey. The oracle links the taking of Babylon and Chaldea with a dry, uninhabited wilderness. A former plunderer can be a target even if all previous raids succeeded. -/
theorem prey (strips : Catalog.Entry → Catalog.Entry → Prop)
    (dry : Catalog.Entry → Prop)
    (a b : Catalog.Entry)
    (first : strips Catalog.babylon a)
    (future : strips b Catalog.chaldea ∧ dry Catalog.babylon) :
    dry Catalog.babylon ∧ (∃ x, strips Catalog.babylon x) ∧ ∃ y, strips y Catalog.chaldea := by
  exact ⟨future.2,⟨a,first⟩,⟨b,future.1⟩⟩

/-! Jer.50.14 Jer.50.15 Jer.50.16 | babylon | Which two occupations span the agricultural cycle in the sentence against Babylon?
The encirclement and fall of walls are followed by the removal of the sower and of the one holding the sickle. If a local cycle calls for both occupations, even restoring one of the two alone cannot complete it. -/
theorem measure (sows reaps cycle : Catalog.Entry → Prop)
    (need : ∀ c, cycle c → sows c ∧ reaps c) :
    ¬ sows Catalog.babylon ∨ ¬ reaps Catalog.babylon → ¬ cycle Catalog.babylon := by
  grind

/-! Jer.50.17 Jer.50.18 | nebuchadnezzar babylon assyria israel | Which attack on the flock of Israel comes first?
The king of Assyria is first and Nabuchodonosor of Babylon last. The punishment of the second is compared to that of the first. The order of the attacks can be recorded without equating the actors. -/
theorem lions (attacks : Catalog.Entry → Talmud.Person → Nat)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (king : rules Catalog.nebuchadnezzar Catalog.babylon)
    (order : attacks Catalog.assyria Catalog.israel < attacks Catalog.babylon Catalog.israel) :
    rules Catalog.nebuchadnezzar Catalog.babylon ∧ ¬ attacks Catalog.babylon Catalog.israel ≤ attacks Catalog.assyria Catalog.israel := by
  grind

/-! Jer.50.19 Jer.50.20 | israel carmel-mount bashan ephraim-mount gilead ephraim judah | What does the pasture list identify besides the people who are forgiven?
Israel is brought back to Carmel and Basan and satisfied on Mount Ephraim and in Galaad. The next sentence concerns forgiveness for Israel and Juda. Ephraim as a name and the mountain it identifies occupy different fields. -/
theorem pasture :
    let flock := (Catalog.israel,[Catalog.«carmel-mount»,Catalog.bashan,Catalog.«ephraim-mount»,Catalog.gilead])
  let region := (Catalog.ephraim,Catalog.«ephraim-mount»)
  let pardoned := [Catalog.israel,Catalog.judah]
  flock.2[2]? = some region.2 ∧ region.1.slug ≠ region.2.slug ∧ flock.1 ∈ pardoned := by
  decide

/-! Jer.50.21 Jer.50.22 Jer.50.23 Jer.50.24 Jer.50.25 Jer.50.26 Jer.50.27 | babylon chaldea | Does having been the hammer of the earth preclude falling into a snare?
The destroyer is now broken. The armoury is opened against the Chaldeans and the storehouses are exposed. A rule exempting any powerful instrument from capture fails on the description of Babylon. -/
theorem hammer (hammer caught against : Catalog.Entry → Prop)
    (images : hammer Catalog.babylon ∧ caught Catalog.babylon)
    (arms : against Catalog.chaldea) :
    against Catalog.chaldea ∧ ¬ ∀ x, hammer x → ¬ caught x := by
  grind

/-! Jer.50.28 Jer.50.29 Jer.50.30 Jer.50.31 Jer.50.32 | babylon jerusalem israel | Why distinguish an escapee’s message from the fall of the proud?
The first movement is from Babylon to Sion with news about the temple. Requital is then urged for pride against the Holy One of Israel. The existence of a messenger on that route does not imply the fallen city has anyone to raise it. -/
theorem voices (reports : Nat → Catalog.Entry → Catalog.Entry → Prop)
    (proud : Catalog.Entry → Talmud.Person → Prop)
    (raises : Nat → Catalog.Entry → Prop)
    (news : ∃ x, reports x Catalog.babylon Catalog.jerusalem)
    (charge : proud Catalog.babylon Catalog.israel)
    (alone : ∀ y, ¬ raises y Catalog.babylon) :
    proud Catalog.babylon Catalog.israel ∧ ∃ x, reports x Catalog.babylon Catalog.jerusalem ∧ ¬ raises x Catalog.babylon := by
  grind

/-! Jer.50.33 Jer.50.34 | israel judah babylon | Whose refusal to release determines the need for an advocate?
Both houses are held fast by captors. The redeemer pleads their cause, giving rest to the land and troubling the inhabitants of Babylon. The prediction of help can reach both houses despite their common constraint. -/
theorem pleading (held helped : Talmud.Person → Prop)
    (troubled : Catalog.Entry → Prop)
    (captivity : held Catalog.israel ∧ held Catalog.judah)
    (plea : ∀ x, held x → helped x)
    (effect : troubled Catalog.babylon) :
    helped Catalog.israel ∧ helped Catalog.judah ∧ troubled Catalog.babylon := by
  grind

/-! Jer.50.35 Jer.50.36 Jer.50.37 Jer.50.38 Jer.50.39 Jer.50.40 | chaldea babylon sodom gomorrah | How does the stroke on the waters differ from those on the fighting force?
Sword clauses concerning the Chaldeans and Babylon are followed by a drought that dries the waters. The comparison with Sodom and Gomorrha concerns desolation. Under a no-replenishment model, loss of the full supply leaves no usable water, independently of casualties. -/
theorem drought (sword : Catalog.Entry → Prop)
    (likeCity : Catalog.Entry → Catalog.Entry → Prop)
    (stock after lost : Nat)
    (war : sword Catalog.chaldea)
    (comparison : likeCity Catalog.babylon Catalog.sodom ∧ likeCity Catalog.babylon Catalog.gomorrah)
    (balance : after + lost = stock)
    (dry : lost = stock) :
    sword Catalog.chaldea ∧ after = 0 ∧ likeCity Catalog.babylon Catalog.sodom ∧ likeCity Catalog.babylon Catalog.gomorrah := by
  grind

/-! Jer.50.41 Jer.50.42 Jer.50.43 Jer.6.22 Jer.6.23 Jer.6.24 | jerusalem babylon | What changes between the two descriptions of the army roaring like the sea?
The northern army, horses and sea sound recur. The daughter addressed is first Sion and here Babylon. Recording only those three motifs loses the change of target. -/
theorem repeatSea :
    let report := fun target : Catalog.Entry => (["north","sea","horses"],target)
  (report Catalog.jerusalem).1 = (report Catalog.babylon).1 ∧ report Catalog.jerusalem ≠ report Catalog.babylon := by
  decide

/-! Jer.50.44 Jer.50.45 Jer.50.46 Jer.49.19 Jer.49.20 Jer.49.21 | jordan edom red-sea babylon chaldea | Does the second lion from Jordan reproduce the destination of the first cry?
The earlier counsel concerns Edom and is heard at the Red Sea. Here it concerns Babylon and the Chaldeans and the cry reaches the nations. Both lions rise from the swelling of Jordan. A search on the image alone cannot select the people threatened. -/
theorem repeatLion :
    let first := (Catalog.jordan,Catalog.edom,Catalog.«red-sea»)
  let second := (Catalog.jordan,Catalog.babylon,Catalog.chaldea)
  first.1 = second.1 ∧ first.2.1 ≠ second.2.1 ∧ first.2.2 ≠ second.2.2 := by
  decide

/-! Jer.51.1 Jer.51.2 Jer.51.3 Jer.51.4 Jer.51.5 Jer.51.6 | israel judah babylon chaldea | Why does a call to flee accompany the assertion that Israel and Juda have not been forsaken?
The winnowing wind directed at Babylon and the losses in Chaldea create a setting for flight. An assurance concerning the two houses does not require them to stay exposed to the announced danger. -/
theorem wind (abandoned : Talmud.Person → Prop)
    (danger : Catalog.Entry → Prop)
    (leave : Talmud.Person → Catalog.Entry → Prop)
    (care : ¬ abandoned Catalog.israel ∧ ¬ abandoned Catalog.judah)
    (wind : danger Catalog.babylon ∧ danger Catalog.chaldea)
    (call : ∀ x, ¬ abandoned x → danger Catalog.babylon → leave x Catalog.babylon) :
    danger Catalog.chaldea ∧ leave Catalog.israel Catalog.babylon ∧ leave Catalog.judah Catalog.babylon := by
  grind

/-! Jer.51.7 Jer.51.8 Jer.51.9 Jer.51.10 | babylon jerusalem | Does an attempt to heal the city entail its recovery?
The golden cup that made the nations stagger suddenly falls. The speakers report an unsuccessful attempt at healing and turn to proclaim events in Sion. Babylon witnesses the failure of an inference from treatment to cure. -/
theorem uncured (treated healed told : Catalog.Entry → Prop)
    (failure : treated Catalog.babylon ∧ ¬ healed Catalog.babylon)
    (report : told Catalog.jerusalem) :
    told Catalog.jerusalem ∧ ¬ ∀ c, treated c → healed c := by
  grind

/-! Jer.51.11 Jer.51.12 Jer.51.13 Jer.51.14 | media babylon | Which proposed protections fail when the appointed end arrives?
The rulers of Media prepare against Babylon. The address to a city on many waters pairs wealth with an announced end. Neither those waters nor the treasures nor the pair suffices to rule out that end in this scene. -/
theorem manyWaters (moves : Catalog.Entry → Catalog.Entry → Prop)
    (wet rich ends : Catalog.Entry → Prop)
    (attack : moves Catalog.media Catalog.babylon)
    (address : wet Catalog.babylon ∧ rich Catalog.babylon ∧ ends Catalog.babylon) :
    moves Catalog.media Catalog.babylon ∧ ¬ (∀ c, wet c ∧ rich c → ¬ ends c) := by
  grind

/-! Jer.51.15 Jer.51.16 Jer.51.17 Jer.51.18 Jer.51.19 Jer.10.12 Jer.10.13 Jer.10.14 Jer.10.15 Jer.10.16 | israel | How do the two water and wind passages locate Jacob’s portion?
Earth and sky precede the voice, waters, lightning and wind. The images fashioned by human hands lack breath. In both accounts identifying the portion of Israel with the maker excludes identification with a breathless object under the stated contrast. -/
theorem rainAgain (portion : Talmud.Person → Nat)
    (maker idol : Nat → Prop)
    (title : maker (portion Catalog.israel))
    (contrast : ∀ x, idol x → ¬ maker x) : ∀ x, idol x → x ≠ portion Catalog.israel := by
  grind

/-! Jer.51.20 Jer.51.21 Jer.51.22 Jer.51.23 Jer.51.24 Jer.51.25 Jer.51.26 | babylon jerusalem chaldea | Does employment as an instrument of judgment grant an exception from repayment?
The repeated pairs include rider and horse, shepherd and flock, farmer and team. Repayment to Babylon and the Chaldeans concerns harm done in Sion. Under a rule covering every such deed even a person who acted as an instrument is within its scope. -/
theorem repayment (wrong : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (tool repaid : Nat → Prop)
    (rule : ∀ x, wrong Catalog.babylon Catalog.jerusalem x ∨ wrong Catalog.chaldea Catalog.jerusalem x → repaid x) :
    ¬ ∃ x, tool x ∧ wrong Catalog.babylon Catalog.jerusalem x ∧ ¬ repaid x := by
  grind

/-! Jer.51.27 Jer.51.28 Jer.51.29 Jer.51.30 | ararat minni ashkenaz-h0813h media babylon | Does the plural summons stop with the three kingdoms of the trumpet call?
Ararat, Menni and Ascenez occur together. The next direction adds the kings of Media. Counting these as four distinct directory entries leaves Babylon in the position of target. -/
theorem summoned :
    let parties := [Catalog.ararat,Catalog.minni,Catalog.«ashkenaz-h0813h»] ++ [Catalog.media]
  parties.length = 4 ∧ parties.Nodup ∧ Catalog.babylon ∉ parties := by
  decide

/-! Jer.51.30 Jer.51.31 Jer.51.32 Jer.51.33 | babylon israel | Why must the messengers report more than a breach in the wall?
The running messengers bring the king of Babylon news of capture, occupied fords, burned marshes and frightened soldiers. In the ensuing threshing-floor image Israel’s God announces harvest. A report covering only one route cannot attest that the other is closed. -/
theorem fords :
    ∃ hears : Catalog.Entry → String → Prop, ∃ announces : Talmud.Person → Catalog.Entry → Prop, hears Catalog.babylon "fords" ∧ ¬ hears Catalog.babylon "marshes" ∧ announces Catalog.israel Catalog.babylon := by
  exact ⟨fun _ s => s = "fords",fun _ _ => True,rfl,by decide,trivial⟩

/-! Jer.51.34 Jer.51.35 Jer.51.36 Jer.51.37 | nebuchadnezzar jerusalem chaldea babylon | Who lodges the complaint to which the drying of the spring is the answer?
The complaint names Nabuchodonosor of Babylon as devourer. Jerusalem calls for redress against Chaldea. If redress includes drying the spring and desolating the sea, an undiminished spring would leave part of the announced answer outstanding. -/
theorem spring (consumes : Talmud.Person → Catalog.Entry → Prop)
    (claims : Catalog.Entry → Catalog.Entry → Prop)
    (judged dry waste : Catalog.Entry → Prop)
    (charge : consumes Catalog.nebuchadnezzar Catalog.jerusalem ∧ claims Catalog.jerusalem Catalog.chaldea)
    (answer : judged Catalog.babylon → dry Catalog.babylon ∧ waste Catalog.babylon) :
    consumes Catalog.nebuchadnezzar Catalog.jerusalem ∧ claims Catalog.jerusalem Catalog.chaldea ∧ (¬ dry Catalog.babylon → ¬ judged Catalog.babylon) := by
  grind

/-! Jer.51.38 Jer.51.39 Jer.51.40 Jer.51.41 Jer.51.42 Jer.51.43 Jer.51.44 | babylon | Is the sea coming over Babylon the same predication as the drying of its water supply?
Lions give way to lambs and the fall of Sesach to waves covering Babylon. A dry local spring and an overwhelming sea need not contradict each other. The same comparison can leave the local supply at zero while the covering water is positive. -/
theorem sea :
    ∃ supply cover : Catalog.Entry → Nat, supply Catalog.babylon = 0 ∧ 0 < cover Catalog.babylon ∧ supply Catalog.babylon ≠ cover Catalog.babylon := by
  exact ⟨fun _ => 0,fun _ => 1,rfl,by decide,by decide⟩

/-! Jer.51.45 Jer.51.46 Jer.51.47 Jer.51.48 Jer.51.49 Jer.51.50 | babylon israel jerusalem | What direction is given to people escaping from a place of repeated rumours?
The order is to leave Babylon, which has caused deaths in Israel. Even at a distance the survivors are told to remember Jerusalem. A journey away from one city can retain another as its object of remembrance throughout. -/
theorem remember (harms : Catalog.Entry → Talmud.Person → Prop)
    (escapes remembers : Nat → Catalog.Entry → Prop)
    (history : harms Catalog.babylon Catalog.israel)
    (order : ∀ i, escapes i Catalog.babylon → remembers i Catalog.jerusalem) :
    harms Catalog.babylon Catalog.israel ∧ ¬ ∃ i, escapes i Catalog.babylon ∧ ¬ remembers i Catalog.jerusalem := by
  grind

/-! Jer.51.51 Jer.51.52 Jer.51.53 Jer.51.54 Jer.51.55 Jer.51.56 | chaldea babylon | What distinction allows a silenced city and a roar like many waters to coincide?
Babylon’s height cannot prevent spoiling. The cry goes out from Chaldea, the city’s great voice is destroyed, and another wave roars. The sounds must have different owners if they are simultaneous and only one is still audible. -/
theorem manyWatersAgain (voice : Catalog.Entry → Nat)
    (audible : Nat → Prop)
    (wave : Nat)
    (cry : audible (voice Catalog.chaldea))
    (loss : ¬ audible (voice Catalog.babylon))
    (roar : audible wave) :
    wave ≠ voice Catalog.babylon ∧ voice Catalog.chaldea ≠ voice Catalog.babylon := by
  grind

/-! Jer.51.56 Jer.51.57 Jer.51.58 | babylon | What does the loss of wall and gates imply for the labour invested in them?
Leaders fall asleep and the broad wall of Babylon is razed. Under a measure counting only surviving construction, a positive expenditure and zero retained work leave a loss equal to the entire expenditure. -/
theorem wall (labour kept : Catalog.Entry → Nat)
    (work : 0 < labour Catalog.babylon)
    (fire : kept Catalog.babylon = 0) :
    labour Catalog.babylon - kept Catalog.babylon = labour Catalog.babylon ∧ kept Catalog.babylon < labour Catalog.babylon := by
  omega

/-! Jer.51.59 Jer.51.60 Jer.51.61 Jer.51.62 | seraiah-h8304n neriah mahseiah zedekiah judah babylon jeremiah | Which Saraias is to take the book to Babylon and what must happen there first?
The heading gives Saraias son of Nerias son of Maasias on the journey with Sedecias of Juda. Jeremias writes the book and instructs him to read it on arrival. The reader’s patronymic distinguishes him from the chief priest in the next chapter. -/
theorem commission (father : Talmud.Person → Talmud.Person)
    (travels : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (writes : Talmud.Person → Nat)
    (reads : Talmud.Person → Catalog.Entry → Nat)
    (kin : father Catalog.«seraiah-h8304n» = Catalog.neriah ∧ father Catalog.neriah = Catalog.mahseiah)
    (trip : travels Catalog.«seraiah-h8304n» Catalog.zedekiah Catalog.judah Catalog.babylon)
    (order : writes Catalog.jeremiah < reads Catalog.«seraiah-h8304n» Catalog.babylon) :
    father (father Catalog.«seraiah-h8304n») = Catalog.mahseiah ∧ travels Catalog.«seraiah-h8304n» Catalog.zedekiah Catalog.judah Catalog.babylon ∧ reads Catalog.«seraiah-h8304n» Catalog.babylon ≠ writes Catalog.jeremiah := by
  grind

/-! Jer.51.60 Jer.51.61 Jer.51.62 Jer.51.63 Jer.51.64 | jeremiah seraiah-h8304n euphrates babylon | Which action on the Euphrates is conditional on completing the reading?
Jeremias’s instructions to Saraias order a complete reading, tying on the stone, casting the book into the Euphrates and saying that Babylon will sink. If each step happens later than the previous one, the interpretation can neither precede the reading nor be the casting itself. -/
theorem sink (writes finishes : Talmud.Person → Nat)
    (tie : Nat)
    (cast says : Catalog.Entry → Nat)
    (order : writes Catalog.jeremiah < finishes Catalog.«seraiah-h8304n» ∧ finishes Catalog.«seraiah-h8304n» < tie ∧ tie < cast Catalog.euphrates ∧ cast Catalog.euphrates < says Catalog.babylon) :
    writes Catalog.jeremiah + 4 ≤ says Catalog.babylon ∧ finishes Catalog.«seraiah-h8304n» + 2 ≤ cast Catalog.euphrates ∧ says Catalog.babylon ≠ cast Catalog.euphrates := by
  omega

/-! Jer.52.1 Jer.52.2 Jer.52.3 | zedekiah jerusalem judah jehoiakim babylon hamutal jeremiah-h3414g libnah jeremiah | Which Jeremias belongs in the final notice of Sedecias’s accession?
The king’s mother Amital is identified as daughter of Jeremias of Lobna. This is a family entry distinct from the prophet’s. Jerusalem is the seat of the reign in Juda, Joakim the comparison for conduct, and Babylon the object of revolt. -/
theorem libnah :
    let court := (Catalog.zedekiah,Catalog.jerusalem,Catalog.judah,Catalog.jehoiakim,Catalog.babylon)
  let mother := (Catalog.hamutal,Catalog.«jeremiah-h3414g»,Catalog.libnah)
  mother.2.1.slug ≠ Catalog.jeremiah.slug ∧ court.2.1 ≠ mother.2.2 := by
  decide

/-! Jer.52.4 Jer.52.5 Jer.52.6 Jer.52.7 Jer.39.1 Jer.39.2 | nebuchadnezzar babylon jerusalem zedekiah | Why should the fourth-month notices remain separately indexed?
Both accounts begin with the ninth year and tenth month. Chapter 39 gives day five for opening the city, while chapter 52 reports famine on day nine before narrating the breach. The dates belong to different notices. They cannot be merged as a single day solely because the month agrees. -/
theorem days :
    let siege := (Catalog.nebuchadnezzar,Catalog.babylon,Catalog.jerusalem,Catalog.zedekiah,9,10)
  let breach := (11,4,5)
  let hunger := (11,4,9)
  siege.2.2.2.2 = (9,10) ∧ breach.2.1 = hunger.2.1 ∧ hunger.2.2 - breach.2.2 = 4 ∧ breach ≠ hunger := by
  decide

/-! Jer.52.7 Jer.52.8 Jer.52.9 Jer.52.10 Jer.52.11 | zedekiah babylon chaldea arabah jericho riblah hamath judah | What is the last thing Sedecias can see before he is led away?
The route goes from the desert road through capture near Jericho by the Chaldeans to judgment at Reblatha in Emath. The king of Babylon executes the sons before their father’s eyes, then blinds him and takes him away. The journey to Babylon therefore follows the witnessed deaths. -/
theorem stations (saw blind : Talmud.Person → Nat)
    (arrival : Talmud.Person → Catalog.Entry → Nat)
    (events : saw Catalog.zedekiah < blind Catalog.zedekiah ∧ blind Catalog.zedekiah < arrival Catalog.zedekiah Catalog.babylon) :
    let capture := (Catalog.chaldea,Catalog.arabah,Catalog.jericho)
  let court := (Catalog.riblah,Catalog.hamath,Catalog.judah)
  capture.2.2 ≠ court.1 ∧ saw Catalog.zedekiah + 2 ≤ arrival Catalog.zedekiah Catalog.babylon := by
  exact ⟨by decide,by omega⟩

/-! Jer.52.12 Jer.52.13 Jer.52.14 Jer.52.15 Jer.52.16 | nebuzaradan nebuchadnezzar chaldea jerusalem babylon | Why is it incorrect to mark every poor person as deported or every poor person as left?
Nabuzardan comes to Jerusalem in the nineteenth year of Nabuchodonosor. The Chaldeans burn buildings and demolish the wall. Some poor people are carried away to Babylon and others retained for the land. Two such witnesses rule out either uniform classification. -/
theorem twoGroups (acts : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (poor : Nat → Prop)
    (sent : Nat → Catalog.Entry → Prop)
    (setting : acts Catalog.nebuzaradan Catalog.nebuchadnezzar Catalog.chaldea Catalog.jerusalem)
    (someAway : ∃ i, poor i ∧ sent i Catalog.babylon)
    (someStay : ∃ j, poor j ∧ ¬ sent j Catalog.babylon) :
    acts Catalog.nebuzaradan Catalog.nebuchadnezzar Catalog.chaldea Catalog.jerusalem ∧ ¬ (∀ i, poor i → sent i Catalog.babylon) ∧ ¬ (∀ i, poor i → ¬ sent i Catalog.babylon) := by
  grind

/-! Jer.52.17 Jer.52.18 Jer.52.19 Jer.52.20 Jer.27.19 Jer.27.20 Jer.27.21 Jer.27.22 | solomon molten-sea chaldea babylon | What is transported after the temple Sea has been broken up?
The Chaldeans take the bronze to Babylon. The inventory of Solomon’s work gives two pillars, one Sea and twelve oxen, while a total weight is not supplied. Counting those objects separately gives fifteen before breakage and no mass conversion. -/
theorem bronze :
    let origin := (Catalog.solomon,Catalog.«molten-sea»)
  let cargo := (Catalog.chaldea,Catalog.babylon,"brass")
  let counted := [2,1,12]
  origin.2 ≠ cargo.2.1 ∧ counted.sum = 15 ∧ counted[1]? = some 1 := by
  decide

/-! Jer.52.21 Jer.52.22 Jer.52.23 |  | Which totals can be reconstructed from the pillar description?
An eighteen-cubit shaft with a five-cubit capital gives twenty-three cubits if the heights are additive. The twelve-cubit cord measures around the shaft and the four fingers measure thickness. Separately ninety-six hanging ornaments leave four of the hundred outside that count. -/
theorem capitals :
    let vertical := (18,5)
  let crossSection := (12,4)
  vertical.1 + vertical.2 = 23 ∧ crossSection.1 = 12 ∧ 100 - 96 = 4 := by
  decide

/-! Jer.52.24 Jer.52.25 Jer.52.26 Jer.52.27 | seraiah zephaniah nebuzaradan babylon riblah hamath judah | What number is obtained by adding the listed groups taken to Reblatha?
Saraias and Sophonias, three keepers, an officer, seven attendants, the scribe and sixty others give seventy-four if all groups are disjoint. Nabuzardan takes them to Babylon’s king in Reblatha in Emath. This is a separate list from the subsequent deportation totals. -/
theorem prisoners :
    let priests := [Catalog.seraiah,Catalog.zephaniah]
  let transfer := (Catalog.nebuzaradan,Catalog.babylon,Catalog.riblah,Catalog.hamath,Catalog.judah)
  priests.length + 3 + 1 + 7 + 1 + 60 = 74 ∧ transfer.2.2.1 = Catalog.riblah := by
  exact ⟨rfl,rfl⟩

/-! Jer.52.28 Jer.52.29 Jer.52.30 | nebuchadnezzar judah jerusalem nebuzaradan | How does the closing total check the three separate counts?
The seventh year of Nabuchodonosor lists 3,023 Jews, the eighteenth 832 people from Jerusalem, and the twenty-third 745 Jews under Nabuzardan. Summing the counts checks the stated 4,600. The calculation applies to these three entries. -/
theorem deportations :
    let reign := Catalog.nebuchadnezzar
  let records := [(7,Catalog.judah.slug,3023),(18,Catalog.jerusalem.slug,832),(23,Catalog.judah.slug,745)]
  let last := (Catalog.nebuzaradan,reign,23)
  (records.map (fun r => r.2.2)).sum = 4600 ∧ (records.map Prod.fst).getLast? = some last.2.2 := by
  exact ⟨rfl,rfl⟩

/-! Jer.52.31 Jer.52.32 Jer.52.33 Jer.52.34 | evil-merodach jehoiachin judah babylon | How does the last account distinguish release from return to the homeland?
Evilmerodach releases Joachin of Juda in Babylon in the thirty-seventh year of captivity and gives him a continuing place at table. A daily provision before a foreign king is compatible with staying in Babylon. Neither new clothes nor the change of rank specifies a journey home. -/
theorem allowance (frees : Talmud.Person → Talmud.Person → Prop)
    (king : Talmud.Person → Talmud.Person → Prop)
    (table : Talmud.Person → Catalog.Entry → Nat → Prop)
    (life : Nat)
    (release : frees Catalog.«evil-merodach» Catalog.jehoiachin ∧ king Catalog.jehoiachin Catalog.judah)
    (daily : ∀ d, d < life → table Catalog.jehoiachin Catalog.babylon d) :
    frees Catalog.«evil-merodach» Catalog.jehoiachin ∧ king Catalog.jehoiachin Catalog.judah ∧ ¬ ∃ d, d < life ∧ ¬ table Catalog.jehoiachin Catalog.babylon d := by
  grind

end Bible.JeremiahBabylon
