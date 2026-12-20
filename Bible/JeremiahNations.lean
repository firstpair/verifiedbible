import Bible.Catalog

namespace Bible.JeremiahNations

/-! Jer.46.1 Jer.46.2 Jer.25.1 | jeremiah gentile jehoiakim josiah judah neco egypt carchemish euphrates nebuchadnezzar babylon | What synchronizes the oracle on the nations with the earlier address to Juda?
The notice to Jeremias dates the defeat of Nechao of Egypt at Charcamis by the Euphrates to the fourth year of Joakim son of Josias. The earlier heading synchronizes that regnal year with the first of Nabuchodonosor of Babylon. The two headings agree on the year without assigning the same day. -/
theorem carchemish (date : Talmud.Person → Nat → Nat)
    (address : Talmud.Person → Catalog.Entry → Prop)
    (son rules : Talmud.Person → Talmud.Person → Prop)
    (camp : Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (king : Talmud.Person → Catalog.Entry → Prop)
    (heading : address Catalog.jeremiah Catalog.gentile ∧ son Catalog.jehoiakim Catalog.josiah ∧ rules Catalog.jehoiakim Catalog.judah)
    (field : camp Catalog.neco Catalog.egypt Catalog.carchemish Catalog.euphrates ∧ king Catalog.nebuchadnezzar Catalog.babylon)
    (sync : date Catalog.jehoiakim 4 = date Catalog.nebuchadnezzar 1)
    (year : Nat)
    (event : year = date Catalog.jehoiakim 4) :
    address Catalog.jeremiah Catalog.gentile ∧ son Catalog.jehoiakim Catalog.josiah ∧ rules Catalog.jehoiakim Catalog.judah ∧ camp Catalog.neco Catalog.egypt Catalog.carchemish Catalog.euphrates ∧ king Catalog.nebuchadnezzar Catalog.babylon ∧ year = date Catalog.nebuchadnezzar 1 := by
  grind

/-! Jer.46.3 Jer.46.4 Jer.46.5 Jer.46.6 | euphrates | Does the order to arm and mount imply an orderly escape?
The commands to prepare give way to dismay and flight. Even speed does not save the fugitives by the Euphrates. One equipped, swift participant falling there defeats that proposed guarantee. -/
theorem retreat (equipped swift : Nat → Prop)
    (falls : Nat → Catalog.Entry → Prop)
    (rout : ∃ i, equipped i ∧ swift i ∧ falls i Catalog.euphrates) :
    ¬ ∀ i, equipped i → swift i → ¬ falls i Catalog.euphrates := by
  grind

/-! Jer.46.6 Jer.46.7 Jer.46.8 Jer.46.9 Jer.46.10 | egypt nile euphrates cush libya lud | Which river supplies the comparison and which marks the site of defeat?
The flood question is answered by Egypt rising, indexed to the Nile. The day of vengeance is located on the Euphrates. Shield bearers and archers include Ethiopians, Libyans and Lydians. One army can figure in both descriptions without putting its defeat on the river used in the simile. -/
theorem twoRivers :
    let figure := (Catalog.egypt,Catalog.nile)
  let scene := (Catalog.egypt,Catalog.euphrates,[Catalog.cush.slug,Catalog.libya.slug,Catalog.lud.slug])
  figure.1 = scene.1 ∧ figure.2 ≠ scene.2.1 ∧ scene.2.2.length = 3 := by
  decide

/-! Jer.46.11 Jer.46.12 Jer.46.13 Jer.46.14 | gilead egypt jeremiah nebuchadnezzar babylon migdol memphis tahpanhes | What is ruled out by the fruitless search for medicine in Galaad?
Egypt is told to obtain balm while no cure is promised. The message to Jeremias about Nabuchodonosor of Babylon is to be published in three named places in Egypt. The range of its publication adds no exception to the failed treatment. -/
theorem balm (treats cures : Catalog.Entry → Catalog.Entry → Prop)
    (message : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (heard : Catalog.Entry → Prop)
    (ill : treats Catalog.gilead Catalog.egypt ∧ ¬ cures Catalog.gilead Catalog.egypt)
    (word : message Catalog.jeremiah Catalog.nebuchadnezzar Catalog.babylon)
    (places : ∀ p ∈ [Catalog.migdol,Catalog.memphis,Catalog.tahpanhes], heard p) :
    message Catalog.jeremiah Catalog.nebuchadnezzar Catalog.babylon ∧ heard Catalog.memphis ∧ ¬ (∀ x, treats x Catalog.egypt → cures x Catalog.egypt) := by
  exact ⟨word,places _ (by simp),fun h => ill.2 (h _ ill.1)⟩

/-! Jer.46.15 Jer.46.16 Jer.46.17 Jer.46.18 Jer.46.19 | neco egypt memphis tabor-mount carmel-mount | What does the coastal marker distinguish in the paired comparisons?
As the forces of Pharaoh in Egypt fall back, the approaching one is compared to Thabor among mountains and Carmel by the sea. Memphis faces desolation. Swapping the two landscapes would change the ordered comparison even with the same two mountains. -/
theorem mountains :
    let warning := (Catalog.neco,Catalog.egypt,Catalog.memphis)
  let figures := [(Catalog.«tabor-mount»,"mountains"),(Catalog.«carmel-mount»,"sea")]
  warning.2.2 ≠ Catalog.«carmel-mount» ∧ figures[1]? = some (Catalog.«carmel-mount»,"sea") ∧ (Catalog.«tabor-mount»,"sea") ∉ figures := by
  decide

/-! Jer.46.20 Jer.46.21 Jer.46.22 Jer.46.23 Jer.46.24 | egypt | Which direction of attack persists through the changing images?
The fair heifer, fatted calves and hewn forest describe Egypt and its mercenaries. The goad comes from the north and the closing delivery is to a people of the north. The intervening images need not create separate invaders. -/
theorem hirelings (goad delivered : Catalog.Entry → Nat)
    (north : Nat)
    (beginning : goad Catalog.egypt = north)
    (ending : delivered Catalog.egypt = north) :
    goad Catalog.egypt = delivered Catalog.egypt := by
  grind

/-! Jer.46.25 Jer.46.26 | israel egypt neco nebuchadnezzar babylon alexandria thebes | Which parts of the oracle survive a change in the reading of the city name?
The Douay speaks of Alexandria where the Hebrew place is indexed as Thebes. The reference concerns the God of Israel, Egypt and Pharaoh, then delivery to Nabuchodonosor of Babylon followed by renewed habitation. Changing the city field preserves the rest of this record. -/
theorem egyptianReadings :
    let oracle := fun c : Catalog.Entry => (c, Catalog.israel, Catalog.egypt, Catalog.neco, Catalog.nebuchadnezzar, Catalog.babylon)
  (oracle Catalog.alexandria).1 ≠ (oracle Catalog.thebes).1 ∧ (oracle Catalog.alexandria).2 = (oracle Catalog.thebes).2 := by
  exact ⟨by decide,rfl⟩

/-! Jer.46.27 Jer.46.28 | israel | Does the promise of correction in measure threaten total destruction of Jacob?
Israel is promised return and quiet. The closing qualification allows correction but excludes an end of the people. In a count of survivors a strictly positive loss below the original size illustrates both statements together. -/
theorem limits (before loss : Talmud.Person → Nat)
    (measured : 0 < loss Catalog.israel ∧ loss Catalog.israel < before Catalog.israel) :
    0 < before Catalog.israel - loss Catalog.israel ∧ before Catalog.israel - loss Catalog.israel < before Catalog.israel := by
  omega

/-! Jer.47.1 Jer.47.2 Jer.47.3 | jeremiah philistia hophra gaza | Which event is explicitly later than the word against the Philistines?
The heading dates the message to Jeremias before Pharaoh takes Gaza. The rising waters from the north lead to the sound of soldiers and chariots. The heading orders the message and capture, without dating a literal inundation. The Pharaoh key follows the directory identification. -/
theorem waters (word : Talmud.Person → Catalog.Entry → Nat)
    (took : Talmud.Person → Catalog.Entry → Nat)
    (before : word Catalog.jeremiah Catalog.philistia < took Catalog.hophra Catalog.gaza) :
    ¬ took Catalog.hophra Catalog.gaza ≤ word Catalog.jeremiah Catalog.philistia := by
  omega

/-! Jer.47.4 Jer.47.5 | philistia caphtor tyre sidon gaza ashkelon | Which coastal cities lose help in the oracle on the remnant from the island?
The Douay says Cappadocia in the island phrase indexed under Caphtor. The threatened Philistines are linked with Tyre and Sidon. Gaza and Ascalon supply the next pair of local signs. Neither of the first two city entries is in that second pair. -/
theorem helpers :
    let people := (Catalog.philistia,Catalog.caphtor)
  let allies := [Catalog.tyre,Catalog.sidon]
  let signs := [Catalog.gaza,Catalog.ashkelon]
  people.1 ≠ people.2 ∧ allies.filter (fun x => signs.contains x) = [] := by
  decide

/-! Jer.47.5 Jer.47.6 Jer.47.7 | ashkelon | What prevents the requested quiet along the coast of Ascalon?
A plea addresses the sword and asks it to return to its sheath. The reply cites an appointment against Ascalon and the seashore. Under the stated obstacle, quiet requires the charge no longer to be active. -/
theorem sword (charged : Catalog.Entry → Prop)
    (quiet : Prop)
    (answer : charged Catalog.ashkelon → ¬ quiet) : quiet → ¬ charged Catalog.ashkelon := by
  grind

/-! Jer.48.1 Jer.48.2 Jer.48.3 | israel moab nebo kiriathaim misgab heshbon madmen horonaim | What does the place index recover that the opening English clauses express descriptively?
The address to Moab in Israel’s name pairs Nabo and Cariathaim with the strong city, then Hesebon, the command to be silent and the cry from Oronaim. Misgab and Madmen are indexed readings for the corresponding phrases. Retaining the three verses as groups prevents them from migrating to the cry. -/
theorem names :
    let oracle := (Catalog.israel,Catalog.moab,[[Catalog.nebo,Catalog.kiriathaim,Catalog.misgab],[Catalog.heshbon,Catalog.madmen],[Catalog.horonaim]])
  oracle.2.2.map List.length = [3,2,1] ∧ oracle.2.2[2]? = some [Catalog.horonaim] := by
  exact ⟨rfl,rfl⟩

/-! Jer.48.3 Jer.48.4 Jer.48.5 Jer.48.6 | moab luhith horonaim | How can the same news be heard on both an ascent and a descent?
Destruction in Moab is followed by weeping on the ascent of Luith and the cry on the descent of Oronaim. The repeated news supplies no reason to equate the directions or the two sites. -/
theorem slopes (heard : Catalog.Entry → Catalog.Entry → Bool → Prop)
    (up : heard Catalog.moab Catalog.luhith true)
    (down : heard Catalog.moab Catalog.horonaim false) :
    ∃ a b, heard Catalog.moab a true ∧ heard Catalog.moab b false ∧ a ≠ b := by
  exact ⟨Catalog.luhith,Catalog.horonaim,up,down,by decide⟩

/-! Jer.48.7 Jer.48.8 Jer.48.9 Jer.48.10 | moab | Can trust in a bulwark yield a city exempted by the language of the warning?
Moab’s reliance on its works and treasure is followed by a statement extending the spoiler to every city. A fortified city remains within that quantifier regardless of the warning addressed to the destroyer. -/
theorem fortifications (city : Catalog.Entry → Nat → Prop)
    (fortified reached : Nat → Prop)
    (allCities : ∀ c, city Catalog.moab c → reached c) :
    ¬ ∃ c, city Catalog.moab c ∧ fortified c ∧ ¬ reached c := by
  grind

/-! Jer.48.11 Jer.48.12 Jer.48.13 | moab chemosh israel bethel | What changes in the image of wine when the vessels are emptied?
Moab’s undisturbed rest on its lees explains the persistence of flavour before exile. The coming transfer ends that particular condition. The ensuing shame over Chamos is compared with Israel’s trust in Bethel, without identifying the two objects of trust. -/
theorem lees (settled : Catalog.Entry → Nat → Prop)
    (trusts : String → Catalog.Entry → Prop)
    (before after : Nat)
    (wine : settled Catalog.moab before ∧ ¬ settled Catalog.moab after)
    (objects : trusts Catalog.moab.slug Catalog.chemosh ∧ trusts Catalog.israel.slug Catalog.bethel) :
    before ≠ after ∧ trusts Catalog.moab.slug Catalog.chemosh ∧ trusts Catalog.israel.slug Catalog.bethel ∧ Catalog.chemosh ≠ Catalog.bethel := by
  exact ⟨fun e => wine.2 (e ▸ wine.1),objects.1,objects.2,by decide⟩

/-! Jer.48.14 Jer.48.15 Jer.48.16 Jer.48.17 Jer.48.18 Jer.48.19 Jer.48.20 | dibon aroer arnon moab | How is the question at Aroer answered in the announcement by Arnon?
The boast of strength gives way to a broken rod and a thirsty Dibon. The inhabitant of Aroer is asked to question an escapee. The news to be proclaimed at Arnon supplies the content, the defeat of Moab, without naming the escapee. -/
theorem arnon (thirst : Catalog.Entry → Prop)
    (asks : Catalog.Entry → Nat → Prop)
    (tells : Nat → Catalog.Entry → Catalog.Entry → Prop)
    (loss : thirst Catalog.dibon)
    (reply : ∃ i, asks Catalog.aroer i ∧ tells i Catalog.arnon Catalog.moab) :
    thirst Catalog.dibon ∧ ∃ subject, subject = Catalog.moab ∧ ∃ i, asks Catalog.aroer i ∧ tells i Catalog.arnon subject := by
  exact ⟨loss,Catalog.moab,rfl,reply⟩

/-! Jer.48.21 Jer.48.22 Jer.48.23 Jer.48.24 Jer.48.25 | holon-h2473h jahaz mephaath dibon nebo diblathaim kiriathaim beth-gamul baal-meon kerioth-moab bezer moab | How many named places precede the general clause about cities near and far?
The plain list has three groups of three and a final pair. In particular Cariathaim heads one verse and Carioth heads the next. Keeping the two Moabite names distinct gives them different positions in this eleven-item sequence. -/
theorem eleven :
    let towns := [Catalog.«holon-h2473h»,Catalog.jahaz,Catalog.mephaath,Catalog.dibon,Catalog.nebo,Catalog.diblathaim,Catalog.kiriathaim,Catalog.«beth-gamul»,Catalog.«baal-meon»,Catalog.«kerioth-moab»,Catalog.bezer]
  let region := (Catalog.moab,towns)
  region.2.length = 11 ∧ towns[6]? ≠ towns[9]? ∧ towns.drop 9 = [Catalog.«kerioth-moab»,Catalog.bezer] := by
  decide

/-! Jer.48.26 Jer.48.27 Jer.48.28 Jer.48.29 Jer.48.30 Jer.48.31 | moab israel kir | Can the direction of mockery be reversed without changing its former target?
Moab had made Israel a derision. The haughty people are now themselves a derision, told to dwell in the rock, and the speaker laments Moab and the men of the wall, indexed as Kir. The new deriders need not be identified as Israel. -/
theorem mockery (mocks : String → String → Prop)
    (laments : Catalog.Entry → Prop)
    (past : mocks Catalog.moab.slug Catalog.israel.slug)
    (now : ∃ x, mocks x Catalog.moab.slug)
    (grief : laments Catalog.moab ∧ laments Catalog.kir) :
    laments Catalog.kir ∧ ∃ x, mocks x Catalog.moab.slug ∧ mocks Catalog.moab.slug Catalog.israel.slug := by
  grind

/-! Jer.48.31 Jer.48.32 Jer.48.33 | sibmah jazer jazer-sea moab | Which Jazer receives the branches and which Jazer supplies the comparison of mourning?
The lament over Sabama refers to the mourning of Jazer. Its branches reach the sea of Jazer. The loss of harvest and vintage silences joy in Moab. Collapsing the place and the body of water would turn two different relations into the same ordered pair. -/
theorem jazer :
    let tears := (Catalog.sibmah,Catalog.jazer)
  let reach := (Catalog.sibmah,Catalog.«jazer-sea»)
  let song := (Catalog.moab,false)
  tears.1 = reach.1 ∧ tears.2 ≠ reach.2 ∧ song.2 = false := by
  decide

/-! Jer.48.34 Jer.48.35 Jer.48.36 | heshbon elealeh jahaz zoar horonaim nimrim moab kir eglath-shelishiyah | How are the two ranges of crying related to the bad waters of Nemrim?
Hesebon, Eleale and Jasa form one range, Segor and Oronaim another. The heifer phrase has an alternate place reading. The waters of Nemrim are named separately before the lament for Moab and Kir. Indexing a third place reading leaves the water reference intact. -/
theorem nimrim :
    let cries := ([Catalog.heshbon,Catalog.elealeh,Catalog.jahaz],[Catalog.zoar,Catalog.horonaim])
  let account := fun reading : Option Catalog.Entry => (cries,reading,Catalog.nimrim,[Catalog.moab,Catalog.kir])
  (account none).2.2 = (account (some Catalog.«eglath-shelishiyah»)).2.2 ∧ cries.1.length + cries.2.length = 5 := by
  exact ⟨rfl,rfl⟩

/-! Jer.48.37 Jer.48.38 Jer.48.39 Jer.48.40 Jer.48.41 Jer.48.42 | kerioth-moab moab | What does the capture of Carioth do to the image of an open-winged eagle?
Mourning throughout Moab and the broken vessel lead to the attack and the loss of strongholds. A captured stronghold named in the list is enough to disprove a general rule of safety inside them. -/
theorem strongholds (strong : Catalog.Entry → Catalog.Entry → Prop)
    (taken : Catalog.Entry → Prop)
    (fort : strong Catalog.«kerioth-moab» Catalog.moab)
    (fall : taken Catalog.«kerioth-moab») : ¬ ∀ c, strong c Catalog.moab → ¬ taken c := by
  grind

/-! Jer.48.43 Jer.48.44 Jer.48.45 | heshbon sihon moab | Does escaping the pit suffice to escape the sequence of dangers?
The fugitives from fear encounter the pit. Getting up brings the snare, and those escaping the snare find fire at Hesebon and flame from Seon reaching Moab. Each apparent exit is an entry to another stated danger. -/
theorem snare (climbs snared escapes : Nat → Prop)
    (fire : Catalog.Entry → Talmud.Person → Catalog.Entry → Nat → Prop)
    (trap : ∀ p, climbs p → snared p)
    (flame : ∀ p, snared p ∧ escapes p → fire Catalog.heshbon Catalog.sihon Catalog.moab p) :
    ∀ p, climbs p → ¬ fire Catalog.heshbon Catalog.sihon Catalog.moab p → ¬ escapes p := by
  grind

/-! Jer.48.45 Jer.48.46 Jer.48.47 | moab | What would a final, irreversible reading of the captivity omit?
The oracle closes the judgments of Moab with the capture of sons and daughters and a later promise to bring back the captives. Having a later restoration rules out permanent absence after the capture. -/
theorem lastDays (away : Catalog.Entry → Nat → Prop)
    (a b : Nat)
    (loss : away Catalog.moab a)
    (later : a < b ∧ ¬ away Catalog.moab b) :
    away Catalog.moab a ∧ ¬ (∀ t, a ≤ t → away Catalog.moab t) := by
  grind

/-! Jer.49.1 Jer.49.2 Jer.49.3 | ammon rabbah israel gad heshbon ai-h5857h | What is presupposed by the question about possessing Gad’s towns?
The address to Ammon asks whether Israel lacks an heir and predicts a reversal at Rabbath. Hesebon is called to lament over Hai. Conquest alone cannot establish that a family has no heir. -/
theorem gad (heir : Talmud.Person → Talmud.Person → Prop)
    (holds : Catalog.Entry → Talmud.Person → Prop)
    (cries : Catalog.Entry → Catalog.Entry → Prop)
    (capital : Catalog.Entry → Catalog.Entry)
    (city : capital Catalog.ammon = Catalog.rabbah)
    (inheritance : heir Catalog.israel Catalog.gad)
    (occupation : holds Catalog.ammon Catalog.gad)
    (news : cries Catalog.heshbon Catalog.«ai-h5857h») :
    capital Catalog.ammon ≠ Catalog.heshbon ∧ cries Catalog.heshbon Catalog.«ai-h5857h» ∧ ¬ (holds Catalog.ammon Catalog.gad → ¬ heir Catalog.israel Catalog.gad) := by
  rw [city]
  exact ⟨by decide,news,fun h => h occupation inheritance⟩

/-! Jer.49.4 Jer.49.5 Jer.49.6 | ammon | When is the return of Ammon’s captives compatible with the lack of anyone gathering them?
The boast in valleys and treasure is followed by fear on every side. The promise of return is expressly later. A universal claim of abandonment extending beyond the flight would contradict the promise. -/
theorem afterwards (gathered : Catalog.Entry → Nat → Prop)
    (flight home : Nat)
    (thenDay : ¬ gathered Catalog.ammon flight)
    (later : flight < home ∧ gathered Catalog.ammon home) :
    ¬ gathered Catalog.ammon flight ∧ ¬ ∀ t, flight ≤ t → ¬ gathered Catalog.ammon t := by
  grind

/-! Jer.49.7 Jer.49.8 Jer.49.9 Jer.49.10 Jer.49.11 | teman-h8487h edom dedan esau | Why does the appeal to ordinary gleaning sharpen the warning about Esau?
The question about wisdom in Theman opens the address to Edom. Dedan is warned to flee at Esau’s visitation. Ordinary gleaners leave something, while his hiding places are laid bare. In that limited comparison the second remainder is strictly smaller. -/
theorem gleaners (partOf : Catalog.Entry → Catalog.Entry → Prop)
    (warned : Catalog.Entry → Talmud.Person → Prop)
    (ordinary : Nat)
    (hidden : Talmud.Person → Nat)
    (place : partOf Catalog.«teman-h8487h» Catalog.edom)
    (call : warned Catalog.dedan Catalog.esau)
    (gleaning : 0 < ordinary)
    (bare : hidden Catalog.esau = 0) :
    partOf Catalog.«teman-h8487h» Catalog.edom ∧ warned Catalog.dedan Catalog.esau ∧ hidden Catalog.esau < ordinary := by
  grind

/-! Jer.49.12 Jer.49.13 Jer.49.14 Jer.49.15 Jer.49.16 | bozrah | Does dwelling high among rocks avoid the sworn desolation of Bosra?
The cup and the oath are followed by the summons to battle. The comparison even allows an eagle’s height. If every chosen height can be reached, there is no inaccessible refuge among them. -/
theorem height (canReach : Catalog.Entry → Nat → Prop)
    (warning : ∀ h, canReach Catalog.bozrah h) :
    ¬ ∃ threshold, ∀ h, threshold ≤ h → ¬ canReach Catalog.bozrah h := by
  exact fun ⟨h,r⟩ => r h (Nat.le_refl _) (warning h)

/-! Jer.49.17 Jer.49.18 Jer.49.19 Jer.49.20 Jer.49.21 Jer.49.22 | edom teman-h8487h sodom gomorrah jordan red-sea bozrah | Which body of water belongs to the lion and which to the sound of the fall?
The desolation of Edom is compared with Sodom and Gomorrha. The lion comes from the swelling of Jordan. The counsel concerning Theman leads to a cry heard in the Red Sea and the eagle over Bosra. This is a sequence of images and sound, with no vessel specified. -/
theorem fromJordan :
    let judgment := (Catalog.edom,Catalog.«teman-h8487h»,[Catalog.sodom,Catalog.gomorrah])
  let signs := [("lion",Catalog.jordan),("cry",Catalog.«red-sea»),("eagle",Catalog.bozrah)]
  judgment.2.2.length = 2 ∧ signs[0]? = some ("lion",Catalog.jordan) ∧ signs[1]? = some ("cry",Catalog.«red-sea») ∧ Catalog.jordan ≠ Catalog.«red-sea» := by
  decide

/-! Jer.49.23 Jer.49.24 Jer.49.25 Jer.49.26 Jer.49.27 | hamath arpad damascus ben-hadad | Does the sea simile require Damascus to be the location of a storm at sea?
Emath and Arphad hear bad tidings and are troubled as in the sea. The ensuing fire concerns the wall of Damascus and Benadad’s strongholds. Distinct places and predicates let the comparison and the fire hold even without placing a storm in Damascus. -/
theorem troubled :
    ∃ restless storm : Catalog.Entry → Prop, ∃ fire : Catalog.Entry → Talmud.Person → Prop, restless Catalog.hamath ∧ restless Catalog.arpad ∧ fire Catalog.damascus Catalog.«ben-hadad» ∧ ¬ storm Catalog.damascus := by
  exact ⟨fun _ => True,fun _ => False,fun _ _ => True,trivial,trivial,trivial,id⟩

/-! Jer.49.28 Jer.49.29 Jer.49.30 Jer.49.31 Jer.49.32 Jer.49.33 | nebuchadnezzar babylon kedar hazor-h2674k | Which assumed protection fails for the tent dwellers?
The oracle names Cedar and the kingdoms of Asor under attack by Nabuchodonosor of Babylon. Ease, isolation and absence of gates are followed by loss of tents and camels. A settlement satisfying all three conditions can still be reached. -/
theorem tents (threat : Talmud.Person → Catalog.Entry → String → Prop)
    (easy alone gates : Catalog.Entry → Prop)
    (campaign : threat Catalog.nebuchadnezzar Catalog.babylon Catalog.kedar.slug ∧ threat Catalog.nebuchadnezzar Catalog.babylon Catalog.«hazor-h2674k».slug)
    (setting : easy Catalog.«hazor-h2674k» ∧ alone Catalog.«hazor-h2674k» ∧ ¬ gates Catalog.«hazor-h2674k») :
    threat Catalog.nebuchadnezzar Catalog.babylon Catalog.kedar.slug ∧ ¬ ∀ c, easy c ∧ alone c ∧ ¬ gates c → ¬ threat Catalog.nebuchadnezzar Catalog.babylon c.slug := by
  grind

/-! Jer.49.34 Jer.49.35 Jer.49.36 Jer.49.37 Jer.49.38 Jer.49.39 | jeremiah zedekiah judah elam | What does the double negative say about the destinations of Elam’s fugitives?
The word to Jeremias at the beginning of Sedecias’s reign over Juda mentions four winds, dispersion and a later return. No nation without arrivals means that each receives some fugitive. It does not specify one traveller common to all nations. -/
theorem winds (message : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (arrives : Catalog.Entry → Nat → Nat → Prop)
    (date : message Catalog.jeremiah Catalog.zedekiah Catalog.judah)
    (none : ¬ ∃ n, ¬ ∃ p, arrives Catalog.elam p n) :
    message Catalog.jeremiah Catalog.zedekiah Catalog.judah ∧ ∀ n, ∃ p, arrives Catalog.elam p n := by
  refine ⟨date,?_⟩
  intro n
  exact Classical.byContradiction (fun h => none ⟨n,h⟩)

end Bible.JeremiahNations
