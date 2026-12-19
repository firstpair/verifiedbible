import Bible.Catalog

namespace Bible.MachabeesEnvoys

/-! 1Ma.8.1 1Ma.8.2 1Ma.8.3 1Ma.8.4 1Ma.8.5 | machabeus romans galatia spain philip-rome perses ceteans | What variety of reports underlies Judas’s estimate of Roman power?
The reports name tribute in Galatia, mines in Spain and victory over Philip and Perses, the latter called king of the Ceteans. Keeping these under a single report operator separates what reached Judas from independent confirmation of the events. -/
theorem reputation (hears : Talmud.Person → Catalog.Entry → Prop)
    (reportsOf : Catalog.Entry → Catalog.Entry → Prop)
    (reportedDefeat : Catalog.Entry → Talmud.Person → Prop)
    (king : Talmud.Person → Catalog.Entry → Prop)
    (source : hears Catalog.machabeus Catalog.romans)
    (lands : reportsOf Catalog.romans Catalog.galatia ∧ reportsOf Catalog.romans Catalog.spain)
    (rulers : reportedDefeat Catalog.romans Catalog.«philip-rome» ∧ reportedDefeat Catalog.romans Catalog.perses)
    (title : king Catalog.perses Catalog.ceteans) :
    ∃ g a b, hears Catalog.machabeus g ∧ (reportsOf g Catalog.galatia ∧ reportsOf g Catalog.spain) ∧ a ≠ b ∧ (reportedDefeat g a ∧ reportedDefeat g b) ∧ king b Catalog.ceteans := by
  exact ⟨_,_,_,source,lands,by decide,rulers,title⟩

/-! 1Ma.8.6 1Ma.8.7 1Ma.8.8 1Ma.8.9 1Ma.8.10 1Ma.8.11 | antiochus-great asia-kings eumenes india media lydians-ma greece | Is the grant to Eumenes the same report as the attack on Greece?
Antiochus the Great of Asia is reported defeated with his elephants and bound to tribute and hostages. The account of a grant to Eumenes associates lands of Indians, Medes and Lydians with that settlement. Greece enters the following conflict separately. Its key is outside this particular three-item list. -/
theorem lands (ruler : Talmud.Person → Catalog.Entry → Prop)
    (grantReported : Talmud.Person → Talmud.Person → List Catalog.Entry → Prop)
    (warReported : Catalog.Entry → Prop)
    (title : ruler Catalog.«antiochus-great» Catalog.«asia-kings»)
    (gift : grantReported Catalog.«antiochus-great» Catalog.eumenes [Catalog.india,Catalog.media,Catalog.«lydians-ma»])
    (next : warReported Catalog.greece) :
    ∃ k l, ruler k Catalog.«asia-kings» ∧ grantReported k Catalog.eumenes l ∧ warReported Catalog.greece ∧ Catalog.greece ∉ l := by
  exact ⟨_,_,title,gift,next,by decide⟩

/-! 1Ma.8.17 1Ma.8.18 1Ma.8.19 1Ma.8.20 1Ma.8.21 | eupolemus-envoy john-eupolemus jacob-john jason-envoy eleazar-jason machabeus rome greeks-ma israel judah | How far does the account carry each envoy’s ancestry?
Judas sends Eupolemus son of John son of Jacob, and Jason son of Eleazar to Rome in response to Greek oppression of Israel. The Jewish delegation seeks registration as friends. The text supplies an intermediate father in the first chain and another father for the second envoy. -/
theorem fathers (son : Talmud.Person → Talmud.Person → Prop)
    (sent : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (oppress : Catalog.Entry → Talmud.Person → Prop)
    (represents : Talmud.Person → Talmud.Person → Prop)
    (first : son Catalog.«eupolemus-envoy» Catalog.«john-eupolemus» ∧ son Catalog.«john-eupolemus» Catalog.«jacob-john»)
    (second : son Catalog.«jason-envoy» Catalog.«eleazar-jason»)
    (mission : sent Catalog.machabeus Catalog.«eupolemus-envoy» Catalog.rome ∧ sent Catalog.machabeus Catalog.«jason-envoy» Catalog.rome)
    (cause : oppress Catalog.«greeks-ma» Catalog.israel)
    (voice : represents Catalog.machabeus Catalog.judah) :
    ∃ a b f g, f ≠ g ∧ (son a f ∧ son f Catalog.«jacob-john») ∧ son b g ∧ (sent Catalog.machabeus a Catalog.rome ∧ sent Catalog.machabeus b Catalog.rome) ∧ oppress Catalog.«greeks-ma» Catalog.israel ∧ represents Catalog.machabeus Catalog.judah := by
  exact ⟨_,_,_,_,by decide,first,second,mission,cause,voice⟩

/-! 1Ma.8.22 1Ma.8.23 1Ma.8.24 1Ma.8.25 1Ma.8.26 1Ma.8.27 1Ma.8.28 1Ma.8.29 1Ma.8.30 | jerusalem romans judah | How does the sea and land greeting relate to the two directions of aid in the bronze copy?
The copy sent to Jerusalem greets Romans and Jews together. Separate clauses then bind each to respond when war first falls on the other, with provisions about supplies including ships. Both links follow if the two triggers are considered in separate cases. No premise requires two simultaneous first attacks. -/
theorem twoDirections (copyTo : Catalog.Entry → Prop)
    (firstWar aids : String → String → Prop)
    (letter : copyTo Catalog.jerusalem)
    (one : ∀ e, firstWar e Catalog.romans.slug → aids e Catalog.judah.slug)
    (two : ∀ e, firstWar e Catalog.judah.slug → aids e Catalog.romans.slug) :
    ∃ c, copyTo c ∧ ∀ e f, firstWar e Catalog.romans.slug → firstWar f Catalog.judah.slug → aids e Catalog.judah.slug ∧ aids f Catalog.romans.slug := by
  exact ⟨_,letter,fun e f a b => ⟨one e a,two f b⟩⟩

/-! 1Ma.8.31 1Ma.8.32 | judah demetrius-seleucus | How would withholding one arm of the promised response bear on the letter to Demetrius?
The warning makes renewed complaint by the Jews the occasion for justice and war by sea and land. If the promised response is honoured and either arm is absent, the condition cannot have held in that case. -/
theorem warning (complain : Talmud.Person → Talmud.Person → Prop)
    (sea land : Talmud.Person → Prop)
    (terms : complain Catalog.judah Catalog.«demetrius-seleucus» → sea Catalog.«demetrius-seleucus» ∧ land Catalog.«demetrius-seleucus») :
    ¬ sea Catalog.«demetrius-seleucus» ∨ ¬ land Catalog.«demetrius-seleucus» → ¬ complain Catalog.judah Catalog.«demetrius-seleucus» := by
  grind

/-! 1Ma.9.1 1Ma.9.2 1Ma.9.3 1Ma.9.4 | demetrius-seleucus nicanor-ma bacchides-river judea alcimus masaloth arabella galgal-road jerusalem berea-camp | Who takes the road to Galgal after the news about Nicanor?
Demetrius sends Bacchides and Alcimus into Judea after learning of Nicanor’s fall. Their camp at Masaloth in Arabella is on the road toward Galgal. The subsequent approach to Jerusalem in year 152 precedes Berea. A road’s destination and a stop on it are separately named. -/
theorem road (learns : Talmud.Person → Talmud.Person → Prop)
    (sends : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (onRoad : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (next : Catalog.Entry → Catalog.Entry → Prop)
    (news : learns Catalog.«demetrius-seleucus» Catalog.«nicanor-ma»)
    (party : sends Catalog.«demetrius-seleucus» Catalog.«bacchides-river» Catalog.judea ∧ sends Catalog.«demetrius-seleucus» Catalog.alcimus Catalog.judea)
    (camp : onRoad Catalog.masaloth Catalog.arabella Catalog.«galgal-road»)
    (route : next Catalog.jerusalem Catalog.«berea-camp») :
    ∃ k a b c, learns k Catalog.«nicanor-ma» ∧ (sends k a Catalog.judea ∧ sends k b Catalog.judea) ∧ a ≠ b ∧ onRoad c Catalog.arabella Catalog.«galgal-road» ∧ c ≠ Catalog.«galgal-road» ∧ next Catalog.jerusalem Catalog.«berea-camp» := by
  exact ⟨_,_,_,_,news,party,by decide,camp,by decide,route⟩

/-! 1Ma.9.5 1Ma.9.6 1Ma.9.7 1Ma.9.8 1Ma.9.9 1Ma.9.10 | machabeus laisa-camp | How many men had withdrawn before Judas rejected the proposal to escape?
Three thousand chosen men camp at Laisa. At most eight hundred remain as the battle draws near. Even on that upper bound, at least twenty-two hundred have withdrawn. The proposal to regroup later and the answer about honour follow that reduction. -/
theorem left (camp : Talmud.Person → Catalog.Entry → Nat)
    (stayed left : Talmud.Person → Nat)
    (first : camp Catalog.machabeus Catalog.«laisa-camp» = 3000)
    (few : stayed Catalog.machabeus ≤ 800)
    (split : stayed Catalog.machabeus + left Catalog.machabeus = camp Catalog.machabeus Catalog.«laisa-camp») :
    2200 ≤ left Catalog.machabeus ∧ 2 * stayed Catalog.machabeus < left Catalog.machabeus := by
  omega

/-! 1Ma.9.11 1Ma.9.12 1Ma.9.13 1Ma.9.14 1Ma.9.15 1Ma.9.16 1Ma.9.17 1Ma.9.18 | bacchides-river machabeus ashdod | Which part of the opposing force survives the initial success of Judas?
After the deployment and long battle Judas breaks the right wing of Bacchides and pursues it toward Azotus. The left comes up behind. His death and the flight of the survivors follow. Victory against the stronger wing cannot be substituted for victory over both. -/
theorem wings (rightDefeated leftAttacks : Talmud.Person → Talmud.Person → Prop)
    (pursues : Talmud.Person → Catalog.Entry → Prop)
    (dies : Talmud.Person → Prop)
    (right : rightDefeated Catalog.«bacchides-river» Catalog.machabeus)
    (route : pursues Catalog.machabeus Catalog.ashdod)
    (rear : leftAttacks Catalog.«bacchides-river» Catalog.machabeus)
    (loss : dies Catalog.machabeus) :
    ¬ ∀ a b, rightDefeated a b → pursues b Catalog.ashdod → ¬ leftAttacks a b ∨ ¬ dies b := by
  exact fun h => (h _ _ right route).elim (· rear) (· loss)

/-! 1Ma.9.19 1Ma.9.20 1Ma.9.21 1Ma.9.22 | jonathan-apphus machabeus modin-ma simon-thasi israel | Does the lament for Judas claim a complete record of his deeds?
Jonathan and Simon bury their brother in Modin, and Israel mourns the one who saved them. The notice about unwritten deeds explicitly prevents equating the record with every action of the person mourned. -/
theorem burial (buries : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (mourns : Talmud.Person → Talmud.Person → Prop)
    (deed written : Talmud.Person → Nat → Prop)
    (grave : buries Catalog.«jonathan-apphus» Catalog.machabeus Catalog.«modin-ma» ∧ buries Catalog.«simon-thasi» Catalog.machabeus Catalog.«modin-ma»)
    (lament : mourns Catalog.israel Catalog.machabeus)
    (omission : ∃ d, deed Catalog.machabeus d ∧ ¬ written Catalog.machabeus d) :
    ∃ p, (buries Catalog.«jonathan-apphus» p Catalog.«modin-ma» ∧ buries Catalog.«simon-thasi» p Catalog.«modin-ma») ∧ mourns Catalog.israel p ∧ ¬ ∀ d, deed p d → written p d := by
  obtain ⟨d,a,b⟩ := omission
  exact ⟨_,grave,lament,fun h => b (h _ a)⟩

/-! 1Ma.9.23 1Ma.9.24 1Ma.9.25 1Ma.9.26 1Ma.9.27 1Ma.9.28 1Ma.9.29 1Ma.9.30 1Ma.9.31 | bacchides-river israel machabeus jonathan-apphus | Why does the plea for a successor leave the enemy unchanged?
Famine and the rule of Bacchides bring the friends of Judas under persecution in Israel. Those friends choose Jonathan to take his brother’s place against the same opponent. A change of captain preserves the identity of the adversary in the plea. -/
theorem newCaptain (oppressesHouse huntsFriendsOf succeeds chargedAgainst : Talmud.Person → Talmud.Person → Prop)
    (crisis : oppressesHouse Catalog.«bacchides-river» Catalog.israel ∧ huntsFriendsOf Catalog.«bacchides-river» Catalog.machabeus)
    (choice : succeeds Catalog.«jonathan-apphus» Catalog.machabeus)
    (task : chargedAgainst Catalog.«jonathan-apphus» Catalog.«bacchides-river») :
    ∃ a b c, [a,b,c].Nodup ∧ (oppressesHouse c Catalog.israel ∧ huntsFriendsOf c a) ∧ succeeds b a ∧ chargedAgainst b c := by
  exact ⟨_,_,_,by decide,crisis,choice,task⟩

/-! 1Ma.9.32 1Ma.9.33 1Ma.9.34 1Ma.9.35 | jonathan-apphus tekoa asphar simon-thasi bacchides-river jordan nabutheans | Which water marks the brothers’ refuge and which marks their pursuer’s crossing?
Jonathan and Simon flee to the desert of Thecua and camp by Lake Asphar. Bacchides crosses the Jordan on the sabbath. Jonathan sends to the Nabutheans for assistance. The shared refuge and the pursuer’s crossing belong to different water entries. -/
theorem waters (camps : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (crosses appeals : Talmud.Person → Catalog.Entry → Prop)
    (brothers : camps Catalog.«jonathan-apphus» Catalog.tekoa Catalog.asphar ∧ camps Catalog.«simon-thasi» Catalog.tekoa Catalog.asphar)
    (pursuit : crosses Catalog.«bacchides-river» Catalog.jordan)
    (help : appeals Catalog.«jonathan-apphus» Catalog.nabutheans) :
    ∃ a b, a ≠ b ∧ (camps Catalog.«jonathan-apphus» Catalog.tekoa a ∧ camps Catalog.«simon-thasi» Catalog.tekoa a) ∧ crosses Catalog.«bacchides-river» b ∧ appeals Catalog.«jonathan-apphus» Catalog.nabutheans := by
  exact ⟨_,_,by decide,brothers,pursuit,help⟩

/-! 1Ma.9.36 1Ma.9.37 1Ma.9.38 1Ma.9.39 1Ma.9.40 1Ma.9.41 1Ma.9.42 | jambri medeba john-gaddis canaan jonathan-apphus simon-thasi jordan | What connection to Madaba explains the ambush of the wedding party?
The children of Jambri come out of Madaba and seize John. News reaches Jonathan and Simon of a bride from there, daughter of a prince of Chanaan. Remembering John, they ambush the procession and turn the celebration to mourning before returning to the Jordan. The group and town recur in both reports. -/
theorem wedding (seizes : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (bride : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (remembers : Talmud.Person → Talmud.Person → Prop)
    (backTo : Catalog.Entry → Prop)
    (capture : seizes Catalog.jambri Catalog.medeba Catalog.«john-gaddis»)
    (procession : bride Catalog.jambri Catalog.medeba Catalog.canaan)
    (brothers : remembers Catalog.«jonathan-apphus» Catalog.«john-gaddis» ∧ remembers Catalog.«simon-thasi» Catalog.«john-gaddis»)
    (river : backTo Catalog.jordan) :
    ∃ g c p, seizes g c p ∧ bride g c Catalog.canaan ∧ (remembers Catalog.«jonathan-apphus» p ∧ remembers Catalog.«simon-thasi» p) ∧ backTo Catalog.jordan := by
  exact ⟨_,_,_,capture,procession,brothers,river⟩

/-! 1Ma.9.43 1Ma.9.44 1Ma.9.45 1Ma.9.46 1Ma.9.47 1Ma.9.48 1Ma.9.49 | bacchides-river jordan jonathan-apphus jerusalem | How can Jonathan escape when he says there is nowhere to turn aside?
Bacchides approaches the bank on the sabbath. Jordan water, banks, marshes and woods close the ways aside. After battle and an attempted blow Jonathan and his company swim across the river. The opposing force loses a thousand and returns to Jerusalem. The swim is evidence against treating the lateral obstruction as a bar to every route. -/
theorem swim (approaches swims aside returns : Talmud.Person → Catalog.Entry → Prop)
    (loss : Talmud.Person → Nat)
    (bank : approaches Catalog.«bacchides-river» Catalog.jordan)
    (obstacle : ¬ aside Catalog.«jonathan-apphus» Catalog.jordan)
    (escape : swims Catalog.«jonathan-apphus» Catalog.jordan)
    (afterward : loss Catalog.«bacchides-river» = 1000 ∧ returns Catalog.«bacchides-river» Catalog.jerusalem) :
    ∃ p r, approaches p r ∧ (loss p = 1000 ∧ returns p Catalog.jerusalem) ∧ ¬ ∀ q, ¬ aside q r → ¬ swims q r := by
  exact ⟨_,_,bank,afterward,fun h => h _ obstacle escape⟩

/-! 1Ma.9.50 1Ma.9.51 1Ma.9.52 1Ma.9.53 | judea israel jericho emmaus-camp bethoron-pass bethel thamnata phara-town thopo beth-zur gezer jerusalem | How many distinct positions are named before the hostages are confined in Jerusalem?
The first list of fortified sites in Judea has seven names. Bethsura and Gazara follow with the castle. Taking those nine place names and the Jerusalem location of the castle gives ten distinct keys for the positions used against Israel. -/
theorem posts (againstHouse : Catalog.Entry → Talmud.Person → Prop)
    (aim : againstHouse Catalog.judea Catalog.israel) :
    ∃ r, againstHouse r Catalog.israel ∧ let sites := [Catalog.jericho,Catalog.«emmaus-camp»,Catalog.«bethoron-pass»,Catalog.bethel,Catalog.thamnata,Catalog.«phara-town»,Catalog.thopo,Catalog.«beth-zur»,Catalog.gezer,Catalog.jerusalem]; sites.length = 10 ∧ sites.Nodup := by
  exact ⟨_,aim,by decide⟩

/-! 1Ma.9.54 1Ma.9.55 1Ma.9.56 1Ma.9.57 | alcimus bacchides-river | How far does the order against the sanctuary’s inner wall get?
Alcimus begins destruction in the second month of year 153. Incapacity interrupts his work and prevents further orders before his death. Bacchides withdraws and two years of quiet follow. On this sequence the commission predates the withdrawal even though the work is unfinished. -/
theorem unfinished (starts disabled dies leaves : Talmud.Person → Nat)
    (wall : starts Catalog.alcimus < disabled Catalog.alcimus)
    (illness : disabled Catalog.alcimus < dies Catalog.alcimus)
    (withdraw : dies Catalog.alcimus ≤ leaves Catalog.«bacchides-river») :
    starts Catalog.alcimus + 2 ≤ leaves Catalog.«bacchides-river» := by
  omega

/-! 1Ma.9.58 1Ma.9.59 1Ma.9.60 1Ma.9.61 1Ma.9.62 1Ma.9.63 1Ma.9.64 | bacchides-river judea jonathan-apphus bethbessen simon-thasi | What becomes of the plan to take Jonathan in one night?
Advisers recall Bacchides, whose letters to Judea fail when the plan becomes known. Fifty instigators are put to death. Jonathan and Simon fortify Bethbessen, where the force has to fight many days. The projected single night falls short even of the ensuing siege. -/
theorem oneNight (letter : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (fortifies : Talmud.Person → Catalog.Entry → Prop)
    (days : Talmud.Person → Catalog.Entry → Nat)
    (scheme : letter Catalog.«bacchides-river» Catalog.judea Catalog.«jonathan-apphus»)
    (defence : fortifies Catalog.«jonathan-apphus» Catalog.bethbessen ∧ fortifies Catalog.«simon-thasi» Catalog.bethbessen)
    (siege : 2 ≤ days Catalog.«bacchides-river» Catalog.bethbessen) :
    ∃ p c, letter p Catalog.judea Catalog.«jonathan-apphus» ∧ (fortifies Catalog.«jonathan-apphus» c ∧ fortifies Catalog.«simon-thasi» c) ∧ days p c ≠ 1 := by
  exact ⟨_,_,scheme,defence,by omega⟩

/-! 1Ma.9.65 1Ma.9.66 1Ma.9.67 1Ma.9.68 1Ma.9.69 | jonathan-apphus odares phaseron simon-thasi bacchides-river | What distinguishes the operations outside Bethbessen from the sortie within it?
Jonathan leaves Simon in the city and strikes Odares and the children of Phaseron in their tents. Simon comes out and burns the engines. The defeat of Bacchides follows the two actions. The same leader need not be credited with both. -/
theorem twoFronts (strikes burnsEnginesOf : Talmud.Person → Talmud.Person → Prop)
    (attacks : Talmud.Person → Catalog.Entry → Prop)
    (outsideCamp : strikes Catalog.«jonathan-apphus» Catalog.odares ∧ attacks Catalog.«jonathan-apphus» Catalog.phaseron)
    (sortie : burnsEnginesOf Catalog.«simon-thasi» Catalog.«bacchides-river») :
    ∃ a b, a ≠ b ∧ (strikes a Catalog.odares ∧ attacks a Catalog.phaseron) ∧ burnsEnginesOf b Catalog.«bacchides-river» := by
  exact ⟨_,_,by decide,outsideCamp,sortie⟩

/-! 1Ma.9.69 1Ma.9.70 1Ma.9.71 1Ma.9.72 1Ma.9.73 | jonathan-apphus judah israel michmash | How does the agreement about prisoners lead into the notice of judgment at Machmas?
Jonathan offers peace and requests the prisoners. Bacchides returns those taken from Juda and leaves. The cessation of the sword in Israel is followed by Jonathan judging in Machmas. The request and the new office thus bracket the release. -/
theorem truce (request releasedFrom : Talmud.Person → Nat)
    (ceaseIn : Talmud.Person → Nat)
    (judge : Talmud.Person → Catalog.Entry → Nat)
    (talk : request Catalog.«jonathan-apphus» < releasedFrom Catalog.judah)
    (peace : releasedFrom Catalog.judah ≤ ceaseIn Catalog.israel)
    (office : ceaseIn Catalog.israel ≤ judge Catalog.«jonathan-apphus» Catalog.michmash) :
    request Catalog.«jonathan-apphus» < judge Catalog.«jonathan-apphus» Catalog.michmash ∧ releasedFrom Catalog.judah ≤ judge Catalog.«jonathan-apphus» Catalog.michmash := by
  omega

/-! 1Ma.10.1 1Ma.10.2 1Ma.10.3 1Ma.10.4 1Ma.10.5 1Ma.10.6 | alexander-balas antiochus-illustrious acco demetrius-seleucus jonathan-apphus | What makes Demetrius hurry to put an offer before Jonathan?
The account presents Alexander as son of Antiochus and dates his reception at Ptolemais to year 160. Demetrius fears a rival alliance and offers military authority and the release of hostages. Wanting to be first is consistent with subsequently losing the contest for friendship. -/
theorem firstOffer (describedSonOf offers seeksPrecedence : Talmud.Person → Talmud.Person → Prop)
    (received : Talmud.Person → Catalog.Entry → Nat)
    (claim : describedSonOf Catalog.«alexander-balas» Catalog.«antiochus-illustrious»)
    (arrival : received Catalog.«alexander-balas» Catalog.acco = 160)
    (bid : offers Catalog.«demetrius-seleucus» Catalog.«jonathan-apphus» ∧ seeksPrecedence Catalog.«demetrius-seleucus» Catalog.«alexander-balas») :
    ∃ a b, describedSonOf a Catalog.«antiochus-illustrious» ∧ received a Catalog.acco = 160 ∧ (offers b Catalog.«jonathan-apphus» ∧ seeksPrecedence b a) ∧ ∃ wins : Talmud.Person → Prop, wins a ∧ ¬ wins b := by
  exact ⟨_,_,claim,arrival,bid,fun p => p = Catalog.«alexander-balas»,rfl,by decide⟩

/-! 1Ma.10.7 1Ma.10.8 1Ma.10.9 1Ma.10.10 1Ma.10.11 1Ma.10.12 1Ma.10.13 1Ma.10.14 | jonathan-apphus jerusalem bacchides-river beth-zur | How does the account qualify the flight from the strongholds?
Jonathan reads the letters in Jerusalem, restores hostages to their parents and rebuilds the walls. The account of desertion from the strongholds of Bacchides singles out Bethsura as a refuge where some remain. It cannot sustain a universal claim that each site has been emptied. -/
theorem oneHold (repairs fortified : Talmud.Person → Catalog.Entry → Prop)
    (remain : Catalog.Entry → Prop)
    (work : repairs Catalog.«jonathan-apphus» Catalog.jerusalem)
    (hold : fortified Catalog.«bacchides-river» Catalog.«beth-zur»)
    (exceptional : remain Catalog.«beth-zur») :
    ∃ p, repairs p Catalog.jerusalem ∧ ¬ ∀ c, fortified Catalog.«bacchides-river» c → ¬ remain c := by
  exact ⟨_,work,fun h => h _ hold exceptional⟩

/-! 1Ma.10.15 1Ma.10.16 1Ma.10.17 1Ma.10.18 1Ma.10.19 1Ma.10.20 1Ma.10.21 | alexander-balas demetrius-seleucus jonathan-apphus | What links the first king’s promises to the second king’s investiture?
Alexander learns what Demetrius promised Jonathan and hears of his exploits. The letter makes Jonathan friend and high priest. He then puts on the vestment at Tabernacles in the seventh month of year 160. The recipient is shared across the two approaches, while the appointment comes from the rival. -/
theorem appointment (hears : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (appoints : Talmud.Person → Talmud.Person → Prop)
    (vested : Talmud.Person → Nat → Nat → Prop)
    (news : hears Catalog.«alexander-balas» Catalog.«demetrius-seleucus» Catalog.«jonathan-apphus»)
    (office : appoints Catalog.«alexander-balas» Catalog.«jonathan-apphus»)
    (observance : vested Catalog.«jonathan-apphus» 160 7) :
    ∃ a b p, a ≠ b ∧ hears a b p ∧ appoints a p ∧ vested p 160 7 := by
  exact ⟨_,_,_,by decide,news,office,observance⟩

/-! 1Ma.10.22 1Ma.10.23 1Ma.10.24 1Ma.10.25 1Ma.10.26 1Ma.10.27 1Ma.10.28 1Ma.10.46 1Ma.10.47 | demetrius-seleucus judah jonathan-apphus israel alexander-balas | Does Demetrius’s letter about continued friendship establish which side the recipients support?
Demetrius fears Alexander has already secured the Jews. His letter commends their loyalty and offers rewards. Jonathan and the people remember injuries to Israel, reject the words and support Alexander. The praise of fidelity in the letter cannot establish the recipients’ acceptance. -/
theorem twoVoices (addresses recallsInjuryTo aids accepts : Talmud.Person → Talmud.Person → Prop)
    (letter : addresses Catalog.«demetrius-seleucus» Catalog.judah)
    (memory : recallsInjuryTo Catalog.«jonathan-apphus» Catalog.israel)
    (reply : ¬ accepts Catalog.«jonathan-apphus» Catalog.«demetrius-seleucus» ∧ aids Catalog.«jonathan-apphus» Catalog.«alexander-balas») :
    ∃ k p, addresses k Catalog.judah ∧ recallsInjuryTo p Catalog.israel ∧ aids p Catalog.«alexander-balas» ∧ ¬ accepts p k := by
  exact ⟨_,_,letter,memory,reply.2,reply.1⟩

/-! 1Ma.10.29 1Ma.10.30 1Ma.10.31 1Ma.10.32 1Ma.10.33 | judah samaria galilee jerusalem | What is the combined remission if seed and tree fruit are measured in the same unit?
The offer to Juda names thirds of seed and half the fruit of trees, with added towns from Samaria and Galilee. Freedom for Jerusalem, control of the castle and release of captives are separate provisions. On divisible quantities the two remitted shares together equal a sixth of twice the seed plus three times the fruit. -/
theorem shares (extendsTo : Talmud.Person → Catalog.Entry → Prop)
    (freeCity : Catalog.Entry → Prop)
    (seed fruit s f : Nat)
    (district : extendsTo Catalog.judah Catalog.samaria ∧ extendsTo Catalog.judah Catalog.galilee)
    (city : freeCity Catalog.jerusalem)
    (third : 3 * s = seed)
    (half : 2 * f = fruit) :
    ∃ h, (extendsTo h Catalog.samaria ∧ extendsTo h Catalog.galilee) ∧ freeCity Catalog.jerusalem ∧ 6 * (s + f) = 2 * seed + 3 * fruit := by
  exact ⟨_,district,city,by omega⟩

/-! 1Ma.10.34 1Ma.10.35 1Ma.10.36 1Ma.10.37 | judah | How wide is the interval of immunity around one solemn day?
For the Jews the offer protects the appointed day and three days on each side, alongside recurring holy days. Counting relative to one feast gives seven positions even if some coincide with sabbaths. Service in the army and appointment of officials under their own laws are separate articles. -/
theorem immunity (enrol : Talmud.Person → Nat)
    (protectedDay : Talmud.Person → Int → Prop)
    (terms : enrol Catalog.judah = 30000)
    (window : ∀ i, -3 ≤ i → i ≤ 3 → protectedDay Catalog.judah i) :
    ∃ h, enrol h = 30000 ∧ ∀ i : Int, 0 ≤ i → i < 7 → protectedDay h (i - 3) := by
  refine ⟨_,terms,?_⟩
  intro i a b
  apply window <;> omega

/-! 1Ma.10.38 1Ma.10.39 1Ma.10.40 1Ma.10.41 1Ma.10.42 | samaria judea acco jerusalem | What annual sums can be combined without counting unspecified arrears?
The letter places the three towns from Samaria under Judea’s high priest and gives Ptolemais toward sanctuary costs in Jerusalem. The annual fifteen thousand sicles and five thousand for the priests add to twenty thousand if both lines are counted. Earlier unpaid amounts have no figure here. -/
theorem accounts (attached gift : Catalog.Entry → Catalog.Entry → Prop)
    (yearly priests arrears : Nat)
    (towns : attached Catalog.samaria Catalog.judea)
    (site : gift Catalog.acco Catalog.jerusalem)
    (figures : yearly = 15000 ∧ priests = 5000) :
    ∃ c, attached Catalog.samaria Catalog.judea ∧ gift c Catalog.jerusalem ∧ yearly + priests = 20000 ∧ (20000 < yearly + priests + arrears ↔ 0 < arrears) := by
  exact ⟨_,towns,site,by omega,by omega⟩

/-! 1Ma.10.43 1Ma.10.44 1Ma.10.45 1Ma.10.46 1Ma.10.47 | jerusalem judea jonathan-apphus israel alexander-balas | What is the difference between the scope of the offer and its reception?
The promise about debtors seeking refuge at the temple is followed by funding for the sanctuary, the walls of Jerusalem and walls across Judea. Jonathan’s memory of harm to Israel and preference for Alexander show how an offer of both building grants can meet rejection. -/
theorem scopeOfOffer (grant refuge : Catalog.Entry → Prop)
    (remembers aids : Talmud.Person → Talmud.Person → Prop)
    (accepted : Prop)
    (terms : refuge Catalog.jerusalem ∧ grant Catalog.jerusalem ∧ grant Catalog.judea)
    (response : remembers Catalog.«jonathan-apphus» Catalog.israel ∧ aids Catalog.«jonathan-apphus» Catalog.«alexander-balas» ∧ ¬ accepted) :
    ∃ p, remembers p Catalog.israel ∧ aids p Catalog.«alexander-balas» ∧ ¬ (refuge Catalog.jerusalem → grant Catalog.jerusalem → grant Catalog.judea → accepted) := by
  exact ⟨_,response.1,response.2.1,fun h => response.2.2 (h terms.1 terms.2.1 terms.2.2)⟩

/-! 1Ma.10.48 1Ma.10.49 1Ma.10.50 1Ma.10.51 1Ma.10.52 1Ma.10.53 1Ma.10.54 1Ma.10.55 1Ma.10.56 | alexander-balas demetrius-seleucus ptolemee-egypt egypt acco | What earlier event does Alexander invoke in his request for marriage?
The battle ends in the death of Demetrius. Alexander then cites his victory in the proposal to Ptolemee of Egypt. Ptolemee’s answer calls for a meeting at Ptolemais. The fighting and the requested meeting refer to different royal counterparts. -/
theorem appealToEgypt (defeats petitions : Talmud.Person → Talmud.Person → Prop)
    (reigns proposesMeeting : Talmud.Person → Catalog.Entry → Prop)
    (victory : defeats Catalog.«alexander-balas» Catalog.«demetrius-seleucus»)
    (request : petitions Catalog.«alexander-balas» Catalog.«ptolemee-egypt»)
    (reply : reigns Catalog.«ptolemee-egypt» Catalog.egypt ∧ proposesMeeting Catalog.«ptolemee-egypt» Catalog.acco) :
    ∃ k a b, defeats k a ∧ petitions k b ∧ a ≠ b ∧ reigns b Catalog.egypt ∧ proposesMeeting b Catalog.acco := by
  exact ⟨_,_,_,victory,request,by decide,reply⟩

/-! 1Ma.10.57 1Ma.10.58 1Ma.10.59 1Ma.10.60 | ptolemee-egypt egypt acco cleopatra-ptolemee alexander-balas jonathan-apphus | Which connections converge at Ptolemais in year 162?
Ptolemee comes from Egypt with Cleopatra. She marries Alexander there and Jonathan comes on Alexander’s invitation to meet both kings. The shared site ties the family transaction to a second encounter involving a visitor. -/
theorem meeting (travels : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (daughter invites : Talmud.Person → Talmud.Person → Prop)
    (marries meets : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (route : travels Catalog.«ptolemee-egypt» Catalog.egypt Catalog.acco)
    (family : daughter Catalog.«cleopatra-ptolemee» Catalog.«ptolemee-egypt»)
    (wedding : marries Catalog.«cleopatra-ptolemee» Catalog.«alexander-balas» Catalog.acco)
    (call : invites Catalog.«alexander-balas» Catalog.«jonathan-apphus»)
    (visit : meets Catalog.«jonathan-apphus» Catalog.«alexander-balas» Catalog.acco ∧ meets Catalog.«jonathan-apphus» Catalog.«ptolemee-egypt» Catalog.acco) :
    ∃ a b c d s, travels a Catalog.egypt s ∧ daughter b a ∧ marries b c s ∧ invites c d ∧ meets d c s ∧ meets d a s := by
  exact ⟨_,_,_,_,_,route,family,wedding,call,visit⟩

/-! 1Ma.10.61 1Ma.10.62 1Ma.10.63 1Ma.10.64 1Ma.10.65 1Ma.10.66 | israel jonathan-apphus jerusalem | What is the fate of the accusation when Jonathan receives the purple?
Accusers from Israel are ignored. Jonathan’s clothing, the proclamation against further complaints and his elevation to office precede the return to Jerusalem. Their flight occurs after the public display, so bringing an accusation did not prevent his promotion. -/
theorem proclamation (accusersFrom : Talmud.Person → Talmud.Person → Prop)
    (promoted : Talmud.Person → Prop)
    (back : Talmud.Person → Catalog.Entry → Prop)
    (charges : accusersFrom Catalog.israel Catalog.«jonathan-apphus»)
    (office : promoted Catalog.«jonathan-apphus»)
    (returnTrip : back Catalog.«jonathan-apphus» Catalog.jerusalem) :
    ¬ ∀ p, accusersFrom Catalog.israel p → back p Catalog.jerusalem → ¬ promoted p := by
  exact fun h => h _ charges returnTrip office

/-! 1Ma.10.67 1Ma.10.68 1Ma.10.69 1Ma.10.70 1Ma.10.71 1Ma.10.72 1Ma.10.73 | demetrius-crete demetrius-seleucus caphtor alexander-balas antioch apollonius-demetrius celesyria jonathan-apphus jabneel | Which Demetrius commissions the challenge to come down to the plain?
The son comes from Crete in year 165. Alexander returns to Antioch. Apollonius of Celesyria, appointed by the arriving king, challenges Jonathan from Jamnia and invokes cavalry and the lack of cover. The father’s earlier death need cause no conflict of identity. -/
theorem fromCrete (son appoints : Talmud.Person → Talmud.Person → Prop)
    (fromSite returns governs : Talmud.Person → Catalog.Entry → Prop)
    (challenges : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (family : son Catalog.«demetrius-crete» Catalog.«demetrius-seleucus»)
    (island : fromSite Catalog.«demetrius-crete» Catalog.caphtor)
    (reaction : returns Catalog.«alexander-balas» Catalog.antioch)
    (commission : appoints Catalog.«demetrius-crete» Catalog.«apollonius-demetrius»)
    (office : governs Catalog.«apollonius-demetrius» Catalog.celesyria)
    (letter : challenges Catalog.«apollonius-demetrius» Catalog.«jonathan-apphus» Catalog.jabneel) :
    ∃ k f p, son k f ∧ k ≠ f ∧ fromSite k Catalog.caphtor ∧ returns Catalog.«alexander-balas» Catalog.antioch ∧ appoints k p ∧ governs p Catalog.celesyria ∧ challenges p Catalog.«jonathan-apphus» Catalog.jabneel := by
  exact ⟨_,_,_,family,by decide,island,reaction,commission,office,letter⟩

/-! 1Ma.10.74 1Ma.10.75 1Ma.10.76 | jonathan-apphus jerusalem simon-thasi apollonius-demetrius joppa | Did the garrison keep the gates of Joppe closed throughout the encounter?
Jonathan leaves Jerusalem with ten thousand, joined by Simon. At Joppe the garrison of Apollonius initially excludes him, but the city opens under siege. The two gate reports belong to different stages. -/
theorem joppe (leaves garrison captures : Talmud.Person → Catalog.Entry → Prop)
    (joins : Talmud.Person → Talmud.Person → Prop)
    (gate : Catalog.Entry → Nat → Bool)
    (a b : Nat)
    (march : leaves Catalog.«jonathan-apphus» Catalog.jerusalem ∧ joins Catalog.«simon-thasi» Catalog.«jonathan-apphus»)
    (post : garrison Catalog.«apollonius-demetrius» Catalog.joppa)
    (closed : gate Catalog.joppa a = false)
    (opened : gate Catalog.joppa b = true)
    (city : captures Catalog.«jonathan-apphus» Catalog.joppa) :
    ∃ c, (leaves Catalog.«jonathan-apphus» Catalog.jerusalem ∧ joins Catalog.«simon-thasi» Catalog.«jonathan-apphus») ∧ garrison Catalog.«apollonius-demetrius» c ∧ captures Catalog.«jonathan-apphus» c ∧ a ≠ b := by
  exact ⟨_,march,post,city,by grind⟩

/-! 1Ma.10.77 1Ma.10.78 1Ma.10.79 1Ma.10.80 1Ma.10.81 1Ma.10.82 | apollonius-demetrius jonathan-apphus ashdod simon-thasi | What share of the cavalry is left in ambush before Simon attacks?
Apollonius takes three thousand horsemen toward Azotus and leaves a thousand behind. Jonathan holds his men in position as the horses tire. Simon attacks after that. If the ambush comes out of that force, it is a third of the total and half the remainder. -/
theorem cavalry (horse hidden : Talmud.Person → Nat)
    (stands : Talmud.Person → Catalog.Entry → Prop)
    (attacks : Talmud.Person → Prop)
    (counts : horse Catalog.«apollonius-demetrius» = 3000 ∧ hidden Catalog.«apollonius-demetrius» = 1000)
    (defence : stands Catalog.«jonathan-apphus» Catalog.ashdod)
    (counter : attacks Catalog.«simon-thasi») :
    ∃ a, stands Catalog.«jonathan-apphus» Catalog.ashdod ∧ attacks Catalog.«simon-thasi» ∧ horse a = 3 * hidden a ∧ horse a - hidden a = 2 * hidden a := by
  exact ⟨Catalog.«apollonius-demetrius»,defence,counter,by omega,by omega⟩

/-! 1Ma.10.83 1Ma.10.84 1Ma.10.85 1Ma.10.86 1Ma.10.87 1Ma.10.88 1Ma.10.89 | bethdagon-temple ashdod jonathan-apphus ashkelon jerusalem alexander-balas ekron | What different receptions follow the rout on the plain?
Fugitives seek safety in Bethdagon at Azotus, where Jonathan burns the city and temple. The combined toll includes deaths by sword and fire. Ascalon receives him with honour. He returns to Jerusalem and Alexander sends the buckle and grants Accaron. The place of refuge and the place of welcome have different keys. -/
theorem contrasts (refugeAt : Catalog.Entry → Catalog.Entry → Prop)
    (burns welcomed returns : Talmud.Person → Catalog.Entry → Prop)
    (grants : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (temple : refugeAt Catalog.«bethdagon-temple» Catalog.ashdod)
    (fire : burns Catalog.«jonathan-apphus» Catalog.ashdod)
    (honour : welcomed Catalog.«jonathan-apphus» Catalog.ashkelon)
    (back : returns Catalog.«jonathan-apphus» Catalog.jerusalem)
    (reward : grants Catalog.«alexander-balas» Catalog.«jonathan-apphus» Catalog.ekron) :
    ∃ p a b, a ≠ b ∧ refugeAt Catalog.«bethdagon-temple» a ∧ burns p a ∧ welcomed p b ∧ returns p Catalog.jerusalem ∧ grants Catalog.«alexander-balas» p Catalog.ekron := by
  exact ⟨_,_,_,by decide,temple,fire,honour,back,reward⟩

/-! 1Ma.11.1 1Ma.11.2 1Ma.11.3 1Ma.11.4 1Ma.11.5 | ptolemee-egypt egypt syria alexander-balas jonathan-apphus ashdod | Could the welcome in Syria and the design against Alexander coexist?
The account attributes to the king of Egypt a fleet and a design on Alexander’s realm. Alexander orders a welcome in Syria as for a father-in-law. Ptolemee installs garrisons and hears accusations at Azotus against Jonathan in silence. A welcome ordered by the host does not prove the visitor loyal. -/
theorem welcome (rules enters : Talmud.Person → Catalog.Entry → Prop)
    (targets welcomes : Talmud.Person → Talmud.Person → Prop)
    (hearsCharge : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (fleet : rules Catalog.«ptolemee-egypt» Catalog.egypt ∧ enters Catalog.«ptolemee-egypt» Catalog.syria)
    (aim : targets Catalog.«ptolemee-egypt» Catalog.«alexander-balas»)
    (order : welcomes Catalog.«alexander-balas» Catalog.«ptolemee-egypt»)
    (report : hearsCharge Catalog.«ptolemee-egypt» Catalog.«jonathan-apphus» Catalog.ashdod) :
    ∃ p, (rules p Catalog.egypt ∧ enters p Catalog.syria) ∧ hearsCharge p Catalog.«jonathan-apphus» Catalog.ashdod ∧ ¬ ∀ k, welcomes k p → ¬ targets p k := by
  exact ⟨_,fleet,report,fun h => h _ order aim⟩

/-! 1Ma.11.6 1Ma.11.7 1Ma.11.8 1Ma.11.9 | jonathan-apphus ptolemee-egypt joppa eleutherus jerusalem seleucia demetrius-crete alexander-balas | How far does the account place Jonathan alongside Ptolemee on the coast?
The meeting and lodging are at Joppe. Jonathan escorts the king to the Eleutherus and returns to Jerusalem. Dominion over coastal cities to Seleucia and the approach to Demetrius against Alexander belong to Ptolemee. The two endpoints are distinguishable. -/
theorem escort (meets escorts : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (back reaches : Talmud.Person → Catalog.Entry → Prop)
    (approachesAgainst : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (greeting : meets Catalog.«jonathan-apphus» Catalog.«ptolemee-egypt» Catalog.joppa)
    (river : escorts Catalog.«jonathan-apphus» Catalog.«ptolemee-egypt» Catalog.eleutherus)
    (home : back Catalog.«jonathan-apphus» Catalog.jerusalem)
    (coast : reaches Catalog.«ptolemee-egypt» Catalog.seleucia)
    (plot : approachesAgainst Catalog.«ptolemee-egypt» Catalog.«demetrius-crete» Catalog.«alexander-balas») :
    ∃ a b r c, meets a b Catalog.joppa ∧ escorts a b r ∧ back a Catalog.jerusalem ∧ reaches b c ∧ r ≠ c ∧ approachesAgainst b Catalog.«demetrius-crete» Catalog.«alexander-balas» := by
  exact ⟨_,_,_,_,greeting,river,home,coast,by decide,plot⟩

/-! 1Ma.11.9 1Ma.11.10 1Ma.11.11 1Ma.11.12 1Ma.11.13 1Ma.11.14 | ptolemee-egypt alexander-balas demetrius-crete antioch cilicia egypt asia-kings | Who wears two crowns while Alexander is in Cilicia?
The narrator attributes the accusation to covetousness. Ptolemee gives his daughter to Demetrius in place of Alexander and enters Antioch with the crowns of Egypt and Asia. The account gives the two crowns to a single wearer and places Alexander elsewhere. -/
theorem crowns (transfers : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (present crownedFor : Talmud.Person → Catalog.Entry → Prop)
    (change : transfers Catalog.«ptolemee-egypt» Catalog.«alexander-balas» Catalog.«demetrius-crete»)
    (places : present Catalog.«ptolemee-egypt» Catalog.antioch ∧ present Catalog.«alexander-balas» Catalog.cilicia)
    (rule : crownedFor Catalog.«ptolemee-egypt» Catalog.egypt ∧ crownedFor Catalog.«ptolemee-egypt» Catalog.«asia-kings») :
    ∃ p a b, transfers p Catalog.«alexander-balas» Catalog.«demetrius-crete» ∧ (present p Catalog.antioch ∧ present Catalog.«alexander-balas» Catalog.cilicia) ∧ a ≠ b ∧ crownedFor p a ∧ crownedFor p b := by
  exact ⟨_,_,_,change,places,by decide,rule⟩

/-! 1Ma.11.15 1Ma.11.16 1Ma.11.17 1Ma.11.18 1Ma.11.19 | alexander-balas arabia zabdiel-arabia ptolemee-egypt demetrius-crete | Did flight to Arabia secure the protection Alexander sought?
After the battle Alexander flees to Arabia for protection. Zabdiel the Arabian sends his head to Ptolemee, whose own death follows on the third day. Demetrius reigns in year 167. The named act in the place of refuge supplies a counterexample to safety following merely from reaching it. -/
theorem refuge (fleesTo fromRegion : Talmud.Person → Catalog.Entry → Prop)
    (sendsHead : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (dies : Talmud.Person → Prop)
    (reign : Talmud.Person → Nat)
    (flight : fleesTo Catalog.«alexander-balas» Catalog.arabia)
    (origin : fromRegion Catalog.«zabdiel-arabia» Catalog.arabia)
    (endOfKing : sendsHead Catalog.«zabdiel-arabia» Catalog.«alexander-balas» Catalog.«ptolemee-egypt»)
    (afterward : dies Catalog.«ptolemee-egypt» ∧ reign Catalog.«demetrius-crete» = 167) :
    ∃ p k, fromRegion p Catalog.arabia ∧ (dies k ∧ reign Catalog.«demetrius-crete» = 167) ∧ ¬ ∀ a, fleesTo a Catalog.arabia → ¬ sendsHead p a k := by
  exact ⟨_,_,origin,afterward,fun h => h _ flight endOfKing⟩

/-! 1Ma.11.20 1Ma.11.21 1Ma.11.22 1Ma.11.23 1Ma.11.24 1Ma.11.25 1Ma.11.26 1Ma.11.27 | jonathan-apphus judea jerusalem demetrius-crete acco israel | Does Jonathan abandon the siege on being summoned to Ptolemais?
Jonathan gathers men from Judea against the castle of Jerusalem. After a complaint Demetrius summons him. He orders the siege continued and goes with elders of Israel and gifts. Confirmation in office follows. Personal attendance and a continuing order to besiege the castle coexist. -/
theorem summons (mobilises : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (summons : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (withEldersOf : Talmud.Person → Talmud.Person → Prop)
    (attends maintains : Talmud.Person → Catalog.Entry → Prop)
    (start : mobilises Catalog.«jonathan-apphus» Catalog.judea Catalog.jerusalem)
    (call : summons Catalog.«demetrius-crete» Catalog.«jonathan-apphus» Catalog.acco)
    (elders : withEldersOf Catalog.«jonathan-apphus» Catalog.israel)
    (answer : attends Catalog.«jonathan-apphus» Catalog.acco ∧ maintains Catalog.«jonathan-apphus» Catalog.jerusalem) :
    ∃ p, mobilises p Catalog.judea Catalog.jerusalem ∧ summons Catalog.«demetrius-crete» p Catalog.acco ∧ withEldersOf p Catalog.israel ∧ ¬ (attends p Catalog.acco → ¬ maintains p Catalog.jerusalem) := by
  exact ⟨_,start,call,elders,fun h => h answer.1 answer.2⟩

/-! 1Ma.11.28 1Ma.11.29 1Ma.11.30 1Ma.11.31 1Ma.11.32 1Ma.11.33 1Ma.11.37 | jonathan-apphus judea samaria demetrius-crete judah lasthenes | How does the outer greeting differ from that of the enclosed letter?
Jonathan offers three hundred talents for tribute relief concerning Judea, the districts and Samaria. Demetrius addresses Jonathan and the Jewish nation and encloses a letter addressed to Lasthenes. The order to give a copy to Jonathan does not make him the inner addressee. -/
theorem copy (request : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (outerGreeting innerGreeting copyFor : Talmud.Person → Talmud.Person → Prop)
    (sum : request Catalog.«jonathan-apphus» Catalog.judea Catalog.samaria = 300)
    (envelope : outerGreeting Catalog.«demetrius-crete» Catalog.«jonathan-apphus» ∧ outerGreeting Catalog.«demetrius-crete» Catalog.judah)
    (inside : innerGreeting Catalog.«demetrius-crete» Catalog.lasthenes)
    (delivery : copyFor Catalog.«demetrius-crete» Catalog.«jonathan-apphus») :
    ∃ k p q, request p Catalog.judea Catalog.samaria = 300 ∧ (outerGreeting k p ∧ outerGreeting k Catalog.judah) ∧ innerGreeting k q ∧ copyFor k p ∧ p ≠ q := by
  exact ⟨_,_,_,sum,envelope,inside,delivery,by decide⟩

/-! 1Ma.11.34 1Ma.11.35 1Ma.11.36 1Ma.11.37 | samaria judea apherema lod ramatha-district jerusalem | What exactly is counted as three in the fiscal grant?
The letter enumerates Apherema, Lydda and Ramatha with their confines, transferred from Samaria to Judea for those sacrificing in Jerusalem. The subsequent remission of tithes and tribute supplies additional terms. Jerusalem is the sacrificial centre outside the list of three. -/
theorem districts (transfer : Catalog.Entry → Catalog.Entry → List Catalog.Entry → Prop)
    (recital : transfer Catalog.samaria Catalog.judea [Catalog.apherema,Catalog.lod,Catalog.«ramatha-district»]) :
    ∃ towns, transfer Catalog.samaria Catalog.judea towns ∧ towns.length = 3 ∧ towns.Nodup ∧ Catalog.jerusalem ∉ towns := by
  exact ⟨_,recital,by decide⟩

/-! 1Ma.11.38 1Ma.11.39 1Ma.11.40 1Ma.11.54 1Ma.11.55 | tryphon alexander-balas antiochus-alexander emalchuel arabia demetrius-crete | Whose grievance does Tryphon exploit on behalf of a child?
Demetrius dismisses his inherited forces while retaining foreign troops from the islands. Tryphon, formerly with Alexander, approaches Emalchuel the Arabian who raised Alexander’s son Antiochus. Men dismissed by Demetrius later join the young king. The retained island force need not be counted among them. -/
theorem dismissed (served son raised : Talmud.Person → Talmud.Person → Prop)
    (origin : Talmud.Person → Catalog.Entry → Prop)
    (dismissed joins : Talmud.Person → Nat → Prop)
    (formerly : served Catalog.tryphon Catalog.«alexander-balas»)
    (boy : son Catalog.«antiochus-alexander» Catalog.«alexander-balas»)
    (keeper : raised Catalog.emalchuel Catalog.«antiochus-alexander» ∧ origin Catalog.emalchuel Catalog.arabia)
    (troops : ∃ u, dismissed Catalog.«demetrius-crete» u ∧ joins Catalog.«antiochus-alexander» u) :
    ∃ a b c u, served Catalog.tryphon a ∧ son b a ∧ (raised c b ∧ origin c Catalog.arabia) ∧ dismissed Catalog.«demetrius-crete» u ∧ joins b u := by
  obtain ⟨u,h⟩ := troops
  exact ⟨_,_,_,u,formerly,boy,keeper,h⟩

/-! 1Ma.11.41 1Ma.11.42 1Ma.11.43 1Ma.11.44 1Ma.11.45 1Ma.11.46 1Ma.11.47 1Ma.11.48 | jonathan-apphus demetrius-crete jerusalem israel antioch | How large is the company sent to Antioch relative to the recorded gathering there?
Jonathan asks Demetrius to remove garrisons fighting Israel in Jerusalem. The king promises help and asks for troops. Three thousand go to Antioch. The gathering against the king is reported at 120,000, forty times the company sent. The later toll is a different count. -/
theorem appealForAid (asks : Talmud.Person → Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (sent : Talmud.Person → Catalog.Entry → Nat)
    (crowd losses : Catalog.Entry → Nat)
    (appeal : asks Catalog.«jonathan-apphus» Catalog.«demetrius-crete» Catalog.jerusalem Catalog.israel)
    (company : sent Catalog.«jonathan-apphus» Catalog.antioch = 3000)
    (city : crowd Catalog.antioch = 120000)
    (toll : losses Catalog.antioch = 100000) :
    ∃ p c, asks p Catalog.«demetrius-crete» Catalog.jerusalem Catalog.israel ∧ crowd c = 40 * sent p c ∧ losses c < crowd c := by
  exact ⟨_,Catalog.antioch,appeal,by omega,by omega⟩

/-! 1Ma.11.47 1Ma.11.48 1Ma.11.49 1Ma.11.50 1Ma.11.51 1Ma.11.52 1Ma.11.53 | jonathan-apphus judah demetrius-crete jerusalem | What becomes of the promise after peace returns to the capital?
The Jewish troops prevail, the city asks for peace and the soldiers return to Jerusalem with spoils and honour. Once secure, Demetrius fails to reward Jonathan as promised. Honouring the contingent is consistent with failing the leader who sent it. -/
theorem honour (honours rewards sends : Talmud.Person → Talmud.Person → Prop)
    (returns : Talmud.Person → Catalog.Entry → Prop)
    (force : sends Catalog.«jonathan-apphus» Catalog.judah)
    (troops : honours Catalog.«demetrius-crete» Catalog.judah ∧ returns Catalog.judah Catalog.jerusalem)
    (failure : ¬ rewards Catalog.«demetrius-crete» Catalog.«jonathan-apphus») :
    ¬ ∀ p g, sends p g → honours Catalog.«demetrius-crete» g → returns g Catalog.jerusalem → rewards Catalog.«demetrius-crete» p := by
  exact fun h => failure (h _ _ force troops.1 troops.2)

/-! 1Ma.11.54 1Ma.11.55 1Ma.11.56 1Ma.11.57 1Ma.11.58 1Ma.11.59 | demetrius-crete tryphon antioch antiochus-alexander jonathan-apphus simon-thasi tyre egypt | Who receives the jurisdiction from Tyre to Egypt?
After Demetrius flees and Tryphon takes Antioch, young Antiochus confirms Jonathan’s high priesthood and sends privileges. His brother Simon receives the coastal jurisdiction. The two grants have distinct named recipients. -/
theorem brothers (master : Talmud.Person → Catalog.Entry → Prop)
    (flees : Talmud.Person → Prop)
    (confirms : Talmud.Person → Talmud.Person → Prop)
    (governs : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (change : flees Catalog.«demetrius-crete» ∧ master Catalog.tryphon Catalog.antioch)
    (priest : confirms Catalog.«antiochus-alexander» Catalog.«jonathan-apphus»)
    (region : governs Catalog.«simon-thasi» Catalog.tyre Catalog.egypt) :
    ∃ a b, (flees Catalog.«demetrius-crete» ∧ master Catalog.tryphon Catalog.antioch) ∧ confirms Catalog.«antiochus-alexander» a ∧ governs b Catalog.tyre Catalog.egypt ∧ a ≠ b := by
  exact ⟨_,_,change,priest,region,by decide⟩

/-! 1Ma.11.60 1Ma.11.61 1Ma.11.62 | jonathan-apphus syria ashkelon gaza jerusalem damascus | Why are Jerusalem and Damascus separate destinations in Jonathan’s march?
Syrian forces join him and Ascalon receives him. Gaza resists, then asks for terms. The hostages from Gaza are sent to Jerusalem while Jonathan travels as far as Damascus. The two movements have different destinations. -/
theorem coast (joinedBy welcomed travels : Talmud.Person → Catalog.Entry → Prop)
    (hostages : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (allies : joinedBy Catalog.«jonathan-apphus» Catalog.syria)
    (first : welcomed Catalog.«jonathan-apphus» Catalog.ashkelon)
    (pledges : hostages Catalog.«jonathan-apphus» Catalog.gaza Catalog.jerusalem)
    (march : travels Catalog.«jonathan-apphus» Catalog.damascus) :
    ∃ p a b, joinedBy p Catalog.syria ∧ welcomed p Catalog.ashkelon ∧ hostages p Catalog.gaza a ∧ travels p b ∧ a ≠ b := by
  exact ⟨_,_,_,allies,first,pledges,march,by decide⟩

/-! 1Ma.11.63 1Ma.11.64 1Ma.11.65 1Ma.11.66 1Ma.11.67 1Ma.11.68 1Ma.11.69 | jonathan-apphus demetrius-crete kedesh galilee simon-thasi beth-zur chinnereth hazor | Where do the two brothers act after the news from Cades?
Jonathan hears of Demetrius’s officers at Cades in Galilee. Simon takes Bethsura after a siege. Jonathan’s own route runs from the water of Genesar to the plain of Asor, where the opposing force has arranged an ambush. Distinct sites and leaders attach to these operations. -/
theorem camps (hearsOf : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (takes : Talmud.Person → Catalog.Entry → Prop)
    (march : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (report : hearsOf Catalog.«jonathan-apphus» Catalog.«demetrius-crete» Catalog.kedesh Catalog.galilee)
    (town : takes Catalog.«simon-thasi» Catalog.«beth-zur»)
    (water : march Catalog.«jonathan-apphus» Catalog.chinnereth Catalog.hazor) :
    ∃ a b, a ≠ b ∧ hearsOf a Catalog.«demetrius-crete» Catalog.kedesh Catalog.galilee ∧ takes b Catalog.«beth-zur» ∧ march a Catalog.chinnereth Catalog.hazor := by
  exact ⟨_,_,by decide,report,town,water⟩

/-! 1Ma.11.70 1Ma.11.71 1Ma.11.72 1Ma.11.73 1Ma.11.74 | mathathias-absalom father-of-mathathias-absalom judas-calphi calphi jonathan-apphus kedesh jerusalem | How many named companions stay with Jonathan before the fugitives return?
At the first flight Mathathias son of Absalom and Judas son of Calphi remain. Jonathan prays and turns back, others rejoin him and the pursuit reaches Cades. The later three thousand fallen precede the return to Jerusalem. The pair of exceptions belongs to the earlier flight. -/
theorem remaining (son staysWith : Talmud.Person → Talmud.Person → Prop)
    (route : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (kin : son Catalog.«mathathias-absalom» Catalog.«father-of-mathathias-absalom» ∧ son Catalog.«judas-calphi» Catalog.calphi)
    (faithful : staysWith Catalog.«mathathias-absalom» Catalog.«jonathan-apphus» ∧ staysWith Catalog.«judas-calphi» Catalog.«jonathan-apphus»)
    (afterward : route Catalog.«jonathan-apphus» Catalog.kedesh Catalog.jerusalem) :
    ∃ a b p, [a,b,p].Nodup ∧ (son a Catalog.«father-of-mathathias-absalom» ∧ son b Catalog.calphi) ∧ (staysWith a p ∧ staysWith b p) ∧ route p Catalog.kedesh Catalog.jerusalem := by
  exact ⟨_,_,_,by decide,kin,faithful,afterward⟩

end Bible.MachabeesEnvoys
