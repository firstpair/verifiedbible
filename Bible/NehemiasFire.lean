import Bible.Catalog

namespace Bible.NehemiasFire

/-! 2Ma.1.1 2Ma.1.2 2Ma.1.3 2Ma.1.4 2Ma.1.5 2Ma.1.6 | judah jerusalem judea egypt abraham isaac israel | What connects the people in Egypt with the writers in Jerusalem and Judea?
The greeting addresses fellow Jews across the distance and invokes the covenant with Abraham, Isaac and Jacob. The petitions for willingness, understanding, peace and help in distress are followed by a statement of present prayer. The letter names a common people at three locations and a distinct triad of ancestors. -/
theorem greeting (community : Talmud.Person → Catalog.Entry → Prop)
    (covenantWith : Talmud.Person → Prop)
    (writers : community Catalog.judah Catalog.jerusalem ∧ community Catalog.judah Catalog.judea)
    (recipients : community Catalog.judah Catalog.egypt)
    (fathers : covenantWith Catalog.abraham ∧ covenantWith Catalog.isaac ∧ covenantWith Catalog.israel) :
    ∃ p a b c, (community p Catalog.jerusalem ∧ community p Catalog.judea) ∧ community p Catalog.egypt ∧ [a,b,c].Nodup ∧ covenantWith a ∧ covenantWith b ∧ covenantWith c := by
  exact ⟨_,_,_,_,writers,recipients,by decide,fathers⟩

/-! 2Ma.1.7 2Ma.1.8 2Ma.1.9 2Ma.1.10 | judah demetrius-crete jason-onias chislev | What interval separates the year recalled in the letter from the next year number printed here?
The writers recall trouble under Demetrius after Jason’s departure, the burning of the gate and the restoration of offerings and lamps. The invitation to observe the feast in Casleu stands between 169 and the next date, 188. The difference of nineteen in the numerals does not date every recalled event. -/
theorem twoNumbers (wroteUnder : Talmud.Person → Talmud.Person → Nat)
    (departed : Talmud.Person → Prop)
    (feast : Catalog.Entry → Prop)
    (nextNumber : Nat)
    (memory : wroteUnder Catalog.judah Catalog.«demetrius-crete» = 169 ∧ departed Catalog.«jason-onias»)
    (call : feast Catalog.chislev)
    (later : nextNumber = 188) :
    ∃ p, departed p ∧ feast Catalog.chislev ∧ wroteUnder Catalog.judah Catalog.«demetrius-crete» + 19 = nextNumber := by
  exact ⟨_,memory.2,call,by omega⟩

/-! 2Ma.1.10 2Ma.1.11 2Ma.1.12 | judah jerusalem judea egypt machabeus aristobolus-teacher ptolemee-teacher persia | Who is the named recipient alongside the Jews in Egypt?
The salutation includes the people of Jerusalem and Judea, the senate and Judas. It names Aristobolus through his teaching of Ptolemee and addresses the Jews in Egypt. The thanksgiving recalls danger from forces out of Persia. Tutor and pupil occupy distinct positions in the address. -/
theorem teacher (community : Talmud.Person → Catalog.Entry → Prop)
    (writes teaches : Talmud.Person → Talmud.Person → Prop)
    (forcesFrom : Catalog.Entry → Prop)
    (locations : community Catalog.judah Catalog.jerusalem ∧ community Catalog.judah Catalog.judea ∧ community Catalog.judah Catalog.egypt)
    (letter : writes Catalog.machabeus Catalog.«aristobolus-teacher»)
    (office : teaches Catalog.«aristobolus-teacher» Catalog.«ptolemee-teacher»)
    (danger : forcesFrom Catalog.persia) :
    ∃ h a b, (community h Catalog.jerusalem ∧ community h Catalog.judea ∧ community h Catalog.egypt) ∧ writes Catalog.machabeus a ∧ teaches a b ∧ a ≠ b ∧ forcesFrom Catalog.persia := by
  exact ⟨_,_,_,locations,letter,office,by decide,danger⟩

/-! 2Ma.1.13 2Ma.1.14 2Ma.1.15 2Ma.1.16 2Ma.1.17 | antiochus-letter nanea persia | Does the large army in Persia imply that the whole army entered the temple?
In the letter’s account Antiochus comes to Nanea’s sanctuary under the pretext of marriage and a dowry. A small party enters before the doors are shut and the attack begins. If those inside are fewer than the accompanying host, some of that host must be outside. This calculation stays within the letter’s account. -/
theorem nanea (host enters : Talmud.Person → Catalog.Entry → Nat)
    (outside : Nat)
    (smaller : enters Catalog.«antiochus-letter» Catalog.nanea < host Catalog.«antiochus-letter» Catalog.persia)
    (split : enters Catalog.«antiochus-letter» Catalog.nanea + outside = host Catalog.«antiochus-letter» Catalog.persia) :
    0 < outside := by
  omega

/-! 2Ma.1.18 2Ma.1.19 2Ma.1.20 2Ma.1.21 2Ma.1.22 | chislev persia nehemiah | What changes between concealment of the fire and the search ordered by Nehemias?
The invitation names the twenty-fifth of Casleu. At deportation to Persia the priests hide fire in a dry pit. Nehemias later sends descendants to look for it. They report thick water and no fire, then sprinkle the offering before the sun appears and fire is kindled. A single unchanging description of the pit fails. -/
theorem pit (day : Catalog.Entry → Nat)
    (exile : Catalog.Entry → Nat)
    (search : Talmud.Person → Nat)
    (wet : Nat → Prop)
    (date : day Catalog.chislev = 25)
    (dry : ¬ wet (exile Catalog.persia))
    (found : wet (search Catalog.nehemiah)) :
    ∃ m, day m = 25 ∧ exile Catalog.persia ≠ search Catalog.nehemiah ∧ ¬ ∀ i j, wet i ↔ wet j := by
  exact ⟨_,date,fun e => dry (e.symm ▸ found),fun h => dry ((h _ _).mpr found)⟩

/-! 2Ma.1.23 2Ma.1.24 2Ma.1.25 2Ma.1.26 2Ma.1.27 2Ma.1.28 2Ma.1.29 2Ma.1.30 | jonathan-prayer nehemiah israel moses | Whose voice begins the prayer and whose name heads the prayer as quoted?
Jonathan begins and the priests answer while the offering burns. The quoted prayer is called that of Nehemias. It asks for Israel’s preservation, gathering and deliverance and invokes what Moses spoke. The leader of the response and the person to whom the prayer is attributed have distinct keys. -/
theorem prayer (begins : Talmud.Person → Prop)
    (praysFor cites : Talmud.Person → Talmud.Person → Prop)
    (leader : begins Catalog.«jonathan-prayer»)
    (portion : praysFor Catalog.nehemiah Catalog.israel)
    (appeal : cites Catalog.nehemiah Catalog.moses) :
    ∃ a b, begins a ∧ praysFor b Catalog.israel ∧ cites b Catalog.moses ∧ a ≠ b := by
  exact ⟨_,_,leader,portion,appeal,by decide⟩

/-! 2Ma.1.20 2Ma.1.21 2Ma.1.22 2Ma.1.30 2Ma.1.31 2Ma.1.32 | nehemiah | Does the flame from the stones describe the same stage as ignition at the offering?
At Nehemias’s command liquid is sprinkled on the offering. After the sacrifice has been consumed the remainder is poured over stones. A flame there is overcome by the altar’s light. The first ignition precedes the second even without an estimate of elapsed time. -/
theorem remainder (sprinkle pour : Talmud.Person → Nat)
    (fire consumed flame : Nat)
    (first : sprinkle Catalog.nehemiah < fire)
    (burn : fire < consumed)
    (afterward : consumed ≤ pour Catalog.nehemiah)
    (stones : pour Catalog.nehemiah < flame) :
    fire + 2 ≤ flame ∧ sprinkle Catalog.nehemiah < pour Catalog.nehemiah := by
  omega

/-! 2Ma.1.33 2Ma.1.34 2Ma.1.35 2Ma.1.36 | persia nephthar nehemiah | How many sites must be posited for Nephthar and Nephi in the closing report?
The king of Persia learns of the water, investigates and gives gifts. The letter says Nehemias called the place Nephthar and many call it Nephi. The two distinct forms attach to the same site in the report. They alone cannot guarantee two locations. -/
theorem twoNames (examined : Catalog.Entry → Catalog.Entry → Prop)
    (namedBy : Catalog.Entry → Talmud.Person → Prop)
    (form : Catalog.Entry → String → Prop)
    (inquiry : examined Catalog.persia Catalog.nephthar)
    (name : namedBy Catalog.nephthar Catalog.nehemiah)
    (forms : form Catalog.nephthar "Nephthar" ∧ form Catalog.nephthar "Nephi") :
    ∃ c, examined Catalog.persia c ∧ namedBy c Catalog.nehemiah ∧ ¬ ∀ a b, form c a → form c b → a = b := by
  exact ⟨_,inquiry,name,fun h => (show "Nephthar" ≠ "Nephi" by decide) (h _ _ forms.1 forms.2)⟩

/-! 2Ma.2.1 2Ma.2.2 2Ma.2.3 | jeremiah | What else besides taking the fire is required of the exiles in the account about Jeremias?
The charge joins taking the fire to keeping the law in the heart when confronted by ornamental idols. If remembering the law is necessary to fulfil that charge, carrying the fire alone while forgetting the law falls short. -/
theorem exiles (commands : Talmud.Person → Prop)
    (fulfilled carries remembers : Prop)
    (report : commands Catalog.jeremiah)
    (charge : fulfilled → carries ∧ remembers) :
    ∃ p, commands p ∧ (carries ∧ ¬ remembers → ¬ fulfilled) := by
  exact ⟨_,report,fun h f => h.2 (charge f).2⟩

/-! 2Ma.2.4 2Ma.2.5 2Ma.2.6 2Ma.2.7 2Ma.2.8 | jeremiah moses solomon | What limits the attempt to mark the cave?
Jeremias hides the tabernacle, ark and altar on the mountain associated with Moses. The followers cannot locate the cave. Revelation is deferred until gathering and mercy, with the cloud linked to Moses and Solomon. The condition of gathering prevents an earlier successful discovery on that reading. -/
theorem concealment (hidesOnMountainOf : Talmud.Person → Talmud.Person → Prop)
    (cloud : Talmud.Person → Prop)
    (found gathered mercy : Prop)
    (place : hidesOnMountainOf Catalog.jeremiah Catalog.moses)
    (sign : cloud Catalog.moses ∧ cloud Catalog.solomon)
    (untilThen : found → gathered ∧ mercy) :
    ∃ p, hidesOnMountainOf p Catalog.moses ∧ (cloud Catalog.moses ∧ cloud Catalog.solomon) ∧ (¬ gathered ∨ ¬ mercy → ¬ found) := by
  exact ⟨_,place,sign,by grind⟩

/-! 2Ma.2.8 2Ma.2.9 2Ma.2.10 2Ma.2.11 2Ma.2.12 | moses solomon | Which feature connects the prayers of Moses and Solomon and which duration is given for Solomon?
The text compares the fire consuming the offering after prayer in both cases. It also quotes Moses on a sin offering. The eight days are attached to Solomon’s dedication. The shared feature alone need not transfer that duration to Moses. -/
theorem dedication (fireAfterPrayer : Talmud.Person → Prop)
    (days : Talmud.Person → Nat)
    (parallelCases : fireAfterPrayer Catalog.moses ∧ fireAfterPrayer Catalog.solomon)
    (spanDays : days Catalog.solomon = 8) :
    ∃ a b, a ≠ b ∧ (fireAfterPrayer a ∧ fireAfterPrayer b) ∧ days b = 8 := by
  exact ⟨_,_,by decide,parallelCases,spanDays⟩

/-! 2Ma.2.13 2Ma.2.14 2Ma.2.15 | nehemiah david machabeus | How are the two acts of collection distinguished?
Nehemias is credited with a library including prophetic books, writings of David and royal letters. Judas is credited with gathering what the war scattered, and the recipients can send for it. These descriptions distinguish two collectors without requiring the collections to be disjoint. -/
theorem library (collectsWorkOf : Talmud.Person → Talmud.Person → Prop)
    (recovers : Talmud.Person → Prop)
    (library : collectsWorkOf Catalog.nehemiah Catalog.david)
    (war : recovers Catalog.machabeus) :
    ∃ a b, a ≠ b ∧ collectsWorkOf a Catalog.david ∧ recovers b := by
  exact ⟨_,_,by decide,library,war⟩

/-! 2Ma.2.16 2Ma.2.17 2Ma.2.18 2Ma.2.19 |  | Is the gathering from every land reported in the same tense as the cleansing?
The writers ask others to observe the days and appeal to deliverance and purification already received. They hope for a gathering still to come. This ordering admits an interval when purification is complete and the expected gathering is still ahead. -/
theorem expectation (cleansed writing gathering : Nat)
    (past : cleansed ≤ writing)
    (future : writing < gathering) :
    ∃ t, cleansed ≤ t ∧ t < gathering ∧ cleansed < gathering := by
  exact ⟨writing,past,future,by omega⟩

/-! 2Ma.2.20 2Ma.2.21 2Ma.2.22 2Ma.2.23 2Ma.2.24 2Ma.2.25 2Ma.2.26 | antiochus-eupator antiochus-illustrious machabeus judah jason-cyrene cyrene | What change of scale does the compiler propose for the story of Judas?
The subjects are Judas and his brothers, the temple, the wars with Antiochus and Eupator and the restoration of the Jews’ laws. Jason of Cyrene is credited with five books. For ease of reading and memory the compiler proposes one, a reduction of four volumes without a stated fraction of content retained. -/
theorem abridgment (son fightsFor : Talmud.Person → Talmud.Person → Prop)
    (books : Talmud.Person → Catalog.Entry → Nat)
    (abridged : Nat)
    (family : son Catalog.«antiochus-eupator» Catalog.«antiochus-illustrious»)
    (subjectMatter : fightsFor Catalog.machabeus Catalog.judah)
    (source : books Catalog.«jason-cyrene» Catalog.cyrene = 5)
    (target : abridged = 1) :
    ∃ a b, son a b ∧ fightsFor Catalog.machabeus Catalog.judah ∧ books Catalog.«jason-cyrene» Catalog.cyrene - abridged = 4 := by
  exact ⟨_,_,family,subjectMatter,by omega⟩

/-! 2Ma.2.25 2Ma.2.26 2Ma.2.27 2Ma.2.28 2Ma.2.29 2Ma.2.30 2Ma.2.31 2Ma.2.32 2Ma.2.33 |  | Why can a short account cost its compiler much labour?
The feast analogy contrasts preparation with the reader’s benefit. The builder cares for the whole and the painter for its fitting decoration. Exact discussion belongs to the historian, brevity to the abridger, whose own preface must also be short. The compiler presents the same task as brief in output and costly in work. -/
theorem tasks (brief costly : Nat → Prop)
    (abridgment : Nat)
    (plan : brief abridgment)
    (effort : costly abridgment) : ¬ ∀ work, brief work → ¬ costly work := by
  exact fun h => h _ plan effort

/-! 2Ma.3.1 2Ma.3.2 2Ma.3.3 2Ma.3.4 2Ma.3.5 2Ma.3.6 | onias-temple seleucus asia-kings simon-temple tribe-benjamin apollonius-tharseas tharseas celesyria phoenicia jerusalem | Why does the charge about the treasury concern a different fund from the king’s subsidy?
Under Onias the kings honour the temple, and Seleucus of Asia pays for the sacrifices. Simon of Benjamin tells Apollonius son of Tharseas, governor of Celesyria and Phenicia, of money in Jerusalem outside that account. Accepting the alleged exclusion for the argument separates the reported fund from the subsidy. -/
theorem twoAccounts (priest : Talmud.Person → Prop)
    (rules tribe : Talmud.Person → Catalog.Entry → Prop)
    (son informs : Talmud.Person → Talmud.Person → Prop)
    (sacrifice : Talmud.Person → Nat)
    (treasure : Catalog.Entry → Nat)
    (ritual : Nat → Prop)
    (office : priest Catalog.«onias-temple» ∧ rules Catalog.seleucus Catalog.«asia-kings»)
    (source : tribe Catalog.«simon-temple» Catalog.«tribe-benjamin» ∧ informs Catalog.«simon-temple» Catalog.«apollonius-tharseas»)
    (governor : son Catalog.«apollonius-tharseas» Catalog.tharseas ∧ rules Catalog.«apollonius-tharseas» Catalog.celesyria ∧ rules Catalog.«apollonius-tharseas» Catalog.phoenicia)
    (allowance : ritual (sacrifice Catalog.seleucus))
    (allegation : ¬ ritual (treasure Catalog.jerusalem)) :
    ∃ p g, (priest Catalog.«onias-temple» ∧ rules Catalog.seleucus Catalog.«asia-kings») ∧ (tribe p Catalog.«tribe-benjamin» ∧ informs p g) ∧ (son g Catalog.tharseas ∧ rules g Catalog.celesyria ∧ rules g Catalog.phoenicia) ∧ sacrifice Catalog.seleucus ≠ treasure Catalog.jerusalem := by
  exact ⟨_,_,office,source,governor,by grind⟩

/-! 2Ma.3.6 2Ma.3.7 2Ma.3.8 2Ma.3.9 | apollonius-tharseas seleucus heliodorus celesyria phoenicia jerusalem | What route does the story of the money take before the interview in Jerusalem?
Apollonius reports to the king, who sends Heliodorus. His stated inspection of Celesyria and Phenicia covers the specific commission disclosed at Jerusalem. The source of the report differs from the agent sent to act on it. -/
theorem cover (informs sends : Talmud.Person → Talmud.Person → Prop)
    (professes discloses : Talmud.Person → Catalog.Entry → Prop)
    (report : informs Catalog.«apollonius-tharseas» Catalog.seleucus)
    (mandate : sends Catalog.seleucus Catalog.heliodorus)
    (cover : professes Catalog.heliodorus Catalog.celesyria ∧ professes Catalog.heliodorus Catalog.phoenicia)
    (arrival : discloses Catalog.heliodorus Catalog.jerusalem) :
    ∃ a b k, a ≠ b ∧ informs a k ∧ sends k b ∧ (professes b Catalog.celesyria ∧ professes b Catalog.phoenicia) ∧ discloses b Catalog.jerusalem := by
  exact ⟨_,_,_,by decide,report,mandate,cover,arrival⟩

/-! 2Ma.3.10 2Ma.3.11 2Ma.3.12 2Ma.3.13 | hircanus tobias-hircanus simon-temple | What can be totalled without assigning every deposit to Hircanus?
The priest speaks of widows, orphans and property of Hircanus son of Tobias among the deposits reported by Simon. Four hundred talents of silver and two hundred of gold make six hundred by weight. If others have a positive share, the son’s part falls short of the whole. No rate of exchange is assumed. -/
theorem deposits (son : Talmud.Person → Talmud.Person → Prop)
    (reportedBy share : Talmud.Person → Nat)
    (silver gold others : Nat)
    (family : son Catalog.hircanus Catalog.«tobias-hircanus»)
    (amounts : silver = 400 ∧ gold = 200)
    (total : reportedBy Catalog.«simon-temple» = silver + gold)
    (parts : share Catalog.hircanus + others = reportedBy Catalog.«simon-temple») :
    ∃ p, son p Catalog.«tobias-hircanus» ∧ reportedBy Catalog.«simon-temple» = 600 ∧ (0 < others → share p < 600) := by
  exact ⟨_,family,by omega,by omega⟩

/-! 2Ma.3.14 2Ma.3.15 2Ma.3.16 2Ma.3.17 2Ma.3.18 2Ma.3.19 2Ma.3.20 2Ma.3.21 2Ma.3.22 2Ma.3.23 | heliodorus onias-temple | Whose interests are at stake in the public prayer?
Heliodorus comes with the guard. Priests appeal to the law of deposits, the grief of Onias is visible and the people join in prayer for the depositors. On the petition’s standard, one loss to an owner suffices to defeat complete preservation. -/
theorem custody (arrives distressed : Talmud.Person → Prop)
    (entrusted safeForOwner : Nat → Prop)
    (mission : arrives Catalog.heliodorus)
    (priest : distressed Catalog.«onias-temple») :
    ∃ a b, arrives a ∧ distressed b ∧ ((¬ ∀ d, entrusted d → safeForOwner d) ↔ ∃ d, entrusted d ∧ ¬ safeForOwner d) := by
  refine ⟨_,_,mission,priest,?_⟩
  grind

/-! 2Ma.3.23 2Ma.3.24 2Ma.3.25 2Ma.3.26 2Ma.3.27 2Ma.3.28 2Ma.3.29 2Ma.3.30 | heliodorus | Does the size of the escort guarantee that its commander can leave unaided?
The mounted figure and two young men strike Heliodorus. He enters with guards and servants but is carried out speechless. The change from fear to joy in the temple follows his collapse. He is a counterexample to a guarantee based on a large escort. -/
theorem carried (guarded carried speechless : Talmud.Person → Prop)
    (arrival : guarded Catalog.heliodorus)
    (exitReport : carried Catalog.heliodorus ∧ speechless Catalog.heliodorus) :
    ¬ ∀ p, guarded p → ¬ carried p ∨ ¬ speechless p := by
  exact fun h => (h _ arrival).elim (· exitReport.1) (· exitReport.2)

/-! 2Ma.3.31 2Ma.3.32 2Ma.3.33 2Ma.3.34 2Ma.3.35 2Ma.3.36 | onias-temple judah heliodorus | Does concern about the king’s suspicion amount to an admission of responsibility?
The friends ask Onias to pray. He considers the risk that the king might blame the Jews and offers a sacrifice. Heliodorus is told to thank Onias and later does so before returning to testify. Concern about blame and an act of assistance require no premise of guilt. -/
theorem intercession (fearsBlameOf praysFor thanks : Talmud.Person → Talmud.Person → Prop)
    (risk : fearsBlameOf Catalog.«onias-temple» Catalog.judah)
    (offering : praysFor Catalog.«onias-temple» Catalog.heliodorus)
    (response : thanks Catalog.heliodorus Catalog.«onias-temple») :
    ∃ a b, fearsBlameOf a Catalog.judah ∧ praysFor a b ∧ thanks b a ∧ ∃ guilty : Talmud.Person → Prop, ¬ guilty Catalog.judah := by
  exact ⟨_,_,risk,offering,response,fun _ => False,id⟩

/-! 2Ma.3.37 2Ma.3.38 2Ma.3.39 2Ma.3.40 | heliodorus jerusalem | What qualification limits the prediction about a future emissary?
Asked who should next be sent to Jerusalem, Heliodorus suggests an enemy and predicts a scourged return if he escapes. If a hostile emissary comes back unscourged, the conditional account fails for that emissary. Survival itself is left open. -/
theorem returnScourged (advises : Talmud.Person → Catalog.Entry → Prop)
    (hostile escapes punished : Nat → Prop)
    (counsel : advises Catalog.heliodorus Catalog.jerusalem) :
    ∃ p, advises p Catalog.jerusalem ∧ ((∀ x, hostile x → escapes x → punished x) ↔ ¬ ∃ x, hostile x ∧ escapes x ∧ ¬ punished x) := by
  refine ⟨_,counsel,?_⟩
  grind

/-! 2Ma.4.1 2Ma.4.2 2Ma.4.3 2Ma.4.4 2Ma.4.5 2Ma.4.6 | simon-temple onias-temple heliodorus apollonius-tharseas celesyria phoenicia | What does Onias think royal intervention can accomplish?
Simon blames Onias for the affair of Heliodorus. Violence escalates and the conduct of Apollonius in Celesyria and Phenicia aggravates the dispute. Onias considers royal care necessary for peace or an end to Simon’s conduct. His reasoning makes intervention necessary without guaranteeing success. -/
theorem king (blames : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (ceases : Talmud.Person → Prop)
    (peace intervention : Prop)
    (charge : blames Catalog.«simon-temple» Catalog.«onias-temple» Catalog.heliodorus)
    (region : rules Catalog.«apollonius-tharseas» Catalog.celesyria ∧ rules Catalog.«apollonius-tharseas» Catalog.phoenicia)
    (judgment : ¬ intervention → ¬ peace ∧ ¬ ceases Catalog.«simon-temple») :
    ∃ a b, blames a Catalog.«onias-temple» Catalog.heliodorus ∧ (rules b Catalog.celesyria ∧ rules b Catalog.phoenicia) ∧ (peace ∨ ceases a → intervention) := by
  exact ⟨_,_,charge,region,by grind⟩

/-! 2Ma.4.7 2Ma.4.8 2Ma.4.9 2Ma.4.10 | antiochus-illustrious seleucus jason-onias onias-temple jerusalem antiochians | How much does the conditional licence add to Jason’s offer?
On the succession of Antiochus after Seleucus, Jason brother of Onias offers 360 talents and 80 from other revenues. The further 150 depends on permission for the institutions and the designation of people in Jerusalem as Antiochians. With the grant, the stated amounts total 590. -/
theorem promises (succeeds brother : Talmud.Person → Talmud.Person → Prop)
    (permit : Catalog.Entry → Catalog.Entry → Prop)
    (total : Nat)
    (king : succeeds Catalog.«antiochus-illustrious» Catalog.seleucus)
    (family : brother Catalog.«jason-onias» Catalog.«onias-temple»)
    (terms : permit Catalog.jerusalem Catalog.antiochians → total = 360 + 80 + 150)
    (grant : permit Catalog.jerusalem Catalog.antiochians) :
    ∃ a b, succeeds a Catalog.seleucus ∧ brother b Catalog.«onias-temple» ∧ total = 590 ∧ total - (360 + 80) = 150 := by
  have h := terms grant
  exact ⟨_,_,king,family,by omega,by omega⟩

/-! 2Ma.4.11 2Ma.4.12 2Ma.4.13 2Ma.4.14 2Ma.4.15 2Ma.4.16 2Ma.4.17 | john-eupolemus eupolemus-envoy rome judah jason-onias greece | Whose earlier work does the narrator contrast with the new customs?
John had secured privileges for the Jews. His son Eupolemus went to Rome. The narrator attributes the repeal to Jason, then describes games preferred to service at the altar and admiration of Greek honours. He calls the change an increase in foreign customs, implying an earlier presence. -/
theorem earlierPrivilege (father gainedFor repealsFor : Talmud.Person → Talmud.Person → Prop)
    (embassy admiration : Talmud.Person → Catalog.Entry → Prop)
    (beforeCount afterCount : Nat)
    (family : father Catalog.«john-eupolemus» Catalog.«eupolemus-envoy» ∧ embassy Catalog.«eupolemus-envoy» Catalog.rome)
    (change : gainedFor Catalog.«john-eupolemus» Catalog.judah ∧ repealsFor Catalog.«jason-onias» Catalog.judah)
    (ideal : admiration Catalog.«jason-onias» Catalog.greece)
    (increase : 0 < beforeCount ∧ beforeCount < afterCount) :
    ∃ a b, (father a b ∧ embassy b Catalog.rome) ∧ (gainedFor a Catalog.judah ∧ repealsFor Catalog.«jason-onias» Catalog.judah) ∧ admiration Catalog.«jason-onias» Catalog.greece ∧ 2 ≤ afterCount := by
  exact ⟨_,_,family,change,ideal,by omega⟩

/-! 2Ma.4.18 2Ma.4.19 2Ma.4.20 | jason-onias jerusalem tyre hercules | Who changes the intended use of the three hundred didrachmas at Tyre?
Jason sends the money from Jerusalem for a sacrifice to Hercules. The carriers ask for another use and the money goes to making galleys. The same sum can be traced from its designation to shipbuilding even though the intended sacrifice is excluded from the actual use. -/
theorem galleys (sends : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat → Prop)
    (intended paidFor : Nat → Catalog.Entry → Prop)
    (galleys : Nat → Prop)
    (gift : sends Catalog.«jason-onias» Catalog.jerusalem Catalog.tyre 300)
    (aim : intended 300 Catalog.hercules)
    (useOfFunds : galleys 300 ∧ ¬ paidFor 300 Catalog.hercules) :
    ∃ n, sends Catalog.«jason-onias» Catalog.jerusalem Catalog.tyre n ∧ galleys n ∧ ¬ (intended n Catalog.hercules → paidFor n Catalog.hercules) := by
  exact ⟨_,gift,useOfFunds.1,fun h => useOfFunds.2 (h aim)⟩

/-! 2Ma.4.21 2Ma.4.22 | apollonius-mnestheus mnestheus egypt ptolemee-egypt antiochus-illustrious joppa jerusalem phoenicia jason-onias | How does the journey through Joppe differ from the embassy to Egypt?
Apollonius son of Mnestheus is sent to Egypt concerning Philometor. Antiochus proceeds by Joppe to Jerusalem, where Jason receives him, then returns to Phenicia. Two travellers connect the diplomatic notice to the route by the port. -/
theorem twoJourneys (son receives : Talmud.Person → Talmud.Person → Prop)
    (mission : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (route : Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (family : son Catalog.«apollonius-mnestheus» Catalog.mnestheus)
    (visit : mission Catalog.«apollonius-mnestheus» Catalog.egypt Catalog.«ptolemee-egypt»)
    (coast : route Catalog.«antiochus-illustrious» Catalog.joppa Catalog.jerusalem Catalog.phoenicia)
    (welcome : receives Catalog.«jason-onias» Catalog.«antiochus-illustrious») :
    ∃ a b, a ≠ b ∧ son a Catalog.mnestheus ∧ mission a Catalog.egypt Catalog.«ptolemee-egypt» ∧ route b Catalog.joppa Catalog.jerusalem Catalog.phoenicia ∧ receives Catalog.«jason-onias» b := by
  exact ⟨_,_,by decide,family,visit,coast,welcome⟩

/-! 2Ma.4.23 2Ma.4.24 2Ma.4.25 2Ma.4.26 2Ma.4.27 2Ma.4.28 2Ma.4.29 | jason-onias menelaus simon-temple ammon lysimachus-menelaus sostratus cyprus | Does Menelaus’s larger bid show that he paid more than Jason?
Jason sends Menelaus, Simon’s brother. A bid higher by three hundred wins the office and Jason flees to the country of Ammon. Payment is neglected when Sostratus calls for it. The subsequent appointments of Lysimachus and Sostratus follow the summons. The bid comparison concerns promises. -/
theorem outbid (sends brother succeeds : Talmud.Person → Talmud.Person → Prop)
    (flees appointed : Talmud.Person → Catalog.Entry → Prop)
    (bid : Talmud.Person → Nat)
    (mission : sends Catalog.«jason-onias» Catalog.menelaus ∧ brother Catalog.menelaus Catalog.«simon-temple»)
    (offer : bid Catalog.menelaus = bid Catalog.«jason-onias» + 300)
    (exile : flees Catalog.«jason-onias» Catalog.ammon)
    (appointments : succeeds Catalog.«lysimachus-menelaus» Catalog.menelaus ∧ appointed Catalog.sostratus Catalog.cyprus) :
    ∃ a b, (sends a b ∧ brother b Catalog.«simon-temple») ∧ flees a Catalog.ammon ∧ (succeeds Catalog.«lysimachus-menelaus» b ∧ appointed Catalog.sostratus Catalog.cyprus) ∧ bid a < bid b ∧ ∃ paid : Talmud.Person → Nat, paid b < bid b ∧ paid b ≤ paid a := by
  exact ⟨_,_,mission,exile,appointments,by omega,fun _ => 0,show 0 < bid Catalog.menelaus by omega,Nat.le_refl _⟩

/-! 2Ma.4.30 2Ma.4.31 2Ma.4.32 2Ma.4.33 2Ma.4.34 | tarsus antiochis mallos menelaus andronicus-deputy tyre onias-temple antioch daphne | What makes the king’s absence an opportunity for Menelaus?
The gift of Tharsus and Mallos to Antiochis provokes revolt. The king leaves Andronicus in charge. Menelaus gives him vessels, sells others at Tyre and asks him to kill Onias after the latter’s protest from sanctuary beside Daphne at Antioch. The recipient and the man asked to act are the same deputy. -/
theorem absence (gift : Catalog.Entry → Talmud.Person → Prop)
    (gives : Talmud.Person → Talmud.Person → Prop)
    (sells : Talmud.Person → Catalog.Entry → Prop)
    (refuge : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (asksToKill : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (towns : gift Catalog.tarsus Catalog.antiochis ∧ gift Catalog.mallos Catalog.antiochis)
    (items : gives Catalog.menelaus Catalog.«andronicus-deputy» ∧ sells Catalog.menelaus Catalog.tyre)
    (place : refuge Catalog.«onias-temple» Catalog.antioch Catalog.daphne)
    (plot : asksToKill Catalog.menelaus Catalog.«andronicus-deputy» Catalog.«onias-temple») :
    ∃ a b c, (gift Catalog.tarsus Catalog.antiochis ∧ gift Catalog.mallos Catalog.antiochis) ∧ (gives a b ∧ sells a Catalog.tyre) ∧ refuge c Catalog.antioch Catalog.daphne ∧ asksToKill a b c := by
  exact ⟨_,_,_,towns,items,place,plot⟩

/-! 2Ma.4.34 2Ma.4.35 2Ma.4.36 2Ma.4.37 2Ma.4.38 | judah antioch greeks-ma antiochus-illustrious cilicia andronicus-deputy onias-temple | What correspondence is required by the king’s sentence after the killing of Onias?
Andronicus uses an oath to draw Onias out. Jews and Greeks at Antioch appeal on the king’s return from Cilicia. Antiochus orders the execution of Andronicus at the scene of the killing. Fulfilling that order puts both deaths at one location, with different victims. -/
theorem samePlace (protest : String → Catalog.Entry → Prop)
    (returns : Talmud.Person → Catalog.Entry → Prop)
    (victimPlace : Talmud.Person → Nat)
    (ordered : Talmud.Person → Talmud.Person → Nat)
    (voices : protest Catalog.judah.slug Catalog.antioch ∧ protest Catalog.«greeks-ma».slug Catalog.antioch)
    (king : returns Catalog.«antiochus-illustrious» Catalog.cilicia)
    (sentence : ordered Catalog.«antiochus-illustrious» Catalog.«andronicus-deputy» = victimPlace Catalog.«onias-temple») :
    ∃ k a b, (protest Catalog.judah.slug Catalog.antioch ∧ protest Catalog.«greeks-ma».slug Catalog.antioch) ∧ returns k Catalog.cilicia ∧ a ≠ b ∧ (victimPlace a = ordered k a → victimPlace a = victimPlace b) := by
  exact ⟨_,Catalog.«andronicus-deputy»,Catalog.«onias-temple»,voices,king,by decide,fun h => h.trans sentence⟩

/-! 2Ma.4.39 2Ma.4.40 2Ma.4.41 2Ma.4.42 2Ma.4.43 | menelaus lysimachus-menelaus tyrannus-captain | Do the captain, the man slain and the accused all have the same identity?
After reports of sacrilege Lysimachus arms a force under Tyrannus. The crowd attacks with stones, clubs and ashes, and Lysimachus dies by the treasury. The ensuing accusation is laid against Menelaus, on whose advice he had acted. Three distinct keys record these roles. -/
theorem roles (advises commandsFor : Talmud.Person → Talmud.Person → Prop)
    (killed accused : Talmud.Person → Prop)
    (counsel : advises Catalog.menelaus Catalog.«lysimachus-menelaus»)
    (officer : commandsFor Catalog.«tyrannus-captain» Catalog.«lysimachus-menelaus»)
    (afterward : killed Catalog.«lysimachus-menelaus» ∧ accused Catalog.menelaus) :
    ∃ a b c, [a,b,c].Nodup ∧ commandsFor a b ∧ advises c b ∧ killed b ∧ accused c := by
  exact ⟨_,_,_,by decide,officer,counsel,afterward⟩

/-! 2Ma.4.43 2Ma.4.44 2Ma.4.45 2Ma.4.46 2Ma.4.47 2Ma.4.48 2Ma.4.49 2Ma.4.50 | menelaus ptolemee-court scythians tyre | How does the narrator’s assessment differ from the outcome at Tyre?
Three advocates go to Tyre. Menelaus promises Ptolemee money to change the king’s mind and retains power. The narrator calls the acquitted man guilty, says the condemned would have been vindicated even before Scythians and records Tyrian aid at burial. The verdict cannot serve as an infallible test of innocence here. -/
theorem judgment (bribes : Talmud.Person → Talmud.Person → Prop)
    (acquitted guilty : Talmud.Person → Prop)
    (wouldClear honoursDead : Catalog.Entry → Prop)
    (influence : bribes Catalog.menelaus Catalog.«ptolemee-court»)
    (assessment : acquitted Catalog.menelaus ∧ guilty Catalog.menelaus)
    (others : wouldClear Catalog.scythians ∧ honoursDead Catalog.tyre) :
    ∃ p, bribes p Catalog.«ptolemee-court» ∧ (wouldClear Catalog.scythians ∧ honoursDead Catalog.tyre) ∧ ¬ ∀ q, acquitted q → ¬ guilty q := by
  exact ⟨_,influence,others,fun h => h _ assessment.1 assessment.2⟩

/-! 2Ma.5.1 2Ma.5.2 2Ma.5.3 2Ma.5.4 2Ma.5.5 | antiochus-illustrious egypt jerusalem | How does the chapter distinguish the reported sights from the news of the king’s death?
During preparations for a second journey to Egypt the text reports forty days of armed figures over Jerusalem and a prayer about their meaning. It then explicitly calls the report of Antiochus’s death false. The occurrence of a report cannot serve as a rule that its content is true. -/
theorem rumour (journey : Talmud.Person → Catalog.Entry → Nat)
    (days : Catalog.Entry → Nat)
    (reportedDead dead : Talmud.Person → Prop)
    (trip : journey Catalog.«antiochus-illustrious» Catalog.egypt = 2)
    (sign : days Catalog.jerusalem = 40)
    (news : reportedDead Catalog.«antiochus-illustrious»)
    (falsehood : ¬ dead Catalog.«antiochus-illustrious») :
    ∃ p, journey p Catalog.egypt = 2 ∧ days Catalog.jerusalem = 40 ∧ ¬ ∀ k, reportedDead k → dead k := by
  exact ⟨_,trip,sign,fun h => falsehood (h _ news)⟩

/-! 2Ma.5.5 2Ma.5.6 2Ma.5.7 2Ma.5.8 2Ma.5.9 2Ma.5.10 | jason-onias menelaus ammon aretas-jason arabia egypt lacedemon | What does Jason’s capture of the city fail to secure?
Jason takes the city with at least a thousand men. Menelaus flees to the castle. Despite killing fellow citizens Jason fails to obtain rule. His flight to Ammon, confinement by Aretas of Arabia, expulsion to Egypt and journey toward Lacedemon end without burial. The initial capture is compatible with this loss of office. -/
theorem exile (force : Talmud.Person → Nat)
    (takes rules fleesCastle : Talmud.Person → Prop)
    (travels king : Talmud.Person → Catalog.Entry → Prop)
    (confines : Talmud.Person → Talmud.Person → Prop)
    (start : 1000 ≤ force Catalog.«jason-onias» ∧ takes Catalog.«jason-onias» ∧ fleesCastle Catalog.menelaus)
    (failure : ¬ rules Catalog.«jason-onias»)
    (first : travels Catalog.«jason-onias» Catalog.ammon)
    (prison : king Catalog.«aretas-jason» Catalog.arabia ∧ confines Catalog.«aretas-jason» Catalog.«jason-onias»)
    (later : travels Catalog.«jason-onias» Catalog.egypt ∧ travels Catalog.«jason-onias» Catalog.lacedemon) :
    ∃ p k, (1000 ≤ force p ∧ takes p ∧ fleesCastle Catalog.menelaus) ∧ ¬ rules p ∧ travels p Catalog.ammon ∧ (king k Catalog.arabia ∧ confines k p) ∧ travels p Catalog.egypt ∧ travels p Catalog.lacedemon := by
  exact ⟨_,_,start,failure,first,prison,later⟩

/-! 2Ma.5.11 2Ma.5.12 2Ma.5.13 2Ma.5.14 | egypt judah | Do the figures require counting the prisoners and those sold as disjoint groups?
The king returns from Egypt suspecting the Jews and orders indiscriminate killing. The Douay account reports eighty thousand slain in three days, forty thousand made prisoners and as many sold. Even equal counts for captivity and sale do not specify their overlap. Their combined distinct count ranges from forty to eighty thousand. -/
theorem toll (suspectsFrom : Catalog.Entry → Talmud.Person → Prop)
    (killed prisoners sold overlap : Nat)
    (cause : suspectsFrom Catalog.egypt Catalog.judah)
    (counts : killed = 80000 ∧ prisoners = 40000 ∧ sold = prisoners)
    (bound : overlap ≤ prisoners) :
    ∃ c, suspectsFrom c Catalog.judah ∧ 40000 ≤ prisoners + sold - overlap ∧ prisoners + sold - overlap ≤ killed := by
  exact ⟨_,cause,by omega,by omega⟩

/-! 2Ma.5.15 2Ma.5.16 2Ma.5.17 2Ma.5.18 2Ma.5.19 2Ma.5.20 | menelaus antiochus-illustrious seleucus heliodorus | Why does the narrator compare Antiochus with Heliodorus?
Menelaus guides the king to the vessels. Recalling Seleucus’s envoy Heliodorus, the narrator says Antiochus too would have been turned back apart from the people’s sins. The argument treats the place as sharing the people’s reversal and eventual restoration. Given that conditional, successful entry without being repulsed rules out its antecedent. -/
theorem counterfactual (guides sends : Talmud.Person → Talmud.Person → Prop)
    (turnedBack : Talmud.Person → Prop)
    (withoutOffence : Prop)
    (guide : guides Catalog.menelaus Catalog.«antiochus-illustrious»)
    (earlier : sends Catalog.seleucus Catalog.heliodorus ∧ turnedBack Catalog.heliodorus)
    (comparison : withoutOffence → turnedBack Catalog.«antiochus-illustrious»)
    (entry : ¬ turnedBack Catalog.«antiochus-illustrious») :
    ∃ p q, guides Catalog.menelaus p ∧ (sends Catalog.seleucus q ∧ turnedBack q) ∧ ¬ turnedBack p ∧ ¬ withoutOffence := by
  exact ⟨_,_,guide,earlier,entry,fun h => entry (comparison h)⟩

/-! 2Ma.5.21 2Ma.5.22 2Ma.5.23 | antiochus-illustrious antioch philip-phrygian jerusalem phrygia andronicus-gazarim gerizim-mount menelaus | Does the king’s boast describe a sea crossing?
Antiochus returns to Antioch with eighteen hundred talents. Land navigable and sea passable on foot are his proud imaginings. The account locates Philip the Phrygian at Jerusalem and names Andronicus and Menelaus at Gazarim. The named movements and posts can be represented without a pedestrian sea crossing. -/
theorem seaOnFoot (returns posted fromRegion : Talmud.Person → Catalog.Entry → Prop)
    (imagines : Talmud.Person → Prop)
    (claim : returns Catalog.«antiochus-illustrious» Catalog.antioch ∧ imagines Catalog.«antiochus-illustrious»)
    (first : posted Catalog.«philip-phrygian» Catalog.jerusalem ∧ fromRegion Catalog.«philip-phrygian» Catalog.phrygia)
    (others : posted Catalog.«andronicus-gazarim» Catalog.«gerizim-mount» ∧ posted Catalog.menelaus Catalog.«gerizim-mount») :
    ∃ p q, (returns p Catalog.antioch ∧ imagines p) ∧ (posted q Catalog.jerusalem ∧ fromRegion q Catalog.phrygia) ∧ (posted Catalog.«andronicus-gazarim» Catalog.«gerizim-mount» ∧ posted Catalog.menelaus Catalog.«gerizim-mount») ∧ ∃ crossesOnFoot : Talmud.Person → Prop, ¬ crossesOnFoot p := by
  exact ⟨_,_,claim,first,others,fun _ => False,id⟩

/-! 2Ma.5.24 2Ma.5.25 2Ma.5.26 2Ma.5.27 | apollonius-jerusalem judah jerusalem machabeus | Which two different companies are counted at the close of the chapter?
Apollonius comes against the Jews at Jerusalem with twenty-two thousand. Pretended peace gives way to an attack on the sabbath. Judas has withdrawn to the mountains with a company living on herbs. Counting him as the tenth leaves nine companions beside him. -/
theorem withdrawal (sentAgainst : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (company : Talmud.Person → Nat)
    (others : Nat)
    (army : sentAgainst Catalog.«apollonius-jerusalem» Catalog.judah Catalog.jerusalem = 22000)
    (tenth : company Catalog.machabeus = 10)
    (includesLeader : others + 1 = company Catalog.machabeus) :
    others = 9 ∧ sentAgainst Catalog.«apollonius-jerusalem» Catalog.judah Catalog.jerusalem = 2200 * company Catalog.machabeus := by
  omega

end Bible.NehemiasFire
