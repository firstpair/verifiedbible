import Bible.Catalog

namespace Bible.SirachAncestors

/-! Sir.44.1 Sir.44.2 Sir.44.3 Sir.44.4 Sir.44.5 Sir.44.6 Sir.44.7 Sir.44.8 Sir.44.9 |  | What is the difference between the praise of a generation and a lasting memorial?
Rulers, prophets, teachers, composers and people at peace at home introduce the catalogue. Some leave a name and others have no surviving memorial. If a person praised in life is among the latter, contemporary praise is insufficient for lasting remembrance. -/
theorem renown (praised remembered : Nat → Prop)
    (group : Nat → Prop)
    (honour : ∀ p, group p → praised p)
    (forgotten : ∃ p, group p ∧ ¬ remembered p) : ¬ ∀ p, praised p → remembered p := by
  grind

/-! Sir.44.10 Sir.44.11 Sir.44.12 Sir.44.13 Sir.44.14 Sir.44.15 |  | How is remembrance of the merciful spread across generations?
Their deeds continue through children and covenants, bodies are buried and the people are invited to declare the praise. With transmission to the next generation as the operative premise, an initial memorial reaches every later generation by induction. -/
theorem memory (praises : Nat → Prop)
    (first : praises 0)
    (children : ∀ n, praises n → praises (n+1)) : ∀ n, praises n := by
  intro n
  induction n with
  | zero => exact first
  | succ n ih => exact children n ih

/-! Sir.44.16 Sir.44.17 Sir.44.18 Sir.44.19 | enoch noah | How do the opening examples of Henoch and Noe reach beyond two individual lives?
Henoch’s translation is associated with repentance for the nations. Noe’s survival is associated with a remnant on the earth and a covenant for all flesh. The two effects have different named subjects and can be kept together without merging the men. -/
theorem twoRemnants (forNations remnant covenant : Talmud.Person → Prop)
    (translation : forNations Catalog.enoch)
    (flood : remnant Catalog.noah ∧ covenant Catalog.noah) :
    ∃ a b, a ≠ b ∧ forNations a ∧ remnant b ∧ covenant b := by
  exact ⟨_,_,by decide,translation,flood⟩

/-! Sir.44.20 Sir.44.21 Sir.44.22 Sir.44.23 Sir.44.24 | abraham isaac | How does the promise extending from sea to sea reach Isaac?
Abraham is called faithful under trial, with the covenant in his flesh. Dust and stars describe his posterity and the seas mark the extent of the inheritance. Isaac receives a like gift for his father’s sake. Applying the stated transmission to the promise reaches a second named recipient. -/
theorem oath (faithful promised : Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (trial : faithful Catalog.abraham)
    (oath : faithful Catalog.abraham → promised Catalog.abraham)
    (family : son Catalog.isaac Catalog.abraham)
    (likeGift : son Catalog.isaac Catalog.abraham → promised Catalog.abraham → promised Catalog.isaac) :
    ∃ p q, son q p ∧ promised p ∧ promised q := by
  exact ⟨_,_,family,oath trial,likeGift family (oath trial)⟩

/-! Sir.44.24 Sir.44.25 Sir.44.26 Sir.44.27 Gen.25.24 Gen.25.25 Gen.25.26 | isaac abraham israel | Who receives the confirmation before the division into twelve tribes?
After the renewal for Isaac, the covenant is confirmed on Jacob, the patriarch indexed as Israel. His portion is divided among twelve tribes. Genesis gives the second father and son relationship. Combining it with the first makes the recipient of the twelvefold portion a grandson of Abraham. -/
theorem threeGenerations (son : Talmud.Person → Talmud.Person → Prop)
    (confirmed : Talmud.Person → Prop)
    (parts : Talmud.Person → Nat)
    (earlier : son Catalog.isaac Catalog.abraham)
    (birth : son Catalog.israel Catalog.isaac)
    (last : confirmed Catalog.israel)
    (division : parts Catalog.israel = 12) :
    ∃ p q, son p Catalog.abraham ∧ son q p ∧ confirmed q ∧ parts q = 12 := by
  exact ⟨_,_,earlier,birth,last,division⟩

/-! Sir.45.1 Sir.45.2 Sir.45.3 Sir.45.4 Sir.45.5 Sir.45.6 | moses israel | To whom are the commandments received by Moses to be taught?
The account moves from Moses before rulers through the cloud to the law of life. Jacob and Israel occur in parallel as the people to receive instruction. They can share the same house key while the teacher remains distinct from the ancestor. -/
theorem teacher (chosen receives : Talmud.Person → Prop)
    (teachesHouse : Talmud.Person → Talmud.Person → Prop)
    (choice : chosen Catalog.moses)
    (law : receives Catalog.moses)
    (commission : ∀ p, chosen p → receives p → teachesHouse p Catalog.israel) :
    ∃ p, p ≠ Catalog.israel ∧ teachesHouse p Catalog.israel := by
  exact ⟨Catalog.moses,by decide,commission _ choice law⟩

/-! Sir.45.7 Sir.45.8 Sir.45.9 Sir.45.10 Sir.45.11 | aaron moses tribe-levi | Whose appointment explains the sound of the golden bells?
The new subject is Aaron, Moses’ brother of the tribe of Levi. The account passes from covenant and priesthood to the garments and their audible memorial. The person wearing the bells can thus be identified through both family and office. -/
theorem vestments (brother : Talmud.Person → Talmud.Person → Prop)
    (member : Talmud.Person → Catalog.Entry → Prop)
    (priest audible : Talmud.Person → Prop)
    (identity : brother Catalog.aaron Catalog.moses ∧ member Catalog.aaron Catalog.«tribe-levi»)
    (office : priest Catalog.aaron)
    (bells : ∀ p, priest p → audible p) :
    ∃ p, brother p Catalog.moses ∧ member p Catalog.«tribe-levi» ∧ priest p ∧ audible p := by
  exact ⟨_,identity.1,identity.2,office,bells _ office⟩

/-! Sir.45.12 Sir.45.13 Sir.45.14 Sir.45.15 Sir.45.16 Sir.44.26 | israel | What fixes the count of the engraved stones on the priestly garment?
The coloured robe, gold and crown are described before a restriction on who wears the garments. The engraved stones are counted by tribes of Israel. Substitution of the earlier division into twelve gives the count without counting the colours, bells or wearers. -/
theorem memorial (tribes : Talmud.Person → Nat)
    (stones : Nat)
    (division : tribes Catalog.israel = 12)
    (engraving : stones = tribes Catalog.israel) : stones = 12 := by
  exact engraving.trans division

/-! Sir.45.17 Sir.45.18 Sir.45.19 Sir.45.20 Sir.45.21 Sir.45.6 | moses israel aaron | How does the teaching office given after the anointing relate to the first teacher in the chapter?
Moses fills Aaron’s hands and anoints him. Daily service and reconciliation lead into teaching the testimonies to Jacob. The earlier commission of Moses and this commission therefore give the same house two instructors, one of whom anoints the other. -/
theorem twoTeachers (anoints teaches : Talmud.Person → Talmud.Person → Prop)
    (first : teaches Catalog.moses Catalog.israel)
    (oil : anoints Catalog.moses Catalog.aaron)
    (second : teaches Catalog.aaron Catalog.israel) :
    ∃ a b, a ≠ b ∧ anoints a b ∧ teaches a Catalog.israel ∧ teaches b Catalog.israel := by
  exact ⟨_,_,by decide,oil,first,second⟩

/-! Sir.45.22 Sir.45.23 Sir.45.24 | dathan aaron abiram korah | How many distinct leaders are named when opposition to Aaron is recalled?
Dathan and Abiron are named with their men, Core with his congregation. The account gives the groups a common opposition and describes judgment by fire. The names yield three distinct leaders without fixing the size of their companies or assigning every individual the same manner of death. -/
theorem challengers (opposes : Talmud.Person → Talmud.Person → Prop)
    (men : opposes Catalog.dathan Catalog.aaron ∧ opposes Catalog.abiram Catalog.aaron)
    (company : opposes Catalog.korah Catalog.aaron) :
    ∃ a b c, [a,b,c].Nodup ∧ opposes a Catalog.aaron ∧ opposes b Catalog.aaron ∧ opposes c Catalog.aaron := by
  exact ⟨_,_,_,by decide,men.1,men.2,company⟩

/-! Sir.45.25 Sir.45.26 Sir.45.27 | aaron | Does the denial of a portion in the land contradict the gift of an inheritance to Aaron?
The allotted firstfruits and sacrificial food are described before a denial of a landed share. Aaron provides a witness that the receipt of a portion in this account does not always mean receiving a parcel of land. -/
theorem portion (receivesFood receivesLand : Talmud.Person → Prop)
    (fruit : receivesFood Catalog.aaron)
    (restriction : ¬ receivesLand Catalog.aaron) : ¬ ∀ p, receivesFood p → receivesLand p := by
  exact fun h => restriction (h _ fruit)

/-! Sir.45.28 Sir.45.29 Sir.45.30 Sir.45.31 | phinehas eleazar israel david jesse tribe-judah | How do the priestly and royal covenants at the close differ in their recipients?
Phinees son of Eleazar intercedes for Israel and receives a covenant of peace for his priestly line. David son of Jesse is associated with Judah and a royal inheritance. Pairing each promise with its own recipient preserves both patronymics and distinguishes the two offices. -/
theorem twoCovenants (son intercedes : Talmud.Person → Talmud.Person → Prop)
    (tribe : Talmud.Person → Catalog.Entry → Prop)
    (peace throne : Talmud.Person → Prop)
    (one : son Catalog.phinehas Catalog.eleazar ∧ intercedes Catalog.phinehas Catalog.israel ∧ peace Catalog.phinehas)
    (two : son Catalog.david Catalog.jesse ∧ tribe Catalog.david Catalog.«tribe-judah» ∧ throne Catalog.david) :
    ∃ p k, p ≠ k ∧ (son p Catalog.eleazar ∧ intercedes p Catalog.israel ∧ peace p) ∧ son k Catalog.jesse ∧ tribe k Catalog.«tribe-judah» ∧ throne k := by
  exact ⟨_,_,by decide,one,two⟩

/-! Sir.46.1 Sir.46.2 Sir.46.3 Sir.46.4 | joshua nun moses israel | Whose inheritance is sought by Jesus son of Nave?
The name Jesus here belongs to Joshua. His father is Nun and his predecessor is Moses. The object of the fighting is an inheritance for Israel. The description identifies the commander by two distinct relationships and distinguishes him from the people he serves. -/
theorem successor (son follows servesHouse : Talmud.Person → Talmud.Person → Prop)
    (family : son Catalog.joshua Catalog.nun)
    (office : follows Catalog.joshua Catalog.moses)
    (cause : servesHouse Catalog.joshua Catalog.israel) :
    ∃ p, son p Catalog.nun ∧ follows p Catalog.moses ∧ servesHouse p Catalog.israel ∧ [p,Catalog.nun,Catalog.moses].Nodup := by
  exact ⟨_,family,office,cause,by decide⟩

/-! Sir.46.5 Sir.46.6 Sir.46.7 Sir.46.8 Jos.10.11 Jos.10.12 Jos.10.13 Jos.10.14 | joshua | What accompanies the image of one day made as two?
The account gives both a lengthened day and an answer to Joshua’s call in hailstones on the descent. Joshua 10 supplies the setting. In the comparison one and the same leader is associated with both signs. The simile alone does not give the clock time of the hail. -/
theorem longDay (called longDay hail : Talmud.Person → Prop)
    (appeal : called Catalog.joshua)
    (sun : longDay Catalog.joshua)
    (answer : called Catalog.joshua → hail Catalog.joshua) :
    ∃ p, longDay p ∧ called p ∧ hail p := by
  exact ⟨_,sun,appeal,answer appeal⟩

/-! Sir.46.9 Sir.46.10 Sir.46.11 Sir.46.12 | joshua moses caleb jephunneh israel | Which distinction survives the selection of two from the great company?
Joshua and Caleb son of Jephone stand together in the days of Moses. The account then singles out Caleb’s lasting strength and his people’s inheritance as a lesson for Israel. Their shared earlier role still leaves a particular later example attached to Caleb. -/
theorem companions (standsWith son exampleFor : Talmud.Person → Talmud.Person → Prop)
    (pair : standsWith Catalog.joshua Catalog.moses ∧ standsWith Catalog.caleb Catalog.moses)
    (family : son Catalog.caleb Catalog.jephunneh)
    (lesson : exampleFor Catalog.caleb Catalog.israel) :
    ∃ p q, p ≠ q ∧ standsWith p Catalog.moses ∧ standsWith q Catalog.moses ∧ son q Catalog.jephunneh ∧ exampleFor q Catalog.israel := by
  exact ⟨_,_,by decide,pair.1,pair.2,family,lesson⟩

/-! Sir.46.13 Sir.46.14 Sir.46.15 Sir.46.16 Sir.46.17 Sir.46.18 | samuel israel | Does the praise of judges leave prophecy as an exclusive alternative to judgment?
The author blesses the memory of faithful judges, then identifies Samuel as prophet, judge of the congregation under the God of Jacob and anointer of rulers. One named person occupies both functions. -/
theorem judgeAndProphet (judgesHouse : Talmud.Person → Talmud.Person → Prop)
    (prophet anoints : Talmud.Person → Prop)
    (law : judgesHouse Catalog.samuel Catalog.israel)
    (faith : prophet Catalog.samuel)
    (rule : anoints Catalog.samuel) :
    ¬ ∀ p, judgesHouse p Catalog.israel → anoints p → ¬ prophet p := by
  exact fun h => h _ law rule faith

/-! Sir.46.19 Sir.46.20 Sir.46.21 | samuel tyre philistia | How many regions does the Douay account name after Samuel’s offering and the thunder?
The account speaks of the princes of the Tyrians and the lords of the Philistines. The entries for Tyre and Philistia index their respective regions. The two descriptions cannot be collapsed to a single geographical key. The named regions need not be the place where the lamb was offered. -/
theorem thunder (calls : Talmud.Person → Prop)
    (opposedBy : Catalog.Entry → Talmud.Person → Prop)
    (lamb : calls Catalog.samuel)
    (princes : opposedBy Catalog.tyre Catalog.samuel)
    (lords : opposedBy Catalog.philistia Catalog.samuel) :
    ∃ p a b, calls p ∧ a ≠ b ∧ opposedBy a p ∧ opposedBy b p := by
  exact ⟨_,_,_,lamb,by decide,princes,lords⟩

/-! Sir.46.22 Sir.46.23 | samuel | Which words are placed on either side of Samuel’s death?
Samuel’s protest concerning money and even a shoe comes before his death and meets no accusation. A further prophetic address to the king is placed afterward. A chronology faithful to this order cannot assign both speeches to the same occasion. -/
theorem lastSpeech (account death prophecy : Talmud.Person → Nat)
    (before : account Catalog.samuel < death Catalog.samuel)
    (after : death Catalog.samuel < prophecy Catalog.samuel) :
    account Catalog.samuel + 2 ≤ prophecy Catalog.samuel := by
  omega

/-! Sir.47.1 Sir.47.2 Sir.47.3 2Sa.7.2 2Sa.7.3 2Sa.7.4 | nathan david israel nathan-h5416g | Which Nathan is placed beside the chosen king?
The sentence about the prophet opens an account of David among the children of Israel. The dialogue in Samuel also pairs the king with Nathan the prophet. That role distinguishes him from the son of David listed under the same English name. -/
theorem nathan (prophetTo chosenFrom : Talmud.Person → Talmud.Person → Prop)
    (days : prophetTo Catalog.nathan Catalog.david)
    (choice : chosenFrom Catalog.david Catalog.israel) :
    ∃ p k, prophetTo p k ∧ chosenFrom k Catalog.israel ∧ p ≠ Catalog.«nathan-h5416g» := by
  exact ⟨_,_,days,choice,by decide⟩

/-! Sir.47.3 Sir.47.4 Sir.47.5 Sir.47.6 Sir.47.7 Sir.47.8 1Sa.17.4 | david goliath philistia | How does the individual duel fit the subsequent reference to the Philistines?
The account moves from lions and bears to the stone that brings down Goliath and the honour given to David. Samuel places the giant in the camp of the Philistines. That conjunction supplies at least one individual defeat within the wider account of enemies associated with Philistia. -/
theorem sling (defeats : Talmud.Person → Talmud.Person → Prop)
    (camp : Talmud.Person → Catalog.Entry → Prop)
    (sling : defeats Catalog.david Catalog.goliath)
    (origin : camp Catalog.goliath Catalog.philistia) :
    ∃ p, camp p Catalog.philistia ∧ defeats Catalog.david p := by
  exact ⟨_,origin,sling⟩

/-! Sir.47.9 Sir.47.10 Sir.47.11 Sir.47.12 Sir.47.13 Sir.47.14 | david israel | Do the promises concerning the throne exclude the king’s earlier need of pardon?
David gives thanks and arranges singers and festivals. The account explicitly joins removal of sins to the covenant of kingship in Israel. The same king therefore supplies a case against treating the throne as evidence of never needing pardon. -/
theorem kingAndSingers (pardoned arrangedSingers : Talmud.Person → Prop)
    (throneIn : Talmud.Person → Talmud.Person → Prop)
    (music : arrangedSingers Catalog.david)
    (mercy : pardoned Catalog.david)
    (promise : throneIn Catalog.david Catalog.israel) :
    ∃ k, arrangedSingers k ∧ throneIn k Catalog.israel ∧ pardoned k := by
  exact ⟨_,music,promise,mercy⟩

/-! Sir.47.14 Sir.47.15 Sir.47.16 Sir.47.17 Sir.47.18 Sir.47.19 | solomon david israel | Who is addressed when wisdom becomes a river and fame reaches the islands?
The wise successor first named in the third person is Solomon. The next address attaches river-like wisdom, parables, songs and the wonder of distant lands to the same figure. The final mention of the God of Israel gives the object of a second admiration. -/
theorem islands (succeeds : Talmud.Person → Talmud.Person → Prop)
    (peace abundant reachesIslands : Talmud.Person → Prop)
    (honoursGodOf : Talmud.Person → Talmud.Person → Prop)
    (son : succeeds Catalog.solomon Catalog.david)
    (reign : peace Catalog.solomon)
    (address : abundant Catalog.solomon ∧ reachesIslands Catalog.solomon)
    (worship : honoursGodOf Catalog.solomon Catalog.israel) :
    ∃ k, succeeds k Catalog.david ∧ peace k ∧ abundant k ∧ reachesIslands k ∧ honoursGodOf k Catalog.israel := by
  exact ⟨_,son,reign,address.1,address.2,worship⟩

/-! Sir.47.20 Sir.47.21 Sir.47.22 Sir.47.23 Sir.47.24 Sir.47.25 | tribe-ephraim israel david | Why does the division of the kingdom leave room for a remnant?
The address passes from abundant metals through Solomon’s failure to a rebellious kingdom out of Ephraim. Mercy is then said to preserve a remnant for Jacob and David. Under those claims political division does not amount to extinction of the line. -/
theorem remnant (dividedOff : Catalog.Entry → Prop)
    (survivesHouse : Talmud.Person → Prop)
    (division : dividedOff Catalog.«tribe-ephraim»)
    (mercy : survivesHouse Catalog.israel ∧ survivesHouse Catalog.david) :
    ¬ (dividedOff Catalog.«tribe-ephraim» → ¬ survivesHouse Catalog.israel ∨ ¬ survivesHouse Catalog.david) := by
  grind

/-! Sir.47.26 Sir.47.27 Sir.47.28 Sir.47.29 Sir.47.30 Sir.47.31 1Ki.11.26 1Ki.11.43 | rehoboam solomon jeroboam nebat israel tribe-ephraim | Why distinguish Roboam’s descent from Jeroboam’s responsibility for Ephraim?
The transition from Solomon’s death to two rulers can obscure the two patronymics. Kings names Roboam as Solomon’s son and Jeroboam as Nabat’s. Sirach assigns the latter a role in Israel’s sin and Ephraim’s course. Uniqueness of the father and the distinct fathers rule out merging the rulers. -/
theorem twoKings (father : Talmud.Person → Talmud.Person)
    (misleads : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (royal : father Catalog.rehoboam = Catalog.solomon)
    (rival : father Catalog.jeroboam = Catalog.nebat)
    (acts : misleads Catalog.jeroboam Catalog.israel Catalog.«tribe-ephraim») :
    ∃ p, p ≠ Catalog.rehoboam ∧ father p = Catalog.nebat ∧ misleads p Catalog.israel Catalog.«tribe-ephraim» := by
  refine ⟨_,?_,rival,acts⟩
  intro e
  have n : Catalog.nebat ≠ Catalog.solomon := by decide
  exact n (rival.symm.trans ((congrArg father e).trans royal))

/-! Sir.48.1 Sir.48.2 Sir.48.3 Sir.48.4 | elijah | Does the opening comparison with a torch add another descent of fire?
Elias stands like fire and his word is like a torch. After famine and the shutting of heaven, fire from heaven is counted three times. Counting the simile as another such event would exceed the explicit total. -/
theorem threeFires (descents : Talmud.Person → Nat)
    (report : descents Catalog.elijah = 3) :
    descents Catalog.elijah + 1 ≠ 3 ∧ descents Catalog.elijah < 4 := by
  omega

/-! Sir.48.4 Sir.48.5 Sir.48.6 Sir.48.7 Sir.48.8 Sir.48.9 Sir.48.10 | elijah sinai israel | What work remains in view beyond the account of the fiery chariot?
The address to Elias recalls raising the dead, the fall of kings, judgment at Sinai and Horeb and the appointment of successors. The whirlwind is followed by a recorded charge to reconcile families and restore Jacob’s tribes. A commission remains distinct from an assertion of its completion. -/
theorem commission (heard : Talmud.Person → Catalog.Entry → Prop)
    (taken : Talmud.Person → Prop)
    (chargedFor : Talmud.Person → Talmud.Person → Prop)
    (mountain : heard Catalog.elijah Catalog.sinai)
    (chariot : taken Catalog.elijah)
    (future : chargedFor Catalog.elijah Catalog.israel) :
    ∃ p, heard p Catalog.sinai ∧ taken p ∧ chargedFor p Catalog.israel := by
  exact ⟨_,mountain,chariot,future⟩

/-! Sir.48.11 Sir.48.12 Sir.48.13 Sir.48.14 Sir.48.15 Sir.48.16 | elisha elijah | What does the succession from Elias to Eliseus establish about the response of the people?
A blessing on witnesses precedes the change of subject. The spirit of Elias is associated with Eliseus, whose works in life and death are then praised. The people are said to persist in their sins. Their failure defeats the inference that wonders guarantee repentance. -/
theorem twoProphets (succeeds : Talmud.Person → Talmud.Person → Prop)
    (wonders convertsPeople : Talmud.Person → Prop)
    (spirit : succeeds Catalog.elisha Catalog.elijah)
    (signs : wonders Catalog.elisha)
    (response : ¬ convertsPeople Catalog.elisha) :
    ¬ ∀ p, succeeds p Catalog.elijah → wonders p → convertsPeople p := by
  exact fun h => response (h _ spirit signs)

/-! Sir.48.16 Sir.48.17 Sir.48.18 Sir.48.19 Sir.48.20 | hezekiah david jerusalem sennacherib rabshakeh | Which threat is associated with the reign of the king who brought water into the city?
The account leaves a prince in David’s house and distinguishes good conduct from sin. Ezechias fortifies the city and provides water. During his reign Sennacherib sends Rabsaces and threatens Sion. Connecting the two descriptions by city does not identify the engineer with the attacker. -/
theorem waterAndSiege (line : Talmud.Person → Talmud.Person → Prop)
    (supplies threatens : Talmud.Person → Catalog.Entry → Prop)
    (sends : Talmud.Person → Talmud.Person → Prop)
    (prince : line Catalog.hezekiah Catalog.david)
    (water : supplies Catalog.hezekiah Catalog.jerusalem)
    (assault : sends Catalog.sennacherib Catalog.rabshakeh ∧ threatens Catalog.sennacherib Catalog.jerusalem) :
    ∃ city k a, line k Catalog.david ∧ supplies k city ∧ k ≠ a ∧ sends a Catalog.rabshakeh ∧ threatens a city := by
  exact ⟨_,_,_,prince,water,by decide,assault⟩

/-! Sir.48.20 Sir.48.21 Sir.48.22 Sir.48.23 Sir.48.24 | jerusalem assyria isaiah | What distinguishes the hands stretched against Sion from the hands raised in prayer?
The city’s fear leads to an appeal and an answer. Isaias is named in connection with purification and the army of Assyria is overthrown. These two outcomes give the threatened city and the attacking army different places in the account. -/
theorem twoHands (purifies : Talmud.Person → Catalog.Entry → Prop)
    (attackedBy : Catalog.Entry → Catalog.Entry → Prop)
    (defeatedArmy : Catalog.Entry → Prop)
    (siege : attackedBy Catalog.jerusalem Catalog.assyria)
    (answer : purifies Catalog.isaiah Catalog.jerusalem)
    (endOfSiege : defeatedArmy Catalog.assyria) :
    ∃ c a, c ≠ a ∧ attackedBy c a ∧ purifies Catalog.isaiah c ∧ defeatedArmy a := by
  exact ⟨_,_,by decide,siege,answer,endOfSiege⟩

/-! Sir.48.25 Sir.48.26 Sir.48.27 Sir.48.28 | hezekiah david isaiah jerusalem | Who gives the example, follows it and speaks comfort to Sion?
Ezechias follows David’s way under the direction of Isaias. The lengthening of the king’s life is followed by the prophet’s foresight and comfort to mourners in Jerusalem. The teacher, the earlier model and the reigning king occupy distinct positions. -/
theorem threeRoles (follows directs : Talmud.Person → Talmud.Person → Prop)
    (comforts : Talmud.Person → Catalog.Entry → Prop)
    (conduct : follows Catalog.hezekiah Catalog.david)
    (instruction : directs Catalog.isaiah Catalog.hezekiah)
    (future : comforts Catalog.isaiah Catalog.jerusalem) :
    ∃ a b c, [a,b,c].Nodup ∧ follows b a ∧ directs c b ∧ comforts c Catalog.jerusalem := by
  exact ⟨_,_,_,by decide,conduct,instruction,future⟩

/-! Sir.49.1 Sir.49.2 Sir.49.3 Sir.49.4 Sir.49.5 Sir.49.6 Sir.49.7 Sir.47.13 | david tribe-judah hezekiah josiah | How should the three royal exceptions be read beside David’s pardon?
Josias is praised for removing abominations. The text then sets David, Ezechias and Josias apart in a judgment about the kings of Judah forsaking the law. Since the same book has spoken of pardon for David, being named in the exception list cannot simply be equated with never needing pardon. -/
theorem exceptions (pardoned : Talmud.Person → Prop)
    (exception : Talmud.Person → Catalog.Entry → Prop)
    (kings : exception Catalog.david Catalog.«tribe-judah» ∧ exception Catalog.hezekiah Catalog.«tribe-judah» ∧ exception Catalog.josiah Catalog.«tribe-judah»)
    (earlier : pardoned Catalog.david) :
    (∃ p, exception p Catalog.«tribe-judah» ∧ pardoned p) ∧ [Catalog.david,Catalog.hezekiah,Catalog.josiah].Nodup := by
  exact ⟨⟨_,kings.1,earlier⟩,by decide⟩

/-! Sir.49.7 Sir.49.8 Sir.49.9 Jer.1.5 Jer.1.10 | jeremiah | Does the city’s destruction exhaust the commission attributed to Jeremias?
The ruined city is associated with his prediction. The description of a prophet appointed from the womb echoes the two directions of his commission in Jeremiah, uprooting and building. A reading restricted to one direction drops the other purpose. -/
theorem twoTasks (predictsRuin rebuildsByWord : Talmud.Person → Prop)
    (city : predictsRuin Catalog.jeremiah)
    (charge : rebuildsByWord Catalog.jeremiah) : ¬ ∀ p, predictsRuin p → ¬ rebuildsByWord p := by
  exact fun h => h _ city charge

/-! Sir.49.10 Sir.49.11 Sir.49.12 | ezekiel israel | Which images belong to the named prophet before the mention of the twelve?
Ezechiel is explicitly associated with the chariot of cherubim. On reading the following pronoun as continuing that subject he also speaks of enemies under the figure of rain. The next praise credits a group of twelve with strengthening Jacob. The group has a separate count. -/
theorem visionAndRain (seesChariot speaksOfRain : Talmud.Person → Prop)
    (numberStrengthening : Talmud.Person → Nat)
    (vision : seesChariot Catalog.ezekiel)
    (next : speaksOfRain Catalog.ezekiel)
    (group : numberStrengthening Catalog.israel = 12) :
    ∃ p, seesChariot p ∧ speaksOfRain p ∧ 1 < numberStrengthening Catalog.israel := by
  exact ⟨_,vision,next,by omega⟩

/-! Sir.49.13 Sir.49.14 Sir.49.15 | zerubbabel joshua-h3091j jehozadak nehemiah | How are the workers at the house distinguished from the restorer of the gates?
Zorobabel and Jesus son of Josedec are named together in connection with building the temple. Nehemias receives separate praise for walls, gates and houses. The three named figures remain distinct even when the activities can all be called rebuilding. -/
theorem builders (buildsTemple restoresGates : Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (house : buildsTemple Catalog.zerubbabel ∧ buildsTemple Catalog.«joshua-h3091j»)
    (family : son Catalog.«joshua-h3091j» Catalog.jehozadak)
    (walls : restoresGates Catalog.nehemiah) :
    ∃ a b c, [a,b,c].Nodup ∧ buildsTemple a ∧ buildsTemple b ∧ son b Catalog.jehozadak ∧ restoresGates c := by
  exact ⟨_,_,_,by decide,house.1,house.2,family,walls⟩

/-! Sir.49.16 Sir.49.17 Sir.49.18 Sir.49.19 | adam shem enoch joseph seth | Why does the last cluster of names resist a chronological reading of the whole list?
After the builders come Henoch, Joseph and the reminder of his bones, then Seth, Sem and finally Adam. Reading the last name as the one at the beginning makes the direction clear. The last two positions alone refute a strictly increasing order of birth. -/
theorem backToBeginning (born : Talmud.Person → Nat)
    (beginning : born Catalog.adam < born Catalog.shem) :
    let names := [Catalog.enoch,Catalog.joseph,Catalog.seth,Catalog.shem,Catalog.adam]; names.Nodup ∧ ¬ names.Pairwise (fun a b => born a < born b) := by
  dsimp
  constructor
  · decide
  · intro h
    simp only [List.pairwise_cons] at h
    exact Nat.not_lt_of_ge (Nat.le_of_lt beginning) (h.2.2.2.1 _ (by simp))

/-! Sir.50.1 Sir.50.2 Sir.50.3 Sir.50.4 Sir.50.5 | simon-son-of-onias onias-sir | Which claims about the temple and the water supply are actually made about Simon?
The opening identifies Simon as the son of Onias and credits him with the works on the temple, court and city. It dates the overflowing wells to his days. Combining the claims yields a single period for the works and the waters without making him the cause of the flow. -/
theorem wells (son : Talmud.Person → Talmud.Person → Prop)
    (fortifies wellsInDays : Talmud.Person → Prop)
    (family : son Catalog.«simon-son-of-onias» Catalog.«onias-sir»)
    (work : fortifies Catalog.«simon-son-of-onias»)
    (time : wellsInDays Catalog.«simon-son-of-onias») :
    ∃ p, son p Catalog.«onias-sir» ∧ fortifies p ∧ wellsInDays p := by
  exact ⟨_,family,work,time⟩

/-! Sir.50.6 Sir.50.7 Sir.50.8 Sir.50.9 Sir.50.10 Sir.50.11 Sir.50.12 | simon-son-of-onias | What keeps the comparisons with a star, lilies and a golden vessel tied to one figure?
The comparisons move from the heavens to spring flowers, lilies by water, incense, fire, gold and trees. Putting on the robe and going to the altar identify the same high priest throughout. Multiple images therefore need not correspond to multiple wearers of the robe. -/
theorem lilies (likeStar likeLilies vested : Talmud.Person → Prop)
    (sky : likeStar Catalog.«simon-son-of-onias»)
    (bank : likeLilies Catalog.«simon-son-of-onias»)
    (altar : vested Catalog.«simon-son-of-onias») :
    ∃ p, vested p ∧ likeStar p ∧ likeLilies p := by
  exact ⟨_,altar,sky,bank⟩

/-! Sir.50.12 Sir.50.13 Sir.50.14 Sir.50.15 Sir.50.16 Sir.50.17 | simon-son-of-onias lebanon aaron israel | Who stands in the middle of the ring of priests?
Simon takes the portions and stands by the altar. The comparison with a cedar in Lebanon and branches of palms gives a shape to the circle of Aaron’s sons, with the congregation of Israel present for the offering. The two collective names thus perform different roles. -/
theorem circle (cedar : Talmud.Person → Catalog.Entry → Prop)
    (ring audience : Talmud.Person → Talmud.Person → Prop)
    (image : cedar Catalog.«simon-son-of-onias» Catalog.lebanon)
    (priests : ring Catalog.aaron Catalog.«simon-son-of-onias»)
    (people : audience Catalog.israel Catalog.«simon-son-of-onias») :
    ∃ p a b, a ≠ b ∧ cedar p Catalog.lebanon ∧ ring a p ∧ audience b p := by
  exact ⟨_,_,_,by decide,image,priests,people⟩

/-! Sir.50.16 Sir.50.17 Sir.50.18 Sir.50.19 Sir.50.20 Sir.50.21 Sir.50.22 Sir.50.23 | aaron israel | What separates the libation from the raising of hands over Israel?
The sons of Aaron sound trumpets after the outpouring. The people fall down, singers raise their voices, and prayer continues until the service ends. Only then does the priest come down to lift his hands. The trumpet blast is strictly between those outward acts in the narrative order. -/
theorem trumpets (libation endOfService : Nat)
    (trumpet blessingOf : Talmud.Person → Nat)
    (first : libation < trumpet Catalog.aaron)
    (people : trumpet Catalog.aaron < endOfService)
    (later : endOfService < blessingOf Catalog.israel) :
    libation < trumpet Catalog.aaron ∧ trumpet Catalog.aaron + 2 ≤ blessingOf Catalog.israel := by
  omega

/-! Sir.50.22 Sir.50.23 Sir.50.24 Sir.50.25 Sir.50.26 | israel | How does the blessing over the congregation lead into the request for peace?
The gesture is made over the children of Israel. After remembrance of mercy from birth, the petition asks for joy and peace in Israel and confidence in that mercy. The repeated house key unites recipients of the gesture and the petitions without assuming that peace has already arrived. -/
theorem congregation (blessed peaceRequested confidenceRequested : Talmud.Person → Prop)
    (gesture : blessed Catalog.israel)
    (petition : peaceRequested Catalog.israel ∧ confidenceRequested Catalog.israel) :
    ∃ h, blessed h ∧ peaceRequested h ∧ confidenceRequested h := by
  exact ⟨_,gesture,petition⟩

/-! Sir.50.27 Sir.50.28 | seir-mount philistia shechem | Why can the speaker count two nations and still give three descriptions?
The polemic names people associated with mount Seir, the Philistines and inhabitants of Sichem. It withholds the designation nation from the third. The speaker’s classification has two entries while the geographical index must retain all three, independently of his judgment. -/
theorem twoAndThree (countedBySpeaker : Catalog.Entry → Prop)
    (first : countedBySpeaker Catalog.«seir-mount»)
    (second : countedBySpeaker Catalog.philistia)
    (third : ¬ countedBySpeaker Catalog.shechem) :
    [Catalog.«seir-mount»,Catalog.philistia,Catalog.shechem].Nodup ∧ ∀ p ∈ [Catalog.«seir-mount»,Catalog.philistia,Catalog.shechem], countedBySpeaker p ↔ p ∈ [Catalog.«seir-mount»,Catalog.philistia] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl
  · exact iff_of_true first (by simp)
  · exact iff_of_true second (by simp)
  · exact iff_of_false third (by decide)

/-! Sir.50.29 Sir.50.30 Sir.50.31 Sir.51.1 | jesus-ben-sirach jerusalem joshua joshua-h3091j | How does the signature connect the teaching and the prayer that follows?
Jesus son of Sirach of Jerusalem is credited with writing the instruction to be practised and kept in the heart. The next heading gives a prayer of the same sage. His directory entry uses the shared Ben Sira identity and is distinct from the commander and the high priest of earlier chapters. -/
theorem signature (fromCity : Talmud.Person → Catalog.Entry → Prop)
    (writes prays : Talmud.Person → Prop)
    (signature : fromCity Catalog.«jesus-ben-sirach» Catalog.jerusalem ∧ writes Catalog.«jesus-ben-sirach»)
    (title : prays Catalog.«jesus-ben-sirach») :
    ∃ p, fromCity p Catalog.jerusalem ∧ writes p ∧ prays p ∧ p ≠ Catalog.joshua ∧ p ≠ Catalog.«joshua-h3091j» := by
  exact ⟨_,signature.1,signature.2,title,by decide,by decide⟩

/-! Sir.51.1 Sir.51.2 Sir.51.3 Sir.51.4 Sir.51.5 Sir.51.6 Sir.51.7 Sir.51.8 | jesus-ben-sirach | Does the speaker’s deliverance mean that he was never surrounded by fire?
The opening thanks mentions false speech, danger to life, flames and slander. The speaker expressly places himself in the midst of the fire while denying that he was burnt. Within the prayer that is a counterexample to an unqualified inference from exposure to injury. -/
theorem flames (surrounded burnt praises : Talmud.Person → Prop)
    (flame : surrounded Catalog.«jesus-ben-sirach»)
    (rescue : ¬ burnt Catalog.«jesus-ben-sirach»)
    (thanks : praises Catalog.«jesus-ben-sirach») :
    ¬ ∀ p, praises p → surrounded p → burnt p := by
  exact fun h => rescue (h _ thanks flame)

/-! Sir.51.9 Sir.51.10 Sir.51.11 Sir.51.12 Sir.51.13 Sir.51.14 Sir.51.15 Sir.51.16 Sir.51.17 | jesus-ben-sirach | Why is the claim that no one helped followed by thanks for help?
The speaker specifies the human aid he sought in vain, then recalls mercy, calls for rescue and says the prayer was heard. Those statements require different scopes for the two kinds of help. If every rescue required a human rescuer the report would contradict itself. -/
theorem succour (humanHelp saved heard : Talmud.Person → Prop)
    (alone : ¬ humanHelp Catalog.«jesus-ben-sirach»)
    (prayer : heard Catalog.«jesus-ben-sirach»)
    (rescue : saved Catalog.«jesus-ben-sirach») : ¬ ∀ p, heard p → saved p → humanHelp p := by
  exact fun h => alone (h _ prayer rescue)

/-! Sir.51.18 Sir.51.19 Sir.51.20 Sir.51.21 Sir.51.22 Sir.51.23 | jesus-ben-sirach | Did the search for wisdom begin only after the author’s journeys?
The speaker describes seeking wisdom in youth before wandering, praying near the temple and intending to pursue her to the end. Later profit from hearing and the wish to praise the giver are compatible with a search already under way at departure. -/
theorem youth (search travel finish : Talmud.Person → Nat)
    (early : search Catalog.«jesus-ben-sirach» < travel Catalog.«jesus-ben-sirach»)
    (later : travel Catalog.«jesus-ben-sirach» ≤ finish Catalog.«jesus-ben-sirach») :
    ∃ p, search p < travel p ∧ search p < finish p := by
  exact ⟨_,early,Nat.lt_of_lt_of_le early later⟩

/-! Sir.51.21 Sir.51.22 Sir.51.23 Sir.51.24 Sir.51.25 Sir.51.26 Sir.51.27 Sir.51.28 Sir.51.29 Sir.51.30 |  | Why does finding wisdom not contradict the speaker’s lament over ignorance?
The speaker reports gaining much, striving, lamenting ignorance and finding wisdom. Knowing some things and lacking others are compatible. In the model of a learner who knows one lesson and still lacks another, the lessons have to be distinct. -/
theorem progress (learned : Nat → Prop)
    (profit : ∃ a, learned a)
    (limit : ∃ b, ¬ learned b) : ∃ a b, a ≠ b ∧ learned a ∧ ¬ learned b := by
  grind

/-! Sir.51.31 Sir.51.32 Sir.51.33 Sir.51.34 Sir.51.35 Sir.51.36 Sir.51.37 Sir.51.38 |  | What price is excluded when the thirsty are invited to the house of discipline?
The unlearned are invited to acquire wisdom without silver and take up a yoke. The teacher describes little labour and great rest, then values instruction like wealth and places the work before its reward. A zero silver payment is compatible with both positive effort and a later return. -/
theorem price (silver effort work reward : Nat)
    (invitation : silver = 0)
    (yoke : 0 < effort)
    (time : work < reward) : silver < effort ∧ work ≠ reward := by
  omega

end Bible.SirachAncestors
