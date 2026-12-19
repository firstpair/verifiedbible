import Bible.Catalog

namespace Bible.PsalmsWorks

/-! Psa.101.1 Psa.101.2 Psa.101.3 Psa.101.4 Psa.101.5 Psa.101.6 |  | Why is a speedy answer requested in the poor man’s prayer?
The speaker’s days vanish like smoke, grass withers and the usual bread is forgotten. A hearing is requested on the day of trouble itself. If it is to occur within that day, a delay until the next day misses the requested window. -/
theorem urgency (cry answer dayEnd : Nat)
    (sameDay : cry ≤ answer ∧ answer < dayEnd) :
    0 < dayEnd - cry ∧ answer - cry < dayEnd - cry := by
  omega

/-! Psa.101.5 Psa.101.6 Psa.101.7 Psa.101.8 Psa.101.9 Psa.101.10 Psa.101.11 Psa.101.12 |  | Are the lines about forgotten bread and eating ashes mutually exclusive?
The sufferer forgets to eat bread. Bird images convey solitude and the drink is mixed with weeping. The simile of ashes as bread gives the ashes a place at the meal. It does not say ordinary bread was eaten. -/
theorem bread (eats : Nat → Prop)
    (ashes bread : Nat)
    (forgot : ¬ eats bread)
    (meal : eats ashes) : ashes ≠ bread ∧ ∃ food, eats food ∧ food ≠ bread := by
  grind

/-! Psa.101.12 Psa.101.13 Psa.101.14 Psa.101.15 Psa.101.16 Psa.101.17 Psa.101.18 | jerusalem | What is the contrast between the fading shadow and the appointed time for Sion?
The singer’s days decline. The enduring Lord has a time to pity Sion. Servants cherish the stones, rebuilding is proclaimed and the humble are heard. A passing individual need not exhaust the time during which the city is remembered. -/
theorem appointedTime (remembers : Catalog.Entry → Nat → Prop)
    (lifeEnd : Nat)
    (enduring : ∀ t, remembers Catalog.jerusalem t) :
    ∀ n, ∃ t, lifeEnd < t ∧ n < t ∧ remembers Catalog.jerusalem t := by
  intro n
  exact ⟨lifeEnd+n+1,by omega,by omega,enduring _⟩

/-! Psa.101.17 Psa.101.18 Psa.101.19 Psa.101.20 Psa.101.21 Psa.101.22 Psa.101.23 | jerusalem | How can an assembly in Jerusalem include people who were not present when the account was written?
The record is directed to a later generation. From the sanctuary come attention to captives and release, with praise to be proclaimed in Sion when peoples gather. A person born after the writing may still join the later assembly. -/
theorem written (written born : Nat)
    (assembly : Catalog.Entry → Nat)
    (future : written < born)
    (present : born ≤ assembly Catalog.jerusalem) :
    written < assembly Catalog.jerusalem ∧ ¬ born ≤ written := by
  omega

/-! Psa.101.23 Psa.101.24 Psa.101.25 Psa.101.26 Psa.101.27 Psa.101.28 Psa.101.29 |  | What remains when the heavens change like clothing?
The petitioner asks to be spared in midlife. The earth and heavens are described as founded and then changed like a garment, while their maker remains the same. The closing concern is the continuation of servants’ children. The change in created things does not imply a change in their maker. -/
theorem garment (creation maker : Nat → Nat)
    (early late : Nat)
    (altered : creation early ≠ creation late)
    (same : maker early = maker late) :
    ∃ t u, t ≠ u ∧ maker t = maker u ∧ creation t ≠ creation u := by
  exact ⟨_,_,fun h => altered (congrArg creation h),same,altered⟩

/-! Psa.102.1 Psa.102.2 Psa.102.3 Psa.102.4 Psa.102.5 Psa.102.6 | david | How inclusive is the command to remember benefits in David’s song?
The soul is told to bless and forget none. Forgiveness, healing, rescue, compassion and renewed strength form the catalogue. A rule against forgetting any benefit reaches even one item selected from the middle of the list. -/
theorem benefits (benefit remembered : Talmud.Person → Nat → Prop)
    (healing rescue : Nat)
    (gifts : benefit Catalog.david healing ∧ benefit Catalog.david rescue)
    (charge : ¬ ∃ g, benefit Catalog.david g ∧ ¬ remembered Catalog.david g) :
    remembered Catalog.david healing ∧ remembered Catalog.david rescue := by
  grind

/-! Psa.102.6 Psa.102.7 Psa.102.8 Psa.102.9 Psa.102.10 Psa.102.11 Psa.102.12 | moses israel | Why distinguish the recipient of the ways from the recipients of the acts?
The song mentions judgment for the wronged. Knowledge of the ways is given to Moses and the divine will is shown to the children of Israel. Mercy exceeds strict repayment. These two descriptions of disclosure have different grammatical recipients even where their content overlaps. -/
theorem ways (shownWays shownToHouse : Talmud.Person → Prop)
    (leader : shownWays Catalog.moses)
    (people : shownToHouse Catalog.israel) : ∃ p q, shownWays p ∧ shownToHouse q ∧ p ≠ q := by
  exact ⟨_,_,leader,people,by decide⟩

/-! Psa.102.11 Psa.102.12 Psa.102.13 Psa.102.14 Psa.102.15 Psa.102.16 Psa.102.17 Psa.102.18 |  | How far beyond the grasslike life does the covenant promise reach?
Compassion is compared to a father’s regard for children. A human life passes like grass while mercy extends to children’s children who keep the covenant. The promise explicitly allows a later generation to outlive the first. -/
theorem grass (child : Nat → Nat → Prop)
    (keeps receives : Nat → Prop)
    (promise : ∀ a b c, child b a → child c b → keeps c → receives c) :
    ∀ a c, (∃ b, child b a ∧ child c b) → keeps c → receives c := by
  rintro a c ⟨b,h,k⟩ f
  exact promise a b c h k f

/-! Psa.102.18 Psa.102.19 Psa.102.20 Psa.102.21 Psa.102.22 |  | Does the summons to the hosts leave out other works?
After the throne is named the summons runs from angels through ministers to every work in every place of dominion. Each work belonging to that domain falls under the last summons even if it has no office as a minister. -/
theorem allWorks (work within minister called : Nat → Prop)
    (lastCall : ∀ w, work w → within w → called w)
    (elsewhere : ∃ w, work w ∧ within w ∧ ¬ minister w) : ∃ w, called w ∧ ¬ minister w := by
  grind

/-! Psa.103.1 Psa.103.2 Psa.103.3 Psa.103.4 Psa.103.5 Psa.103.6 Psa.103.7 Psa.103.8 Psa.103.9 | david | How can waters stand above the mountains and later be forbidden to cover the earth?
The song for David moves from a canopy of light and upper waters to the deep covering the earth. The rebuke is followed by a boundary. If a covering was possible only before that limit took effect, its occurrence locates it earlier. -/
theorem bound (singsOf : Talmud.Person → Nat → Prop)
    (covers : Nat → Prop)
    (limit t : Nat)
    (first : singsOf Catalog.david t ∧ covers t)
    (boundary : ∀ u, limit ≤ u → ¬ covers u) : singsOf Catalog.david t ∧ t < limit := by
  grind

/-! Psa.103.8 Psa.103.9 Psa.103.10 Psa.103.11 Psa.103.12 Psa.103.13 |  | What kind of water movement remains possible after the boundary is set?
The ban concerns a return of waters to cover the earth. Springs are still sent through valleys, animals drink in thirst and hills receive water. The existence of a flowing spring is compatible with the absence of a universal flood. -/
theorem channels (flows floods : Nat → Prop)
    (boundary : ∀ t, ¬ floods t)
    (springs : ∃ t, flows t) : ∃ t, flows t ∧ ¬ floods t := by
  grind

/-! Psa.103.12 Psa.103.13 Psa.103.14 Psa.103.15 Psa.103.16 Psa.103.17 Psa.103.18 | lebanon | Who finds a home in the watered landscape?
The watered earth yields grass, bread, wine and oil. Planted cedars of Libanus and other trees become nesting places, while heights and rocks shelter other animals. A bird nesting in a planted tree and a hart finding refuge on a hill have different kinds of shelter. -/
theorem cedars (plantedIn : Nat → Catalog.Entry → Prop)
    (nests sheltersHart : Nat → Prop)
    (tree hill : Nat)
    (cedar : plantedIn tree Catalog.lebanon)
    (birds : nests tree)
    (heights : sheltersHart hill)
    (different : tree ≠ hill) :
    ∃ t h, t ≠ h ∧ plantedIn t Catalog.lebanon ∧ nests t ∧ sheltersHart h := by
  exact ⟨_,_,different,cedar,birds,heights⟩

/-! Psa.103.18 Psa.103.19 Psa.103.20 Psa.103.21 Psa.103.22 Psa.103.23 Psa.103.24 |  | How does sunrise divide the activities of lions and workers?
The moon marks seasons and sunset brings animals out. Young lions seek prey at night and withdraw at sunrise as human beings go to work until evening. With sunrise as the common boundary, the two described intervals have no shared interior time. -/
theorem shifts (sunset sunrise evening : Nat)
    (night : sunset < sunrise)
    (day : sunrise < evening) :
    sunset < evening ∧ ¬ ∃ t, (sunset ≤ t ∧ t < sunrise) ∧ (sunrise ≤ t ∧ t < evening) := by
  omega

/-! Psa.103.24 Psa.103.25 Psa.103.26 Psa.103.27 Psa.103.28 |  | How can the ships and the dragon share a verse but have different verse numbers in Italian?
The sea contains creatures large and small. Ships go there and the dragon plays there. Douay joins the two in verse 26. Martini puts the dragon in the next verse. Their common setting can be recovered by taking the two-line span, while the creature alone belongs to its second line. -/
theorem seaDragon (ships dragon : Nat)
    (shipLine : ships = 26)
    (dragonLine : dragon = 27) :
    ships ≠ dragon ∧ [ships,dragon] = [26,27] ∧ dragon = ships + 1 := by
  grind

/-! Psa.103.25 Psa.103.26 Psa.103.27 Psa.103.28 Psa.103.29 Psa.103.30 |  | Which contrast turns the description of feeding into an account of renewal?
The creatures wait for food and gather what is given. Withdrawal of breath leads to dust and sending of spirit brings renewal. Read as successive conditions, a return to dust can be followed by renewed life without making the two states simultaneous. -/
theorem dependence (dust living : Nat → Prop)
    (withdraw send : Nat)
    (gone : dust withdraw ∧ ¬ living withdraw)
    (newLife : living send) : withdraw ≠ send ∧ ∃ t, dust t ∧ ¬ living t := by
  grind

/-! Psa.103.29 Psa.103.30 Psa.103.31 Psa.103.32 Psa.103.33 Psa.103.34 Psa.103.35 |  | Does the vow of song extend beyond the singer’s lifetime?
The earth is renewed, mountains smoke and enduring glory is desired. The singer promises praise while he lives. That promise covers every living moment and by itself makes no demand about a later moment. -/
theorem lifelong (alive : Nat → Prop)
    (afterTime : Nat)
    (limit : ¬ alive afterTime) :
    ∃ sings : Nat → Prop, (∀ t, alive t → sings t) ∧ ¬ sings afterTime := by
  exact ⟨alive,fun _ h => h,limit⟩

/-! Psa.104.1 Psa.104.2 Psa.104.3 Psa.104.4 Psa.104.5 Psa.104.6 Psa.104.7 | abraham israel | Whom does the call to remember address after calling for proclamation among the nations?
The song asks for praise and a telling of wonders among the nations. It turns to the seed of Abraham and sons of Jacob. Someone belonging to both descriptions can receive one command to remember without requiring two different calls. -/
theorem hearers (descends : Nat → Talmud.Person → Prop)
    (called : Nat → Prop)
    (invitation : ∀ p, descends p Catalog.abraham ∨ descends p Catalog.israel → called p) :
    ∀ p, ¬ called p → ¬ descends p Catalog.abraham ∧ ¬ descends p Catalog.israel := by
  grind

/-! Psa.104.6 Psa.104.7 Psa.104.8 Psa.104.9 Psa.104.10 Psa.104.11 Psa.104.12 | abraham isaac israel canaan | How many patriarchal bearers are needed for covenant, oath and law?
The covenant is made with Abraham and sworn to Isaac. It is appointed to Jacob and restated under the name Israel. The land promised is Chanaan, even while the recipients are few and sojourning. The four personal name occurrences resolve to three distinct patriarchs. -/
theorem covenant (covenant oath law : Talmud.Person → Prop)
    (land : Talmud.Person → Catalog.Entry → Prop)
    (promise : covenant Catalog.abraham ∧ oath Catalog.isaac ∧ law Catalog.israel)
    (gift : land Catalog.israel Catalog.canaan) :
    ∃ a b c, (covenant a ∧ oath b ∧ law c) ∧ land c Catalog.canaan ∧ [a,b,c].Nodup := by
  exact ⟨_,_,_,promise,gift,by decide⟩

/-! Psa.104.11 Psa.104.12 Psa.104.13 Psa.104.14 Psa.104.15 Psa.104.16 |  | How broad is the protection during passage from kingdom to kingdom?
The promised land and the later movements are both recalled. Though few and travelling, the anointed are protected against every aggressor and even kings are rebuked. A king therefore cannot be an exception to the prohibition of harm. -/
theorem sojourners (king harms : Nat → Prop)
    (protection : ¬ ∃ p, harms p) : ¬ ∃ p, king p ∧ harms p := by
  grind

/-! Psa.104.16 Psa.104.17 Psa.104.18 Psa.104.19 Psa.104.20 Psa.104.21 Psa.104.22 Psa.104.23 | joseph israel egypt ham | What intervenes between Joseph being sent ahead and the household’s arrival?
Famine introduces the recollection of Joseph sold and fettered, then freed and entrusted with the king’s possessions. Israel sojourns in Egypt, also called the land of Cham. The one in bonds precedes the later sojourner and is free before the arrival. -/
theorem beforeThem (bonds freed rules : Talmud.Person → Nat)
    (arrives : Talmud.Person → Catalog.Entry → Nat)
    (namedFor : Catalog.Entry → Talmud.Person → Prop)
    (prison : bonds Catalog.joseph < freed Catalog.joseph)
    (promotion : freed Catalog.joseph ≤ rules Catalog.joseph)
    (journey : rules Catalog.joseph < arrives Catalog.israel Catalog.egypt)
    (land : namedFor Catalog.egypt Catalog.ham) :
    namedFor Catalog.egypt Catalog.ham ∧ bonds Catalog.joseph < arrives Catalog.israel Catalog.egypt ∧ freed Catalog.joseph < arrives Catalog.israel Catalog.egypt := by
  exact ⟨land,by omega,by omega⟩

/-! Psa.104.23 Psa.104.24 Psa.104.25 Psa.104.26 Psa.104.27 Psa.104.28 Psa.104.29 | moses egypt aaron ham | Who receives the commission before the change of water into blood?
Growth and hostility in Egypt precede the sending of Moses and Aaron. The land of Cham is the setting for signs, including darkness, the changed water and the death of fish. Two envoys share that setting without becoming one bearer. -/
theorem twoEnvoys (sentTo : Talmud.Person → Catalog.Entry → Prop)
    (namedFor : Catalog.Entry → Talmud.Person → Prop)
    (fishLost : Catalog.Entry → Prop)
    (mission : sentTo Catalog.moses Catalog.egypt ∧ sentTo Catalog.aaron Catalog.egypt)
    (land : namedFor Catalog.egypt Catalog.ham)
    (water : fishLost Catalog.egypt) :
    ∃ a b place, (sentTo a place ∧ sentTo b place) ∧ a ≠ b ∧ namedFor place Catalog.ham ∧ fishLost place := by
  exact ⟨_,_,_,mission,by decide,land,water⟩

/-! Psa.104.28 Psa.104.29 Psa.104.30 Psa.104.31 Psa.104.32 Psa.104.33 Psa.104.34 Psa.104.35 Psa.104.36 |  | In what order are the injuries to water and vegetation recalled?
The water changes before frogs and flies. Hail in place of rain strikes trees before locusts consume the vegetation. The death of the firstborn concludes the sequence. The order here is the order of this song. -/
theorem hail (waters frogs flies hail locust firstborn : Nat)
    (river : waters < frogs ∧ frogs < flies)
    (fields : flies < hail ∧ hail < locust)
    (last : locust < firstborn) : waters < hail ∧ frogs < locust ∧ hail < firstborn := by
  omega

/-! Psa.104.36 Psa.104.37 Psa.104.38 Psa.104.39 Psa.104.40 Psa.104.41 | egypt | What changes between departure from Egypt and passage through dry land?
Fear in Egypt accompanies relief at departure. Cloud and fire then cover day and night. The travellers receive quail and bread before the song describes flowing water from rock. A waterless starting condition is compatible with rivers in the same place later. -/
theorem departure (leaves : Catalog.Entry → Nat)
    (water : Nat → Prop)
    (rock beforeRock : Nat)
    (journey : leaves Catalog.egypt ≤ beforeRock)
    (dry : ¬ water beforeRock)
    (change : beforeRock < rock)
    (flow : water rock) : ∃ a b, leaves Catalog.egypt ≤ a ∧ a < b ∧ ¬ water a ∧ water b := by
  exact ⟨_,_,journey,change,dry,flow⟩

/-! Psa.104.8 Psa.104.9 Psa.104.10 Psa.104.11 Psa.104.41 Psa.104.42 Psa.104.43 Psa.104.44 Psa.104.45 | abraham canaan | What purpose does the closing line give for the inheritance?
Water from the rock and joyful departure lead back to the word remembered for Abraham. Possession of lands is directed toward keeping the law. An intended observance can be distinguished from a claim of universal compliance by the recipients. -/
theorem purpose (wordTo : Talmud.Person → Prop)
    (given intended : Catalog.Entry → Prop)
    (memory : wordTo Catalog.abraham)
    (inheritance : given Catalog.canaan)
    (purpose : given Catalog.canaan → intended Catalog.canaan) :
    ∃ obeyed : Catalog.Entry → Prop, wordTo Catalog.abraham ∧ intended Catalog.canaan ∧ ¬ obeyed Catalog.canaan := by
  exact ⟨fun _ => False,memory,purpose inheritance,id⟩

/-! Psa.105.1 Psa.105.2 Psa.105.3 Psa.105.4 Psa.105.5 Psa.105.6 Psa.105.7 | egypt red-sea | Does the request to share in the people’s joy put all blame on the fathers?
Praise of goodness and blessing for constant justice lead to a request for participation in salvation. The confession includes the speakers along with their fathers. The failure to remember wonders in Egypt by the Red Sea is the first ancestral example. -/
theorem confession (failedAt : Catalog.Entry → Catalog.Entry → Prop)
    (fathers speakers : Prop)
    (opening : fathers ∧ speakers)
    (first : failedAt Catalog.egypt Catalog.«red-sea») :
    failedAt Catalog.egypt Catalog.«red-sea» ∧ ¬ (fathers ∧ ¬ speakers) := by
  grind

/-! Psa.105.7 Psa.105.8 Psa.105.9 Psa.105.10 Psa.105.11 Psa.105.12 Psa.105.13 | red-sea | Does belief after the crossing guarantee lasting memory?
The sea is rebuked and dries. The people pass while the water covers the pursuing force. Song and belief follow, then rapid forgetting. The point of the sequence is lost if belief on the shore is treated as perpetual recollection. -/
theorem redSea (cross : Catalog.Entry → Nat)
    (believes remembers : Nat → Prop)
    (song later : Nat)
    (shore : cross Catalog.«red-sea» < song)
    (trust : believes song)
    (delay : song < later)
    (loss : ¬ remembers later) :
    ∃ t, cross Catalog.«red-sea» < t ∧ believes t ∧ ¬ (∀ u, t < u → remembers u) := by
  exact ⟨_,shore,trust,fun h => loss (h _ delay)⟩

/-! Psa.105.13 Psa.105.14 Psa.105.15 Psa.105.16 Psa.105.17 Psa.105.18 | moses aaron dathan abiram | Which names identify the objects of jealousy and which the loss in the camp?
After craving and testing in a waterless place, the people provoke Moses and Aaron. The earth then swallows Dathan and covers the company of Abiron. The two pairs have disjoint names and the last clause concerns a company as well as its leader. -/
theorem camp (provoked swallowed companyCovered : Talmud.Person → Prop)
    (leaders : provoked Catalog.moses ∧ provoked Catalog.aaron)
    (earth : swallowed Catalog.dathan ∧ companyCovered Catalog.abiram) :
    ∃ a b c d, (provoked a ∧ provoked b) ∧ (swallowed c ∧ companyCovered d) ∧ [a,b,c,d].Nodup := by
  exact ⟨_,_,_,_,leaders,earth,by decide⟩

/-! Psa.105.19 Psa.105.20 Psa.105.21 Psa.105.22 Psa.105.23 | sinai egypt red-sea ham moses | What was forgotten when the calf was made at Horeb?
The worshippers exchange glory for the form of a calf. The song recalls great deeds in Egypt, called the land of Cham, and at the Red Sea. Moses stands in the breach. The three geographical headings distinguish the site of the calf from both scenes of deliverance. -/
theorem breach (calf wonders : Catalog.Entry → Prop)
    (landOf : Catalog.Entry → Talmud.Person → Prop)
    (intervenes : Talmud.Person → Prop)
    (image : calf Catalog.sinai)
    (memory : wonders Catalog.egypt ∧ wonders Catalog.«red-sea»)
    (nameOf : landOf Catalog.egypt Catalog.ham)
    (breach : intervenes Catalog.moses) :
    intervenes Catalog.moses ∧ ∃ a b c, calf a ∧ (wonders b ∧ wonders c) ∧ landOf b Catalog.ham ∧ [a,b,c].Nodup := by
  exact ⟨breach,_,_,_,image,memory,nameOf,by decide⟩

/-! Psa.105.23 Psa.105.24 Psa.105.25 Psa.105.26 Psa.105.27 | moses | Does intervention against destruction imply that no later penalty is possible?
Moses averts destruction. Contempt for the desirable land and murmuring follow, then a threat of overthrow and dispersal. The later penalty concerns a further episode. Rescue on one occasion gives no universal immunity. -/
theorem scattering (intervenes : Talmud.Person → Nat → Prop)
    (penalty : Nat → Prop)
    (early late : Nat)
    (breach : intervenes Catalog.moses early)
    (order : early < late)
    (warning : penalty late) :
    ¬ (∀ t, intervenes Catalog.moses t → ∀ u, t < u → ¬ penalty u) := by
  exact fun h => h _ breach _ order warning

/-! Psa.105.28 Psa.105.29 Psa.105.30 Psa.105.31 Psa.105.32 Psa.105.33 | phinehas meribah moses | How do the named figures relate to the two successive provocations?
Initiation to Beelphegor precedes a slaughter halted when Phinees stands up. At the waters of contradiction the people provoke again and Moses suffers. The intervention credited across generations precedes the distinct trial at Meribah. -/
theorem twoResponses (stands suffers : Talmud.Person → Nat)
    (atWater : Catalog.Entry → Nat)
    (slaughterEnds : Nat)
    (peace : stands Catalog.phinehas ≤ slaughterEnds)
    (again : slaughterEnds < atWater Catalog.meribah)
    (trial : suffers Catalog.moses = atWater Catalog.meribah) :
    stands Catalog.phinehas < suffers Catalog.moses ∧ Catalog.phinehas ≠ Catalog.moses := by
  exact ⟨by omega,by decide⟩

/-! Psa.105.34 Psa.105.35 Psa.105.36 Psa.105.37 Psa.105.38 Psa.105.39 Psa.105.40 Psa.105.41 Psa.105.42 | canaan | What geographical consequence is attached to the blood of children?
Mixture and imitation lead to idol service and the sacrifice of sons and daughters. Bloodshed pollutes the land where the idols are named, Chanaan. Subjection to other nations follows the anger of the Lord. The account traces harm beyond the individual victims. -/
theorem polluted (bloodshed polluted : Catalog.Entry → Prop)
    (victims : bloodshed Catalog.canaan)
    (effect : ∀ p, bloodshed p → polluted p) : ∃ land, bloodshed land ∧ polluted land := by
  exact ⟨_,victims,effect _ victims⟩

/-! Psa.105.41 Psa.105.42 Psa.105.43 Psa.105.44 Psa.105.45 Psa.105.46 Psa.105.47 Psa.105.48 | israel | Why can a people delivered many times still ask to be gathered?
Renewed rebellion follows repeated rescues. The covenant is remembered and captors show mercy. Scattering nevertheless motivates a request to gather the people, ending in blessing of the God of Israel. Mercy in captivity and completed return are different conditions. -/
theorem gathering (mercyInExile asksToGather : Talmud.Person → Prop)
    (rescues : Talmud.Person → Nat)
    (past : 1 < rescues Catalog.israel)
    (captors : mercyInExile Catalog.israel)
    (prayer : asksToGather Catalog.israel) :
    ∃ p, 1 < rescues p ∧ mercyInExile p ∧ asksToGather p := by
  exact ⟨_,past,captors,prayer⟩

/-! Psa.106.1 Psa.106.2 Psa.106.3 Psa.106.4 Psa.106.5 Psa.106.6 Psa.106.7 Psa.106.8 Psa.106.9 |  | What resolves the two kinds of want on the waterless road?
The redeemed come from several directions, including the sea. The wanderers lack a city and suffer hunger and thirst. After their cry they are led to habitation and receive food. A route alone would not satisfy the hunger addressed in the refrain. -/
theorem way (city filled complete : Prop)
    (needs : complete ↔ city ∧ filled) : city → (complete ↔ filled) := by
  grind

/-! Psa.106.9 Psa.106.10 Psa.106.11 Psa.106.12 Psa.106.13 Psa.106.14 Psa.106.15 Psa.106.16 |  | Which obstacle is removed in the second scene of distress?
The first company is hungry. The next sits in darkness under iron bonds, with no helper. The response to its cry breaks gates and bars. Having food does not supply the missing exit if the gate remains barred. -/
theorem bars (fed barred canLeave : Prop)
    (barrier : barred → ¬ canLeave) : fed ∧ barred → ¬ (fed → canLeave) := by
  grind

/-! Psa.106.10 Psa.106.11 Psa.106.12 Psa.106.13 Psa.106.14 Psa.106.15 Psa.106.16 Psa.106.17 Psa.106.18 Psa.106.19 Psa.106.20 Psa.106.21 Psa.106.22 |  | Why does a second reference to gates lead to healing instead of broken metal?
The prisoners are released from iron bars. In the next scene people who loathe food are near death’s gates. The word heals them and praise follows. Shared gate imagery therefore occurs in two distinct rescue sequences. -/
theorem twoGates (breaks heals praises : Nat → Prop)
    (prison sick : Nat)
    (order : prison < sick)
    (first : breaks prison)
    (second : heals sick ∧ praises sick) : ∃ a b, a ≠ b ∧ breaks a ∧ heals b ∧ praises b := by
  exact ⟨_,_,Nat.ne_of_lt order,first,second⟩

/-! Psa.106.23 Psa.106.24 Psa.106.25 Psa.106.26 Psa.106.27 Psa.106.28 Psa.106.29 Psa.106.30 |  | In what order do the merchants lose their skill, cry out and reach the harbour?
Those trading on great waters see a windstorm lift the waves. They reel, their skill fails and they cry out. The waves are stilled before the desired haven is reached. Calm at sea and arrival in port mark successive moments in the account. -/
theorem harbour (sails gale reels cry calm harbour : Nat)
    (outward : sails < gale ∧ gale ≤ reels)
    (distress : reels < cry)
    (answer : cry < calm ∧ calm < harbour) :
    sails < cry ∧ reels < calm ∧ cry < harbour ∧ calm ≠ harbour := by
  omega

/-! Psa.106.6 Psa.106.7 Psa.106.8 Psa.106.13 Psa.106.14 Psa.106.15 Psa.106.19 Psa.106.20 Psa.106.21 Psa.106.28 Psa.106.29 Psa.106.30 Psa.106.31 Psa.106.32 |  | Is the distance from every cry to the call for thanksgiving the same?
The wanderers, prisoners and sick cry in verses 6, 13 and 19. Their refrains follow two verses later. The merchants cry in verse 28, but the song includes both calming and arrival before the refrain in verse 31. Their interval is longer by one. -/
theorem fourCries : ([8-6,15-13,21-19,31-28] : List Nat) = [2,2,2,3] ∧ 31-28 > 21-19 := by
  decide

/-! Psa.106.33 Psa.106.34 Psa.106.35 Psa.106.36 Psa.106.37 Psa.106.38 |  | Which change in the land makes new cultivation possible?
Rivers may turn into desert, and desert into pools and springs. In the second picture the hungry settle, build a city, sow fields and plant vines. Cultivation follows the change toward water and the arrival of the settlers. -/
theorem springs (springs settle sow fruit : Nat)
    (change : springs < settle)
    (work : settle ≤ sow ∧ sow < fruit) : springs < sow ∧ settle < fruit := by
  omega

/-! Psa.106.36 Psa.106.37 Psa.106.38 Psa.106.39 Psa.106.40 Psa.106.41 Psa.106.42 Psa.106.43 |  | Does a season of multiplication rule out later decline?
Those blessed with growth later become few. Princes wander and poor households are raised like flocks. The wise are invited to understand the mercies through these changes. Increase and decrease can both occur in the same three-stage history. -/
theorem reversals (first peak later : Nat)
    (growth : first < peak)
    (decline : later < peak) : max first later < peak ∧ ¬ (first ≤ peak ∧ peak ≤ later) := by
  omega

end Bible.PsalmsWorks
