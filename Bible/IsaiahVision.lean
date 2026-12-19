import Bible.Catalog

namespace Bible.IsaiahVision

/-! Isa.1.1 Isa.2.1 | isaiah amoz judah jerusalem uzziah jotham ahaz hezekiah | What persists when the second heading omits the four kings?
Both titles give the prophet, patronymic and two subjects. Only the opening verse puts the vision in the days of Ozias, Joathan, Achaz and Ezechias. Projecting the longer record to its first four fields preserves this identification without assigning a king to the second utterance. -/
theorem twoTitles :
    let short := (Catalog.isaiah, Catalog.amoz, Catalog.judah, Catalog.jerusalem)
  let long := (short, [Catalog.uzziah, Catalog.jotham, Catalog.ahaz, Catalog.hezekiah])
  long.1 = (Catalog.isaiah, Catalog.amoz, Catalog.judah, Catalog.jerusalem) ∧ long.2.length = 4 := by
  exact ⟨rfl,rfl⟩

/-! Isa.1.2 Isa.1.3 Isa.1.4 | israel | What inference about upbringing fails before the ox and the ass are mentioned?
The address to heaven and earth recalls the upbringing of children who disregard their benefactor. Israel’s failure to recognize the one who raised the people rebuts the inference from being reared to recognizing the master. The animals make the failure striking. -/
theorem crib (reared knows : Talmud.Person → Prop)
    (children : reared Catalog.israel)
    (rebuke : ¬ knows Catalog.israel) : ¬ (∀ house, reared house → knows house) := by
  grind

/-! Isa.1.5 Isa.1.6 Isa.1.7 Isa.1.8 | jerusalem | What would one sound part do to the diagnosis from head to foot?
The undressed wounds are followed by the desolation of the country. Sion stands like a solitary shelter in a vineyard. Being left standing gives no exception to the diagnosis if the shelter too is wounded. -/
theorem wounds (inBody sound remains : Catalog.Entry → Prop)
    (whole : ∀ x, inBody x → ¬ sound x)
    (city : inBody Catalog.jerusalem ∧ remains Catalog.jerusalem) :
    ∃ x, remains x ∧ ¬ sound x := by
  grind

/-! Isa.1.7 Isa.1.8 Isa.1.9 Isa.1.10 | jerusalem sodom gomorrah | Do the names in the summons imply that Sion has suffered the full fate of both cities?
The survivor compares Sion’s fate without a remnant to Sodom and Gomorrha. Those names are then used in direct address. The conditional and the address can hold with a remnant surviving and the comparison unfulfilled. -/
theorem remnant (addressedAs sharesFate : Catalog.Entry → Catalog.Entry → Prop)
    (call : addressedAs Catalog.jerusalem Catalog.sodom ∧ addressedAs Catalog.jerusalem Catalog.gomorrah)
    (remnant : Prop)
    (warning : ¬ remnant → sharesFate Catalog.jerusalem Catalog.sodom ∧ sharesFate Catalog.jerusalem Catalog.gomorrah)
    (different : ¬ sharesFate Catalog.jerusalem Catalog.sodom) :
    remnant ∧ addressedAs Catalog.jerusalem Catalog.gomorrah ∧ ¬ (∀ c d, addressedAs c d → sharesFate c d) := by
  grind

/-! Isa.1.10 Isa.1.11 Isa.1.12 Isa.1.13 Isa.1.14 Isa.1.15 | sodom gomorrah | Can repeating the prayer overcome the objection to the hands raised in prayer?
The indictment of the rulers of Sodom and people of Gomorrha moves from offerings and crowded courts to the hands of those praying. On the stated ground for refusing to hear, no increase in the count of prayers can ensure an answer. -/
theorem assembly (summoned : Catalog.Entry → Prop)
    (blood : Prop)
    (heard : Nat → Prop)
    (call : summoned Catalog.sodom ∧ summoned Catalog.gomorrah)
    (refusal : ∀ n, blood → ¬ heard n) :
    blood → summoned Catalog.sodom ∧ summoned Catalog.gomorrah ∧ ¬ ∃ n, heard n := by
  grind

/-! Isa.1.16 Isa.1.17 Isa.1.18 Isa.1.23 |  | What tests the command to learn to do well in the later charge against the princes?
Washing and the promise about scarlet sins frame a demand to help the oppressed. A rule requiring both justice for the orphan and a defence for the widow fails if either party is excluded. The later charge supplies both exclusions. -/
theorem widow (learned orphan widow : Prop)
    (work : learned → orphan ∧ widow) : ¬ learned ∨ ¬ (¬ orphan ∨ ¬ widow) := by
  grind

/-! Isa.1.19 Isa.1.20 |  | Is refusal without provocation classified by the two stated conditions?
Willing obedience leads to eating the produce. Refusal coupled with provocation brings the sword. The two implications alone leave open a case of unwillingness without provocation and with neither consequence. -/
theorem branches :
    ∃ willing hears provokes eats sword : Prop, ((willing ∧ hears) → eats) ∧ ((¬ willing ∧ provokes) → sword) ∧ ¬ willing ∧ ¬ provokes ∧ ¬ eats ∧ ¬ sword := by
  exact ⟨False,False,False,False,False,And.left,And.right,id,id,id,id⟩

/-! Isa.1.21 Isa.1.22 Isa.1.23 Isa.1.24 Isa.1.25 |  | Which change in the wine can go unnoticed if one checks only volume?
The city’s former justice gives way to murder and bribery. Water in wine and dross in silver are the paired images. In an equal-volume substitution any positive amount of water entails a loss of wine even when the vessel stays full. -/
theorem dilution (before wine water : Nat)
    (mix : wine + water = before)
    (added : 0 < water) : wine < before ∧ before - wine = water := by
  omega

/-! Isa.1.24 Isa.1.25 Isa.1.26 Isa.1.27 Isa.1.28 | israel jerusalem | When does the name faithful city return to Sion?
The mighty one of Israel speaks of removing dross and restoring judges. The renewed designation follows the restoration. Redemption in judgment can coincide with the destruction of those who forsake the Lord. -/
theorem faithful (purge : Talmud.Person → Nat)
    (judges faithful : Catalog.Entry → Nat)
    (clean : purge Catalog.israel ≤ judges Catalog.jerusalem)
    (afterward : judges Catalog.jerusalem < faithful Catalog.jerusalem) :
    purge Catalog.israel < faithful Catalog.jerusalem ∧ ¬ faithful Catalog.jerusalem ≤ judges Catalog.jerusalem := by
  omega

/-! Isa.1.28 Isa.1.29 Isa.1.30 Isa.1.31 |  | Can an achievement save its maker in the last fire image?
The chosen gardens become waterless. Strength is compared to tow and the work to a spark. If both burn together and neither is rescued, the work cannot be the means of keeping the strength intact. -/
theorem spark (strength work saves : Prop)
    (burn : strength ∧ work)
    (rescue : saves → ¬ strength) : work ∧ ¬ saves := by
  grind

/-! Isa.2.2 Isa.2.3 Isa.2.4 Isa.2.5 | gentile jerusalem israel | Which two movements meet in the vision of the mountain?
Peoples go up to the house of the God of Jacob to learn. Instruction goes out from Jerusalem. Judgment among nations and the change of weapons follow. Learners and teaching cross the same two endpoints in opposite directions. -/
theorem directions (learnsAt teachesTo : Catalog.Entry → Catalog.Entry → Prop)
    (houseOf : Catalog.Entry → Talmud.Person → Prop)
    (ascent : learnsAt Catalog.gentile Catalog.jerusalem)
    (word : teachesTo Catalog.jerusalem Catalog.gentile)
    (house : houseOf Catalog.jerusalem Catalog.israel) :
    ∃ place, learnsAt Catalog.gentile place ∧ teachesTo place Catalog.gentile ∧ houseOf place Catalog.israel ∧ place ≠ Catalog.gentile := by
  exact ⟨_,ascent,word,house,by decide⟩

/-! Isa.2.5 Isa.2.6 Isa.2.7 Isa.2.8 Isa.2.9 | israel philistia | Does the inventory of the land establish that the house of Jacob follows the invitation?
The invitation to walk in the light is followed by an account of practices like those of the Philistines. Treasure and chariots fill the land alongside handmade idols. Their abundance cannot certify undivided worship. -/
theorem plenty (imitates : Talmud.Person → Catalog.Entry → Prop)
    (wealth horses idols faithful : Talmud.Person → Prop)
    (report : imitates Catalog.israel Catalog.philistia ∧ wealth Catalog.israel ∧ horses Catalog.israel ∧ idols Catalog.israel)
    (exclusive : ∀ h, faithful h → ¬ idols h) :
    imitates Catalog.israel Catalog.philistia ∧ ¬ (∀ h, wealth h → horses h → faithful h) := by
  grind

/-! Isa.2.10 Isa.2.11 Isa.2.12 Isa.2.13 Isa.2.14 Isa.2.15 Isa.2.16 Isa.2.17 | lebanon bashan tarshish | Which part of the inventory prevents a reading restricted to tall trees and hills?
From cedars of Libanus and oaks of Basan the list proceeds to walls, towers and ships of Tharsis. The inclusion of the ships gives a counterexample to a restriction of the reckoning to natural growth and terrain. -/
theorem height (trees ships covered natural : Catalog.Entry → Prop)
    (woods : trees Catalog.lebanon ∧ trees Catalog.bashan)
    (fleet : ships Catalog.tarshish)
    (list : ∀ x, trees x ∨ ships x → covered x)
    (built : ∀ x, ships x → ¬ natural x) :
    covered Catalog.lebanon ∧ covered Catalog.bashan ∧ ¬ (∀ x, covered x → natural x) := by
  grind

/-! Isa.2.18 Isa.2.19 Isa.2.20 Isa.2.21 Isa.2.22 |  | What happens to the silver and gold when their owner seeks a hiding place?
The account of idols being discarded lies between two descriptions of refuge in rock. If this owner both made and abandoned an idol before hiding in the cleft, his example defeats the supposition that makers always carry their idols to safety. -/
theorem clefts (makes discards keeps : Nat → Prop)
    (act : ∃ x, makes x ∧ discards x)
    (leaves : ∀ x, discards x → ¬ keeps x) : ¬ (∀ x, makes x → keeps x) := by
  grind

/-! Isa.3.1 Isa.3.2 Isa.3.3 Isa.3.4 Isa.3.5 | jerusalem judah | Would replacing the captain restore all the supports removed from Juda and Jerusalem?
Bread and water open the list that includes judge, captain, counsellor and craftsman. Children are placed in authority as neighbours turn against one another. Even with a captain, a city lacking water fails the joint test for support. -/
theorem supports (inTerritory : Catalog.Entry → Talmud.Person → Prop)
    (supplied captain water : Catalog.Entry → Prop)
    (city : inTerritory Catalog.jerusalem Catalog.judah)
    (loss : ¬ water Catalog.jerusalem)
    (needs : ∀ c, supplied c → water c) :
    captain Catalog.jerusalem → ∃ c, inTerritory c Catalog.judah ∧ captain c ∧ ¬ supplied c := by
  grind

/-! Isa.3.6 Isa.3.7 Isa.3.8 Isa.3.9 | jerusalem judah sodom | What defeats the proposal to choose the brother with a garment?
The candidate denies having bread or clothing in his house and refuses to be a healer. In the collapse of Juda and Jerusalem, whose sin is declared like Sodom’s, the appearance of a garment cannot supply bread to a household. -/
theorem garment (falls : Catalog.Entry → Talmud.Person → Prop)
    (likeCity : Catalog.Entry → Catalog.Entry → Prop)
    (bread heals accepted : Prop)
    (fall : falls Catalog.jerusalem Catalog.judah)
    (publicSin : likeCity Catalog.jerusalem Catalog.sodom)
    (terms : accepted → heals ∧ bread)
    (answer : ¬ bread) :
    falls Catalog.jerusalem Catalog.judah ∧ likeCity Catalog.jerusalem Catalog.sodom ∧ ¬ accepted := by
  grind

/-! Isa.3.10 Isa.3.11 Isa.3.12 Isa.3.13 Isa.3.14 Isa.3.15 |  | How does the rule about the fruit of one’s hands reach the rulers themselves?
The just and wicked receive the fruit of their actions. The court then charges elders and princes with keeping the spoil of the poor. Office cannot exempt a ruler if this offence places its perpetrator under the same rule. -/
theorem elders (elder spoil guilty judged : Nat → Prop)
    (charge : ∀ p, spoil p → guilty p)
    (court : ∀ p, guilty p → judged p) : ∀ p, elder p ∧ spoil p → judged p := by
  exact fun p h => court p (charge p h.2)

/-! Isa.3.16 Isa.3.17 Isa.3.18 Isa.3.19 Isa.3.20 Isa.3.21 Isa.3.22 Isa.3.23 Isa.3.24 | jerusalem | What does the reversal add to the loss of ornaments?
The list for the daughters of Sion ranges from shoes and chains to rings and veils. Verse 24 replaces a sweet smell and a girdle with stench and a cord. Losing an ornament does not by itself entail receiving a replacement. -/
theorem ornaments (loses receives : Catalog.Entry → Nat → Prop)
    (girdle cord : Nat)
    (account : loses Catalog.jerusalem girdle ∧ receives Catalog.jerusalem cord) :
    ¬ (∀ c i, loses c i → ∀ j, ¬ receives c j) := by
  grind

/-! Isa.3.25 Isa.3.26 Isa.4.1 |  | Which loss precedes the appeal of seven women to one man?
The fall of the men in battle and the lament of the gates precede the request to bear one name. The women offer to supply their own food and clothing. Equal provision by the man is not a condition in that offer. -/
theorem bereavement (battle mourning plea : Nat)
    (order : battle ≤ mourning ∧ mourning < plea) : battle < plea ∧ ¬ plea ≤ mourning := by
  omega

/-! Isa.4.2 Isa.4.3 Isa.4.4 | israel jerusalem | Who shares the joy of the harvest and the name holy?
The joy concerns those who escape of Israel. The saying about holiness concerns those left and recorded in Jerusalem when the city is washed. The two promises meet in someone satisfying both descriptions. -/
theorem written (escapes : Nat → Talmud.Person → Prop)
    (recorded : Nat → Catalog.Entry → Prop)
    (washed : Catalog.Entry → Prop)
    (joy holy : Nat → Prop)
    (fruit : ∀ p, escapes p Catalog.israel → joy p)
    (name : washed Catalog.jerusalem → ∀ p, recorded p Catalog.jerusalem → holy p) :
    washed Catalog.jerusalem → ∀ p, escapes p Catalog.israel ∧ recorded p Catalog.jerusalem → joy p ∧ holy p := by
  exact fun w p h => ⟨fruit p h.1,name w p h.2⟩

/-! Isa.4.5 Isa.4.6 | jerusalem | Does the shelter on Sion answer only the heat of the day?
Cloud by day and brightness at night introduce a canopy with more than one use. A reading restricted to shade cannot account for the refuge from both whirlwind and rain. -/
theorem shelter (shade windRefuge rainRefuge : Catalog.Entry → Prop)
    (tent : shade Catalog.jerusalem ∧ windRefuge Catalog.jerusalem ∧ rainRefuge Catalog.jerusalem) :
    ¬ (∀ c, shade c → ¬ (windRefuge c ∨ rainRefuge c)) := by
  grind

/-! Isa.5.1 Isa.5.2 Isa.5.3 Isa.5.4 | jerusalem judah | What does the question put to Jerusalem and Juda ask the hearers to compare?
The song enumerates preparation, planting and construction before comparing the grapes sought with the wild grapes yielded. With care complete and fruit of the wrong kind, a rule guaranteeing the expected fruit from care alone has a counterexample. -/
theorem vineyard (judges : Catalog.Entry → Talmud.Person → Prop)
    (fenced planted equipped good wild : Prop)
    (court : judges Catalog.jerusalem Catalog.judah)
    (care : fenced ∧ planted ∧ equipped)
    (yielded : wild)
    (contrast : wild → ¬ good) :
    judges Catalog.jerusalem Catalog.judah ∧ ¬ (fenced ∧ planted ∧ equipped → good) := by
  grind

/-! Isa.5.4 Isa.5.5 Isa.5.6 Isa.5.7 | israel judah | How is the outcome in the vineyard applied to the expected judgment?
The vineyard is identified with the house of Israel and its choice plant with Juda. After the order against pruning and rain the speaker supplies the comparison. The cry heard in place of justice is the human counterpart of the unexpected grapes. -/
theorem application (vine plant : Talmud.Person → Prop)
    (expected received : Bool → Prop)
    (house : vine Catalog.israel ∧ plant Catalog.judah)
    (fruit : expected false ∧ ¬ received false)
    (justice : expected true ∧ ¬ received true) :
    vine Catalog.israel ∧ plant Catalog.judah ∧ ∀ image, expected image ∧ ¬ received image := by
  exact ⟨house.1,house.2,fun b => by cases b <;> assumption⟩

/-! Isa.5.8 Isa.5.9 Isa.5.10 |  | What fraction of the seed comes back in the warning against joining fields?
Desolate houses and poor yields follow the accumulation of land. The vineyard comparison uses acres and a measure of produce. The seed comparison uses bushels on both sides, so the shortfall and the tenfold ratio can be computed directly. -/
theorem yield (fields : Nat)
    (many : 0 < fields) :
    30 * fields - 3 * fields = 27 * fields ∧ 3 * fields * 10 = 30 * fields ∧ 3 * fields < 30 * fields := by
  omega

/-! Isa.5.11 Isa.5.12 Isa.5.13 Isa.5.14 |  | Does attention to the instruments at the feast count as attention to the works of the Lord?
The morning pursuit of drink continues into a feast with music. The rebuke concerns failure to consider the works of the Lord. The move to captivity and thirst turns on lack of knowledge despite all the things attended to at the table. -/
theorem banquet (music wine considers knows captive : Prop)
    (table : music ∧ wine)
    (blind : ¬ considers)
    (test : knows → considers)
    (sentence : ¬ knows → captive) : captive ∧ ¬ (music ∧ wine → knows) := by
  grind

/-! Isa.5.14 Isa.5.15 Isa.5.16 Isa.5.17 |  | Who is excluded from the humiliation of the lofty?
The descent of the mighty is followed by exaltation in judgment and the feeding of lambs in the deserted places. Taking humiliation to cover every subject of the passage would include the very one described as exalted. -/
theorem exaltation (low high : Nat → Prop)
    (judge : Nat)
    (exalted : high judge)
    (opposite : ∀ p, high p → ¬ low p) : ¬ ∀ p, low p := by
  grind

/-! Isa.5.18 Isa.5.19 Isa.5.20 Isa.5.21 | israel | Can a second reversal repair the labels applied to good and evil?
Those drawing sin challenge the Holy One of Israel to hasten. The next woe pairs swapped judgments about good and evil, light and darkness, bitter and sweet. Swapping both labels twice restores each one. No single swap leaves either label in place. -/
theorem reversal (challengedHolyOneOf : Talmud.Person → Prop)
    (call : challengedHolyOneOf Catalog.israel) :
    challengedHolyOneOf Catalog.israel ∧ ∀ x : Bool, (!(!x)) = x ∧ (!x) ≠ x := by
  exact ⟨call,fun x => by cases x <;> decide⟩

/-! Isa.5.22 Isa.5.23 Isa.5.24 Isa.5.25 | israel | Which two decisions make the exchange for a gift unjust?
The boast about strength at drinking precedes acquittal of the wicked and denial of justice to the just. Those rejecting the word of the Holy One of Israel face fire and an outstretched hand. Correcting only the first decision leaves the second grievance. -/
theorem acquittal (clearsWicked deniesJust fair : Prop)
    (rejectsWord : Talmud.Person → Prop)
    (test : fair → ¬ clearsWicked ∧ ¬ deniesJust)
    (wrong : deniesJust)
    (rejection : rejectsWord Catalog.israel) : rejectsWord Catalog.israel ∧ ¬ fair := by
  grind

/-! Isa.5.26 Isa.5.27 Isa.5.28 Isa.5.29 Isa.5.30 |  | Does the approaching host require an actual voyage?
The signal summons the distant force. Hooves, chariots and bows precede a lion’s roar and a noise like that of the sea. One can preserve the comparisons and a land advance while leaving sea travel out of the route. -/
theorem roar :
    ∃ summoned overland likeLion likeSea sailed : Prop, summoned ∧ overland ∧ likeLion ∧ likeSea ∧ ¬ sailed := by
  exact ⟨True,True,True,True,False,trivial,trivial,trivial,trivial,id⟩

/-! Isa.6.1 Isa.6.2 Isa.6.3 Isa.6.4 | uzziah | How much of each seraph’s equipment is assigned to flight?
The vision is dated to the year of Ozias’s death. As voices answer one another and the house fills with smoke, each seraph has one pair of wings for the face, one for the feet and one for flight. Four wings per figure have a covering role. -/
theorem wings (died : Talmud.Person → Nat)
    (year face feet flying : Nat)
    (date : year = died Catalog.uzziah)
    (uses : face = 2 ∧ feet = 2 ∧ face + feet + flying = 6) :
    died Catalog.uzziah = year ∧ flying * 3 = 6 ∧ face + feet = 2 * flying := by
  omega

/-! Isa.6.5 Isa.6.6 Isa.6.7 Isa.6.8 |  | Where does the cleansing of the lips fall in relation to the offer to go?
The speaker first laments unclean lips. The coal touches his mouth, the announcement of cleansing follows, and he answers the call to go. The response therefore cannot be the prior condition for that touch in this sequence. -/
theorem lips (lament touch assurance call answer : Nat)
    (coal : lament < touch ∧ touch ≤ assurance)
    (voice : assurance < call ∧ call ≤ answer) :
    lament < assurance ∧ touch < answer ∧ ¬ answer ≤ touch := by
  omega

/-! Isa.6.9 Isa.6.10 |  | What link would make the commission about hearing impossible to carry out?
The words distinguish hearing from understanding and seeing from knowing. Making either sensory act sufficient for its corresponding insight would rule out the conjunction in the commission. -/
theorem hearing (hears sees understands knows : Prop)
    (commission : hears ∧ ¬ understands ∧ sees ∧ ¬ knows) :
    ¬ ((hears → understands) ∨ (sees → knows)) := by
  grind

/-! Isa.6.11 Isa.6.12 Isa.6.13 |  | Does the desolation in the answer to “How long” entail that no seed stands?
The answer speaks of emptied cities, distance from the land and a remaining portion. If the standing part of the tree is called holy seed, denying every such seed would also deny the standing part. -/
theorem seed (stands seed : Nat → Prop)
    (tree : ∀ x, stands x → seed x) : ¬ (∃ x, seed x) → ¬ ∃ x, stands x := by
  grind

/-! Isa.7.1 | ahaz jotham uzziah judah rezin syria pekah israel remaliah jerusalem | Which two rulers fail to take Jerusalem in the days of Achaz?
The genealogy of the king of Juda goes through Joathan to Ozias. Rasin of Syria and Phacee son of Romelia, king of Israel, attack together. The failure belongs to the joint expedition. It gives no general rule about either ruler’s other campaigns. -/
theorem attack (son rulesHouse : Talmud.Person → Talmud.Person → Prop)
    (rulesLand : Talmud.Person → Catalog.Entry → Prop)
    (attacks prevails : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (line : son Catalog.ahaz Catalog.jotham ∧ son Catalog.jotham Catalog.uzziah ∧ rulesHouse Catalog.ahaz Catalog.judah)
    (pair : rulesLand Catalog.rezin Catalog.syria ∧ rulesHouse Catalog.pekah Catalog.israel ∧ son Catalog.pekah Catalog.remaliah)
    (act : attacks Catalog.rezin Catalog.pekah Catalog.jerusalem ∧ ¬ prevails Catalog.rezin Catalog.pekah Catalog.jerusalem) :
    ∃ king a b, son king Catalog.jotham ∧ son Catalog.jotham Catalog.uzziah ∧ rulesHouse king Catalog.judah ∧ rulesLand a Catalog.syria ∧ rulesHouse b Catalog.israel ∧ son b Catalog.remaliah ∧ attacks a b Catalog.jerusalem ∧ ¬ prevails a b Catalog.jerusalem := by
  exact ⟨_,_,_,line.1,line.2.1,line.2.2,pair.1,pair.2.1,pair.2.2,act⟩

/-! Isa.7.2 Isa.7.3 Isa.7.4 | david syria ephraim isaiah ahaz upper-pool shear-jashub washer-s-field | Who accompanies the prophet to the conduit after the alarm reaches David’s house?
The report of Syria resting on Ephraim alarms the royal house. The meeting order sends Isaias and Jasub to Achaz at the upper pool by the fuller’s field. Keeping the two travellers distinct from their addressee fixes the roles at the same site. -/
theorem conduit (hears : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (sent : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (byRoad : Catalog.Entry → Catalog.Entry → Prop)
    (alarm : hears Catalog.david Catalog.syria Catalog.ephraim)
    (party : sent Catalog.isaiah Catalog.ahaz Catalog.«upper-pool» ∧ sent Catalog.«shear-jashub» Catalog.ahaz Catalog.«upper-pool»)
    (way : byRoad Catalog.«upper-pool» Catalog.«washer-s-field») :
    hears Catalog.david Catalog.syria Catalog.ephraim ∧ ∃ a b, a ≠ b ∧ sent a Catalog.ahaz Catalog.«upper-pool» ∧ sent b Catalog.ahaz Catalog.«upper-pool» ∧ byRoad Catalog.«upper-pool» Catalog.«washer-s-field» := by
  exact ⟨alarm,_,_,by decide,party.1,party.2,way⟩

/-! Isa.7.4 Isa.7.5 Isa.7.6 Isa.7.7 | syria rezin ephraim remaliah tabeal judah | Can the two smoking brands put Tabeel’s son on the throne by taking counsel?
Rasin of Syria and the son of Romelia represent the threat from Syria and Ephraim. Their plan is to install Tabeel’s son in Juda. The answer denies that the plan will stand, so joint agreement gives no sufficient condition for installation. -/
theorem coalition (rulers : Catalog.Entry → Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (planned installed : Talmud.Person → Talmud.Person → Prop)
    (brands : rulers Catalog.syria Catalog.rezin Catalog.ephraim Catalog.remaliah)
    (council : planned Catalog.tabeal Catalog.judah)
    (reply : ¬ installed Catalog.tabeal Catalog.judah) :
    rulers Catalog.syria Catalog.rezin Catalog.ephraim Catalog.remaliah ∧ ¬ (∀ father realm, planned father realm → installed father realm) := by
  grind

/-! Isa.7.8 Isa.7.9 | syria damascus rezin ephraim samaria remaliah | How do the two chains of headship differ in their last term?
Damascus leads to Rasin, Samaria to the son of Romelia. The sixty-five years concern the people of Ephraim. The warning about continuing without belief addresses the hearers. Comparing the two chains requires keeping the name of a ruler distinct from a patronymic. -/
theorem capitals (capital : Catalog.Entry → Catalog.Entry → Prop)
    (seat : Talmud.Person → Catalog.Entry → Prop)
    (king sonOfKingLine : Catalog.Entry → Talmud.Person → Prop)
    (aramean : capital Catalog.syria Catalog.damascus ∧ king Catalog.damascus Catalog.rezin)
    (north : seat Catalog.ephraim Catalog.samaria ∧ sonOfKingLine Catalog.samaria Catalog.remaliah) :
    ∃ a b, a ≠ b ∧ capital Catalog.syria a ∧ king a Catalog.rezin ∧ seat Catalog.ephraim b ∧ sonOfKingLine b Catalog.remaliah := by
  exact ⟨_,_,by decide,aramean.1,aramean.2,north.1,north.2⟩

/-! Isa.7.10 Isa.7.11 Isa.7.12 Isa.7.13 Isa.7.14 Mat.1.21 Mat.1.22 Mat.1.23 | ahaz david jesus | Does refusal to ask prevent a sign being given to David’s house?
Achaz declines to ask. The answer addresses David’s house and announces Emmanuel. The link to Jesus follows Matthew’s use of the passage. It is an explicit cross-reading premise in the model. -/
theorem sign (asks : Talmud.Person → Prop)
    (givenTo : Talmud.Person → Talmud.Person → Prop)
    (kingOf : Talmud.Person → Talmud.Person → Prop)
    (refusal : ¬ asks Catalog.ahaz)
    (line : kingOf Catalog.ahaz Catalog.david)
    (reading : givenTo Catalog.jesus Catalog.david) :
    ¬ (∀ k h s, kingOf k h → givenTo s h → asks k) := by
  grind

/-! Isa.7.14 Isa.7.15 Isa.7.16 | jesus | What does the child’s discernment bound in time?
Butter and honey accompany the description of the child. The absence of the two kings is placed before discernment of evil and good. Following Matthew’s identification of Emmanuel, the bound still supplies no precise age in years. -/
theorem before (discerns : Talmud.Person → Nat)
    (gone : Nat)
    (advance : gone < discerns Catalog.jesus) :
    gone + 1 ≤ discerns Catalog.jesus ∧ gone ≠ discerns Catalog.jesus := by
  omega

/-! Isa.7.17 Isa.7.18 Isa.7.19 Isa.7.20 | ephraim judah assyria egypt euphrates | Can the later danger be assigned wholly to Egypt because the fly comes from there?
The separation of Ephraim from Juda supplies the comparison for the threatened days. The fly comes from Egypt and the bee from Assyria. The hired razor is tied to Assyria beyond the river, indexed here as Euphrates. One origin cannot cover both images. -/
theorem razor (division : Talmud.Person → Talmud.Person → Nat)
    (threat : Catalog.Entry → Nat)
    (fly bee : Catalog.Entry → Prop)
    (beyond : Catalog.Entry → Catalog.Entry → Prop)
    (days : division Catalog.ephraim Catalog.judah < threat Catalog.assyria)
    (images : fly Catalog.egypt ∧ bee Catalog.assyria)
    (razor : beyond Catalog.assyria Catalog.euphrates) :
    division Catalog.ephraim Catalog.judah < threat Catalog.assyria ∧ fly Catalog.egypt ∧ ∃ c, bee c ∧ beyond c Catalog.euphrates ∧ c ≠ Catalog.egypt := by
  exact ⟨days,images.1,_,images.2,razor,by decide⟩

/-! Isa.7.21 Isa.7.22 Isa.7.23 Isa.7.24 Isa.7.25 |  | What valuation can be recovered for the vines before the briers spread?
One young cow and two sheep supply the household in the account of milk and honey. Former vineyards become thorny ground or pasture. A thousand pieces of silver for a thousand vines gives a unit price only if the vines are priced alike. -/
theorem pasture (each : Nat)
    (valuation : 1000 * each = 1000) : each = 1 := by
  omega

end Bible.IsaiahVision
