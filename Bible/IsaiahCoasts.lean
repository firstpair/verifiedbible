import Bible.Catalog

namespace Bible.IsaiahCoasts

/-! Isa.16.1 Isa.16.2 Isa.16.3 Isa.16.4 Isa.16.5 | sela jerusalem moab arnon david | What role is asked of Moab even while its own daughters are in flight?
From the plea for a ruler from Petra to Sion the passage turns to refugees at the Arnon, then requests shelter from Moab and describes a throne in David’s tent. A people in flight may still be addressed as a potential protector. -/
theorem refuge (petition : Catalog.Entry → Catalog.Entry → Prop)
    (flees : Catalog.Entry → Catalog.Entry → Prop)
    (askedToHide : Catalog.Entry → Prop)
    (throneOf : Talmud.Person → Prop)
    (lamb : petition Catalog.sela Catalog.jerusalem)
    (crossing : flees Catalog.moab Catalog.arnon)
    (shadow : askedToHide Catalog.moab)
    (seat : throneOf Catalog.david) :
    petition Catalog.sela Catalog.jerusalem ∧ throneOf Catalog.david ∧ ¬ (∀ c r, flees c r → ¬ askedToHide c) := by
  grind

/-! Isa.16.6 Isa.16.7 Isa.16.11 | moab kir | Whose lament joins the cry of Moab over the brick wall?
The charge puts Moab’s pride above its strength. Moab howls, and the speaker’s own inward response follows. A charge about pride and sympathy over the loss at Kir can both belong to the same speaker. -/
theorem pride (pride power : Catalog.Entry → Nat)
    (mourns : Catalog.Entry → Catalog.Entry → Prop)
    (accusation : power Catalog.moab < pride Catalog.moab)
    (harp : mourns Catalog.moab Catalog.kir) :
    ¬ (∀ c place, mourns c place → pride c ≤ power c) := by
  grind

/-! Isa.16.8 Isa.16.9 Isa.16.10 | sibmah jazer heshbon elealeh | What reaches across the sea in the lament for the vineyard?
The suburbs of Hesebon and the vineyard of Sabama are ruined. Its branches reach Jazer and pass over the sea. The lament joins Jazer, Hesebon and Eleale as the winepress falls silent. The long reach describes the vine even when no voyage is asserted. -/
theorem branches (vineTo : Catalog.Entry → Catalog.Entry → Prop)
    (overSea wept : Catalog.Entry → Prop)
    (reach : vineTo Catalog.sibmah Catalog.jazer ∧ overSea Catalog.sibmah)
    (tears : wept Catalog.jazer ∧ wept Catalog.heshbon ∧ wept Catalog.elealeh) :
    ∃ v t, vineTo v t ∧ overSea v ∧ wept t ∧ wept Catalog.heshbon ∧ wept Catalog.elealeh := by
  exact ⟨_,_,reach.1,reach.2,tears⟩

/-! Isa.16.12 Isa.16.13 Isa.16.14 | moab | Which announcement starts the three hired years?
Moab’s appeal on the high places fails. The speaker distinguishes an earlier word from the present one, which assigns the three years. With a strictly earlier announcement, counting three from it gives an earlier end than counting from now. -/
theorem hire (old now : Nat)
    (term : Catalog.Entry → Nat)
    (before : old < now)
    (fixed : term Catalog.moab = now + 3) : old + 3 < term Catalog.moab := by
  omega

/-! Isa.17.1 Isa.17.2 Isa.17.3 Isa.17.4 | damascus aroer-h6177g ephraim syria israel | Does the loss of a kingdom entail the disappearance of every inhabitant?
Damascus loses its kingdom and the cities of Aroer are given to flocks. Aid from Ephraim ceases. The comparison between the Syrian remnant and the fading glory of Israel still has a subject. These losses can occur with a remnant present. -/
theorem ruins (kingdom herds : Catalog.Entry → Prop)
    (aid : Talmud.Person → Prop)
    (compares : Catalog.Entry → Talmud.Person → Prop)
    (loss : ¬ kingdom Catalog.damascus ∧ herds Catalog.«aroer-h6177g» ∧ ¬ aid Catalog.ephraim)
    (remnant : compares Catalog.syria Catalog.israel) :
    herds Catalog.«aroer-h6177g» ∧ ¬ (¬ kingdom Catalog.damascus ∧ ¬ aid Catalog.ephraim → ¬ compares Catalog.syria Catalog.israel) := by
  grind

/-! Isa.17.4 Isa.17.5 Isa.17.6 | rephaim-valley israel | How many olives remain under the two alternatives?
After the gleaning in the valley of Raphaim comes an image of Israel as a shaken tree. Two or three berries on a bough and four or five on the tree are alternatives. Adding the figures would give a number outside either range. -/
theorem berries (image : Catalog.Entry → Talmud.Person → Prop)
    (gleaning : image Catalog.«rephaim-valley» Catalog.israel)
    (n : Nat)
    (counts : (n = 2 ∨ n = 3) ∨ (n = 4 ∨ n = 5)) :
    image Catalog.«rephaim-valley» Catalog.israel ∧ 2 ≤ n ∧ n ≤ 5 ∧ n < 2 + 4 := by
  exact ⟨gleaning,by omega⟩

/-! Isa.17.7 Isa.17.8 Isa.17.9 Isa.17.10 Isa.17.11 | israel | What does the failure of a quick harvest reveal about the security of the cities?
Looking to the Holy One of Israel is contrasted with looking to handmade altars. Abandoned strong places and strange seed follow forgetfulness. Sprouting in the morning can occur together with a painful harvest. Early growth is insufficient evidence of success. -/
theorem planting (turnsToHolyOneOf : Talmud.Person → Prop)
    (grows grief success : Prop)
    (turning : turnsToHolyOneOf Catalog.israel)
    (crop : grows ∧ grief)
    (test : success → ¬ grief) : turnsToHolyOneOf Catalog.israel ∧ ¬ (grows → success) := by
  grind

/-! Isa.17.12 Isa.17.13 Isa.17.14 |  | For how long must the multitude roaring like waters remain a threat?
The roaring nations are scattered like dust or chaff. Trouble is visible in the evening and is gone by morning. A model in which it lasts only through the intervening night satisfies both observations. -/
theorem evening (evening morning : Nat)
    (next : evening < morning) :
    ∃ danger : Nat → Prop, danger evening ∧ ¬ danger morning ∧ ∀ t, morning ≤ t → ¬ danger t := by
  exact ⟨fun t => t < morning,next,Nat.lt_irrefl _,fun _ h => Nat.not_lt.mpr h⟩

/-! Isa.18.1 Isa.18.2 Isa.18.3 | cush | What establishes a voyage here beyond the sound of waters in the preceding warning?
The land beyond the rivers of Ethiopia sends ambassadors by sea in vessels of bulrushes. The command to watch the sign extends to the inhabitants of the earth. An embassy on the water gives a voyage without requiring everyone who sees the sign to sail. -/
theorem bulrush (sendsFrom : Catalog.Entry → Nat → Prop)
    (aboard sails : Nat → Prop)
    (envoy : ∃ p, sendsFrom Catalog.cush p ∧ aboard p)
    (vessel : ∀ p, aboard p → sails p) : ∃ p, sendsFrom Catalog.cush p ∧ sails p := by
  grind

/-! Isa.18.4 Isa.18.5 Isa.18.6 Isa.18.7 | jerusalem | How far does the chronology of the branches extend before the gift to Sion is mentioned?
The branches are cut before harvest. Birds and animals remain through summer and winter. The gift is brought to Sion. Reading the seasons successively puts the cutting before winter without fixing a date for the gift. -/
theorem pruning (cut harvest summer winter : Nat)
    (giftAt : Catalog.Entry → Prop)
    (early : cut < harvest)
    (order : harvest ≤ summer ∧ summer < winter)
    (present : giftAt Catalog.jerusalem) : giftAt Catalog.jerusalem ∧ cut < winter := by
  exact ⟨present,by omega⟩

/-! Isa.19.1 Isa.19.2 Isa.19.3 Isa.19.4 | egypt | Does “Egyptian against Egyptian” require two different nations?
The burden proceeds from internal strife, city against city, to broken counsel and a strong master. Opposing persons may have the same national affiliation. Membership in Egypt therefore cannot rule out a conflict between them. -/
theorem strife (belongs : Nat → Catalog.Entry → Prop)
    (fights : Nat → Nat → Prop)
    (division : ∃ a b, belongs a Catalog.egypt ∧ belongs b Catalog.egypt ∧ fights a b) :
    ¬ (∀ a b c, belongs a c → belongs b c → ¬ fights a b) := by
  grind

/-! Isa.19.5 Isa.19.6 Isa.19.7 Isa.19.8 Isa.19.9 Isa.19.10 | nile egypt | Would failure of fishing with hooks alone describe the loss of work on the Nile?
The retreat of the waters in Egypt lays bare the channel and withers the plants. The passage includes those using nets and those making fish pools alongside hook fishers and linen workers. Given the effect of a dry channel on both kinds of fishing, neither method is a fallback. -/
theorem livelihood (inLand : Catalog.Entry → Catalog.Entry → Prop)
    (dry hooks nets : Catalog.Entry → Prop)
    (river : inLand Catalog.nile Catalog.egypt)
    (bare : dry Catalog.nile)
    (hook : ∀ r, dry r → ¬ hooks r)
    (net : ∀ r, dry r → ¬ nets r) : ∃ r, inLand r Catalog.egypt ∧ ¬ (hooks r ∨ nets r) := by
  grind

/-! Isa.19.11 Isa.19.12 Isa.19.13 Isa.19.14 Isa.19.15 | zoan pharaoh-h6547l egypt memphis | Which court credentials fail to guarantee useful advice?
The counsellors of Pharao appeal to ancient kings. Tanis and Memphis appear in the charge that the princes of Egypt have gone astray. If either centre gives bad counsel, a guarantee for every centre attached to this court fails. -/
theorem counsel (court : Catalog.Entry → Talmud.Person → Prop)
    (misleads guides : Catalog.Entry → Catalog.Entry → Prop)
    (tanis : court Catalog.zoan Catalog.«pharaoh-h6547l»)
    (confusion : misleads Catalog.zoan Catalog.egypt ∧ misleads Catalog.memphis Catalog.egypt)
    (test : ∀ c r, misleads c r → ¬ guides c r) :
    misleads Catalog.memphis Catalog.egypt ∧ ¬ (∀ c, court c Catalog.«pharaoh-h6547l» → guides c Catalog.egypt) := by
  grind

/-! Isa.19.16 Isa.19.17 Isa.19.18 | egypt judah canaan on | Is the city of the sun a sixth city in Egypt?
After the fear prompted by the land of Juda the saying lists five cities speaking the language of Chanaan. One of them bears the solar name indexed as On. When five distinct entries include On, removing that one leaves four. -/
theorem sun (fearOf : Catalog.Entry → Talmud.Person → Prop)
    (speech : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (cities : List Catalog.Entry)
    (terror : fearOf Catalog.egypt Catalog.judah)
    (five : cities.length = 5)
    (allSpeak : ∀ c ∈ cities, speech c Catalog.egypt Catalog.canaan)
    (one : Catalog.on ∈ cities) :
    fearOf Catalog.egypt Catalog.judah ∧ speech Catalog.on Catalog.egypt Catalog.canaan ∧ (cities.erase Catalog.on).length = 4 := by
  refine ⟨terror,allSpeak _ one,?_⟩
  rw [List.length_erase_of_mem one,five]

/-! Isa.19.19 Isa.19.20 Isa.19.21 Isa.19.22 | egypt | How can two signs in Egypt mark different locations and serve one testimony?
The altar stands in the midst of Egypt and a monument at its border. The cry for help, rescue and vows give the point of the testimony. Counting locations cannot by itself determine the number of recipients of the worship. -/
theorem border (middle border : Catalog.Entry → Nat)
    (testifies : Nat → Catalog.Entry → Prop)
    (separate : middle Catalog.egypt ≠ border Catalog.egypt)
    (signs : testifies (middle Catalog.egypt) Catalog.egypt ∧ testifies (border Catalog.egypt) Catalog.egypt) :
    ∃ a b c, a ≠ b ∧ testifies a c ∧ testifies b c := by
  exact ⟨_,_,_,separate,signs⟩

/-! Isa.19.23 Isa.19.24 Isa.19.25 | egypt assyria israel | What becomes reciprocal on the highway between Egypt and Assyria?
An Egyptian enters Assyria and an Assyrian Egypt. The Douay then describes service in one direction and adds Israel as a third in the blessing. Travel both ways and a threefold blessing are compatible with one-way service. -/
theorem highway (enters : Catalog.Entry → Catalog.Entry → Prop)
    (blessed : Catalog.Entry → Prop)
    (inheritance : Talmud.Person → Prop)
    (road : enters Catalog.egypt Catalog.assyria ∧ enters Catalog.assyria Catalog.egypt)
    (three : blessed Catalog.egypt ∧ blessed Catalog.assyria ∧ inheritance Catalog.israel) :
    enters Catalog.assyria Catalog.egypt ∧ enters Catalog.egypt Catalog.assyria ∧ blessed Catalog.egypt ∧ blessed Catalog.assyria ∧ inheritance Catalog.israel ∧ ∃ serves : Catalog.Entry → Catalog.Entry → Prop, serves Catalog.egypt Catalog.assyria ∧ ¬ serves Catalog.assyria Catalog.egypt := by
  exact ⟨road.2,road.1,three.1,three.2.1,three.2.2,fun a b => a = Catalog.egypt ∧ b = Catalog.assyria,⟨rfl,rfl⟩,by decide⟩

/-! Isa.20.1 Isa.36.1 Isa.36.2 | assyria sargon tartan ashdod sennacherib rabshakeh jerusalem | Does the Assyrian delegation at Jerusalem have the same sender as the expedition to Azotus?
Tharthan is sent to Azotus by Sargon. The later order at Jerusalem comes from Sennacherib. Using the two separate royal entries makes the difference of sender visible while preserving Assyria as the common kingdom. -/
theorem twoKings :
    let earlier := (Catalog.assyria,Catalog.sargon,Catalog.tartan,Catalog.ashdod)
  let later := (Catalog.assyria,Catalog.sennacherib,Catalog.rabshakeh,Catalog.jerusalem)
  earlier.1 = later.1 ∧ earlier.2.1 ≠ later.2.1 ∧ earlier.2.2.2 ≠ later.2.2.2 := by
  decide

/-! Isa.20.1 Isa.20.2 Isa.20.3 Isa.20.4 | isaiah amoz ashdod egypt cush assyria | How does the sign of three years relate its bearer to the two captive populations?
The command is given to Isaias son of Amos in the year of the attack on Azotus. His conduct signifies what the king of Assyria will do to captives from Egypt and Ethiopia. The duration qualifies the sign for both peoples. It supplies no duration of captivity. -/
theorem barefoot (son : Talmud.Person → Talmud.Person → Prop)
    (yearOf : Catalog.Entry → Nat)
    (starts : Talmud.Person → Nat)
    (sign : Talmud.Person → Catalog.Entry → Nat → Prop)
    (ledBy : Catalog.Entry → Catalog.Entry → Prop)
    (prophet : son Catalog.isaiah Catalog.amoz ∧ starts Catalog.isaiah = yearOf Catalog.ashdod)
    (years : sign Catalog.isaiah Catalog.egypt 3 ∧ sign Catalog.isaiah Catalog.cush 3)
    (captives : ledBy Catalog.egypt Catalog.assyria ∧ ledBy Catalog.cush Catalog.assyria) :
    ∃ p n, son p Catalog.amoz ∧ starts p = yearOf Catalog.ashdod ∧ sign p Catalog.egypt n ∧ sign p Catalog.cush n ∧ ledBy Catalog.egypt Catalog.assyria ∧ ledBy Catalog.cush Catalog.assyria := by
  exact ⟨_,_,prophet.1,prophet.2,years.1,years.2,captives⟩

/-! Isa.20.4 Isa.20.5 Isa.20.6 | cush assyria egypt | Which premise about refuge gives the islanders reason to despair?
They looked toward Ethiopia and Egypt for deliverance from Assyria. Seeing both led away overturns their plan if protection must come from one of those two. The restriction to the named allies is an explicit premise. -/
theorem islanders (rescues captive : Catalog.Entry → Catalog.Entry → Prop)
    (protectedByAllies : Prop)
    (options : protectedByAllies → rescues Catalog.cush Catalog.assyria ∨ rescues Catalog.egypt Catalog.assyria)
    (loss : captive Catalog.cush Catalog.assyria ∧ captive Catalog.egypt Catalog.assyria)
    (limit : ∀ c, captive c Catalog.assyria → ¬ rescues c Catalog.assyria) :
    ¬ protectedByAllies := by
  grind

/-! Isa.21.1 Isa.21.2 Isa.21.3 Isa.21.4 | negeb elam media babylon | Whom does the vision send against the beloved city?
A whirlwind from the south, indexed as the Negeb, introduces a grievous vision. Elam is told to go up and the Mede to besiege. The speaker is dismayed at Babylon. The directional comparison supplies no third army alongside those two. -/
theorem desertSea (likeWindFrom : Catalog.Entry → Prop)
    (summoned beloved : Catalog.Entry → Prop)
    (wind : likeWindFrom Catalog.negeb)
    (march : summoned Catalog.elam ∧ summoned Catalog.media)
    (heart : beloved Catalog.babylon) :
    likeWindFrom Catalog.negeb ∧ beloved Catalog.babylon ∧ ∃ a b, a ≠ b ∧ summoned a ∧ summoned b := by
  exact ⟨wind,heart,_,_,by decide,march⟩

/-! Isa.21.5 Isa.21.6 Isa.21.7 Isa.21.8 Isa.21.9 Isa.21.10 | israel babylon | What must pass from the watcher to the hearers on the threshing floor?
The feast gives way to an order to watch and report. The watchman sees the riders and the fall of Babylon is announced. The speaker says he declares what he hears from the God of Israel. With faithful transmission, the report reaches the hearers without making them eyewitnesses. -/
theorem watchtower (seen told declared : Catalog.Entry → Prop)
    (heardFrom : Talmud.Person → Catalog.Entry → Prop)
    (report : ∀ c, seen c → told c)
    (message : heardFrom Catalog.israel Catalog.babylon)
    (floor : ∀ c, heardFrom Catalog.israel c → declared c) :
    declared Catalog.babylon ∧ ∀ c, ¬ told c → ¬ seen c := by
  grind

/-! Isa.21.11 Isa.21.12 | dumah-h1746h seir | Does the watchman’s answer to the question from Seir rule out another night?
The burden names Duma and locates the call in Seir. The question about the night is repeated. The reply mentions both morning and night and permits another inquiry. The arrival of one is consistent with the later return of the other. -/
theorem night (callFrom : Catalog.Entry → Catalog.Entry → Prop)
    (call : callFrom Catalog.«dumah-h1746h» Catalog.seir) :
    callFrom Catalog.«dumah-h1746h» Catalog.seir ∧ ∃ night : Nat → Prop, night 0 ∧ ¬ night 1 ∧ night 2 := by
  exact ⟨call,fun t => t ≠ 1,by decide⟩

/-! Isa.21.13 Isa.21.14 Isa.21.15 | arabia dedan tema | What does the appeal to the inhabitants of Tema require for a thirsty fugitive?
The Arabian burden names the paths of Dedan. Water is due to the thirsty and bread to the fugitive from the sword. A traveller in both conditions is owed both provisions even if the conditions are distinct. -/
theorem caravans (road : Catalog.Entry → Catalog.Entry → Prop)
    (thirst flees : Nat → Prop)
    (water bread : Catalog.Entry → Nat → Prop)
    (route : road Catalog.arabia Catalog.dedan)
    (drink : ∀ p, thirst p → water Catalog.tema p)
    (food : ∀ p, flees p → bread Catalog.tema p) :
    road Catalog.arabia Catalog.dedan ∧ ∀ p, thirst p ∧ flees p → water Catalog.tema p ∧ bread Catalog.tema p := by
  exact ⟨route,fun p h => ⟨drink _ h.1,food _ h.2⟩⟩

/-! Isa.21.16 Isa.21.17 Isa.16.14 | israel kedar moab | Are the hired terms for Cedar and Moab interchangeable?
The God of Israel speaks of a year for the glory of Cedar and a dwindling company of archers. Moab’s term is three years. Measured from a common start, the first upper bound precedes the second by two years. Their actual dates are left open. -/
theorem contracts (wordTo : Talmud.Person → Talmud.Person → Prop)
    (years : Talmud.Person → Nat)
    (term : Catalog.Entry → Nat)
    (promise : wordTo Catalog.israel Catalog.kedar)
    (one : years Catalog.kedar = 1)
    (three : term Catalog.moab = 3) :
    wordTo Catalog.israel Catalog.kedar ∧ ∀ start, start + years Catalog.kedar + 2 = start + term Catalog.moab := by
  exact ⟨promise,fun _ => by omega⟩

/-! Isa.22.1 Isa.22.2 Isa.22.3 Isa.22.4 Isa.22.5 |  | Does the day of slaughter require every death in the city to be a battlefield death?
The description of clamour on the roofs explicitly excludes the sword and battle for the slain in question. The flight and capture of the princes and the speaker’s tears accompany a day of slaughter. A universal claim about the manner of death would conflict with the exclusion. -/
theorem roofs (dead battle : Nat → Prop)
    (loss : ∃ p, dead p ∧ ¬ battle p) : ¬ (∀ p, dead p → battle p) := by
  grind

/-! Isa.22.6 Isa.22.7 Isa.22.8 | elam kir-h7024b judah house-of-the-forest | What different roles do the quiver and the armoury occupy?
Elam takes the quiver. The Hebrew reading names Kir in the shield clause where the Douay has the wall. Chariots fill the valleys while Juda looks to the house of the forest for weapons. That store has a different role from either force in the field. -/
theorem armour (quiver shield : Catalog.Entry → Prop)
    (store : Talmud.Person → Catalog.Entry → Prop)
    (advance : quiver Catalog.elam ∧ shield Catalog.«kir-h7024b»)
    (arms : store Catalog.judah Catalog.«house-of-the-forest») :
    ∃ s, store Catalog.judah s ∧ s ≠ Catalog.elam ∧ s ≠ Catalog.«kir-h7024b» ∧ quiver Catalog.elam ∧ shield Catalog.«kir-h7024b» := by
  exact ⟨_,arms,by decide,by decide,advance⟩

/-! Isa.22.8 Isa.22.9 Isa.22.10 Isa.22.11 | judah house-of-the-forest david millo jerusalem lower-pool old-pool | What did the defenders of Jerusalem see and what did they overlook?
The armoury in Juda and the breaches of David’s city are surveyed. Millo is a contextual entry for the defences. The lower pool is collected and the old pool supplies a ditch. Even this combination of work and inspection fails the stated test of regard for the maker. -/
theorem walls (armour : Talmud.Person → Catalog.Entry → Prop)
    (fortification : Talmud.Person → Catalog.Entry → Prop)
    (uses : Catalog.Entry → Catalog.Entry → Prop)
    (regards : Catalog.Entry → Prop)
    (store : armour Catalog.judah Catalog.«house-of-the-forest»)
    (context : fortification Catalog.david Catalog.millo)
    (work : uses Catalog.jerusalem Catalog.«lower-pool» ∧ uses Catalog.jerusalem Catalog.«old-pool»)
    (omission : ¬ regards Catalog.jerusalem) :
    armour Catalog.judah Catalog.«house-of-the-forest» ∧ fortification Catalog.david Catalog.millo ∧ ¬ (∀ c, uses c Catalog.«lower-pool» → uses c Catalog.«old-pool» → regards c) := by
  grind

/-! Isa.22.12 Isa.22.13 Isa.22.14 |  | Which response to the prospect of death conflicts with the call for mourning?
The command is to weep and put on sackcloth. Those killing calves and rams justify the feast by tomorrow’s death. If a feast in place of mourning excludes tears, the stated prospect cannot suffice for compliance. -/
theorem feasting (death feast weeping obeys : Prop)
    (call : obeys → weeping)
    (reply : death ∧ feast)
    (instead : feast → ¬ weeping) : ¬ (death → obeys) := by
  grind

/-! Isa.22.15 Isa.22.16 Isa.22.17 Isa.22.18 Isa.22.19 Isa.22.20 Isa.22.21 | shebna eliakim hilkiah-h2518g jerusalem judah | Can a tomb cut in the rock secure Sobna’s tenure in office?
Sobna prepares a monument but is to be displaced. Eliacim son of Helcias receives the robe and power for the people of Jerusalem and the house of Juda. The preparation of the grave gives no guarantee of keeping office through that transfer. -/
theorem office (tomb holds : Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (serves : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (grave : tomb Catalog.shebna)
    (change : ¬ holds Catalog.shebna ∧ holds Catalog.eliakim)
    (father : son Catalog.eliakim Catalog.«hilkiah-h2518g»)
    (role : serves Catalog.eliakim Catalog.jerusalem Catalog.judah) :
    ¬ (∀ p, tomb p → holds p) ∧ ∃ p, holds p ∧ son p Catalog.«hilkiah-h2518g» ∧ serves p Catalog.jerusalem Catalog.judah := by
  grind

/-! Isa.22.20 Isa.22.21 Isa.22.22 Isa.22.23 | eliakim david | What would a simultaneous reversal by a second key holder contradict?
Eliacim is given the key of David’s house. No one can shut what he opens and no one can open what he shuts. The restrictions concern the same door in the same exercise of authority. -/
theorem key (key : Talmud.Person → Talmud.Person → Prop)
    (opens shuts : Talmud.Person → Nat → Prop)
    (office : key Catalog.eliakim Catalog.david)
    (bind : ∀ d, opens Catalog.eliakim d → ∀ p, ¬ shuts p d)
    (loose : ∀ d, shuts Catalog.eliakim d → ∀ p, ¬ opens p d) :
    key Catalog.eliakim Catalog.david ∧ ∀ p d, ¬ ((opens Catalog.eliakim d ∧ shuts p d) ∨ (shuts Catalog.eliakim d ∧ opens p d)) := by
  grind

/-! Isa.22.23 Isa.22.24 Isa.22.25 |  | Does the initial fastening imply permanent support for the hanging vessels?
The peg is fixed in a sure place and the household load hangs from it. The last saying contemplates removal and loss of the load. Two times suffice to model both states without deciding whether every mention identifies the same official. -/
theorem peg :
    ∃ firm loaded : Bool → Prop, firm false ∧ loaded false ∧ ¬ firm true ∧ ¬ loaded true ∧ ∀ t, loaded t → firm t := by
  exact ⟨fun t => t = false,fun t => t = false,rfl,rfl,by decide,by decide,fun _ => id⟩

/-! Isa.23.1 Isa.23.2 Isa.23.3 Isa.23.4 Isa.23.5 | tarshish cyprus tyre sidon nile brook-of-egypt egypt | Does the report of Tyre’s ruin travel in the same direction as the grain?
At Cethim the ships hear of the ruin. Merchants of Sidon crossed the sea and grain from the river supplied trade. Egypt hears the news of Tyre. The Tharsis and Sihor entries follow the Hebrew, with the Nile in the Douay. News can travel back toward a source of cargo. -/
theorem news (learnsAt : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (merchants : Catalog.Entry → Prop)
    (grainFrom : Catalog.Entry → Catalog.Entry → Prop)
    (hears : Catalog.Entry → Catalog.Entry → Prop)
    (ships : learnsAt Catalog.tarshish Catalog.cyprus Catalog.tyre)
    (trade : merchants Catalog.sidon ∧ grainFrom Catalog.tyre Catalog.nile)
    (parallelReading : grainFrom Catalog.tyre Catalog.«brook-of-egypt»)
    (report : hears Catalog.egypt Catalog.tyre) :
    ∃ c, learnsAt Catalog.tarshish Catalog.cyprus c ∧ merchants Catalog.sidon ∧ grainFrom c Catalog.nile ∧ grainFrom c Catalog.«brook-of-egypt» ∧ hears Catalog.egypt c := by
  exact ⟨_,ships,trade.1,trade.2,parallelReading,report⟩

/-! Isa.23.5 Isa.23.6 Isa.23.7 Isa.23.8 Isa.23.9 | egypt tyre tarshish | Why does the former rank of the merchants matter in the question about Tyre?
Egypt grieves at the news. The call to cross over names Tharsis in the Hebrew. The city’s merchants ranked among the honoured, precisely the class whose pride the announced purpose humbles. Rank therefore offers no exemption. -/
theorem merchants (hears : Catalog.Entry → Catalog.Entry → Prop)
    (crossTo : Catalog.Entry → Prop)
    (honoured humbled : Catalog.Entry → Prop)
    (news : hears Catalog.egypt Catalog.tyre)
    (call : crossTo Catalog.tarshish)
    (rank : honoured Catalog.tyre)
    (purpose : ∀ c, honoured c → humbled c) :
    hears Catalog.egypt Catalog.tyre ∧ crossTo Catalog.tarshish ∧ ∃ c, honoured c ∧ humbled c := by
  grind

/-! Isa.23.10 Isa.23.11 Isa.23.12 | tarshish nile canaan sidon cyprus | Does a command to sail to Cethim promise rest on arrival?
The river comparison and the command over the sea precede the address to the daughter of Sidon. Tharsis, Nile and Chanaan follow the Hebrew register. The destination Cethim is explicit, as is the denial of rest there. -/
theorem flight (likeRiver : Catalog.Entry → Catalog.Entry → Prop)
    (commandOver : Catalog.Entry → Prop)
    (sail rest : Catalog.Entry → Catalog.Entry → Prop)
    (image : likeRiver Catalog.tarshish Catalog.nile)
    (order : commandOver Catalog.canaan)
    (crossing : sail Catalog.sidon Catalog.cyprus)
    (denial : ¬ rest Catalog.sidon Catalog.cyprus) :
    likeRiver Catalog.tarshish Catalog.nile ∧ commandOver Catalog.canaan ∧ ¬ (∀ a b, sail a b → rest a b) := by
  grind

/-! Isa.23.13 Isa.23.14 Isa.23.15 Isa.23.16 | chaldea assyria tarshish tyre | What separates the example of the Chaldeans from the term assigned to Tyre?
The land of the Chaldeans and the Assyrian appear before the renewed call to the ships. The seventy years and the song of remembrance are assigned to Tyre. An illustration of ruin therefore need not have the same duration as the city's period of oblivion. -/
theorem forgotten (mentioned : Catalog.Entry → Catalog.Entry → Prop)
    (ships : Catalog.Entry → Prop)
    (years : Catalog.Entry → Nat)
    (lands : mentioned Catalog.chaldea Catalog.assyria)
    (howl : ships Catalog.tarshish)
    (term : years Catalog.tyre = 70) :
    mentioned Catalog.chaldea Catalog.assyria ∧ ships Catalog.tarshish ∧ ∃ c, years c = 70 ∧ c ≠ Catalog.chaldea := by
  exact ⟨lands,howl,_,term,by decide⟩

/-! Isa.23.15 Isa.23.16 Isa.23.17 Isa.23.18 | tyre | What changes in the use of the merchandise when Tyre is visited again?
The return to trade after seventy years does not restore the former end of accumulation. The proceeds are set apart to feed and clothe. If these and storage exhaust the allocation, no storage leaves the whole amount for the two named uses. -/
theorem proceeds (visit : Catalog.Entry → Nat)
    (start total food clothing stored : Nat)
    (after : visit Catalog.tyre = start + 70)
    (account : food + clothing + stored = total)
    (gift : stored = 0) : visit Catalog.tyre > start ∧ total = food + clothing := by
  omega

end Bible.IsaiahCoasts
