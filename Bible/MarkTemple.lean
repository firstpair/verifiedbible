import Bible.Catalog

namespace Bible.MarkTemple

/-! Mrk.11.1 Mrk.11.2 Mrk.11.3 Mrk.11.4 Mrk.11.5 Mrk.11.6 | bethany olives-mount jerusalem jesus | How much of the instructions near Bethany is conditional on a question?
The two disciples are sent as they approach Jerusalem near Bethany and the mount of Olives. They find the colt tied as described. Only the instruction about what to say depends on an objection. The bystanders ask, the disciples give the answer commanded by Jesus and receive leave. -/
theorem colt (near : Catalog.Entry → Catalog.Entry → Prop)
    (directs : Talmud.Person → Prop)
    (asked reply released : Prop)
    (way : near Catalog.bethany Catalog.«olives-mount» ∧ near Catalog.jerusalem Catalog.«olives-mount»)
    (order : directs Catalog.jesus)
    (conditional : directs Catalog.jesus → asked → reply)
    (response : reply → released)
    (question : asked) :
    (∃ hill, near Catalog.bethany hill ∧ near Catalog.jerusalem hill) ∧ reply ∧ released := by
  exact ⟨⟨_,way⟩,conditional order question,response (conditional order question)⟩

/-! Mrk.11.7 Mrk.11.8 Mrk.11.9 Mrk.11.10 Mrk.11.11 Mrk.11.12 | jesus jerusalem david bethany | Does the entry procession end with a night spent in Jerusalem?
Jesus rides in while those in front and behind hail the coming kingdom of David. After a look around the temple at the late hour he leaves for Bethany with the twelve. The next day’s departure is from Bethany. A daytime visit and the next starting point can differ. -/
theorem evening (rides : Talmud.Person → Catalog.Entry)
    (kingdom : Talmud.Person → Prop)
    (late next : Talmud.Person → Catalog.Entry)
    (entry : rides Catalog.jesus = Catalog.jerusalem)
    (cry : kingdom Catalog.david)
    (rest : late Catalog.jesus = Catalog.bethany)
    (morning : next Catalog.jesus = late Catalog.jesus) :
    kingdom Catalog.david ∧ next Catalog.jesus = Catalog.bethany ∧ next Catalog.jesus ≠ rides Catalog.jesus := by
  rw [morning,rest,entry]
  exact ⟨cry,rfl,by decide⟩

/-! Mrk.11.12 Mrk.11.13 Mrk.11.14 Mrk.11.19 Mrk.11.20 Mrk.11.21 | bethany peter | What does Peter remember when they pass the tree again?
On leaving Bethany they find leaves and no fruit, outside the season for figs. The disciples hear the saying about future fruit. They leave the city that evening and observe the withered roots the next morning. Peter connects the tree with the earlier saying. The interval of observation does not fix an instant of withering. -/
theorem fig (leaves : Catalog.Entry → Nat)
    (spoken evening morning : Nat)
    (remembers : Talmud.Person → Nat)
    (first : leaves Catalog.bethany ≤ spoken)
    (night : spoken < evening ∧ evening < morning)
    (saw : morning ≤ remembers Catalog.peter) :
    leaves Catalog.bethany + 2 ≤ remembers Catalog.peter ∧ spoken < remembers Catalog.peter := by
  grind

/-! Mrk.11.15 Mrk.11.16 Mrk.11.17 Mrk.11.18 Mrk.11.19 Isa.56.7 Jer.7.11 | jerusalem | Which activities are stopped in the temple, and which activity is defended?
At Jerusalem selling and buying are interrupted, tables and seats are overturned and passage with a vessel is stopped. The two prophetic sayings set prayer for all nations against a den of thieves. Hostility from the authorities is reported alongside the crowd’s astonishment. The ban on carrying a vessel concerns passage through the temple. -/
theorem house (stops : Catalog.Entry → String → Prop)
    (prayer : Catalog.Entry → Prop)
    (trade : stops Catalog.jerusalem "sale" ∧ stops Catalog.jerusalem "purchase")
    (through : stops Catalog.jerusalem "carrying through")
    (purpose : prayer Catalog.jerusalem) :
    prayer Catalog.jerusalem ∧ ∀ action ∈ ["carrying through","sale","purchase"], stops Catalog.jerusalem action := by
  exact ⟨purpose,by simp [through,trade.1,trade.2]⟩

/-! Mrk.11.21 Mrk.11.22 Mrk.11.23 Mrk.11.24 | peter jesus | Is speaking about moving the mountain into the sea the only condition in the reply?
Peter points to the tree. The answer from Jesus couples speech with belief and freedom from inward doubt. Failure of the stipulated outcome under the conditional rules out the conjunction. It cannot by itself identify the missing condition. -/
theorem mountain (notices replies : Talmud.Person → Prop)
    (speaks believes doubts done : Prop)
    (tree : notices Catalog.peter)
    (faith : replies Catalog.jesus)
    (promise : speaks → believes → ¬ doubts → done) :
    notices Catalog.peter ∧ replies Catalog.jesus ∧ (¬ done → ¬ speaks ∨ ¬ believes ∨ doubts) := by
  grind

/-! Mrk.11.24 Mrk.11.25 Mrk.11.26 |  | When does the warning about withholding forgiveness give the converse of the preceding appeal?
Work in the case where the person praying has a grievance. Read the promise as forgiveness following forgiveness of others. The warning excludes receiving it while refusing it to others. In that restricted setting the two directions give an equivalence. -/
theorem forgive (prays grievance gives receives : Prop)
    (promise : prays → grievance → gives → receives)
    (warning : ¬ gives → ¬ receives) : prays ∧ grievance → (receives ↔ gives) := by
  grind

/-! Mrk.11.27 Mrk.11.28 Mrk.11.29 Mrk.11.30 Mrk.11.31 Mrk.11.32 Mrk.11.33 | jesus jerusalem john | Which two replies about John are considered before the question goes unanswered?
The delegation in Jerusalem asks who gave Jesus authority. His counterquestion concerns John’s baptism. The speakers anticipate a challenge about belief if they say heaven and fear the people if they say men. Rejecting both consequences leaves neither tested reply available. Their statement of ignorance does not settle the origin. -/
theorem authority (inCity : Talmud.Person → Catalog.Entry → Prop)
    (baptizer : Talmud.Person → Prop)
    (heaven men challenged fear : Prop)
    (temple : inCity Catalog.jesus Catalog.jerusalem)
    (subject : baptizer Catalog.john)
    (first : heaven → challenged)
    (second : men → fear) :
    inCity Catalog.jesus Catalog.jerusalem ∧ baptizer Catalog.john ∧ (¬ challenged ∧ ¬ fear → ¬ (heaven ∨ men)) := by
  grind

/-! Mrk.12.1 Mrk.12.2 Mrk.12.3 Mrk.12.4 Mrk.12.5 Mrk.12.6 |  | Why can the three detailed visits not be the whole list of envoys?
The owner sends for fruit. The first servant returns empty, the second is wounded and a third is killed. Others are beaten or killed before the beloved son is sent. Counting at least one other in each of these distinct groups gives a lower bound on the missions to the tenants. -/
theorem servants (beaten killed missions : Nat)
    (more : 0 < beaten ∧ 0 < killed)
    (counted : 3 + beaten + killed + 1 ≤ missions) : 6 ≤ missions := by
  omega

/-! Mrk.12.6 Mrk.12.7 Mrk.12.8 Mrk.12.9 |  | Does the tenants’ plan yield the predicted inheritance?
The tenants recognize the heir and calculate that killing him will give them the vineyard. The answer instead has the owner give it to others and remove these tenants. A grant to a different recipient undercuts the expected transfer even after the heir’s death. -/
theorem vineyard (tenants others recipient : Nat)
    (distinct : tenants ≠ others)
    (killed : Prop)
    (deed : killed)
    (answer : killed → recipient = others) : ¬ (killed → recipient = tenants) := by
  grind

/-! Mrk.12.10 Mrk.12.11 Mrk.12.12 Psa.117.22 Psa.117.23 |  | Why is the builders’ judgment an inadequate predictor of the stone’s later use?
The Psalm places rejection and the head of the corner on the same stone. The hearers recognize the parable as directed against them and wish to seize the speaker, but fear the crowd. In both cases one must distinguish an agent’s intention from what actually follows. -/
theorem corner (reject head : Nat → Prop)
    (wants seizes : Prop)
    (stone : ∃ x, reject x ∧ head x)
    (fear : wants ∧ ¬ seizes) : ¬ (∀ x, reject x → ¬ head x) ∧ ¬ (wants → seizes) := by
  grind

/-! Mrk.12.13 Mrk.12.14 Mrk.12.15 Mrk.12.16 Mrk.12.17 | pharisee herodian tiberius jesus | What does identifying the image on the penny settle?
The Pharisees and Herodians ask about tribute. The reply of Jesus distinguishes Caesar’s due from God’s. The directory uses Tiberius for Caesar here. Recognizing the image answers the question about the coin without assigning everything owed to God to the same recipient. -/
theorem image (delegation : Catalog.Entry → Catalog.Entry → Prop)
    (image : Talmud.Person)
    (teaches : Talmud.Person → Talmud.Person → Prop)
    (caesar god : Nat → Prop)
    (sent : delegation Catalog.pharisee Catalog.herodian)
    (coin : image = Catalog.tiberius)
    (reply : teaches Catalog.jesus Catalog.tiberius)
    (separate : ∃ x, god x ∧ ¬ caesar x) :
    delegation Catalog.pharisee Catalog.herodian ∧ teaches Catalog.jesus image ∧ ¬ (∀ x, god x → caesar x) := by
  grind

/-! Mrk.12.18 Mrk.12.19 Mrk.12.20 Mrk.12.21 Mrk.12.22 Mrk.12.23 Deu.25.5 | sadducee moses | How many transitions from one brother to another are in the question of the Sadducees?
They invoke Moses’ rule about a childless brother. The first marriage is followed by six transitions to brothers. All seven are said to die without issue. Counting transitions separately from marriages keeps the final death of the woman outside the succession. -/
theorem brothers (cites : Catalog.Entry → Talmud.Person → Prop)
    (marriages later : Nat)
    (law : cites Catalog.sadducee Catalog.moses)
    (story : marriages = 7 ∧ later + 1 = marriages) :
    cites Catalog.sadducee Catalog.moses ∧ later = 6 ∧ marriages + 1 = 8 := by
  grind

/-! Mrk.12.23 Mrk.12.24 Mrk.12.25 | jesus | Why does Jesus give no number in answer to “whose wife”?
The question assumes that resurrection will assign one of the seven as husband. The reply denies marriage in that condition. A rule excluding each assignment excludes an assignment from the finite list without needing a preferred index. -/
theorem presupposition (answers : Talmud.Person → Prop)
    (husband : Nat → Prop)
    (reply : answers Catalog.jesus)
    (noneThere : ∀ i, i < 7 → ¬ husband i) :
    answers Catalog.jesus ∧ ¬ ∃ i, i < 7 ∧ husband i := by
  grind

/-! Mrk.12.26 Mrk.12.27 Exo.3.6 | moses abraham isaac israel | What does the premise about the living contribute to the appeal to Moses?
The speech at the bush calls God the God of Abraham, Isaac and Jacob. The final premise carries the designation to a statement about the living. The directory keeps Jacob under Israel. The inference applies separately to each patriarch. -/
theorem bush (heard called living : Talmud.Person → Prop)
    (witness : heard Catalog.moses)
    (three : called Catalog.abraham ∧ called Catalog.isaac ∧ called Catalog.israel)
    (rule : ∀ p, called p → living p) :
    heard Catalog.moses ∧ ∀ p ∈ [Catalog.abraham,Catalog.isaac,Catalog.israel], living p := by
  exact ⟨witness,by simp [rule _ three.1,rule _ three.2.1,rule _ three.2.2]⟩

/-! Mrk.12.28 Mrk.12.29 Mrk.12.30 Mrk.12.31 Deu.6.4 Deu.6.5 Lev.19.18 | scribe-commandments jesus israel | Why does the question about a first commandment receive a second one as well?
A scribe asks Jesus for the first commandment. The response begins with the address to Israel and joins love of God to love of neighbour. In this order the two have different ranks while every other command is denied a position ahead of both. -/
theorem two (asks : Talmud.Person → Talmud.Person → Prop)
    (addresses : Talmud.Person → Prop)
    (loveGod loveNeighbour : Nat)
    (order : loveGod = 1 ∧ loveNeighbour = 2)
    (question : asks Catalog.«scribe-commandments» Catalog.jesus)
    (hear : addresses Catalog.israel) :
    asks Catalog.«scribe-commandments» Catalog.jesus ∧ addresses Catalog.israel ∧ loveGod < loveNeighbour ∧ ¬ (∃ rank : Nat, 0 < rank ∧ rank < loveGod) := by
  grind

/-! Mrk.12.29 Mrk.12.30 Mrk.12.31 Mrk.12.32 Mrk.12.33 Mrk.12.34 | jesus scribe-commandments | Which expressions for inner attention occur in the answer and the scribe’s reply?
Jesus speaks of heart, soul, mind and strength. The scribe uses understanding, changes the order and places the two loves above sacrifices. Each list contains four entries. Removing the item for attention leaves the other three in the same order. Jesus calls the scribe near the kingdom. -/
theorem scribe (near : Talmud.Person → Talmud.Person → Prop)
    (reply : near Catalog.jesus Catalog.«scribe-commandments») :
    let first := ["heart","soul","mind","strength"]
  let second := ["heart","understanding","soul","strength"]
  first.length = second.length ∧ first ≠ second ∧ first.erase "mind" = second.erase "understanding" ∧ near Catalog.jesus Catalog.«scribe-commandments» := by
  exact ⟨rfl,by decide,by decide,reply⟩

/-! Mrk.12.35 Mrk.12.36 Mrk.12.37 Psa.109.1 | jesus david | What unstated assumption makes David’s address to his Lord a puzzle about descent?
Jesus asks about the scribes’ description of Christ as David’s son alongside David calling him Lord. These two descriptions contradict each other only under an added rule, such as one forbidding an ancestor ever to address a descendant as lord. The pair tests that rule. -/
theorem address (asks : Talmud.Person → Prop)
    (descendant callsLord : Talmud.Person → Talmud.Person → Prop)
    (question : asks Catalog.jesus)
    (son : descendant Catalog.jesus Catalog.david)
    (psalm : callsLord Catalog.david Catalog.jesus) :
    asks Catalog.jesus ∧ ¬ (∀ a b, descendant a b → ¬ callsLord b a) := by
  grind

/-! Mrk.12.38 Mrk.12.39 Mrk.12.40 |  | Can public honour stand in for the judgment described at the end of the warning?
Greetings in public, the first seats in synagogues and places at supper are visible honours. Devouring widows’ houses under cover of long prayers is assigned a greater judgment. A case combining these features defeats a test that takes the honours as sufficient evidence of exemption. -/
theorem chairs (honours harms longPrayer greater : Prop)
    (described : honours ∧ harms ∧ longPrayer)
    (warning : harms ∧ longPrayer → greater) : ¬ (honours → ¬ greater) := by
  grind

/-! Mrk.12.41 Mrk.12.42 Mrk.12.43 Mrk.12.44 Luk.21.1 Luk.21.2 Luk.21.3 Luk.21.4 | jesus corban widow-treasury | On what comparison can the two mites exceed a much larger gift?
Jesus observes the treasury. The widow gives her whole living, two mites. For any larger gift which leaves something over, cross multiplication compares its share of the giver’s means to her share. Her fraction is larger despite the smaller number of coins. This comparison does not estimate the total in the treasury. -/
theorem mites (observes : Talmud.Person → Catalog.Entry)
    (gift means : Talmud.Person → Nat)
    (rich : Talmud.Person)
    (place : observes Catalog.jesus = Catalog.corban)
    (small : gift Catalog.«widow-treasury» = 2 ∧ means Catalog.«widow-treasury» = 2)
    (surplus : 2 < gift rich ∧ gift rich < means rich) :
    observes Catalog.jesus = Catalog.corban ∧ gift Catalog.«widow-treasury» < gift rich ∧
  gift rich * means Catalog.«widow-treasury» < gift Catalog.«widow-treasury» * means rich := by
  rw [small.1,small.2]
  exact ⟨place,surplus.1,by omega⟩

end Bible.MarkTemple
