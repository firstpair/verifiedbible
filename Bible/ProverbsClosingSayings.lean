import Bible.Catalog

namespace Bible.ProverbsClosingSayings

/-! Pro.28.1 Pro.28.17 Pro.28.18 |  | Why is flight alone insufficient evidence of a pursuer?
The opening image is a wicked person fleeing unpursued. Later a violent man flees without anyone stopping him. The upright are promised safety. The first example suffices to show that a report of flight cannot establish pursuit. -/
theorem pursuit (flees pursued stopped : Nat → Prop)
    (first : ∃ x, flees x ∧ ¬ pursued x)
    (second : ∃ y, flees y ∧ ¬ stopped y) :
    ¬ (∀ x, flees x → pursued x) ∧ ¬ (∀ y, flees y → stopped y) := by
  obtain ⟨x,f,n⟩ := first
  obtain ⟨y,g,m⟩ := second
  exact ⟨fun h => n (h x f),fun h => m (h y g)⟩

/-! Pro.28.2 Pro.28.12 Pro.28.15 Pro.28.16 Pro.28.28 Pro.29.2 Pro.29.4 Pro.29.16 |  | How does the end of wicked rule lead to public rejoicing in the next chapter?
An oppressive prince threatens the poor, and people hide when wicked rulers rise. When those rulers perish, the just multiply. The next proverb about public life assigns joy to that increase. This yields a chain with a change of time between fear and joy. -/
theorem changeOfRule (rise hide fall justIncrease rejoice mourn : Prop)
    (fear : rise → hide)
    (rule : rise → mourn)
    (release : fall → justIncrease)
    (people : justIncrease → rejoice) :
    rise ∧ fall → (hide ∧ mourn) ∧ (justIncrease ∧ rejoice) := by
  grind

/-! Pro.28.3 Pro.28.8 Pro.28.27 |  | What reverses the expected benefit of rain or accumulated wealth?
A violent shower brings famine and a poor oppressor harms the poor. Gains from usury can pass to someone who helps them. The promise of sufficiency attaches to the giver. The transfer can thus benefit someone other than the accumulator. -/
theorem shower (accumulates gives lacks : Nat → Prop)
    (wealth : ∃ a b, a ≠ b ∧ accumulates a ∧ gives b)
    (provision : ∀ b, gives b → ¬ lacks b) :
    ∃ a b, a ≠ b ∧ accumulates a ∧ gives b ∧ ¬ lacks b := by
  obtain ⟨a,b,n,h,g⟩ := wealth
  exact ⟨a,b,n,h,g,provision b g⟩

/-! Pro.28.4 Pro.28.5 Pro.28.7 Pro.28.9 |  | How do the responses to wickedness test a claim to keep the law?
Keepers oppose wicked conduct while deserters praise it. The law belongs to the wise son, and turning a deaf ear makes even prayer objectionable. A keeper whose prayer is accepted therefore has two marks besides wisdom in this model. -/
theorem earsAndPrayer (keeps wise opposes deaf accepted praises : Prop)
    (son : keeps → wise)
    (reaction : keeps → opposes)
    (opposition : opposes → ¬ praises)
    (prayer : deaf → ¬ accepted) : keeps ∧ accepted → wise ∧ ¬ praises ∧ ¬ deaf := by
  grind

/-! Pro.28.6 Pro.28.10 Pro.28.11 Pro.28.19 Pro.28.20 Pro.28.21 Pro.28.22 |  | Why is a rich person’s own estimate of wisdom open to examination by the poor?
Simplicity can outrank crooked wealth and a prudent poor person can examine the rich. The honest worker gets bread, but haste to become rich costs innocence and can end in unexpected poverty. The same seeker may thus claim wisdom and fail the stated test of foresight. -/
theorem wealthTest (claims hasty envies innocent anticipates poverty : Prop)
    (haste : hasty → ¬ innocent)
    (blind : hasty → envies → poverty ∧ ¬ anticipates)
    (caseOne : claims ∧ hasty ∧ envies) : poverty ∧ ¬ innocent ∧ ¬ (claims → anticipates) := by
  grind

/-! Pro.28.10 Pro.28.21 Pro.28.23 Pro.28.24 |  | Can a denial of wrongdoing establish innocence when goods have been taken?
A partial judge can abandon truth for bread, deceit rebounds on the deceiver, and correction can earn later favour. The family thief explicitly says there is no sin. That denial accompanies the severe judgment on the act, so denial alone cannot clear it. -/
theorem unacknowledgedWrong (takes denies partner innocent : Prop)
    (kin : takes → denies → partner)
    (judgment : partner → ¬ innocent)
    (caseOne : takes ∧ denies) : partner ∧ ¬ (denies → innocent) := by
  grind

/-! Pro.28.13 Pro.28.14 Pro.28.25 Pro.28.26 |  | What separates admitting a fault from the full condition for mercy?
Mercy is promised where confession is joined to abandonment. Concealment blocks prosperity, hardness leads to evil, and self-trust is called foolish. If mercy is absent despite confession, the conjunction fails specifically at abandonment. -/
theorem admission (confesses forsakes mercy hides prospers selfTrust fool : Prop)
    (promise : confesses → forsakes → mercy)
    (conceal : hides → ¬ prospers)
    (heart : selfTrust → fool) :
    confesses ∧ ¬ mercy ∧ prospers ∧ ¬ fool → ¬ (forsakes ∨ hides ∨ selfTrust) := by
  grind

/-! Pro.28.25 Pro.29.22 Pro.29.23 Pro.29.25 |  | What common result follows either from boasting or from a hot temper?
Boasting stirs disputes and anger provokes them. Pride brings humiliation while trust in the Lord brings healing and elevation. If there is no quarrel, both proposed triggers are excluded under these sayings even when the reason for peace is unknown. -/
theorem quarrel (boasts angry quarrel trusts healed raised : Prop)
    (pride : boasts → quarrel)
    (temper : angry → quarrel)
    (trust : trusts → healed ∧ raised) :
    trusts ∧ ¬ quarrel → (healed ∧ raised) ∧ ¬ (boasts ∨ angry) := by
  grind

/-! Pro.29.1 Pro.29.3 Pro.29.15 Pro.29.17 |  | What path connects reproof with delight in a child?
Reproof is meant to give wisdom, while refusal brings destruction. Instruction refreshes the parent and love of wisdom brings the father joy. Where received teaching produces that love, the two promises reach the parent together. -/
theorem instructionAndJoy (instructed received loves refreshes joy refuses ruined : Prop)
    (training : instructed → received → loves)
    (gift : instructed → refreshes)
    (father : loves → joy)
    (neck : refuses → ruined) :
    instructed ∧ received ∧ ¬ ruined → refreshes ∧ joy ∧ ¬ refuses := by
  grind

/-! Pro.29.5 Pro.29.6 Pro.29.10 Pro.29.24 Pro.29.27 |  | Can setting a trap for someone else leave the wrongdoer caught too?
The flatterer spreads a net for a friend. The next saying puts the sinner himself in a snare. A thief’s accomplice harms himself through silence under oath. The wrongdoer can therefore be both trapper and trapped. -/
theorem snare (flatters setsNet sins caught shares hears silent harmsSelf : Prop)
    (friend : flatters → setsNet)
    (wrong : flatters → sins)
    (snare : sins → caught)
    (oath : shares → hears → silent ∧ harmsSelf) :
    flatters ∧ shares ∧ hears → (setsNet ∧ caught) ∧ silent ∧ harmsSelf := by
  grind

/-! Pro.29.7 Pro.29.8 Pro.29.12 Pro.29.13 Pro.29.14 Pro.29.26 |  | What distinguishes attention to a poor person’s case from a ruler’s taste for lies?
Poor person and creditor share the same source of light. The just attend to the poor and a true judgment stabilises the throne. If a ruler welcomes lies, every servant is said to be wicked. A single upright servant defeats that last description of the ruler. -/
theorem rulerAndPoor (listens truth firm : Prop)
    (serves wicked : Nat → Prop)
    (court : listens → ∀ x, serves x → wicked x)
    (officer : ∃ x, serves x ∧ ¬ wicked x)
    (throne : truth → firm) : truth → firm ∧ ¬ listens := by
  obtain ⟨x,s,n⟩ := officer
  exact fun h => ⟨throne h,fun l => n (court l x s)⟩

/-! Pro.29.8 Pro.29.9 Pro.29.11 Pro.29.20 |  | What is the limit of trying another tone in an argument with a fool?
Wisdom holds words back while haste makes folly more likely. Once the dispute described here is under way, neither anger nor laughter gives rest. If those are the two responses available, rest requires leaving the dispute. -/
theorem heldWords (argues angry laughs rests : Prop)
    (one : argues → angry → ¬ rests)
    (two : argues → laughs → ¬ rests)
    (choices : angry ∨ laughs) : rests → ¬ argues := by
  grind

/-! Pro.29.18 Pro.29.27 |  | What protection remains personal when the community is scattered?
Failure of prophecy scatters the people. The keeper of the law is blessed and a son who keeps the word escapes destruction. Even in a scattered community the two individual promises still apply to a son who keeps both. -/
theorem keepingTheWord (missing scattered law word blessed destroyed : Prop)
    (people : missing → scattered)
    (keeper : law → blessed)
    (son : word → ¬ destroyed) : missing ∧ law ∧ word → scattered ∧ blessed ∧ ¬ destroyed := by
  grind

/-! Pro.29.19 Pro.29.21 |  | Does lack of an answer show that a command was not understood?
The passage describes someone who hears and understands yet gives no answer. The warning about indulgent upbringing supplies another way to explain stubborn conduct. Understanding alone is therefore insufficient for a response in the example. -/
theorem silentServant (understands answers indulged stubborn : Nat → Prop)
    (caseOne : ∃ x, understands x ∧ ¬ answers x)
    (childhood : ∀ x, indulged x → stubborn x) :
    ¬ (∀ x, understands x → answers x) ∧ ∀ x, ¬ stubborn x → ¬ indulged x := by
  obtain ⟨x,u,n⟩ := caseOne
  exact ⟨fun all => n (all x u),fun y s i => s (childhood y i)⟩

/-! Pro.29.10 Pro.29.27 |  | Does a one-sided report of hostility exhaust the closing contrast?
Bloodthirsty people hate the upright. The last proverb places the aversion of the just to the wicked beside the reverse hostility. For two distinct participants the relation in this instance cannot be asymmetric. -/
theorem mutualAversion (abhors : Nat → Nat → Prop)
    (good bad : Nat)
    (different : good ≠ bad)
    (one : abhors bad good)
    (other : abhors good bad) : ¬ (∀ x y, x ≠ y → abhors x y → ¬ abhors y x) := by
  exact fun h => h good bad different other one

/-! Pro.28.2 Pro.28.15 Pro.28.16 Pro.29.4 |  | Which traits point towards continuity of government?
The land’s sins multiply its rulers, while wisdom lengthens a prince’s life. Hatred of covetousness also points to a longer reign. The next chapter connects justice with the stability of the land. Either route to longevity is compatible with that public benefit. -/
theorem princeAndLand (wise shunsGreed just long stable sins many : Prop)
    (knowledge : wise → long)
    (aversion : shunsGreed → long)
    (justice : just → stable)
    (turmoil : sins → many) : just ∧ (wise ∨ shunsGreed) ∧ ¬ many → long ∧ stable ∧ ¬ sins := by
  grind

/-! Pro.28.19 Pro.28.22 Pro.28.27 |  | Can the two promises of provision be met by the same person?
The worker eats from the field. The giver to the poor will not be in want. When the harvest is enough for both needs, giving and keeping food for the household are compatible. Haste for wealth supplies no premise about the size of the harvest. -/
theorem provision (yielded household gift : Nat)
    (harvest : household + gift ≤ yielded)
    (share : 0 < gift) : household ≤ yielded - gift ∧ household < yielded := by
  omega

/-! Pro.30.1 Pro.30.2 Pro.30.3 | agur jakeh ithiel-h0384h ucal | Which name links belong to the opening attribution and which to the address?
The English heading translates the first pair as Gatherer and Vomiter. Under the directory’s reading, Agur is Jakeh’s son and the address is linked to Ithiel and Ucal. A speaker confessing limited wisdom can address both listeners. The proof keeps the identification conditional on this reading. -/
theorem gatherer (son addresses : Talmud.Person → Talmud.Person → Prop)
    (disclaims : Talmud.Person → Prop)
    (heading : son Catalog.agur Catalog.jakeh)
    (first : addresses Catalog.agur Catalog.«ithiel-h0384h»)
    (second : addresses Catalog.agur Catalog.ucal)
    (limits : disclaims Catalog.agur) :
    ∃ p a b, son p Catalog.jakeh ∧ disclaims p ∧ addresses p a ∧ addresses p b ∧ a ≠ b := by
  exact ⟨_,_,_,heading,limits,first,second,by decide⟩

/-! Pro.30.2 Pro.30.3 Pro.30.4 Pro.30.5 Pro.30.6 |  | Does asking who gathers the waters amount to supplying an answer?
The speaker disclaims knowledge and asks for the names of the one who binds the waters and of his son. The claim about tested words and the warning against additions draw a boundary. A name supplied only by an addition would fall outside the given words. -/
theorem questions (asked supplied added reproved : Prop)
    (newName : supplied → added)
    (warning : added → reproved)
    (question : asked) : ¬ reproved → asked ∧ ¬ supplied := by
  grind

/-! Pro.30.7 Pro.30.8 Pro.30.9 |  | Why does the second request impose an upper limit as well as a lower one?
The speaker asks first for distance from falsehood and then for necessities. The extremes pose different risks, denial in plenty and theft in want. With discrete levels, an intermediate provision exists exactly when there is room between the two limits. -/
theorem enough (want excess : Nat) :
    (∃ provision : Nat, want < provision ∧ provision < excess) ↔ want + 2 ≤ excess := by
  constructor
  · rintro ⟨p,a,b⟩
    omega
  · intro h
    exact ⟨want + 1,by omega,by omega⟩

/-! Pro.30.10 Pro.30.11 Pro.30.12 Pro.30.13 Pro.30.14 Pro.30.17 |  | Can a generation’s claim to purity stand in for a test of conduct?
The warnings about accusing a servant, cursing parents and devouring the poor surround a description of people who look pure to themselves while still unwashed. An accusation from such a speaker cannot be excused by claiming personal purity alone. -/
theorem selfApproval (seems washed accuses exposed : Nat → Prop)
    (generation : ∃ x, seems x ∧ ¬ washed x)
    (warning : ∀ x, accuses x → exposed x) :
    ¬ (∀ x, seems x → washed x) ∧ ∀ x, ¬ exposed x → ¬ accuses x := by
  obtain ⟨x,s,n⟩ := generation
  exact ⟨fun h => n (h x s),fun y e a => e (warning y a)⟩

/-! Pro.30.15 Pro.30.16 Pro.30.18 Pro.30.19 Pro.30.20 |  | Which example occupies the third place in the series of difficult paths?
The earlier series places the earth thirsty for water third. The next series moves from air to rock to sea before the final human example. Both third positions concern water. Looking up the two positions distinguishes the place of the ship from the fourth item. -/
theorem orderedWays :
    ["hell","womb","earth needing water","fire"][2]? = some "earth needing water" ∧ ["eagle in air","serpent on rock","ship at sea","man in youth"][2]? = some "ship at sea" ∧ ["eagle in air","serpent on rock","ship at sea","man in youth"][3]? ≠ some "ship at sea" := by
  decide

/-! Pro.30.21 Pro.30.22 Pro.30.23 |  | What joins the first and fourth cases that disturb the earth?
The first is a slave reigning and the fourth a bondwoman succeeding her mistress. They frame the intervening examples of the satisfied fool and the odious woman married. Counting the two changes from service to authority gives exactly half the list. -/
theorem fourDisturbances :
    (["slave reigning","fool filled","odious woman married","bondwoman inheriting"].filter fun x => x == "slave reigning" || x == "bondwoman inheriting").length * 2 = 4 := by
  decide

/-! Pro.30.24 Pro.30.25 Pro.30.26 Pro.30.27 Pro.30.28 |  | Which of the four small creatures defeats the claim that coordinated movement requires a king?
The ant provides for the future, the rabbit builds in rock and the stellio reaches palaces. The locust is specifically described as going out in bands without a king. Its case suffices to defeat the proposed rule. -/
theorem smallAndWise (inBands hasKing : String → Prop)
    (swarm : inBands "locust")
    (leaderless : ¬ hasKing "locust") :
    ¬ ∀ creature ∈ ["ant","rabbit","locust","stellio"], inBands creature → hasKing creature := by
  exact fun rule => leaderless (rule "locust" (by simp) swarm)

/-! Pro.30.27 Pro.30.29 Pro.30.30 Pro.30.31 |  | Does a confident march identify a king?
The lion, cock and ram precede the king in the list of four. The earlier locusts already move in bands without one. Even within the second list, a confident walker can be an animal. -/
theorem march : ∃ x ∈ ["lion","cock","ram","king"], x ≠ "king" ∧ x ∈ ["lion","cock","ram"] := by
  exact ⟨"lion",by simp,by decide,by simp⟩

/-! Pro.30.32 Pro.30.33 |  | Where can silence interrupt the sequence that ends in strife?
Pressure produces butter or blood in the first two images. Provoking anger leads to conflict in the third. If covering the mouth prevents a particular provocation, it removes that cause without requiring all other causes of conflict to disappear. -/
theorem provocation (understands restrains provokes strife : Prop)
    (hand : understands → restrains)
    (silence : restrains → ¬ provokes)
    (anger : provokes → strife) : provokes → strife ∧ ¬ understands := by
  grind

/-! Pro.31.1 Pro.31.2 Pro.31.3 Pro.31.4 Pro.31.5 | lemuel | Why does Lamuel’s mother single out a king’s memory of judgments?
The king receives his mother’s warning against dissipating his strength and drinking to forgetfulness. A forgotten judgment can pervert the cause of the poor. In the case where drink triggers both steps, safeguarding the cause requires avoiding that drink. -/
theorem kingAndMother (warned drinks forgets perverts : Talmud.Person → Prop)
    (mother : warned Catalog.lemuel)
    (wine : drinks Catalog.lemuel → forgets Catalog.lemuel)
    (danger : forgets Catalog.lemuel → perverts Catalog.lemuel) :
    ¬ perverts Catalog.lemuel → ∃ king, warned king ∧ ¬ drinks king ∧ ¬ forgets king := by
  intro safe
  exact ⟨_,mother,fun d => safe (danger (wine d)),fun f => safe (danger f)⟩

/-! Pro.31.4 Pro.31.5 Pro.31.6 Pro.31.7 Pro.31.8 Pro.31.9 |  | How can the same effect of wine count as a danger and as relief?
Forgetting a judgment threatens someone else’s cause. Forgetting grief is described as relief to the sufferer. A model with different objects of forgetting gives both evaluations without judging all forgetting alike. -/
theorem twoMemories (forgotten beneficial : String → Prop)
    (court : forgotten "judgment" ∧ ¬ beneficial "judgment")
    (sorrow : forgotten "sorrow" ∧ beneficial "sorrow") :
    ¬ ∀ a b, forgotten a → forgotten b → (beneficial a ↔ beneficial b) := by
  exact fun rule => court.2 ((rule _ _ court.1 sorrow.1).mpr sorrow.2)

/-! Pro.31.8 Pro.31.9 |  | How wide is the instruction to speak for someone who cannot plead?
The repeated command extends from those unable to speak to the cause of the needy and poor. A needy person who cannot plead is covered by both descriptions and is owed a just judgment. -/
theorem speakForAnother (silent needy represents judgesJustly : Nat → Prop)
    (voice : ∀ x, silent x → represents x)
    (bench : ∀ x, needy x → judgesJustly x) :
    ¬ ∃ x, silent x ∧ needy x ∧ (¬ represents x ∨ ¬ judgesJustly x) := by
  rintro ⟨x,s,n,h⟩
  exact h.elim (fun f => f (voice x s)) (fun f => f (bench x n))

/-! Pro.31.10 Pro.31.11 Pro.31.12 Pro.31.13 Pro.31.14 Pro.31.15 Pro.31.27 |  | What connects the merchant ship with the meal before dawn?
The woman works with wool and flax, brings food from afar and distributes it to the household and maidens. The comparison concerns bringing provisions home. The two allocations fit one shipment precisely when the second fits what remains after a feasible first allocation. -/
theorem cargoAndTable (cargo house maidens : Nat)
    (first : house ≤ cargo) : house + maidens ≤ cargo ↔ maidens ≤ cargo - house := by
  omega

/-! Pro.31.16 Pro.31.17 Pro.31.18 Pro.31.19 Pro.31.24 | chanaanite | What can the sale of work contribute after a field has been bought?
The woman considers and buys land and plants a vineyard from the fruit of her hands. She also sells linen and delivers a girdle to the Chanaanite. If proceeds cover both uses, reserving the land price still leaves the planting cost. The spelling key records the name used for the recipient. -/
theorem fieldAndVineyard (delivery : Catalog.Entry → Prop)
    (recipient : delivery Catalog.chanaanite)
    (proceeds field planting : Nat)
    (enough : field + planting ≤ proceeds) :
    delivery Catalog.chanaanite ∧ planting ≤ proceeds - field := by
  exact ⟨recipient,by omega⟩

/-! Pro.31.19 Pro.31.20 Pro.31.21 Pro.31.22 Pro.31.25 |  | Does providing for others require leaving the household without protection from snow?
The same hands work the spindle and reach out to the poor. Each household member has double clothing. A stock that includes two garments per person and an additional gift leaves the full double provision after the gift. -/
theorem openHands (people given stock : Nat)
    (garments : stock = 2 * people + given) :
    stock - given = people + people ∧ given ≤ stock := by
  omega

/-! Pro.31.23 Pro.31.25 Pro.31.26 Pro.31.27 Pro.31.28 Pro.31.29 Pro.31.30 Pro.31.31 |  | Whose work receives public recognition at the end of the poem?
The husband sits among the elders at the gates. The woman speaks wisdom, oversees the household and receives praise from children and husband. The final instruction brings her works to those same gates. Public honour for him therefore need not exhaust the recognition given there. -/
theorem atTheGates (honoured praises : Bool → Prop)
    (husband : honoured false)
    (children : praises true)
    (works : praises true → honoured true) : ∃ x y, x ≠ y ∧ honoured x ∧ honoured y := by
  exact ⟨false,true,by decide,husband,works children⟩

end Bible.ProverbsClosingSayings
