import Bible.Catalog

namespace Bible.ShipAccounts

/-! Gen.6.22 Gen.7.1 Gen.7.5 Heb.11.7 | noah | Which actions fall under the account of obedience?
Hebrews describes preparing the ark. If building and entering were both commanded, the general report of compliance covers both. -/
theorem obedience (done commanded : Talmud.Person → String → Prop)
    (all : ∀ a, commanded Catalog.noah a → done Catalog.noah a)
    (build : commanded Catalog.noah "build")
    (enter : commanded Catalog.noah "enter") : done Catalog.noah "build" ∧ done Catalog.noah "enter" := by
  exact ⟨all _ build, all _ enter⟩

/-! Gen.7.7 Gen.7.13 1Pe.3.20 | noah shem ham japheth | How does the household add up to eight?
Count Noe and the three named sons, then one wife for each. The count concerns human passengers. -/
theorem eight : [Catalog.noah, Catalog.shem, Catalog.ham, Catalog.japheth].eraseDups.length * 2 = 8 := by
  decide

/-! Gen.7.9 Gen.7.15 | noah | Does pairing determine the total entering the ark?
Two by two specifies an even total without fixing the number of pairs. -/
theorem pairs (count : Talmud.Person → Nat)
    (groups : Nat)
    (entry : count Catalog.noah = 2 * groups) : count Catalog.noah % 2 = 0 := by
  omega

/-! Gen.7.23 Gen.8.1 Wis.14.6 | noah | Was survival solitary?
Wisdom speaks of a vessel preserving hope for a generation. Genesis includes the companions of Noe, ruling out a solitary survivor. -/
theorem company (saved : Talmud.Person → Prop)
    (others : ∃ p, p ≠ Catalog.noah ∧ saved p) : ¬(∀ p, saved p → p = Catalog.noah) := by
  obtain ⟨p,n,h⟩ := others; exact fun alone => n (alone p h)

/-! Gen.8.11 Gen.8.13 Gen.8.15 Gen.8.16 Gen.8.17 Gen.8.18 | noah | Did the olive leaf constitute the order to leave?
The leaf preceded the inspection under the covering. The instruction and the departure followed. The first sign therefore preceded departure even if obedience was immediate. -/
theorem leaf (leaf sight order departure : Talmud.Person → Nat)
    (a : leaf Catalog.noah < sight Catalog.noah)
    (b : sight Catalog.noah ≤ order Catalog.noah)
    (c : order Catalog.noah ≤ departure Catalog.noah) : leaf Catalog.noah < departure Catalog.noah := by
  omega

/-! Gen.7.6 Gen.9.28 Gen.9.29 | noah | How do the years before and after the flood fit together?
Six hundred years at the flood and three hundred and fifty more give the reported lifetime. -/
theorem years (age later : Talmud.Person → Nat)
    (a : age Catalog.noah = 600)
    (b : later Catalog.noah = 350) : age Catalog.noah + later Catalog.noah = 950 := by
  omega

/-! Mat.24.38 Luk.17.27 | noah | Which boundary do the two comparisons share?
Both accounts run up to the day Noe entered the ark. No dates for the meals or weddings are needed to match that boundary. -/
theorem boundary (day : Talmud.Person → Nat) (matthew luke : Nat)
    (a : matthew = day Catalog.noah)
    (b : luke = day Catalog.noah) : matthew = luke := by
  exact a.trans b.symm

/-! Deu.28.68 1Ma.1.18 1Ma.11.1 | egypt | Does any mention of Egypt with ships establish their destination?
Deuteronomy describes return to Egypt and the first campaign describes entry. The later report of a fleet gathered by Egypt’s king alone leaves its destination open. -/
theorem assembled : ∃ gathered inbound : Catalog.Entry → Prop, gathered Catalog.egypt ∧ ¬inbound Catalog.egypt := by
  exact ⟨fun _ => True, fun _ => False, trivial, id⟩

/-! 1Ki.5.8 1Ki.5.9 1Ki.5.10 | hiram solomon lebanon | Does delivery stop with cedar?
The undertaking covers fir too. Its delivery refutes a manifest restricted to cedar. -/
theorem timber (gave : Talmud.Person → Talmud.Person → String → Prop)
    (fir : gave Catalog.hiram Catalog.solomon "fir") : ¬(∀ k, gave Catalog.hiram Catalog.solomon k → k = "cedar") := by
  exact fun only => (by decide : "fir" ≠ "cedar") (only _ fir)

/-! 1Ki.9.26 1Ki.9.27 1Ki.9.28 2Ch.8.17 2Ch.8.18 | solomon hiram ophir ezion-geber elath | Can the two reports give the same exact weight?
Both associate Hiram’s mariners and Solomon’s men with Ophir. Kings gives 420 talents and Chronicles 450. The difference is thirty. The reason remains open. -/
theorem talents (kings chronicles : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (a : kings Catalog.hiram Catalog.solomon Catalog.ophir = 420)
    (b : chronicles Catalog.hiram Catalog.solomon Catalog.ophir = 450) : chronicles Catalog.hiram Catalog.solomon Catalog.ophir - kings Catalog.hiram Catalog.solomon Catalog.ophir = 30 := by
  omega

/-! 1Ki.10.11 | hiram ophir | Was the cargo from Ophir confined to gold?
Thyine trees already supply an exception before the mention of precious stones. -/
theorem cargo (ships : Talmud.Person → Catalog.Entry → String → Prop)
    (timber : ships Catalog.hiram Catalog.ophir "thyine trees") : ∃ item, ships Catalog.hiram Catalog.ophir item ∧ item ≠ "gold" := by
  exact ⟨"thyine trees", timber, by decide⟩

/-! 1Ki.10.22 2Ch.9.21 | hiram tarshish | What does the rhythm of the Tharsis voyages imply?
Both accounts give a three-year period for voyages with Hiram’s company. Two full intervals cover six years. -/
theorem cycle (period : Talmud.Person → Catalog.Entry → Nat)
    (h : period Catalog.hiram Catalog.tarshish = 3) : 2 * period Catalog.hiram Catalog.tarshish = 6 := by
  omega

/-! 1Ki.22.49 2Ch.20.36 2Ch.20.37 | ahaziah-h0274g jehoshaphat ezion-geber ophir tarshish | Which geographical detail agrees across the failed voyages?
The intended destinations are named as Ophir and Tharsis. A common site at Asiongaber alone cannot identify the destination. -/
theorem yard (site : Talmud.Person → Catalog.Entry)
    (a : site Catalog.«ahaziah-h0274g» = Catalog.«ezion-geber»)
    (b : site Catalog.jehoshaphat = Catalog.«ezion-geber») : site Catalog.«ahaziah-h0274g» = site Catalog.jehoshaphat ∧ Catalog.ophir ≠ Catalog.tarshish := by
  exact ⟨a.trans b.symm, by decide⟩

/-! Psa.47.8 Isa.2.16 Isa.23.1 Isa.23.14 | tarshish tyre cyprus | Does a fleet label identify one event?
The psalm describes a storm. Isaiah calls the ships to mourn in the oracle on Tyre, with news from Cethim. A shared Hebrew Tharsis label can cover different events. -/
theorem fleet : ∃ label : Bool → Catalog.Entry, label true = Catalog.tarshish ∧ label false = Catalog.tarshish ∧ Catalog.tyre ≠ Catalog.cyprus := by
  exact ⟨fun _ => Catalog.tarshish, rfl, rfl, by decide⟩

/-! Isa.43.14 Isa.60.9 | israel tarshish babylon | Do the ships always threaten Israel?
The first address concerns the fall of maritime pride. The second describes children brought home. The Tharsis key follows the Hebrew fleet label and Israel denotes the people through the ancestral key. -/
theorem home (bringsHome : Catalog.Entry → Talmud.Person → Prop)
    (returning : bringsHome Catalog.tarshish Catalog.israel) : ¬(∀ fleet, ¬bringsHome fleet Catalog.israel) := by
  exact fun never => never _ returning

/-! Ezk.27.6 Ezk.27.7 | asher cyprus egypt | Does the concordance give a crew list?
The index associates Ashuri with Aser and island names with Cyprus. Neither association places the patriarch aboard. The Douay inventory describes furnishings and Egyptian linen. -/
theorem materials : ∃ indexed aboard : Talmud.Person → Prop, indexed Catalog.asher ∧ ¬aboard Catalog.asher ∧ Catalog.cyprus ≠ Catalog.egypt := by
  exact ⟨fun _ => True, fun _ => False, trivial, id, by decide⟩

/-! Ezk.27.25 Ezk.27.32 | tyre tarshish | Does trade guarantee that a city will keep its voice?
Tyre is filled by maritime trade and later lamented as silent. The Tharsis fleet label follows the Hebrew wording. -/
theorem lament (traded : Catalog.Entry → Catalog.Entry → Prop)
    (silent : Catalog.Entry → Prop)
    (trade : traded Catalog.tyre Catalog.tarshish)
    (loss : silent Catalog.tyre) : ¬(∀ city fleet, traded city fleet → ¬silent city) := by
  exact fun rule => rule _ _ trade loss

/-! Num.24.24 Dan.11.30 | cyprus italy romans | Can one source heading determine a single English expression?
The Hebrew references to Kittim share a directory entry under Cyprus. The English passages speak of Italy and of Romans. One output cannot be both directory targets. -/
theorem kittim : ¬(∃ render : Catalog.Entry → Catalog.Entry, render Catalog.cyprus = Catalog.italy ∧ render Catalog.cyprus = Catalog.romans) := by
  rintro ⟨_, a, b⟩; exact (by decide : Catalog.italy ≠ Catalog.romans) (a.symm.trans b)

/-! Jon.1.3 Jon.1.5 Jon.1.7 Jon.1.9 Jon.1.15 | jonah joppa tarshish hebrews | How does the lot identify the passenger who answers?
Jonas embarks at Joppe and sleeps below. The lot falls on him. The man later thrown into the sea identifies himself as a Hebrew. Substitution connects the selected passenger with both statements. -/
theorem lot (selected : Talmud.Person) (boarded identifies : Talmud.Person → Catalog.Entry → Prop)
    (choice : selected = Catalog.jonah)
    (port : boarded Catalog.jonah Catalog.joppa)
    (reply : identifies Catalog.jonah Catalog.hebrews) : boarded selected Catalog.joppa ∧ identifies selected Catalog.hebrews := by
  rw [choice]; exact ⟨port, reply⟩

/-! 1Ma.8.26 1Ma.8.28 | romans | Does the ban on supplying ships run in both directions?
Both clauses list ships with wheat, arms and money. On the reciprocal reading each party must withhold supplies from the other’s enemies. -/
theorem treaty (suppliesEnemyOf : Catalog.Entry → Catalog.Entry → Prop)
    (other : Catalog.Entry)
    (a : ¬suppliesEnemyOf other Catalog.romans)
    (b : ¬suppliesEnemyOf Catalog.romans other) : ¬(suppliesEnemyOf other Catalog.romans ∨ suppliesEnemyOf Catalog.romans other) := by
  exact fun breach => breach.elim a b

/-! 2Ma.14.1 | machabeus tripolis demetrius-seleucus | Does hearing of an arrival require presence at the port?
Judas learns of Demetrius and the fleet at Tripolis. A report can reach Judas elsewhere. -/
theorem news : ∃ hears present : Talmud.Person → Catalog.Entry → Prop, hears Catalog.machabeus Catalog.tripolis ∧ ¬present Catalog.machabeus Catalog.tripolis := by
  exact ⟨fun _ _ => True, fun _ _ => False, trivial, id⟩

/-! Mat.14.13 Mrk.5.21 | jesus | Does crossing the water guarantee solitude?
Matthew describes followers who go on foot when Jesus leaves by boat. Mark likewise records a crowd after a crossing. Either encounter defeats the supposed guarantee. -/
theorem crowd (crossed metCrowd : Talmud.Person → Prop)
    (boat : crossed Catalog.jesus)
    (people : metCrowd Catalog.jesus) : ¬(∀ p, crossed p → ¬metCrowd p) := by
  exact fun rule => rule _ boat people

/-! Mat.14.27 Mat.14.28 Mat.14.29 Mat.14.30 Mat.14.31 | peter jesus | How does Peter’s request connect the reply and the walk?
Peter asks Jesus to command him to come. Taking the reply as the command and the reported step as his response, both relations concern the same pair in opposite directions. -/
theorem call (commands approaches : Talmud.Person → Talmud.Person → Prop)
    (reply : commands Catalog.jesus Catalog.peter)
    (step : approaches Catalog.peter Catalog.jesus) : ∃ p, commands p Catalog.peter ∧ approaches Catalog.peter p := by
  exact ⟨Catalog.jesus,reply,step⟩

/-! Mrk.1.19 Mrk.1.20 Luk.5.10 | james john-g2491h zebedee peter jesus | How are Simon’s partners related to the father left in the boat?
Mark names Zebedee and his sons. Luke names the sons as Simon’s partners and records what Jesus says to Simon. Two distinct sons of Zebedee work with Simon. -/
theorem partners (father : Talmud.Person → Talmud.Person)
    (worksWith : Talmud.Person → Talmud.Person → Prop)
    (a : father Catalog.james = Catalog.zebedee ∧ worksWith Catalog.james Catalog.peter)
    (b : father Catalog.«john-g2491h» = Catalog.zebedee ∧ worksWith Catalog.«john-g2491h» Catalog.peter) : ∃ x y, x ≠ y ∧ father x = father y ∧ worksWith x Catalog.peter ∧ worksWith y Catalog.peter := by
  exact ⟨Catalog.james,Catalog.«john-g2491h»,by decide,a.1.trans b.1.symm,a.2,b.2⟩

/-! Luk.5.1 Luk.5.2 Luk.5.3 Luk.5.4 Luk.5.5 Luk.5.8 Luk.5.10 | jesus peter chinnereth | Why is the empty night compatible with letting down the net again?
At Genesareth Simon reports a fruitless night yet agrees to act on Jesus’ word. A failed attempt need not prevent another attempt at the same lake. -/
theorem nets (emptyNight triesAgain : Talmud.Person → Catalog.Entry → Prop)
    (commands : Talmud.Person → Talmud.Person → Prop)
    (past : emptyNight Catalog.peter Catalog.chinnereth)
    (word : commands Catalog.jesus Catalog.peter)
    (response : commands Catalog.jesus Catalog.peter → triesAgain Catalog.peter Catalog.chinnereth) : ¬(∀ p lake, emptyNight p lake → ¬triesAgain p lake) := by
  exact fun rule => rule _ _ past (response word)

/-! Jhn.6.17 Jhn.6.19 Jhn.6.22 Jhn.6.24 | jesus capernaum | Does seeing Jesus near the ship mean he embarked with the disciples?
The disciples leave without Jesus and later see him approaching on the water. The crowd’s subsequent search at Capharnaum cannot undo the difference between departure and encounter. -/
theorem approach (embarked approached : Talmud.Person → Prop)
    (alone : ¬embarked Catalog.jesus)
    (seen : approached Catalog.jesus) : ¬(∀ p, approached p → embarked p) := by
  exact fun inference => alone (inference _ seen)

/-! Jhn.21.3 Jhn.21.4 Jhn.21.5 Jhn.21.7 | peter jesus | Does the first failure to recognize the speaker last through the encounter?
After an empty night Jesus speaks from the shore. The disciples initially fail to recognize him. The beloved disciple then tells Peter who it is. Hearing the identification is a later event. -/
theorem shore (recognized told : Talmud.Person → Talmud.Person → Prop)
    (early : ¬recognized Catalog.peter Catalog.jesus)
    (later : told Catalog.peter Catalog.jesus) : ¬(∀ p q, told p q → recognized p q) := by
  exact fun claim => early (claim _ _ later)

/-! Act.27.1 Act.27.6 | julius paul italy alexandria | Does the change of vessel change the named destination?
Paul is handed to Julius for Italy. Julius transfers the company to a ship of Alexandria bound for Italy. The two destination descriptions agree despite the transfer. -/
theorem change (assigned : Talmud.Person → Catalog.Entry)
    (chooses : Talmud.Person → Catalog.Entry)
    (first : assigned Catalog.paul = Catalog.italy)
    (next : chooses Catalog.julius = Catalog.italy) : assigned Catalog.paul = chooses Catalog.julius := by
  exact first.trans next.symm

/-! Act.27.9 Act.27.10 Act.27.11 Act.27.12 Act.27.13 Act.27.21 | paul julius caphtor phoenix | Whose warning does Paul recall at sea?
The advice to leave Crete prevailed. Paul’s later reminder refers to his earlier warning. A decision to proceed therefore cannot imply that every voice supported departure. -/
theorem advice (warns proceeds : Talmud.Person → Catalog.Entry → Prop)
    (warning : warns Catalog.paul Catalog.caphtor)
    (sailed : proceeds Catalog.julius Catalog.caphtor) : ¬(∀ officer coast, proceeds officer coast → ∀ speaker, ¬warns speaker coast) := by
  exact fun unanimous => unanimous _ _ sailed _ warning

/-! Act.27.24 Act.27.26 Act.27.33 | paul | Does the promise to Paul leave room for a lost fellow traveller?
The promise to Paul concerns lives aboard. He expects landfall and later urges everyone to eat. Under that promise a fellow traveller cannot be an exception to survival. -/
theorem aboard (sailsWith : Talmud.Person → Talmud.Person → Prop)
    (safe : Talmud.Person → Prop)
    (promise : ∀ p, sailsWith p Catalog.paul → safe p) : ¬(∃ p, sailsWith p Catalog.paul ∧ ¬safe p) := by
  rintro ⟨p,h,n⟩; exact n (promise p h)

/-! 2Co.11.25 | paul | Can the three wrecks each be identified from the single report of time in the deep?
Even assigning the interval to one of the three reported wrecks leaves more than one possible assignment. No port or ship is supplied to select a wreck. -/
theorem wrecks (count : Talmud.Person → Nat)
    (three : count Catalog.paul = 3) : ∃ a b : Nat, 1 ≤ a ∧ a < b ∧ b ≤ count Catalog.paul := by
  exact ⟨1,2,by decide,by decide,by omega⟩

end Bible.ShipAccounts
