import Bible.Catalog

namespace Bible.MatthewSigns

/-! Mat.12.1 Mat.12.2 Mat.12.3 Mat.12.4 1Sa.21.3 1Sa.21.4 1Sa.21.5 1Sa.21.6 | jesus david pharisee | What comparison with David answers the charge in the cornfield?
On the sabbath the companions of Jesus pick grain when hungry and the Pharisees object. Jesus recalls David and those with him eating the holy loaves in need. The parallel concerns hunger and eating. Identifying the two foods or attributing the cornfield act to David would go beyond it. -/
theorem bread (companyHungry companyAte : Talmud.Person → Prop)
    (food : Talmud.Person → String)
    (objects : Catalog.Entry → Prop)
    (field : companyHungry Catalog.jesus ∧ companyAte Catalog.jesus ∧ food Catalog.jesus = "grain")
    (loaves : companyHungry Catalog.david ∧ companyAte Catalog.david ∧ food Catalog.david = "showbread")
    (charge : objects Catalog.pharisee) :
    objects Catalog.pharisee ∧ ∃ a b, companyHungry a ∧ companyAte a ∧ companyHungry b ∧ companyAte b ∧ food a ≠ food b := by
  exact ⟨charge,_,_,field.1,field.2.1,loaves.1,loaves.2.1,by rw [field.2.2,loaves.2.2] <;> decide⟩

/-! Mat.12.5 Mat.12.6 Mat.12.7 Mat.12.8 |  | How does the example of the priests limit the accusation?
Temple service supplies a case of sabbath activity without blame. The sayings about one greater than the temple, mercy and lordship of the sabbath conclude the reply. The example alone already defeats a rule imposing blame solely on the basis of such activity. -/
theorem priests (active blame : Nat → Prop)
    (temple : ∃ p, active p ∧ ¬ blame p)
    (mercy understood condemn : Prop)
    (standard : mercy ∧ understood → ¬ condemn) :
    ¬ (∀ p, active p → blame p) ∧ (condemn → ¬ (mercy ∧ understood)) := by
  grind

/-! Mat.12.9 Mat.12.10 Mat.12.11 Mat.12.12 Mat.12.13 Mat.12.14 | pharisee | How is rescue from a pit used to argue for healing the hand?
In the synagogue a question about healing is asked as a possible accusation. Jesus takes lifting a sheep as accepted and argues from a person’s greater worth. The restored hand and the Pharisees’ subsequent consultation show that acting on this conclusion did not stop opposition. -/
theorem sheep (allowed : Nat → Prop)
    (sheep man : Nat)
    (plot : Catalog.Entry → Prop)
    (rescue : allowed sheep)
    (greater : sheep < man)
    (transfer : ∀ a b, allowed a → a < b → allowed b)
    (consult : plot Catalog.pharisee) :
    allowed man ∧ ¬ (allowed man → ¬ plot Catalog.pharisee) := by
  have h := transfer _ _ rescue greater
  exact ⟨h,fun stop => stop h consult⟩

/-! Mat.12.14 Mat.12.15 Mat.12.16 Mat.12.17 Mat.12.18 Mat.12.19 Mat.12.20 Mat.12.21 | jesus isaiah gentile | Can withdrawal from publicity coexist with hope extending beyond the immediate crowd?
Jesus withdraws from the plot, heals those following and asks for silence. The passage from Isaias speaks of the chosen servant who avoids street cries, spares the bruised reed and smoking flax, and brings judgement and hope to the Gentiles. Hope need not depend on street proclamation. -/
theorem reed (withdraws cries : Talmud.Person → Prop)
    (quoted : Talmud.Person → Prop)
    (hopes : Catalog.Entry → Talmud.Person → Prop)
    (quiet : withdraws Catalog.jesus ∧ ¬ cries Catalog.jesus)
    (prophecy : quoted Catalog.isaiah ∧ hopes Catalog.gentile Catalog.jesus) :
    quoted Catalog.isaiah ∧ ∃ p, withdraws p ∧ hopes Catalog.gentile p ∧ ¬ cries p := by
  exact ⟨prophecy.1,_,quiet.1,prophecy.2,quiet.2⟩

/-! Mat.12.22 Mat.12.23 Mat.12.24 Mat.12.25 Mat.12.26 | jesus david pharisee | What consequence of the charge about the prince of devils tests its coherence?
The restoration of sight and speech prompts the crowd’s question about David’s son. The Pharisees propose an expulsion by the opposing ruler. Jesus tests the proposal as self-division. If the kingdom stands, the proposed self-expulsion cannot explain this case under those rules. -/
theorem kingdom (question : Talmud.Person → Talmud.Person → Prop)
    (alleges : Catalog.Entry → Prop)
    (ownAction divided stands : Prop)
    (crowd : question Catalog.jesus Catalog.david)
    (charge : alleges Catalog.pharisee)
    (argument : ownAction → divided)
    (ruin : divided → ¬ stands) :
    question Catalog.jesus Catalog.david ∧ alleges Catalog.pharisee ∧ (stands → ¬ ownAction) := by
  grind

/-! Mat.12.27 Mat.12.28 Mat.12.29 Mat.12.30 |  | What does successful plunder imply about the strong man?
The reply asks about other exorcists and sets out a conditional about the Spirit and the kingdom. The household image requires binding the strong man before plunder. The saying on gathering then excludes a neutral failure to gather. The conditions needed to infer the arrival of the kingdom and the binding remain separate. -/
theorem strongMan (bySpirit kingdom bound plunder gathers scatters : Prop)
    (arrival : bySpirit → kingdom)
    (house : plunder → bound)
    (choice : ¬ gathers → scatters) :
    plunder ∧ ¬ scatters → bound ∧ gathers ∧ (¬ kingdom → ¬ bySpirit) := by
  grind

/-! Mat.12.31 Mat.12.32 |  | How far does the express exception to forgiveness extend in time?
Speech against the Son of man is distinguished from speech against the Holy Ghost. For the latter the saying excludes forgiveness both now and in the world to come. A rule applying the first assurance to the second category at either time loses that exception. -/
theorem exception (son spirit forgiven now later : Prop)
    (first : son → forgiven)
    (second : spirit → ¬ now ∧ ¬ later) : son ∧ spirit → forgiven ∧ ¬ (now ∨ later) := by
  grind

/-! Mat.12.33 Mat.12.34 Mat.12.35 Mat.12.36 Mat.12.37 |  | Why are idle words included in the evidence from the heart?
As a tree is known by its fruit, the mouth draws on the store within. Even idle words enter the account on the day of judgement. A rule which discards every idle word would therefore discard something required whenever any such word was spoken. -/
theorem speech (spoken idle counted : Nat → Prop)
    (account : ∀ w, spoken w → idle w → counted w)
    (existsWord : ∃ w, spoken w ∧ idle w) : ¬ ∀ w, counted w → ¬ idle w := by
  grind

/-! Mat.12.38 Mat.12.39 Mat.12.40 Mat.12.41 Jon.2.1 | pharisee jonah jesus nineveh | Which matching quantities survive the change of setting in the sign of Jonas?
Scribes and Pharisees request a sign. The response compares Jonas in the fish with the Son of man in the earth, measuring each by three days and three nights. The men of Ninive then appear as witnesses who repented at the preaching. Matching the two counts does not equate the settings. -/
theorem sign (requests : Catalog.Entry → Prop)
    (repented : Catalog.Entry → Talmud.Person → Prop)
    (scene : Talmud.Person → String × Nat × Nat)
    (demand : requests Catalog.pharisee)
    (sea : scene Catalog.jonah = ("fish",3,3))
    (earth : scene Catalog.jesus = ("earth",3,3))
    (city : repented Catalog.nineveh Catalog.jonah) :
    requests Catalog.pharisee ∧ repented Catalog.nineveh Catalog.jonah ∧ (scene Catalog.jonah).2 = (scene Catalog.jesus).2 ∧ scene Catalog.jonah ≠ scene Catalog.jesus := by
  rw [sea,earth]
  exact ⟨demand,city,rfl,by decide⟩

/-! Mat.12.41 Mat.12.42 | nineveh jonah queen-of-sheba solomon jesus | How do the two witnesses differ in their responses?
Ninive repents at the preaching of Jonas. The queen of the south travels to hear Solomon’s wisdom. The comparisons put a greater one here in each case. One witness is a city, the other a person, and their teachers are distinct. -/
theorem witnesses (listens : Talmud.Person → Talmud.Person → Prop)
    (repents : Catalog.Entry → Talmud.Person → Prop)
    (rank : Talmud.Person → Nat)
    (city : repents Catalog.nineveh Catalog.jonah)
    (queen : listens Catalog.«queen-of-sheba» Catalog.solomon)
    (both : rank Catalog.jonah < rank Catalog.jesus ∧ rank Catalog.solomon < rank Catalog.jesus) :
    ∃ p q, p ≠ q ∧ repents Catalog.nineveh p ∧ listens Catalog.«queen-of-sheba» q ∧ max (rank p) (rank q) < rank Catalog.jesus := by
  exact ⟨_,_,by decide,city,queen,by omega⟩

/-! Mat.12.43 Mat.12.44 Mat.12.45 |  | Does an empty, swept house guarantee a better final state?
After passing through dry places without rest, the spirit returns and finds the house vacant. It brings seven others. Counting the first visitor as well gives eight occupants at the end, compared with one before and none at the moment of inspection. -/
theorem dryPlaces (initial empty added finalCount : Nat)
    (first : initial = 1)
    (vacant : empty = 0)
    (others : added = 7)
    (returning : finalCount = initial + added) :
    empty < initial ∧ initial < finalCount ∧ finalCount = 8 := by
  omega

/-! Mat.12.46 Mat.12.47 Mat.12.48 Mat.12.49 Mat.12.50 |  | What becomes of the distinction between those outside and the disciples inside?
His mother and brethren stand outside seeking to speak. Jesus points to the disciples and extends the family description to whoever does his Father’s will. In this use of the description, someone inside who does that will defeats a requirement to be among the group waiting outside. -/
theorem outside (outside doesWill family : Nat → Prop)
    (criterion : ∀ p, doesWill p → family p)
    (disciple : ∃ p, ¬ outside p ∧ doesWill p) : ¬ ∀ p, family p → outside p := by
  grind

/-! Mat.13.1 Mat.13.2 Mat.13.3 Mat.13.34 Mat.13.35 Mat.13.36 | jesus | Where does the teaching change audience and location?
Jesus goes from the house to the sea, sits in a boat and speaks in parables to people standing on shore. After dismissing them he goes indoors, where the disciples ask for the explanation. The first and last sites agree, but the intervening boat and shore mark distinct positions for speaker and hearers. -/
theorem stations (stations : Talmud.Person → List String)
    (route : stations Catalog.jesus = ["house","sea","boat","house"]) :
    let visit := stations Catalog.jesus
  visit.head? = visit.getLast? ∧ visit[2]? = some "boat" ∧ "shore" ∉ visit ∧ visit.eraseDups.length = 3 := by
  rw [route]
  decide

/-! Mat.13.3 Mat.13.4 Mat.13.5 Mat.13.6 Mat.13.7 Mat.13.8 Mat.13.9 Mat.13.18 Mat.13.19 Mat.13.20 Mat.13.21 Mat.13.22 Mat.13.23 |  | How many yields does the last soil allow compared with the three failures?
Birds on the path, shallow roots in stony ground and choking thorns correspond to loss of the word, falling away under pressure and fruitlessness through care and riches. Hearing with understanding on good soil admits a hundred, sixty or thirty. Only one soil has several yields in this list. -/
theorem soils :
    let rows := [("path",[0]),("stone",[0]),("thorns",[0]),("good",[100,60,30])]
  (rows.filter (fun p => p.2.length > 1)).map Prod.fst = ["good"] ∧
  (rows.map Prod.snd).flatten.eraseDups = [0,100,60,30] ∧ rows.length = 4 := by
  decide

/-! Mat.13.10 Mat.13.11 Mat.13.12 Mat.13.13 Mat.13.14 Mat.13.15 Mat.13.16 Mat.13.17 | isaiah | Why does hearing the words fail to settle who understands?
The disciples ask about the use of parables. Jesus distinguishes those given understanding from hearers in the prophecy of Isaias. He also names earlier prophets and just men who desired the disciples’ experience. A hearer without understanding and a person desiring but lacking the hearing refute two different shortcuts. -/
theorem hearers (cites : Talmud.Person → Prop)
    (desires hears understands : Nat → Prop)
    (prophecy : cites Catalog.isaiah ∧ ∃ p, hears p ∧ ¬ understands p)
    (earlier : ∃ p, desires p ∧ ¬ hears p) :
    cites Catalog.isaiah ∧ ¬ (∀ p, hears p → understands p) ∧ ¬ (∀ p, desires p → hears p) := by
  grind

/-! Mat.13.24 Mat.13.25 Mat.13.26 Mat.13.27 Mat.13.28 Mat.13.29 Mat.13.30 |  | Why delay separation if the servants can already identify the cockle?
The enemy sows while the household sleeps. The two crops become distinguishable. The master’s concern is the risk to wheat if the servants pull the other plants now. If avoiding that risk rules out an early operation, permission must await harvest even after identification. -/
theorem weeding (seen permitted harvest : Nat → Prop)
    (danger : Nat → Prop)
    (risk : ∀ t, seen t → ¬ harvest t → danger t)
    (care : ∀ t, danger t → ¬ permitted t) : ∀ t, seen t → permitted t → harvest t := by
  grind

/-! Mat.13.30 Mat.13.36 Mat.13.37 Mat.13.38 Mat.13.39 Mat.13.40 Mat.13.41 Mat.13.42 Mat.13.43 |  | Which roles in the field receive an interpretation when the disciples ask?
The explanation gives the sower, field, two crops, enemy, harvest and reapers an interpretation. Reapers are the angels sent at the end. This leaves the servants who proposed earlier weeding without a separate explicit identification. The burning of the cockle and shining of the just follow the separation. -/
theorem harvest :
    let key := [("sower","Son of man"),("field","world"),("seed","children of the kingdom"),
   ("cockle","children of the wicked one"),("enemy","devil"),("harvest","end"),("reapers","angels")]
  (key.map Prod.fst).Nodup ∧ key.length = 7 ∧ ("reapers","angels") ∈ key ∧ "servants" ∉ key.map Prod.fst := by
  decide

/-! Mat.13.31 Mat.13.32 Mat.13.33 |  | How do the seed and leaven examples measure their results?
The mustard seed ends with branches large enough for birds. The leaven spreads through three measures of meal. One comparison concerns size and the other completeness. If each measure lies between empty and full, two fully affected measures cannot substitute for completeness in the third. -/
theorem smallBeginnings (a b c unit : Nat)
    (bounds : a ≤ unit ∧ b ≤ unit ∧ c ≤ unit) :
    a + b + c = 3 * unit ↔ a = unit ∧ b = unit ∧ c = unit := by
  omega

/-! Mat.13.44 Mat.13.45 Mat.13.46 |  | What do the finder and the merchant share despite buying different things?
The finder conceals the treasure again and buys the field. The merchant seeks pearls and buys one of great price. In both cases the sale of all precedes the purchase. The treasure itself is distinguished from the thing named as purchased in the first account. -/
theorem purchase :
    let purchases := [("treasure","field"),("pearl","pearl")]
  (purchases.filter (fun p => p.1 == p.2)).map Prod.snd = ["pearl"] ∧ "treasure" ∉ purchases.map Prod.snd := by
  decide

/-! Mat.13.47 Mat.13.48 Mat.13.49 Mat.13.50 |  | What becomes of every fish when the full net is drawn to shore?
The net gathers all kinds. Sorting on shore puts the good into vessels and discards the bad. The explanation applies separation to the angels at the end. For any list of catches the two counts exhaust the original net, and no entry passes both tests. This also counts repeated fish of the same kind separately. -/
theorem net (Fish : Type)
    (haul : List Fish)
    (good : Fish → Bool) :
    let kept := haul.filter good
  let rejected := haul.filter (fun f => !good f)
  kept.length + rejected.length = haul.length ∧ ∀ f ∈ kept, f ∉ rejected := by
  constructor
  · induction haul with
    | nil => rfl
    | cons f fs ih =>
      cases h : good f <;> simp [h] <;> omega
  · intro f hk hr
    have yes := (List.mem_filter.mp hk).2
    have no := (List.mem_filter.mp hr).2
    simp [yes] at no

/-! Mat.13.51 Mat.13.52 Mat.13.53 |  | What two sources does the instructed scribe draw from?
After the disciples answer that they understand, the householder brings forth both new things and old. Jesus then leaves. A selection restricted to either age alone cannot exhibit both sides of the comparison if the categories are disjoint. -/
theorem treasury (new old brought : Nat → Prop)
    (apart : ∀ i, new i → ¬ old i)
    (one : ∃ i, new i ∧ brought i)
    (two : ∃ i, old i ∧ brought i) : ∃ i j, brought i ∧ brought j ∧ i ≠ j := by
  obtain ⟨i,a,b⟩ := one
  obtain ⟨j,c,d⟩ := two
  exact ⟨i,j,b,d,fun e => apart j (e ▸ a) c⟩

/-! Mat.13.53 Mat.13.54 Mat.13.55 Mat.13.56 Mat.13.57 Mat.13.58 | mary jesus james-g2385i joses-g2500g simon-g4613h jude james james-g2385h joseph-g2501g peter simon-g4613g judas-g2455g | Which James, Joseph and Simon occur in the questions about Jesus’ household?
At home Jesus teaches and meets unbelief. The speakers identify Mary, name four brethren and mention sisters without numbering them. The directory distinguishes the household names from the two Jameses of the Twelve, Joseph the husband of Mary, and both apostolic Simons. The proof checks the directory convention and leaves the precise kinship question open. -/
theorem home (mother : Talmud.Person → Talmud.Person → Prop)
    (known : mother Catalog.mary Catalog.jesus) :
    let named := [Catalog.«james-g2385i»,Catalog.«joses-g2500g»,Catalog.«simon-g4613h»,Catalog.jude]
  let similar := [Catalog.james,Catalog.«james-g2385h»,Catalog.«joseph-g2501g»,Catalog.peter,Catalog.«simon-g4613g»,Catalog.«judas-g2455g»]
  mother Catalog.mary Catalog.jesus ∧ named.length = 4 ∧ named.Nodup ∧ named.any similar.contains = false := by
  exact ⟨known,rfl,by decide,by decide⟩

end Bible.MatthewSigns
