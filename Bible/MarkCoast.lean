import Bible.Catalog

namespace Bible.MarkCoast

/-! Mrk.7.1 Mrk.7.2 Mrk.7.3 Mrk.7.4 Mrk.7.5 Mrk.7.8 | pharisee jerusalem judah | What do the Pharisees distinguish when they ask about unwashed hands?
The question from Jerusalem concerns eating bread. The description associates this practice with the Jews and then lists cups, pots, brazen vessels and beds. The reply mentions pots and cups again. Finding these two in the list of objects does not make the original complaint about dishes. -/
theorem washing (askFrom : Catalog.Entry → Catalog.Entry → Prop)
    (practice : Talmud.Person → Prop)
    (origin : askFrom Catalog.pharisee Catalog.jerusalem)
    (context : practice Catalog.judah) :
    let objects := ["cups","pots","brazen vessels","beds"]
  let repeated := ["pots","cups"]
  askFrom Catalog.pharisee Catalog.jerusalem ∧ practice Catalog.judah ∧ objects.filter repeated.contains = repeated.reverse ∧
  objects.filter (fun x => !repeated.contains x) = ["brazen vessels","beds"] ∧ "hands" ∉ objects := by
  exact ⟨origin,context,by decide,by decide,by decide⟩

/-! Mrk.7.5 Mrk.7.6 Mrk.7.7 Mrk.7.8 Mrk.7.9 | isaiah | How does the appeal to Isaias bear on outward observance?
A question about the tradition of the ancients receives an answer distinguishing the lips from the heart. One case of verbal honour with a distant heart defeats the rule that outward teaching of precepts alone ensures inward fidelity. -/
theorem lips (quotes : Talmud.Person → Prop)
    (lips near teaches : Nat → Prop)
    (cited : quotes Catalog.isaiah)
    (charge : ∃ p, lips p ∧ teaches p ∧ ¬ near p) :
    quotes Catalog.isaiah ∧ ¬ (∀ p, lips p → teaches p → near p) := by
  grind

/-! Mrk.7.9 Mrk.7.10 Mrk.7.11 Mrk.7.12 Mrk.7.13 Mat.27.6 | moses corban-gift corban | What conflict arises when “Corban” bars help for a parent?
The command attributed to Moses requires honour. In this case read it as requiring help. The disputed tradition blocks help after a declaration of a gift. In Matthew the related term refers to the treasury. Keeping the two uses apart makes the prohibition on help a consequence of the disputed rule alone. -/
theorem gift (requires : Talmud.Person → Prop)
    (declares : Catalog.Entry → Prop)
    (helps : Prop)
    (command : requires Catalog.moses)
    (duty : requires Catalog.moses → helps)
    (custom : declares Catalog.«corban-gift» → ¬ helps) :
    Catalog.«corban-gift» ≠ Catalog.corban ∧ ¬ declares Catalog.«corban-gift» := by
  exact ⟨by decide,fun h => custom h (duty command)⟩

/-! Mrk.7.14 Mrk.7.15 Mrk.7.16 Mrk.7.17 Mrk.7.18 Mrk.7.19 Mrk.7.20 |  | What inference does the explanation in the house draw from the course of food?
The public saying is explained to the disciples by tracing what is eaten to the belly. Grant the distinction that what enters along this route does not enter the heart and the proposed defilement from that food would require that route to the heart. The conclusion concerns that proposed mechanism. -/
theorem inside (food reachesHeart defilesByEntry : Nat → Prop)
    (route : ∀ x, food x → ¬ reachesHeart x)
    (test : ∀ x, defilesByEntry x → reachesHeart x) : ∀ x, food x → ¬ defilesByEntry x := by
  grind

/-! Mrk.7.20 Mrk.7.21 Mrk.7.22 Mrk.7.23 |  | Which part of the explanation connects the catalogue of wrongs to defilement?
The first verse of the list names four things and the second adds nine, ending with foolishness. The closing assertion applies both origin within and the defiling effect to each. The count follows the English grouping of evil thoughts and an evil eye as single entries. -/
theorem list (within defiles : String → Prop)
    (allEvil : ∀ x, within x → defiles x)
    (last : within "foolishness") :
    let first := ["evil thoughts","adulteries","fornications","murders"]
  let rest := ["thefts","covetousness","wickedness","deceit","lasciviousness","an evil eye","blasphemy","pride","foolishness"]
  (first ++ rest).length = 13 ∧ (first ++ rest).getLast? = some "foolishness" ∧ defiles "foolishness" := by
  exact ⟨rfl,rfl,allEvil _ last⟩

/-! Mrk.7.24 Mrk.7.25 Mrk.7.26 | jesus tyre sidon syrophoenician-mother gentile syria tyre-daughter | How does the visit on the coast become known?
Jesus enters a house near Tyre and Sidon intending privacy. A mother who has heard of him comes on behalf of her daughter. Mark describes her as a Gentile and Syrophenician by birth. The regional link for her origin is distinct from the two towns locating the visit. -/
theorem house (coast : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (group origin : Talmud.Person → Catalog.Entry)
    (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (place : coast Catalog.jesus Catalog.tyre Catalog.sidon)
    (description : group Catalog.«syrophoenician-mother» = Catalog.gentile ∧ origin Catalog.«syrophoenician-mother» = Catalog.syria)
    (visit : asks Catalog.«syrophoenician-mother» Catalog.jesus Catalog.«tyre-daughter») :
    coast Catalog.jesus Catalog.tyre Catalog.sidon ∧ ∃ p, group p = Catalog.gentile ∧ origin p = Catalog.syria ∧ asks p Catalog.jesus Catalog.«tyre-daughter» := by
  exact ⟨place,_,description.1,description.2,visit⟩

/-! Mrk.7.27 Mrk.7.28 Mrk.7.29 Mrk.7.30 | tyre-daughter jesus syrophoenician-mother | How can the answer about crumbs preserve priority for the children?
The children receive the bread first. Crumbs from their meal can reach the whelps while the meal is still in progress. Jesus sends the mother home with a report about her daughter. The time of the mother’s discovery is later than the event reported to her. -/
theorem crumbs (serving falling finish : Nat)
    (reports : Talmud.Person → Talmud.Person → Nat)
    (free home : Talmud.Person → Nat)
    (table : serving < falling ∧ falling < finish)
    (news : free Catalog.«tyre-daughter» ≤ reports Catalog.jesus Catalog.«syrophoenician-mother»)
    (visit : reports Catalog.jesus Catalog.«syrophoenician-mother» < home Catalog.«syrophoenician-mother») :
    (∃ t, serving < t ∧ t < finish) ∧ free Catalog.«tyre-daughter» < home Catalog.«syrophoenician-mother» := by
  exact ⟨⟨_,table⟩,Nat.lt_of_le_of_lt news visit⟩

/-! Mrk.7.31 Mrk.7.32 Mrk.7.33 Mrk.7.34 Mrk.7.35 | jesus tyre sidon chinnereth man-decapolis decapolis | What two changes follow the journey by way of Sidon?
Jesus leaves Tyre, comes by Sidon to the Sea of Galilee and passes through the Decapolis region. A man is brought to him. Taking him apart precedes the command to open. Mark reports the opening of his ears and release of his tongue separately. -/
theorem route (goes : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (meets : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (hears speaks : Talmud.Person → Prop)
    (first : goes Catalog.jesus Catalog.tyre Catalog.sidon)
    (next : goes Catalog.jesus Catalog.sidon Catalog.chinnereth)
    (coast : meets Catalog.jesus Catalog.«man-decapolis» Catalog.decapolis)
    (answer : hears Catalog.«man-decapolis» ∧ speaks Catalog.«man-decapolis») :
    (∃ via, goes Catalog.jesus Catalog.tyre via ∧ goes Catalog.jesus via Catalog.chinnereth) ∧ ∃ p, meets Catalog.jesus p Catalog.decapolis ∧ hears p ∧ speaks p := by
  exact ⟨⟨_,first,next⟩,_,coast,answer⟩

/-! Mrk.7.35 Mrk.7.36 Mrk.7.37 |  | Did a stronger charge of silence reduce the report?
The newly restored speech of the man and the spreading speech of the witnesses are different observations. The more they were charged, the more they published. Any pair of occasions with both increases contradicts a proposed inverse relation between the strength of the charge and the report. -/
theorem telling (charge report : Nat → Nat)
    (more : ∃ i j, charge i < charge j ∧ report i < report j) :
    ¬ ∀ i j, charge i ≤ charge j → report j ≤ report i := by
  obtain ⟨i,j,h,k⟩ := more
  exact fun rule => Nat.not_le_of_gt k (rule _ _ (Nat.le_of_lt h))

/-! Mrk.8.1 Mrk.8.2 Mrk.8.3 Mrk.8.4 Mrk.8.5 | jesus | What risk does the proposed dismissal create before the second feeding?
The crowd has stayed three days. Jesus considers sending people away fasting and mentions those from afar. With even one traveller subject to the predicted danger, a guarantee of safe return for everyone is inconsistent with such a dismissal. Counting seven loaves answers a different question. -/
theorem distance (dismiss : Talmud.Person → Prop)
    (distant faint : Nat → Prop)
    (someFar : ∃ p, distant p)
    (danger : ∀ p, distant p → dismiss Catalog.jesus → faint p) :
    ((∀ p, ¬ faint p) → ¬ dismiss Catalog.jesus) ∧ (dismiss Catalog.jesus → ∃ p, faint p) := by
  obtain ⟨p,h⟩ := someFar
  exact ⟨fun all d => all _ (danger _ h d),fun d => ⟨p,danger _ h d⟩⟩

/-! Mrk.8.5 Mrk.8.6 Mrk.8.7 | jesus | Where do the five editions place the instruction to sit on the ground?
All five versions describe the seven loaves. In verse 6 the English reader starts with Jesus taking them. The other four include the instruction to sit on the ground before the bread is broken. An empty entry here means the clause is absent in this edition of that verse. -/
theorem ground (takes : Talmud.Person → Nat)
    (loaves : takes Catalog.jesus = 7) :
    let text : List (Option String × String) := [(none,"seven loaves"),(some "super terram","septem panes"),
   (some "per terra","sette pani"),(some "на землю","семь хлебов"),(some "επι της γης","επτα αρτους")]
  takes Catalog.jesus = 7 ∧ (text.filterMap Prod.fst).length = 4 ∧ text.map Prod.snd = ["seven loaves","septem panes","sette pani","семь хлебов","επτα αρτους"] := by
  exact ⟨loaves,rfl,rfl⟩

/-! Mrk.8.6 Mrk.8.7 Mrk.8.8 Mrk.8.9 Mrk.8.10 | jesus magadan | What happens after the seven baskets are collected?
Jesus distributes bread by the disciples and adds the little fishes. The people eat, the fragments are collected and about four thousand are dismissed. Mark then gives a sailing to Dalmanutha. The seven baskets are a count of containers after the meal and supply no count for the fishes. -/
theorem afterMeal (gives sails : Talmud.Person → Nat)
    (arrives : Talmud.Person → Catalog.Entry → Nat)
    (gather dismiss : Nat)
    (food : gives Catalog.jesus < gather)
    (order : gather ≤ dismiss ∧ dismiss ≤ sails Catalog.jesus)
    (route : sails Catalog.jesus < arrives Catalog.jesus Catalog.magadan) :
    gives Catalog.jesus < dismiss ∧ gather < arrives Catalog.jesus Catalog.magadan := by
  grind

/-! Mrk.8.10 Mrk.8.11 Mrk.8.12 Mrk.8.13 | jesus magadan pharisee | How many movements by ship surround the demand for a sign?
The landing at Dalmanutha is followed by a demand from the Pharisees for a sign from heaven. Jesus refuses the request and boards again for the opposite side. The two embarkations are separated by the exchange even if it occupies little time. -/
theorem sign (first next : Talmud.Person → Nat)
    (land : Talmud.Person → Catalog.Entry → Nat)
    (test : Catalog.Entry → Nat)
    (reach : first Catalog.jesus < land Catalog.jesus Catalog.magadan)
    (ask : land Catalog.jesus Catalog.magadan ≤ test Catalog.pharisee)
    (leave : test Catalog.pharisee < next Catalog.jesus) :
    first Catalog.jesus + 2 ≤ next Catalog.jesus := by
  grind

/-! Mrk.8.14 Mrk.8.15 Mrk.8.16 Mrk.8.17 Mrk.8.18 | jesus pharisee herod | Is the concern aboard the boat a literal absence of every loaf?
The narrator reports one loaf. Jesus warns of the leaven of the Pharisees and of Herod. His hearers speak of having no bread. A strict zero count conflicts with the inventory, leaving room for a sense of insufficiency. The two sources in the warning are different from the stock on board. -/
theorem leaven (warnsGroup : Talmud.Person → Catalog.Entry → Prop)
    (warnsPerson : Talmud.Person → Talmud.Person → Prop)
    (loaves : Nat)
    (stock : loaves = 1)
    (two : warnsGroup Catalog.jesus Catalog.pharisee ∧ warnsPerson Catalog.jesus Catalog.herod) :
    warnsGroup Catalog.jesus Catalog.pharisee ∧ warnsPerson Catalog.jesus Catalog.herod ∧ loaves ≠ 0 ∧ loaves < 2 := by
  exact ⟨two.1,two.2,by omega,by omega⟩

/-! Mrk.8.17 Mrk.8.18 Mrk.8.19 Mrk.8.20 Mrk.8.21 Mrk.6.41 Mrk.6.42 Mrk.6.43 Mrk.6.44 Mrk.8.5 Mrk.8.8 Mrk.8.9 | jesus | Do more initial loaves predict either more diners or more baskets in Jesus’ questions?
The questions recall five loaves, five thousand and twelve baskets, then seven loaves, four thousand and seven baskets. Both orders are reversed when the initial loaves increase. The comparison uses the counts as recalled and need not assume both types of basket hold the same volume. -/
theorem remember (recalls : Talmud.Person → Nat → Nat × Nat)
    (one : recalls Catalog.jesus 5 = (5000,12))
    (two : recalls Catalog.jesus 7 = (4000,7)) :
    ∃ a b, a < b ∧ (recalls Catalog.jesus b).1 < (recalls Catalog.jesus a).1 ∧ (recalls Catalog.jesus b).2 < (recalls Catalog.jesus a).2 := by
  refine ⟨5,7,?_⟩
  rw [one,two]
  decide

/-! Mrk.8.22 Mrk.8.23 Mrk.8.24 Mrk.8.25 Mrk.8.26 | man-bethsaida bethsaida | How many stages of sight are distinguished outside Bethsaida?
Led out of the town, the man first sees men like walking trees. A second laying on of hands is followed by clear sight and the instruction to go home. The first report supplies a time when some sight is present but the later clarity is absent. -/
theorem stages (fromTown : Talmud.Person → Catalog.Entry)
    (sees clear : Talmud.Person → Nat → Prop)
    (first second : Nat)
    (place : fromTown Catalog.«man-bethsaida» = Catalog.bethsaida)
    (trees : sees Catalog.«man-bethsaida» first ∧ ¬ clear Catalog.«man-bethsaida» first)
    (again : clear Catalog.«man-bethsaida» second) :
    ∃ p, fromTown p = Catalog.bethsaida ∧ first ≠ second ∧ sees p first ∧ ¬ clear p first := by
  exact ⟨_,place,fun h => trees.2 (h.symm ▸ again),trees⟩

/-! Mrk.8.27 Mrk.8.28 Mrk.8.29 Mrk.8.30 | jesus caesarea-philippi peter john elijah | How does Peter’s answer differ from the reported opinions near Caesarea Philippi?
Jesus first asks for what others say. John, Elias and a prophet are among those opinions. He then asks the disciples themselves. Peter identifies the speaker as Christ and receives a restriction on telling others. In the index neither named candidate is the person Peter addresses. -/
theorem answer (whereAsked : Talmud.Person → Catalog.Entry)
    (confesses : Talmud.Person → Talmud.Person → Prop)
    (place : whereAsked Catalog.jesus = Catalog.«caesarea-philippi»)
    (word : confesses Catalog.peter Catalog.jesus) :
    ∃ p, whereAsked p = Catalog.«caesarea-philippi» ∧ confesses Catalog.peter p ∧ p ∉ [Catalog.john,Catalog.elijah] := by
  exact ⟨Catalog.jesus,place,word,by decide⟩

/-! Mrk.8.29 Mrk.8.30 Mrk.8.31 Mrk.8.32 Mrk.8.33 | peter jesus | Does Peter’s confession imply assent to the announced course of suffering?
Jesus speaks openly of rejection, death and rising. Peter takes him aside to rebuke him and is rebuked in turn. The same speaker can make the confession and resist what follows. The two rebukes have opposite directions. -/
theorem rebukes (confesses rebukes : Talmud.Person → Talmud.Person → Prop)
    (answer : confesses Catalog.peter Catalog.jesus)
    (first : rebukes Catalog.peter Catalog.jesus)
    (response : rebukes Catalog.jesus Catalog.peter) :
    rebukes Catalog.jesus Catalog.peter ∧ ¬ (∀ p, confesses p Catalog.jesus → ¬ rebukes p Catalog.jesus) := by
  grind

/-! Mrk.8.34 Mrk.8.35 Mrk.8.36 Mrk.8.37 |  | Why distinguish seeking to save life from saving it in the concluding sense?
Following requires self-denial and taking up the cross. The promise concerns loss for the sake of Jesus and the gospel. A resolve to keep one’s life at all costs is assigned the opposite outcome. Even gaining the world fails as an exchange if that loss cannot be repaired. -/
theorem exchange (clings givesForGospel saved gainsWorld recovers : Prop)
    (keep : clings → ¬ saved)
    (lose : givesForGospel → saved)
    (price : gainsWorld ∧ ¬ saved → ¬ recovers) :
    clings → ¬ givesForGospel ∧ (gainsWorld → ¬ recovers) := by
  grind

/-! Mrk.8.38 Mrk.8.39 |  | What is the scope of the promise about seeing the kingdom in power?
The warning about shame is conditional. The next saying promises that some standing there will see the kingdom before death. The latter needs a witness among the listeners. It does not identify every listener with that witness. -/
theorem listeners (ashamed refused sees present : Nat → Prop)
    (warning : ∀ p, ashamed p → refused p)
    (promise : ∃ p, present p ∧ sees p) :
    ∃ p, present p ∧ sees p ∧ (¬ refused p → ¬ ashamed p) := by
  obtain ⟨p,h,k⟩ := promise
  exact ⟨p,h,k,fun f a => f (warning _ a)⟩

end Bible.MarkCoast
