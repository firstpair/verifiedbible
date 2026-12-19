import Bible.Catalog

namespace Bible.JobPetition

/-! Job.10.1 Job.10.2 Job.10.3 Job.10.4 Job.10.5 Job.10.6 Job.10.7 |  | What distinction underlies the request for reasons before condemnation?
Job asks to be told why he is judged. He questions whether God needs a human investigation to discover what happened. If a search for information requires a lack of knowledge, accepting prior knowledge rules out that particular purpose for the inquiry. -/
theorem whyInquire (knows searches judges needInfo : Prop)
    (discovery : searches → needInfo)
    (prior : knows → ¬ needInfo)
    (complaint : knows ∧ judges) : judges ∧ ¬ searches := by
  grind

/-! Job.10.8 Job.10.9 Job.10.10 Job.10.11 Job.10.12 Job.10.13 |  | Why is sudden destruction puzzling to someone who remembers being fashioned from clay?
The images move from clay and curdling to bones, skin and continuing preservation. If Job were now cast down by the same hands, it would be a mistake to infer from earlier preservation a guarantee of perpetual safety. -/
theorem formedAndKept (formed kept destroys : Nat → Prop)
    (early : formed 0 ∧ kept 1)
    (later : destroys 2)
    (incompatible : ∀ t, destroys t → ¬ kept t) :
    ¬ ∀ s t, formed s → kept t → ∀ u, t ≤ u → kept u := by
  exact fun h => incompatible 2 later (h 0 1 early.1 early.2 2 (by decide))

/-! Job.10.13 Job.10.14 Job.10.15 Job.10.16 Job.10.17 |  | Does Job see a way to lift his head under either verdict?
He anticipates woe if guilty and continuing humiliation even if just. He also distinguishes an hour’s reprieve from cleansing. If the two verdicts exhaust the case and woe prevents lifting his head, the same result follows either way. -/
theorem twoCases (guilty just woe liftsHead : Prop)
    (casesGiven : guilty ∨ just)
    (first : guilty → woe)
    (second : just → ¬ liftsHead)
    (burden : woe → ¬ liftsHead) : ¬ liftsHead := by
  grind

/-! Job.10.18 Job.10.19 Job.10.20 Job.10.21 Job.10.22 Job.3.11 Job.3.12 Job.3.13 |  | How does the wish for no interval between womb and grave differ from the request he makes now?
Job first imagines a direct passage to the grave. Now he asks for a little time to lament before an irreversible departure. A positive interval for lament cannot fit the earlier zero-duration alternative. -/
theorem briefInterval (birth lament burial : Nat)
    (life : birth ≤ lament)
    (room : lament < burial) : birth ≠ burial ∧ 0 < burial - birth := by
  omega

/-! Job.11.1 Job.11.2 Job.11.3 Job.11.4 Job.11.5 Job.11.6 | job zophar | How far does Sophar go beyond objecting to the length of Job’s speech?
He challenges the claim of purity and declares that the penalty exacted is less than deserved. Even if what was exacted were zero, the proposed strict inequality assigns positive desert. This is Sophar’s assessment in the dispute. -/
theorem assessedPenalty (exactPenalty : Talmud.Person → Nat)
    (assessment : Talmud.Person → Talmud.Person → Nat)
    (claim : exactPenalty Catalog.job < assessment Catalog.zophar Catalog.job) :
    0 < assessment Catalog.zophar Catalog.job ∧ exactPenalty Catalog.job + 1 ≤ assessment Catalog.zophar Catalog.job := by
  omega

/-! Job.11.7 Job.11.8 Job.11.9 Job.11.10 Job.11.11 Job.11.12 |  | Why does measuring the earth and sea still fall short in Sophar’s comparison?
He places the object of inquiry beyond the height and depth, length and breadth of the measured world. Even if a survey covers all the earth and sea, exceeding both of those bounds puts complete comprehension beyond that survey. -/
theorem seaAsMeasure (earth sea requiredLength requiredWidth : Nat)
    (length : earth < requiredLength)
    (width : sea < requiredWidth) :
    ¬ (requiredLength ≤ earth ∨ requiredWidth ≤ sea) ∧ earth + sea + 2 ≤ requiredLength + requiredWidth := by
  omega

/-! Job.11.13 Job.11.14 Job.11.15 Job.11.16 Job.11.17 Job.11.18 Job.11.19 Job.11.20 |  | What is the full condition for remembering affliction like water that has passed away?
Sophar pairs removal of injustice from the hand with its exclusion from the dwelling. He promises freedom from fear, fading memory of sorrow and secure rest. If fear remains under this promise, one of the two conditions must be questioned. -/
theorem watersPassed (handClear houseClear steady fades rests fears : Prop)
    (promise : handClear → houseClear → steady ∧ fades ∧ rests)
    (security : steady → ¬ fears) :
    (handClear ∧ houseClear → fades ∧ rests) ∧ (fears → ¬ handClear ∨ ¬ houseClear) := by
  grind

/-! Job.12.1 Job.12.2 Job.12.3 Job.12.4 Job.12.5 Job.12.11 Job.12.12 | job eliphaz-h0464h bildad zophar | What is Job’s objection to treating the friends as the exclusive possessors of wisdom?
He claims understanding of the same things even though they mock him. The ear’s ability to test words and the palate’s ability to test food introduce standards for a hearer. One informed person outside the three is enough to break the monopoly. -/
theorem sharedUnderstanding (understands : Talmud.Person → Prop)
    (answer : understands Catalog.job) :
    ¬ ∀ x, understands x → x ∈ [Catalog.«eliphaz-h0464h»,Catalog.bildad,Catalog.zophar] := by
  intro h
  have outside : Catalog.job ∉ [Catalog.«eliphaz-h0464h»,Catalog.bildad,Catalog.zophar] := by decide
  exact outside (h _ answer)

/-! Job.12.4 Job.12.5 Job.12.6 Job.12.7 Job.12.8 Job.12.9 Job.12.10 Job.8.22 |  | Which examples challenge Baldad’s prediction about the homes of the wicked?
Job points to prosperous robbers alongside a just person who is mocked. If a robber’s dwelling can presently abound, the prediction of its fall cannot be applied as a universal description of present conditions. The response also appeals to living creatures as witnesses to common dependence. -/
theorem robbers (robber wicked prospers : Nat → Prop)
    (classification : ∀ x, robber x → wicked x)
    (observation : ∃ x, robber x ∧ prospers x) : ¬ ∀ x, wicked x → ¬ prospers x := by
  obtain ⟨x,r,p⟩ := observation
  exact fun h => h x (classification x r) p

/-! Job.12.7 Job.12.8 Job.12.9 Job.12.10 Job.12.13 Job.12.14 Job.12.15 Job.12.16 |  | What does the appeal to fish and birds add to the claim about the hand of the Lord?
The list calls on witnesses in sea, air and on earth before asserting dependence of all living things. The statement applies to a fish and a bird by the same rule and gives no ground for exempting either habitat. -/
theorem earthAndFish (lives sustained : String → Prop)
    (rule : ∀ x, lives x → sustained x)
    (sea : lives "fish")
    (air : lives "bird")
    (field : lives "beast") : ∀ x ∈ ["fish","bird","beast"], sustained x := by
  intro x hx
  apply rule
  simp at hx
  grind

/-! Job.12.13 Job.12.14 Job.12.15 Job.12.16 |  | Why can no human builder or keeper of a gate undo the acts in these examples?
What God tears down cannot be rebuilt by a person, and what he closes cannot be opened. Water too has two extremes, drought when withheld and devastation when released. An open, rebuilt place spared both outcomes excludes all four conditions under the stated rules. -/
theorem twoExtremes (torn shut rebuilt opened withheld released dry flooded : Prop)
    (building : torn → ¬ rebuilt)
    (gate : shut → ¬ opened)
    (drought : withheld → dry)
    (deluge : released → flooded) :
    rebuilt ∧ opened ∧ ¬ dry ∧ ¬ flooded → ¬ (torn ∨ shut ∨ withheld ∨ released) := by
  grind

/-! Job.12.16 Job.12.17 Job.12.18 Job.12.19 Job.12.20 Job.12.21 Job.12.22 |  | Does holding an office guarantee keeping its distinguishing capacity?
Counsellors lose judgment, kings lose freedom, priests lose glory and elders lose learning. Exposure of hidden things reaches the ranks normally trusted to know. If one such elder loses his learning while still old, age alone cannot suffice for wisdom at every time. -/
theorem office (old wise : Nat → Prop)
    (loss : ∃ t, old t ∧ ¬ wise t) : ¬ ∀ t, old t → wise t := by
  obtain ⟨t,o,n⟩ := loss
  exact fun h => n (h _ o)

/-! Job.12.23 Job.12.24 Job.12.25 |  | Does the fall of a nation end the sequence of changes in its condition?
The speech places restoration after overthrow, even while princes wander without direction. With the nation identified through all three stages, its recovery refutes a permanent-decline rule. -/
theorem restoredNations (stands : Nat → Prop)
    (growth fall recovery : Nat)
    (events : stands growth ∧ ¬ stands fall ∧ stands recovery)
    (order : growth < fall ∧ fall < recovery) : ¬ ∀ t, ¬ stands t → ∀ u, t < u → ¬ stands u := by
  exact fun h => h _ events.2.1 _ order.2 events.2.2

/-! Job.13.1 Job.13.2 Job.13.3 Job.13.4 Job.13.5 Job.13.6 |  | Does knowing the same facts as the friends require accepting their interpretation?
Job claims to have seen, heard and understood the same matters. He nevertheless calls their conclusions false and asks to argue directly with God. Equal access to a report is compatible with opposite judgments of it. -/
theorem changeOfCourt :
    ∃ heard agrees : Bool → Prop, (∀ x, heard x) ∧ agrees true ∧ ¬ agrees false ∧ ¬ (∀ x y, heard x → heard y → (agrees x ↔ agrees y)) := by
  exact ⟨fun _ => True,fun x => x = true,fun _ => trivial,rfl,by decide,fun h => Bool.false_ne_true ((h true false trivial trivial).mp rfl)⟩

/-! Job.13.7 Job.13.8 Job.13.9 Job.13.10 Job.13.11 Job.13.12 |  | Why does Job think a deceitful defence of God will fail?
The friends cannot conceal the very favouritism they would practise in God’s cause. A judge who sees that partiality and rebukes it turns a proposed defence into a reason to censure the defenders. -/
theorem secretPartiality (partiality seen rebuked pleases : Prop)
    (knowledge : partiality → seen)
    (response : partiality → seen → rebuked)
    (displeasure : rebuked → ¬ pleases) : pleases → ¬ partiality := by
  grind

/-! Job.13.13 Job.13.14 Job.13.15 Job.13.16 Job.13.17 Job.13.18 Job.13.19 | job | Does trust rule out pleading one’s cause in Job’s speech?
In asking for silence Job accepts the risk of speaking and professes continued trust even at risk of death. He then states confidence in the outcome and challenges an opponent to appear. A trusting speaker who also pleads supplies the counterexample. -/
theorem trustAndChallenge (trusts pleads ready : Talmud.Person → Prop)
    (faith : trusts Catalog.job)
    (challenge : pleads Catalog.job ∧ ready Catalog.job) :
    ¬ ∀ p, trusts p → ready p → ¬ pleads p := by
  exact fun h => h _ faith challenge.2 challenge.1

/-! Job.13.20 Job.13.21 Job.13.22 Job.13.23 Job.13.24 Job.9.34 Job.9.35 |  | Which two preliminary requests govern the two possible orders of speaking?
Job asks for the hand to be withdrawn and terror removed. Then either he will answer a call or initiate the exchange himself. Reversing the order leaves the prerequisites unchanged in the proposed arrangement. -/
theorem twoRequests (handAway unafraid responds initiates : Prop)
    (one : responds → handAway ∧ unafraid)
    (two : initiates → handAway ∧ unafraid) :
    ¬ handAway ∨ ¬ unafraid → ¬ (responds ∨ initiates) := by
  grind

/-! Job.13.23 Job.13.24 Job.13.25 Job.13.26 Job.13.27 Job.13.28 Job.14.1 Job.14.2 Job.14.3 |  | Why does Job compare the person under surveillance to a leaf and a worn garment?
He asks to be told the offences while describing feet in stocks and each step observed. The shadow and flower that follow stress the short duration of the life examined. If all steps are seen, brevity alone leaves no unobserved step. -/
theorem leafAndStocks (steps : Nat)
    (observed : Nat → Prop)
    (watch : ∀ i, i < steps → observed i) : ¬ ∃ i, i < steps ∧ ¬ observed i := by
  exact fun ⟨i,h,n⟩ => n (watch i h)

/-! Job.14.1 Job.14.2 Job.14.3 Job.14.4 Job.14.5 Job.14.6 |  | How much rest can the hireling receive without passing his appointed bound?
The complaint joins the brevity of life to a fixed limit and asks for a respite before the end. With the current day inside the limit, a proposed interval fits exactly when it is no longer than the remaining time. -/
theorem fixedLimit (today limit rest : Nat)
    (bounded : today ≤ limit) : today + rest ≤ limit ↔ rest ≤ limit - today := by
  omega

/-! Job.14.4 Job.14.13 Job.14.14 Job.14.15 Job.14.16 Job.14.17 |  | Does keeping a record of offences require that every counted offence remain uncured?
The speaker asks who can cleanse and hopes to be remembered at a set time. He pairs numbered steps and sealed offences with a plea for pardon and the language of healing. A recorded but forgiven offence is consistent with retaining a count. -/
theorem countAndForgive :
    ∃ counted forgiven : Nat → Prop, counted 1 ∧ forgiven 1 ∧ (∀ x, forgiven x → counted x) ∧ ¬ (∀ x, counted x → ¬ forgiven x) := by
  exact ⟨fun x => x = 1,fun x => x = 1,rfl,rfl,fun _ h => h,fun h => h 1 rfl rfl⟩

/-! Job.14.7 Job.14.8 Job.14.9 Job.14.10 Job.14.11 Job.14.12 Job.14.13 Job.14.14 Job.14.15 |  | Can the hope of a cut tree settle the question about a human return?
The tree sprouts when water reaches the root. The next image is a sea emptied and a river dried up. The question about a later call to a human remains open at this point. One growing tree cannot support a universal rule of immediate revival. -/
theorem scentOfWater (cut revives : Bool → Prop)
    (tree : cut true ∧ revives true)
    (human : cut false ∧ ¬ revives false) :
    ¬ (∀ a b, cut a → cut b → (revives a ↔ revives b)) := by
  exact fun rule => human.2 ((rule _ _ tree.1 human.1).mp tree.2)

/-! Job.14.18 Job.14.19 Job.14.20 Job.14.21 Job.14.22 |  | How can repeated small losses remove what looked permanent?
Rock and mountain yield to water little by little. The speech then turns to the human who is sent away and no longer learns how the children fare. For a fixed initial height, removing one unit in each of enough successive stages leaves nothing. -/
theorem erosion (stone stages : Nat)
    (positive : 0 < stone)
    (enough : stone ≤ stages) :
    stone - stages = 0 ∧ (∀ earlier, earlier < stone → 0 < stone - earlier) ∧ 0 < stages := by
  refine ⟨by omega,?_,by omega⟩
  intro earlier h
  omega

/-! Job.15.1 Job.15.2 Job.15.3 Job.15.4 Job.15.5 Job.15.6 Job.15.11 Job.15.12 Job.15.13 | eliphaz-h0464h teman job | Who does Eliphaz present as the source of the charge against Job?
The Themanite treats Job’s words as an obstacle to prayer and consolation. He says the incriminating testimony comes from Job’s own mouth. Recording the accuser and the claimed source separately prevents the two roles from being conflated. -/
theorem whoseWords (clan : Talmud.Person → Talmud.Person → Prop)
    (attributes : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (origin : clan Catalog.«eliphaz-h0464h» Catalog.teman)
    (charge : attributes Catalog.«eliphaz-h0464h» Catalog.job Catalog.job) :
    ∃ a b, clan a Catalog.teman ∧ attributes a b b ∧ a ≠ b := by
  exact ⟨_,_,origin,charge,by decide⟩

/-! Job.15.7 Job.15.8 Job.15.9 Job.15.10 Job.15.17 Job.15.18 Job.15.19 Job.12.1 Job.12.2 Job.12.3 |  | How can the friends and Job both deny that the other side has superior knowledge?
Job says he knows what they know. Eliphaz asks what Job knows that they do not and appeals to aged witnesses. Taken as mutual inclusions of known matters, the challenges give equality of scope while leaving disagreements in judgment possible. -/
theorem mutualKnowledge (jobKnows friendsKnow : Nat → Prop)
    (job : ∀ x, friendsKnow x → jobKnows x)
    (friends : ∀ x, jobKnows x → friendsKnow x) : ∀ x, jobKnows x ↔ friendsKnow x := by
  exact fun x => ⟨friends x,job x⟩

/-! Job.15.14 Job.15.15 Job.15.16 Job.4.17 Job.4.18 Job.4.19 | job eliphaz-h0464h | Why does a general charge of human impurity fail to single out Job?
Eliphaz repeats the contrast between mortals and the heavens. If the proposed limitation applies to everyone born of a woman, it applies to the speaker as well as the person he addresses. Further evidence would be needed to rank their guilt. -/
theorem repeatedQuestion (born spotless : Talmud.Person → Prop)
    (rule : ∀ p, born p → ¬ spotless p)
    (both : born Catalog.job ∧ born Catalog.«eliphaz-h0464h») :
    ¬ spotless Catalog.job ∧ ¬ spotless Catalog.«eliphaz-h0464h» := by
  exact ⟨rule _ both.1,rule _ both.2⟩

/-! Job.15.20 Job.15.21 Job.15.22 Job.15.23 Job.15.24 |  | How can a tyrant hear the sound of danger at a time of peace?
Eliphaz says the wicked suspect betrayal even in peace and look for a sword while seeking bread. An expectation of violence can persist in the absence of actual fighting. That example distinguishes a report of fear from a report of an attack. -/
theorem dreadInPeace (peace fears battle : Nat → Prop)
    (tyrant : ∃ t, peace t ∧ fears t)
    (quiet : ∀ t, peace t → ¬ battle t) : ¬ ∀ t, fears t → battle t := by
  obtain ⟨t,p,f⟩ := tyrant
  exact fun h => quiet t p (h t f)

/-! Job.15.25 Job.15.26 Job.15.27 Job.15.28 Job.15.29 Job.15.30 Job.15.31 |  | Does moving into a city count as evidence that the occupant will keep it?
The defiant person is pictured as strong and well fed, then as occupying ruined houses with no enduring root. A present occupant who cannot keep his substance defeats an inference from present occupancy to permanent possession. -/
theorem unsettledPossession (holds : Nat → Prop)
    (now later : Nat)
    (present : holds now)
    (laterLoss : ¬ holds later)
    (order : now < later) : ¬ ∀ t, holds t → ∀ u, t ≤ u → holds u := by
  exact fun h => laterLoss (h now present later (Nat.le_of_lt order))

/-! Job.15.32 Job.15.33 Job.15.34 Job.15.35 |  | Which stage is lost when a vine is blasted in flower?
The early death is compared with a vine or olive losing its blossom before the expected fruit and with the barrenness of the corrupt household. If fruit requires reaching maturity, an end before then blocks the crop even after flowering. -/
theorem flowerAndFruit (flower loss maturity : Nat)
    (fruit : Prop)
    (buds : flower ≤ loss)
    (early : loss < maturity)
    (requirement : fruit → maturity ≤ loss) : flower < maturity ∧ ¬ fruit := by
  exact ⟨Nat.lt_of_le_of_lt buds early,fun h => Nat.not_le.mpr early (requirement h)⟩

/-! Job.16.1 Job.16.2 Job.16.3 Job.16.4 Job.16.5 Job.16.6 | eliphaz-h0464h job | What would change if Job and the comforters exchanged places?
Job says he too could use their words but imagines using speech to strengthen them instead. If useful comfort strengthens the afflicted person and their present words do not, mere ability to speak like them is insufficient for useful comfort. -/
theorem exchangedRoles (canSpeak strengthens comforts : Talmud.Person → Prop)
    (complaint : canSpeak Catalog.«eliphaz-h0464h» ∧ ¬ strengthens Catalog.«eliphaz-h0464h»)
    (alternative : canSpeak Catalog.job ∧ strengthens Catalog.job)
    (test : ∀ p, comforts p → strengthens p) :
    ¬ (∀ p, canSpeak p → comforts p) ∧ ∃ p, canSpeak p ∧ strengthens p := by
  exact ⟨fun h => complaint.2 (test _ (h _ complaint.1)),_,alternative⟩

/-! Job.16.7 Job.16.8 Job.16.9 |  | Can Job make the pain depart by deciding whether to speak?
He considers a complete pair of alternatives. Speaking leaves the pain in place, and so does silence. The bodily signs therefore remain whatever choice he makes about his reply. -/
theorem neitherChoice (speaks pain : Prop)
    (voice : speaks → pain)
    (quiet : ¬ speaks → pain) : pain := by
  exact Classical.byCases voice quiet

/-! Job.16.9 Job.16.10 Job.16.11 Job.16.12 Job.16.13 Job.16.14 Job.16.15 |  | Why does Job’s change from security to exposure fail to settle his guilt?
He reports being handed over to enemies, struck and treated as a target. He also calls a speaker against him false. The change establishes exposure to accusation, but a false witness among the accusers defeats any inference to universal reliability. -/
theorem accusers (attacks reliable : Nat → Prop)
    (witness : ∃ p, attacks p ∧ ¬ reliable p) : ¬ ∀ p, attacks p → reliable p := by
  obtain ⟨p,a,n⟩ := witness
  exact fun h => n (h _ a)

/-! Job.16.16 Job.16.17 Job.16.18 Job.16.19 Job.16.20 Job.16.21 |  | What does the appeal to a witness in heaven add to the signs of suffering?
Sackcloth, ashes and tears make suffering visible. Job denies wrongdoing and appeals to a witness who knows his conscience. If that witness knows the truth about his hands, visible misery cannot be the sole criterion of guilt on Job’s account. -/
theorem twoWitnesses (suffers guilty witnessClears : Prop)
    (signs : suffers)
    (testimony : witnessClears)
    (reliable : witnessClears → ¬ guilty) : ¬ (suffers → guilty) := by
  grind

/-! Job.16.22 Job.16.23 Job.17.1 Job.17.2 Job.17.3 |  | Why does the request for a hearing take on urgency at the chapter division?
Job asks to be judged as two human partners might be. He then describes an irreversible journey, shortened days and the grave. If access to the requested hearing ends on departure, every remaining opportunity is strictly earlier than that event. -/
theorem lastHearing (departure : Nat)
    (available : Nat → Prop)
    (limitTime : ∀ t, departure ≤ t → ¬ available t) : ¬ ∃ t, available t ∧ departure ≤ t := by
  exact fun ⟨t,h,p⟩ => limitTime t p h

/-! Job.17.3 Job.17.4 Job.17.5 Job.17.6 Job.17.7 Job.17.8 Job.17.9 Job.17.10 |  | Does the shock of seeing Job as a byword imply abandonment of the just path?
Job’s opponents lack understanding and his own condition provokes astonishment. Yet he says the just continue on their path and clean hands grow stronger. On this account astonishment coexists with perseverance. -/
theorem responseOfTheJust (just shocked continues clean grows : Prop)
    (shock : just → shocked)
    (path : just → continues)
    (strength : clean → grows) : just ∧ clean → shocked ∧ grows ∧ ¬ (shocked → ¬ continues) := by
  grind

/-! Job.17.11 Job.17.12 Job.17.13 Job.17.14 Job.17.15 Job.17.16 |  | Does the prospect of a bed in darkness answer the question about rest?
Job speaks of a bed in darkness, calls worms his kin and asks whether he will at least have rest. The description fixes a destination. Either answer about rest is compatible with those premises alone. -/
theorem expectation : ∃ bed kin rest : Bool → Prop, (∀ x, bed x ∧ kin x) ∧ rest true ∧ ¬ rest false := by
  exact ⟨fun _ => True,fun _ => True,fun x => x = true,fun _ => ⟨trivial,trivial⟩,rfl,by decide⟩

/-! Job.18.1 Job.18.2 Job.18.3 Job.18.4 | bildad shuhites | What condition does Baldad now put on continuing the dispute?
Baldad the Suhite asks for understanding before further speech. He rejects both the comparison with beasts and the prospect that the earth should be rearranged for Job. His rule about order rules out understanding that comes only after a reply. -/
theorem turnToSpeak (ofPeople : Talmud.Person → Catalog.Entry → Prop)
    (understands answers : Talmud.Person → Nat)
    (origin : ofPeople Catalog.bildad Catalog.shuhites)
    (sequence : understands Catalog.bildad < answers Catalog.bildad) :
    ∃ p, ofPeople p Catalog.shuhites ∧ ¬ (answers p ≤ understands p) := by
  exact ⟨_,origin,Nat.not_le.mpr sequence⟩

/-! Job.18.5 Job.18.6 Job.18.7 Job.18.8 Job.18.9 Job.18.10 Job.18.11 |  | What connects the failing lamp with a foot in a net?
Baldad puts failing light alongside a narrowing path, a person’s own ruinous counsel and a concealed trap. If the chosen path leads to the trap and being caught prevents free movement, choosing that path suffices for loss of freedom even before the later terrors are counted. -/
theorem ownSnare (chooses enters caught movesFreely : Prop)
    (counsel : chooses → enters)
    (trap : enters → caught)
    (net : caught → ¬ movesFreely) : movesFreely → ¬ (chooses ∨ enters ∨ caught) := by
  grind

/-! Job.18.12 Job.18.13 Job.18.14 Job.18.15 Job.18.16 |  | How far does the proposed ruin extend beyond the person’s body?
Hunger consumes strength, confidence is torn from the tent and other occupants move in. The agricultural image adds loss below and above ground. When a future crop requires at least one of a surviving root or stored seed, destruction of both blocks recovery by either means. -/
theorem rootAndCrop (root harvest seed recovery : Prop)
    (need : recovery → root ∨ seed)
    (storage : seed → harvest)
    (loss : ¬ root ∧ ¬ harvest) : ¬ recovery := by
  grind

/-! Job.18.17 Job.18.18 Job.18.19 Job.18.20 Job.18.21 |  | Can later witnesses be horrified even when the person’s name is no longer honoured?
Baldad separates the disappearance of name, descendants and public standing from the shock felt by those who follow. Remembering a calamity therefore need not preserve a celebrated name. The people’s horror supplies a different kind of memory. -/
theorem nameAndMemory (celebrated descendants horror remember : Prop)
    (erasure : ¬ celebrated ∧ ¬ descendants)
    (later : horror)
    (report : horror → remember) : remember ∧ ¬ (remember → celebrated ∨ descendants) := by
  grind

end Bible.JobPetition
