import Bible.Catalog

namespace Bible.SirachNeighbours

/-! Sir.27.1 Sir.27.2 Sir.27.3 Sir.27.4 |  | Does the image of a stake between stones limit temptation to the poor?
The author mentions poverty and the pursuit of wealth, then locates danger between buying and selling and calls for vigilance. If a person seeking riches also errs without being poor, the first example cannot identify the only source of error. -/
theorem stoneJoint (poor seeksRiches errs : Nat → Prop)
    (caseOfTrade : ∃ p, seeksRiches p ∧ ¬ poor p ∧ errs p) : ¬ ∀ p, errs p → poor p := by
  grind

/-! Sir.27.5 Sir.27.6 Sir.27.7 Sir.27.8 |  | When can speech serve as the test required before praise?
Sieve, furnace and tended tree each expose something about what is tried. For the judgment of character the passage requires hearing the word before giving praise. Praise before even the first utterance violates that requirement. -/
theorem sieve (firstWord praise : Nat)
    (spoken : Nat → Prop)
    (earliest : ∀ t, spoken t → firstWord ≤ t)
    (test : ∃ t, spoken t ∧ t < praise) : firstWord < praise := by
  obtain ⟨t,s,h⟩ := test
  exact Nat.lt_of_le_of_lt (earliest t s) h

/-! Sir.27.9 Sir.27.10 Sir.27.11 Sir.27.12 Sir.27.13 Sir.27.14 Sir.27.15 Sir.27.16 |  | Does constancy require speaking the same way in every company?
Justice, the return of truth and the steadiness of the sun are followed by a direction to hold a word back among the unwise. Irreverent speech and proud quarrels illustrate the danger. The instruction allows choosing company while waiting for a different time to speak. -/
theorem company (amongFools timely speaks follows : Nat → Prop)
    (reserve : ∀ t, follows t → amongFools t → ¬ timely t → ¬ speaks t) :
    ∀ t, follows t ∧ amongFools t ∧ speaks t → timely t := by
  grind

/-! Sir.27.17 Sir.27.18 Sir.27.19 Sir.27.20 Sir.27.21 Sir.27.22 Sir.27.23 Sir.27.24 |  | Which rupture is set beyond the possibility allowed after a curse?
Losing a friend by betraying a confidence is compared to releasing a bird or losing a roe from a snare. The author allows reconciliation after a curse and denies that hope to disclosure. A reparable case therefore cannot be classified solely by calling it a breach. -/
theorem confidence (curse betrayal mayMend : Nat → Prop)
    (one : ∃ r, curse r ∧ mayMend r)
    (lost : ∀ r, betrayal r → ¬ mayMend r) : ∃ r, curse r ∧ ¬ betrayal r := by
  grind

/-! Sir.27.25 Sir.27.26 Sir.27.27 Sir.27.28 Sir.27.29 Sir.27.30 |  | What do the upward stone, the pit and malicious advice have in common?
Flattery conceals a later attack. The following examples return the injury to its originator, even when the planner cannot identify its source. If each harmful plan rebounds, a plan that leaves its maker wholly unharmed falls outside this class. -/
theorem returnToAuthor (plans : Nat → Nat → Prop)
    (malicious : Nat → Prop)
    (injured : Nat → Prop)
    (rebound : ∀ p a, plans p a → malicious a → injured p) :
    ∀ p, ¬ injured p → ∀ a, plans p a → ¬ malicious a := by
  grind

/-! Sir.27.31 Sir.27.32 Sir.27.33 Sir.28.1 Sir.28.2 Sir.28.3 Sir.28.4 Sir.28.5 |  | Why does the warning to the avenger lead to questions about asking pardon?
The warning about pride, anger and delight in another’s fall leads into a contrast between pursuing vengeance and forgiving a neighbour. Under a reading where an offence still held against the avenger is unpardoned, seeking revenge and fulfilling the promise’s conditions cannot coincide for that offence. -/
theorem vengeance (revenge forgives prays retained pardoned : Prop)
    (wrath : revenge → retained)
    (mercy : forgives → prays → pardoned)
    (sameOffence : retained → ¬ pardoned) : prays → ¬ (revenge ∧ forgives) := by
  grind

/-! Sir.28.6 Sir.28.7 Sir.28.8 Sir.28.9 Sir.28.10 Sir.28.11 Sir.28.12 Sir.28.13 Sir.28.14 |  | Why is a single mouth an inadequate predictor of what happens to a spark?
Memory of death and covenant is to restrain strife. Anger and haste can kindle it. The image then presents blowing and spitting as two acts of the same mouth. If burning and quenching are exclusive at a given time, the two acts have distinct effects despite a common source. -/
theorem mouth (fromMouth burns quenches : Nat → Prop)
    (blow spit : Nat)
    (one : fromMouth blow ∧ burns blow)
    (two : fromMouth spit ∧ quenches spit)
    (opposite : ∀ a, quenches a → ¬ burns a) :
    blow ≠ spit ∧ ¬ ∀ a b, fromMouth a → fromMouth b → (burns a ↔ burns b) := by
  grind

/-! Sir.28.15 Sir.28.16 Sir.28.17 Sir.28.18 Sir.28.19 Sir.28.20 |  | How does an account of scattered nations reach the person who merely listens?
Whispering is blamed for disruption from households to armies and cities. The closing line shifts from speaker and victims to listener. Either a rest that endures or a friend in whom to rest conflicts with the portrait of one who heeds that voice. -/
theorem listener (heeds rests hasFriend : Prop)
    (effect : heeds → ¬ rests ∧ ¬ hasFriend) : rests ∨ hasFriend → ¬ heeds := by
  grind

/-! Sir.28.21 Sir.28.22 Sir.28.23 Sir.28.24 Sir.28.25 Sir.28.26 Sir.28.27 |  | What quantitative comparison underlies the warning after the whip and the sword?
The text contrasts marks from the whip with injuries from speech and places the number lost by the tongue above those lost by the sword. The subsequent yoke, chains and fire add severity without supplying a total. The strict comparison gives a lower bound even if the two groups overlap. -/
theorem sword (tongue sword : Nat)
    (larger : sword < tongue) : sword + 1 ≤ tongue ∧ 0 < tongue - sword := by
  omega

/-! Sir.28.28 Sir.28.29 Sir.28.30 |  | Which openings require a guard at the end of the chapter?
The hedge is for the ears and the doors, balance and bridle for the mouth. Blocking an evil report on its way in is one duty. Weighing a word on its way out is another. A lapse at either gate defeats the combined instruction. -/
theorem twoGates (heedsEvil unweighed obeys : Prop)
    (ears : obeys → ¬ heedsEvil)
    (mouth : obeys → ¬ unweighed) : heedsEvil ∨ unweighed → ¬ obeys := by
  grind

/-! Sir.29.1 Sir.29.2 Sir.29.3 |  | Why can the same pair be required both to give and to return?
A neighbour lends in time of need and the borrower returns the amount when due. The call to keep one’s word joins the two moments. If the two parties differ, the ordered pair recording the required payment reverses the pair recording the loan. -/
theorem credit (lends repays : Nat → Nat → Prop)
    (rule : ∀ p q, lends p q → repays q p)
    (a b : Nat)
    (different : a ≠ b)
    (loan : lends a b) : repays b a ∧ (a,b) ≠ (b,a) := by
  grind

/-! Sir.29.4 Sir.29.5 Sir.29.6 Sir.29.7 Sir.29.8 Sir.29.9 Sir.29.10 |  | How does paying barely half help explain a later refusal to lend?
Promises before receipt give way to requests for time, reproaches and failure to repay. Even the case of a borrower able to pay leaves at least half outstanding. The closing distinction allows fear of loss as a reason for refusal. -/
theorem half (principal returned : Nat)
    (loan : 0 < principal)
    (half : 2 * returned ≤ principal) :
    returned ≤ principal - returned ∧ 0 < principal - returned := by
  omega

/-! Sir.29.10 Sir.29.11 Sir.29.12 Sir.29.13 Sir.29.14 Sir.29.15 Sir.29.16 Sir.29.17 |  | Does fear of losing a loan end the duty to help a poor neighbour?
Some refuse credit for fear of fraud. The immediate instructions still require a response to poverty. Money hidden under a stone is compared with alms held by the recipient, a defence greater than arms. A compliant person who declines a loan must still find another way to meet the need if those are the only two ways. -/
theorem stone (poor lends gives follows : Prop)
    (help : follows → poor → lends ∨ gives) : follows ∧ poor ∧ ¬ lends → gives := by
  grind

/-! Sir.29.18 Sir.29.19 Sir.29.20 Sir.29.21 Sir.29.22 Sir.29.23 Sir.29.24 Sir.29.25 Sir.29.26 Sir.8.16 |  | How does the image of a wave at sea qualify the praise of a guarantor?
A guarantor risks his livelihood and can be abandoned by the debtor. The wave and wandering illustrate the cost. Read together with the earlier limit on surety, the call to help within one’s power requires that even payment of the whole guarantee fit available resources. -/
theorem guarantee (assets reserved bond : Nat)
    (within : reserved + bond ≤ assets) :
    reserved ≤ assets - bond ∧ bond ≤ assets - reserved := by
  omega

/-! Sir.29.27 Sir.29.28 Sir.29.29 Sir.29.30 Sir.29.31 Sir.29.32 Sir.29.33 Sir.29.34 |  | Why can a simple roof be preferred to abundant food offered in another house?
The essentials include water, bread, clothing and shelter. A guest who serves the table can be asked to yield the room to another. Even one well-fed guest who must leave refutes the claim that a full table guarantees a secure lodging. -/
theorem lodging (fed canStay : Nat → Prop)
    (guest : ∃ p, fed p ∧ ¬ canStay p) : ¬ ∀ p, fed p → canStay p := by
  grind

/-! Sir.30.1 Sir.30.2 Sir.30.3 Sir.30.4 Sir.30.5 Sir.30.6 Sir.30.7 |  | What sense of surviving is supported by the likeness between father and son?
The instruction describes a son taught in the household who can defend it and repay kindness after the father’s death. The comparison with a father still alive depends on a continuing task. It entails neither the father’s physical survival nor identity with his son. -/
theorem likeness (alive defends resemblesFather : Nat → Prop)
    (father son : Nat)
    (death : ¬ alive father)
    (heir : alive son ∧ defends son ∧ resemblesFather son) :
    ∃ p, p ≠ father ∧ alive p ∧ defends p ∧ resemblesFather p := by
  exact ⟨_,fun h => death (h ▸ heir.1),heir⟩

/-! Sir.30.8 Sir.30.9 Sir.30.10 Sir.30.11 Sir.30.12 Sir.30.13 |  | Does the warning about a child left alone establish the converse about every stubborn child?
The author uses a horse analogy and calls for strict early instruction. His conditional from neglect to stubbornness leaves open a case of stubbornness despite instruction. That possibility blocks a diagnosis of neglect from behaviour alone. -/
theorem training (neglected stubborn : Nat → Prop)
    (warning : ∀ p, neglected p → stubborn p)
    (other : ∃ p, stubborn p ∧ ¬ neglected p) :
    (∀ p, ¬ stubborn p → ¬ neglected p) ∧ ¬ ∀ p, stubborn p → neglected p := by
  grind

/-! Sir.30.14 Sir.30.15 Sir.30.16 Sir.30.17 |  | Can the speaker’s ranking be recovered from the amount of wealth alone?
The speaker prefers a sound poor man to a sick rich man, sets the health of the soul above precious metals, and considers bitter suffering. The first comparison is already enough to rule out ranking these cases solely by wealth. -/
theorem health (wealth value : Nat → Nat)
    (poor rich : Nat)
    (means : wealth poor < wealth rich)
    (preference : value rich < value poor) :
    ¬ ∀ x y, wealth x ≤ wealth y → value x ≤ value y := by
  exact fun h => Nat.not_le_of_lt preference (h _ _ (Nat.le_of_lt means))

/-! Sir.30.18 Sir.30.19 Sir.30.20 Sir.30.21 |  | Which capacity is absent in the image of food offered to an idol?
A closed mouth, a grave and an idol introduce goods present to someone unable to enjoy them. Eating and smelling are both excluded in the last example. If either capacity is needed for enjoyment of this offering, sight alone leaves the condition unmet. -/
theorem offering (eats smells sees enjoys : Prop)
    (need : enjoys → eats ∨ smells)
    (limit : ¬ eats ∧ ¬ smells) : sees → ¬ enjoys := by
  grind

/-! Sir.30.22 Sir.30.23 Sir.30.24 Sir.30.25 Sir.30.26 Sir.30.27 |  | How does the author contrast a cheerful heart with envy and anger?
Joy is said to lengthen days while envy and anger shorten them and bring age early. With the same baseline for both comparisons, the two resulting lengths differ by more than either single change. This models the comparison without assigning a number of years to it. -/
theorem lengthOfDays (short usual long : Nat)
    (loss : short < usual)
    (gain : usual < long) :
    long - short = (long - usual) + (usual - short) ∧ long - short > long - usual := by
  omega

/-! Sir.31.1 Sir.31.2 Sir.31.3 Sir.31.4 Sir.31.5 Sir.31.6 Sir.31.7 |  | Do the rich and poor workers differ simply because only one labours?
Anxious watching for wealth consumes sleep. The rich and poor are both said to labour, yet the poor worker remains poor. The warning against loving gold follows. The two outcomes defeat any classification of the workers by labour alone. -/
theorem twoWorkers (labours wealthy : Nat → Prop)
    (a b : Nat)
    (rich : labours a ∧ wealthy a)
    (poor : labours b ∧ ¬ wealthy b) : ¬ ∃ f : Prop → Prop, ∀ p, wealthy p ↔ f (labours p) := by
  rintro ⟨f,h⟩
  have e : labours a = labours b := propext ⟨fun _ => poor.1,fun _ => rich.1⟩
  exact poor.2 ((h b).mpr (e ▸ (h a).mp rich.2))

/-! Sir.31.8 Sir.31.9 Sir.31.10 Sir.31.11 |  | Why mention the ability to transgress in the praise of a wealthy giver?
The question asks for a wealthy person who could have done wrong and refrained. The alms of such a person receive public testimony. Assuming the proposed example is found, the capacity to transgress is insufficient evidence that the act occurred. -/
theorem couldHave (able acted praised : Nat → Prop)
    (found : ∃ p, able p ∧ ¬ acted p ∧ praised p) : ¬ ∀ p, able p → acted p := by
  grind

/-! Sir.31.12 Sir.31.13 Sir.31.14 Sir.31.15 Sir.31.16 Sir.31.17 Sir.31.18 Sir.31.19 Sir.31.20 Sir.31.21 |  | How can the guest avoid being first and still be asked to be first?
Looking eagerly at the spread, reaching first and asking first for drink are discouraged. The guest should also stop first. A guest who starts later than another and ends earlier can observe both timing requirements, and spends less time eating. -/
theorem firstAtTable (otherStart start finish otherFinish : Nat)
    (later : otherStart < start)
    (meal : start ≤ finish)
    (earlier : finish < otherFinish) : finish - start + 2 ≤ otherFinish - otherStart := by
  omega

/-! Sir.31.22 Sir.31.23 Sir.31.24 Sir.31.25 Sir.31.26 Sir.31.27 Sir.31.28 Sir.31.29 |  | Does moderation at one’s own plate conflict with generosity in feeding others?
The author praises moderation and describes its relation to rest before turning to the testimony given about bread. A person who eats little and shares generously can meet the two positive descriptions at once. What is kept and what is given occupy different places in the comparison. -/
theorem twoStandards (moderate liberal sleeps blessed : Prop)
    (rest : moderate → sleeps)
    (praise : liberal → blessed) : moderate ∧ liberal → sleeps ∧ blessed := by
  grind

/-! Sir.31.30 Sir.31.31 Sir.31.32 Sir.31.33 Sir.31.34 Sir.31.35 Sir.31.36 Sir.31.37 Sir.31.38 Sir.31.39 Sir.31.40 |  | What distinction prevents the two descriptions of wine from becoming a contradiction?
The text contrasts joy and sobriety with quarrels, bitterness and wounds, placing the difference in the measure taken. On the assumption that joy and bitterness here exclude one another on the same occasion, an occasion to which both rules apply would be inconsistent. -/
theorem measure (moderate excessive joyful bitter : Nat → Prop)
    (gladness : ∀ t, moderate t → joyful t)
    (grief : ∀ t, excessive t → bitter t)
    (different : ∀ t, joyful t → ¬ bitter t) : ∀ t, moderate t → ¬ excessive t := by
  grind

/-! Sir.31.41 Sir.31.42 Sir.32.1 Sir.32.2 Sir.32.3 |  | What must happen before a person appointed over the feast sits down?
Guests are to refrain from reproach and pressing claims. The one in charge should be as one of them but must attend to the others first. A duty still outstanding after taking the seat contradicts the order assigned to the host. -/
theorem host (finished : Nat → Nat)
    (charge : Nat → Prop)
    (seat : Nat)
    (order : ∀ a, charge a → finished a ≤ seat) : ¬ ∃ a, charge a ∧ seat < finished a := by
  rintro ⟨a,h,t⟩
  exact Nat.not_lt_of_ge (order a h) t

/-! Sir.32.4 Sir.32.5 Sir.32.6 Sir.32.7 Sir.32.8 Sir.32.9 Sir.32.10 Sir.32.11 Sir.32.12 Sir.32.13 Sir.32.14 |  | When does the elder’s privilege of speaking first yield to silence?
The elder may speak first with knowledge but must leave room for music and avoid speech where there is no hearing. The young are to listen and answer briefly when pressed. Even for the elder the absence of a hearing rules out exercising the privilege on that occasion. -/
theorem elder (elder maySpeak heard musicInterrupted : Prop)
    (rule : maySpeak → heard ∧ ¬ musicInterrupted) :
    elder ∧ (¬ heard ∨ musicInterrupted) → ¬ maySpeak := by
  grind

/-! Sir.32.15 Sir.32.16 Sir.32.17 Sir.32.18 Sir.32.19 Sir.32.20 |  | Does leaving the gathering restore unrestricted freedom of action?
The guest is to go home promptly and act freely subject to limits on sin and proud speech. Gratitude, discipline and judgment follow. An action that violates either express limit cannot be licensed by the instruction about doing what one desires at home. -/
theorem goingHome (chosen sinful proud permitted : Nat → Prop)
    (limits : ∀ a, permitted a → ¬ sinful a ∧ ¬ proud a) :
    ∀ a, chosen a ∧ (sinful a ∨ proud a) → ¬ permitted a := by
  grind

/-! Sir.32.21 Sir.32.22 Sir.32.23 Sir.32.24 Sir.32.25 Sir.32.26 Sir.32.27 Sir.32.28 |  | Which conclusion is available when an action ends in regret?
The writer contrasts evasion of reproof with taking counsel, then moves from the rugged path to one’s household and the keeping of commandments. Taken as a conditional for a particular act, the promise concerning counsel makes regret a counterexample to having followed the prescribed course. -/
theorem counsel (counsel regret : Nat → Prop)
    (promise : ∀ a, counsel a → ¬ regret a) : ∀ a, regret a → ¬ counsel a := by
  grind

/-! Sir.33.1 Sir.33.2 Sir.33.3 Sir.33.4 Sir.33.5 Sir.33.6 |  | Is a storm excluded by the image of the wise person’s ship?
The passage expressly allows a trial in which someone is kept safe. The comparison denies being dashed to pieces. The following images of wheel and horse illustrate instability. If a wise person encounters a storm, preservation supplies an example of a storm without shipwreck. -/
theorem ship (wise storm wrecked : Nat → Prop)
    (protection : ∀ p, wise p → ¬ wrecked p)
    (test : ∃ p, wise p ∧ storm p) : ∃ p, storm p ∧ ¬ wrecked p := by
  grind

/-! Sir.33.7 Sir.33.8 Sir.33.9 Sir.33.10 Sir.33.11 Sir.33.12 Sir.33.13 Sir.33.14 Sir.33.15 | adam | How does the difference between festival and ordinary day prepare the comparison with Adam?
Days share a sun yet differ in observance. Human beings share the earth from which Adam was made yet receive different stations, like vessels shaped by a potter. The common material alone cannot determine which station is assigned. -/
theorem commonEarth (earth raised : Talmud.Person → Prop)
    (creation : earth Catalog.adam)
    (common : ∀ p, earth p)
    (stations : ∃ p q, raised p ∧ ¬ raised q) :
    ∃ p, (earth p ↔ earth Catalog.adam) ∧ (raised p ↔ ¬ raised Catalog.adam) := by
  obtain ⟨x,y,h,n⟩ := stations
  by_cases e : raised Catalog.adam
  · exact ⟨y,⟨fun _ => creation,fun _ => common y⟩,by grind⟩
  · exact ⟨x,⟨fun _ => creation,fun _ => common x⟩,by grind⟩

/-! Sir.33.16 Sir.33.17 Sir.33.18 Sir.33.19 Sir.24.46 Sir.24.47 |  | How does the late gleaner’s claim repeat the end of the river discourse?
The speaker comes after the grape pickers yet fills a press and works for those who seek instruction. The earlier speaker leaves teaching to seekers and their children. Any hearer seeking both truth and discipline belongs to the audience of both claims. -/
theorem gleaner (truth discipline taughtFirst taughtLast : Nat → Prop)
    (river : ∀ p, truth p → taughtFirst p)
    (press : ∀ p, discipline p → taughtLast p) :
    ∀ p, truth p ∧ discipline p → taughtFirst p ∧ taughtLast p := by
  grind

/-! Sir.33.20 Sir.33.21 Sir.33.22 Sir.33.23 Sir.33.24 |  | How does the final instruction to distribute an inheritance fit the warning against giving away control?
The reader is told to keep the estate while alive and distribute it at death. In a model where transfer must occur no later than death, the ban on an earlier transfer fixes the date uniquely. -/
theorem transfer (transfer death : Nat)
    (keep : ¬ transfer < death)
    (distribute : transfer ≤ death) : transfer = death := by
  omega

/-! Sir.33.25 Sir.33.26 Sir.33.27 Sir.33.28 Sir.33.29 Sir.33.30 Sir.33.31 Sir.33.32 Sir.33.33 |  | What limit does the passage place even on a master who invokes its rules about labour?
The text speaks from within slavery, contrasting coercion with a command against excess and a direction to treat a faithful servant as a brother. It also warns that unjust injury leads to flight and loss of contact. Permission to assign labour cannot by itself imply permission for every severity. -/
theorem limitsOnMaster (mayAssign permitsSevere judged excessive : Prop)
    (limit : permitsSevere → judged ∧ ¬ excessive) :
    mayAssign ∧ (¬ judged ∨ excessive) → ¬ permitsSevere := by
  grind

end Bible.SirachNeighbours
