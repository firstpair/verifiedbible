import Bible.Catalog

namespace Bible.ProverbsContrasts

/-! Pro.10.1 Pro.10.4 Pro.10.5 Pro.10.26 | solomon | How does the harvest example reach the household and the sender?
Solomon’s series calls the gatherer a wise son, connects diligence with provision, and makes the wise son a source of joy. Taking gathering as diligence yields two effects. The sluggard instead makes the sender suffer. -/
theorem gatherer (teaches : Talmud.Person → Prop)
    (gathers wise diligent provision joy idle irks : Prop)
    (collection : teaches Catalog.solomon)
    (harvest : gathers → wise ∧ diligent)
    (son : teaches Catalog.solomon → wise → joy)
    (hand : diligent → provision)
    (errand : idle → irks) : gathers ∧ ¬ irks → joy ∧ provision ∧ ¬ idle := by
  grind

/-! Pro.10.2 Pro.10.3 Pro.10.6 Pro.10.7 Pro.10.22 |  | Does possession of treasure decide whether a person is blessed?
The just receive provision, blessing and a good memory. Wealth is one consequence of blessing. Yet the warning about ill-gotten treasure allows a rich person without its benefits. A two-person model separates the sources. -/
theorem wealthSource :
    ∃ rich blessed remembered : Bool → Prop, (∀ x, blessed x → rich x ∧ remembered x) ∧ (∃ x, blessed x) ∧ (∃ x, rich x ∧ ¬ remembered x) := by
  exact ⟨fun _ => True, fun x => x = true, fun x => x = true, fun _ h => ⟨trivial,h⟩, ⟨true,rfl⟩, ⟨false,trivial,by decide⟩⟩

/-! Pro.10.8 Pro.10.9 Pro.10.10 Pro.10.13 Pro.10.14 |  | How does a teachable heart differ from a mouth that brings trouble?
Receiving precepts and laying up knowledge belong to the wise. Foolish lips bring a beating and a wink can cause grief. A walk marked by confidence, reception of teaching and neither harmful effect rules out both gestures under these maxims. -/
theorem storedKnowledge (wise sincere received stored bold lips beaten wink grief : Prop)
    (heart : wise → received ∧ stored)
    (walk : sincere → bold)
    (mouth : lips → beaten)
    (eye : wink → grief) :
    wise ∧ sincere ∧ ¬ (beaten ∨ grief) → received ∧ stored ∧ bold ∧ ¬ (lips ∨ wink) := by
  grind

/-! Pro.10.6 Pro.10.11 Pro.10.12 Pro.10.18 |  | Can the verb “cover” identify an act of charity?
Charity covers offences, a wicked mouth covers wrongdoing and a lie hides hatred. If even one lie hides hatred without acting from love, covering alone cannot distinguish the motive. The contrast with stirring up strife gives the distinction practical weight. -/
theorem covering (covers loving concealsHatred stirs : Nat → Prop)
    (peace : ∀ x, loving x → ¬ stirs x)
    (lie : ∃ x, covers x ∧ concealsHatred x ∧ stirs x) : ¬ ∀ x, covers x → loving x := by
  obtain ⟨x,c,_,s⟩ := lie
  exact fun h => peace x (h x c) s

/-! Pro.10.15 Pro.10.16 Pro.10.17 |  | Can a rich person feel safe and still stray?
The rich man’s security is an image of possessions. The next sayings connect life with just work and accepting correction. A rich worker who refuses correction still comes under the warning about wandering. -/
theorem wayOfLife (rich secure refuses strays : Prop)
    (fortress : rich → secure)
    (reproof : refuses → strays)
    (caseOne : rich ∧ refuses) : secure ∧ strays ∧ ¬ (secure → ¬ strays) := by
  grind

/-! Pro.10.19 Pro.10.20 Pro.10.21 Pro.10.31 Pro.10.32 |  | Must teaching many people entail a multitude of words?
Restraint is praised in the same collection as the just tongue that offers wisdom and teaches many. Counting listeners separately from words allows a short acceptable lesson to reach every listener in a large audience. -/
theorem fewWords (audience limit : Nat)
    (crowd : limit < audience)
    (room : 0 < limit) :
    ∃ words listeners : Nat, 0 < words ∧ words ≤ limit ∧ listeners = audience ∧ words < listeners := by
  exact ⟨limit,audience,room,Nat.le_refl _,rfl,crowd⟩

/-! Pro.10.23 Pro.10.24 Pro.10.25 Pro.10.28 Pro.10.29 Pro.10.30 |  | Why do the two expectations lead to opposite judgments of security?
Mischief treated as play ends with what the evildoer fears and with a hope that perishes. The just receive their desire and stand firm. The way that strengthens one frightens the other. Identical security outcomes would contradict these paired results. -/
theorem twoExpectations (stands joyful fears : Bool → Prop)
    (upright : stands true ∧ joyful true)
    (evildoer : fears false ∧ ¬ stands false) :
    ¬ (stands true ↔ stands false) ∧ (joyful true ∧ fears false) := by
  grind

/-! Pro.10.27 |  | What follows if the two lives start from the same expected span?
The comparison extends one span and cuts short the other. A common reference point places the longer above the shorter even when the two adjustments are unequal. -/
theorem years (baseline longer shorter : Nat)
    (fear : baseline < longer)
    (wicked : shorter < baseline) : shorter < longer ∧ longer - shorter ≥ 2 := by
  omega

/-! Pro.11.1 Pro.11.2 Pro.11.3 Pro.11.20 |  | What do approval and freedom from reproach jointly exclude?
The first saying rejects dishonest weights. The later one rejects a perverse heart. Approval excludes both faults. Avoiding the reproach associated with pride imposes a further condition. -/
theorem balance (crooked weightFalse approved proud reproach : Prop)
    (scale : weightFalse → ¬ approved)
    (heart : crooked → ¬ approved)
    (pride : proud → reproach) : approved ∧ ¬ reproach → ¬ (crooked ∨ weightFalse ∨ proud) := by
  grind

/-! Pro.11.4 Pro.11.5 Pro.11.6 Pro.11.7 Pro.11.8 Pro.11.28 |  | Can a fortune replace justice in the day of reckoning?
The repeated account of deliverance credits justice. Wealth supplies no such rescue and reliance on it ends in a fall. Under the stated reading of the snare as failure of escape, one who escapes through justice cannot also be caught in it. -/
theorem dayOfReckoning (just wealth escape trapped trusts falls : Prop)
    (deliver : just → escape)
    (snare : trapped → ¬ escape)
    (reliance : trusts → falls) : wealth ∧ just ∧ ¬ falls → escape ∧ ¬ trapped ∧ ¬ trusts := by
  grind

/-! Pro.11.7 Pro.11.23 Pro.11.27 |  | Does a good outcome follow merely from setting one’s heart on a goal?
The desires of the just are called good. An evil object of pursuit can instead oppress the seeker and death ends the wicked person’s hope. A seeker oppressed by the very object sought refutes an unconditional guarantee of benefit. -/
theorem desiredEnd (seeks oppresses benefits : Nat → Prop)
    (cost : ∀ x, oppresses x → ¬ benefits x)
    (exampleCase : ∃ x, seeks x ∧ oppresses x) : ¬ ∀ x, seeks x → benefits x := by
  obtain ⟨x,h,p⟩ := exampleCase
  exact fun all => cost x p (all x h)

/-! Pro.11.9 Pro.11.12 Pro.11.13 |  | What does a disclosed confidence exclude about the speaker?
One mouth deceives a friend while the wise stay silent and the faithful keep confidences. If silence would prevent disclosure, an actual disclosure defeats both proposed safeguards for this confidence. -/
theorem confidence (wise loyal silent leaked : Prop)
    (restraint : wise → silent)
    (custody : loyal → ¬ leaked)
    (silence : silent → ¬ leaked) : leaked → ¬ (wise ∨ loyal) := by
  grind

/-! Pro.11.10 Pro.11.11 Pro.11.14 |  | Which civic effects can follow together from good counsel and the welfare of the just?
The city celebrates when the just prosper, rises by their blessing and finds safety in abundant counsel. On the reading that an overthrown city is unsafe, the combination excludes overthrow as well. -/
theorem city (prosper bless counsel joy raised safe overthrown : Prop)
    (celebrate : prosper → joy)
    (exalt : bless → raised)
    (guidance : counsel → safe)
    (ruin : overthrown → ¬ safe) : prosper ∧ bless ∧ counsel → joy ∧ raised ∧ ¬ overthrown := by
  grind

/-! Pro.11.15 Pro.11.29 |  | Can the household’s promised security survive both a dangerous pledge and domestic disturbance?
Standing surety for a stranger brings trouble. Troubling one’s own household empties the inheritance. Avoiding both losses rules out both sources without asserting that every loss comes from one of them. -/
theorem householdRisk (surety trouble disturbs empty : Prop)
    (pledge : surety → trouble)
    (house : disturbs → empty) : ¬ trouble ∧ ¬ empty → ¬ (surety ∨ disturbs) := by
  grind

/-! Pro.11.16 Pro.11.22 |  | Why does beauty fail as a test of the character that wins honour?
The gracious woman gains honour. The image of a fine ring on a pig permits beauty alongside folly. If grace here entails good judgment, that example defeats the inference from beauty to grace. -/
theorem ornament (fair foolish gracious honoured : Nat → Prop)
    (glory : ∀ x, gracious x → honoured x)
    (judgment : ∀ x, gracious x → ¬ foolish x)
    (ring : ∃ x, fair x ∧ foolish x) :
    (∀ x, gracious x → honoured x) ∧ ¬ (∀ x, fair x → gracious x) := by
  obtain ⟨x,f,p⟩ := ring
  exact ⟨glory,fun h => judgment x (h x f) p⟩

/-! Pro.11.17 Pro.11.18 Pro.11.19 Pro.11.30 |  | What reaches the giver in these pictures of sowing and fruit?
Mercy benefits the giver’s own soul. Justice has reliable fruit and clemency prepares life. One who practises all three has a reason for confidence even before the fruit is visible. -/
theorem mercifulWork (merciful just clement ownGood sureReward life : Prop)
    (self : merciful → ownGood)
    (sowing : just → sureReward)
    (fruit : just ∨ clement → life) :
    merciful ∧ just ∧ clement → ownGood ∧ sureReward ∧ life := by
  grind

/-! Pro.11.24 Pro.11.25 Pro.11.26 |  | How can giving away goods coexist with a greater final holding?
The distributor gains while another remains in want. With an initial stock, a positive gift out of that stock and later receipts, growth occurs precisely when the receipts exceed the gift. Blessing a seller and condemning a hoarder need no assumption that goods are inexhaustible. -/
theorem distribution (stock gift receipts : Nat)
    (available : gift ≤ stock) : stock < stock - gift + receipts ↔ gift < receipts := by
  omega

/-! Pro.12.1 Pro.12.8 Pro.12.15 Pro.12.16 Pro.12.23 |  | What would hatred of correction predict about a response to injury?
Hatred of reproof is called folly. The fool thinks himself right, shows anger at once and broadcasts folly. A lack of immediate anger breaks this chain. It does not by itself prove love of learning. -/
theorem patientHearer (hates fool selfRight showsAnger exposes : Prop)
    (reproof : hates → fool)
    (ways : fool → selfRight ∧ showsAnger ∧ exposes) :
    (hates → selfRight ∧ exposes) ∧ (¬ showsAnger → ¬ hates) := by
  grind

/-! Pro.12.2 Pro.12.3 Pro.12.4 Pro.12.7 Pro.12.12 |  | What lasts in the images of a root and a household?
Goodness draws favour, justice gives the root stability and the household endurance, and a diligent wife brings honour. Uprooting or losing the house would contradict the paired claims made for justice. -/
theorem stableHouse (just good diligent favour firmRoot house honour : Prop)
    (grace : good → favour)
    (foundation : just → firmRoot ∧ house)
    (crown : diligent → honour) :
    (good ∧ diligent → favour ∧ honour) ∧ (¬ firmRoot ∨ ¬ house → ¬ just) := by
  grind

/-! Pro.12.5 Pro.12.6 Pro.12.13 Pro.12.14 |  | Whose words can avert the danger laid by another mouth?
The counsels and speech of the wicked set a trap. The mouth of the just can rescue. Treating a threat as certain ruin would erase that rescue. The fruit of speech can therefore matter even after the trap has been set. -/
theorem deliverance (threat rescue ruin : Prop)
    (trap : threat)
    (deliverance : rescue)
    (effect : rescue → ¬ ruin) : ¬ (threat → ruin) := by
  grind

/-! Pro.12.9 Pro.12.10 Pro.12.11 |  | Which poor worker outranks the person of high standing without bread?
Tilling one’s own land promises bread. The comparison favours a poor person able to provide over the celebrated person who goes hungry. Care for the animals adds a further obligation when the worker is just. -/
theorem tillage (tills fed esteemed poor just cares better : Prop)
    (crop : tills → fed)
    (comparison : poor → fed → esteemed → better)
    (beasts : just → cares) : poor ∧ tills ∧ just ∧ esteemed → better ∧ cares := by
  grind

/-! Pro.12.17 Pro.12.18 Pro.12.19 Pro.12.22 |  | Why is haste in a witness a danger to approval?
The hasty witness fashions a lie, the liar deceives in testimony, and lying lips incur disapproval. A faithful witness who pleases the Lord therefore escapes the whole route from haste to disapproval. -/
theorem rapidWitness (hasty lies deceives faithful approved : Prop)
    (rush : hasty → lies)
    (testimony : lies → deceives)
    (displeasure : lies → ¬ approved)
    (fidelity : faithful → approved) : (hasty → deceives) ∧ (faithful → ¬ hasty ∧ ¬ lies) := by
  grind

/-! Pro.12.18 Pro.12.20 Pro.12.21 Pro.12.25 |  | How can the good word and the counsel of peace bring joy to different people?
A good word lifts a burdened hearer. Peaceful counsel brings joy to those who give it, and the just are described as unbowed by what befalls them. Nothing requires the hearer and the speaker to be the same person. -/
theorem healingWord (glad grieved : Bool → Prop)
    (listener : grieved false)
    (speech : grieved false → glad false)
    (counsel : glad true)
    (steadfast : ¬ grieved true) : ∃ a b, a ≠ b ∧ glad a ∧ glad b ∧ grieved b ∧ ¬ grieved a := by
  exact ⟨true,false,by decide,counsel,speech listener,listener,steadfast⟩

/-! Pro.12.24 Pro.12.27 |  | Does failure to gain identify a slothful worker?
Sloth leads to tribute and deceit to failure of gain. These are distinct warnings. An example with a deceitful person outside tribute and a slothful one under tribute satisfies both without identifying their causes. -/
theorem tribute :
    ∃ sloth deceit tribute gain : Bool → Prop, (∀ x, sloth x → tribute x) ∧ (∀ x, deceit x → ¬ gain x) ∧ (∃ x, sloth x) ∧ ∃ x, deceit x ∧ ¬ gain x ∧ ¬ tribute x := by
  exact ⟨fun x => x = true,fun x => x = false,fun x => x = true,fun x => x = true,fun _ h => h,fun x h => by simp [h],⟨true,rfl⟩,⟨false,rfl,by decide,by decide⟩⟩

/-! Pro.12.26 Pro.12.27 Pro.12.28 |  | Where does the choice to absorb a loss for a friend lead?
Overlooking a loss for a friend is called just. Justice has lasting value and its path leads to life. An immediate material loss therefore need not exclude either result. -/
theorem friendLoss (bearsLoss just precious life : Prop)
    (friend : bearsLoss → just)
    (gold : just → precious)
    (path : just → life)
    (choice : bearsLoss) : precious ∧ life ∧ ¬ (bearsLoss → ¬ life) := by
  grind

/-! Pro.13.1 Pro.13.15 Pro.13.18 Pro.13.24 |  | Is the parent’s act enough to conclude that the child listened?
The parent who loves corrects early. The scorner can refuse the correction, with poverty and shame attached to refusal. In that case the parental instruction and the child’s loss coexist. -/
theorem earlyCorrection (loves corrects scorns listens shame poverty : Prop)
    (parent : loves → corrects)
    (child : scorns → corrects → ¬ listens)
    (cost : corrects → ¬ listens → poverty ∧ shame) :
    loves ∧ scorns → corrects ∧ poverty ∧ shame := by
  grind

/-! Pro.13.2 Pro.13.3 Pro.13.5 Pro.13.6 |  | Which two things are said to be guarded?
Careful speech guards the speaker’s soul. Justice guards the way of the innocent and rejects falsehood. On the reading that truthful restraint counts as a guarded mouth, both protections follow for a just and restrained speaker. -/
theorem twoGuards (just restrained hatesLie guarded soul way : Prop)
    (taste : just → hatesLie)
    (guard : hatesLie → restrained → guarded)
    (speech : guarded → soul)
    (path : just → way) : just ∧ restrained → soul ∧ way := by
  grind

/-! Pro.13.4 Pro.13.11 Pro.13.25 |  | Why is a repeated wish insufficient evidence of satisfaction?
The sluggard wants and draws back. Labour and little additions build substance, and the just eat their fill. A positive daily addition by a worker outweighs any number of days of wishing with no addition. -/
theorem workingAppetite (daily days : Nat)
    (addition : 0 < daily)
    (time : 0 < days) : days * 0 < days * daily := by
  simpa using Nat.mul_pos time addition

/-! Pro.13.7 Pro.13.8 |  | Why is looking rich an unreliable test of ability to pay a ransom?
A person who appears rich can own nothing. If the ransom requires positive resources, that person cannot cover it. The saying about riches as ransom concerns resources in hand. -/
theorem ransom (looksRich : Nat → Prop)
    (cost : Nat)
    (positive : 0 < cost)
    (appearance : looksRich 0) : ¬ (∀ assets, looksRich assets → cost ≤ assets) := by
  exact fun h => (Nat.not_le.mpr positive) (h 0 appearance)

/-! Pro.13.9 Pro.13.21 Pro.13.22 |  | How does the contrast between the lamps extend to recompense?
The just receive joy and good. Evil pursues sinners and their substance can pass to the just. Given such a transfer, the recipient of goods can be the very person whose lamp already gives joy. -/
theorem twoReturns (just sinner joy good pursued : Nat → Prop)
    (passes : Nat → Nat → Prop)
    (light : ∀ x, just x → joy x)
    (returnGood : ∀ x, just x → good x)
    (returnEvil : ∀ x, sinner x → pursued x)
    (transfer : ∃ a b, sinner a ∧ just b ∧ passes a b) :
    ∃ a b, pursued a ∧ joy b ∧ good b ∧ passes a b := by
  obtain ⟨a,b,s,j,p⟩ := transfer
  exact ⟨a,b,returnEvil a s,light b j,returnGood b j,p⟩

/-! Pro.13.10 Pro.13.16 Pro.13.20 |  | How does the choice of companions converge with the choice to take counsel?
One path to wisdom runs through keeping wise company. Another begins with prudence and the habit of taking counsel. Rejecting the conclusion blocks both starting points in this model. -/
theorem companions (walks prudent consults wise : Prop)
    (company : walks → wise)
    (care : prudent → consults)
    (guidance : consults → wise) : ¬ wise → ¬ (walks ∨ prudent ∨ consults) := by
  grind

/-! Pro.13.12 Pro.13.19 |  | Can a single hope bring pain and then delight?
A delay afflicts the soul while fulfilment is a delight and a tree of life. Distinguishing the time of the delay from the arrival gives a witness to the change without assigning both effects to the same moment. -/
theorem fulfilled (pained delighted : Nat → Prop)
    (wait arrival : Nat)
    (later : wait < arrival)
    (deferred : pained wait)
    (fulfilled : delighted arrival) : ∃ a b, a ≠ b ∧ pained a ∧ delighted b := by
  exact ⟨_,_,Nat.ne_of_lt later,deferred,fulfilled⟩

/-! Pro.13.13 Pro.13.14 Pro.13.15 Pro.13.17 |  | Which benefits belong to the message and which to its reception?
The faithful ambassador brings healing. Good instruction gives grace, reverence for the commandment brings peace, and the law of the wise directs one away from destruction. Together these identify three consequences beyond the messenger’s own fidelity. -/
theorem peacefulMessage (faithful heals goodTeaching grace reverence peace wiseLaw avoids : Prop)
    (envoy : faithful → heals)
    (lesson : goodTeaching → grace)
    (command : reverence → peace)
    (fountain : wiseLaw → avoids) :
    faithful ∧ goodTeaching ∧ reverence ∧ wiseLaw → (heals ∧ grace) ∧ (peace ∧ avoids) := by
  grind

end Bible.ProverbsContrasts
