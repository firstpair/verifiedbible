import Bible.Catalog

namespace Bible.SirachHousehold

/-! Sir.7.1 Sir.7.2 Sir.7.3 |  | What does the multiplier add to the image of sowing injustice?
The passage connects departing from evil with escaping its return. In the image one unit sown yields seven. A positive amount comes back larger, and a zero harvest on that scale requires nothing sown. -/
theorem sevenfold (sown : Nat) : (7 * sown = 0 ↔ sown = 0) ∧ (0 < sown → sown < 7 * sown) := by
  omega

/-! Sir.7.4 Sir.7.5 Sir.7.6 Sir.7.7 Sir.7.8 |  | Why is mere ambition an inadequate qualification for judgment?
Claims to wisdom before king and God cannot take the place of strength to confront wrongdoing. Fear of the powerful is precisely the risk to integrity. Where that fear prevents correction, the stated condition for seeking the seat is absent. -/
theorem office (maySeek corrects fears : Prop)
    (condition : maySeek → corrects)
    (obstruction : fears → ¬ corrects) : fears → ¬ maySeek := by
  grind

/-! Sir.7.8 Sir.7.9 Sir.7.10 Sir.7.11 Sir.7.12 |  | Would many gifts entitle the giver to presume an offering accepted despite one wrong?
The son must pray and give alms, yet is warned against treating their number as a guarantee. Even one offence matters and God sees the person in distress. For any proposed threshold a larger count can coexist logically with a wrong and the absence of acceptance. -/
theorem reckoning (threshold : Nat) :
    ∃ count wrongs : Nat, ∃ accepted : Prop, threshold < count ∧ wrongs = 1 ∧ ¬ accepted := by
  exact ⟨threshold+1,1,False,Nat.lt_succ_self _,rfl,id⟩

/-! Sir.7.13 Sir.7.14 Sir.7.15 Sir.7.16 Sir.7.17 Sir.7.18 Sir.7.19 |  | How do the rules about speech before elders and in prayer relate to the ban on lying?
The bans on lying against brother and friend broaden to every lie. The following lines also restrain wordiness, commend ordinary labour and oppose disorder and pride. If the general rule is observed it already covers lies against either relation, even in a brief speech. -/
theorem noException (liesTo brother friend : Nat → Prop)
    (truth : ∀ p, ¬ liesTo p) : ¬ ∃ p, (brother p ∨ friend p) ∧ liesTo p := by
  grind

/-! Sir.7.20 Sir.7.21 Sir.7.22 Sir.7.23 |  | Whose claims survive the appeal to money and gold?
Friend and brother are not to be wronged for money. The wise spouse is valued above gold. The faithful servant and hired worker also have claims, including liberty and provision for the wise servant. Respecting the first relationships cannot compensate for withholding that liberty. -/
theorem money (fairToKin valuesSpouse frees provides keeps : Prop)
    (kin : keeps → fairToKin ∧ valuesSpouse)
    (service : keeps → frees ∧ provides) : ¬ (fairToKin ∧ valuesSpouse ∧ frees) → ¬ keeps := by
  grind

/-! Sir.7.24 Sir.7.25 Sir.7.26 Sir.7.27 Sir.7.28 Sir.7.29 Sir.7.30 |  | In which directions does the household instruction run?
The sequence passes from cattle to children, daughters and a spouse, then back to the father and mother whose care made the child’s life possible. Someone who is both parent and child receives simultaneous obligations toward two generations. -/
theorem directions (parent care : Nat → Nat → Prop)
    (down : ∀ p c, parent p c → care p c)
    (up : ∀ p c, parent p c → care c p) :
    ∀ a b c, parent a b → parent b c → care b a ∧ care b c := by
  grind

/-! Sir.7.31 Sir.7.32 Sir.7.33 Sir.7.34 Sir.7.35 Sir.7.36 |  | Does giving the priests their portion finish the instructions on giving?
The directions include reverence, firstfruits and a prescribed portion. They then add a hand stretched to the poor. If either share is missing, the whole set cannot have been observed. -/
theorem portions (givesPriests givesPoor complete : Prop)
    (portion : complete → givesPriests)
    (hand : complete → givesPoor) : ¬ (givesPriests ∧ givesPoor) → ¬ complete := by
  grind

/-! Sir.7.37 Sir.7.38 Sir.7.39 Sir.7.40 |  | What would one neglected visit show under the last maxim?
Favour reaches even the dead and mourners. The sick should be visited promptly. If neglect in a particular case counts as sin, the final maxim precludes describing that act as one done with the last end in mind. -/
theorem memoryOfEnd (remembers sins neglects : Nat → Prop)
    (maxim : ∀ a, remembers a → ¬ sins a)
    (caseRule : ∀ a, neglects a → sins a) : ∀ a, neglects a → ¬ remembers a := by
  grind

/-! Sir.8.1 Sir.8.2 Sir.8.3 Sir.8.4 Sir.8.5 |  | Why does standing near a king offer no general protection against the reach of money?
The cautions name several hazards of quarrelling, including a wealthy opponent’s lawsuit and a talker’s fire. The example given for money reaches even kings. One such case is enough to exclude immunity by rank. -/
theorem power (king swayed : Nat → Prop)
    (caseOfGold : ∃ p, king p ∧ swayed p) : ¬ ∀ p, king p → ¬ swayed p := by
  grind

/-! Sir.8.6 Sir.8.7 Sir.8.8 |  | Which of the three warnings still applies when the person has been an enemy?
The reader shares exposure to reproof, age and death. In the last case the text appeals to what one would want at one’s own death. Applying that rule to every mortal covers an enemy as well. -/
theorem mortality (mortal enemy rejoice : Nat → Prop)
    (common : ∀ p, mortal p)
    (reciprocity : ∀ p, mortal p → ¬ rejoice p) : ¬ ∃ p, enemy p ∧ rejoice p := by
  grind

/-! Sir.8.9 Sir.8.10 Sir.8.11 Sir.8.12 |  | How many links lie between the fathers and a pupil who hears the elders?
The elders learned from their fathers. The pupil who listens to those elders learns to give a timely answer. These form a path of two teaching relations even when no personal contact with the first teachers is recorded. -/
theorem transmission (learnedFrom : Nat → Nat → Prop)
    (answers : Nat → Prop)
    (child elder : Nat)
    (received : ∃ father, learnedFrom elder father)
    (heard : learnedFrom child elder)
    (lesson : ∀ p, learnedFrom p elder → answers p) :
    answers child ∧ ∃ e f, learnedFrom child e ∧ learnedFrom e f := by
  exact ⟨lesson _ heard,elder,by obtain ⟨f,h⟩ := received; exact ⟨f,heard,h⟩⟩

/-! Sir.8.13 Sir.8.14 Sir.8.15 Sir.8.16 Sir.8.17 |  | How much provision is needed if one follows both financial cautions?
The surrounding warnings concern provoking sinners and entanglement in judgment. In the two financial cases, a loan to the stronger is counted lost and a guarantee treated as payable. Allowing for both outlays within one purse bounds each and leaves a definite remainder. -/
theorem surety (loan bond purse : Nat)
    (capacity : loan + bond ≤ purse) :
    loan ≤ purse ∧ bond ≤ purse ∧ purse - loan - bond + (loan + bond) = purse := by
  omega

/-! Sir.8.18 Sir.8.19 Sir.8.20 Sir.8.21 Sir.8.22 |  | Would caution about a travelling companion settle the choice of a confidant?
The bold companion in the desert brings danger where help is absent. The fool and stranger present distinct problems for counsel. If a stranger is also safe to travel with, the restriction on counsel still excludes using every safe companion as a confidant. -/
theorem company (safe stranger confidant : Nat → Prop)
    (limit : ∀ p, stranger p → ¬ confidant p)
    (caseOfTravel : ∃ p, safe p ∧ stranger p) : ¬ ∀ p, safe p → confidant p := by
  grind

/-! Sir.9.1 Sir.9.2 Sir.9.3 Sir.9.4 Sir.9.5 Sir.9.6 |  | Whose actions are constrained by the opening warnings?
The author addresses a man about jealousy at home, company, looking and the disposal of his inheritance. The constraints on his conduct apply independently of whether ruin has already followed. In particular, avoiding financial loss cannot repair disobedience to the first warning. -/
theorem addressee (obeys jealous lostInheritance : Prop)
    (first : obeys → ¬ jealous) : jealous ∧ ¬ lostInheritance → ¬ obeys := by
  grind

/-! Sir.9.7 Sir.9.8 Sir.9.9 Sir.9.10 Sir.9.11 Sir.9.12 Sir.9.13 |  | Do the images of fire make every encounter a reported instance of destruction?
The streets, another’s beauty and drinking with another’s wife are occasions for the warnings. The author appeals to multiple cases of ruin. The existence of several such cases by itself leaves room for an encounter without that outcome. -/
theorem fire : ∃ ruined : Nat → Prop, ruined 0 ∧ ruined 1 ∧ ¬ ruined 2 := by
  exact ⟨(· < 2),by decide,by decide,by decide⟩

/-! Sir.9.14 Sir.9.15 |  | Why can the author recommend keeping an old friend while comparing a new friend to wine?
The comparison allows time to improve the new friendship. If both friendships continue through that interval, the old one keeps its lead in duration even after the new one has aged. -/
theorem wine (oldAge newAge wait : Nat)
    (older : newAge < oldAge) :
    ∀ target ≤ wait, target ≤ newAge + wait ∧ newAge + wait < oldAge + wait := by
  omega

/-! Sir.9.16 Sir.9.17 Sir.9.18 Sir.9.19 Sir.9.20 |  | When does the second precaution about the powerful become relevant?
The author warns against envying the unjust and approaching a man with power to kill. He then supplies a rule for the case of approach. An actual approach with a fault breaches the fallback precaution whether or not the threatened death follows. -/
theorem distance (approaches fault death careful : Prop)
    (fallback : careful → approaches → ¬ fault) : approaches ∧ fault ∧ ¬ death → ¬ careful := by
  grind

/-! Sir.9.21 Sir.9.22 Sir.9.23 Sir.9.24 Sir.9.25 |  | What distinguishes the praise of speech from the warning about speaking too much?
Chosen company and discussion of commandments precede three standards of praise, the artisan’s handiwork, the ruler’s wisdom and the elder’s sense. If praise for a ruler’s words requires wisdom, a rash ruler who lacks it cannot secure that praise by volume. -/
theorem discernment (praised wise voluble : Nat → Prop)
    (criterion : ∀ p, praised p → wise p)
    (caseOfSpeech : ∃ p, voluble p ∧ ¬ wise p) : ¬ ∀ p, voluble p → praised p := by
  grind

/-! Sir.10.1 Sir.10.2 Sir.10.3 Sir.10.4 Sir.10.5 |  | How does the comparison of a city to its ruler reach the inhabitants?
Prudence is linked to steadiness and an inhabited city. The neighbouring comparison says the inhabitants resemble their ruler. If prudence is the trait transmitted in this comparison, a prudent ruler with residents supplies both witnesses the claim needs. -/
theorem city (prudent resident : Nat → Prop)
    (ruler : Nat)
    (town : prudent ruler → ∃ p, resident p)
    (likeness : ∀ p, resident p → prudent ruler → prudent p) :
    prudent ruler → ∃ p, resident p ∧ prudent p := by
  grind

/-! Sir.10.6 Sir.10.7 Sir.10.8 Sir.10.9 Sir.10.10 Sir.10.11 Sir.10.12 Sir.10.13 |  | How long is a throne guaranteed to the king in the physician’s comparison?
Injury can cost a people its kingdom, and covetousness a man his own soul. The physician and the short sickness introduce a sharper limit on power. A ruler alive today and dead tomorrow witnesses the failure of even a one-day guarantee. -/
theorem tomorrow (reigns lives : Nat → Prop)
    (today : Nat)
    (king : reigns today)
    (mortal : ¬ lives (today + 1))
    (condition : ∀ d, reigns d → lives d) : ¬ ∀ d, reigns d → reigns (d + 1) := by
  grind

/-! Sir.10.14 Sir.10.15 Sir.10.16 Sir.10.17 Sir.10.18 Sir.10.19 Sir.10.20 Sir.10.21 |  | Why are the images of a replacement ruler and a replacement planting relevant to remembrance?
The account traces pride to departure from God and follows its effects in thrones, roots and lands. The closing contrast in memory distinguishes the proud former holder from the humble successor wherever those two descriptions apply. -/
theorem succession (proud humble remembered : Nat → Prop)
    (erased : ∀ p, proud p → ¬ remembered p)
    (kept : ∀ p, humble p → remembered p) : ∀ a b, proud a ∧ humble b → a ≠ b := by
  grind

/-! Sir.10.22 Sir.10.23 Sir.10.24 Sir.10.25 Sir.10.26 Sir.10.27 Sir.10.28 |  | Can a servant outrank a free person under the measures of honour in this passage?
The author names rich and poor, the chief and judge, then describes free people serving a wise servant. Given such a pair, the social title servant cannot exclude having someone free serve its bearer. -/
theorem rank (servant free : Nat → Prop)
    (serves : Nat → Nat → Prop)
    (caseOfWisdom : ∃ a b, free a ∧ servant b ∧ serves a b) :
    ¬ ∀ b, servant b → ∀ a, serves a b → ¬ free a := by
  grind

/-! Sir.10.29 Sir.10.30 Sir.10.31 Sir.10.32 Sir.10.33 Sir.10.34 |  | Does the comparison of honour before and after prosperity run both ways?
The labourer is preferred to the boasting man without bread. The closing lines distinguish honour gained through discipline in poverty from honour dependent on wealth. The stated inference from honour in poverty to honour in wealth leaves the reverse direction open. -/
theorem changingWealth (whenPoor whenRich : Nat → Prop)
    (increase : ∀ p, whenPoor p → whenRich p)
    (fortune : ∃ p, whenRich p ∧ ¬ whenPoor p) :
    (∀ p, ¬ whenRich p → ¬ whenPoor p) ∧ ¬ (∀ p, whenRich p → whenPoor p) := by
  grind

/-! Sir.11.1 Sir.11.2 Sir.11.3 Sir.11.4 Sir.11.5 Sir.11.6 |  | What does the bee contribute to the warnings about appearances?
The humble may be raised up, unlikely rulers crowned and mighty people brought down. The bee supplies a smaller counterexample to the same kind of inference. Its small size coexists with fruit of the first sweetness. -/
theorem bee (small sweetest : Nat → Prop)
    (bee : Nat)
    (size : small bee)
    (fruit : sweetest bee) : ¬ ∀ x, small x → ¬ sweetest x := by
  grind

/-! Sir.11.7 Sir.11.8 Sir.11.9 Sir.11.10 |  | How early may an answer that assigns blame be given?
The reader is to inquire before blame, hear before an answer and avoid interrupting. An answer containing blame must satisfy both timing conditions as well as concern an appropriate matter. Neither single condition sets the whole lower bound. -/
theorem hearing (inquiry finish reply : Nat) :
    inquiry < reply ∧ finish < reply ↔ max inquiry finish < reply := by
  omega

/-! Sir.11.11 Sir.11.12 Sir.11.13 Sir.11.14 Sir.11.15 Sir.11.16 Sir.11.17 |  | Can effort be inferred from an improvement in worldly condition?
A man who labours in haste is left in want while a weak and inactive man is raised. The author locates changes of fortune with God and goes on to distinguish abiding gifts. The two cases defeat both directions of a proposed equivalence between activity and advancement. -/
theorem effort (active raised : Nat → Prop)
    (toiler poor : Nat)
    (one : active toiler ∧ ¬ raised toiler)
    (two : ¬ active poor ∧ raised poor) :
    ¬ (∀ p, active p → raised p) ∧ ¬ (∀ p, raised p → active p) := by
  grind

/-! Sir.11.18 Sir.11.19 Sir.11.20 Sir.11.21 Sir.11.22 Sir.11.23 Sir.11.24 |  | What temporal limit does the passage set on the saver’s claim to eat his goods alone?
The rich saver announces rest but must leave his goods to others. The appeal to keep the covenant and the sudden enrichment of the poor answer the assumption that a present condition fixes the future. A transfer after the boast refutes permanent sole enjoyment. -/
theorem aloneWithGoods (alone : Nat → Prop)
    (boast dies : Nat)
    (later : boast < dies)
    (transfer : ¬ alone dies) : ¬ ∀ d, boast ≤ d → alone d := by
  exact fun h => transfer (h dies (Nat.le_of_lt later))

/-! Sir.11.25 Sir.11.26 Sir.11.27 Sir.11.28 Sir.11.29 Sir.11.30 |  | Why postpone a final appraisal when a single hour can eclipse years of delight?
The reader is to remember evil in good days and good in evil ones. An hour’s affliction may displace earlier memories. If all works are disclosed at the end, an appraisal made while even one remains hidden cannot yet be that final disclosure. -/
theorem lastDay (shown : Nat → Nat → Prop)
    (now last : Nat)
    (incomplete : ∃ a, ¬ shown now a)
    (finalDay : ∀ a, shown last a) : now ≠ last := by
  grind

/-! Sir.11.31 Sir.11.32 Sir.11.33 Sir.11.34 Sir.11.35 Sir.11.36 |  | How many guests are needed to defeat an indiscriminate rule of hospitality?
A spy among guests may turn good to evil. As a single spark can become a great fire, a single destructive guest suffices to defeat a policy that admits all while excluding every such threat. -/
theorem guest (admits threatens : Nat → Prop)
    (one : ∃ g, threatens g)
    (safety : ∀ g, threatens g → ¬ admits g) : ¬ ∀ g, admits g := by
  grind

/-! Sir.12.1 Sir.12.2 Sir.12.3 |  | Which source of recompense remains if the recipient cannot repay?
The instruction to know the recipient introduces the case of the just person. A reward can come from that person or from the Lord. Given the promise and the absence of a human return, the second source remains. -/
theorem sourceOfReturn (helpsJust repaidByRecipient repaidByGod : Prop)
    (promise : helpsJust → repaidByRecipient ∨ repaidByGod) :
    helpsJust ∧ ¬ repaidByRecipient → repaidByGod := by
  grind

/-! Sir.12.4 Sir.12.5 Sir.12.6 Sir.12.7 |  | How does the warning calculate the loss in its example of aid turned against the giver?
The directions distinguish several classes of recipient and warn of a particular reversal of power. The adverse return is described as twice the good given. On that comparison the excess over the original amount equals the gift. -/
theorem double (gift harm : Nat)
    (figure : harm = 2 * gift) : harm - gift = gift ∧ (0 < gift → gift < harm) := by
  omega

/-! Sir.12.8 Sir.12.9 Sir.12.10 Sir.12.11 Sir.12.12 |  | Why can prosperity fail as a test of friendship even in the presence of apparent deference?
An enemy may crouch and seek a seat beside the host. The preceding lines contrast a friend unrecognized in prosperity with one recognized in adversity. For the same friend those two tests can have different results. -/
theorem testInAdversity (friend knownInPlenty knownInTrouble : Nat → Prop)
    (one : ∃ p, friend p)
    (first : ∀ p, friend p → ¬ knownInPlenty p)
    (second : ∀ p, friend p → knownInTrouble p) : ∃ p, knownInTrouble p ∧ ¬ knownInPlenty p := by
  grind

/-! Sir.12.13 Sir.12.14 Sir.12.15 Sir.12.16 Sir.12.17 Sir.12.18 Sir.12.19 |  | Do both tears and an offer of help establish fidelity?
The enchanter and the wild beasts introduce the danger of keeping harmful company. A companion can depart at decline, and an enemy can weep and offer apparent help while undermining a person. The last case defeats a test requiring both outward signs. -/
theorem tears (tears offersHelp undermines : Nat → Prop)
    (enemy : ∃ p, tears p ∧ offersHelp p ∧ undermines p) :
    ¬ ∀ p, tears p ∧ offersHelp p → ¬ undermines p := by
  grind

end Bible.SirachHousehold
