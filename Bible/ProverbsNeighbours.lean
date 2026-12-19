import Bible.Catalog

namespace Bible.ProverbsNeighbours

/-! Pro.18.1 Pro.18.3 Pro.18.5 Pro.18.17 |  | Why should a first account remain open to examination?
A person bent on departure can seek a pretext and the guilty can show contempt. Favouring the wicked bends judgment away from truth. Even self-accusation by the just leaves room for a friend to investigate. -/
theorem reproach (selfAccuses examined favours astray contempt reproach : Prop)
    (friend : selfAccuses → examined)
    (partiality : favours → astray)
    (depth : contempt → reproach) :
    selfAccuses ∧ ¬ astray ∧ ¬ reproach → examined ∧ ¬ (favours ∨ contempt) := by
  grind

/-! Pro.18.4 Pro.18.6 Pro.18.7 Pro.18.8 Pro.18.20 Pro.18.21 |  | Can words that sound harmless still have serious consequences?
The mouth’s fruit returns to its owner and the fool’s quarrelsome speech can be ruinous. The double tongue sounds harmless yet penetrates deeply. If that penetration causes harm, the sound of an utterance cannot certify its safety. -/
theorem fruitOfSpeech (mild piercing harmful : Nat → Prop)
    (doubleTongue : ∃ x, mild x ∧ piercing x)
    (effect : ∀ x, piercing x → harmful x) : ∃ x, mild x ∧ harmful x := by
  obtain ⟨x,m,p⟩ := doubleTongue
  exact ⟨x,m,effect x p⟩

/-! Pro.18.8 Pro.18.9 Pro.19.15 Pro.19.24 |  | What links the idle hand and the person who wastes completed work?
A slothful person can leave food within reach yet fail to eat. A slack worker and a destroyer of work can likewise leave the same amount available for use. In a simple accounting model the amount left by the second equals the first person’s output when waste equals the difference. -/
theorem idleHand (full slack waste : Nat)
    (gap : slack ≤ full) : full - slack = waste ↔ waste ≤ full ∧ full - waste = slack := by
  omega

/-! Pro.18.10 Pro.18.11 Pro.18.12 Pro.18.19 |  | Do the three images of fortification depend on the same resource?
The divine name is a tower for the just, wealth a wall for the rich and fraternal help a fortified city. Thus two of the images remain available to a just person who receives a brother’s help even in poverty. The following warning about pride cautions against assuming exaltation from riches alone. -/
theorem fortifications (just supported rich tower wall city : Prop)
    (refuge : just → tower)
    (wealth : rich → wall)
    (brother : supported → city) :
    (just ∧ supported ∧ ¬ rich → tower ∧ city) ∧ (rich ∧ supported → wall ∧ city) := by
  grind

/-! Pro.18.13 Pro.18.14 Pro.18.15 |  | Which order avoids the folly of answering too early?
The wise ear seeks instruction. Answering before hearing earns confusion. In a conversation with distinct times, avoiding the stated consequence forces hearing to come first. The observation about an angry spirit gives a practical reason to wait. -/
theorem answerTime (hearing answer : Nat)
    (shame : Prop)
    (premature : answer < hearing → shame)
    (separate : answer ≠ hearing)
    (clear : ¬ shame) : hearing < answer := by
  have earlier : ¬ answer < hearing := fun h => clear (premature h)
  omega

/-! Pro.18.16 Pro.18.17 Pro.18.18 |  | What remains after a gift has opened the way to the powerful?
A gift secures access, an account may be examined, and a lot can settle a dispute even between powerful people. In a case where the examination leaves an issue open until the lot, early access cannot be equated with final settlement. -/
theorem accessAndDecision (admission examination decision : Nat)
    (access : admission < examination)
    (pending : examination < decision) : admission + 2 ≤ decision ∧ admission ≠ decision := by
  omega

/-! Pro.18.23 Pro.18.24 Pro.19.1 Pro.19.4 Pro.19.6 Pro.19.7 Pro.19.22 |  | Does a long list of friends settle the comparison between rich and poor?
The rich attract friends and can speak harshly. A poor person can plead and find even relatives gone. Yet the comparison puts an honest poor person above a rich liar. With those two rankings, more friends cannot invariably mean greater worth. -/
theorem richFriends (friends worth : Bool → Nat)
    (popular : friends false < friends true)
    (integrity : worth true < worth false) :
    ¬ ∀ a b, friends a < friends b → worth a ≤ worth b := by
  exact fun h => Nat.not_le.mpr integrity (h false true popular)

/-! Pro.19.5 Pro.19.9 Pro.19.28 Pro.19.29 |  | How does the second warning about false testimony strengthen the first?
Both warnings exclude impunity. One says the liar will not escape and the other that he will perish. The unjust witness also scorns judgment, which is prepared for scorners. Applied together they give several consequences for one witness. -/
theorem twoWitnessWarnings (falseWitness lies punished escapes perishes scorns judged : Prop)
    (first : falseWitness → punished)
    (word : lies → ¬ escapes)
    (second : lies → perishes)
    (contempt : falseWitness → scorns)
    (sentence : scorns → judged) :
    falseWitness ∧ lies → punished ∧ judged ∧ (perishes ∧ ¬ escapes) := by
  grind

/-! Pro.19.2 Pro.19.3 Pro.19.8 Pro.19.20 Pro.19.21 Pro.19.27 |  | How does the instruction to hear now relate to wisdom later?
Lack of knowledge blocks good and hasty steps lead to stumbling. Hearing counsel aims at later wisdom. If the hearer retains prudence and so finds good, the opening warning rules out complete lack of knowledge. -/
theorem laterWisdom (hears retains wise good knows hasty stumbles : Prop)
    (lesson : hears → wise)
    (prudence : retains → good)
    (ignorance : ¬ knows → ¬ good)
    (haste : hasty → stumbles) : hears ∧ retains ∧ ¬ stumbles → wise ∧ knows ∧ ¬ hasty := by
  grind

/-! Pro.19.11 Pro.19.12 Pro.19.19 |  | What is gained by overlooking an injury instead of escalating it?
The learner shows patience in overlooking a wrong. A king’s anger is compared to a lion’s roar and his favour to dew. The impatient person suffers loss and may add another. When each loss is positive the second response strictly worsens the first. -/
theorem patienceAndAnger (initial added : Nat)
    (first : 0 < initial)
    (again : 0 < added) : initial + added > initial ∧ initial + added ≥ 2 := by
  omega

/-! Pro.19.13 Pro.19.14 Pro.19.26 |  | What can a family inheritance fail to secure?
Parents can give houses and wealth while a foolish son grieves his father. Afflicting a father and driving away a mother brings disgrace. A family with an inheritance and such conduct is a counterexample to a guarantee of domestic honour from wealth. -/
theorem familyGifts (inherited foolish afflicts drives grief disgrace : Prop)
    (son : foolish → grief)
    (parents : afflicts → drives → disgrace)
    (caseOne : inherited ∧ foolish ∧ afflicts ∧ drives) :
    grief ∧ ¬ (inherited → ¬ disgrace) := by
  grind

/-! Pro.19.16 Pro.19.17 Pro.19.22 |  | Who stands behind the repayment when a needy person shows mercy?
Even a needy person may show mercy. Aid to the poor counts as a loan to the Lord and carries a promise of repayment. Alongside keeping the commandment, this puts both protection and repayment within reach of the needy giver. -/
theorem loan (needy merciful lends repaid keeps guarded : Prop)
    (gift : merciful → lends)
    (promise : lends → repaid)
    (charge : keeps → guarded)
    (giver : needy ∧ merciful ∧ keeps) : guarded ∧ repaid ∧ ¬ (needy → ¬ lends) := by
  grind

/-! Pro.19.18 Pro.19.25 |  | Does the prospect of learning remove the limit on correction?
The parental instruction pairs correction with a prohibition on aiming at the child’s death. A wise hearer can learn from a rebuke. If a proposed action aims at death, a claimed lesson cannot make it conform to both instructions. -/
theorem limitOnCorrection (conforms corrects aimsAtDeath rebukes wise learns : Prop)
    (boundary : conforms → corrects ∧ ¬ aimsAtDeath)
    (lesson : rebukes → wise → learns) : rebukes ∧ wise ∧ aimsAtDeath → learns ∧ ¬ conforms := by
  grind

/-! Pro.20.1 Pro.20.2 Pro.20.3 Pro.20.22 |  | What can the person who waits for deliverance avoid?
Delight in drunkenness costs wisdom, provoking a king injures the provocateur and withdrawal from a quarrel is honourable. A wise person who avoids self-injury, leaves the quarrel and waits can receive both honour and deliverance. -/
theorem restraint (drinks wise provokes injury leaves honour waits delivered : Prop)
    (wine : drinks → ¬ wise)
    (king : provokes → injury)
    (peace : leaves → honour)
    (promise : waits → delivered) :
    wise ∧ ¬ injury ∧ leaves ∧ waits → ¬ (drinks ∨ provokes) ∧ honour ∧ delivered := by
  grind

/-! Pro.20.4 Pro.20.13 |  | Why does begging in summer come too late in the example?
Cold discourages spring work. By summer the sluggard begs and receives nothing. If opened eyes and work secure a supply of bread, that result is incompatible with the complete lack described in the example. -/
theorem missedSeason (cold idle begs empty awake works bread : Prop)
    (excuse : cold → idle → begs ∧ empty)
    (result : awake → works → bread)
    (want : empty → ¬ bread) : cold ∧ idle → begs ∧ ¬ (awake ∧ works) := by
  grind

/-! Pro.20.5 Pro.20.6 Pro.20.9 Pro.20.27 |  | Can a good reputation settle what a search of the heart will find?
Called merciful and found faithful are different tests. Wisdom draws out hidden counsel as from deep water, and the lamp searches the inner person. A public claim can remain unchanged through a search that uncovers a fault. -/
theorem probe (praised searched fault clean : Prop)
    (lamp : searched → fault)
    (purity : clean → ¬ fault)
    (caseOne : praised ∧ searched) : ¬ (praised → clean) := by
  grind

/-! Pro.20.7 Pro.20.11 Pro.20.12 Pro.20.29 |  | Can a parent’s character and a child’s conduct be assessed separately?
The just parent leaves a blessing. The child’s own inclination is known by observing actions with the senses God made. The images of youthful strength and grey hair distinguish the two generations. Even with a blessing inherited, the proposed test of the child still concerns the child’s actions. -/
theorem generations (parentJust blessed childUpright rightWorks young strong : Prop)
    (inheritance : parentJust → blessed)
    (test : childUpright → rightWorks)
    (youth : young → strong) :
    parentJust ∧ young ∧ ¬ rightWorks → blessed ∧ strong ∧ ¬ childUpright := by
  grind

/-! Pro.20.8 Pro.20.26 Pro.20.28 |  | What protects the king who is charged with driving away evil?
Judgment scatters wrongdoers. Mercy and truth preserve the judge himself, and clemency strengthens his throne. In a case where mercy is exercised as clemency, the same king can do both. -/
theorem lastingThrone (judges scatters merciful truthful safe clement strong : Prop)
    (justice : judges → scatters)
    (preservation : merciful → truthful → safe)
    (exercise : merciful → clement)
    (throne : clement → strong) : judges ∧ merciful ∧ truthful → scatters ∧ safe ∧ strong := by
  grind

/-! Pro.20.10 Pro.20.23 |  | What can happen when a trader uses two weights for the same nominal unit?
The repeated prohibition covers a change of weights as well as a faulty balance. Taking a heavier unit when buying than when selling leaves a surplus even when the nominal count is the same on each side. -/
theorem doubleMeasures (buy sell count : Nat)
    (unequal : sell < buy)
    (traded : 0 < count) : 0 < count * buy - count * sell := by
  exact Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left unequal traded)

/-! Pro.20.14 Pro.20.15 Pro.20.17 |  | What changes between the bargain and the buyer’s departure?
During the bargain the buyer disparages the goods and afterwards boasts. The bread of deceit makes the reverse move from sweet to gravel. The two examples show that an initial valuation can miss a later one in either direction. -/
theorem changingValuation (offer boast sweet gravel : Int)
    (buyer : offer < boast)
    (bread : gravel < sweet) :
    offer ≠ boast ∧ sweet ≠ gravel ∧ offer - boast < sweet - gravel := by
  omega

/-! Pro.20.18 Pro.20.19 |  | Does the need for counsel justify admitting a betrayer of secrets?
Designs are strengthened through counsel, including in war. The warning about a person who discloses secrets limits who can be admitted. A plan with one trusted adviser and one excluded informer meets both instructions. -/
theorem deliberation (admitted leaks : Nat → Prop)
    (plan : ∃ x, admitted x)
    (betrayer : ∃ y, leaks y)
    (rule : ∀ y, leaks y → ¬ admitted y) : ∃ x y, x ≠ y ∧ admitted x ∧ ¬ admitted y := by
  obtain ⟨x,a⟩ := plan
  obtain ⟨y,l⟩ := betrayer
  exact ⟨x,y,fun e => rule y l (e ▸ a),a,rule y l⟩

/-! Pro.20.20 Pro.20.21 Pro.20.25 |  | Can acquiring the inheritance early guarantee a blessed end?
The lamp of one who curses parents goes out, an inheritance rushed at the outset lacks blessing at the end, and retraction after a vow brings ruin. Avoiding all three outcomes rules out all three proposed shortcuts. -/
theorem hastyInheritance (curses lamp hurried blessed retracts ruined : Prop)
    (parents : curses → ¬ lamp)
    (property : hurried → ¬ blessed)
    (vow : retracts → ruined) : lamp ∧ blessed ∧ ¬ ruined → ¬ (curses ∨ hurried ∨ retracts) := by
  grind

/-! Pro.20.27 Pro.20.30 |  | Where do the images of the lamp and the wound overlap?
The lamp searches hidden things and the effect of the blow reaches the inward parts. If an inward fault is both uncovered and removed, search and correction have a common object even though they are different acts. -/
theorem inwardReach (inner examined removed : Nat → Prop)
    (search : ∀ x, inner x → examined x)
    (wound : ∃ x, inner x ∧ removed x) : ∃ x, examined x ∧ removed x := by
  obtain ⟨x,i,r⟩ := wound
  exact ⟨x,search x i,r⟩

/-! Pro.21.1 Pro.21.2 Pro.21.3 Pro.21.4 Pro.21.8 Pro.21.27 |  | What limits the value of a person’s own favourable judgment?
The Lord who directs even the king’s heart weighs human ways. A person can approve a path while offering a wicked sacrifice. Mercy and judgment are preferred to victims. With one such rejected sacrifice, self-approval cannot guarantee acceptance. -/
theorem heartAndOffering (approves wicked accepted : Nat → Prop)
    (ownEyes : ∀ x, approves x)
    (offering : ∃ x, wicked x)
    (weighs : ∀ x, wicked x → ¬ accepted x) : ¬ ∀ x, approves x → accepted x := by
  obtain ⟨x,w⟩ := offering
  exact fun h => weighs x w (h x (ownEyes x))

/-! Pro.21.5 Pro.21.17 Pro.21.20 Pro.21.25 Pro.21.26 |  | How can a household that spends its stores run short despite daily desire?
The diligent build abundance, the slothful refuse work, and a fool spends what the just household stores. For a household with no new production, consumption beyond its store exhausts it regardless of the strength of desire. -/
theorem storedOil (oil spent production : Nat)
    (idle : production = 0)
    (excess : oil < spent) : oil + production - spent = 0 ∧ 0 < spent - (oil + production) := by
  omega

/-! Pro.21.6 Pro.21.7 Pro.21.28 |  | Why are fraud and robbery both unsafe routes to treasure?
Treasure won by lies leads to deadly snares and robbery brings downfall. The later warning adds the fate of a lying witness. If fraud is carried out through that witness, failure of robbery to occur still leaves both dangers of lying. -/
theorem falseProfit (fraud snare robbery downfall testimony perishes : Prop)
    (treasure : fraud → snare)
    (theft : robbery → downfall)
    (witness : testimony → perishes) :
    fraud ∧ testimony ∨ robbery → (snare ∧ perishes) ∨ downfall := by
  grind

/-! Pro.21.9 Pro.21.19 |  | Does the comparison with a quarrelsome household rank the roof against the wilderness?
Both refuges outrank the common house in the two comparisons. Either refuge can still rank above the other. Two orders with the same lowest choice witness the missing comparison. -/
theorem twoRetreats : ∃ a b : Nat → Nat, a 0 < a 1 ∧ a 0 < a 2 ∧ b 0 < b 1 ∧ b 0 < b 2 ∧ a 1 < a 2 ∧ b 2 < b 1 := by
  exact ⟨id,fun i => if i = 1 then 3 else i,by decide⟩

/-! Pro.21.10 Pro.21.13 Pro.21.21 |  | What happens when a person who can hear chooses to close his ear?
The unmerciful neighbour disregards the poor. When the hearer later cries, no answer comes. The pursuit of justice and mercy, by contrast, leads to life and honour. An answered cry precludes the specific refusal in the warning. -/
theorem unansweredCry (closes cries answered seeks life honour : Prop)
    (poor : closes → cries ∧ ¬ answered)
    (mercy : seeks → life ∧ honour) : answered ∧ seeks → ¬ closes ∧ life ∧ honour := by
  grind

/-! Pro.21.11 Pro.21.12 Pro.21.16 Pro.21.29 |  | What two routes to instruction are open to an observer?
A learner can grow wiser by seeing punishment and gain knowledge by following the wise. The just examine the house of the wicked in order to draw them back and correct their own way. This makes observation compatible with self-correction. -/
theorem correction (observes wiser follows learns just corrects strays lost : Prop)
    (lesson : observes → wiser)
    (company : follows → learns)
    (path : just → corrects)
    (wandering : strays → lost) :
    observes ∧ follows ∧ just ∧ ¬ lost → wiser ∧ learns ∧ corrects ∧ ¬ strays := by
  grind

/-! Pro.21.15 Pro.21.18 |  | How can the same judgment bring joy and dread?
Doing judgment is joy for the just and dread to wrongdoers. The image of one being handed over for the other distinguishes their roles. If joy and dread exclude each other in this event, the two participants cannot be identical. -/
theorem judgment (joy dread : Nat → Prop)
    (just wrongdoer : Nat)
    (one : joy just)
    (other : dread wrongdoer)
    (opposed : ∀ x, joy x → ¬ dread x) : just ≠ wrongdoer := by
  exact fun e => opposed wrongdoer (e ▸ one) other

/-! Pro.21.24 Pro.14.17 Pro.14.29 |  | Which outward response joins the two warnings about anger?
Acting proudly in anger earns the name ignorant. When that same anger is impatient, it also displays folly. The joint conclusion concerns the act that combines the two features. -/
theorem angryPride (proud angry impatient calledIgnorant displaysFolly : Prop)
    (name : proud → angry → calledIgnorant)
    (outburst : impatient → displaysFolly) :
    proud ∧ angry ∧ impatient → ¬ (¬ calledIgnorant ∨ ¬ displaysFolly) := by
  grind

/-! Pro.21.22 Pro.21.23 Pro.21.30 Pro.21.31 |  | How can the wise overcome a strong city while a prepared horse fails to guarantee victory?
Wisdom overcomes a city’s defences and restraint protects the speaker. The closing sayings deny that counsel can thwart God and assign safety to him. A prepared force with no grant of safety is a counterexample to a guarantee based on equipment alone. -/
theorem cityAndHorse (horse grant safe wise scales guards spared : Prop)
    (city : wise → scales)
    (tongue : guards → spared)
    (deliverance : safe → grant)
    (campaign : horse ∧ ¬ grant) : (wise ∧ guards → scales ∧ spared) ∧ ¬ (horse → safe) := by
  grind

/-! Pro.22.1 Pro.22.2 Pro.22.3 Pro.22.4 Pro.22.7 |  | Can unequal economic power imply different makers?
The borrower serves the lender and the rich rule over the poor. The opening sayings place a good name above riches and explicitly give rich and poor the same maker. The latter premise defeats any claim that rule requires distinct origins. -/
theorem commonMaker (maker : Nat → Nat)
    (rules : Nat → Nat → Prop)
    (rich poor : Nat)
    (common : maker rich = maker poor)
    (debt : rules rich poor) : ¬ ∀ a b, rules a b → maker a ≠ maker b := by
  exact fun h => h rich poor debt common

/-! Pro.22.6 Pro.22.15 |  | Can early correction change what persists into old age?
A way learned in youth is retained in old age. Correction drives out folly while the learner is still young. If the settled way is the one left after correction, the maxim of persistence preserves the change. -/
theorem formedWay (before settled old : Nat)
    (removed : before ≠ settled)
    (persists : settled = old) : before ≠ old ∧ old = settled := by
  exact ⟨fun h => removed (h.trans persists.symm),persists.symm⟩

/-! Pro.22.8 Pro.22.9 Pro.22.16 Pro.22.22 Pro.22.23 |  | What can reverse the oppressor’s apparent gain?
The one who enriches himself at a poor person’s expense gives to someone richer and falls into need. The judge takes up the cause at the gate. Sowing iniquity yields evil, while sharing bread brings blessing. An outlay greater than the initial gain leaves the oppressor worse off. -/
theorem gainByOppression (gain outlay : Nat)
    (income : 0 < gain)
    (reversal : gain < outlay) : 0 < outlay - gain ∧ gain + 1 ≤ outlay ∧ 1 < outlay := by
  omega

/-! Pro.22.10 Pro.22.11 Pro.22.12 Pro.22.29 |  | Which two people reach the king by different routes?
Purity of heart with gracious speech wins royal friendship. A quick worker stands before kings. With friendship understood to allow an audience, both have access. The warning about unjust words limits any appeal to mere verbal skill. -/
theorem royalAccess (pure gracious friend swift audience unjust wordsStand : Prop)
    (lips : pure → gracious → friend)
    (court : friend → audience)
    (work : swift → audience)
    (truth : unjust → ¬ wordsStand) :
    (pure ∧ gracious ∨ swift) ∧ wordsStand → audience ∧ ¬ unjust := by
  grind

/-! Pro.22.10 Pro.22.24 Pro.22.25 |  | How does avoiding an angry companion reinforce expelling the scoffer?
Sending away the scoffer ends an existing dispute. Avoiding the furious companion prevents one route by which the learner could acquire the habit and be ensnared. Other possible routes remain open. -/
theorem angryCompany (removed contends walks learns ensnared : Prop)
    (expulsion : removed → ¬ contends)
    (examplePath : walks → learns → ensnared) :
    removed ∧ ¬ ensnared → ¬ contends ∧ ¬ (walks ∧ learns) := by
  grind

/-! Pro.22.13 Pro.22.14 |  | What difference is there between the lion and the pit in these sayings?
The lion in the street is reported as the sluggard’s own claim. The pit is a warning in the narrator’s voice. A model in which the pit is dangerous and the lion merely alleged illustrates why the first speaker’s claim cannot establish both dangers. -/
theorem allegedLion : ∃ saysLion lion pit falls : Prop, saysLion ∧ ¬ lion ∧ pit ∧ falls ∧ (falls → pit) := by
  exact ⟨True,False,True,True,trivial,id,trivial,trivial,id⟩

/-! Pro.22.17 Pro.22.18 Pro.22.19 Pro.22.20 Pro.22.21 |  | Why is listening joined to applying the heart?
The teaching passes from ear to heart to lips, with trust in the Lord and a true report to the senders as its goals. If the described training achieves these goals, a hearer unable to answer truthfully has missed at least one stage. -/
theorem returnMessage (listens applies retains speaks trusts answers : Prop)
    (memory : listens → applies → retains)
    (lips : retains → speaks)
    (purpose : retains → trusts)
    (reply : speaks → trusts → answers) : listens ∧ ¬ answers → ¬ applies := by
  grind

/-! Pro.22.26 Pro.22.27 |  | When is a surety exposed to the loss of a bed covering?
The warning supposes that the surety cannot restore the amount due. For a debt larger than the available funds, even paying every available coin leaves a shortfall. The question about the cover concerns the recovery of that remainder. -/
theorem pledgedCover (debt funds paid : Nat)
    (shortfall : funds < debt)
    (possible : paid ≤ funds) : 0 < debt - paid ∧ debt - funds ≤ debt - paid := by
  omega

/-! Pro.22.28 Pro.23.10 Pro.23.11 |  | Whose claim survives the absence of a parent at the boundary?
The older rule protects the boundary fixed by the fathers. The later warning specifically bars entry into an orphan’s field and names a strong kinsman to plead the case. Holding an invader answerable requires no living parent in the model. -/
theorem fieldBoundary (crosses enters orphan answerable violates : Prop)
    (ancient : crosses → violates)
    (kinsman : enters → orphan → answerable) :
    orphan ∧ (crosses ∨ enters) → violates ∨ answerable := by
  grind

/-! Pro.23.1 Pro.23.2 Pro.23.3 Pro.23.6 Pro.23.7 Pro.23.8 |  | Why is an invitation to eat insufficient evidence of goodwill?
The prince’s food may be deceptive. The envious host explicitly invites a guest whose interests he does not share. That second table supplies a counterexample to judging a host by the invitation alone. -/
theorem invitation (invites goodwill loss : Nat → Prop)
    (table : ∃ h, invites h ∧ ¬ goodwill h ∧ loss h) :
    ¬ ∀ h, invites h → goodwill h ∨ ¬ loss h := by
  obtain ⟨h,i,n,l⟩ := table
  exact fun rule => (rule h i).elim n (fun no => no l)

/-! Pro.23.4 Pro.23.5 Pro.23.17 Pro.23.18 |  | How does the prospect of hope differ from riches that can fly away?
Wealth may leave like an eagle. Hope is promised to the one who perseveres in reverence. If the same person loses riches while retaining hope, the two cannot be identical as measures of that person’s future. -/
theorem twoProspects (rich hope : Nat → Prop)
    (earlier later : Nat)
    (flight : rich earlier ∧ ¬ rich later)
    (promise : hope later) : rich ≠ hope ∧ ∃ t, hope t ∧ ¬ rich t := by
  exact ⟨fun e => flight.2 (e.symm ▸ promise),later,promise,flight.2⟩

/-! Pro.23.9 Pro.23.12 Pro.23.13 Pro.23.14 Pro.23.15 Pro.23.16 Pro.23.19 |  | What is the intended outcome of the father’s appeal for attention?
A fool despises the lesson. The father asks his child to apply ear and heart, describes correction as intended to preserve life and looks for wise speech. When wisdom and right speech result, the two promises of parental joy converge. -/
theorem receptiveEar (applies wise speaks glad rejoices despises : Prop)
    (lesson : applies → wise ∧ speaks)
    (attention : applies → ¬ despises)
    (mind : wise → glad)
    (lips : speaks → rejoices) : applies → (glad ∧ rejoices) ∧ ¬ despises := by
  grind

/-! Pro.23.20 Pro.23.21 Pro.23.29 Pro.23.30 Pro.23.35 |  | Does an adverse experience guarantee that drinking stops?
The feasts lead to poverty and the questions name disputes, wounds and red eyes. The closing speaker still asks when he can seek the drink again. His resolve supplies a counterexample to a rule that harm alone ends desire. -/
theorem drinkAgain (wounded wantsMore : Nat → Prop)
    (episode : ∃ x, wounded x ∧ wantsMore x) : ¬ ∀ x, wounded x → ¬ wantsMore x := by
  obtain ⟨x,w,d⟩ := episode
  exact fun h => h x w d

/-! Pro.23.22 Pro.23.23 Pro.23.24 Pro.23.25 Pro.23.26 |  | What connects the father’s command to hear with the mother’s joy?
The child is to listen to his father, respect his ageing mother and keep wisdom once acquired. A wise child brings joy to the household. If hearing leads to acquisition and wisdom is retained, that joy can reach both parents. -/
theorem familyJoy (listens acquires retains wise fatherJoy motherJoy : Prop)
    (teaching : listens → acquires)
    (keeping : acquires → retains → wise)
    (parents : wise → fatherJoy ∧ motherJoy) :
    listens ∧ (¬ fatherJoy ∨ ¬ motherJoy) → ¬ retains := by
  grind

/-! Pro.23.26 Pro.23.27 Pro.23.28 Pro.22.14 |  | Why does the request for watchful eyes come before the image of the pit?
The ambush threatens an unwary traveller. Under the reading that keeping watch excludes being unwary, the traveller who keeps watch does not meet this stated condition for the ambush. This leaves other dangers undecided. -/
theorem watchfulEyes (keepsWatch unwary encountered : Prop)
    (attention : keepsWatch → ¬ unwary) : keepsWatch → ¬ (encountered ∧ unwary) := by
  grind

/-! Pro.23.29 Pro.23.30 Pro.23.31 Pro.23.32 Pro.23.33 Pro.23.34 |  | Why does a pleasant first taste give the pilot no assurance about the voyage?
The attraction of the cup precedes the bite and confused perception. The final comparison places a sleeping pilot at sea with the stern lost. If control requires both an alert pilot and an intact stern, restoring either one alone would still leave a second impediment. -/
theorem lostStern (controls : Bool → Bool → Prop)
    (alert : ∀ a s, controls a s → a = true)
    (stern : ∀ a s, controls a s → s = true) :
    ¬ controls false false ∧ ¬ controls true false ∧ ¬ controls false true := by
  exact ⟨fun h => Bool.false_ne_true (alert _ _ h),fun h => Bool.false_ne_true (stern _ _ h),fun h => Bool.false_ne_true (alert _ _ h)⟩

end Bible.ProverbsNeighbours
