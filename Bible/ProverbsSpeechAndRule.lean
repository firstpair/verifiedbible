import Bible.Catalog

namespace Bible.ProverbsSpeechAndRule

/-! Pro.14.1 Pro.14.2 Pro.14.3 Pro.14.11 |  | Can contempt for the upright coexist with the survival of their house?
A wise builder preserves a household. The person on a bad path despises the upright, yet the dwelling of the just flourishes. Such a household refutes the idea that contempt predicts domestic ruin. -/
theorem builder (upright fears despised thrives built : Prop)
    (neighbour : upright → fears → despised)
    (house : upright → thrives)
    (wisdom : upright → built)
    (family : upright ∧ fears) : built ∧ ¬ (despised → ¬ thrives) := by
  grind

/-! Pro.14.5 Pro.14.25 |  | Which two consequences distinguish the faithful witness from the double dealer?
A faithful witness refrains from lying and delivers lives. A deceitful witness lies. The first property alone excludes double dealing, while the second supplies a positive reason to seek the faithful witness. -/
theorem witness (faithful doubleDealer lies rescues : Prop)
    (truth : faithful → ¬ lies)
    (deceit : doubleDealer → lies)
    (delivery : faithful → rescues) : faithful → rescues ∧ ¬ doubleDealer := by
  grind

/-! Pro.14.6 Pro.14.7 Pro.14.8 Pro.14.15 Pro.14.16 Pro.14.18 |  | Is looking for knowledge the same as obtaining it?
The prudent consider their steps, seek knowledge and avoid evil. The scorner also searches, but fails to find wisdom. This one failed search defeats the universal implication even when the prudent succeed. -/
theorem seekWisdom (seeks finds considers avoids : Nat → Prop)
    (scorner : ∃ x, seeks x ∧ ¬ finds x)
    (prudent : ∃ x, seeks x ∧ considers x ∧ finds x ∧ avoids x) :
    ∃ x y, x ≠ y ∧ seeks x ∧ seeks y ∧ finds x ∧ ¬ finds y ∧ considers x ∧ avoids x := by
  obtain ⟨y,s,f⟩ := scorner
  obtain ⟨x,t,c,g,a⟩ := prudent
  exact ⟨x,y,fun e => f (e ▸ g),t,s,g,f,c,a⟩

/-! Pro.14.9 Pro.14.10 Pro.14.13 |  | What can an observer infer about the heart from laughter?
Laughter can mock sin and can also mingle with sorrow. A heart knows its own bitterness. A single instance of laughter alongside private sorrow rules out an outsider’s proposed test for freedom from grief. -/
theorem mixedLaughter (laughs bitter mocks : Nat → Prop)
    (mixture : ∃ x, laughs x ∧ bitter x)
    (folly : ∃ y, laughs y ∧ mocks y) : ¬ (∀ x, laughs x → ¬ bitter x) ∧ ∃ y, mocks y := by
  obtain ⟨x,l,b⟩ := mixture
  obtain ⟨y,_,m⟩ := folly
  exact ⟨fun h => h x l b,y,m⟩

/-! Pro.14.14 Pro.14.19 Pro.14.24 Pro.14.32 |  | How does the image at the gates express the final ranking?
The good person stands above the fool, wisdom is crowned and the wicked bow at the gates. If bowing there marks the lower rank, a wicked person bowing to the just cannot claim a higher station even when the just face death with only hope. -/
theorem reversal (good wicked : Nat)
    (bows hopeful : Prop)
    (gate : bows → wicked < good)
    (scene : bows)
    (death : hopeful) : hopeful ∧ ¬ (good ≤ wicked) := by
  exact ⟨death,Nat.not_le.mpr (gate scene)⟩

/-! Pro.14.17 Pro.14.29 |  | What double consequence does impatience have?
Impatience both produces folly and exalts it. Patience is governed by wisdom. If wisdom excludes publicly exalting folly, the same response cannot meet both descriptions. -/
theorem temper (patient hasty foolish displays wise : Prop)
    (act : hasty → foolish)
    (display : hasty → displays)
    (control : patient → wise)
    (incompatible : wise → ¬ displays) : hasty → foolish ∧ ¬ patient := by
  grind

/-! Pro.14.20 Pro.14.21 Pro.14.22 Pro.14.31 |  | Does the neighbour’s contempt give anyone permission to despise the poor?
The first saying reports social contempt. The next judges contempt sinful and calls mercy blessed. Pity honours the Maker and oppression reproaches him. A neighbour following the reported pattern therefore incurs the judgment even in a society where it is common. -/
theorem poorNeighbour (despises sins pities blessed honours oppresses reproaches : Prop)
    (judgment : despises → sins)
    (mercy : pities → blessed ∧ honours)
    (abuse : oppresses → reproaches) :
    despises ∧ oppresses ∨ pities → (sins ∧ reproaches) ∨ (blessed ∧ honours) := by
  grind

/-! Pro.14.26 Pro.14.27 |  | What extends beyond the person who fears the Lord?
The fountain image concerns escape from ruin. The preceding image of strength adds hope for the children. Where both assurances hold, lack of hope for the children is a counterexample to treating escape alone as sufficient evidence of this fear. -/
theorem refuge (fears strong childrenHope escapes : Prop)
    (refuge : fears → strong ∧ childrenHope)
    (fountain : fears → escapes) :
    (fears → childrenHope ∧ escapes) ∧ (escapes ∧ ¬ childrenHope → ¬ fears) := by
  grind

/-! Pro.14.28 Pro.14.34 Pro.14.35 |  | Can national greatness, royal dignity and a servant’s standing be evaluated separately?
Justice raises the nation, a numerous people dignify the king and wisdom wins favour for a servant. A small population is consistent with just rule and an approved servant. A concrete assignment separates the three measures. -/
theorem royalScales :
    ∃ just many wise raised dignity favour : Prop, (just → raised) ∧ (many ↔ dignity) ∧ (wise → favour) ∧ just ∧ wise ∧ raised ∧ favour ∧ ¬ dignity := by
  exact ⟨True,False,True,True,False,True,id,Iff.rfl,id,trivial,trivial,trivial,trivial,id⟩

/-! Pro.15.1 Pro.15.4 Pro.15.18 |  | Can an angry exchange be interrupted after it has begun?
Harsh words and a hot temper provoke strife. A patient and gentle answer can quiet an existing quarrel. The time difference lets the initial provocation and the later peacemaking both have their stated effects. -/
theorem mildAnswer (wrath : Nat → Prop)
    (harsh patient mild : Prop)
    (provokes : harsh → wrath 0)
    (appeases : patient → mild → wrath 0 → ¬ wrath 1) :
    harsh ∧ patient ∧ mild → wrath 0 ∧ ¬ wrath 1 := by
  grind

/-! Pro.15.2 Pro.15.7 Pro.15.14 Pro.15.23 |  | How does a wise person act first as hearer and then as speaker?
The heart seeks instruction while the lips distribute knowledge. A timely word adds joy to speaking. The wise person described here cannot be classified as someone who only gathers and never gives. -/
theorem knowledgeInMotion (wise seeks shares timely glad : Prop)
    (heart : wise → seeks)
    (lips : wise → shares)
    (season : shares → timely → glad) : wise ∧ timely → glad ∧ ¬ (seeks ∧ ¬ shares) := by
  grind

/-! Pro.15.3 Pro.15.11 Pro.15.26 |  | Does leaving a public place make an evil thought invisible to God?
The claim of sight ranges over every place and both good and evil. Hearts too are before God, and evil thoughts receive judgment. A proposed hiding place would have to be an exception to universal sight. -/
theorem unseenThought (seen evil judged : Nat → Prop)
    (sight : ∀ place, seen place)
    (thought : ∀ place, seen place → evil place → judged place) :
    ¬ ∃ place, evil place ∧ ¬ judged place := by
  exact fun ⟨x,h,n⟩ => n (thought x (sight x) h)

/-! Pro.15.5 Pro.15.6 Pro.15.10 Pro.15.12 Pro.15.31 Pro.15.32 |  | Where does acceptance of a rebuke place the hearer?
Acceptance brings prudence and understanding and a place among the wise. A corrupt person who refuses their company cannot complete that path. The adjoining contrast between household strength and trouble shows why the instruction is given at home. -/
theorem deliberateHearing (accepts prudent understands among refuses just strong : Prop)
    (father : accepts → prudent)
    (ear : accepts → among)
    (soul : accepts → understands)
    (avoidance : refuses → ¬ among)
    (house : just → strong) : just ∧ accepts → strong ∧ prudent ∧ understands ∧ ¬ refuses := by
  grind

/-! Pro.15.8 Pro.15.9 Pro.15.28 Pro.15.29 |  | Is an offering alone enough to warrant confidence that a petitioner is heard?
The text rejects the wicked person’s sacrifice along with the way of life it accompanies. The just study obedience and their prayer is heard. A concrete rejected offering defeats a claim that every offering is acceptable. -/
theorem petition (offers accepted just obedient heard : Nat → Prop)
    (victim : ∃ x, offers x ∧ ¬ accepted x)
    (prayer : ∀ x, just x → heard x)
    (mind : ∀ x, just x → obedient x) :
    ¬ (∀ x, offers x → accepted x) ∧ ∀ x, just x → obedient x ∧ heard x := by
  obtain ⟨x,h,n⟩ := victim
  exact ⟨fun all => n (all x h),fun y j => ⟨mind y j,prayer y j⟩⟩

/-! Pro.15.13 Pro.15.15 Pro.15.16 Pro.15.17 |  | How can a meal of herbs be ranked above a fatted calf?
A glad heart and a secure mind change the experience of the meal. The two comparisons prefer little with reverence and herbs with love to wealth with unrest and meat with hatred. In an additive model the relational advantage must exceed the difference in food value. -/
theorem dinner (herbs calf love hatred : Int) :
    herbs + love > calf + hatred ↔ love - hatred > calf - herbs := by
  omega

/-! Pro.15.19 Pro.15.20 Pro.15.21 Pro.15.24 |  | What connects the wise son’s effect on his father with his own destination?
A wise son gives his father joy, straightens his steps and takes the higher way to avoid the depths. On the stated reading of straight steps as avoiding the thorn hedge, this joins the domestic and road images. -/
theorem straightSteps (wise joy straight obstructed high avoids : Prop)
    (son : wise → joy)
    (steps : wise → straight)
    (hedge : straight → ¬ obstructed)
    (path : wise → high)
    (goal : high → avoids) : wise → joy ∧ ¬ obstructed ∧ avoids := by
  grind

/-! Pro.15.22 |  | Does the proverb say what happens with a single counsellor?
No counsel is linked to collapse and many counsellors to success. Even when many is modelled as two or more, both possible outcomes for exactly one satisfy the endpoints. -/
theorem counsellors :
    ∃ succeeds failsAtOne : Nat → Prop, ¬ succeeds 0 ∧ ¬ failsAtOne 0 ∧ (∀ n, 2 ≤ n → succeeds n ∧ failsAtOne n) ∧ succeeds 1 ∧ ¬ failsAtOne 1 := by
  refine ⟨fun n => 1 ≤ n,fun n => 2 ≤ n,by decide,by decide,?_,by decide,by decide⟩
  intro n hn
  exact ⟨by omega,hn⟩

/-! Pro.15.25 Pro.15.27 Pro.15.33 |  | How do pride, greed and humility affect the security of a household?
Pride threatens the house, greed troubles it and the widow’s boundary is strengthened. Humility precedes glory. A secure household free of both dangers cannot appeal to either pride or greedy gain as the path to glory. -/
theorem boundaries (proud greedy falls troubled widow boundary glory humble : Prop)
    (house : proud → falls)
    (gain : greedy → troubled)
    (protection : widow → boundary)
    (order : glory → humble) :
    widow ∧ glory ∧ ¬ falls ∧ ¬ troubled → boundary ∧ humble ∧ ¬ (proud ∨ greedy) := by
  grind

/-! Pro.16.1 Pro.16.2 Pro.16.3 Pro.16.4 Pro.16.9 Pro.16.33 |  | What role is left to human action when God directs the outcome?
Preparing the heart, arranging a route and casting lots are human acts in this sequence. Governance of speech, direction of steps and disposition of the lot belong to God. Modelling each case as a separate pair makes the two roles compatible even where the same work is in view. -/
theorem plansAndLots (human divine : Nat → Prop)
    (heart : human 0 ∧ divine 0)
    (steps : human 1 ∧ divine 1)
    (lot : human 2 ∧ divine 2) :
    (∀ i, i < 3 → human i ∧ divine i) ∧ ¬ (∀ i, human i → ¬ divine i) := by
  constructor
  · intro i h
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    grind
  · exact fun h => h 2 lot.1 lot.2

/-! Pro.16.5 Pro.16.6 Pro.16.7 Pro.16.17 |  | What can neither an ally nor a sacrifice secure for a proud person?
Joining hands leaves pride subject to judgment. Justice is preferred to sacrifice. The way that pleases God brings even enemies to peace, while reverence and justice turn a person from evil. Association and ritual alone cannot turn a proud person’s way into one that pleases. -/
theorem acceptableWay (proud allied offers pleasing peace fears just avoids : Prop)
    (pride : proud → ¬ pleasing)
    (enemies : pleasing → peace)
    (departure : fears ∨ just → avoids) :
    (allied ∧ offers ∧ proud → ¬ pleasing) ∧ (pleasing ∧ just → peace ∧ avoids) := by
  grind

/-! Pro.16.8 Pro.16.16 Pro.16.19 Pro.16.32 |  | What common ordering links the four judgments about what is better?
Justice outranks unjust riches, wisdom and prudence outrank precious metals, humility outranks spoils and self-rule outranks conquest. If a single assessor respects each strict comparison then even the total of the preferred scores must exceed that of the rejected scores. -/
theorem betterThan (justice profit wisdom gold humility spoils mastery conquest : Nat)
    (little : profit < justice)
    (purchase : gold < wisdom)
    (meek : spoils < humility)
    (patient : conquest < mastery) :
    profit + gold + spoils + conquest + 4 ≤ justice + wisdom + humility + mastery := by
  omega

/-! Pro.16.10 Pro.16.11 Pro.16.12 Pro.16.13 |  | What condition of a stable throne also bears on a merchant’s weights?
The king’s judgment and the weights in the bag answer to justice. If a deceitful measure violates justice, a judgment endorsing it cannot qualify as the just act that establishes a throne. Right speech is welcome there. -/
theorem kingAndBalance (justVerdict confirmsFalseWeight establishes rightSpeech welcome : Prop)
    (measure : confirmsFalseWeight → ¬ justVerdict)
    (throne : establishes → justVerdict)
    (lips : rightSpeech → welcome) :
    establishes ∧ rightSpeech → ¬ confirmsFalseWeight ∧ welcome := by
  grind

/-! Pro.16.14 Pro.16.15 |  | What intervenes between the king’s deadly anger and his life-giving smile?
The wise person pacifies anger. Clemency is compared to late rain. If pacification is followed by favour in a given case, the threatened person reaches the life associated with that favour. -/
theorem latterRain (anger wise pacified favour life : Prop)
    (appeal : wise → anger → pacified)
    (change : pacified → favour)
    (smile : favour → life) : anger ∧ wise → life := by
  grind

/-! Pro.16.18 Pro.16.19 Pro.16.31 |  | Does age alone fulfil the condition on the crown of dignity?
Justice accompanies the honoured grey head. Humility is preferred to the company of the proud whose fall approaches. A model with a proud elder who falls and a just elder who is crowned shows why age cannot replace justice. -/
theorem crown :
    ∃ old just proud crowned falls : Bool → Prop, (∀ x, old x ∧ just x → crowned x) ∧ (∀ x, proud x → falls x) ∧ old true ∧ just true ∧ old false ∧ proud false ∧ ¬ crowned false := by
  exact ⟨fun _ => True,fun x => x = true,fun x => x = false,fun x => x = true,fun x => x = false,fun _ h => h.2,fun _ h => h,trivial,rfl,trivial,rfl,by decide⟩

/-! Pro.16.20 Pro.16.21 Pro.16.22 Pro.16.23 Pro.16.24 |  | How does wisdom of heart reach someone else’s lips and ears?
Wisdom instructs its possessor’s mouth and gives speech grace. When that training produces well-ordered words they bring sweetness and health to a hearer. The separate promise of blessing also applies where the speaker trusts the Lord. -/
theorem honeycomb (wise trained ordered sweet health trusts blessed : Prop)
    (heart : wise → trained)
    (practice : trained → ordered)
    (honey : ordered → sweet ∧ health)
    (trust : trusts → blessed) : wise ∧ trusts → blessed ∧ sweet ∧ health := by
  grind

/-! Pro.16.25 Pro.16.27 Pro.16.28 Pro.16.29 Pro.16.30 |  | What makes an attractive invitation an unsafe guide to the end of a road?
A seemingly right path can end in death. A plotting person uses words to kindle conflict and lead a friend down a bad road. A road that attracts a friend and ends badly is sufficient to disprove the claim that attraction guarantees safety. -/
theorem falseRoad (seems invites safe deadly : Nat → Prop)
    (plot : ∃ path, seems path ∧ invites path ∧ deadly path)
    (endOfWay : ∀ path, deadly path → ¬ safe path) :
    ¬ ∀ path, seems path → invites path → safe path := by
  obtain ⟨p,s,i,d⟩ := plot
  exact fun h => endOfWay p d (h p s i)

/-! Pro.16.26 Pro.17.1 |  | Why might the worker’s hunger be satisfied by the better of two unequal meals?
Hunger obliges the worker to labour. A dry morsel with joy is preferred to a full house with strife. When the smaller meal already meets the need, the larger meal can contribute no extra reduction in unmet need. -/
theorem morsel (need morsel feast : Nat)
    (enough : need ≤ morsel)
    (more : morsel < feast) : need - morsel = need - feast ∧ need - feast = 0 := by
  omega

/-! Pro.17.2 Pro.17.6 Pro.17.21 Pro.17.25 |  | Can a son’s place in the family guarantee that he will direct its affairs?
Descendants are described as a crown, yet a foolish son brings sorrow to both parents. The servant who is wise can rule over such sons and apportion the inheritance. This case defeats an unconditional rule that every son stands above every servant. -/
theorem inheritance (son servant wise foolish sorrows : Nat → Prop)
    (rules : Nat → Nat → Prop)
    (home : ∃ x y, servant x ∧ wise x ∧ son y ∧ foolish y)
    (rule : ∀ x y, servant x → wise x → son y → foolish y → rules x y)
    (parents : ∀ y, son y → foolish y → sorrows y) :
    ∃ x y, servant x ∧ son y ∧ rules x y ∧ sorrows y := by
  obtain ⟨x,y,s,w,n,f⟩ := home
  exact ⟨x,y,s,n,rule x y s w n f,parents y n f⟩

/-! Pro.17.3 Pro.17.4 Pro.17.5 Pro.17.7 |  | What does a test of the heart have to consider besides eloquence?
The furnace comparison concerns the heart. Listening to lies, despising the poor and celebrating another’s ruin each matter even when a speaker is eloquent. In the last two cases the text specifies reproach to the Maker and punishment. -/
theorem testOfHeart (eloquent despises celebrates reproaches punished attendsLies evil : Prop)
    (poor : despises → reproaches)
    (ruin : celebrates → punished)
    (ear : evil → attendsLies) :
    eloquent ∧ ¬ reproaches ∧ ¬ punished ∧ ¬ attendsLies → ¬ (despises ∨ celebrates ∨ evil) := by
  grind

/-! Pro.17.8 Pro.17.10 Pro.17.12 Pro.17.16 Pro.17.24 |  | What does the comparison with a hundred stripes imply about learning?
Wisdom is valued like a jewel, yet a fool’s riches cannot buy it. One rebuke of a wise person exceeds the effect of a hundred blows on a fool. Under the additional assumption of equal gains per blow, the gain from each blow must be below a hundredth of the rebuke’s effect. -/
theorem hundredBlows (rebuke eachBlow : Nat)
    (lesson : 100 * eachBlow < rebuke) : eachBlow < rebuke ∧ eachBlow ≤ (rebuke - 1) / 100 := by
  omega

/-! Pro.17.9 Pro.17.11 Pro.17.13 Pro.17.14 Pro.17.19 |  | How can repetition of a grievance extend a quarrel?
Repeated disclosure parts friends, a quarrelsome person seeks disputes, and returning evil keeps it in the house. The water image warns of a small breach. If retelling starts such a breach, the resulting break can cost both peace and friendship. -/
theorem breach (retells parts quarrels retaliates lasts : Prop)
    (story : retells → parts)
    (breach : retells → quarrels)
    (repayment : retaliates → lasts) : retells ∧ retaliates → parts ∧ quarrels ∧ lasts := by
  grind

/-! Pro.17.15 Pro.17.23 Pro.17.26 |  | Why does avoiding only wrongful acquittal fail to ensure a just judgment?
Both acquitting the guilty and condemning the just incur censure. A concealed gift aimed at perverting judgment could induce either. If it causes one of the two wrongs, disapproval follows even without knowing which one. -/
theorem pervertedJudgment (gift acquitsWrongly condemnsJust censured : Prop)
    (bribe : gift → acquitsWrongly ∨ condemnsJust)
    (one : acquitsWrongly → censured)
    (two : condemnsJust → censured) : gift → censured ∧ (¬ acquitsWrongly → condemnsJust) := by
  grind

/-! Pro.17.17 Pro.17.18 |  | Does love at every time require standing surety for a friend?
The friend loves even in distress. The very next proverb calls a handclasp for a friend foolish. Constant love is logically compatible with declining a particular pledge. -/
theorem friendAndPledge :
    ∃ loves pledges foolish : Nat → Prop, (∀ t, loves t) ∧ (∀ t, pledges t → foolish t) ∧ (∃ t, pledges t) ∧ loves 0 ∧ ¬ pledges 0 := by
  exact ⟨fun _ => True,fun t => t = 1,fun t => t = 1,fun _ => trivial,fun _ h => h,⟨1,rfl⟩,trivial,by decide⟩

/-! Pro.17.20 Pro.17.27 Pro.17.28 |  | Can a listener identify wisdom by silence alone?
The keeper of measured speech is wise. A fool who stays silent may receive the same reputation. Since a perverse tongue can bring evil, silence can avoid that sign while leaving the listener’s judgment mistaken. -/
theorem silentFool (silent wise reputed perverse falls : Nat → Prop)
    (appearance : ∀ x, silent x → reputed x)
    (fool : ∃ x, silent x ∧ ¬ wise x)
    (danger : ∀ x, perverse x → falls x) :
    (¬ ∀ x, reputed x → wise x) ∧ (∀ x, ¬ falls x → ¬ perverse x) := by
  obtain ⟨x,s,n⟩ := fool
  exact ⟨fun h => n (h x (appearance x s)),fun y nf p => nf (danger y p)⟩

end Bible.ProverbsSpeechAndRule
