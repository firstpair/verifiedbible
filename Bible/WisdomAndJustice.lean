import Bible.Catalog

namespace Bible.WisdomAndJustice

/-! Wis.1.1 Wis.1.2 Wis.1.3 Wis.1.4 Wis.1.5 |  | How do the opening words to judges limit the claim to possess wisdom?
Seeking God in simplicity and trusting him accompany the address to judges. Malice and subjection to sin exclude wisdom, while deceit drives away the spirit of discipline. A judge claiming both wisdom and that spirit must therefore exclude all three impediments. -/
theorem fitnessToJudge (wise disciplined malicious enslaved deceitful : Prop)
    (entrance : malicious → ¬ wise)
    (dwelling : enslaved → ¬ wise)
    (flight : deceitful → ¬ disciplined) :
    wise ∧ disciplined → ¬ (malicious ∨ enslaved ∨ deceitful) := by
  grind

/-! Wis.1.6 Wis.1.7 Wis.1.8 Wis.1.9 Wis.1.10 Wis.1.11 |  | Does lowering the volume put a malicious remark beyond judgment?
The argument extends hearing to every voice. It then applies inquiry to unjust words, explicitly including murmuring and obscure speech. Restricting attention to whispers therefore supplies no exception to the two universal premises. -/
theorem quietSpeech (heard unjust judged whispered : Nat → Prop)
    (ear : ∀ x, heard x)
    (inquiry : ∀ x, heard x → unjust x → judged x) :
    ¬ ∃ x, whispered x ∧ unjust x ∧ ¬ judged x := by
  exact fun ⟨x,_,u,n⟩ => n (inquiry x (ear x) u)

/-! Wis.1.12 Wis.1.13 Wis.1.14 Wis.1.15 Wis.1.16 Wis.2.23 Wis.2.24 Wis.2.25 |  | How does the warning against courting death fit the claim that God created for life?
The author denies that God made death. The end of the speech attributes death’s entry to envy, while the wicked are described as summoning it by their own acts. A model separates creation, entry and assent without denying that death is present. -/
theorem sourceOfDeath (madeDeath envy entered consent courts : Prop)
    (creation : ¬ madeDeath)
    (arrival : envy → entered)
    (invitation : consent → courts)
    (account : envy ∧ consent) : entered ∧ courts ∧ ¬ (entered → madeDeath) := by
  grind

/-! Wis.2.1 Wis.2.2 Wis.2.3 Wis.2.4 Wis.2.5 |  | Why does the author mark the speakers’ reasoning as mistaken at the start?
The speakers move from no known return to an end from which no one can return. Their images of smoke, cloud and shadow illustrate disappearance from sight. A possible return unknown to an observer separates the two propositions. -/
theorem unseenReturn :
    ∃ known returns : Nat → Prop, (∀ x, ¬ known x) ∧ (∀ x, known x → returns x) ∧ ¬ (∀ x, ¬ returns x) := by
  exact ⟨fun _ => False,fun x => x = 0,fun _ => id,fun _ h => h.elim,fun h => h 0 rfl⟩

/-! Wis.2.5 Wis.2.6 Wis.2.7 Wis.2.8 Wis.2.9 |  | What extra premise links brevity of life to taking every present pleasure?
The speakers set the rose’s fading beside their call to share in luxury. A short life by itself fixes a time limit. To derive their conclusion they also identify present enjoyment as their whole portion. The model isolates that added valuation. -/
theorem fadingRoses (brief onlyPortion indulge : Prop)
    (rule : brief → onlyPortion → indulge)
    (timeLimit : brief) : (onlyPortion → indulge) ∧ (¬ indulge → ¬ onlyPortion) := by
  grind

/-! Wis.2.9 Wis.2.10 Wis.2.11 Wis.2.12 |  | Whom does “let none of us go without” protect in this speech?
The speakers distribute pleasure among themselves while proposing oppression of another group, including the poor, the widow and the aged. If every member is protected and the poor just person is excluded, the words “of us” cannot cover every person. -/
theorem circleOfStrength (member sheltered : Nat → Prop)
    (poor : Nat)
    (share : ∀ x, member x → sheltered x)
    (oppress : ¬ sheltered poor) : ¬ member poor ∧ ¬ (∀ x, member x) := by
  exact ⟨fun h => oppress (share poor h),fun h => oppress (share poor (h poor))⟩

/-! Wis.2.12 Wis.2.13 Wis.2.14 Wis.2.15 Wis.2.16 |  | Does the opposition rest only on what the just person says?
The speakers object to direct reproof and also to conduct so different from theirs that the sight of him is painful. Silence would remove one complaint while leaving the second available. -/
theorem accusation (reproves differs seen offends : Prop)
    (words : reproves → offends)
    (exampleLife : differs → seen → offends) :
    (reproves ∨ differs ∧ seen → offends) ∧ (differs ∧ seen ∧ ¬ reproves → ¬ (offends → reproves)) := by
  grind

/-! Wis.2.17 Wis.2.18 Wis.2.19 Wis.2.20 Wis.2.21 Wis.2.22 Wis.3.1 Wis.3.2 Wis.3.3 Wis.3.4 |  | Which premise is needed to infer from a shameful death that the victim was abandoned?
The persecutors propose an immediate test of divine sonship. The narrator calls them deceived and describes peace beyond an apparent defeat. Their inference requires equating ultimate protection with escape from the present attack. A counterexample leaves that equation out. -/
theorem proposedExperiment (child sheltered escaped appearsDead peace : Prop)
    (defence : child → sheltered)
    (caseOne : child ∧ appearsDead ∧ ¬ escaped)
    (rest : sheltered → peace) : peace ∧ ¬ (sheltered → escaped) ∧ ¬ (¬ escaped → ¬ child) := by
  grind

/-! Wis.3.1 Wis.3.2 Wis.3.3 Wis.3.4 Wis.3.5 Wis.3.6 |  | Can the unwise and the narrator be describing the same departure?
The unwise take departure for destruction. The narrator describes the departed as at peace and their affliction as a trial like that of gold. With appearance and final condition kept separate, the disagreement concerns the conclusion drawn from the same event. -/
theorem twoObservers (departure seemsLost peace destroyed tried worthy : Prop)
    (appearance : departure → seemsLost)
    (refining : departure → tried ∧ worthy)
    (gift : worthy → peace)
    (rest : peace → ¬ destroyed)
    (event : departure) : tried ∧ ¬ (seemsLost → destroyed) := by
  grind

/-! Wis.3.5 Wis.3.6 Wis.3.7 Wis.3.8 Wis.3.9 |  | How does the trial reverse the public standing of the just?
Those tried and accepted are promised a share in judgment over nations. They themselves were first judged unworthy by onlookers. The promise of understanding to those who trust allows the very person once dismissed to become an informed judge. -/
theorem judgesToCome (dismissed tried accepted trusts understands judges : Nat → Prop)
    (caseOne : ∃ x, dismissed x ∧ tried x ∧ accepted x ∧ trusts x)
    (authority : ∀ x, tried x → accepted x → judges x)
    (knowledge : ∀ x, trusts x → understands x) :
    ∃ x, dismissed x ∧ judges x ∧ understands x := by
  obtain ⟨x,d,t,a,h⟩ := caseOne
  exact ⟨x,d,authority x t a,knowledge x h⟩

/-! Wis.3.10 Wis.3.11 Wis.3.12 Wis.3.13 Wis.3.14 Wis.3.15 |  | How does the blessing of the childless change the sense of fruit?
Unprofitable works are contrasted with the fruit promised to a woman without children and the gift promised to a eunuch. The contrast explicitly permits fruit in the visitation where biological offspring are absent. A measure based only on descendants would miss that case. -/
theorem fruitWithoutChildren (children fruit : Nat → Nat)
    (visit : ∃ x, children x = 0 ∧ 0 < fruit x) : ¬ ∀ x, fruit x ≤ children x := by
  obtain ⟨x,z,p⟩ := visit
  intro h
  have := h x
  omega

/-! Wis.3.16 Wis.3.17 Wis.3.18 Wis.3.19 Wis.4.1 Wis.4.2 Wis.4.3 |  | Why does the length of a life fail to settle the author’s judgment on a lineage?
The passage considers both long survival without honour and early death without hope. The alternative is an enduring memory grounded in virtue. If the two lifespans exhaust the cases, the argument excludes obtaining both honour and hope by varying lifespan alone. -/
theorem duration (long honour hope : Prop)
    (late : long → ¬ honour)
    (early : ¬ long → ¬ hope) : ¬ (honour ∧ hope) := by
  grind

/-! Wis.4.1 Wis.4.2 Wis.4.3 Wis.4.4 Wis.4.5 Wis.4.6 |  | Can abundant branches by themselves prove a tree is secure?
The author contrasts enduring memory with an impressive growth of branches that the wind can uproot. In that image, a brief period of flowering without a firm root ends in loss. The example defeats a judgment made from the branches alone. -/
theorem roots (flourishes rooted blown survives : Prop)
    (growth : flourishes ∧ ¬ rooted)
    (storm : ¬ rooted → blown)
    (loss : blown → ¬ survives) : ¬ (flourishes → survives) := by
  grind

/-! Wis.4.7 Wis.4.8 Wis.4.9 Wis.4.13 Wis.4.16 |  | Can a shorter life outrank a longer one on the chapter’s measure of maturity?
Understanding and an unstained life count as grey hairs. The text can therefore put a youth who has reached perfection above an unjust elder. Two orderings of the same pair make clear which inference from elapsed years would fail. -/
theorem oldAge (years maturity : Bool → Nat)
    (youth : years false < years true)
    (fulfilled : maturity true < maturity false) :
    ¬ ∀ a b, years a ≤ years b → maturity a ≤ maturity b := by
  exact fun h => Nat.not_le.mpr fulfilled (h _ _ (Nat.le_of_lt youth))

/-! Wis.4.10 Wis.4.11 Wis.4.12 Wis.4.13 Wis.4.14 Wis.4.15 |  | What hazard is the early removal said to avert?
Vanity can obscure the good and desire can overturn an innocent mind. The account describes removal from that setting as protection. If either hazard requires continued exposure there, the removal blocks both routes in this case. -/
theorem takenEarly (removed exposed altered deceived : Prop)
    (rescue : removed → ¬ exposed)
    (vanity : altered → exposed)
    (desire : deceived → exposed) : removed → ¬ (altered ∨ deceived) := by
  grind

/-! Wis.4.14 Wis.4.15 Wis.4.16 Wis.4.17 Wis.4.18 Wis.4.19 Wis.4.20 Wis.5.1 Wis.5.2 Wis.5.3 Wis.5.4 Wis.5.5 |  | What changes when the persecutors recognise the person they once despised?
The onlookers saw a death and expected loss of honour. Their later speech identifies the same person among the children of God. If that standing confers honour, the error lay in their earlier prediction about the person they now recognise. -/
theorem recognition (mocked numbered honoured expectedLoss : Nat → Prop)
    (recognition : ∃ x, mocked x ∧ expectedLoss x ∧ numbered x)
    (honour : ∀ x, numbered x → honoured x) : ∃ x, mocked x ∧ honoured x ∧ expectedLoss x := by
  obtain ⟨x,m,e,n⟩ := recognition
  exact ⟨x,m,honour x n,e⟩

/-! Wis.5.3 Wis.5.4 Wis.5.5 Wis.5.6 Wis.5.7 Wis.5.8 Wis.5.13 Wis.5.14 |  | What earlier confidence does the speakers’ confession withdraw?
They once misjudged the just and now admit wandering from truth. Their own account pairs strenuous effort and pride in wealth with an inability to show virtue. The conjunction refutes a proposed test of virtue by effort and wealth. -/
theorem retraction (effort wealth virtue : Nat → Prop)
    (confession : ∃ x, effort x ∧ wealth x ∧ ¬ virtue x) :
    ¬ ∀ x, effort x → wealth x → virtue x := by
  obtain ⟨x,e,w,n⟩ := confession
  exact fun h => n (h x e w)

/-! Wis.5.8 Wis.5.9 Wis.5.10 Wis.5.11 Wis.5.12 Wis.5.13 Wis.5.14 Wis.5.15 |  | What does the arrow add to the images of a ship and a bird?
The ship parts waves, the bird beats the air and the arrow divides it. For the arrow the author says explicitly that the air closes again. If separated water or air is the only trace under consideration, reunion erases that evidence in each example. The speakers apply the comparison to the absence of a lasting mark of virtue. -/
theorem threeTrails (closes trace : String → Prop)
    (sea : closes "keel")
    (wing : closes "wing")
    (shaft : closes "arrow")
    (medium : ∀ i, closes i → ¬ trace i) : ∀ i ∈ ["keel","wing","arrow"], ¬ trace i := by
  intro i h
  apply medium
  simp at h
  grind

/-! Wis.5.15 Wis.5.16 Wis.5.17 |  | How does a guest of one day differ from the promised life of the just?
Dust, froth, smoke and a departing guest signify an end to the first kind of hope. The just are promised lasting life and protection. If one outcome has a last day and the other holds at every later day, the two cannot have the same duration. -/
theorem durationOfHope (passing enduring : Nat → Prop)
    (guest : ∃ n, ∀ t, n < t → ¬ passing t)
    (crown : ∀ t, enduring t) : ∃ t, enduring t ∧ ¬ passing t := by
  obtain ⟨n,h⟩ := guest
  exact ⟨n+1,crown _,h _ (Nat.lt_succ_self _)⟩

/-! Wis.5.18 Wis.5.19 Wis.5.20 Wis.5.21 Wis.5.22 Wis.5.23 Wis.5.24 |  | How does the description move from a single wearer of armour to all creation?
Justice, judgment and equity are named as armour. The subsequent lightning, hail, sea, rivers and wind give the claim about creation several distinct witnesses. The sea and the rivers alone defeat a reading confined to weapons in the sky. -/
theorem armour (engaged airborne : String → Prop)
    (sky : engaged "lightning" ∧ engaged "hail")
    (waters : engaged "sea" ∧ engaged "rivers")
    (wind : engaged "wind")
    (place : ¬ airborne "sea") :
    ¬ (∀ x, engaged x → airborne x) ∧ ∀ x ∈ ["lightning","hail","sea","rivers","wind"], engaged x := by
  refine ⟨fun h => place (h _ waters.1),?_⟩
  intro x hx
  simp at hx
  grind

/-! Wis.6.1 Wis.6.2 Wis.6.3 Wis.6.4 Wis.6.5 Wis.6.6 |  | Does holding delegated power place a judge outside the scope of judgment?
The kings are addressed as recipients of authority and as ministers who have judged wrongly. The giver examines their conduct and thoughts. The presence of a single such ruler disproves exemption by office. -/
theorem delegation (rules receives examined judgedBadly : Nat → Prop)
    (grant : ∀ x, rules x → receives x)
    (review : ∀ x, receives x → examined x)
    (charges : ∃ x, rules x ∧ judgedBadly x) : ∃ x, rules x ∧ examined x ∧ judgedBadly x := by
  obtain ⟨x,h,b⟩ := charges
  exact ⟨x,h,review x (grant x h),b⟩

/-! Wis.6.6 Wis.6.7 Wis.6.8 Wis.6.9 |  | How can equal care for great and small coexist with greater accountability for the mighty?
The creator’s care extends equally to both. The comparison of punishments then tracks differences in power. Assigning equal care and unequal duties shows why the first equality need not transfer to the second comparison. -/
theorem impartiality :
    ∃ care power sanction : Bool → Nat, care false = care true ∧ power false < power true ∧ sanction false < sanction true ∧ (∀ x, sanction x = power x) := by
  exact ⟨fun _ => 1,fun x => if x then 2 else 1,fun x => if x then 2 else 1,rfl,by decide,by decide,fun _ => rfl⟩

/-! Wis.6.10 Wis.6.11 Wis.6.12 Wis.6.13 Wis.6.14 Wis.6.15 Wis.6.16 Wis.6.17 |  | Why might someone who sets out early find wisdom without a long search?
The learner is urged to desire and receive instruction. Wisdom is also pictured as seeking the worthy and waiting at the door. If she arrives before the search and remains there until it begins, the two intervals overlap at the first moment. -/
theorem searchAtDawn (arrives starts leaves : Nat)
    (anticipates : arrives < starts)
    (waiting : starts ≤ leaves) : ∃ t, arrives ≤ t ∧ t ≤ leaves ∧ t = starts := by
  exact ⟨starts,Nat.le_of_lt anticipates,waiting,rfl⟩

/-! Wis.6.18 Wis.6.19 Wis.6.20 Wis.6.21 Wis.6.22 Wis.6.23 |  | Which links carry the desire for wisdom as far as the kingdom?
Desire leads to care for instruction, then to love, keeping the laws, incorruption and nearness to God. The final step reads that nearness as entry into the promised kingdom. Naming the step makes the conclusion’s dependence on it visible. -/
theorem chainToKingdom (desire discipline love keeps incorrupt near kingdom : Prop)
    (start : desire → discipline)
    (care : discipline → love)
    (law : love → keeps)
    (foundation : keeps → incorrupt)
    (approach : incorrupt → near)
    (royal : near → kingdom) : desire → near ∧ kingdom := by
  intro h
  have n := approach (foundation (law (care (start h))))
  exact ⟨n,royal n⟩

/-! Wis.6.23 Wis.6.24 Wis.6.25 Wis.6.26 Wis.6.27 |  | Why does the teacher promise to disclose what he knows about wisdom?
Envy excludes participation. More wise people benefit the world, and a wise king supports the people. If public instruction increases the number of wise people, a teacher sharing in wisdom can advance the public good without the envy he disavows. -/
theorem publicKnowledge (shares envious teaches increases benefits kingWise upheld : Prop)
    (exclusion : envious → ¬ shares)
    (lesson : teaches → increases)
    (welfare : increases → benefits)
    (rule : kingWise → upheld) :
    shares ∧ teaches ∧ kingWise → ¬ envious ∧ benefits ∧ upheld := by
  grind

end Bible.WisdomAndJustice
