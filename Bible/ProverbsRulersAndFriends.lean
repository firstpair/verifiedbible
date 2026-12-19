import Bible.Catalog

namespace Bible.ProverbsRulersAndFriends

/-! Pro.24.1 Pro.24.2 Pro.24.7 Pro.24.8 Pro.24.9 Pro.24.19 Pro.24.20 Pro.24.21 Pro.24.22 |  | Why do the two warnings against imitating the wicked point in the same direction?
The opening warning names plots and deceit. Devising evil earns the name fool and leaves one silent in the gate. Later the prospect of the extinguished lamp and sudden ruin supplies a second reason to avoid that example. -/
theorem evilCompany (wicked plots fool silent hope lamp : Prop)
    (design : wicked → plots)
    (name : plots → fool)
    (gate : fool → silent)
    (endState : wicked → ¬ hope ∧ ¬ lamp) : wicked → silent ∧ ¬ (hope ∨ lamp) := by
  grind

/-! Pro.24.3 Pro.24.4 Pro.24.5 Pro.24.6 Pro.24.27 |  | What steps stand between preparing the ground and filling the storerooms?
The instruction places field work before building. Wisdom builds, prudence strengthens and knowledge fills the rooms. If the rooms must be built before being filled, completion of the field work precedes the stocked house by at least two stages. -/
theorem buildingOrder (field walls stores : Nat)
    (outside : field < walls)
    (inside : walls < stores) : field < stores ∧ stores - field ≥ 2 := by
  omega

/-! Pro.24.5 Pro.24.6 Pro.24.10 Pro.24.11 Pro.24.12 |  | Can a claim of insufficient strength deceive the judge of a rescue?
Knowledge and counsel supply strength, and distress can diminish it. The appeal for rescue anticipates a claim of inability. A judge who sees actual capacity can distinguish a false excuse even when some strength really has been lost. -/
theorem excuse (initial left need observed : Nat)
    (weary : left < initial)
    (enough : need ≤ left)
    (search : observed = left) : need ≤ observed ∧ observed < initial ∧ ¬ (observed < need) := by
  omega

/-! Pro.24.13 Pro.24.14 Pro.24.19 Pro.24.20 |  | How does the honey image answer the warning about a lost future?
Wisdom is compared to sweetness and its discovery carries enduring hope. The wicked are described as lacking future hope. Applying both statements at the same time excludes the proposed combination. -/
theorem honeyHope (found hope wicked : Prop)
    (honey : found → hope)
    (lamp : wicked → ¬ hope) : ¬ (found ∧ wicked) := by
  grind

/-! Pro.24.15 Pro.24.16 Pro.24.17 Pro.24.18 |  | Why does seeing a fall supply no warrant to celebrate a permanent defeat?
The person lying in wait can see the just fall repeatedly and yet each fall can be followed by a rising. The seventh instance alone defeats the inference to a final defeat. The following warning also forbids rejoicing over an enemy’s fall. -/
theorem seventhFall (falls rises : Nat → Prop)
    (seven : ∀ n, 1 ≤ n → n ≤ 7 → falls n ∧ rises n) : ¬ ∀ n, 7 ≤ n → falls n → ¬ rises n := by
  have h := seven 7 (by decide) (by decide)
  exact fun rule => rule 7 (Nat.le_refl _) h.1 h.2

/-! Pro.24.23 Pro.24.24 Pro.24.25 Pro.24.26 Pro.24.28 Pro.24.29 |  | Why do favouritism and retaliation both threaten judgment?
Calling the wicked just draws censure. Truthful correction draws praise. Unfounded testimony against a neighbour and repayment in kind both put personal relations in the place of judgment. If either distorts a verdict, a fair verdict excludes both. -/
theorem neighbourTestimony (favours retaliates distorted falsePraise cursed corrects blessed : Prop)
    (partiality : favours ∨ retaliates → distorted)
    (people : falsePraise → cursed)
    (rebuke : corrects → blessed) :
    ¬ distorted ∧ ¬ cursed ∧ corrects → blessed ∧ ¬ (favours ∨ retaliates ∨ falsePraise) := by
  grind

/-! Pro.24.30 Pro.24.31 Pro.24.32 Pro.24.33 Pro.24.34 |  | How does a series of small postponements leave no time to repair a wall?
The passer-by reads the nettles, thorns and fallen wall as evidence of neglect. The repeated “a little” supplies a way for small delays to consume a whole working interval. Three equal delays can exhaust the interval even though each by itself leaves time. -/
theorem vineyard (delay day : Nat)
    (small : 0 < delay)
    (total : day = 3 * delay) :
    delay < day ∧ 2 * delay < day ∧ day - (delay + delay + delay) = 0 := by
  omega

/-! Pro.25.1 | solomon hezekiah judah | Whom does the heading credit with the sayings and with copying them?
The collection is attributed to Solomon. The copyists are men in the service of Ezechias, ruler of the house of Juda. Recording the two kings separately prevents a transfer of attribution from the source to the copyists’ patron. -/
theorem copiedSayings (attributed copiedAtCourt : Talmud.Person → Prop)
    (rulesHouse : Talmud.Person → Talmud.Person → Prop)
    (source : attributed Catalog.solomon)
    (scribes : copiedAtCourt Catalog.hezekiah)
    (reign : rulesHouse Catalog.hezekiah Catalog.judah) :
    ∃ a b, a ≠ b ∧ attributed a ∧ copiedAtCourt b ∧ rulesHouse b Catalog.judah := by
  exact ⟨Catalog.solomon,Catalog.hezekiah,by decide,source,scribes,reign⟩

/-! Pro.25.2 Pro.25.3 Pro.25.27 |  | Why does the glory of searching leave a limit on what a king can know?
Kings are honoured for searching a matter. The next saying calls the king’s own heart unsearchable. Just as honey can become excessive, pursuit of majesty can overwhelm. A successful search into one matter gives no universal result. -/
theorem royalSearch (searched known : Nat → Prop)
    (matter heart : Nat)
    (inquiry : searched matter ∧ known matter)
    (limitHeart : ¬ known heart) : matter ≠ heart ∧ ¬ ∀ x, known x := by
  exact ⟨fun e => limitHeart (e ▸ inquiry.2),fun h => limitHeart (h heart)⟩

/-! Pro.25.4 Pro.25.5 |  | What operation corresponds to removing the dross from silver?
As the refiner removes dross to obtain a pure vessel, the king removes wickedness to establish justice. In a model where contamination counts what remains, both processes reach zero precisely when nothing is left untreated. -/
theorem refining (dross evil removed dismissed : Nat)
    (silver : removed ≤ dross)
    (court : dismissed ≤ evil) :
    dross - removed + (evil - dismissed) = 0 ↔ removed = dross ∧ dismissed = evil := by
  omega

/-! Pro.25.6 Pro.25.7 |  | How do the two ways of reaching a seat compare from the same starting place?
One guest is called higher and another sent lower before the prince. From a common starting rank, the first finishes at least two places above the second. This gives the comparison without naming an actual seat. -/
theorem invitedUp (seat invited lowered : Nat)
    (callUp : seat < invited)
    (humble : lowered < seat) : 2 ≤ invited - lowered := by
  omega

/-! Pro.25.8 Pro.25.9 Pro.25.10 Pro.25.23 |  | Why take the quarrel to the friend before disclosing it to a stranger?
A disclosure can leave a lasting reproach. Speaking privately and discouraging backbiting block two routes of circulation. The reasoning leaves the merits of the quarrel to the people involved. -/
theorem closedHearing (inPrivate discloses frown backbites circulates : Prop)
    (confidence : inPrivate → ¬ discloses)
    (wind : frown → ¬ backbites)
    (routes : circulates → discloses ∨ backbites) : inPrivate ∧ frown → ¬ circulates := by
  grind

/-! Pro.25.11 Pro.25.12 Pro.25.13 Pro.25.14 Pro.25.15 Pro.25.25 |  | What makes the image of cool water a fitting companion to snow at harvest?
A well-timed word is precious and a faithful messenger refreshes the sender. Good news from far away refreshes the hearer like cold water. The same message can therefore refresh people at both ends even though the messenger’s reliability and the news itself play different roles. -/
theorem messenger (faithful distant good timing sender receiver valued : Prop)
    (harvest : faithful → sender)
    (water : distant → good → receiver)
    (gold : timing → valued) :
    faithful ∧ distant ∧ good ∧ timing → (sender ∧ receiver) ∧ valued := by
  grind

/-! Pro.25.12 Pro.25.15 Pro.25.28 |  | What makes a soft tongue more effective than uncontrolled speech?
The obedient ear makes reproof precious. A soft tongue can overcome hardness and patience appeases a prince. If a speaker needs self-command to respond gently, the unguarded city image identifies a failure that blocks this route to persuasion. -/
theorem gentleCorrection (gentle patient controlled breaksHardness appeased : Prop)
    (guard : gentle → controlled)
    (soft : gentle → breaksHardness)
    (prince : patient → appeased) :
    (gentle ∧ patient → breaksHardness ∧ appeased) ∧ (¬ controlled → ¬ gentle) := by
  grind

/-! Pro.25.16 Pro.25.17 Pro.25.24 Pro.25.27 |  | How can something welcome become unwelcome?
A surfeit of honey and excessive visiting give parallel warnings. The comparison of a quiet corner with a contentious house adds a reason to guard domestic peace. If each visit uses one place in a neighbour’s allowance, the first visit after the limit is the least excessive count. -/
theorem enoughHoney (limit visits : Nat)
    (excess : limit < visits)
    (previous : visits - 1 ≤ limit) : visits = limit + 1 := by
  omega

/-! Pro.25.18 Pro.25.19 Pro.25.20 Pro.25.26 |  | What unites the weapon, the failing foot and the fouled spring?
False testimony harms a neighbour, unreliable help fails during trouble, and a just person yielding to the wicked resembles spoiled water. Even the song offered to a troubled heart can be misplaced. In each case the normally helpful means fails its intended use. -/
theorem unreliableSupport (fails : Nat → Prop)
    (testimony : fails 0)
    (support : fails 1)
    (song : fails 2)
    (water : fails 3) : ∀ i, i < 4 → fails i := by
  intro i n
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  grind

/-! Pro.25.21 Pro.25.22 |  | If an enemy is both hungry and thirsty, how much of the command applies?
The two conditions address distinct needs. A hungry and thirsty person meets both. Feeding alone therefore leaves the second instruction outstanding even when the promised reward is kept in view. -/
theorem enemyTable (hungry thirsty feeds waters fulfilled rewarded : Prop)
    (food : fulfilled → hungry → feeds)
    (drink : fulfilled → thirsty → waters)
    (returnGift : fulfilled → rewarded) :
    hungry ∧ thirsty → (fulfilled → feeds ∧ waters ∧ rewarded) ∧ (feeds ∧ ¬ waters → ¬ fulfilled) := by
  grind

/-! Pro.26.1 Pro.26.3 Pro.26.6 Pro.26.7 Pro.26.8 Pro.26.9 |  | What goes wrong when honour, a message or a parable is entrusted to the wrong person?
Snow in summer and rain at harvest illustrate misplaced honour. A foolish messenger hinders the sender and a parable can become as dangerous as a thorn. With each assignment matched to its warning, any one of the three can produce a mismatch. -/
theorem misplacedHonour (fool honoured sent speaks unfit hinders dangerous : Prop)
    (season : fool → honoured → unfit)
    (envoy : fool → sent → hinders)
    (thorn : fool → speaks → dangerous) :
    fool ∧ (honoured ∨ sent ∨ speaks) → unfit ∨ hinders ∨ dangerous := by
  grind

/-! Pro.26.2 Pro.26.27 Pro.26.28 |  | How do the pit and the stone explain the direction of the warning?
A curse is compared to a bird in flight, the digger falls into the pit and the stone returns to its mover. Together with the warning about a deceitful tongue, these examples undermine a claim that an initiator must always be safe from the danger set in motion. -/
theorem returningHarm (sets suffers : Nat → Nat → Prop)
    (digger roller : Nat)
    (pit : sets digger 0 ∧ suffers digger 0)
    (stone : sets roller 1 ∧ suffers roller 1) :
    ¬ (∀ p d, sets p d → ¬ suffers p d) ∧ ∃ p, suffers p 1 := by
  exact ⟨fun h => h digger 0 pit.1 pit.2,roller,stone.2⟩

/-! Pro.26.4 Pro.26.5 Pro.26.10 Pro.26.11 Pro.26.12 Pro.26.16 |  | What makes a fool’s self-estimate relevant to the choice to answer?
One warning is against reinforcing imagined wisdom. A fool who repeats his folly still has more hope than the self-satisfied person. The idle person who ranks himself above seven advisers illustrates that estimate. Raising conceit cannot improve the ranking in this comparison. -/
theorem selfEstimate (foolHope conceitedHope : Nat)
    (comparison : conceitedHope < foolHope)
    (adviserScore selfScore : Nat)
    (estimate : adviserScore < selfScore) :
    selfScore > adviserScore ∧ ¬ (foolHope ≤ conceitedHope) := by
  exact ⟨estimate,Nat.not_le.mpr comparison⟩

/-! Pro.26.13 Pro.26.14 Pro.26.15 Pro.26.16 |  | How much progress has the sluggard made after repeatedly turning on his bed?
The alleged lions keep him indoors and even the movement to feed himself seems wearisome. The hinge image distinguishes motion from change of place. Equal travel in opposite directions leaves the original position unchanged even after seven turns each way. -/
theorem hinges (position step : Int)
    (positive : 0 < step) :
    position + 7 * step - 7 * step = position ∧ position < position + 7 * step := by
  omega

/-! Pro.26.17 Pro.26.18 Pro.26.19 |  | Does calling an injury a joke undo the stated comparison with a weapon?
The passer-by seizes a dog by the ears and the deceiver compares his conduct to a joke. The text compares deliberate injury to shooting deadly weapons. The excuse supplies no exception to liability in that comparison. -/
theorem jest (meddles exposed deceives harms jokes liable : Prop)
    (dog : meddles → exposed)
    (arrows : deceives → harms → liable) :
    meddles ∧ deceives ∧ harms ∧ jokes → exposed ∧ ¬ (jokes → ¬ liable) := by
  grind

/-! Pro.26.20 Pro.26.21 Pro.26.22 |  | What follows if a quarrel continues after attempts to remove its fuel?
The fire goes out without wood and contention ceases when the talebearer is removed. The angry person stirs it up and gossip cuts deep. For an instance governed by both conditional claims, continuing contention excludes completed removal. -/
theorem fuel (removed raging quarrel spreads : Prop)
    (wood : removed → ¬ quarrel)
    (coals : raging → quarrel)
    (gossip : spreads → quarrel) : raging ∨ spreads → ¬ removed := by
  grind

/-! Pro.26.23 Pro.26.24 Pro.26.25 Pro.26.26 |  | Why does a soft voice fail as a guarantee of friendship?
Silver dross can cover clay. The enemy speaks softly while harbouring seven designs, and concealed hatred is exposed before the assembly. If the seven are counted as mischiefs, a mild voice is compatible with a positive count and later exposure. -/
theorem glaze (soft hateful exposed : Nat → Prop)
    (designs : Nat → Nat)
    (enemy : ∃ x, soft x ∧ hateful x ∧ designs x = 7)
    (assembly : ∀ x, hateful x → exposed x) : ∃ x, soft x ∧ exposed x ∧ designs x ≠ 0 := by
  obtain ⟨x,s,h,d⟩ := enemy
  exact ⟨x,s,assembly x h,by omega⟩

/-! Pro.27.3 Pro.27.4 |  | Does being heavier than stone and heavier than sand imply being heavier than their combined weight?
The image presents anger as a burden greater than either. If the two comparisons are read separately, they set no such combined lower bound. Three small weights show the distinction. -/
theorem angerWeight : ∃ stone sand anger : Nat, stone < anger ∧ sand < anger ∧ anger < stone + sand := by
  exact ⟨2,3,4,by decide⟩

/-! Pro.27.5 Pro.27.6 Pro.27.9 Pro.27.10 Pro.27.17 |  | Can a rebuke from a friend be both painful and useful?
Faithful wounds can outrank deceptive kisses. A friend gives sweet counsel and sharpens another as iron sharpens iron. If a neighbour nearby performs this role during distress, a painful rebuke is compatible with practical aid. -/
theorem neighbourNear (near wounds counsels helps sharpens : Prop)
    (aid : near → counsels → helps)
    (iron : counsels → sharpens)
    (friend : near ∧ wounds ∧ counsels) : helps ∧ sharpens ∧ ¬ (wounds → ¬ helps) := by
  grind

/-! Pro.27.7 Pro.27.20 |  | Why can a full person refuse honey while the eyes remain unsatisfied?
Satiety of the appetite for food and the unsatisfied gaze concern different desires. A person with no wish for honey can still want to see more. The hungry person’s different response to bitter food supplies a second contrast. -/
theorem appetite (full hungry wantsHoney acceptsBitter wantsMore : Prop)
    (food : full → ¬ wantsHoney)
    (bitter : hungry → acceptsBitter)
    (eyes : wantsMore) :
    (full → ¬ wantsHoney ∧ wantsMore) ∧ (hungry → acceptsBitter ∧ wantsMore) := by
  grind

/-! Pro.27.11 Pro.27.12 Pro.27.13 |  | How can foresight change the outcome for a prospective surety?
The prudent see danger and withdraw. A surety for a stranger may lose a garment. If withdrawal comes before the pledge and prevents it, a prudent person who sees the risk avoids this particular source of loss. -/
theorem foreseenLoss (prudent sees hides pledges seizure : Prop)
    (prudence : prudent → sees → hides)
    (withdraw : hides → ¬ pledges)
    (collateral : seizure → pledges) : prudent ∧ sees → ¬ (pledges ∨ seizure) := by
  grind

/-! Pro.27.14 Pro.27.15 Pro.27.16 |  | Why can a nominal blessing be experienced as an injury at home?
A loud blessing before dawn counts as a curse to the neighbour. The dripping roof and domestic contention describe other intrusions that resist control. One harmful blessing is enough to refute a guarantee based on the words alone. -/
theorem noiseAndDripping (blessing loud early intrudes welcome : Nat → Prop)
    (night : ∃ x, blessing x ∧ loud x ∧ early x)
    (effect : ∀ x, loud x → early x → intrudes x)
    (disturbance : ∀ x, intrudes x → ¬ welcome x) : ¬ ∀ x, blessing x → welcome x := by
  obtain ⟨x,b,l,e⟩ := night
  exact fun rule => disturbance x (effect x l e) (rule x b)

/-! Pro.27.18 Pro.27.23 Pro.27.24 Pro.27.25 Pro.27.26 Pro.27.27 |  | What does “enough” mean for the milk of the flock?
The keeper shares the fruit and attends to animals while pasture is available. The closing list distinguishes food for the keeper, the household and the handmaids. If milk covers all three, reserving the first two shares leaves enough for the third. -/
theorem flockBudget (milk keeper house helpers : Nat)
    (available : keeper + house + helpers ≤ milk) :
    keeper + house ≤ milk ∧ helpers ≤ milk - keeper - house := by
  omega

/-! Pro.27.19 Pro.27.21 Pro.27.22 |  | How do the reflection and the furnace differ from the mortar?
Water reveals a face and praise tests a person as a furnace tests metal. The mortar illustrates that even a violent attempt at change can leave folly intact. A folly revealed but still present distinguishes detection from removal. -/
theorem testAndChange (revealed remains removed : Nat → Prop)
    (mortar : ∃ x, revealed x ∧ remains x)
    (incompatible : ∀ x, remains x → ¬ removed x) : ¬ ∀ x, revealed x → removed x := by
  obtain ⟨x,v,r⟩ := mortar
  exact fun h => incompatible x r (h x v)

end Bible.ProverbsRulersAndFriends
