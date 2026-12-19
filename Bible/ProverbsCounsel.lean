import Bible.Catalog

namespace Bible.ProverbsCounsel

/-! Pro.1.1 Pro.1.2 Pro.1.3 Pro.1.4 Pro.1.5 Pro.1.6 | solomon david israel | Can the same instruction address a beginner and someone already wise?
The title locates Solomon in David’s line and gives him rule over the house of Israel. The stated purposes include giving a young hearer discernment and making a wise hearer wiser. A two-stage example shows why receiving instruction does not by itself classify the recipient as a beginner. -/
theorem firstAudience (teaches : Talmud.Person → Nat → Prop)
    (son reignsOverHouse : Talmud.Person → Talmud.Person → Prop)
    (lineage : son Catalog.solomon Catalog.david)
    (king : reignsOverHouse Catalog.solomon Catalog.israel)
    (young : teaches Catalog.solomon 0)
    (wise : teaches Catalog.solomon 1) :
    ∃ p, son p Catalog.david ∧ reignsOverHouse p Catalog.israel ∧ teaches p 0 ∧ teaches p 1 ∧ ¬ (∀ n, teaches p n → n = 0) := by
  refine ⟨_, lineage, king, young, wise, ?_⟩
  intro h
  have bad := h 1 wise
  contradiction

/-! Pro.1.7 Pro.1.8 Pro.1.9 |  | What rules out treating the two parental instructions as disposable?
The opening contrast turns on how a hearer receives instruction. On the reading that honouring both parents excludes contempt for instruction, the conduct assigned to fools is incompatible with that response. -/
theorem despising (fool despises hearsFather keepsMother : Prop)
    (contrast : fool → despises)
    (honour : hearsFather → keepsMother → ¬ despises) : hearsFather ∧ keepsMother → ¬ fool := by
  grind

/-! Pro.1.10 Pro.1.11 Pro.1.12 Pro.1.13 Pro.1.14 Pro.1.15 Pro.1.16 |  | Can a recruit accept the common purse while following the father’s warning?
The recruiters present ambush, plunder and a common purse as one undertaking. If accepting these terms means joining their path, the prohibition on walking with them also excludes accepting this offer. The argument concerns this particular purse. -/
theorem purse (accept joins runsToBlood : Prop)
    (terms : accept → joins)
    (course : joins → runsToBlood)
    (warning : ¬ runsToBlood) : ¬ accept ∧ ¬ joins := by
  grind

/-! Pro.1.17 Pro.1.18 Pro.1.19 |  | Whose life is at risk when the trap is laid?
The comparison with birds seeing a net sets up the reversal. The prey the robbers intend and the people endangered by their scheme can differ. Under the stated consequence of greed the plotter is himself among those at risk. -/
theorem ambush (plots : Nat → Nat → Prop)
    (atRisk : Nat → Prop)
    (robber prey : Nat)
    (distinct : robber ≠ prey)
    (trap : plots robber prey)
    (reversal : ∀ a b, plots a b → atRisk a) : ∃ a b, a ≠ b ∧ plots a b ∧ atRisk a := by
  exact ⟨robber, prey, distinct, trap, reversal _ _ trap⟩

/-! Pro.1.20 Pro.1.21 Pro.1.22 Pro.1.23 Pro.1.24 Pro.1.25 |  | Does refusal in the streets show that no invitation was made?
Wisdom calls at public gathering places, offers her words to those who turn and reports a refusal. The refusal excludes the response sought, while leaving the offer intact. -/
theorem publicCall (called turns hears refuses : Prop)
    (invitation : called ∧ (turns → hears))
    (response : refuses)
    (incompatible : refuses → ¬ turns) : called ∧ ¬ turns ∧ (turns → hears) := by
  grind

/-! Pro.1.24 Pro.1.25 Pro.1.26 Pro.1.27 Pro.1.28 Pro.1.29 Pro.1.30 Pro.1.31 Pro.1.32 |  | Is the unanswered cry the same call that the hearers rejected?
Wisdom first calls and meets refusal. In the calamity the hearers call and find no answer. Recording the two directions at different times blocks an inference from an unanswered later cry to the absence of an earlier warning. -/
theorem twoCalls (calls : Bool → Nat → Prop)
    (answered : Nat → Prop)
    (earlier : calls true 0 ∧ ¬ answered 0)
    (later : calls false 1 ∧ ¬ answered 1) :
    ∃ a b, a < b ∧ calls true a ∧ calls false b ∧ ¬ answered a ∧ ¬ answered b := by
  exact ⟨0,1,by decide,earlier.1,later.1,earlier.2,later.2⟩

/-! Pro.1.31 Pro.1.32 Pro.1.33 |  | Does prosperity alone identify the person who listened?
The final contrast gives the fool a destructive prosperity and the listener a fearless rest. Even if both have abundance, the security promised to the listener prevents the reverse inference from abundance to listening. -/
theorem ease (listens rich safe : Bool → Prop)
    (fool : rich false ∧ ¬ safe false)
    (promise : ∀ p, listens p → safe p) : ¬ ∀ p, rich p → listens p := by
  exact fun h => fool.2 (promise false (h false fool.1))

/-! Pro.2.1 Pro.2.2 Pro.2.3 Pro.2.4 Pro.2.5 Pro.2.6 |  | What happens when the hearer receives the words but stops before seeking?
Receiving, attending, calling and searching are grouped before the double conclusion. If either promised result is missing after the first three steps, the complete search cannot be claimed from those steps alone. -/
theorem treasure (receive attend call seek fear knowledge : Prop)
    (promise : receive ∧ attend ∧ call ∧ seek → fear ∧ knowledge)
    (start : receive ∧ attend ∧ call) : ¬ (fear ∧ knowledge) → ¬ seek := by
  grind

/-! Pro.2.6 Pro.2.7 Pro.2.8 Pro.2.9 |  | How do the giver’s protection and the learner’s discernment fit together?
The account attributes prudence to the giver, speaks of guarding the just and returns to the learner’s understanding of a good path. The conclusion combines the two results without making a learner the source of protection. -/
theorem keepingPaths (upright learns guarded discerns : Prop)
    (keeping : upright → guarded)
    (gift : learns → discerns)
    (caseGiven : upright ∧ learns) : guarded ∧ discerns := by
  exact ⟨keeping caseGiven.1,gift caseGiven.2⟩

/-! Pro.2.10 Pro.2.11 Pro.2.12 Pro.2.13 Pro.2.14 Pro.2.15 |  | What stands between delight in knowledge and a refusal of the dark path?
Wisdom entering the heart and knowledge becoming welcome lead to the keeping of counsel. Counsel guards against the way of speakers who rejoice in evil. -/
theorem darkWays (wisdom welcomes guarded follows : Prop)
    (keeping : wisdom ∧ welcomes → guarded)
    (delivery : guarded → ¬ follows) : follows → ¬ (wisdom ∧ welcomes) := by
  grind

/-! Pro.2.16 Pro.2.17 Pro.2.18 Pro.2.19 Pro.2.20 |  | Does a flattering voice establish that the path leads to life?
The stranger speaks softly but forsakes a covenant. The direction of the path, rather than the sweetness of the invitation, bears on its end. A path with both properties supplies the counterexample. -/
theorem divergingPaths (flatters abandons reachesLife : Nat → Prop)
    (invitation : flatters 0 ∧ abandons 0)
    (destination : ∀ n, abandons n → ¬ reachesLife n) : ¬ ∀ n, flatters n → reachesLife n := by
  exact fun h => destination 0 invitation.2 (h 0 invitation.1)

/-! Pro.2.20 Pro.2.21 Pro.2.22 |  | Can the same person occupy both sides of the final contrast in one period?
The upright continue in the land and the unjust are removed from it. Taking residence at the same endpoint makes the two classifications incompatible. -/
theorem remain (upright unjust stays : Prop)
    (kept : upright → stays)
    (removed : unjust → ¬ stays) : ¬ (upright ∧ unjust) := by
  grind

/-! Pro.3.1 Pro.3.2 Pro.3.3 Pro.3.4 |  | Is remembering the command the whole charge about the heart?
The two promises concern length of days with peace and favour before God and people. The second follows retaining both mercy and truth. The joint charge supports both outcomes. -/
theorem heart (keeps mercy truth peace favour : Prop)
    (first : keeps → peace)
    (second : mercy ∧ truth → favour) : keeps ∧ mercy ∧ truth → peace ∧ favour := by
  grind

/-! Pro.3.5 Pro.3.6 Pro.3.7 Pro.3.8 |  | What does trusting in every way exclude?
The counsel links whole-hearted trust with refusing self-sufficiency. Remembering the Lord in every way brings direction in each of them, including any path proposed as a counterexample. -/
theorem direction (remembers directed : Nat → Prop)
    (promise : ∀ way, remembers way → directed way)
    (allWays : ∀ way, remembers way) : ¬ ∃ way, ¬ directed way := by
  rintro ⟨way, missing⟩; exact missing (promise _ (allWays _))

/-! Pro.3.9 Pro.3.10 |  | Would the promise be exhausted by full barns alone?
The gift of first fruits is followed by two images of abundance. A reading that promises both storage of grain and overflowing presses excludes a harvest with one of them absent under the stated condition. -/
theorem barns (honours grain wine : Prop)
    (promise : honours → grain ∧ wine) : ¬ (honours ∧ (¬ grain ∨ ¬ wine)) := by
  grind

/-! Pro.3.11 Pro.3.12 |  | Does being corrected show that a child is unloved?
The father comparison uses love as a reason for correction. Once a loved child is admitted, that child disproves the claim that correction always excludes love. -/
theorem correction (loves corrects : Nat → Prop)
    (rule : ∀ p, loves p → corrects p)
    (child : ∃ p, loves p) : ∃ p, corrects p ∧ loves p := by
  obtain ⟨p,h⟩ := child
  exact ⟨p,rule p h,h⟩

/-! Pro.3.13 Pro.3.14 Pro.3.15 Pro.3.16 Pro.3.17 Pro.3.18 |  | Can either precious metal equal wisdom on the comparison offered here?
The sayings rank wisdom above silver and gold before describing the two hands, paths of peace and the tree of life. An ordinal model places even the higher of the two metals below wisdom without assigning a price to life. -/
theorem twoHands (wisdom silver gold : Nat)
    (first : silver < wisdom)
    (second : gold < wisdom) : max silver gold < wisdom := by
  omega

/-! Pro.3.19 Pro.3.20 |  | Are the earth and the clouds assigned to separate creators?
The sequence moves from founding earth and establishing heaven to the depths and dew. One subject with these works is enough to refute a division that assigns no maker of earth a role in dew. -/
theorem foundations (founds establishes opens sendsDew : Nat → Prop)
    (maker : Nat)
    (works : founds maker ∧ establishes maker ∧ opens maker ∧ sendsDew maker) :
    ¬ ∀ p, founds p → ¬ sendsDew p := by
  grind

/-! Pro.3.21 Pro.3.22 Pro.3.23 Pro.3.24 Pro.3.25 Pro.3.26 |  | What protection remains relevant after walking gives way to sleep?
The counsel distinguishes a steady foot on the way from freedom from fear in sleep. Under the assurance that counsel is retained, resting changes which protection is in view. -/
theorem rest (keeps walking asleep stumbles fears : Prop)
    (road : keeps → walking → ¬ stumbles)
    (night : keeps → asleep → ¬ fears)
    (kept : keeps) : ¬ (walking ∧ stumbles ∨ asleep ∧ fears) := by
  grind

/-! Pro.3.27 Pro.3.28 |  | When does a promise to give tomorrow conflict with the command?
The instruction singles out the situation where giving is possible now. A person who can give at once but sends a neighbour back tomorrow violates this condition even if the later gift is eventually made. -/
theorem tomorrow (canGive postpones laterGift complies : Prop)
    (rule : complies → canGive → ¬ postpones)
    (caseNow : canGive ∧ postpones ∧ laterGift) : ¬ complies := by
  grind

/-! Pro.3.29 Pro.3.30 |  | Which facts rule out the two attacks on a neighbour?
Confidence makes a secret plot a breach of trust. The absence of injury removes the ground for contention. Under both facts, observing the two precepts excludes either response. -/
theorem neighbour (trust injury plot quarrel : Prop)
    (first : trust → ¬ plot)
    (second : ¬ injury → ¬ quarrel)
    (facts : trust ∧ ¬ injury) : ¬ (plot ∨ quarrel) := by
  grind

/-! Pro.3.31 Pro.3.32 Pro.3.33 Pro.3.34 Pro.3.35 |  | Can apparent promotion be used as a test of honour?
The warning against imitating the unjust ends by distinguishing the glory of the wise from a fool’s disgraceful promotion. A promoted fool is enough to invalidate promotion as a sufficient test of true honour. -/
theorem esteem (promoted honoured foolish : Nat → Prop)
    (contrast : ∀ x, foolish x → ¬ honoured x)
    (exampleCase : ∃ x, foolish x ∧ promoted x) : ¬ ∀ x, promoted x → honoured x := by
  obtain ⟨x,h,k⟩ := exampleCase
  exact fun f => contrast x h (f x k)

/-! Pro.4.1 Pro.4.2 Pro.4.3 Pro.4.4 |  | Can the father teaching the children also have received instruction as a son?
The speaker recalls learning at home. The two directions of teaching need three roles, but the middle generation occupies one role in each lesson. -/
theorem fatherAndSon (teaches : Nat → Nat → Prop)
    (received : teaches 0 1)
    (passedOn : teaches 1 2) : ∃ n, teaches 0 n ∧ teaches n 2 ∧ n ≠ 0 ∧ n ≠ 2 := by
  exact ⟨1,received,passedOn,by decide,by decide⟩

/-! Pro.4.5 Pro.4.6 Pro.4.7 Pro.4.8 Pro.4.9 |  | How can the same choice lead both to protection and to honour?
The appeal to acquire wisdom leads to two assurances. Fidelity preserves the learner and embracing wisdom brings honour. Someone who keeps and embraces her qualifies under both descriptions. -/
theorem crown (retains embraces safe honoured : Prop)
    (preserves : retains → safe)
    (exalts : embraces → honoured) : retains ∧ embraces → ¬ (¬ safe ∨ ¬ honoured) := by
  grind

/-! Pro.4.10 Pro.4.11 Pro.4.12 Pro.4.13 |  | Does room to walk exhaust the assurance about the path?
The father speaks of an open stride and then of running without a stumbling block. On the equitable path the runner still has the earlier assurance, and the stronger description excludes a fall. -/
theorem running (enters runs cramped falls : Prop)
    (stride : enters → ¬ cramped)
    (pace : enters → runs → ¬ falls) : enters ∧ runs → ¬ (cramped ∨ falls) := by
  grind

/-! Pro.4.14 Pro.4.15 Pro.4.16 Pro.4.17 Pro.4.18 Pro.4.19 |  | Why does the instruction say to turn aside before joining the wicked path?
The wicked are described as depending on another’s fall even for sleep. Avoidance of harm and their way of obtaining rest cannot both be maintained. The image of darkness explains the choice against that path. -/
theorem night (joins sleeps harms : Prop)
    (habit : joins → sleeps → harms)
    (refusal : ¬ harms) : joins → ¬ sleeps := by
  grind

/-! Pro.4.20 Pro.4.21 Pro.4.22 Pro.4.23 |  | Can a passing hearing meet the instruction to keep the heart?
Hearing is followed by holding the words in view and keeping them within. A person who listens and immediately forgets fails the combined charge despite satisfying its first part. -/
theorem attention (hears retains : Prop)
    (passing : hears ∧ ¬ retains) : hears ∧ ¬ (hears ∧ retains) := by
  grind

/-! Pro.4.24 Pro.4.25 Pro.4.26 Pro.4.27 |  | What remains when deviations on both sides are excluded?
The passage moves from lips to eyes and feet. Model the instruction about direction by comparing the next position with the line of travel. Ruling out offsets on both sides pins the position to that line. -/
theorem straight (nextStep path : Int)
    (noLeft : ¬ nextStep < path)
    (noRight : ¬ path < nextStep) : nextStep = path := by
  omega

/-! Pro.5.1 Pro.5.2 Pro.5.3 Pro.5.4 Pro.5.5 Pro.5.6 |  | Does sweetness identify a path that leads to life?
The warning contrasts a honeyed invitation with bitterness at the end of the same way. The example defeats a rule that would classify a path by its opening words alone. -/
theorem honey (sweet bitter living : Nat → Prop)
    (appeal : sweet 0)
    (endPoint : bitter 0)
    (contrast : ∀ n, bitter n → ¬ living n) : ¬ ∀ n, sweet n → living n := by
  exact fun h => contrast 0 endPoint (h 0 appeal)

/-! Pro.5.7 Pro.5.8 Pro.5.9 Pro.5.10 Pro.5.11 |  | Why is the warning about a doorway given before the loss of strength?
The father asks the hearer to keep far away lest labour pass to another house and mourning come later. The model follows that warned sequence as a conditional risk. It makes no claim that every loss of strength has this cause. -/
theorem labour (approach yieldsLabour mourns : Prop)
    (risk : approach → yieldsLabour)
    (loss : yieldsLabour → mourns) : approach → yieldsLabour ∧ mourns := by
  grind

/-! Pro.5.11 Pro.5.12 Pro.5.13 Pro.5.14 |  | Can the lament be explained by a total absence of teachers?
The speaker admits refusing to listen to those who taught him. The admission supplies a teacher even though it supplies no earlier compliance. -/
theorem regret (taught heard : Nat → Prop)
    (lament : ∃ p, taught p ∧ ¬ heard p) : (∃ p, taught p) ∧ ¬ (∀ p, taught p → heard p) := by
  obtain ⟨p,t,n⟩ := lament
  exact ⟨⟨p,t⟩,fun h => n (h p t)⟩

/-! Pro.5.18 Pro.5.19 Pro.5.20 |  | Whose company is set against the stranger’s embrace?
The image of a beloved hind follows the call to rejoice with the wife of one’s youth. The rebuke concerning another woman requires keeping the two relationships distinct. -/
theorem fidelity (spouse stranger : Nat)
    (embraced : Nat → Prop)
    (different : spouse ≠ stranger)
    (advice : embraced spouse ∧ ¬ embraced stranger) :
    ∃ p, embraced p ∧ p ≠ stranger ∧ ¬ embraced stranger := by
  exact ⟨spouse,advice.1,different,advice.2⟩

/-! Pro.5.21 Pro.5.22 Pro.5.23 |  | Does being caught in one’s own acts place those acts outside the Lord’s sight?
The claim that all steps are seen includes the very acts portrayed as cords binding their author. Self-entanglement supplies no exception to that universal claim. -/
theorem cords (step seen binds : Nat → Prop)
    (watch : ∀ n, step n → seen n)
    (cords : ∃ n, step n ∧ binds n) : ∃ n, binds n ∧ seen n := by
  obtain ⟨n,h,b⟩ := cords
  exact ⟨n,b,watch n h⟩

/-! Pro.6.1 Pro.6.2 Pro.6.3 Pro.6.4 Pro.6.5 |  | Why does the surety have a reason to act before sleeping?
The words of commitment create the snare. For one still bound, the prescribed order puts the effort to secure release before rest. If rest has already preceded that effort the order is lost. -/
theorem pledge (pledge bound actsBeforeSleep observes : Prop)
    (snare : pledge → bound)
    (charge : observes → bound → actsBeforeSleep) : pledge ∧ ¬ actsBeforeSleep → ¬ observes := by
  grind

/-! Pro.6.12 Pro.6.13 Pro.6.14 Pro.6.15 |  | Must the instigator rely on spoken words to sow discord?
The portrait names a wink, a movement of the foot and signs made with a finger alongside speech. Even if speech is left out of the count, three different bodily signals remain in the description. Their shared aim is discord. -/
theorem signals : ["eye","foot","finger"].Nodup ∧ "mouth" ∉ ["eye","foot","finger"] := by
  decide

/-! Pro.6.14 Pro.6.15 Pro.6.16 Pro.6.17 Pro.6.18 Pro.6.19 |  | Does the opening number leave the maker of discord outside the list?
The enumeration proceeds in groups of three, two and two. The last position names discord among brothers, recalling the earlier instigator. Counting that position makes seven distinct descriptions. -/
theorem seventh :
    ["pride","lie","blood","plot","haste","false witness","discord"].eraseDups.length = 7 ∧ ["pride","lie","blood","plot","haste","false witness","discord"].getLast? = some "discord" := by
  decide

/-! Pro.6.20 Pro.6.21 Pro.6.22 Pro.6.23 Pro.6.24 |  | Which period is left out by remembering the command only on the road and in sleep?
The law is called a lamp and is assigned a role while walking, sleeping and waking. A rule covering only the first two omits the instruction to speak with it on waking. -/
theorem companion (kept : Nat → Prop)
    (walk : kept 0)
    (sleep : kept 1)
    (waking : ¬ kept 2) : kept 0 ∧ kept 1 ∧ ¬ (∀ i, i < 3 → kept i) := by
  exact ⟨walk,sleep,fun h => waking (h 2 (by decide))⟩

/-! Pro.6.24 Pro.6.25 Pro.6.26 Pro.6.27 Pro.6.28 Pro.6.29 |  | What do the two questions about fire have in common with the warning that follows?
Concealed fire burns clothing and walking on coals burns feet. The proverb carries the impossibility of harmless contact into its warning about a neighbour’s wife. The last implication is stated separately because the physical cases alone cannot establish it. -/
theorem fire (fire coals adultery burnedCloth burnedFeet guilt : Prop)
    (cloth : fire → burnedCloth)
    (feet : coals → burnedFeet)
    (application : adultery → guilt) :
    ¬ burnedCloth ∧ ¬ burnedFeet ∧ ¬ guilt → ¬ (fire ∨ coals ∨ adultery) := by
  grind

/-! Pro.6.30 Pro.6.31 |  | Does a hungry thief’s motive reduce the stated restitution to the amount stolen?
The writer grants a reason for the theft and still describes a sevenfold return if caught. For a positive amount the restitution exceeds the original by six times its value. -/
theorem sevenfold (taken returned : Nat)
    (positive : 0 < taken)
    (rule : returned = 7 * taken) : returned > taken ∧ returned - taken = 6 * taken := by
  omega

/-! Pro.6.32 Pro.6.33 Pro.6.34 Pro.6.35 |  | Could a sufficiently large gift settle the second case?
The second wrong carries enduring shame. Unlike the stated restitution for theft, the offended husband’s refusal covers gifts of every size. Enlarging the proposed gift never yields an accepted amount under that refusal. -/
theorem ransom (accepts : Nat → Prop)
    (refusal : ∀ n, ¬ accepts n) : ¬ ∃ threshold, ∀ n, threshold ≤ n → accepts n := by
  rintro ⟨n,h⟩
  exact refusal n (h n (Nat.le_refl n))

end Bible.ProverbsCounsel
