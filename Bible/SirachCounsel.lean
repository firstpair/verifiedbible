import Bible.Catalog

namespace Bible.SirachCounsel

/-! Sir.1.1 Sir.1.2 Sir.1.3 Sir.1.4 Sir.1.5 |  | Which comes first in the opening account, the numbered days or the wisdom that precedes them?
The questions about counting days, rain and sand are framed by two assertions of priority. Using a strict order for precedence avoids assigning a first calendar date to wisdom. Nothing in the ordered world can precede what precedes the whole order. -/
theorem priority (earlier : Nat → Nat → Prop)
    (wisdom world : Nat)
    (days : Nat → Prop)
    (asym : ∀ a b, earlier a b → ¬ earlier b a)
    (trans : ∀ a b c, earlier a b → earlier b c → earlier a c)
    (first : earlier wisdom world)
    (order : ∀ d, days d → earlier world d) : ∀ d, days d → ¬ earlier d wisdom := by
  exact fun d hd => asym _ _ (trans _ _ _ first (order d hd))

/-! Sir.1.6 Sir.1.7 Sir.1.8 Sir.1.9 Sir.1.10 |  | Does sharing in the gift require measuring it?
The questions about knowing every step lead to the creator who measures wisdom and gives it to others. A recipient may be unable to number it. In that case giving to all works does not make every recipient a measurer. -/
theorem measure (work receives measures : Nat → Prop)
    (gifts : ∀ x, work x → receives x)
    (limit : ∃ x, work x ∧ ¬ measures x) : ¬ ∀ x, receives x → measures x := by
  grind

/-! Sir.1.11 Sir.1.12 Sir.1.13 Sir.1.14 Sir.1.15 Sir.1.16 Sir.1.17 Sir.1.18 Sir.1.19 |  | How do the two descriptions of joy fit the repeated promise about the last day?
Fear is linked to present delight and to a blessing at the end. Between the two promises the author describes the recognition of wisdom and the religious knowledge that guards the heart. Taking this route to gladness still leaves a distinct claim about the end. -/
theorem blessing (fears knowledge guarded glad blessed : Prop)
    (start : fears → knowledge)
    (religion : knowledge → guarded ∧ glad)
    (last : fears → blessed) : fears → guarded ∧ glad ∧ blessed := by
  grind

/-! Sir.1.20 Sir.1.21 Sir.1.22 Sir.1.23 Sir.1.24 Sir.1.25 Sir.1.26 |  | Can the root, crown and fullness of wisdom be read as mutually exclusive stages?
The same fear is called the root, the crown and the fullness. The storehouse, fruit and long branches describe what comes from it. One instance bearing all three descriptions already rules out a division into disjoint stages. -/
theorem tree (fears root crown full : Nat → Prop)
    (image : ∀ p, fears p → root p ∧ crown p ∧ full p)
    (witness : ∃ p, fears p) : ¬ (∀ p, root p → ¬ crown p) ∧ ¬ (∀ p, full p → ¬ root p) := by
  grind

/-! Sir.1.27 Sir.1.28 Sir.1.29 Sir.1.30 Sir.1.31 Sir.1.32 |  | How does a delay in speaking differ from the wrath said to undo a person?
The patient wait before joy returns. The prudent hold words back before others praise their wisdom. If both delays occur, a moment before either outcome follows from their common starting point. The warnings about wrath and aversion to discipline give no license to infer that silence is ruin. -/
theorem restraint (start joy speech praise : Nat)
    (patience : start < joy)
    (restraint : start < speech)
    (recognition : speech ≤ praise) : ∃ t, t < joy ∧ t < praise := by
  exact ⟨start,patience,Nat.lt_of_lt_of_le restraint recognition⟩

/-! Sir.1.33 Sir.1.34 Sir.1.35 Sir.1.36 Sir.1.37 Sir.1.38 Sir.1.39 Sir.1.40 |  | Would a request for wisdom alone meet the closing instructions?
The son is to seek justice, faith and meekness. The warnings address deceit of heart and a stumbling lip that can bring public dishonour. Even if justice accompanies the request, a double heart rules out meeting the whole counsel. -/
theorem doubleHeart (asks just single guarded meets : Prop)
    (conditions : meets → asks ∧ just ∧ single ∧ guarded) :
    asks ∧ just ∧ ¬ single → ¬ meets := by
  grind

/-! Sir.2.1 Sir.2.2 Sir.2.3 Sir.2.4 Sir.2.5 Sir.2.6 |  | Does the furnace image exclude those undergoing humiliation from acceptable service?
The pupil is to prepare for testing, endure sorrow and continue trusting. Gold is tested in fire and an acceptable person in humiliation. Given someone who undergoes that trial while remaining acceptable, the trial itself cannot be a disqualification. -/
theorem furnace (tested accepted : Nat → Prop)
    (trial : ∀ p, accepted p → tested p)
    (servant : ∃ p, accepted p) : ¬ ∀ p, tested p → ¬ accepted p := by
  grind

/-! Sir.2.7 Sir.2.8 Sir.2.9 Sir.2.10 Sir.2.11 Sir.2.12 Sir.2.13 |  | How does the appeal to earlier generations support waiting for mercy?
Waiting, belief, hope and love have distinct promises. The appeal to experience asks for a counterexample to three of them. On the stated record, any proposed case of abandonment despite fidelity, shame despite hope or contempt despite a call would contradict that record. -/
theorem appealToGenerations (hopes faithful calls shamed forsaken despised : Nat → Prop)
    (memory : ∀ x, (hopes x → ¬ shamed x) ∧ (faithful x → ¬ forsaken x) ∧ (calls x → ¬ despised x)) :
    ¬ ∃ x, (hopes x ∧ shamed x) ∨ (faithful x ∧ forsaken x) ∨ (calls x ∧ despised x) := by
  grind

/-! Sir.2.14 Sir.2.15 Sir.2.16 Sir.2.17 Sir.2.18 Sir.2.19 Sir.2.20 Sir.2.21 |  | Which warning directly conflicts with the description of fear continuing until the visit?
The woes distinguish bad speech, unbelief and loss of patience. The positive portrait includes receiving the word, seeking what pleases God and persisting until the visit. Either unbelief or abandoned patience contradicts that portrait. -/
theorem twoWays (fears trusts persists : Prop)
    (word : fears → trusts)
    (visit : fears → persists) : ¬ trusts ∨ ¬ persists → ¬ fears := by
  grind

/-! Sir.2.22 Sir.2.23 |  | Does the closing condition direct the penitent into human hands?
The saying describes the hands into which people fall if they do not repent. It closes with a comparison of greatness and mercy. Reversing the condition to assign the repentant to human hands requires a further premise. A case with repentance and no human custody suffices to show this. -/
theorem whoseHands : (∃ repents divine human : Prop, (¬ repents → divine ∧ ¬ human) ∧ repents ∧ ¬ human) := by
  exact ⟨True, True, False, fun _ => ⟨trivial,id⟩, trivial, id⟩

/-! Sir.3.1 Sir.3.2 Sir.3.3 Sir.3.4 Sir.3.5 Sir.3.6 Sir.3.7 Sir.3.8 |  | Which consequences follow specifically through honouring the father?
The address commends obedience to both parents. A treasure is compared to honouring the mother, while joy in one’s children and a hearing in prayer follow honouring the father. The general direction from fear to honour reaches all three promises. -/
theorem parents (fears mother father treasure joy heard : Prop)
    (honour : fears → father ∧ mother)
    (store : mother → treasure)
    (children : father → joy ∧ heard) : fears → treasure ∧ joy ∧ heard := by
  grind

/-! Sir.3.9 Sir.3.10 Sir.3.11 Sir.3.12 Sir.3.13 |  | What assumption would make the two images of the house incompatible at a single time?
Blessing establishes the house while a curse uproots its foundation. The honour and disgrace sayings connect parent and child. If being established excludes being uprooted at that moment, both described effects cannot then hold of the same house. -/
theorem house (blessing curse established uprooted : Prop)
    (father : blessing → established)
    (mother : curse → uprooted)
    (exclusive : established → ¬ uprooted) : ¬ (blessing ∧ curse) := by
  grind

/-! Sir.3.14 Sir.3.15 Sir.3.16 Sir.3.17 Sir.3.18 |  | Is a decline in the father’s understanding an exception to the duty of care?
The instruction anticipates the very case in which his understanding fails. The son is to remain patient and relieve him. Abandonment in that case violates the instruction despite any strength the son possesses. -/
theorem oldAge (old fails patient supports abandons obeys : Prop)
    (care : obeys → old → supports)
    (patience : obeys → fails → patient)
    (desertion : abandons → ¬ supports) : old ∧ fails → (abandons ∨ ¬ patient) → ¬ obeys := by
  grind

/-! Sir.3.19 Sir.3.20 Sir.3.21 |  | What direction does the comparison of greatness and humility take?
A greater position calls for greater humility. Across three ordered positions this raises the requirement twice. The comparison concerns the counsel given at each rank, independently of how well the holders live up to it. -/
theorem humility (required : Nat → Nat)
    (more : ∀ a b, a < b → required a < required b)
    (a b c : Nat)
    (ab : a < b)
    (bc : b < c) : required a + 2 ≤ required c := by
  have x := more a b ab
  have y := more b c bc
  omega

/-! Sir.3.22 Sir.3.23 Sir.3.24 Sir.3.25 Sir.3.26 |  | Can constant attention to what is commanded coexist with restraint in inquiry?
The passage distinguishes the commanded object of thought from unnecessary inquiry beyond one’s power. A rule attending precisely to commanded matters satisfies both instructions exactly when the two classes are disjoint. -/
theorem inquiry (commanded excessive : Nat → Prop) :
    (∃ considers : Nat → Prop, (∀ n, commanded n → considers n) ∧ ∀ n, excessive n → ¬ considers n) ↔ ∀ n, commanded n → ¬ excessive n := by
  constructor
  · rintro ⟨f,c,e⟩ n h x
    exact e n x (c n h)
  · exact fun h => ⟨commanded,fun _ => id,fun n x y => h n y x⟩

/-! Sir.3.27 Sir.3.28 Sir.3.29 Sir.3.30 Sir.3.31 Sir.3.32 |  | Can the heart that goes two ways also have the success in justice described here?
The list moves from a hard and divided heart through accumulated sin and concealed pride to a receptive ear. Reading the failed and successful undertakings on the same terms makes divided purpose incompatible with the wise heart described at the close. -/
theorem dividedHeart (divided wise success : Prop)
    (failure : divided → ¬ success)
    (justice : wise → success) : divided → ¬ wise := by
  grind

/-! Sir.3.33 Sir.3.34 |  | How far does the comparison between water and alms extend into the next verse?
Water opposes fire and alms oppose sin. The next verse adds remembrance of the benefactor in a fall. Treating alms as a favour yields a further consequence for the giver that the image of extinguishing alone does not express. -/
theorem alms (alms favour resists falls helped : Prop)
    (image : alms → resists)
    (kindness : alms → favour)
    (promise : favour → falls → helped) : alms → resists ∧ (¬ helped → ¬ falls) := by
  grind

/-! Sir.4.1 Sir.4.2 Sir.4.3 Sir.4.4 Sir.4.5 Sir.4.6 |  | Is an eventual gift enough to comply with the instruction to the petitioner?
The warnings forbid despising hunger, turning away and delaying relief during distress. They give the petitioner a voice even when the giver leaves. A response later than the moment of need fails the timing requirement even if a gift is eventually made. -/
theorem delay (need paid : Nat)
    (attends timely complies : Prop)
    (limit : timely → paid ≤ need)
    (duty : complies → attends ∧ timely)
    (late : need < paid) : ¬ complies := by
  grind

/-! Sir.4.7 Sir.4.8 Sir.4.9 Sir.4.10 Sir.4.11 |  | What does the passage require beyond a gentle answer?
The reader is to listen and pay what is owed, rescue the wronged and act for the orphan and the mother. The promise of mercy follows these active forms of care. A mild answer alone leaves both debt and advocacy to be checked. -/
theorem advocate (mild pays rescues protects obeys : Prop)
    (response : obeys → mild ∧ pays)
    (office : obeys → rescues ∧ protects) :
    mild ∧ (¬ pays ∨ ¬ rescues ∨ ¬ protects) → ¬ obeys := by
  grind

/-! Sir.4.12 Sir.4.13 Sir.4.14 Sir.4.15 Sir.4.16 Sir.4.17 |  | What two generations are in view in the promises about trust?
Wisdom offers life, protection and blessing to her lovers and those who hold her fast. The promise about trust also extends assurance to their generation. When the pupil loves and trusts, divine love for the pupil accompanies a second benefit with a different recipient. -/
theorem wisdomsHousehold (loves trusts beloved assured : Nat → Prop)
    (child : Nat → Nat)
    (love : ∀ p, loves p → beloved p)
    (promise : ∀ p, trusts p → assured (child p)) :
    ∀ p, loves p ∧ trusts p → beloved p ∧ assured (child p) := by
  grind

/-! Sir.4.18 Sir.4.19 Sir.4.20 Sir.4.21 Sir.4.22 |  | At what point does the reader encounter disclosure in wisdom’s course of instruction?
The testing and dread come first. Strengthening and joy follow the trial, then disclosure. Going astray leads instead to abandonment. Along the course that reaches disclosure, even the first frightening phase precedes learning the secrets. -/
theorem discipline (trial strength disclosure : Nat)
    (first : trial < strength)
    (next : strength < disclosure) : trial + 2 ≤ disclosure ∧ ¬ disclosure ≤ trial := by
  omega

/-! Sir.4.23 Sir.4.24 Sir.4.25 Sir.4.26 Sir.4.27 Sir.4.28 Sir.4.29 Sir.4.30 Sir.4.31 |  | Why is a single instruction to avoid all shame inadequate?
The passage commends truth, speaking when needed and confession. It also requires shame over a lie. Where confession and lying are two possible acts, the opposed instructions preclude making shame either obligatory everywhere or forbidden everywhere. -/
theorem shame (shouldBeAshamed : Nat → Prop)
    (lie confession : Nat)
    (falsehood : shouldBeAshamed lie)
    (admission : ¬ shouldBeAshamed confession) :
    lie ≠ confession ∧ ¬ (∀ a, shouldBeAshamed a) ∧ ¬ (∀ a, ¬ shouldBeAshamed a) := by
  grind

/-! Sir.4.32 Sir.4.33 |  | How can refusal to fight the current coexist with the demand to fight for justice?
The paired lines distinguish an object of resistance from a cause worth defending. A policy of opposing a wrong while leaving the current alone requires distinct objects. -/
theorem current (current injustice : Nat) :
    (∃ resist : Nat → Prop, ¬ resist current ∧ resist injustice) ↔ current ≠ injustice := by
  constructor
  · rintro ⟨_,a,b⟩ e
    exact a (e.symm ▸ b)
  · exact fun h => ⟨(· = injustice),h,rfl⟩

/-! Sir.4.34 Sir.4.35 Sir.4.36 |  | What combination of habits does the last image of the hand exclude?
A hasty tongue and slack work, terror at home and a hand eager to receive but closed when giving is due form a sequence of warnings. Under the last rule a ready receiver who owes help must also be ready to give. -/
theorem outstretched (receives due gives observes : Prop)
    (rule : observes → ¬ (receives ∧ due ∧ ¬ gives)) : observes ∧ receives ∧ due → gives := by
  grind

/-! Sir.5.1 Sir.5.2 Sir.5.3 Sir.5.4 Sir.5.10 |  | Does the absence of immediate harm prove unjust possessions will help later?
The opening boast rests on present resources and strength. Patience allows an interval after the deed, while both warnings about gain specify the day of calamity. Different findings at the two times rule out treating present security as a guarantee. -/
theorem delayOfJudgment (secure : Nat → Prop)
    (now day : Nat)
    (boast : secure now)
    (loss : ¬ secure day) : now ≠ day ∧ ¬ ∀ t, secure now → secure t := by
  grind

/-! Sir.5.5 Sir.5.6 Sir.5.7 Sir.5.8 Sir.5.9 |  | Why does the possibility of a sudden reckoning matter to a proposed delay?
Forgiveness and mercy are invoked to justify further sin. The reply couples mercy with wrath and rejects deferral from day to day. Any strictly later plan leaves at least one possible day, beginning today, before the planned change. -/
theorem postponement (today plan : Nat) : (∃ day, today ≤ day ∧ day < plan) ↔ today < plan := by
  constructor
  · rintro ⟨d,h,k⟩
    exact Nat.lt_of_le_of_lt h k
  · exact fun h => ⟨today,Nat.le_refl _,h⟩

/-! Sir.5.11 Sir.5.12 Sir.5.13 Sir.5.14 Sir.5.15 |  | What distinguishes a steady answer from speech carried by every wind?
The pupil should listen for understanding, answer wisely when it is present and cover the mouth when it is absent. On those two rules, observing an answer under the policy is enough to infer understanding. -/
theorem answer (understands answers : Prop)
    (yes : understands → answers)
    (no : ¬ understands → ¬ answers) : answers ↔ understands := by
  grind

/-! Sir.5.16 Sir.5.17 Sir.5.18 Sir.6.1 |  | Why does judging small and great alike concern friendship as well as rank?
Whispering breeds enmity and a double tongue brings reproach. The next exhortation forbids turning from friend to enemy. Applying the same speech standard at both ranks means a whisperer of either rank can fail it. -/
theorem reproach (whispers enemy keepsFriendship : Nat → Prop)
    (effect : ∀ p, whispers p → enemy p)
    (duty : ∀ p, keepsFriendship p → ¬ enemy p) :
    ∀ a b, keepsFriendship a ∧ keepsFriendship b → ¬ (whispers a ∨ whispers b) := by
  grind

/-! Sir.6.2 Sir.6.3 Sir.6.4 Sir.6.5 Sir.6.6 |  | Does making many friends make each of them a counsellor?
After the warning about self-exaltation and the barren tree, a sweet word multiplies friends. The counsel to be at peace with many still singles out one adviser in a thousand. In a circle of that size the restriction leaves 999 others. -/
theorem manyFriends : 1000 - 1 = 999 ∧ 1 < 1000 - 1 := by
  decide

/-! Sir.6.7 Sir.6.8 Sir.6.9 Sir.6.10 Sir.6.11 Sir.6.12 Sir.6.13 Sir.6.14 Sir.6.15 Sir.6.16 Sir.6.17 |  | How can the claim about a faithful friend be tested against friendship at table?
A companion at table may disappear in trouble. The faithful friend stands as defence and treasure beyond any weight of metal. Given the promise that those who fear God find such a friend, a deserter cannot exhaust the candidates for that promised friend. -/
theorem treasure (finds : Nat → Nat → Prop)
    (fears faithful stays : Nat → Prop)
    (gift : ∀ x, fears x → ∃ y, finds x y ∧ faithful y)
    (test : ∀ y, faithful y → stays y) :
    ∀ x d, fears x → ¬ stays d → ∃ y, finds x y ∧ faithful y ∧ y ≠ d := by
  intro x d hx hd
  obtain ⟨y,f,t⟩ := gift x hx
  exact ⟨_,f,t,fun e => hd (e ▸ test y t)⟩

/-! Sir.6.18 Sir.6.19 Sir.6.20 Sir.6.21 Sir.6.22 Sir.6.23 |  | Which interval separates the sower from the one who casts wisdom away?
The one who labours waits for fruit and may keep wisdom into old age. The unlearned discard it like a stone before long. If one stops before the harvest and the other stays until it, their times of departure must differ. -/
theorem sowing (discard fruit leave : Nat)
    (early : discard < fruit)
    (patient : fruit ≤ leave) : discard < leave := by
  omega

/-! Sir.6.24 Sir.6.25 Sir.6.26 Sir.6.27 Sir.6.28 Sir.6.29 Sir.6.30 Sir.6.31 Sir.6.32 |  | How can the same restraint be both something to bear and a defence?
The son is to accept wisdom’s fetters and seek her without letting go. The conclusion reuses those fetters as protection and her chain as a garment of glory. With the object held fixed, an earlier burden can have a later protective use. -/
theorem bonds (bears protects : Nat → Nat → Prop)
    (bond first last : Nat)
    (early : bears bond first)
    (later : protects bond last) : ¬ ∀ b t, bears b t → ∀ s, ¬ protects b s := by
  grind

/-! Sir.6.33 Sir.6.34 Sir.6.35 Sir.6.36 Sir.6.37 |  | Are attendance and love of hearing interchangeable premises in the final appeal?
Repeated visits to the wise and meditation give concrete forms to the invitation to listen. Attention leads to learning and love of hearing to wisdom. The failure of either stated outcome rules out the joint account of the pupil’s response. -/
theorem school (attentive lovesHearing learns wise : Prop)
    (ear : attentive → learns)
    (desire : lovesHearing → wise) : ¬ learns ∨ ¬ wise → ¬ (attentive ∧ lovesHearing) := by
  grind

end Bible.SirachCounsel
