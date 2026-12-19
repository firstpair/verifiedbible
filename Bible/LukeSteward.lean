import Bible.Catalog

namespace Bible.LukeSteward

/-! Luk.12.1 Luk.12.2 Luk.12.3 | pharisee | What will become of words spoken privately in the warning about hypocrisy?
The warning names the leaven of the Pharisees. The image of a secret becoming known is applied to words whispered in rooms and proclaimed from housetops. If every such word becomes public, no room can guarantee permanent concealment. -/
theorem whisper (warning : Catalog.Entry → Prop)
    (whisper publicLater : Nat → Prop)
    (leaven : warning Catalog.pharisee)
    (roofs : ∀ w, whisper w → publicLater w) :
    warning Catalog.pharisee ∧ ¬ ∃ w, whisper w ∧ ¬ publicLater w := by
  grind

/-! Luk.12.4 Luk.12.5 Luk.12.6 Luk.12.7 Mat.10.29 |  | How do the two prices for sparrows compare at a common expenditure?
The warning distinguishes killing the body from power beyond death. Even an inexpensive sparrow is remembered. Luke gives five for two farthings and Matthew two for one. At the stated rates, buying two of the smaller lots costs the same and gives one fewer bird. The comparison presumes the smaller offer is repeatable. -/
theorem sparrows (small large firstPrice secondPrice : Nat)
    (matthew : small = 2 ∧ firstPrice = 1)
    (luke : large = 5 ∧ secondPrice = 2) :
    2 * firstPrice = secondPrice ∧ 2 * small + 1 = large := by
  omega

/-! Luk.12.8 Luk.12.9 Luk.12.10 Luk.12.11 Luk.12.12 |  | Does making an answer necessarily require advance rehearsal?
Acknowledgment and denial before people have corresponding outcomes before the angels. The passage distinguishes kinds of speech before turning to examination by authorities. The promise of instruction in that hour makes a defence possible without prior rehearsal. The model grants that the person follows the instruction against anxious preparation. -/
theorem witness (called taught answers rehearsed : Prop)
    (hearing : called)
    (gift : called → taught)
    (defence : taught → answers)
    (unprepared : ¬ rehearsed) : answers ∧ ¬ (answers → rehearsed) := by
  grind

/-! Luk.12.13 Luk.12.14 Luk.12.15 Luk.12.16 Luk.12.17 Luk.12.18 Luk.12.19 Luk.12.20 Luk.12.21 | rich-man-barns | What time does rebuilding the barns fail to secure?
A request to divide an inheritance prompts the warning about covetousness. The rich man plans larger storage and years of enjoyment. The demand for his life that very night leaves no complete year for that plan. Even a sufficient store of goods does not ensure a matching span of life. -/
theorem barns (yearsStore yearsLeft : Talmud.Person → Nat)
    (goods : 1 < yearsStore Catalog.«rich-man-barns»)
    (night : yearsLeft Catalog.«rich-man-barns» = 0) :
    ¬ ∀ p, 1 < yearsStore p → yearsStore p ≤ yearsLeft p := by
  intro h
  have := h _ goods
  omega

/-! Luk.12.22 Luk.12.23 Luk.12.24 Luk.12.25 Luk.12.26 Luk.12.16 Luk.12.17 Luk.12.18 |  | What do the ravens show about the relation between storage and provision?
The landowner wants more space for crops. The disciples are then asked to consider birds without storehouse or barn that are nevertheless fed. A single such bird rebuts the necessity of a barn for all provision. Worry adds no cubit to stature. -/
theorem ravens (stores fed : Nat → Prop)
    (bird : ∃ i, fed i ∧ ¬ stores i)
    (before after : Nat)
    (limit : after < before + 1) : (¬ ∀ i, fed i → stores i) ∧ after ≤ before := by
  exact ⟨by grind,by omega⟩

/-! Luk.12.27 Luk.12.28 Luk.12.29 Luk.12.30 Luk.12.31 Luk.12.32 | solomon | What follows from the comparison of Solomon’s clothing with a single lily?
The lilies neither toil nor spin. Even Solomon in glory falls below the comparison given by one of them. The argument continues from the short-lived grass to the people whose needs are known. The comparison only requires one flower to exceed the royal standard. -/
theorem lilies (dress : Talmud.Person → Nat)
    (lily : Nat → Nat)
    (one : ∃ i, dress Catalog.solomon < lily i) : ¬ ∀ i, lily i ≤ dress Catalog.solomon := by
  grind

/-! Luk.12.33 Luk.12.34 |  | How does the destination of treasure constrain the location of the heart?
Selling and giving alms are linked to a treasure beyond thieves and moths. The final rule places the heart with the treasure. Two different locations for their hearts are therefore incompatible with two owners having all their treasure in the same place under this single-location model. -/
theorem treasure (treasure heart : Nat → Nat)
    (rule : ∀ p, heart p = treasure p) : ∀ p q, heart p ≠ heart q ↔ treasure p ≠ treasure q := by
  intro p q
  rw [rule p,rule q]

/-! Luk.12.35 Luk.12.36 Luk.12.37 Luk.12.38 Luk.12.39 Luk.12.40 |  | Why is preparation for the second watch alone insufficient?
Servants with lit lamps attend to a returning master. Either the second or third watch is mentioned. The householder and thief then illustrate uncertainty of the hour. Readiness at every named arrival time requires being ready in both watches. -/
theorem watches (ready : Nat → Prop) : (∀ t, t = 2 ∨ t = 3 → ready t) ↔ ready 2 ∧ ready 3 := by
  grind

/-! Luk.12.41 Luk.12.42 Luk.12.43 Luk.12.44 Luk.12.45 Luk.12.46 | peter | What test does the answer to Peter apply to the steward?
Peter asks about the audience of the parable. The answer describes a steward who gives the household its food in season and another course of action involving abuse during a supposed delay. Finding the steward still distributing at the return is the stated route to greater responsibility. -/
theorem rations (asks : Talmud.Person → Prop)
    (distributes appointed abuses : Nat → Prop)
    (question : asks Catalog.peter)
    (faithful : ∀ p, distributes p → appointed p)
    (misuse : ∀ p, abuses p → ¬ appointed p) :
    asks Catalog.peter ∧ ∀ p, abuses p → ¬ distributes p := by
  exact ⟨question,fun p a d => misuse p a (faithful p d)⟩

/-! Luk.12.47 Luk.12.48 |  | Does lack of knowledge reduce the lesser penalty to zero?
The text distinguishes knowing the will and disregarding it from acting culpably in ignorance. The contrast between many and few presupposes a positive lesser count. This gives a lower bound on the greater count without determining the number of stripes in either case. -/
theorem account (knowing ignorant : Nat)
    (few : 0 < ignorant)
    (many : ignorant < knowing) : 2 ≤ knowing ∧ ignorant ≠ 0 := by
  omega

/-! Luk.12.49 Luk.12.50 Luk.12.51 Luk.12.52 Luk.12.53 |  | How can one household of five divide in both directions?
The sayings about fire and a baptism still to be accomplished lead into division in a household. Three against two and two against three describe one split seen from opposite sides. Counting each opposed pair once gives six pairs. The kinship sayings need not list every such pair. -/
theorem division (a b : Nat)
    (house : a + b = 5)
    (split : a = b + 1) : a = 3 ∧ b = 2 ∧ a * b = 6 := by
  have ha : a = 3 := by omega
  have hb : b = 2 := by omega
  rw [ha,hb]
  decide

/-! Luk.12.54 Luk.12.55 Luk.12.56 Luk.12.57 |  | What skill in reading the weather makes the final question pointed?
The crowd associates a western cloud with rain and a south wind with heat. Both predictions are borne out in the examples. The rebuke is that success with those signs has failed to produce discernment of the present time or of what is just. -/
theorem shower (readsCloud readsWind discerns : Prop)
    (weather : readsCloud ∧ readsWind)
    (rebuke : ¬ discerns) : ¬ (readsCloud ∧ readsWind → discerns) := by
  grind

/-! Luk.12.57 Luk.12.58 Luk.12.59 |  | What does the last mite say about a partial payment?
The journey to the magistrate is an opportunity for settlement. After delivery to the officer and confinement the condition for coming out is payment down to the last mite. One mite still due blocks release. Payment alone need not be read as a promise of immediate release. -/
theorem mite (debt paid : Nat)
    (released : Prop)
    (condition : released → debt ≤ paid)
    (balance : paid + 1 = debt) : ¬ released := by
  intro h
  have := condition h
  omega

end Bible.LukeSteward
