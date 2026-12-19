import Bible.Catalog

namespace Bible.SirachSpeech

/-! Sir.20.1 Sir.20.2 Sir.20.3 Sir.20.4 |  | Why allow room for repentance when correcting someone?
The comparison sets reproof beside anger and violent judgment. The answer envisaged is repentance after reproof. Under the promise that such a response averts wilful sin, persistence in that sin after reproof rules out the response described. -/
theorem correction (reproved repents persists : Prop)
    (escape : reproved ∧ repents → ¬ persists) : reproved ∧ persists → ¬ repents := by
  grind

/-! Sir.20.5 Sir.20.6 Sir.20.7 Sir.20.8 |  | Can silence alone identify the person waiting for an opportunity?
One silent hearer has no answer. Another knows when to wait, while the babbler disregards the time. These cases make silence consistent with opposite answers to the question whether there is something to say. -/
theorem silence (silent hasAnswer : Nat → Prop)
    (one : ∃ p, silent p ∧ ¬ hasAnswer p)
    (two : ∃ p, silent p ∧ hasAnswer p) :
    ¬ ∃ value : Prop, ∀ p, silent p → (hasAnswer p ↔ value) := by
  rintro ⟨v,h⟩
  obtain ⟨x,sx,n⟩ := one
  obtain ⟨y,sy,a⟩ := two
  exact n ((h x sx).mpr ((h y sy).mp a))

/-! Sir.20.9 Sir.20.10 Sir.20.11 Sir.20.12 |  | How far apart are the double recompense and the sevenfold restoration on the same base?
Success can turn to loss and low estate to elevation. Two reversals carry explicit factors. Normalizing their bases to the same positive amount gives a difference of five times that amount, without identifying the two transactions. -/
theorem multipliers (base : Nat)
    (positive : 0 < base) : 2 * base < 7 * base ∧ 7 * base - 2 * base = 5 * base := by
  omega

/-! Sir.20.13 Sir.20.14 Sir.20.15 Sir.20.16 Sir.20.17 Sir.20.18 Sir.20.19 |  | Can sharing the donor’s bread certify a grateful friend?
A gift followed by reproach or an immediate demand for return can alienate its recipient. Even people eating the fool’s bread are described as false in speech. One such diner defeats a test that takes eating there as proof of faithful friendship. -/
theorem bread (dines faithful truthful : Nat → Prop)
    (tableGuest : ∃ p, dines p ∧ ¬ truthful p)
    (friend : ∀ p, faithful p → truthful p) : ¬ ∀ p, dines p → faithful p := by
  grind

/-! Sir.20.20 Sir.20.21 Sir.20.22 Sir.20.23 Sir.20.24 Sir.20.25 |  | What difference can timing make even to a parable or a promise?
A verbal slip is compared to a fall. The parable spoken out of season is rejected and the promise made through embarrassment can produce enmity. If acceptance requires timeliness and the content is sound but mistimed, soundness alone cannot secure acceptance. -/
theorem badTiming (sound timely accepted : Nat → Prop)
    (test : ∀ w, accepted w → timely w)
    (parable : ∃ w, sound w ∧ ¬ timely w) : ¬ ∀ w, sound w → accepted w := by
  grind

/-! Sir.20.26 Sir.20.27 Sir.20.28 |  | Does preferring the thief to the habitual liar clear the thief of the outcome named here?
The comparison gives the thief a higher relative rank and still assigns destruction to both. The thief thus supplies a case where being better than someone does not entail escaping the stated end. -/
theorem ranking (better : Nat → Nat → Prop)
    (perishes : Nat → Prop)
    (thief liar : Nat)
    (ranking : better thief liar)
    (endings : perishes thief ∧ perishes liar) :
    ¬ ∀ p q, better p q → perishes q → ¬ perishes p := by
  grind

/-! Sir.20.29 Sir.20.30 Sir.20.31 Sir.20.32 Sir.20.33 |  | Why would gifts to a judge prevent the benefit expected from wise speech?
The chapter links wise words with advancement and justice with exaltation. Presents can blind judges and close the very mouth needed for correction. Like hidden wisdom, an unspoken correction cannot benefit the hearer by that route. -/
theorem judge (bought mute corrects benefits : Prop)
    (gift : bought → mute)
    (silence : mute → ¬ corrects)
    (route : benefits → corrects) : benefits → ¬ bought := by
  grind

/-! Sir.21.1 Sir.21.2 Sir.21.3 Sir.21.4 Sir.21.5 Sir.21.6 |  | Which two times are distinguished in the response to wrongdoing?
The reader is to seek forgiveness for what has been done and avoid repeating it. The images of serpent, lion and sword, the fall of a proud household and the prayer of the poor supply reasons for the urgency. Past wrongdoing can coexist with the full prospective rule. -/
theorem formerAndFuture (sins asks : Nat → Prop)
    (now : Nat)
    (past : ∃ t, t < now ∧ sins t)
    (prayer : ∀ t, t < now → sins t → asks t)
    (turn : ∀ t, now ≤ t → ¬ sins t) : (∃ t, sins t ∧ asks t) ∧ ∀ t, sins t → t < now := by
  constructor
  · obtain ⟨t,h,s⟩ := past
    exact ⟨t,s,prayer t h s⟩
  · intro t s
    exact Nat.lt_of_not_ge (fun h => turn t h s)

/-! Sir.21.7 Sir.21.8 Sir.21.9 Sir.21.10 Sir.21.11 Sir.21.12 Sir.21.13 |  | Why does the paved road give a poor test of a good destination?
The images range from building at another’s expense and tow ready for fire to a smooth road ending in pain. The alternative route to understanding is to keep justice. A smooth approach with a bad destination rules out judging by the approach alone. -/
theorem pavement (smooth goodEnd : Nat → Prop)
    (road : ∃ r, smooth r ∧ ¬ goodEnd r) : ¬ ∀ r, smooth r → goodEnd r := by
  grind

/-! Sir.21.12 Sir.21.13 Sir.21.14 Sir.21.15 Sir.21.16 Sir.21.17 Sir.21.18 |  | Which distinction does the broken vessel introduce into the flood and fountain comparison?
Understanding accompanies justice and reverence. Skill at evil is another matter. The wise person hears a wise word and applies it, while the broken vessel retains none. If application requires retention, the two descriptions cannot both fit a hearer who applies even one word. -/
theorem vessel (retains applies : Nat → Nat → Prop)
    (broken : Nat → Prop)
    (emptyVessel : ∀ p w, broken p → ¬ retains p w)
    (useOfWord : ∀ p w, applies p w → retains p w) : ∀ p, (∃ w, applies p w) → ¬ broken p := by
  grind

/-! Sir.21.19 Sir.21.20 Sir.21.21 Sir.21.22 Sir.21.23 Sir.21.24 |  | Whose estimate changes the meaning of an object on the right arm?
Speech in the assembly, laughter and the response to teaching distinguish two hearers. Doctrine is a manacle to one and a gold ornament to another. If each hearer gives an exclusive judgment, both evaluations cannot belong to a single uniform view of learning. -/
theorem rightArm (values : Nat → Prop)
    (fool prudent : Nat)
    (chain : ¬ values fool)
    (bracelet : values prudent) : fool ≠ prudent ∧ ¬ (∀ p q, values p ↔ values q) := by
  grind

/-! Sir.21.25 Sir.21.26 Sir.21.27 Sir.21.28 Sir.21.29 Sir.21.30 Sir.21.31 |  | Which two boundaries are guarded in the closing account of discretion?
A pupil should stand outside a neighbour’s house without peering or listening at the door. Speech should be weighed, with consequences for both the talebearer and the companion. Observance of the spatial boundary alone leaves the rule about words still to satisfy. -/
theorem door (staysOutside spies weighsWords discreet : Prop)
    (conduct : discreet → staysOutside ∧ ¬ spies ∧ weighsWords) :
    staysOutside ∧ (spies ∨ ¬ weighsWords) → ¬ discreet := by
  grind

/-! Sir.22.1 Sir.22.2 Sir.22.3 Sir.22.4 Sir.22.5 Sir.22.6 |  | Can the disgrace described here extend beyond the immediate household role?
The sluggard’s disgrace reaches those who encounter him. In the household examples the author extends a daughter’s reproach to both father and husband. With distinct individuals in those roles the one claim has at least two recipients. The warning about mistimed speech then returns to instruction. -/
theorem shame (shamed : Nat → Prop)
    (father husband : Nat)
    (distinct : father ≠ husband)
    (both : shamed father ∧ shamed husband) : ¬ ∃ p, ∀ q, shamed q → q = p := by
  grind

/-! Sir.22.6 Sir.22.7 Sir.22.8 Sir.22.9 |  | Why can timely instruction fail to produce an answer?
The text calls wise instruction timely and immediately compares the unresponsive hearer to a sleeping person. Someone who has been spoken to appropriately but has heard nothing supplies a counterexample to guaranteed understanding through timing alone. -/
theorem asleep (timely hears understands : Nat → Prop)
    (asleep : ∃ p, timely p ∧ ¬ hears p)
    (need : ∀ p, understands p → hears p) : ¬ ∀ p, timely p → understands p := by
  grind

/-! Sir.22.10 Sir.22.11 Sir.22.12 Sir.22.13 |  | When does the comparison with mourning for a lifetime give a strictly longer period?
The dead are said to rest, with seven days given for mourning. Mourning the fool is said to last the days of his life. In the same units the second period exceeds the first by a positive number of days exactly when it includes an eighth day. -/
theorem mourning (lifetime : Nat) : 0 < lifetime - 7 ↔ 8 ≤ lifetime := by
  omega

/-! Sir.22.14 Sir.22.15 Sir.22.16 Sir.22.17 Sir.22.18 |  | How does turning away answer the comparison with heavy materials?
The hearer is urged to avoid the company that brings defilement and weariness. Rest is promised on turning away. The following comparison names sand, salt and iron as lighter burdens. A lower bound that holds for any one of those three applies even more to the burden described. -/
theorem burden (sand salt iron burden : Nat)
    (comparison : sand < burden ∧ salt < burden ∧ iron < burden) :
    max (max sand salt) iron < burden := by
  omega

/-! Sir.22.19 Sir.22.20 Sir.22.21 Sir.22.22 Sir.22.23 |  | What separates the joined frame from the cheap plaster under stress?
A firm foundation is compared to thought that holds under fear. A weak structure in the wind pictures the opposite response. The closing reference to abiding in the commandments locates constancy in the heart. Opposite responses under one test require distinct subjects. -/
theorem wood (steady fails : Nat → Prop)
    (firm weak : Nat)
    (frame : steady firm)
    (plaster : fails weak)
    (exclusive : ∀ p, steady p → ¬ fails p) : firm ≠ weak ∧ ∃ p, ¬ fails p := by
  grind

/-! Sir.22.24 Sir.22.25 Sir.22.26 Sir.22.27 |  | Does a rupture entail that reconciliation is impossible?
The text compares reproach to scattering birds. It also leaves open a return even after a drawn sword and then names exceptions such as betrayal of secrets. A possible return in one ruptured friendship rules out a universal bar without cancelling any exception. -/
theorem returning (broken mayReturn : Nat → Prop)
    (caseOfSword : ∃ f, broken f ∧ mayReturn f) : ¬ ∀ f, broken f → ¬ mayReturn f := by
  grind

/-! Sir.22.28 Sir.22.29 Sir.22.30 Sir.22.31 Sir.22.32 |  | Which side of the change in fortune tests fidelity?
Friendship is to endure poverty and trouble before prosperity or inheritance. Threatening words can precede blood as smoke precedes flame. The speaker pledges to face the friend even under injury. Turning away in trouble contradicts that pledge regardless of later presence at the inheritance. -/
theorem trouble (faithful presentInNeed presentAtFeast : Prop)
    (pledge : faithful → presentInNeed) : presentAtFeast ∧ ¬ presentInNeed → ¬ faithful := by
  grind

/-! Sir.22.33 Sir.23.1 Sir.23.2 Sir.23.3 Sir.23.4 Sir.23.5 Sir.23.6 Sir.23.7 Sir.23.8 |  | How does the prayer for a seal on the lips continue across the chapter division?
The speaker fears falling by the tongue and asks for restraint of thoughts, pride and appetite as well. The ensuing address to children promises protection from a fall through speech to the one who keeps that discipline. A fall through speech rules out that specific observance. -/
theorem guard (observes fallsByLips proud : Prop)
    (promise : observes → ¬ fallsByLips)
    (warning : proud → fallsByLips) : proud → ¬ observes := by
  grind

/-! Sir.23.9 Sir.23.10 Sir.23.11 Sir.23.12 Sir.23.13 Sir.23.14 |  | What extra weight is attached to concealing the breach of an oath?
The cautions against habitual swearing give separate cases for voiding, dissembling and swearing in vain. Reading the middle case as counting double, any positive number of concealed offences pushes the weighted count above the unweighted total. -/
theorem oaths (ordinary concealed : Nat) :
    ordinary + concealed < ordinary + 2 * concealed ↔ 0 < concealed := by
  omega

/-! Sir.23.15 Sir.23.16 Sir.23.17 Sir.23.18 Sir.23.19 Sir.23.20 | israel | How does a rule about speech in Jacob’s inheritance apply to a particular speaker?
The inheritance here is a community. Its members are to avoid the condemned speech and remember their parents even among the great. If every member follows the rule, a habitual user within that inheritance would be a counterexample. -/
theorem inheritance (belongs : Talmud.Person → Nat → Prop)
    (usesSpeech complies : Nat → Prop)
    (rule : ∀ p, belongs Catalog.israel p → complies p → ¬ usesSpeech p) :
    (∃ p, belongs Catalog.israel p ∧ usesSpeech p) → ¬ ∀ p, belongs Catalog.israel p → complies p := by
  grind

/-! Sir.23.21 Sir.23.22 Sir.23.23 Sir.23.24 |  | What does the fire comparison say about a passion that has yet to consume anything?
The numbered list introduces an appetite that burns until it consumes and another described as never weary of sinning. The first image gives a necessary condition for quenching. When nothing has been consumed, the flame cannot already have been quenched. -/
theorem fire (consumed quenched : Nat → Prop)
    (condition : ∀ t, quenched t → ∃ d, d ≤ t ∧ consumed d) :
    ∀ t, (∀ d, d ≤ t → ¬ consumed d) → ¬ quenched t := by
  intro t h q
  obtain ⟨d,k,c⟩ := condition t q
  exact h d k c

/-! Sir.23.25 Sir.23.26 Sir.23.27 Sir.23.28 Sir.23.29 Sir.23.30 Sir.23.31 |  | What flaw is there in reasoning from the darkness and the walls?
The man expects to be unseen by people and concludes he will escape notice. The reply places knowledge before creation and observation after it, followed by public disgrace. With the act hidden from human eyes and yet seen by God, one kind of concealment cannot imply the other. -/
theorem walls (manSees GodSees : Nat → Prop)
    (act : Nat)
    (walls : ¬ manSees act)
    (knowledge : ∀ a, GodSees a) : ¬ ∀ a, ¬ manSees a → ¬ GodSees a := by
  grind

/-! Sir.23.32 Sir.23.33 Sir.23.34 Sir.23.35 Sir.23.36 Sir.23.37 Sir.23.38 |  | Why does a single inquiry not reduce the author’s accusation to a single relationship?
The passage distinguishes the law, the husband and the introduction of an heir by another man. It then describes one assembly and consequences for the family, closing with a lesson for those who remain. Keeping the three grounds distinct means no single ground can account for every charge brought before the assembly. -/
theorem threeCounts (law marriage descent : Nat)
    (charged : Nat → Prop)
    (different : law ≠ marriage ∧ law ≠ descent ∧ marriage ≠ descent)
    (counts : charged law ∧ charged marriage ∧ charged descent) :
    ¬ ∃ a b, ∀ c, charged c → c = a ∨ c = b := by
  grind

/-! Sir.24.1 Sir.24.2 Sir.24.3 Sir.24.4 Sir.24.5 |  | Who gives the praise in the opening of wisdom’s speech?
The introduction places wisdom among the elect, then presents her own account in the first person. Because she praises herself and receives praise from the assembly, self-praise and the praise of others can coexist in this scene. -/
theorem voice (praises : Nat → Nat → Prop)
    (wisdom other : Nat)
    (alone : praises wisdom wisdom)
    (assembly : praises other wisdom)
    (distinct : other ≠ wisdom) : ¬ ∀ p, praises p p → ∀ q, praises q p → q = p := by
  exact fun h => distinct (h _ alone _ assembly)

/-! Sir.24.6 Sir.24.7 Sir.24.8 Sir.24.9 Sir.24.10 Sir.24.11 Sir.24.12 Sir.24.13 Sir.24.14 Sir.24.15 Sir.24.16 | israel jerusalem | How does a speaker who walks the waves and rules in every nation come to rest in Jerusalem?
The search for rest follows a circuit of heaven, the deep and the earth. The command names the house of Jacob as an inheritance. The following verse about Sion names the city of rest. A particular abode therefore coexists with activity outside that city. -/
theorem abode (acts rests : Catalog.Entry → Prop)
    (inheritance : Talmud.Person → Prop)
    (rule : ∀ x, acts x)
    (dwelling : inheritance Catalog.israel ∧ rests Catalog.jerusalem) :
    ∃ house city, inheritance house ∧ rests city ∧ acts city ∧ ∀ x, x ≠ city → acts x := by
  exact ⟨_,_,dwelling.1,dwelling.2,rule _,fun x _ => rule x⟩

/-! Sir.24.17 Sir.24.18 Sir.24.19 | lebanon kadesh jericho | How many distinct place keys do the cedar, palm and rose comparisons require?
The cedar is in Libanus, the palm at Cades and the rose at Jericho. The other comparisons include a cypress on mount Sion, an olive and a plane by water. The three selected locations are distinct without making a geographical decision about the name of the cypress mountain. -/
theorem trees (compares : Nat → Catalog.Entry → Prop)
    (trees : compares 1 Catalog.lebanon ∧ compares 2 Catalog.kadesh ∧ compares 3 Catalog.jericho) :
    ∃ a b c, compares 1 a ∧ compares 2 b ∧ compares 3 c ∧ [a,b,c].Nodup := by
  exact ⟨_,_,_,trees.1,trees.2.1,trees.2.2,by decide⟩

/-! Sir.24.20 Sir.24.21 Sir.24.22 Sir.24.23 Sir.24.24 Sir.24.25 |  | Which part of the vine comparison points beyond its fragrance?
The perfumes describe the dwelling. Branches introduce honour and grace, while the vine combines fragrance with flowers described as fruit of honour and riches. The ensuing claims about love, knowledge and hope attach several qualities to one speaker. A rule assigning just one of fragrance or honour to each image would fail at the vine. -/
theorem fruit (sweet honour : Nat → Prop)
    (vine : Nat)
    (aroma : sweet vine)
    (flower : honour vine) : ¬ ∀ x, sweet x → ¬ honour x := by
  grind

/-! Sir.24.26 Sir.24.27 Sir.24.28 Sir.24.29 Sir.24.30 Sir.24.31 |  | How can wisdom invite hearers to be filled and still promise hunger?
The sweetness of honey and the invitation to eat are followed by renewed hunger and thirst and promises to hearers and teachers. Distinguishing the time of a meal from a later desire for more allows satisfaction and continuing appetite to belong to the same hearer. -/
theorem appetite (full hungry : Nat → Prop)
    (meal later : Nat)
    (filled : full meal)
    (returns : hungry later)
    (opposed : ∀ t, full t → ¬ hungry t)
    (order : meal ≤ later) : meal < later := by
  apply Classical.byContradiction
  intro h
  have e : meal = later := by omega
  exact opposed later (e ▸ filled) returns

/-! Sir.24.32 Sir.24.33 Sir.24.34 | moses israel david | How are Moses and David related to the two promises preceding the river comparisons?
The book of the covenant leads to Moses giving the law to the house of Jacob. The next promise concerns a king raised from David’s line. The two names identify a lawgiver and a royal ancestor in distinct roles. Neither role requires identifying the future king by name. -/
theorem twoPromises (givesLaw : Talmud.Person → Talmud.Person → Prop)
    (royalLine : Talmud.Person → Prop)
    (law : givesLaw Catalog.moses Catalog.israel)
    (promise : royalLine Catalog.david) :
    ∃ a b, a ≠ b ∧ givesLaw a Catalog.israel ∧ royalLine b := by
  exact ⟨_,_,by decide,law,promise⟩

/-! Sir.25.1 Sir.25.2 Sir.25.3 Sir.25.4 |  | How are the two lists of three organized?
The first list concerns concord between siblings, love of neighbours and agreement in marriage. The second describes pride in poverty, lying in wealth and folly in age. Keeping each item as one description yields equal lengths without treating the items as three pairs of opposites. -/
theorem pairedTriads :
    let praised := ["siblings","neighbours","spouses"]; let blamed := ["proud poor","lying rich","foolish old"]; praised.length = blamed.length ∧ (praised ++ blamed).length = 6 ∧ (praised ++ blamed).Nodup := by
  decide

/-! Sir.25.5 Sir.25.6 Sir.25.7 Sir.25.8 |  | What must precede the judgment desired in old age?
The opening question asks where an ungathered store will come from. Counsel and experience are fitting in age, with reverence called its glory. Under the question’s implied requirement, finding wisdom then rules out having gathered none before. -/
theorem age (gathered found : Nat → Prop)
    (oldAge : Nat)
    (requirement : (¬ ∃ t, t < oldAge ∧ gathered t) → ¬ found oldAge) :
    found oldAge → ∃ t, t < oldAge ∧ gathered t := by
  intro h
  exact Classical.byContradiction fun n => requirement n h

/-! Sir.25.9 Sir.25.10 Sir.25.11 Sir.25.12 Sir.25.13 Sir.25.14 Sir.25.15 Sir.25.16 |  | Does the announcement of a tenth saying alone settle which blessing has priority?
The list includes joy in children, a true friend and a receptive listener. Its explicit ranking places fear of the Lord above the other goods, including finding wisdom. Any good ranked at least that high must share the highest rank under this comparison. -/
theorem highest (rank : Nat → Nat)
    (reverence : Nat)
    (highest : ∀ n, rank n ≤ rank reverence) :
    ∀ n, rank reverence ≤ rank n → rank n = rank reverence := by
  exact fun n h => Nat.le_antisymm (highest n) h

/-! Sir.25.17 Sir.25.18 Sir.25.19 Sir.25.20 Sir.25.21 Sir.25.22 Sir.25.23 Sir.25.24 Sir.25.25 Sir.25.26 Sir.25.27 Sir.26.1 Sir.26.2 Sir.26.3 Sir.26.4 |  | How does the comparison with a lion fit the following description of joy at home?
The author speaks in harsh generalizations about a wife he describes as wicked and depicts a groaning husband. The opening of the next chapter describes a joyful household. Giving each of those households its own case prevents turning the first portrait into the experience of every husband. -/
theorem differentHouseholds (distressed joyful : Nat → Prop)
    (one : ∃ h, distressed h)
    (two : ∃ h, joyful h)
    (opposite : ∀ h, joyful h → ¬ distressed h) : ∃ a b, distressed a ∧ joyful b ∧ a ≠ b := by
  grind

/-! Sir.25.28 Sir.25.29 Sir.25.30 Sir.25.31 Sir.25.32 Sir.25.33 Sir.25.34 Sir.25.35 Sir.25.36 Sir.26.16 Sir.26.17 Sir.26.18 Sir.26.19 Sir.26.20 Sir.26.21 |  | Does the warning about choosing by appearance exclude the praise of beauty in the next chapter?
The warning against choosing for beauty is surrounded by descriptions of conflict and a demand for restraint. The later praise concerns a good wife who is also beautiful. The two descriptions are compatible if beauty can accompany goodness without being a sufficient test of it. -/
theorem appearance (beautiful good : Nat → Prop)
    (praised : ∃ p, beautiful p ∧ good p)
    (limit : ∃ p, beautiful p ∧ ¬ good p) :
    (∃ p, good p ∧ beautiful p) ∧ ¬ ∀ p, beautiful p → good p := by
  grind

/-! Sir.25.33 Gen.3.6 Gen.3.20 | eve | Is the name in the reading of the first woman supplied in Sirach itself?
Sirach speaks of the woman and the beginning of sin. Genesis reports the eating of the fruit before the giving of the name Eve. Under the proposed cross-reference the same figure can be identified from the later naming without making the name part of Sirach’s wording. -/
theorem firstWoman (eats named : Talmud.Person → Nat → Prop)
    (first later : Nat)
    (event : eats Catalog.eve first)
    (name : named Catalog.eve later)
    (order : first < later) : ∃ p t u, eats p t ∧ named p u ∧ t < u := by
  exact ⟨_,_,_,event,name,order⟩

/-! Sir.26.4 Sir.26.5 Sir.26.6 Sir.26.7 Sir.26.8 Sir.26.9 Sir.26.10 |  | Where is the break between the first three fears and the fourth?
After mentioning cheerfulness in either wealth or poverty, the speaker names civic accusation, a crowd and slander before moving to jealousy and the scourge of the tongue at home. On this reading the last item increases a list of three by one and occupies its final position. -/
theorem publicPrivate :
    let dangers := ["accusation","assembly","slander","jealousy"]; dangers.length = 4 ∧ dangers.take 3 = ["accusation","assembly","slander"] ∧ dangers.getLast? = some "jealousy" := by
  decide

/-! Sir.26.11 Sir.26.12 Sir.26.13 Sir.26.14 Sir.26.15 |  | Does the warning about a daughter say that an opportunity has already been taken?
The author passes from judgments about conduct and appearance to a demand for vigilance and the simile of a thirsty traveller. A precaution against a possible future act can be in force even when the feared act has yet to occur. The warning alone cannot establish the act. -/
theorem opportunity (risk requiresWatch acted : Nat → Prop)
    (precaution : ∀ p, risk p → requiresWatch p)
    (possible : ∃ p, risk p ∧ ¬ acted p) : ¬ ∀ p, requiresWatch p → acted p := by
  grind

/-! Sir.26.16 Sir.26.17 Sir.26.18 Sir.26.19 Sir.26.20 Sir.26.21 Sir.26.22 Sir.26.23 Sir.26.24 |  | How do the comparisons with precious materials relate to the refusal to name a price?
The instructed soul is beyond price. The similes of sun, lamp, golden pillars and solid foundations still commend beauty and steadiness. If a valuable material can illustrate a quality whose bearer cannot be priced, the comparison supplies no monetary valuation. -/
theorem pillars (compared priced : Nat → Prop)
    (one : ∃ p, compared p ∧ ¬ priced p) : ¬ ∀ p, compared p → priced p := by
  grind

/-! Sir.26.25 Sir.26.26 Sir.26.27 Sir.26.28 |  | Why distinguish the merchant’s danger from the trader’s speech?
After two causes of grief and a third of anger, the speaker names two risky occupations. One warning concerns negligence and the other the lips. A seller exposed to both cannot remove all of the stated risks merely by guarding speech. -/
theorem merchants (negligent sinsInSpeech clear : Prop)
    (test : clear → ¬ negligent ∧ ¬ sinsInSpeech) : ¬ sinsInSpeech ∧ negligent → ¬ clear := by
  grind

end Bible.SirachSpeech
