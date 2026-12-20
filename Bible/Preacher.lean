import Bible.Catalog

namespace Bible.Preacher

/-! Ecc.1.1 Ecc.1.2 Ecc.1.3 Ecc.1.4 Ecc.2.11 | david jerusalem | How does the question of profit apply to the speaker’s own work?
Read the king in the title and the reviewer of the works as one speaker. If the review finds no enduring profit, a claim about every son of David who ruled in Jerusalem fails for this one speaker. -/
theorem remains (king : Talmud.Person)
    (son : Talmud.Person → Talmud.Person → Prop)
    (reigned : Talmud.Person → Catalog.Entry → Prop)
    (enduring : Talmud.Person → Prop)
    (title : son king Catalog.david)
    (seat : reigned king Catalog.jerusalem)
    (review : ¬ enduring king) :
    ¬ ∀ p, son p Catalog.david → reigned p Catalog.jerusalem → enduring p := by
  exact fun rule => review (rule _ title seat)

/-! Ecc.1.4 Ecc.1.5 Ecc.1.6 Ecc.1.7 |  | What do the returning sun, wind and rivers have in common?
Each image describes a return. If a complete circuit brings a traveller back to its start, any whole number of repetitions also ends there. The model makes no claim about the length of a circuit. -/
theorem circuit (Place : Type) (lap : Place → Place) (start : Place) (returns : lap start = start)
    (n : Nat) : Nat.repeat lap n start = start := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg lap ih).trans returns

/-! Ecc.1.8 Ecc.1.9 Ecc.1.10 Ecc.1.11 |  | Can a forgotten event look new?
The writer puts recurrence beside the failure of memory. An event may have happened before and yet be absent from the present record. Such a case refutes the inference from lack of memory to novelty. -/
theorem forgotten (occurred remembered : Prop) (past : occurred) (lost : ¬remembered) :
    ¬(¬remembered → ¬occurred) := by
  exact fun inference => inference lost past

/-! Ecc.1.12 Ecc.1.13 Ecc.1.14 Ecc.1.15 Ecc.1.16 Ecc.1.17 Ecc.1.18 | israel jerusalem | Does the king’s greater wisdom require him to feel less sorrow than his predecessors?
The speaker places his rule over Israel in Jerusalem and reports greater wisdom. If the comparison ends with greater grief for the wiser observer, the same pair refutes a universal rule that wisdom relieves sorrow. -/
theorem burdens (king predecessor : Talmud.Person)
    (ruled : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (wisdom grief : Talmud.Person → Nat)
    (present : ruled king Catalog.israel Catalog.jerusalem)
    (earlier : ruled predecessor Catalog.israel Catalog.jerusalem)
    (more : wisdom predecessor < wisdom king)
    (pain : grief predecessor < grief king) :
    ¬ ∀ a b, ruled a Catalog.israel Catalog.jerusalem → ruled b Catalog.israel Catalog.jerusalem →
    wisdom a < wisdom b → grief b ≤ grief a := by
  exact fun rule => Nat.not_le_of_lt pain (rule _ _ earlier present more)

/-! Ecc.2.1 Ecc.2.2 Ecc.2.3 Ecc.2.4 Ecc.2.5 Ecc.2.6 Ecc.2.7 Ecc.2.8 Ecc.2.9 Ecc.2.10 Ecc.2.11 | jerusalem | Do the king’s riches and joy establish lasting gain?
The speaker counts houses, gardens, pools and flocks before comparing his wealth with that of his predecessors in Jerusalem. He claims both enjoyment and preeminence, yet denies lasting profit. Together those premises rule out the proposed test for profit. -/
theorem works (king : Talmud.Person)
    (earlier : Catalog.Entry → Talmud.Person → Prop)
    (wealth : Talmud.Person → Nat)
    (joy profit : Talmud.Person → Prop)
    (richest : ∀ p, earlier Catalog.jerusalem p → wealth p < wealth king)
    (portion : joy king)
    (review : ¬ profit king) :
    ¬ ∀ p, joy p → (∀ q, earlier Catalog.jerusalem q → wealth q < wealth p) → profit p := by
  exact fun rule => review (rule king portion richest)

/-! Ecc.2.12 Ecc.2.13 Ecc.2.14 Ecc.2.15 Ecc.2.16 Ecc.2.17 |  | Does a common fate erase every difference between wisdom and folly?
The comparison with light grants wisdom an advantage in seeing. The two lives can still have the same ending. The claim of complete equality fails if even the first coordinate differs. -/
theorem light (wise fool : Bool) (fate : Nat) :
    (wise,fate) = (fool,fate) ↔ wise = fool := by
  simp

/-! Ecc.2.18 Ecc.2.19 Ecc.2.20 Ecc.2.21 Ecc.2.22 Ecc.2.23 |  | Can the worker guarantee the wisdom of an heir?
The speaker must leave the result of his labour to another. If both a wise successor and a foolish successor are possible, the worker cannot guarantee wisdom in every possible succession. -/
theorem heir (possible : Bool → Prop) (both : possible true ∧ possible false) :
    ¬(∀ wise, possible wise → wise = true) := by
  exact fun claim => Bool.false_ne_true (claim false both.2)

/-! Ecc.2.24 Ecc.2.25 Ecc.2.26 Ecc.5.17 Ecc.5.18 Ecc.5.19 Ecc.6.1 Ecc.6.2 |  | Is the gift of wealth enough to ensure its enjoyment?
The earlier account includes the ability to enjoy what is given. Chapter 6 describes a person with wealth who lacks that ability. The missing condition explains the difference between the cases. -/
theorem gift (wealth ability : Bool) :
    (wealth = true ∧ (wealth && ability) = false) ↔ wealth = true ∧ ability = false := by
  cases wealth <;> cases ability <;> decide

/-! Ecc.3.1 Ecc.3.2 Ecc.3.3 Ecc.3.4 Ecc.3.5 Ecc.3.6 Ecc.3.7 Ecc.3.8 |  | Does a time for each activity mean a single time suits them all?
The poem pairs opposite actions, from planting and uprooting to silence and speech. If two activities require opposite conditions, each can have a fitting time without sharing one. -/
theorem times :
    (∀ action : Bool, ∃ season : Bool, action = season) ∧
    ¬(∃ season : Bool, ∀ action : Bool, action = season) := by
  refine ⟨fun a => ⟨a,rfl⟩, ?_⟩
  rintro ⟨s,h⟩
  exact Bool.false_ne_true ((h false).trans (h true).symm)

/-! Ecc.3.9 Ecc.3.10 Ecc.3.11 Ecc.3.12 Ecc.3.13 Ecc.3.22 |  | Must the worker understand the whole before receiving the present good?
Understanding the whole work from beginning to end lies beyond the observer. The passage nevertheless describes enjoyment of labour as a gift. This pair of premises rules out complete knowledge as a prerequisite. -/
theorem present (gift complete : Prop) (received : gift) (limited : ¬complete) :
    ¬(gift → complete) := by
  exact fun prerequisite => limited (prerequisite received)

/-! Ecc.3.14 Ecc.3.15 |  | What does the claim about adding and taking away assert?
No addition means that whatever remains was already present. No removal means that whatever was present remains. Together they are equivalent to matching membership in both directions. -/
theorem stable (Item : Type) (before after : Item → Prop) :
    ((∀ x, after x → before x) ∧ (∀ x, before x → after x)) ↔
    ∀ x, before x ↔ after x := by
  exact ⟨fun h x => ⟨h.2 x,h.1 x⟩, fun h => ⟨fun x => (h x).mpr,fun x => (h x).mp⟩⟩

/-! Ecc.3.16 Ecc.3.17 |  | Can a wrong in the place of judgment coexist with a later judgment?
The speaker distinguishes a present wrong from judgment at its appointed time. A claim about a later hearing need not describe what happened at the earlier hearing. -/
theorem judgment (now later : Nat) (distinct : now < later) :
    ∃ fair : Nat → Prop, ¬fair now ∧ fair later := by
  exact ⟨fun t => t = later, Nat.ne_of_lt distinct, rfl⟩

/-! Ecc.3.18 Ecc.3.19 Ecc.3.20 Ecc.3.21 | adam | What question remains after both humans and animals return to dust?
The writer distinguishes a common bodily end from a question about the spirit. Holding the bodily outcome fixed does not decide whether the second outcomes agree. -/
theorem dust (body : Nat) :
    ∃ a b : Bool, (body,a).1 = (body,b).1 ∧ (body,a) ≠ (body,b) := by
  exact ⟨true,false,rfl,by simp⟩

/-! Ecc.4.1 Ecc.4.2 Ecc.4.3 |  | How does the lament order three conditions?
In the setting of unrelieved oppression the speaker compares the living, the dead and those who have never seen the injustice. Given the two comparisons on a common scale, the third follows by transitivity. The scale represents this lament alone. -/
theorem lament (living dead unseen : Nat) (first : living < dead) (second : dead < unseen) :
    living < unseen := by
  exact Nat.lt_trans first second

/-! Ecc.4.4 Ecc.4.5 Ecc.4.6 |  | How can one handful be preferred to two?
The writer contrasts idle hands with restless rivalry. If a second handful adds one unit of benefit but also a cost, the quieter option is strictly preferred on this illustrative scale exactly when the extra cost exceeds one unit. -/
theorem handful (cost : Nat) : 2 < 1 + cost ↔ 1 < cost := by
  omega

/-! Ecc.4.7 Ecc.4.8 Ecc.4.9 Ecc.4.10 Ecc.4.11 Ecc.4.12 |  | What advantage does a companion offer when one person falls?
The solitary worker prompts a comparison with two companions. The examples include warmth, resistance and mutual aid. In the fall example a helper is available exactly when one person has fallen and the other remains standing. -/
theorem companions (firstFalls secondFalls : Bool) :
    ((firstFalls && !secondFalls) || (secondFalls && !firstFalls)) = true ↔
    firstFalls ≠ secondFalls := by
  cases firstFalls <;> cases secondFalls <;> decide

/-! Ecc.4.13 Ecc.4.14 Ecc.4.15 Ecc.4.16 |  | Does an enthusiastic following guarantee the approval of later generations?
The poor youth can rise above a king who refuses advice. Even a great crowd following the successor can coexist with later disapproval. -/
theorem successor (popular lasting : Prop) (crowd : popular) (later : ¬lasting) :
    ¬(popular → lasting) := by
  exact fun claim => later (claim crowd)

/-! Ecc.4.17 Ecc.5.1 Ecc.5.2 Ecc.5.6 |  | How does the counsel to listen qualify the warning about many words?
The worshipper is told to approach ready to hear and to avoid hasty speech. Silence alone does not guarantee readiness to listen. Under the assumption of restraint, attention is still required. -/
theorem attention (listens restrained : Prop) (quiet : restrained) :
    listens ∧ restrained ↔ listens := by
  exact ⟨And.left,fun h => ⟨h,quiet⟩⟩

/-! Ecc.5.3 Ecc.5.4 Ecc.5.5 |  | Which case breaks a promise?
With no vow there is no outstanding obligation under this particular condition. With a vow, payment is required. The one failing case is a vow made and left unpaid. -/
theorem promise (made paid : Bool) :
    ¬(made = true → paid = true) ↔ made = true ∧ paid = false := by
  cases made <;> cases paid <;> decide

/-! Ecc.5.7 Ecc.5.8 |  | Does the existence of a higher official prove every lower judgment is just?
The text observes injustice while speaking of ranks of authority. An official with a superior who nevertheless presides over an injustice defeats that inference. -/
theorem office (supervised just : Prop) (rank : supervised) (wrong : ¬just) :
    ¬(supervised → just) := by
  exact fun claim => wrong (claim rank)

/-! Ecc.5.9 Ecc.5.10 Ecc.5.11 |  | What if the claims on growing wealth increase just as fast?
The observer sees goods increase and more people consuming them. When both increase by the same amount, the balance left to the owner stays the same. The verse does not assign a rate of increase. -/
theorem balance (goods consumed extra : Nat) :
    (goods + extra) - (consumed + extra) = goods - consumed := by
  omega

/-! Ecc.5.12 Ecc.5.13 Ecc.5.14 Ecc.5.15 Ecc.5.16 |  | How much of the accumulated property accompanies its owner?
The speaker compares arrival and departure with empty hands. If nothing can be taken away at departure, the amount carried out equals the starting amount regardless of the intervening accumulation. -/
theorem empty (arrival departure : Nat) (start : arrival = 0) (finish : departure = 0) :
    departure = arrival := by
  exact finish.trans start.symm

/-! Ecc.6.3 Ecc.6.4 Ecc.6.5 Ecc.6.6 |  | Does doubling a long life guarantee a day of enjoyment?
The speaker imagines a very long life with no enjoyment. If the number of days of enjoyment in each of two successive periods is zero, doubling the duration contributes none. -/
theorem years (first second : Nat) :
    first + second = 0 ↔ first = 0 ∧ second = 0 := by
  omega

/-! Ecc.6.7 Ecc.6.8 Ecc.6.9 |  | Does providing food end every desire?
The worker provides for the mouth while appetite remains. A case of provision without satisfaction suffices to show why the text distinguishes what is at hand from wandering desire. -/
theorem appetite (provided satisfied : Prop) (food : provided) (want : ¬satisfied) :
    ¬(provided → satisfied) := by
  exact fun claim => want (claim food)

/-! Ecc.6.10 Ecc.6.11 Ecc.7.1 |  | Can multiplying words by itself resolve uncertainty?
The question about knowing what is profitable follows the warning about disputation. Repeating a proposition any positive number of times adds no new premise. -/
theorem repetition (claim : Prop) (n : Nat) (positive : 0 < n) :
    (∀ i : Nat, i < n → claim) ↔ claim := by
  exact ⟨fun h => h 0 positive, fun h _ _ => h⟩

/-! Ecc.9.1 Ecc.9.2 Ecc.9.3 Ecc.9.4 |  | Can the same event distinguish two different lives?
The speaker lists people of different conduct who meet the same fate. A rule that assigns a single moral label to that fate cannot correctly identify both. -/
theorem commonFate (Event : Type) (judge : Event → Bool) (event : Event) :
    ¬(judge event = true ∧ judge event = false) := by
  rintro ⟨a,b⟩
  exact Bool.false_ne_true (b.symm.trans a)

/-! Ecc.9.5 Ecc.9.6 Ecc.9.7 Ecc.9.8 Ecc.9.9 Ecc.9.10 |  | Why does the speaker move from mortality to action in the present?
The advice to enjoy life and work now assumes that a particular opportunity will not be available later. Given that deadline, taking the opportunity at either time requires taking it now. -/
theorem opportunity (now later : Prop) (closed : ¬later) :
    now ∨ later ↔ now := by
  exact ⟨fun h => h.resolve_right closed, Or.inl⟩

/-! Ecc.9.11 Ecc.9.12 |  | Does “the race is not to the swift” mean a fast runner can never win?
The images of fish and birds emphasize unexpected events. A swift runner who loses refutes a guarantee of victory. A different swift runner may win. The example includes both outcomes. -/
theorem race :
    ∃ swift wins : Bool → Prop,
      (∃ x, swift x ∧ wins x) ∧ ¬(∀ x, swift x → wins x) := by
  exact ⟨fun _ => True, fun x => x = true, ⟨true,trivial,rfl⟩,
    fun h => Bool.false_ne_true (h false trivial)⟩

/-! Ecc.9.13 Ecc.9.14 Ecc.9.15 Ecc.9.16 Ecc.9.17 Ecc.9.18 |  | Can a city benefit from wisdom and forget the person who helped?
The poor man’s wisdom benefits the city, but the story reports that nobody remembers him. A benefit received does not entail that its source will be honoured. -/
theorem city (saved remembered : Prop) (benefit : saved) (forgotten : ¬remembered) :
    ¬(saved → remembered) := by
  exact fun claim => forgotten (claim benefit)

/-! Ecc.10.1 Ecc.10.2 Ecc.10.3 |  | How can a small fault alter the judgment of a whole?
The image of a fly spoiling ointment illustrates how one defect can matter to an assessment. If a standard requires every part to be sound, a single unsound part defeats it irrespective of the size of the whole. -/
theorem ointment (Part : Type) (sound : Part → Prop) (one : Part) (fault : ¬sound one) :
    ¬(∀ part, sound part) := by
  exact fun all => fault (all one)

/-! Ecc.10.4 Ecc.10.5 Ecc.10.6 Ecc.10.7 |  | Can a position of honour certify wisdom?
The writer advises composure before authority and describes errors in the assignment of rank. A fool elevated to a high position is enough to overturn the inference from rank to wisdom. -/
theorem rank (Person : Type) (high wise : Person → Prop)
    (p : Person) (elevated : high p) (fool : ¬wise p) :
    ¬(∀ x, high x → wise x) := by
  exact fun all => fool (all p elevated)

/-! Ecc.10.8 Ecc.10.9 Ecc.10.10 Ecc.10.11 |  | Does having a skill eliminate the possibility of a setback?
The sequence of proverbs describes work that can bring trouble to the worker. One case in which work and a setback occur together defeats a blanket assurance against setbacks. -/
theorem work (works setback : Prop) (both : works ∧ setback) :
    ¬(works → ¬setback) := by
  exact fun promise => promise both.1 both.2

/-! Ecc.10.12 Ecc.10.13 Ecc.10.14 Ecc.10.15 |  | Why contrast multiplying words with ignorance of the future?
One speaker may say a great deal yet be unable to answer a particular question. An unanswered question suffices to rule out knowledge of everything, regardless of how many other questions have answers. -/
theorem words (Question : Type) (knows : Question → Prop) (future : Question)
    (unknown : ¬knows future) : ¬∀ q, knows q := by
  exact fun all => unknown (all future)

/-! Ecc.10.16 Ecc.10.17 Ecc.10.18 Ecc.10.19 |  | Is the contrast between the two courts simply that one eats?
Both descriptions include a meal. The commendation distinguishes its timing and purpose. With a meal given, these two conditions still have to be considered together. -/
theorem court (meal timely strength : Prop) (food : meal) :
    (meal ∧ timely ∧ strength) ↔ timely ∧ strength := by
  exact ⟨And.right,fun h => ⟨food,h⟩⟩

/-! Ecc.10.20 |  | Why does the image of a bird carrying words matter even in a private room?
The proverb imagines an unexpected messenger. If the words can be carried beyond the room, privacy of place alone cannot guarantee secrecy. -/
theorem bird (privateRoom carried secret : Prop) (inside : privateRoom) (flight : carried)
    (reveals : carried → ¬secret) : ¬(privateRoom → secret) := by
  exact fun guarantee => reveals flight (guarantee inside)

/-! Ecc.11.1 Ecc.11.2 Ecc.11.3 Ecc.11.4 Ecc.11.5 Ecc.11.6 |  | Why sow in both morning and evening when the outcome is unknown?
The verse allows either sowing to succeed or both. Assuming both are attempted, there is some yield unless both fail. The earlier images of bread on the waters and portions given to several people also put action before certainty. -/
theorem sowing (morning evening : Bool) :
    (morning || evening) = true ↔ ¬(morning = false ∧ evening = false) := by
  cases morning <;> cases evening <;> decide

/-! Ecc.11.4 Ecc.11.5 Ecc.11.6 |  | What does the second sowing add to the first?
Model the harvest as the sum of two nonnegative yields. The second sowing improves the total exactly when its yield is positive. The comparison leaves that yield unknown. -/
theorem harvest (morning evening : Nat) :
    morning < morning + evening ↔ 0 < evening := by
  omega

/-! Ecc.11.7 Ecc.11.8 Ecc.11.9 Ecc.11.10 Ecc.12.1 |  | Does joy in youth cancel the call to remember?
The counsel holds delight and accountability together. Once present joy is granted, the combined instruction still depends on remembering the Creator. -/
theorem youth (joy remembers : Prop) (delight : joy) :
    joy ∧ remembers ↔ remembers := by
  exact ⟨And.right,fun h => ⟨delight,h⟩⟩

/-! Ecc.12.1 Ecc.12.2 Ecc.12.3 Ecc.12.4 Ecc.12.5 Ecc.12.6 Ecc.12.7 Ecc.12.8 |  | What does the repeated word “before” contribute to the closing images?
The poem urges remembrance before difficult days, darkened lights and the broken vessel at the fountain. Treating the images as two time limits, being earlier than both means being earlier than the first limit reached. No ordering of the images is assumed. -/
theorem before (remember difficult broken : Nat) :
    remember < difficult ∧ remember < broken ↔ remember < min difficult broken := by
  omega

/-! Ecc.12.9 Ecc.12.10 Ecc.12.11 Ecc.12.12 |  | Does the warning about endless books reject careful teaching?
The writer praises the selection of truthful words while warning of the burden of unlimited study. A limit on the amount of reading is compatible with a positive amount of it whenever the limit permits at least one unit. -/
theorem books (bound : Nat) :
    (∃ n : Nat, 0 < n ∧ n ≤ bound) ↔ 0 < bound := by
  exact ⟨fun ⟨_,p,h⟩ => Nat.lt_of_lt_of_le p h,fun p => ⟨bound,p,Nat.le_refl _⟩⟩

/-! Ecc.12.13 Ecc.12.14 |  | Can an unnoticed deed be omitted from a judgment of every deed?
The conclusion gives a reason for the command to live responsibly. If every deed is included, the same holds for every hidden deed. The proof makes the restriction of the universal claim explicit. -/
theorem hiddenDeeds (Deed : Type) (hidden judged : Deed → Prop) (all : ∀ d, judged d) :
    ∀ d, hidden d → judged d := by
  exact fun d _ => all d

end Bible.Preacher
