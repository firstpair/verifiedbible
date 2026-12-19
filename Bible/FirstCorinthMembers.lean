import Bible.Catalog
import Bible.Corinth

namespace Bible.FirstCorinthMembers

/-! 1Co.12.1 1Co.12.2 1Co.12.3 | gentile jesus | What follows from combining the two restrictions on speech?
Paul recalls the readers’ former life among the nations, led to mute idols. He then says that confessing Jesus as Lord requires the Spirit and that speech by the Spirit excludes cursing Jesus. Composing the two statements rules out the curse in the same act of confession. It does not prove a converse about every utterance. -/
theorem confession (formerlyAmong : Catalog.Entry → Prop)
    (confesses curses : Nat → Talmud.Person → Prop)
    (bySpirit : Nat → Prop)
    (past : formerlyAmong Catalog.gentile)
    (test : ∀ n, confesses n Catalog.jesus → bySpirit n)
    (exclusion : ∀ n, bySpirit n → ¬ curses n Catalog.jesus) :
    formerlyAmong Catalog.gentile ∧ ∀ n, confesses n Catalog.jesus → ¬ curses n Catalog.jesus := by
  exact ⟨past,fun n h => exclusion _ (test _ h)⟩

/-! 1Co.12.4 1Co.12.5 1Co.12.6 1Co.12.7 |  | What is common to the gifts when the ministries differ?
Paul pairs graces with the same Spirit, ministries with the same Lord and operations with the same God, then assigns the manifestation a purpose of benefit. Distinct gifts from one source for one purpose make neither source nor purpose a unique identifier for the gift. -/
theorem variety (source purpose : Nat → Nat)
    (first other : Nat)
    (different : first ≠ other)
    (same : source first = source other)
    (benefit : purpose first = purpose other) :
    ¬ (∀ a b, source a = source b → purpose a = purpose b → a = b) := by
  exact fun unique => different (unique _ _ same benefit)

inductive Gift where
    | wisdom | knowledge | faith | healing | miracles | prophecy | discernment | tongues | interpretation
    deriving DecidableEq

open Gift

def gifts : List Gift := [wisdom,knowledge,faith,healing,miracles,prophecy,discernment,tongues,interpretation]

/-! 1Co.12.8 1Co.12.9 1Co.12.10 1Co.12.11 |  | How many distinct descriptions precede the statement about distribution?
Counting wisdom and knowledge separately and distinguishing tongues from their interpretation gives nine items in verses 8 through 10. The following verse assigns their distribution to one Spirit. The count is of descriptions, and places no upper or lower bound of nine on the recipients. -/
theorem giftsListed :
    gifts.length = 9 ∧ gifts.Nodup ∧ tongues ∈ gifts ∧ interpretation ∈ gifts ∧ tongues ≠ interpretation := by
  decide

/-! 1Co.12.12 1Co.12.13 1Co.12.14 | judah gentile jesus | Which distinctions survive the common baptism and drink?
Paul compares Christ with a body of many members. He names Jews and Gentiles, slaves and free, then speaks of one baptismal destination and a common drink. For two distinct participants drawn from the named groups the earlier body argument shows that membership in this body cannot determine personal identity. -/
theorem baptism (peopleOf : Nat → Talmud.Person → Prop)
    (among : Nat → Catalog.Entry → Prop)
    (drink : Nat → Prop)
    (baptizedInto : Nat → Talmud.Person)
    (a b : Nat)
    (pair : peopleOf a Catalog.judah ∧ among b Catalog.gentile ∧ a ≠ b)
    (common : ∀ x, baptizedInto x = Catalog.jesus ∧ drink x) :
    drink a ∧ drink b ∧ ¬ (∀ x y, baptizedInto x = baptizedInto y → x = y) := by
  exact ⟨(common _).2,(common _).2,Corinth.body baptizedInto Catalog.jesus (fun x => (common x).1) a b pair.2.2⟩

/-! 1Co.12.15 1Co.12.16 |  | Can a member reason from being different to being excluded?
The foot compares itself with a hand and the ear with an eye. In either pair, knowing that the first belongs and differs from the second refutes a rule making resemblance to the second necessary for membership. One application of the same argument handles each complaint. -/
theorem denial (belongs : Nat → Prop)
    (foot hand ear eye : Nat)
    (first : belongs foot ∧ foot ≠ hand)
    (second : belongs ear ∧ ear ≠ eye) :
    ¬ (∀ m, belongs m → m = hand) ∧ ¬ (∀ m, belongs m → m = eye) := by
  exact ⟨fun h => first.2 (h _ first.1),fun h => second.2 (h _ second.1)⟩

/-! 1Co.12.17 1Co.12.18 1Co.12.19 1Co.12.20 |  | What does the thought experiment of a body consisting entirely of an eye lose?
Paul asks where hearing would be if the whole body were eye, then asks a corresponding question about smell. For either pair of functions take one member exercising the second function to the exclusion of the first. That member alone rules out the proposed uniform body. -/
theorem senses (member sees hears smells : Nat → Prop)
    (ear nose : Nat)
    (hearing : member ear ∧ hears ear ∧ ¬ sees ear)
    (smell : member nose ∧ smells nose ∧ ¬ hears nose) :
    ¬ (∀ x, member x → sees x) ∧ ¬ (∀ x, member x → hears x) := by
  exact ⟨fun h => hearing.2.2 (h _ hearing.1),fun h => smell.2.2 (h _ smell.1)⟩

/-! 1Co.12.21 1Co.12.22 1Co.12.23 1Co.12.24 1Co.12.25 |  | Can apparent weakness be used as a test of dispensability?
The eye needs the hand and the head the feet. The comparison then calls seemingly feeble parts necessary and gives greater honor where it was lacking for the sake of mutual care. A member meeting both descriptions defeats a ranking in which every apparent weakness entails dispensability. -/
theorem weakness (weak needed lacksHonor givenHonor : Nat → Prop)
    (part : ∃ x, weak x ∧ lacksHonor x)
    (value : ∀ x, weak x → needed x)
    (care : ∀ x, lacksHonor x → givenHonor x) : ∃ x, weak x ∧ needed x ∧ givenHonor x := by
  obtain ⟨x,w,l⟩ := part
  exact ⟨x,w,value x w,care x l⟩

/-! 1Co.12.25 1Co.12.26 1Co.12.27 | jesus | Does a single member’s experience reach the others in the comparison?
Paul connects care against division with two universal responses, suffering with a member who suffers and rejoicing with one honored. When one of each is given, every member of the body of Christ participates in both responses even if the original experiences belong to different people. -/
theorem sympathy (memberOf : Nat → Talmud.Person → Prop)
    (suffers honored : Nat → Prop)
    (suffersWith rejoicesWith : Nat → Nat → Prop)
    (a b : Nat)
    (events : memberOf a Catalog.jesus ∧ suffers a ∧ memberOf b Catalog.jesus ∧ honored b)
    (care : ∀ x y, memberOf x Catalog.jesus → memberOf y Catalog.jesus → (suffers y → suffersWith x y) ∧ (honored y → rejoicesWith x y)) :
    ∀ x, memberOf x Catalog.jesus → suffersWith x a ∧ rejoicesWith x b := by
  intro x hx
  exact ⟨(care _ _ hx events.1).1 events.2.1,(care _ _ hx events.2.2.1).2 events.2.2.2⟩

/-! 1Co.12.28 1Co.12.29 1Co.12.30 1Co.12.31 |  | Does a gift listed for the church have to be held by everyone in it?
Apostles, prophets and teachers lead the next list. Questions about their roles and about healing, tongues and interpretation expect a negative answer to universal possession. Existence of the gift in the community together with that answer yields two distinct members differing in its possession. The encouragement about better gifts can address both. -/
theorem distribution (has : Nat → Gift → Prop)
    (present : ∃ n, has n tongues)
    (question : ¬ ∀ n, has n tongues) : ∃ a b, a ≠ b ∧ has a tongues ∧ ¬ has b tongues := by
  obtain ⟨a,h⟩ := present
  apply Classical.byContradiction
  intro never
  apply question
  intro b
  apply Classical.byContradiction
  intro no
  exact never ⟨a,b,fun eq => no (eq ▸ h),h,no⟩

end Bible.FirstCorinthMembers
