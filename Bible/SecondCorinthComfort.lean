import Bible.Catalog

namespace Bible.SecondCorinthComfort

/-! 2Co.1.1 2Co.1.2 | paul jesus timothy corinth achaia | How far does the opening address extend?
Paul identifies himself as an apostle of Jesus and names Timothy as brother. Alongside the church at Corinth he addresses all the saints in Achaia. On the stated geographical inclusion, an address to the whole region reaches the local church, without making the two place names interchangeable. -/
theorem address (apostleOf : Talmud.Person → Talmud.Person → Prop)
    (brother : Talmud.Person → Prop)
    (addressed : Catalog.Entry → Prop)
    (inRegion : Catalog.Entry → Catalog.Entry → Prop)
    (first : apostleOf Catalog.paul Catalog.jesus)
    (second : brother Catalog.timothy)
    (locality : inRegion Catalog.corinth Catalog.achaia)
    (scope : addressed Catalog.achaia)
    (includes : ∀ a b, addressed b → inRegion a b → addressed a) :
    apostleOf Catalog.paul Catalog.jesus ∧ brother Catalog.timothy ∧ addressed Catalog.corinth ∧ Catalog.corinth ≠ Catalog.achaia := by
  exact ⟨first,second,includes _ _ scope locality,by decide⟩

/-! 2Co.1.2 2Co.1.3 2Co.1.4 2Co.1.5 | jesus | Can the comfort received in affliction become a resource for others?
After the wish for grace and peace Paul blesses the Father of Jesus and connects the comfort he receives with his ability to comfort others. He also pairs abundant suffering with abundant consolation through Christ. Under the stated purpose the capacity can extend to two distinct people in need. Its exercise is a further question. -/
theorem handedOn (through : Talmud.Person → Prop)
    (afflicted canComfort : Nat → Prop)
    (received : through Catalog.jesus)
    (purpose : through Catalog.jesus → ∀ n, afflicted n → canComfort n) :
    ∀ a b, a ≠ b → afflicted a → afflicted b → ∃ x y, x ≠ y ∧ canComfort x ∧ canComfort y := by
  exact fun a b ne ha hb => ⟨a,b,ne,purpose received a ha,purpose received b hb⟩

/-! 2Co.1.5 2Co.1.6 2Co.1.7 |  | Why can opposite circumstances both support hope for the readers?
Paul considers being afflicted, comforted or exhorted. He describes a benefit to the readers in each case and links their share in suffering with a share in consolation. The common benefit needs only coverage of the alternatives. They need not be mutually exclusive. -/
theorem branches (afflicted comforted exhorted benefit sharePain shareComfort : Prop)
    (circumstances : afflicted ∨ comforted ∨ exhorted)
    (first : afflicted → benefit)
    (second : comforted → benefit)
    (third : exhorted → benefit)
    (hope : sharePain → shareComfort) : benefit ∧ (sharePain ∧ ¬ shareComfort → False) := by
  grind

/-! 2Co.1.8 2Co.1.9 2Co.1.10 | asia | How does the reported danger in Asia challenge a rule about unaided strength?
The burden is said to exceed the writers' strength. They describe despair of life, a change in the object of trust, and deliverance already experienced. That instance refutes the claim that past deliverance shows the danger was within their unaided power. It does not assign the danger a particular cause. -/
theorem asia (burden strength : Catalog.Entry → Nat)
    (delivered : Catalog.Entry → Prop)
    (report : strength Catalog.asia < burden Catalog.asia)
    (rescue : delivered Catalog.asia) :
    ¬ (∀ place, delivered place → burden place ≤ strength place) := by
  exact fun rule => Nat.not_le_of_lt report (rule _ rescue)

/-! 2Co.1.10 2Co.1.11 |  | Are the past rescue, present help and future hope one event?
The letter moves from earlier and present deliverance to trust concerning the future. It asks for help in prayer so that thanks may be given by many. Model the first and last times on opposite sides of the appeal. An answer hoped for later cannot be identical in time with the first rescue. -/
theorem prayer (first appeal hoped : Nat)
    (praying : Nat → Prop)
    (thenRescued : first < appeal)
    (later : appeal < hoped)
    (help : praying appeal) : first ≠ hoped ∧ ∃ t, first < t ∧ t < hoped ∧ praying t := by
  exact ⟨by omega,appeal,thenRescued,later,help⟩

/-! 2Co.1.12 2Co.1.13 2Co.1.14 | jesus | Does partial recognition prevent a mutual relation of glory?
Paul appeals to conscience and to what the readers have read, distinguishes present partial recognition from his hope for the end, and speaks of mutual glory in the day of Jesus. Represent the two directions with the same day. Reciprocity on this pair does not entail that the parties are identical. -/
theorem boast (gloryOf : Nat → Nat → Talmud.Person → Prop)
    (writers readers : Nat)
    (distinct : writers ≠ readers)
    (first : gloryOf writers readers Catalog.jesus)
    (second : gloryOf readers writers Catalog.jesus) :
    ∃ a b, a ≠ b ∧ gloryOf a b Catalog.jesus ∧ gloryOf b a Catalog.jesus := by
  exact ⟨writers,readers,distinct,first,second⟩

/-! 2Co.1.15 2Co.1.16 2Co.1.17 | corinth macedonia judea | How many visits to the readers does the original plan contemplate?
Paul hopes to pass by the readers on the way into Macedonia, return to them from there and be helped onward toward Judea. The ordered itinerary therefore contains two entries for Corinth separated by Macedonia. Repetition in a plan is no claim that either visit occurred. -/
theorem route :
    let route := [Catalog.corinth,Catalog.macedonia,Catalog.corinth,Catalog.judea]
  route.count Catalog.corinth = 2 ∧ route[1]? = some Catalog.macedonia ∧ route.getLast? = some Catalog.judea ∧ route.eraseDups.length = 3 := by
  decide

/-! 2Co.1.17 2Co.1.18 2Co.1.19 2Co.1.20 | paul jesus silas timothy | Does the uncertainty of a journey imply conflicting proclamations by the three preachers?
The question about saying yes and no follows the travel plan. Paul then names himself, Sylvanus and Timothy as preachers of Jesus and locates the affirmation of the promises in him. Recording the same subject for three preachers rules out making the subject depend on which of them speaks. -/
theorem promises (proclaims : Talmud.Person → Talmud.Person)
    (first : proclaims Catalog.paul = Catalog.jesus)
    (second : proclaims Catalog.silas = Catalog.jesus)
    (third : proclaims Catalog.timothy = Catalog.jesus) :
    [Catalog.paul,Catalog.silas,Catalog.timothy].Nodup ∧ ([Catalog.paul,Catalog.silas,Catalog.timothy].map proclaims).eraseDups = [Catalog.jesus] := by
  refine ⟨by decide,?_⟩
  simp only [List.map_cons,List.map_nil,first,second,third]
  decide

/-! 2Co.1.20 2Co.1.21 2Co.1.22 | jesus | What do the confirmation and the pledge have in common?
After affirming the promises in Christ, Paul attributes confirmation in Christ, anointing, sealing and the gift of a pledge to God. Assigning these four actions to one agent shows that the pledge and the confirmation share a source. A pledge alone says nothing about a date of fulfillment. -/
theorem pledge (confirms : Nat → Talmud.Person → Prop)
    (anoints seals givesPledge : Nat → Prop)
    (god : Nat)
    (source : confirms god Catalog.jesus ∧ anoints god ∧ seals god ∧ givesPledge god) :
    ∃ x, confirms x Catalog.jesus ∧ givesPledge x ∧ anoints x ∧ seals x := by
  exact ⟨god,source.1,source.2.2.2,source.2.1,source.2.2.1⟩

/-! 2Co.1.23 2Co.1.24 | corinth | What does the explanation of the deferred visit exclude?
Paul calls God to witness that he stayed away from Corinth in order to spare the readers. He then describes himself and his companions as helpers of joy and disclaims dominion over faith. The decision to stay away cannot establish the exercise of such dominion in the face of that denial. -/
theorem delay (came spares helps rules : Catalog.Entry → Prop)
    (decision : ¬ came Catalog.corinth ∧ spares Catalog.corinth)
    (relation : helps Catalog.corinth ∧ ¬ rules Catalog.corinth) :
    spares Catalog.corinth ∧ helps Catalog.corinth ∧ ¬ (¬ came Catalog.corinth → rules Catalog.corinth) := by
  grind

end Bible.SecondCorinthComfort
