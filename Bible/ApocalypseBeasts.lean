import Bible.Catalog

namespace Bible.ApocalypseBeasts

/-! Rev.12.3 Rev.12.18 Rev.13.1 Rev.13.2 | satan sea-beast | How do the seven heads and ten horns distinguish the appearance from the sea from the earlier dragon?
The counts of heads and horns agree. The dragon has seven diadems on the heads. The beast from the sea has ten on the horns. The difference of three survives even with the same head and horn counts. The list of diadems therefore cannot be obtained by copying every number from the dragon. -/
theorem diadems (heads horns crowns : Catalog.Entry → Nat)
    (earlier : heads Catalog.satan = 7 ∧ horns Catalog.satan = 10 ∧ crowns Catalog.satan = heads Catalog.satan)
    (later : heads Catalog.«sea-beast» = 7 ∧ horns Catalog.«sea-beast» = 10 ∧ crowns Catalog.«sea-beast» = horns Catalog.«sea-beast») :
    heads Catalog.satan = heads Catalog.«sea-beast» ∧ horns Catalog.satan = horns Catalog.«sea-beast» ∧ crowns Catalog.«sea-beast» = crowns Catalog.satan + 3 := by
  omega

/-! Rev.13.1 Rev.13.2 Rev.13.3 Rev.13.4 | sea-beast earth-beast satan | Does the account of power name the same source as the place of emergence?
The sea names the point of emergence. The dragon supplies the power, and the account of the healed wound leads into homage to both the giver and the recipient. Keeping the relations separate gives two distinct recipients of homage. -/
theorem source :
    let origin := [("sea",Catalog.«sea-beast»),("earth",Catalog.«earth-beast»)]
  let homage := [Catalog.satan,Catalog.«sea-beast»]
  origin.lookup "sea" = some Catalog.«sea-beast» ∧ homage.Nodup ∧ Catalog.«earth-beast» ∉ homage ∧ Catalog.satan ∉ origin.map Prod.snd := by
  decide

/-! Rev.13.5 Rev.13.6 Rev.13.7 Rev.11.2 | sea-beast gentile | Do equal periods for the beast's authority and the occupation of the city entail equal endpoints?
Both periods are forty-two months. With that common duration, agreement of the endpoints is equivalent to agreement of the starting points. The second claim therefore still needs evidence about when each begins. -/
theorem term (starts ends : Catalog.Entry → Nat)
    (first : ends Catalog.«sea-beast» = starts Catalog.«sea-beast» + 42)
    (other : ends Catalog.gentile = starts Catalog.gentile + 42) :
    ends Catalog.«sea-beast» = ends Catalog.gentile ↔ starts Catalog.«sea-beast» = starts Catalog.gentile := by
  omega

/-! Rev.13.6 Rev.13.7 Rev.13.8 Rev.13.9 | the-lamb sea-beast | What does refusal of worship imply for a person in the stated domain?
The clause about the book concerns those dwelling on earth. Under the assertion that each inhabitant absent from the book worships the beast, a nonworshipping inhabitant must be recorded in the book. It is unnecessary to assert that everyone recorded refuses. -/
theorem book (dwells : Nat → Prop)
    (written adores : Nat → Catalog.Entry → Prop)
    (allOthers : ∀ x, dwells x → ¬ written x Catalog.«the-lamb» → adores x Catalog.«sea-beast») :
    ∀ x, dwells x → ¬ adores x Catalog.«sea-beast» → written x Catalog.«the-lamb» := by
  intro x house refusal
  exact Classical.byContradiction (fun absent => refusal (allOthers x house absent))

/-! Rev.13.9 Rev.13.10 |  | What results when a person both leads into captivity and kills by the sword?
The two clauses attach captivity to taking captives and death by the sword to killing by it. Applying both to a single subject gives both consequences. Nothing in those implications says that every captive had previously taken a captive. -/
theorem reciprocity (takes kills captive slain : Prop)
    (first : takes → captive)
    (second : kills → slain) : takes ∧ kills → captive ∧ slain := by
  grind

/-! Rev.13.11 Rev.13.12 Rev.13.13 Rev.13.14 | earth-beast sea-beast | Which beast directs the making of the image, and which does the image represent?
The figure rising from the earth speaks like a dragon. It acts in sight of the first beast and orders an image of the wounded beast which lived. Even with authority shared, giver of this direction and represented subject remain differently indexed. -/
theorem image (ordersImage : Catalog.Entry → Catalog.Entry → Prop)
    (wounded : Catalog.Entry → Prop)
    (direction : ordersImage Catalog.«earth-beast» Catalog.«sea-beast»)
    (scar : wounded Catalog.«sea-beast») : ∃ x y, ordersImage x y ∧ wounded y ∧ x ≠ y := by
  exact ⟨Catalog.«earth-beast»,Catalog.«sea-beast»,direction,scar,by decide⟩

/-! Rev.13.14 Rev.13.15 Rev.13.16 | sea-beast | How does refusal to worship the image differ from refusal to take a mark?
In this part of the vision death is attached to refusal to worship the image. The command about the mark follows. The first sanction can be proved from its stated condition without any premise about a mark, and gives no rule that a mark suffices to avoid it. -/
theorem imageVoice (imageOf : Nat → Catalog.Entry)
    (refuses threatened marked : Nat → Prop)
    (order : ∀ p, imageOf p = Catalog.«sea-beast» → refuses p → threatened p) :
    ∀ p, imageOf p = Catalog.«sea-beast» → marked p ∧ refuses p → threatened p := by
  exact fun p h a => order p h a.2

/-! Rev.13.16 Rev.13.17 |  | What happens to either proposed transaction when all three qualifications are absent?
The prohibition covers buying and selling. The text gives the character, the name or the number as alternatives. Failure of every alternative therefore rules out each transaction under the restriction. Possession of a qualification by itself gives no buyer, seller or contract. -/
theorem trade (buy sell mark name number : Prop)
    (restriction : buy ∨ sell → mark ∨ name ∨ number) :
    ¬ mark ∧ ¬ name ∧ ¬ number → ¬ buy ∧ ¬ sell := by
  grind

/-! Rev.13.17 Rev.13.18 |  | How much identification does the printed number by itself provide?
The reading gives six hundred sixty-six. Computing it from hundreds, tens and units fixes a value. Assigning the same value to different candidate names shows why a rule making a number identify a unique name would be needed to identify a person. No individual is supplied by the calculation. -/
theorem number :
    let value := 6 * 100 + 6 * 10 + 6
  value = 666 ∧ ¬ (∀ code : Bool → Nat, ∀ a b, code a = value → code b = value → a = b) := by
  refine ⟨by decide,?_⟩
  intro unique
  have h := unique (fun _ => 666) false true rfl rfl
  contradiction

end Bible.ApocalypseBeasts
