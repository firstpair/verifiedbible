import Bible.Catalog
import Bible.Itinerary
import Bible.ExodusWaters

namespace Bible.DeuWaters

/-! Deu.2.6 Deu.2.27 Deu.2.28 Deu.2.30 | sihon moses | Does offering to pay for water secure passage?
The earlier instruction establishes a practice of paying for provisions. The request to Sihon combines an offer to pay with a request for transit. His refusal is a counterexample to the claim that making the offer guarantees access. -/
theorem transit (food water pass : Prop) (offer : food ∧ water) (refusal : ¬ pass) :
    ¬ (∀ _ : food, water → pass) := fun h => refusal (h offer.1 offer.2)

/-! Deu.5.8 Deu.5.9 Exo.20.4 |  | Does repeating the command leave out creatures in the water?
Separate the water clause from heaven and earth with the earlier Exodus proof. A creature in the water still comes under the prohibition even if the other two conditions are false. -/
theorem domains (sky land water forbid : Prop)
    (command : sky ∨ land ∨ water → forbid) (aquatic : water) : forbid :=
  ((Bible.ExodusWaters.likeness sky land water forbid).mp command).2 aquatic

/-! Deu.6.11 Deu.6.12 Deu.6.13 |  | Why mention cisterns the new residents never dug?
A full household can include a cistern inherited from earlier workers. In this example possession and the work of digging belong to different parties. Being the present owner does not establish authorship. -/
theorem cistern {Person : Type} (resident digger : Person) (dug owns : Person → Prop)
    (work : dug digger) (gift : owns resident) (inherited : ¬ dug resident) :
    resident ≠ digger ∧ ¬ (∀ p, owns p → dug p) :=
  ⟨fun same => inherited (same.symm ▸ work), fun h => inherited (h resident gift)⟩

/-! Deu.8.7 Deu.8.11 Deu.8.14 Deu.8.15 Deu.8.17 Deu.8.18 |  | How does the dry wilderness challenge a claim of self-sufficiency?
The promised land has springs. The journey included an arid place where the travelers depended on water from a rock. One such dependency refutes a claim that the travelers supplied every need by their own strength. -/
theorem wilderness {Need : Type} (met alone : Need → Prop) (water : Need)
    (provided : met water) (dependent : ¬ alone water) :
    ¬ (∀ n, met n → alone n) := fun h => dependent (h water provided)

/-! Deu.9.9 Deu.9.18 Deu.9.19 | moses | Why count two periods of fasting here?
The first ascent is for the tablets. The later passage describes intercession after the sin. Given two nonoverlapping spans of forty days, the end of the second is at least eighty days from the first beginning. Nights are paired with days in each span. -/
theorem intercession (a b c d : Nat) (first : b = a + 40) (next : b ≤ c)
    (second : d = c + 40) : a + 80 ≤ d ∧ a ≠ c := by omega

/-! Deu.10.6 Deu.10.7 Num.33.32 Num.33.33 | hor-haggidgad jotbathah | Which part of the route agrees with Numbers?
Read Gadgad and Jetebatha as the stations in Numbers. The two places occur as one consecutive leg of the checked route. This local agreement leaves the order of the preceding stations open. -/
theorem torrents :
    Bible.Itinerary.legs.filter (fun leg => leg.1 == "hor-haggidgad") =
      [("hor-haggidgad","jotbathah")] := by decide

/-! Deu.11.10 Deu.11.11 Deu.11.12 | egypt | How does changing the source of water change the farmer’s task?
The comparison sets a garden supplied by human irrigation beside hills watered by rain. Under the two supply rules, working the irrigation channel while rain is absent produces opposite results. This describes the contrast in the passage. -/
theorem gardens (irrigated rain garden hill : Prop)
    (old : garden ↔ irrigated) (newLand : hill ↔ rain) :
    garden ∧ ¬ hill ↔ irrigated ∧ ¬ rain := and_congr old (not_congr newLand)

/-! Deu.16.3 Deu.16.4 Exo.13.7 |  | Do the seven days and the first morning set one deadline?
Both texts forbid visible leaven for seven days. Deuteronomy also gives a first-morning limit for the meal. On a calendar starting with the evening of sacrifice, six further days remain after that first interval. -/
theorem deadlines (start morning finish : Nat) (meal : morning = start + 1)
    (festival : finish = start + 7) : morning < finish ∧ finish - morning = 6 := by omega

/-! Deu.2.28 Deu.23.3 Deu.23.4 Deu.23.5 | moab ammon balaam beor | Is buying provisions equivalent to being met with bread and water?
The account distinguishes an offer to purchase from a welcome extended by the hosts. With payment proposed and a welcome absent, treating these as equivalent would contradict the two descriptions. The model distinguishes the actions independently of who performed them. -/
theorem welcome (offer greeted : Prop) (price : offer) (absent : ¬ greeted) :
    ¬ (offer ↔ greeted) := fun same => absent (same.mp price)

/-! Deu.23.10 Deu.23.11 |  | Does washing alone fix the time of return?
The camp rule requires washing and waiting for sunset. A time after washing but before sunset passes the first test and fails the conjunction. At or after sunset both hold if the washing was earlier. -/
theorem returnTime (wash sunset time : Nat) (evening : wash < sunset) :
    (wash ≤ time ∧ sunset ≤ time ↔ sunset ≤ time) ∧
    ¬ (wash ≤ wash ∧ sunset ≤ wash) := by omega

/-! Deu.29.10 Deu.29.11 Deu.29.12 Deu.29.14 Deu.29.15 |  | Is the covenant limited to those assembled, down to the water carriers?
The water carriers are explicitly among those present. The speech then includes absent people too. Given one absent participant, the covenant covers the carrier yet extends beyond the assembly. -/
theorem carriers {Person : Type} (present included : Person → Prop)
    (carrier absent : Person) (here : present carrier) (away : ¬ present absent)
    (scope : ∀ x, present x ∨ ¬ present x → included x) :
    included carrier ∧ ¬ (∀ x, included x → present x) :=
  ⟨scope carrier (.inl here), fun h => away (h absent (scope absent (.inr away)))⟩

/-! Deu.30.11 Deu.30.12 Deu.30.13 Deu.30.14 |  | Why ask who could cross the sea?
The imagined excuse requires that someone first fetch the command. Under the stated premise that hearing and doing are possible here without a crossing or ascent, neither trip can be a necessary condition. -/
theorem crossing (hear act sea sky : Prop) (localAccess : hear ∧ act)
    (here : ¬ sea ∧ ¬ sky) : ¬ (hear ∧ act → sea ∨ sky) :=
  fun needed => (needed localAccess).elim here.1 here.2

/-! Deu.32.49 Deu.32.50 Deu.32.51 Deu.32.52 Deu.34.1 Deu.34.2 Deu.34.3 Deu.34.4 | moses aaron nebo-mount hor-mount meribah | Does the view from Nebo imply permission to cross?
The judgment at the waters distinguishes seeing from entering. The closing panorama reaches to the sea. The reported view fulfills one part of the announcement without canceling the restriction on entry. -/
theorem view {Place : Type} (seen enter : Place → Prop) (land sea : Place)
    (panorama : seen land ∧ seen sea) (barred : ¬ enter land) :
    seen sea ∧ ¬ (∀ p, seen p → enter p) :=
  ⟨panorama.2, fun h => barred (h land panorama.1)⟩

/-! Deu.32.51 Deu.33.8 | levi moses meribah | Does the shared reference to contested waters identify the subjects of the two speeches?
The judgment addresses Moses and the blessing names Levi. Even if both passages point to the same waters, assigning the same place to these two distinct figures cannot identify a unique subject. The figure addressed as the holy one remains an interpretive question. -/
theorem subjects (mentioned : Talmud.Person → Prop)
    (judgment : mentioned Bible.Catalog.moses) (blessing : mentioned Bible.Catalog.levi) :
    ¬ ∃ p, ∀ x, mentioned x → x = p := by
  rintro ⟨p,only⟩
  have same := (only _ judgment).trans (only _ blessing).symm
  exact (by decide : Bible.Catalog.moses ≠ Bible.Catalog.levi) same

/-! Deu.33.18 Deu.33.19 Deu.33.23 Deu.34.2 | zebulun naphtali | Can a reference to the sea identify a unique tribe?
The seashore in the preceding blessing and the sea in Naphtali’s inheritance are attached to distinct names. The two shared catalogue identities rule out a unique bearer of the sea motif. This leaves the geographical identification of the waters open. -/
theorem shores (sea : Talmud.Person → Prop)
    (wealth : sea Bible.Catalog.zebulun) (land : sea Bible.Catalog.naphtali) :
    ∃ a b, sea a ∧ sea b ∧ a ≠ b :=
  ⟨_,_,wealth,land,by decide⟩

end Bible.DeuWaters
