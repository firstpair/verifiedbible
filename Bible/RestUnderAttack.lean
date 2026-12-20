import Bible.Catalog

namespace Bible.RestUnderAttack

/-! 1Ma.1.41 1Ma.1.45 1Ma.1.48 1Ma.2.32 1Ma.2.34 1Ma.2.36 1Ma.2.37 1Ma.2.38 1Ma.2.40 1Ma.2.41 | sabbath | Does the decision after the slaughter permit initiating battle on the sabbath?
The earlier prohibition and profanations precede an attack in which the group declines even to throw a stone. The survivors resolve to resist those who come against them. Their conditional decision can hold with a policy of never attacking first. -/
theorem decision (attack defend : Catalog.Entry → Prop)
    (decision : attack Catalog.sabbath → defend Catalog.sabbath) :
    ∃ initiate : Catalog.Entry → Prop, (attack Catalog.sabbath → defend Catalog.sabbath) ∧ ¬ initiate Catalog.sabbath := by
  exact ⟨fun _ => False,decision,id⟩

/-! 1Ma.2.38 1Ma.2.40 1Ma.2.41 | sabbath | Why does the reasoning about universal nonresistance call for a change of policy?
The report counts a thousand persons killed. The deliberation supposes that if everyone acted as they did then all would perish. Given a survivor and that conditional, there must be an exception to the policy. The argument does not predict the number who will survive. -/
theorem survival (refuse : Nat → Catalog.Entry → Prop)
    (perish : Nat → Prop)
    (danger : (∀ p, refuse p Catalog.sabbath) → ∀ p, perish p)
    (spared : ∃ p, ¬ perish p) : ∃ p, ¬ refuse p Catalog.sabbath := by
  apply Classical.byContradiction
  intro all
  obtain ⟨p,h⟩ := spared
  exact h (danger (fun q => Classical.byContradiction fun acts => all ⟨q,acts⟩) p)

/-! 1Ma.9.34 1Ma.9.43 1Ma.9.44 1Ma.9.48 | bacchides-river jordan sabbath jonathan-apphus | Do the two sabbath notices at the Jordan name the same person as the swimmers?
Bacchides comes over the Jordan and later comes to its bank in two reports. Jonathan calls his companions to act and then swims over with them. The sabbath notices name the commander approaching the river. The account of swimming names the other leader. -/
theorem river :
    let reports := [(Catalog.«bacchides-river»,Catalog.jordan,Catalog.sabbath),(Catalog.«bacchides-river»,Catalog.jordan,Catalog.sabbath)]
    let swim := (Catalog.«jonathan-apphus»,Catalog.jordan)
    reports.map (fun r => r.2.1) = [swim.2,swim.2] ∧
      reports.map (fun r => r.2.2) = [Catalog.sabbath,Catalog.sabbath] ∧ swim.1 ∉ reports.map Prod.fst := by
  decide

/-! 2Ma.5.25 2Ma.6.6 2Ma.6.11 2Ma.15.1 2Ma.15.2 2Ma.15.3 2Ma.15.4 | sabbath | How can the report that the sabbaths were not kept coexist with the discovery of people observing one secretly?
A commander waits until the holiday before attacking. The account of suppression then mentions the private gathering in caves, and the later protest to Nicanor names the command again. Reading the general report as an absence of public observance permits the secret exception. Reading it as a universal absence would exclude it. -/
theorem hidden (observes publicAct : Nat → Catalog.Entry → Prop)
    (hiddenGroup : ∃ p, observes p Catalog.sabbath)
    (ban : ∀ p, observes p Catalog.sabbath → ¬ publicAct p Catalog.sabbath) :
    (∃ p, observes p Catalog.sabbath ∧ ¬ publicAct p Catalog.sabbath) ∧ ¬ (∀ p, ¬ observes p Catalog.sabbath) := by
  obtain ⟨p,h⟩ := hiddenGroup
  exact ⟨⟨p,h,ban p h⟩,fun no => no p h⟩

/-! 2Ma.8.26 2Ma.8.27 2Ma.8.28 2Ma.12.38 2Ma.12.39 | sabbath | In which order do pursuit, rest and distribution occur?
The pursuit stops on the day before the sabbath. The spoils are distributed afterward. In another account purification at Odollam and observance of the seventh day precede the recovery of the bodies on the following day. Only that second report fixes the following day exactly. -/
theorem following (rest : Catalog.Entry → Nat)
    (stop divide : Nat)
    (eve : stop + 1 = rest Catalog.sabbath)
    (after : rest Catalog.sabbath < divide) :
    stop + 2 ≤ divide ∧ (divide = stop + 2 ↔ divide = rest Catalog.sabbath + 1) := by
  omega

end Bible.RestUnderAttack
