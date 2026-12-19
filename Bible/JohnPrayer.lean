import Bible.Catalog

namespace Bible.JohnPrayer

/-! Jhn.17.1 Jhn.17.2 Jhn.17.3 Jhn.17.4 Jhn.17.5 | jesus | What two objects of knowledge appear in the description of eternal life?
Jesus asks for glorification, speaks of authority to give life and identifies knowledge of the only true God and of the one sent. The work on earth is described as finished. Taking the description of life as a conjunction, ignorance of either object rules it out in that sense. -/
theorem knowledge (sent : Talmud.Person → Prop)
    (knows : Talmud.Person → Prop)
    (knowsFather eternalLife : Prop)
    (mission : sent Catalog.jesus)
    (meaning : eternalLife ↔ knowsFather ∧ knows Catalog.jesus) :
    sent Catalog.jesus ∧ (¬ eternalLife ↔ ¬ knowsFather ∨ ¬ knows Catalog.jesus) := by
  grind

/-! Jhn.17.6 Jhn.17.7 Jhn.17.8 |  | Which transfer explains how the disciples come to receive the words?
What the Father gives the speaker he gives to the disciples. They receive the words and believe he was sent. The two transfers can be composed for each word. No claim about words outside the initial gift follows from this chain. -/
theorem words (given passed received : Nat → Prop)
    (first : ∀ w, given w → passed w)
    (second : ∀ w, passed w → received w) : ¬ ∃ w, given w ∧ ¬ received w := by
  grind

/-! Jhn.17.9 Jhn.17.10 Jhn.17.11 Jhn.17.12 Jhn.17.13 |  | How does the stated exception restrict the claim about keeping those given?
The prayer turns to those given to the speaker who remain in the world. It asks for their unity and recalls keeping them during his presence. The reference to the son of perdition singles out one possible exception. Any two losses within the specified group must then refer to the same person. -/
theorem exception (given lost : Nat → Prop)
    (exceptional : Nat)
    (limit : ∀ p, given p → lost p → p = exceptional) :
    ∀ p q, given p ∧ lost p → given q ∧ lost q → p = q := by
  exact fun _ _ a b => (limit _ a.1 a.2).trans (limit _ b.1 b.2).symm

/-! Jhn.17.14 Jhn.17.15 Jhn.17.16 Jhn.17.17 Jhn.17.18 Jhn.17.19 |  | How can the disciples be sent into the world while being described as outside its allegiance?
Receiving the word occasions hostility. The petition asks for protection from evil while declining removal from the world. The disciples are sent into it and are to be sanctified in truth. Destination and allegiance are distinct predicates, as are protection and removal. -/
theorem world (sent belongs : Prop)
    (asksProtection asksRemoval : Prop)
    (mission : sent ∧ ¬ belongs)
    (petition : asksProtection ∧ ¬ asksRemoval) :
    ¬ (sent → belongs) ∧ ¬ (asksProtection → asksRemoval) := by
  grind

/-! Jhn.17.20 Jhn.17.21 Jhn.17.22 Jhn.17.23 |  | Which further group is included in the request for unity?
The prayer extends to those who will believe through the disciples’ word. The purpose of their unity concerns the world’s recognition of the mission and love. If even one later believer lies outside the first circle, restriction of the prayer to the first circle fails. This concerns the scope of the request, leaving its fulfillment open. -/
theorem scope (first later included : Nat → Prop)
    (extendsTo : ∀ p, later p → included p)
    (newPerson : ∃ p, later p ∧ ¬ first p) : ¬ ∀ p, included p → first p := by
  grind

/-! Jhn.17.24 Jhn.17.25 Jhn.17.26 |  | Which two temporal claims about the name close the prayer?
After asking that those given may be with him and see his glory, the speaker distinguishes the world’s lack of knowledge from his own and the disciples’ recognition of his mission. He says he has made the name known and will do so again. A completed disclosure can therefore coexist with a further one promised to the same audience. -/
theorem name (knownToSpeaker knownToWorld disclosed willDisclose : Prop)
    (contrast : knownToSpeaker ∧ ¬ knownToWorld)
    (word : disclosed ∧ willDisclose) :
    ¬ (knownToSpeaker → knownToWorld) ∧ ¬ (disclosed → ¬ willDisclose) := by
  grind

end Bible.JohnPrayer
