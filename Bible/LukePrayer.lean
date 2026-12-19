import Bible.Catalog

namespace Bible.LukePrayer

/-! Luk.11.1 Luk.11.2 Luk.11.3 Luk.11.4 | john | Who supplies the example in the request to learn to pray, and who answers it?
A disciple recalls John’s teaching. The prayer that follows addresses the Father and asks for bread, forgiveness and protection from temptation. Its petition about sins expressly includes forgiving everyone indebted to the speakers. On that reading a single retained debt would contradict their description of their own practice. -/
theorem petition (teaches : Talmud.Person → Prop)
    (debtor forgiven : Nat → Prop)
    (model : teaches Catalog.john)
    (prayer : ∀ i, debtor i → forgiven i) :
    teaches Catalog.john ∧ ¬ ∃ i, debtor i ∧ ¬ forgiven i := by
  grind

/-! Luk.11.5 Luk.11.6 Luk.11.7 Luk.11.8 Luk.11.9 Luk.11.10 |  | Why need the friend at the door persist after the householder’s first answer?
A visitor arrives and the host asks a friend for three loaves. The shut door and sleeping children explain the refusal. Persistence leads to provision of as many as are needed. If the original request measures that need, the eventual supply rules out a shortage despite the initial answer. -/
theorem midnight (needed supplied : Nat)
    (keepsKnocking : Prop)
    (request : needed = 3)
    (stays : keepsKnocking)
    (reply : keepsKnocking → needed ≤ supplied) : 3 ≤ supplied ∧ supplied ≠ 0 := by
  have := reply stays
  omega

/-! Luk.11.9 Luk.11.10 Luk.11.11 Luk.11.12 Luk.11.13 |  | Which substitutions are excluded by the three questions about gifts?
Bread is contrasted with a stone, fish with a serpent and an egg with a scorpion. The argument from parental gifts to the gift of the good Spirit depends on the kind of answer as well as its occurrence. Merely receiving an object would leave room for all three substitutions. -/
theorem fish (substitution : Fin 3 → Prop)
    (bread : ¬ substitution 0)
    (fish : ¬ substitution 1)
    (egg : ¬ substitution 2) : ¬ ∃ i, substitution i := by
  rintro ⟨i,h⟩
  have bound := i.isLt
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  grind

/-! Luk.11.14 Luk.11.15 Luk.11.16 Luk.11.17 Luk.11.18 Luk.11.19 Luk.11.20 | satan | Which premise makes the divided kingdom reply bear on the accusation?
Once the formerly mute man speaks, some attribute the expulsion to Beelzebub and others demand a sign. The reply says a divided kingdom cannot stand. If the alleged agency amounts to division within Satan’s kingdom, its continued standing excludes that explanation. The alternative argument from the finger of God is stated separately. -/
theorem kingdom (divided stands : Catalog.Entry → Prop)
    (allegation finger arrived : Prop)
    (charge : allegation → divided Catalog.satan)
    (fall : ∀ k, divided k → ¬ stands k)
    (sign : finger → arrived) :
    (stands Catalog.satan → ¬ allegation) ∧ (¬ arrived → ¬ finger) := by
  grind

/-! Luk.11.21 Luk.11.22 Luk.11.23 |  | How can the armed guard’s possessions cease to be secure?
An armed man keeps his goods while he guards the court. A stronger victor strips away the very armour on which he relied and divides the spoils. Distinguishing the two times prevents the first security from being read as permanent. The call to gather then excludes neutrality in that work. -/
theorem stronger (guard safe defeated gathering scattered : Prop)
    (before : guard → safe)
    (after : defeated → ¬ safe)
    (rule : ¬ gathering → scattered) : (defeated → ¬ guard) ∧ (¬ scattered → gathering) := by
  grind

/-! Luk.11.24 Luk.11.25 Luk.11.26 |  | How many spirits return to the swept house?
After wandering through dry places and finding no rest the original spirit goes back. It brings seven others worse than itself. Counting the original separately gives eight occupants at the end, seven more than at the beginning. -/
theorem dryPlaces (first others last : Nat)
    (one : first = 1)
    (more : others = 7)
    (returning : last = first + others) : last = 8 ∧ last - first = 7 := by
  omega

/-! Luk.11.27 Luk.11.28 |  | What extends the blessing beyond the relationship named by the woman in the crowd?
The woman speaks of bearing and nursing. The answer names those who hear and keep the word. It suffices that an individual hear and keep it. The inference requires no premise about bearing a child. -/
theorem keeper (hears keeps blessed mother : Nat → Prop)
    (reply : ∀ i, hears i → keeps i → blessed i)
    (listener : ∃ i, hears i ∧ keeps i ∧ ¬ mother i) : ¬ ∀ i, blessed i → mother i := by
  grind

/-! Luk.11.29 Luk.11.30 Luk.11.31 Luk.11.32 Jon.3.4 Jon.3.5 1Ki.10.1 1Ki.10.2 1Ki.10.3 | jonah nineveh queen-of-sheba sheba solomon | Which witnesses answer the demand for a sign, and what did each respond to?
Jonas served as a sign to Ninive and its people repented at his preaching. The queen of the south came to hear Solomon’s wisdom. Kings supplies the association with Sheba. The judgment scene can therefore cite two responses with different occasions and different speakers. -/
theorem witnesses (address : Talmud.Person → Catalog.Entry)
    (repents : Catalog.Entry → Prop)
    (origin : Talmud.Person → Catalog.Entry)
    (hears : Talmud.Person → Talmud.Person → Prop)
    (prophet : address Catalog.jonah = Catalog.nineveh)
    (change : repents Catalog.nineveh)
    (queen : origin Catalog.«queen-of-sheba» = Catalog.sheba)
    (journey : hears Catalog.«queen-of-sheba» Catalog.solomon) :
    repents (address Catalog.jonah) ∧ (∃ p, origin p = Catalog.sheba ∧ hears p Catalog.solomon) ∧ Catalog.solomon ≠ Catalog.jonah := by
  exact ⟨by rw [prophet]; exact change,⟨_,queen,journey⟩,by decide⟩

/-! Luk.11.33 Luk.11.34 Luk.11.35 Luk.11.36 |  | What does the image of an entirely illuminated body exclude?
A lamp is placed for those who enter. The comparison moves from the eye to the whole body and warns the hearer to examine the light within. One dark part suffices to disprove the condition that the whole body be filled with light. -/
theorem light (part bright : Nat → Prop) :  (∀ p, part p → bright p) ↔ ¬ ∃ p, part p ∧ ¬ bright p := by
  grind

/-! Luk.11.37 Luk.11.38 Luk.11.39 Luk.11.40 Luk.11.41 | pharisee | Why does the question about washing before dinner lead to the inside of a cup?
A Pharisee wonders at the omission before the meal. Jesus contrasts cleaning the outside of cup and platter with inward robbery. The maker of both sides sees a distinction the exterior test misses. The instruction to give alms then addresses the neglected side. -/
theorem washing (outside inside alms : Catalog.Entry → Prop)
    (charge : outside Catalog.pharisee ∧ ¬ inside Catalog.pharisee)
    (remedy : ∀ g, alms g → inside g) :
    ¬ (∀ g, outside g → inside g) ∧ ¬ alms Catalog.pharisee := by
  grind

/-! Luk.11.42 Luk.11.43 Luk.11.44 | pharisee | Would tithing the herbs alone satisfy the demand made of the Pharisees?
Mint, rue and other herbs are tithed while judgment and love of God are passed over. The instruction retains both duties. The next images of preferred seats and unmarked graves reinforce the possible gap between appearance and fulfilment. -/
theorem herbs (tithes justice love complete : Catalog.Entry → Prop)
    (charge : tithes Catalog.pharisee ∧ ¬ justice Catalog.pharisee ∧ ¬ love Catalog.pharisee)
    (rule : ∀ p, complete p ↔ tithes p ∧ justice p ∧ love p) : ¬ ∀ p, tithes p → complete p := by
  grind

/-! Luk.11.45 Luk.11.46 Luk.11.47 Luk.11.48 Luk.11.49 Luk.11.50 Luk.11.51 | abel zacharias-luke | Which two names bound the account of bloodshed after the lawyers object?
The reply contrasts loading burdens with lifting them, then killing prophets with building their monuments. The range names Abel and Zacharias. The location between altar and temple is supplied for the latter. The present key leaves his father unspecified. -/
theorem memorials (first last : Talmud.Person)
    (between : Talmud.Person → Prop)
    (range : first = Catalog.abel ∧ last = Catalog.«zacharias-luke»)
    (place : between Catalog.«zacharias-luke») : first ≠ last ∧ between last := by
  rw [range.1,range.2]
  exact ⟨by decide,place⟩

/-! Luk.11.52 Luk.11.53 Luk.11.54 | pharisee | How does removing the key of knowledge affect people besides those who take it?
The charge against the lawyers distinguishes failing to enter themselves from hindering others. The closing scene shows the scribes and Pharisees trying to catch a word for an accusation. The hindrance charge already requires someone else who was attempting to enter. -/
theorem key (traps : Catalog.Entry → Prop)
    (enters tries blocked : Nat → Prop)
    (lawyer : Nat)
    (refuses : ¬ enters lawyer)
    (others : ∃ i, i ≠ lawyer ∧ tries i ∧ blocked i)
    (close : traps Catalog.pharisee) :
    traps Catalog.pharisee ∧ ¬ enters lawyer ∧ ¬ ∀ i, tries i → ¬ blocked i := by
  grind

end Bible.LukePrayer
