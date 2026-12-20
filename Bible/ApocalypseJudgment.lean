import Bible.Catalog
import Bible.Apocalypse

namespace Bible.ApocalypseJudgment

/-! Rev.20.1 Rev.20.2 Rev.20.3 Rev.20.7 | satan | When does the account allow the deceiver to leave the pit?
The angel has the key and the chain. The dragon, identified as Satan, is bound for a thousand years. The text then calls the period of release short. A release after the stated period cannot be put in its first 999 years, whichever starting point is chosen. -/
theorem prison (bind release : Catalog.Entry → Nat)
    (term : bind Catalog.satan + 1000 ≤ release Catalog.satan) :
    ∀ t, t ≤ bind Catalog.satan + 999 → t < release Catalog.satan := by
  omega

/-! Rev.20.4 Rev.20.5 Rev.20.6 | jesus | Which two consequences are joined for those sharing the first resurrection?
Those who take part are described as priests who reign with Christ, and the second death is said to have no power over them. The duration of the reign is a thousand years. If the second death has power over someone, that person cannot belong to this group under the stated promise. -/
theorem first (share priest second : Nat → Prop)
    (reign : Nat → Talmud.Person → Nat)
    (promise : ∀ p, share p → ¬ second p ∧ priest p ∧ reign p Catalog.jesus = 1000) :
    (∀ p, share p → priest p ∧ reign p Catalog.jesus = 1000) ∧ (∀ p, second p → ¬ share p) := by
  exact ⟨fun p h => (promise p h).2,fun p d h => (promise p h).1 d⟩

/-! Rev.20.7 Ezk.38.2 Gen.10.2 | gog magog magog-h4031g japheth | Which Magog is paired with Gog in the index of the gathering?
Genesis names a son of Japheth. Ezekiel names the land of Magog in the address to Gog. Revelation uses the pair of names in the gathering of the nations. The land and the son have the same identifier text across the two catalogs. Keep the person and place tags when comparing the pair, so that the gathering cannot be used to identify the genealogical person by spelling alone. -/
theorem gog :
    let pair : List (Sum Talmud.Person Catalog.Entry) := [.inl Catalog.gog, .inr Catalog.magog]
    pair.Nodup ∧ Catalog.magog.kind = Catalog.Kind.place ∧
    Catalog.«magog-h4031g».slug = Catalog.magog.slug ∧
    .inl Catalog.«magog-h4031g» ∉ pair ∧ Catalog.gog ≠ Catalog.«magog-h4031g» := by
  decide

/-! Rev.20.7 Rev.20.8 Rev.20.9 | gog magog | Does the image of sand promise victory to the gathered nations?
The comparison signals a great multitude. The company associated with Gog and Magog surrounds the camp, then fire consumes it. Apply the earlier result for crowds to the indexed pair. Neither size nor encirclement secures victory. -/
theorem camp (many surround win : (Talmud.Person × Catalog.Entry) → Prop)
    (number : many (Catalog.gog,Catalog.magog))
    (siege : surround (Catalog.gog,Catalog.magog))
    (fire : ¬ win (Catalog.gog,Catalog.magog)) : ¬ ∀ c, many c ∧ surround c → win c := by
  exact Apocalypse.sand many surround win (Catalog.gog,Catalog.magog) number siege fire

/-! Rev.20.9 Rev.20.10 Rev.19.20 | false-prophet-rev satan | Which earlier captive shares the destination of the deceiver?
The beginning of the sentence places the devil in the pool with the beast and the following line names the false prophet. An earlier report already placed the false prophet in the pool. A common place links the two figures without making their arrivals simultaneous. -/
theorem pool (arrival : Talmud.Person → Nat)
    (cast : Catalog.Entry → Nat)
    (location : Nat → String)
    (first : location (arrival Catalog.«false-prophet-rev») = "pool")
    (last : location (cast Catalog.satan) = "pool")
    (order : arrival Catalog.«false-prophet-rev» < cast Catalog.satan) :
    location (arrival Catalog.«false-prophet-rev») = location (cast Catalog.satan) ∧ arrival Catalog.«false-prophet-rev» ≠ cast Catalog.satan := by
  exact ⟨first.trans last.symm,Nat.ne_of_lt order⟩

/-! Rev.20.11 Rev.20.12 Rev.20.13 | death sheol | How does the judgment include the people returned by the sea?
After the flight of heaven and earth, the dead stand before the throne. The sea gives up its dead and two more sources are named. The rule applying judgment according to works to each of these sources leaves no exception for a person from the sea. -/
theorem books (sea judged : Nat → Prop)
    (returned : Catalog.Entry → Nat → Prop)
    (rule : ∀ p, sea p ∨ returned Catalog.death p ∨ returned Catalog.sheol p → judged p) :
    ¬ ∃ p, sea p ∧ ¬ judged p := by
  exact Apocalypse.dead sea (returned Catalog.death) (returned Catalog.sheol) judged rule

/-! Rev.20.12 Rev.20.13 Rev.20.14 Rev.20.15 |  | Does appearing in the works record entail being found in the book of life?
One set of books is used for judgment according to works. Another is called the book of life. The rule about absence from the latter implies that someone spared the pool must be found there. It does not follow from a record of works alone. -/
theorem record (listed cast : Prop)
    (rule : ¬ listed → cast) : (¬ cast → listed) ∧ ¬ (∀ w l c : Prop, (¬ l → c) → w → l) := by
  constructor
  · grind
  · exact fun h => h True False True (fun _ => trivial) trivial

end Bible.ApocalypseJudgment
