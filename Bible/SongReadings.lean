import Bible.Catalog

namespace Bible.SongReadings

/-! Sng.1.2 |  | What does the image of poured oil explain?
Read the fragrance of the name as the reason offered for the maidens’ love. Even if the explanation suffices, one cannot infer from love alone that this was the only possible reason. -/
theorem fragrance : ∃ name other love : Prop,
    (name → love) ∧ (other → love) ∧ other ∧ love ∧ ¬ name := by
  exact ⟨False,True,True,fun _ => trivial,id,trivial,trivial,id⟩

/-! Sng.1.5 |  | Can tending vineyards coexist with neglecting one’s own?
The speaker distinguishes her assigned work from her own vineyard. If she tends every assigned vineyard and leaves her own untended, her own cannot belong to the assigned set. -/
theorem assigned (Vineyard : Type) (own : Vineyard) (assigned kept : Vineyard → Prop)
    (work : ∀ v, assigned v → kept v) (neglect : ¬ kept own) : ¬ assigned own := by
  exact fun h => neglect (work own h)

/-! Sng.1.6 Sng.1.7 |  | When does the instruction to follow the flock apply?
The request for directions is intended to prevent wandering. The reply gives a conditional instruction for someone who does not know the way. With the condition granted, the directions include both following the tracks and feeding the kids. -/
theorem tracks (knows follows feeds : Prop) (answer : ¬ knows → follows ∧ feeds)
    (needsDirections : ¬ knows) : follows ∧ feeds := by
  exact answer needsDirections

/-! Sng.2.5 Sng.5.8 | jerusalem | When are the daughters to convey the message?
The speaker who first asks for help because she languishes with love later tells the daughters of Jerusalem what to report if they meet the beloved. Under that instruction a failure to deliver the message rules out a meeting only if the instruction was obeyed. -/
theorem message (meet tell : Catalog.Entry → Prop)
    (obedience : meet Catalog.jerusalem → tell Catalog.jerusalem)
    (silence : ¬ tell Catalog.jerusalem) :
    ¬ meet Catalog.jerusalem ∧ ¬ (∀ p, ¬ meet p → tell p) := by
  have missed := mt obedience silence
  exact ⟨missed,fun rule => silence (rule _ missed)⟩

/-! Sng.6.10 Sng.7.12 |  | Do the two garden visits ask the same questions?
Both visits ask about vines and pomegranates. The second explicitly asks about flowers as well. An affirmative answer to all three questions entails both answers in the shorter list. Given those two, the remaining condition is the flowers. -/
theorem vineyard (vines flowers fruit : Prop) (first : vines ∧ fruit) :
    (vines ∧ flowers ∧ fruit) ↔ flowers := by
  exact ⟨fun h => h.2.1,fun f => ⟨first.1,f,first.2⟩⟩

/-! Sng.8.7 Sng.8.11 Sng.8.12 | baal-hamon solomon | Can the vineyard’s accounts put a price on love?
The Hebrew and Russian line names Solomon and Baal-hamon. Douay translates both expressions. The later allocation is one thousand for the owner and two hundred for the keepers. Even if silver buys the fruit, the offer of all one’s wealth for love is refused. -/
theorem price (Object : Type)
    (fruit love : Object)
    (buys : Nat → Object → Prop)
    (owner : Catalog.Entry → Talmud.Person)
    (lease : owner Catalog.«baal-hamon» = Catalog.solomon)
    (due : Talmud.Person → Nat)
    (keepers wealth : Nat)
    (share : due Catalog.solomon = 1000)
    (labour : keepers = 200)
    (vine : buys 1000 fruit)
    (refused : ¬ buys wealth love) :
    due (owner Catalog.«baal-hamon») = 5 * keepers ∧ buys (due Catalog.solomon) fruit ∧ ¬ (∀ item, buys wealth item) := by
  rw [lease,share,labour]
  exact ⟨by decide,vine,fun all => refused (all love)⟩

end Bible.SongReadings
