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

/-! Sng.2.5 Sng.5.8 | jerusalem | When should the daughters deliver the message?
The reason for asking for support in the second poem becomes the message in the fifth. Distinguish the speaker’s present condition from the future meeting. The instruction alone does not imply the meeting has happened. -/
theorem message : ∃ languishes meets tells : Prop,
    languishes ∧ (meets → tells) ∧ ¬ meets ∧ ¬ tells := by
  exact ⟨True,False,False,trivial,id,id,id⟩

/-! Sng.6.10 Sng.7.12 |  | Do the two garden visits ask the same questions?
Both visits ask about vines and pomegranates. The second explicitly asks about flowers as well. An affirmative answer to all three questions entails both answers in the shorter list. Given those two, the remaining condition is the flowers. -/
theorem vineyard (vines flowers fruit : Prop) (first : vines ∧ fruit) :
    (vines ∧ flowers ∧ fruit) ↔ flowers := by
  exact ⟨fun h => h.2.1,fun f => ⟨first.1,f,first.2⟩⟩

/-! Sng.8.7 Sng.8.11 Sng.8.12 | solomon | Does a price for vineyard fruit imply a price for love?
Keep the two objects distinct. The vineyard has a stated return in silver. The earlier saying rejects the offer of an entire household’s wealth for love. If that offer fails, it cannot be true that every object can be obtained for that sum. -/
theorem price (Object : Type) (fruit love : Object) (buys : Nat → Object → Prop)
    (wealth : Nat) (vine : buys 1000 fruit) (refused : ¬ buys wealth love) :
    (∃ n, buys n fruit) ∧ ¬ (∀ item, buys wealth item) := by
  exact ⟨⟨1000,vine⟩,fun all => refused (all love)⟩

end Bible.SongReadings
