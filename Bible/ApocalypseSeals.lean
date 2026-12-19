import Bible.Catalog

namespace Bible.ApocalypseSeals

/-! Rev.6.1 Rev.6.2 Rev.6.3 Rev.6.4 Rev.6.5 Rev.6.6 Rev.6.7 Rev.6.8 | death sheol | Where do the four riders occur in the seven openings?
The first four openings pair an invitation with a horse. The bow, sword and scales identify the first three descriptions. Only the fourth rider is named Death. The test keeps the companion out of the rider list and leaves three seals after the horses. -/
theorem riders :
    let horses : List (String × Option Catalog.Entry) := [("white",none),("red",none),("black",none),("pale",some Catalog.death)]
  horses[3]? = some ("pale",some Catalog.death) ∧ horses.filterMap Prod.snd = [Catalog.death] ∧ Catalog.sheol ∉ horses.filterMap Prod.snd ∧ 7 - horses.length = 3 := by
  decide

/-! Rev.6.2 Rev.6.3 Rev.6.4 Rev.6.5 Rev.6.6 |  | What is the difference in quantity between the two purchases at the price named by the voice?
On the English measures a penny buys two pounds of wheat or three times that weight of barley. For any positive number of pennies entirely spent on one grain or entirely on the other, the second purchase exceeds the first by four pounds per penny. The line names no purchase price for the oil or wine. -/
theorem price (pennies wheat barley : Nat)
    (spent : pennies > 0)
    (w : wheat = 2 * pennies)
    (b : barley = 3 * 2 * pennies) :
    barley = 3 * wheat ∧ wheat < barley ∧ barley - wheat = 4 * pennies := by
  omega

/-! Rev.6.7 Rev.6.8 Rev.20.13 Rev.20.14 | death sheol | Does the companion named in the fourth opening later share the rider's destination?
Death is the rider and Hades follows. At the end both give up their dead and are cast into the pool. The earlier relation has an order, although the later list contains both entries on equal terms. -/
theorem companion :
    let order := [Catalog.death,Catalog.sheol]
  let castIn := [Catalog.death,Catalog.sheol]
  order.head? = some Catalog.death ∧ order.getLast? = some Catalog.sheol ∧ (order.filter (fun x => castIn.contains x)).length = 2 ∧ castIn.Nodup := by
  decide

/-! Rev.6.9 Rev.6.10 Rev.6.11 |  | Does receiving a robe end the waiting under the altar?
Every member receives a robe. They are told to wait a little longer for others to complete the number. With even one such person, having received a robe cannot be used as a test for the end of waiting. -/
theorem waiting (underAltar clothed waits : Nat → Prop)
    (present : ∃ x, underAltar x)
    (gifts : ∀ x, underAltar x → clothed x)
    (rest : ∀ x, underAltar x → waits x) : ¬ ∀ x, clothed x → ¬ waits x := by
  obtain ⟨x,h⟩ := present
  exact fun rule => rule x (gifts x h) (rest x h)

/-! Rev.6.12 Rev.6.13 Rev.6.14 Rev.16.20 |  | What extra condition distinguishes an island moved at the sixth seal from an island no longer found?
The wind and the folding of heaven precede a report that islands move. The later vision reports that every island fled. Model a location by an optional number. When the earlier and later sites are both specified, different sites are exactly what is needed for displacement, while disappearance still fails. -/
theorem island (old site : Nat) : ((some old ≠ some site) ∧ some site ≠ none) ↔ old ≠ site := by
  simp

/-! Rev.6.15 Rev.6.16 Rev.6.17 | the-lamb | How widely does the request to be hidden from the Lamb extend?
The list includes the powerful as well as every servant and free person. Under the two stated statuses, a request shared by every member of either group applies to each person in their union. Seeking concealment does not report that concealment succeeded. -/
theorem shelter (bond free : Nat → Prop)
    (appeals : Nat → Catalog.Entry → Prop)
    (one : ∀ x, bond x → appeals x Catalog.«the-lamb»)
    (other : ∀ x, free x → appeals x Catalog.«the-lamb») :
    ∀ x, ¬ appeals x Catalog.«the-lamb» → ¬ bond x ∧ ¬ free x := by
  exact fun x h => ⟨fun b => h (one x b),fun f => h (other x f)⟩

/-! Rev.6.1 Rev.6.2 Rev.6.3 Rev.6.4 Rev.6.5 Rev.6.6 Rev.6.7 Rev.6.8 Rev.6.9 Rev.6.10 Rev.6.11 Rev.6.12 Rev.6.13 Rev.6.14 Rev.6.15 Rev.6.16 Rev.6.17 Rev.8.1 Rev.8.2 |  | Where does the interval of silence fall relative to the six previous openings and the arrival of the trumpets?
The sequence reaches a sixth opening before the vision of the sealed multitude. The seventh is followed by silence and then the presentation of seven trumpets. In a numbering of the narrative events there must be room between the sixth opening and the trumpets for both of those steps. -/
theorem interval (sixth seventh silence trumpets : Nat)
    (next : sixth < seventh)
    (still : seventh < silence)
    (after : silence < trumpets) : 3 ≤ trumpets - sixth := by
  omega

end Bible.ApocalypseSeals
