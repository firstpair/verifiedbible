import Bible.Catalog

namespace Bible.Variants.Writings
open Catalog

-- ru.1Ch.2.50 | This division makes Hur the son of Caleb and the firstborn of Ephrathah.
theorem hurParents (father firstborn : Talmud.Person → Talmud.Person)
    (son : father hur = «caleb-h3612h»)
    (mother : firstborn ephrathah = hur) :
    father (firstborn ephrathah) = «caleb-h3612h» ∧
      father (firstborn ephrathah) ≠ firstborn ephrathah := by
  rw [mother,son]
  exact ⟨rfl,by decide⟩

-- ru.Sir.24.15 | The palm at Engedi and the roses at Jericho illustrate Wisdom’s growth in different places.
theorem plants (Plant : Type) (palm rose : Plant) (place : Plant → Catalog.Entry)
    (first : place palm = engedi)
    (second : place rose = jericho) :
    palm ≠ rose ∧ place palm ≠ place rose := by
  have sites : place palm ≠ place rose := by rw [first,second]; decide
  exact ⟨fun same => sites (congrArg place same),sites⟩

-- it.Bar.6.1 | Jeremiah sends the letter to the captives. The king orders their removal to Babylon.
theorem letter (Letter : Type) (message : Letter) (sender : Letter → Talmud.Person)
    (destination : Letter → Catalog.Entry) (king : Catalog.Entry → Talmud.Person)
    (sent : sender message = jeremiah)
    (exile : destination message = babylon)
    (ruler : king babylon = nebuchadnezzar) :
    sender message ≠ king (destination message) := by
  rw [sent,exile,ruler]
  decide

end Bible.Variants.Writings
