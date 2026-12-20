import Bible.Catalog

namespace Bible.PrayerHeadings

def heading (k : Catalog.Entry) := if k = Catalog.shigionoth then "שגינות" else ""

/-! Hab.3.1 Psa.7.1 | shigionoth | Do Habacuc and the seventh Psalm use the identical form in their headings?
Habacuc closes the Hebrew heading with Shigionoth. The Psalm opens with Shiggaion. A shared opening of three letters leaves distinct endings. Douay’s prayer “for ignorances” gives no reason to infer an identical musical direction. -/
theorem position :
    let prayer := ["תפלה","לחבקוק","הנביא","על","שגינות"]
    let song := ["שגיון","לדוד","אשר","שר","ליהוה"]
    let first := song.headD ""
    prayer.getLast? = some (heading Catalog.shigionoth) ∧
      first.toList.take 3 = (heading Catalog.shigionoth).toList.take 3 ∧
      first.toList.drop 3 ≠ (heading Catalog.shigionoth).toList.drop 3 := by
  decide

end Bible.PrayerHeadings
