import Bible.Catalog
import Bible.Patmos

namespace Bible.ApocalypseTrumpets

/-! Rev.8.1 Rev.8.2 Rev.8.3 Rev.8.4 Rev.8.5 Rev.8.6 |  | Where does the action with the censer fall in the sequence of the trumpets?
After the silence the seven angels receive trumpets. Another angel offers incense and casts fire from the censer before the seven prepare to sound. Strict ordering of these narrative steps places the ascent of the smoke between receiving the instruments and getting ready to use them. The approximate half-hour need not date any later event. -/
theorem preparation (silence given incense smoke fire ready : Nat)
    (order : silence < given ∧ given < incense ∧ incense < smoke ∧ smoke < fire ∧ fire < ready) :
    given < smoke ∧ smoke < ready ∧ silence + 5 ≤ ready := by
  omega

/-! Rev.8.7 |  | Does the first trumpet assign the same fraction to every kind of vegetation?
After the hail and fire, a third of the trees burn and all the green grass burns. For a positive amount of grass an exact third cannot equal the amount burned. The calculation keeps the number of trees separate from the amount of grass. -/
theorem hail (trees grass burntTrees burntGrass : Nat)
    (third : trees = 3 * burntTrees)
    (allGrass : burntGrass = grass)
    (present : 0 < grass) : trees = 3 * burntTrees ∧ grass < 3 * burntGrass := by
  omega

/-! Rev.8.8 Rev.8.9 |  | What fraction of a fleet remains if one third of the ships is destroyed?
Suppose each ship is counted once among the lost or among the remaining vessels. From the two counts it follows that two ships remain for each one lost. Conversely that ratio and the partition imply the exact third reported in the passage. This concerns the vessels themselves, with no count of people aboard. -/
theorem fleet (ships lost remaining : Nat)
    (account : ships = lost + remaining) : ships = 3 * lost ↔ remaining = 2 * lost := by
  omega

/-! Rev.8.8 Rev.8.9 |  | Do equal fractions of the ships and the sea creatures imply equal numbers lost?
The second trumpet uses an exact third in each group. Equal numbers lost would force the original numbers to agree. A fleet and a population of living creatures of different sizes therefore sustain different numerical losses under these proportions. -/
theorem unequal (ships living wrecks dead : Nat)
    (fleet : ships = 3 * wrecks)
    (sea : living = 3 * dead) : wrecks = dead ↔ ships = living := by
  omega

/-! Rev.8.9 Rev.8.10 Rev.8.11 | wormwood | Is the bitterness of the waters a direct statement about how many drinkers die?
The name Wormwood belongs to the star falling on rivers and fountains. The third measures water. For a positive total there is both an affected amount and an amount outside that share. Nothing in the calculation assigns a third to people, who could draw from the same source in very different numbers. -/
theorem springs (atStar : Catalog.Entry → Nat)
    (total : Nat)
    (positive : 0 < total)
    (third : 3 * atStar Catalog.wormwood = total) :
    0 < atStar Catalog.wormwood ∧ 0 < total - atStar Catalog.wormwood := by
  have h := Patmos.bitter total (atStar Catalog.wormwood) positive third
  omega

/-! Rev.8.12 |  | When day and night each lose a third of their light, what fraction of the complete interval is darkened?
Count duration in a common unit. The rule for thirds used for the sea and rivers applies equally to a day interval and a night interval. It needs no assumption of equal length. The unstruck part of the cycle has twice the duration of the struck part. -/
theorem daylight (day night darkDay darkNight : Nat)
    (d : day = 3 * darkDay)
    (n : night = 3 * darkNight) :
    day + night - (darkDay + darkNight) = 2 * (darkDay + darkNight) := by
  have h := Patmos.thirds day night darkDay darkNight d n
  omega

/-! Rev.8.13 Rev.9.1 Rev.9.12 Rev.11.14 Rev.11.15 |  | How do the three cries of woe correspond to the remaining trumpet positions?
After four trumpets, three positions remain. The first woe passes following the fifth trumpet. After the second passes, a final one remains. Taking the suffixes of the sequence determines the remaining positions without turning the eagle into an eighth trumpeter. -/
theorem woes :
    let order := (List.range 7).map Nat.succ
  order.drop 4 = [5,6,7] ∧ order.drop 5 = [6,7] ∧ order.drop 6 = [7] ∧ order.drop 7 = [] := by
  decide

end Bible.ApocalypseTrumpets
