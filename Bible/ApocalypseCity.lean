import Bible.Catalog
import Bible.Apocalypse

namespace Bible.ApocalypseCity

/-! Rev.21.1 Rev.21.2 Rev.21.3 Rev.22.1 Rev.22.2 | john-patmos jerusalem | Does the end of the sea prevent John from seeing a river in the new Jerusalem?
John names the city and describes its descent. The later account places the river by the street. Applying the earlier distinction between river and sea to this same city rules out a general requirement that every city with a river still have a sea. -/
theorem city (saw : Talmud.Person → Catalog.Entry → Prop)
    (sea : Prop)
    (river : Catalog.Entry → Prop)
    (vision : saw Catalog.«john-patmos» Catalog.jerusalem)
    (gone : ¬ sea)
    (flows : river Catalog.jerusalem) : ¬ ∀ c, saw Catalog.«john-patmos» c → river c → sea := by
  exact fun rule => Apocalypse.newCity _ _ gone flows (rule _ vision)

/-! Rev.21.3 Rev.21.4 Rev.21.5 |  | Which consequences of the passing of the former things accompany the promise of dwelling together?
The description includes the wiping away of all tears and the absence of death, mourning, crying and sorrow. If even one person in the company retained one of the listed griefs, the universal account would fail. The command to write follows this assurance. -/
theorem tears (among mourns cries grieves : Nat → Prop)
    (promise : ∀ p, among p → ¬ mourns p ∧ ¬ cries p ∧ ¬ grieves p) :
    ¬ ∃ p, among p ∧ (mourns p ∨ cries p ∨ grieves p) := by
  rintro ⟨p,m,bad⟩
  have h := promise _ m
  grind

/-! Rev.21.6 Rev.21.7 Rev.21.8 Rev.22.17 |  | Is the requirement of victory attached to the gift of water in the same way as to the inheritance?
The thirsty are offered water without price and a corresponding invitation is made to the willing. The overcomer receives the promise of inheritance. The invitation follows for someone thirsty even when no premise about victory is available. The separate warning about the second death is left intact. -/
theorem invitation (thirst wants invited wins inherits : Prop)
    (call : thirst → invited)
    (offer : wants → invited)
    (promise : wins → inherits) :
    (thirst → invited) ∧ ((thirst ∨ wants) ∧ wins → invited ∧ inherits) := by
  exact ⟨call,Apocalypse.waterOfLife _ _ _ _ _ call offer promise⟩

/-! Rev.21.2 Rev.21.9 Rev.21.10 Rev.21.11 | bride-city jerusalem | What does the angel actually show after promising a view of the bride?
The first description compares the prepared city to a bride. Later the promise concerns the bride of the Lamb and the view from the mountain is of Jerusalem. With the same object shown and promised, the bridal description refers to the city. The city and the angel remain different roles. -/
theorem bride (promised : Talmud.Person → Nat)
    (place : Catalog.Entry → Nat)
    (shown : Nat)
    (offer : promised Catalog.«bride-city» = shown)
    (view : shown = place Catalog.jerusalem) :
    promised Catalog.«bride-city» = place Catalog.jerusalem := by
  exact offer.trans view

/-! Rev.21.12 Rev.21.13 Rev.21.14 Rev.21.21 | israel the-lamb | How many inscriptions and pearls belong to the gates, and how many inscriptions belong to the foundations?
Three gates on each of four sides give twelve with a pearl apiece and names of the tribes of Israel. The foundations bear another twelve names, those of the apostles of the Lamb. Counting names by position gives twenty-four inscriptions but only twelve gate pearls. -/
theorem gates (east north south west pearls foundations : Nat)
    (tribalNames : Talmud.Person → Nat)
    (apostolicNames : Catalog.Entry → Nat)
    (e : east = 3)
    (n : north = 3)
    (s : south = 3)
    (w : west = 3)
    (gems : pearls = east + north + south + west)
    (names : tribalNames Catalog.israel = pearls)
    (base : foundations = 12)
    (apostles : apostolicNames Catalog.«the-lamb» = foundations) :
    pearls = 12 ∧ tribalNames Catalog.israel + apostolicNames Catalog.«the-lamb» = 24 := by
  have h := Apocalypse.gates _ _ _ _ e n s w
  omega

/-! Rev.21.15 Rev.21.16 Rev.21.17 Rev.21.18 |  | How do the city's equal dimensions relate to the separate measurement of the wall?
If the 12,000 furlongs are taken as a side length, the equal breadth and height share the measure. A square circuit is four times the side. The wall measurement is printed in cubits and is kept as a separate coordinate in the result. No conversion is assumed. -/
theorem measure (length breadth height wall : Nat)
    (reading : length = 12000)
    (equalSides : length = breadth ∧ length = height)
    (cubits : wall = 144) : (2 * length + 2 * breadth, height, wall) = (48000,12000,144) := by
  obtain ⟨b,h⟩ := equalSides
  rw [← b,← h,reading,cubits]

/-! Rev.21.18 Rev.21.19 Rev.21.20 Rev.21.21 |  | Can the two verses of stones be read as one ordered list of twelve different foundations?
Four stones precede the verse division. Eight follow it. The combined list has twelve different terms, with the emerald fourth, sardonyx fifth and amethyst last. The pearls in the next verse belong to the gates. -/
theorem stones :
    let stones := ["jasper","sapphire","chalcedony","emerald"] ++ ["sardonyx","sardius","chrysolite","beryl","topaz","chrysoprasus","jacinth","amethyst"]
  stones.length = 12 ∧ stones.Nodup ∧ stones[3]? = some "emerald" ∧ stones[4]? = some "sardonyx" ∧ stones.getLast? = some "amethyst" ∧ "pearl" ∉ stones := by
  decide

/-! Rev.21.22 Rev.21.23 Rev.21.24 Rev.22.5 | the-lamb jerusalem | Must the absence of a need for sun or moon make the city dark?
The city needs neither sun nor moon as its source of light. The Lamb is called its lamp and nations walk in its light. That combination excludes the claim that a city with light to walk by must depend on one of those two sources. The absence of a temple building likewise accompanies an explicit account of divine presence. -/
theorem light (lamp : Catalog.Entry → Catalog.Entry → Prop)
    (walkBy sun moon : Catalog.Entry → Prop)
    (source : lamp Catalog.«the-lamb» Catalog.jerusalem)
    (walk : walkBy Catalog.jerusalem)
    (free : ¬ sun Catalog.jerusalem ∧ ¬ moon Catalog.jerusalem) :
    lamp Catalog.«the-lamb» Catalog.jerusalem ∧ ¬ ∀ c, walkBy c → sun c ∨ moon c := by
  refine ⟨source,fun rule => ?_⟩
  have h := rule _ walk
  grind

/-! Rev.21.24 Rev.21.25 Rev.21.26 Rev.21.27 | the-lamb | Do gates that are never shut give every person a right to enter?
With no night and the gates open by day, access is unobstructed by time. The final line still requires an entry in the Lamb's book of life and excludes defilement. If someone is absent from the book, open gates at a given time do not imply entry for that person. -/
theorem entry (day gate : Nat → Prop)
    (listed : Nat → Catalog.Entry → Prop)
    (enters : Nat → Nat → Prop)
    (always : ∀ t, day t)
    (hours : ∀ t, day t → gate t)
    (limit : ∀ p t, enters p t → listed p Catalog.«the-lamb») :
    ∀ p, ¬ listed p Catalog.«the-lamb» → ∀ t, gate t ∧ ¬ enters p t := by
  exact fun p missing t => ⟨hours _ (always t),fun h => missing (limit _ _ h)⟩

end Bible.ApocalypseCity
