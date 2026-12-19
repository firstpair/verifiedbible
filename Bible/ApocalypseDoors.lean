import Bible.Catalog

namespace Bible.ApocalypseDoors

/-! Rev.3.1 Rev.3.2 Rev.3.4 | sardis | Can the verdict on Sardis be applied to every individual there?
The city has a reputation for life and receives a contrary judgment. A few people are described as having undefiled garments. The existence of even one such person is enough to exclude a universal charge against all the people there. -/
theorem sardis (reputation alive : Catalog.Entry → Prop)
    (member : Nat → Catalog.Entry → Prop)
    (stained : Nat → Prop)
    (name : reputation Catalog.sardis)
    (verdict : ¬ alive Catalog.sardis)
    (few : ∃ x, member x Catalog.sardis ∧ ¬ stained x) :
    (¬ ∀ c, reputation c → alive c) ∧ ¬ ∀ x, member x Catalog.sardis → stained x := by
  refine ⟨fun h => verdict (h _ name),?_⟩
  obtain ⟨x,atS,clear⟩ := few
  exact fun h => clear (h x atS)

/-! Rev.3.2 Rev.3.3 |  | Does the warning about an unknown hour promise a schedule to the watchful?
Going without watch is sufficient for surprise and ignorance of the hour. Knowing the hour would therefore exclude the failure to watch. A watchful person can still be ignorant of the hour while satisfying this conditional. -/
theorem hour (watches surprise knows : Prop)
    (warning : ¬ watches → surprise ∧ ¬ knows) :
    (knows → watches) ∧ ¬ (∀ w s k : Prop, (¬ w → s ∧ ¬ k) → w → k) := by
  constructor
  · grind
  · exact fun rule => rule True False False (fun h => (h trivial).elim) trivial

/-! Rev.3.4 Rev.3.5 Rev.3.6 Rev.20.12 Rev.20.15 |  | Which consequence of victory in Sardis bears on the later judgment by the book?
The name of a victor is to remain in the book of life. If the record persists to the judgment, the condition of being absent from that book cannot be used against this person. The argument only tests that condition. -/
theorem names (wins retained found : Nat → Prop)
    (promise : ∀ p, wins p → retained p)
    (persists : ∀ p, retained p → found p) : ¬ ∃ p, wins p ∧ ¬ found p := by
  rintro ⟨p,h,missing⟩
  exact missing (persists p (promise p h))

/-! Rev.3.7 Rev.3.8 | david philadelphia | What can another person do to the door opened before Philadelphia?
The holder of the key of David opens a door for Philadelphia which no one can shut. With the rule indexed by that key and that city the obstruction fails for any proposed person. -/
theorem key (opensWith : Talmud.Person → Catalog.Entry → Prop)
    (canShut : Nat → Catalog.Entry → Prop)
    (key : ∀ c, opensWith Catalog.david c → ∀ p, ¬ canShut p c)
    (gift : opensWith Catalog.david Catalog.philadelphia) :
    ¬ ∃ p, canShut p Catalog.philadelphia := by
  exact fun ⟨p,h⟩ => key _ gift p h

/-! Rev.3.8 Rev.3.9 Rev.3.10 Rev.3.11 | philadelphia | Does little strength exclude keeping the word of patience?
The address combines little strength, keeping the word, and the promise of keeping the church from trial. Taken together these supply a counterexample to an inference of failure from little strength. The command to hold fast still looks forward. -/
theorem patience (little kept sheltered : Catalog.Entry → Prop)
    (weak : little Catalog.philadelphia)
    (patient : kept Catalog.philadelphia)
    (promise : ∀ c, kept c → sheltered c) :
    (∃ c, little c ∧ kept c ∧ sheltered c) ∧ ¬ ∀ c, little c → ¬ kept c := by
  exact ⟨⟨Catalog.philadelphia,weak,patient,promise _ patient⟩,fun h => h _ weak patient⟩

/-! Rev.3.12 Rev.3.13 Rev.21.2 | jerusalem | Which one of the promised inscriptions is a city name?
The promise mentions the name of God, the name of the city and a new name. Jerusalem occupies the middle position. The city that descends later can be linked without classifying either of the other two names as a place. -/
theorem inscription :
    let cityNames : List (Option Catalog.Entry) := [none,some Catalog.jerusalem,none]
  cityNames.length = 3 ∧ cityNames[1]? = some (some Catalog.jerusalem) ∧ cityNames.filterMap id = [Catalog.jerusalem] := by
  decide

/-! Rev.3.14 Rev.3.15 Rev.3.16 | amen laodicea | Is the lukewarm condition in Laodicea the same as being both hot and cold?
The speaker called the Amen calls the church neither cold nor hot. Those two denials together rule out the disjunction as well as the conjunction. The name belongs to the speaker addressing this city. -/
theorem temperature (addresses : Catalog.Entry → Catalog.Entry → Prop)
    (cold hot warm : Catalog.Entry → Prop)
    (voice : addresses Catalog.amen Catalog.laodicea)
    (report : warm Catalog.laodicea ∧ ¬ cold Catalog.laodicea ∧ ¬ hot Catalog.laodicea) :
    ∃ c, addresses Catalog.amen c ∧ warm c ∧ ¬ (cold c ∨ hot c) := by
  refine ⟨Catalog.laodicea,voice,report.1,?_⟩
  grind

/-! Rev.3.17 Rev.3.18 |  | How do the three remedies answer the three particular lacks named in the counsel?
The counsel offers tested gold to answer poverty, garments against nakedness, and eyesalve for blindness. The order in the counsel puts clothing before the remedy for sight. Each need occurs once in the resulting list. -/
theorem remedies :
    let offers := [("poverty","gold"),("nakedness","white garments"),("blindness","eyesalve")]
  (offers.map Prod.fst).Nodup ∧ offers.lookup "blindness" = some "eyesalve" ∧ offers.lookup "nakedness" = some "white garments" ∧ (offers.map Prod.snd).length = 3 := by
  decide

/-! Rev.3.19 Rev.3.20 |  | Does rebuke preclude love, and what completes the response to the knock?
The sequence places rebuke within the account of love. Hearing alone leaves the door condition outstanding. If the hearer opens, the visitor enters and they share a meal. An object of love who hears and opens may therefore both receive rebuke and dine with the visitor. -/
theorem knock (loved reproved hears opens enters shares : Prop)
    (correction : loved → reproved)
    (visit : hears ∧ opens → enters ∧ shares) :
    loved → hears → opens → reproved ∧ enters ∧ shares := by
  grind

/-! Rev.3.20 Rev.3.21 Rev.3.22 |  | What follows for someone who both opens in response to the voice and overcomes?
The promise of supper and the promise of sitting with the speaker have different conditions. They may be applied to the same person when both sets of conditions hold. Nothing in this deduction identifies the opening of the door with victory. -/
theorem throne (hears opens wins meal seat : Nat → Prop)
    (visit : ∀ p, hears p ∧ opens p → meal p)
    (promise : ∀ p, wins p → seat p) : ∀ p, hears p ∧ opens p ∧ wins p → meal p ∧ seat p := by
  exact fun p h => ⟨visit p ⟨h.1,h.2.1⟩,promise p h.2.2⟩

end Bible.ApocalypseDoors
