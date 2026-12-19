import Bible.Catalog
import Bible.Apocalypse

namespace Bible.ApocalypseMystery

/-! Rev.17.1 Rev.17.2 Rev.17.3 Rev.17.15 | woman-waters | What lets the vision speak of a woman on many waters and also show her in a desert?
John is taken to a desert. The explanation makes the waters stand for peoples, nations and tongues. Interpreting them in that sense leaves the location where John is shown the woman a separate question. The three terms in the explanation do not name a fourth location. -/
theorem locations (shownIn : Talmud.Person → String)
    (signifies : Talmud.Person → List String)
    (desert : shownIn Catalog.«woman-waters» = "desert")
    (meaning : signifies Catalog.«woman-waters» = ["peoples","nations","tongues"]) :
    shownIn Catalog.«woman-waters» ∉ signifies Catalog.«woman-waters» ∧ (∀ s, s ∈ signifies Catalog.«woman-waters» ↔ s = "nations" ∨ s = "tongues" ∨ s = "peoples") := by
  rw [desert,meaning]
  exact ⟨by decide,Apocalypse.waters⟩

/-! Rev.17.2 Rev.17.3 Rev.17.4 Rev.17.5 Rev.17.6 Rev.17.7 Rev.17.18 | woman-waters babylon jesus | How do the name on the forehead and the angel's explanation connect the woman to Babylon?
The first scene gives a woman clothed in scarlet and holding a cup, with Babylon on her forehead. The blood of the witnesses of Jesus is mentioned in the next line. The explanation calls the woman the great city. With the name used as the city's title, the links converge on the same city key. -/
theorem name (title city : Talmud.Person → Catalog.Entry)
    (bloodOfWitnesses : Talmud.Person → Talmud.Person → Prop)
    (inscribed : title Catalog.«woman-waters» = Catalog.babylon)
    (martyrs : bloodOfWitnesses Catalog.«woman-waters» Catalog.jesus)
    (readAs : city Catalog.«woman-waters» = title Catalog.«woman-waters») :
    ∃ w, city w = Catalog.babylon ∧ bloodOfWitnesses w Catalog.jesus := by
  exact ⟨Catalog.«woman-waters»,readAs.trans inscribed,martyrs⟩

/-! Rev.17.7 Rev.17.8 Rev.17.11 |  | Does the assertion that the beast was and is not assign contrary predicates at one time?
The angel describes a past presence, a present absence, a coming ascent and destruction. Number these stages in the order stated. The past and present cannot occupy the same position, and the coming ascent has an intervening stage before it. -/
theorem stages (was now rises destroyed : Nat)
    (past : was < now)
    (next : now < rises)
    (last : rises < destroyed) : was ≠ now ∧ was + 2 ≤ rises ∧ now + 2 ≤ destroyed := by
  omega

/-! Rev.17.9 Rev.17.10 Rev.17.11 | woman-waters | How can the explanation count seven kings and also speak of an eighth of the seven?
The heads are explained by mountains under the woman and by kings. Five past, one present and one still to come give seven positions. An eighth position occupied by a member already in the first seven adds a position without adding a distinct member. The model makes no choice of a historical king. -/
theorem kings (mountains : Talmud.Person → Nat)
    (seats : mountains Catalog.«woman-waters» = 7)
    (x : Nat)
    (among : x < 7) :
    let order := List.range (5 + 1 + 1)
  order.length = mountains Catalog.«woman-waters» ∧ (order ++ [x]).length = 8 ∧ ¬ (order ++ [x]).Nodup := by
  have mem : x ∈ List.range 7 := List.mem_range.mpr among
  refine ⟨seats.symm,rfl,?_⟩
  intro h
  exact (List.nodup_append.mp h).2.2 x mem x (by simp) rfl

/-! Rev.17.12 Rev.17.13 Rev.17.14 | the-lamb | Does the kings' common purpose determine who wins the battle?
Ten horns represent kings who act with one design. They give their strength to the beast and fight the Lamb. The account assigns victory to the Lamb. The presence of one united coalition that loses is enough to rule out the general claim that a shared purpose guarantees victory. -/
theorem horns (united loses : Nat → Prop)
    (wins : Catalog.Entry → Prop)
    (league : Nat)
    (one : united league)
    (war : loses league ∧ wins Catalog.«the-lamb») :
    wins Catalog.«the-lamb» ∧ ¬ ∀ x, united x → ¬ loses x := by
  exact ⟨war.2,fun h => h _ one war.1⟩

/-! Rev.17.15 Rev.17.16 Rev.17.17 Rev.17.18 | woman-waters | Whose hostility can coexist with the transfer of authority to the beast?
The horns are described as hating the woman and giving their kingdom to the beast. The woman is described as the city that rules over kings. Even where both actions have the same agent, transferring authority to the beast does not imply support for the woman. -/
theorem turn (hates supports : Nat → Talmud.Person → Prop)
    (gives : Nat → Prop)
    (horns : ∃ x, gives x ∧ hates x Catalog.«woman-waters»)
    (opposes : ∀ x w, hates x w → ¬ supports x w) :
    ¬ ∀ x, gives x → supports x Catalog.«woman-waters» := by
  obtain ⟨x,g,h⟩ := horns
  exact fun rule => opposes x _ h (rule x g)

end Bible.ApocalypseMystery
