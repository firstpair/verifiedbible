import Bible.Catalog
import Bible.LamentAgreements

namespace Bible.CityInLament

/-! Lam.1.1 Lam.1.10 | gentile jerusalem | Does the entry of the nations into the sanctuary prove that they were permitted to enter?
The city once held authority over nations. In the lament it sees them enter despite a prohibition. Keeping the instruction and the event separate rules out an inference from entry to permission. -/
theorem entry (enters allowed : Catalog.Entry → Catalog.Entry → Prop)
    (seen : enters Catalog.gentile Catalog.jerusalem)
    (command : ¬ allowed Catalog.gentile Catalog.jerusalem) :
    ¬ (∀ group, enters group Catalog.jerusalem → allowed group Catalog.jerusalem) := by
  exact fun rule => command (rule _ seen)

/-! Lam.1.16 Lam.1.17 | israel jerusalem | Can someone surround Jerusalem without coming as a comforter?
Sion stretches out her hands. The passage places enemies around Jacob and reports no one to comfort Jerusalem. The presence of people in the scene therefore gives no guarantee of comfort. -/
theorem hands (surrounds comforts : Nat → Talmud.Person → Catalog.Entry → Prop)
    (enemy : ∃ p, surrounds p Catalog.israel Catalog.jerusalem)
    (alone : ¬ ∃ p, comforts p Catalog.israel Catalog.jerusalem) :
    ∃ p, surrounds p Catalog.israel Catalog.jerusalem ∧ ¬ comforts p Catalog.israel Catalog.jerusalem := by
  obtain ⟨p,h⟩ := enemy
  exact ⟨p,h,fun c => alone ⟨p,c⟩⟩

/-! Lam.2.1 Lam.2.2 Lam.2.3 | israel jerusalem | Which conclusion in the reading about a great fall needs the depth as well as the starting height?
Use the comparison in Chagigah for the glory of Israel cast down in the lament for Sion. Let the height premise be fixed. In the imported comparison, denying the great fall then amounts to denying that the destination was deep. -/
theorem glory (depth : Talmud.Person → Catalog.Entry → Bool) :
    Talmud.ThreeOverWhomGodWeeps.greatFall true (depth Catalog.israel Catalog.jerusalem) ≠ true ↔
    depth Catalog.israel Catalog.jerusalem ≠ true := by
  exact not_congr (LamentAgreements.fall _)

/-! Lam.4.20 | josiah gentile jeremiah | Does the loss of the hoped-for protector settle the meaning of his last words?
The lament speaks of hoped-for life among the nations. In the Talmud’s reading Jeremiah listens to Josiah. Keep the hope fixed while testing the complaint. The interpretation of the king’s words still depends on what Jeremiah hears. -/
theorem lips (hope : Talmud.Person → Catalog.Entry → Prop)
    (complaint : Talmud.Person → Talmud.Person → Bool)
    (protection : hope Catalog.josiah Catalog.gentile) :
    (hope Catalog.josiah Catalog.gentile ∧ Talmud.JeremiahAndTheWolves.justifiesJudgment true (complaint Catalog.jeremiah Catalog.josiah) = true) ↔
    complaint Catalog.jeremiah Catalog.josiah = false := by
  rw [LamentAgreements.lips]
  simp [protection]

/-! Lam.4.22 Lam.5.1 | jeremiah | Does the prayer heading accompany the same verse number in every edition?
Douay appends the heading naming Jeremiah to the end of chapter four. Martini places it before the opening plea of chapter five. The other three reader texts give no such heading at these two addresses. The heading identifies the prayer in those editions and supplies no premise about authorship. -/
theorem prayer :
    let titles := [("The Prayer of Jeremias the Prophet.",Catalog.jeremiah,4,22),("ORAZIONE DI GEREMIA PROFETA.",Catalog.jeremiah,5,1)]
    (titles.map (fun x => x.2.1)).eraseDups = [Catalog.jeremiah] ∧
    (titles.map (fun x => x.2.2)) = [(4,22),(5,1)] ∧ (titles.map (fun x => x.2.2)).Nodup := by
  decide

end Bible.CityInLament
