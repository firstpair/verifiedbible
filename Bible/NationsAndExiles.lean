import Bible.Catalog

namespace Bible.NationsAndExiles

/-! Neh.4.2 Neh.5.9 Neh.6.6 Neh.6.8 | gentile judah geshem | Do questions from onlookers and reports of rebellion establish the accusation?
The wall provokes mockery, and Nehemiah warns against inviting reproach. A letter cites a report among the nations and the testimony of Gossem. Nehemiah denies the charge. If his denial is accepted, this is a counterexample to inferring rebellion from circulation of the report. -/
theorem report (reported : Catalog.Entry → Talmud.Person → Prop)
    (says : Talmud.Person → Talmud.Person → Prop)
    (rebels : Talmud.Person → Prop)
    (rumour : reported Catalog.gentile Catalog.judah)
    (source : says Catalog.geshem Catalog.judah)
    (denial : ¬ rebels Catalog.judah) :
    ¬ (∀ p, reported Catalog.gentile p → says Catalog.geshem p → rebels p) := by
  exact fun inference => denial (inference _ rumour source)

/-! Jdt.4.9 Neh.5.9 | gentile israel | Does a prayer about public shame exhaust the petition in Judith?
Israel asks both for safety and for protection from the reproach of the nations. Nehemiah addresses that reproach in a warning. Even where reproach is averted, the part about the children still requires a separate answer. -/
theorem reproach (reproach : Catalog.Entry → Talmud.Person → Prop)
    (childrenSafe : Prop)
    (honour : ¬ reproach Catalog.gentile Catalog.israel) :
    (childrenSafe ∧ ¬ reproach Catalog.gentile Catalog.israel) ↔ childrenSafe := by
  simp [honour]

/-! Tob.1.11 Tob.1.12 Tob.1.13 | tobias-elder nineveh gentile | Does sharing the destination in captivity imply sharing the diet?
The elder Tobias reaches Ninive with his family and is described as avoiding defilement by the food of the nations. This supplies an exception to any inference from place of residence alone to defilement. -/
theorem meals (atCity : Talmud.Person → Catalog.Entry → Prop)
    (defiled : Talmud.Person → Catalog.Entry → Prop)
    (arrival : atCity Catalog.«tobias-elder» Catalog.nineveh)
    (conduct : ¬ defiled Catalog.«tobias-elder» Catalog.gentile) :
    ¬ ∀ p, atCity p Catalog.nineveh → defiled p Catalog.gentile := by
  exact fun rule => conduct (rule _ arrival)

/-! Tob.13.3 Tob.13.4 Tob.14.8 | israel gentile jerusalem | Is the audience of the praise also named among the future arrivals?
Tobias addresses Israel in dispersion and gives public praise a purpose. The later account anticipates nations leaving their idols and coming into Jerusalem. Following the same group key connects the two descriptions without assuming one journey by all individuals. -/
theorem audience (praise : Talmud.Person → Catalog.Entry → Prop)
    (leaves : Catalog.Entry → Prop)
    (arrives : Catalog.Entry → Catalog.Entry → Prop)
    (address : praise Catalog.israel Catalog.gentile)
    (turns : leaves Catalog.gentile)
    (future : arrives Catalog.gentile Catalog.jerusalem) :
    ∃ audience, praise Catalog.israel audience ∧ leaves audience ∧ arrives audience Catalog.jerusalem := by
  exact ⟨Catalog.gentile,address,turns,future⟩

/-! Est.13.16 Est.14.9 Est.14.10 | egypt gentile | Do the two prayers appeal to the same event?
Mordecai recalls the deliverance from Egypt. Esther describes a feared future in which the nations praise idols. A past event can support a plea about a future danger without counting as that event. -/
theorem speakers (deliverance : Catalog.Entry → Nat)
    (threat : Catalog.Entry → Nat)
    (present : Nat)
    (earlier : deliverance Catalog.egypt < present)
    (feared : present ≤ threat Catalog.gentile) :
    deliverance Catalog.egypt < threat Catalog.gentile ∧ deliverance Catalog.egypt ≠ threat Catalog.gentile := by
  omega

end Bible.NationsAndExiles
