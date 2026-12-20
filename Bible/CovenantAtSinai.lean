import Bible.Catalog
import VerifiedTalmud.MosesReportedTheWordsTwice
import VerifiedTalmud.HebrewSlaveTermAndDeduction
import VerifiedTalmud.BezalelJoinedTheLetters

namespace Bible.CovenantAtSinai

open Talmud

/-! Exo.19.8 Exo.19.9 Exo.19.10 | moses | Do the two mentions of Moses’ report require two different replies?
Take one occurrence of each reporting verb. The imported count is two. If the content of both reports agrees, removing repeated content still leaves a single reply even with two verbs. -/
theorem reports (says : Talmud.Person → Nat → String)
    (same : says Catalog.moses 1 = says Catalog.moses 2)
    (n : Nat) :
    MosesReportedTheWordsTwice.reports 1 1 = n ∧ [says Catalog.moses 1,says Catalog.moses 2].eraseDups.length = 1 ↔ n = 2 := by
  rw [(MosesReportedTheWordsTwice.textualCase 1 1).2 rfl rfl,same]
  simp [List.eraseDups_cons,eq_comm]

/-! Exo.19.10 Exo.19.11 Exo.19.16 Exo.19.17 Exo.19.18 Exo.19.19 | moses | Which comes first, the trumpet or the answer to Moses?
The sound grows as the people approach. If Moses speaks after the onset and the answer follows him, the answer cannot be simultaneous with the onset. -/
theorem voice (trumpet : Nat)
    (spoke answer : Talmud.Person → Nat)
    (onset : trumpet < spoke Catalog.moses)
    (reply : spoke Catalog.moses < answer Catalog.moses) :
    answer Catalog.moses - trumpet ≥ 2 ∧ answer Catalog.moses ≠ trumpet := by
  omega

/-! Exo.21.2 Exo.21.8 Lev.25.39 Lev.25.40 Lev.25.41 | hebrews | Does release after six years exclude an earlier release at the jubilee?
For a Hebrew servant compare three cases from Kiddushin. Without a jubilee, five years leave time to serve and six suffice. At the jubilee even the two-year example is released. The two early examples differ in the presence of that event. -/
theorem term (term : Catalog.Entry → Nat)
    (six : term Catalog.hebrews = 6)
    (answer : Bool) :
    HebrewSlaveTermAndDeduction.freed (term Catalog.hebrews) false = true ∧
    HebrewSlaveTermAndDeduction.freed 5 false = false ∧ HebrewSlaveTermAndDeduction.freed 2 true = answer ↔ answer = true := by
  obtain ⟨a,b,c⟩ := HebrewSlaveTermAndDeduction.textualCase.2
  rw [six,a,b,c]
  simp [eq_comm]

/-! Exo.28.40 Exo.28.41 Exo.28.42 Exo.28.43 Exo.30.18 Exo.30.19 Exo.30.20 Exo.30.21 | holy-place aaron | Does washing remove the clothing requirement for a priest?
The two instructions cover entry into the tent and approach to the altar. For Aaron at the sanctuary, both duties apply on either occasion. Washing therefore cannot license an approach without the prescribed clothing. -/
theorem twoDuties (enter near dressed wash : Talmud.Person → Catalog.Entry → Prop)
    (clothes : ∀ x, enter x Catalog.«holy-place» ∨ near x Catalog.«holy-place» → dressed x Catalog.«holy-place»)
    (water : ∀ x, enter x Catalog.«holy-place» ∨ near x Catalog.«holy-place» → wash x Catalog.«holy-place») :
    near Catalog.aaron Catalog.«holy-place» → wash Catalog.aaron Catalog.«holy-place» ∧ dressed Catalog.aaron Catalog.«holy-place» := by
  exact fun h => ⟨water _ (.inr h),clothes _ (.inr h)⟩

/-! Exo.30.7 Exo.30.8 Exo.30.9 Exo.30.10 | aaron | How does the frequency of the incense differ from that of atonement on the horns?
For a complete year with more than one day, count the two daily incense services and the annual atonement separately. The annual rite cannot be a third daily service. -/
theorem annual (incense blood : Talmud.Person → Nat)
    (days : Nat)
    (year : 1 < days)
    (twice : incense Catalog.aaron = 2 * days)
    (once : blood Catalog.aaron = 1) :
    incense Catalog.aaron + blood Catalog.aaron < 3 * days ∧ blood Catalog.aaron < incense Catalog.aaron := by
  omega

/-! Exo.30.30 Exo.30.31 Exo.30.32 Exo.30.33 Exo.30.34 Exo.30.35 | israel moses | What follows from equal weights in the incense recipe?
Israel is told to keep the anointing oil holy. A new instruction to Moses lists four ingredients of incense in equal weights. Apply the equality within that second recipe only. -/
theorem equalWeights (holyOil : Talmud.Person → Prop)
    (oil : holyOil Catalog.israel)
    (a b c d : Talmud.Person → Nat)
    (pair : a Catalog.moses = b Catalog.moses ∧ b Catalog.moses = c Catalog.moses ∧ c Catalog.moses = d Catalog.moses) :
    holyOil Catalog.israel ∧ a Catalog.moses + b Catalog.moses + c Catalog.moses + d Catalog.moses = 4 * d Catalog.moses := by
  exact ⟨oil,by omega⟩

/-! Exo.31.1 Exo.31.2 Exo.31.3 Exo.31.4 Exo.31.5 Exo.31.6 Exo.35.30 Exo.35.31 Exo.35.32 Exo.35.33 Exo.35.34 Exo.35.35 | bezalel | Which qualification is still decisive when the first two are fixed?
The craftsman named Beseleel is the Betzalel of the Talmud. Given wisdom and understanding, the reading in Berakhot reduces the joining of letters to knowledge. The equivalence concerns the imported interpretation of the three qualities. -/
theorem letters (wisdom insight knowledge : Talmud.Person → Bool)
    (w : wisdom Catalog.bezalel = true)
    (u : insight Catalog.bezalel = true) :
    BezalelJoinedTheLetters.inPassage Catalog.bezalel = true ∧
    BezalelJoinedTheLetters.joinsLetters (wisdom Catalog.bezalel) (insight Catalog.bezalel) (knowledge Catalog.bezalel) = true ↔ knowledge Catalog.bezalel = true := by
  obtain ⟨h,e⟩ := BezalelJoinedTheLetters.consequence (knowledge Catalog.bezalel)
  rw [w,u,e]
  exact ⟨And.right,fun k => ⟨h.2.2.1,k⟩⟩

/-! Exo.32.15 Exo.32.16 Exo.32.19 | moses | Does writing on both sides double the number of tablets?
Count written faces separately from the two tablets that Moses carries. A pair of faces on each tablet gives four surfaces before the breaking. -/
theorem sides (carried written : Talmud.Person → Nat)
    (pair : carried Catalog.moses = 2)
    (both : written Catalog.moses = 2 * carried Catalog.moses) :
    written Catalog.moses = 4 ∧ written Catalog.moses ≠ carried Catalog.moses := by
  omega

/-! Exo.33.7 Exo.33.8 Exo.33.9 Exo.33.10 Exo.33.11 | moses | How does the place of meeting change the path of an inquirer?
Moses pitches the tent outside the camp. An inquirer beginning inside has to pass the edge before reaching the tent on the same route. -/
theorem outside (tent : Talmud.Person → Nat)
    (edge start : Nat)
    (origin : start ≤ edge)
    (far : edge < tent Catalog.moses) :
    tent Catalog.moses - start = edge - start + (tent Catalog.moses - edge) ∧ edge - start < tent Catalog.moses - start := by
  omega

end Bible.CovenantAtSinai
