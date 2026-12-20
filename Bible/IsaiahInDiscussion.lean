import Bible.Catalog
import VerifiedTalmud.CyrusAndTheAscentFromExile
import VerifiedTalmud.DaughtersOfZionAndTheirPunishment
import VerifiedTalmud.EarthquakeExplanations
import VerifiedTalmud.EntranceToGehennaInJerusalem
import VerifiedTalmud.GreatHouseOfTorahOrPrayer
import VerifiedTalmud.LedOnThePathHeWants
import VerifiedTalmud.TimeOfFavourForPrayer

namespace Bible.IsaiahInDiscussion

open Talmud

/-! Isa.45.1 Ezr.1.2 Ezr.1.3 2Ch.36.23 | cyrus | Which part of the commission to Cyrus gives rise to the complaint?
Megillah 12a distinguishes gathering the exiles from inviting them to go up. Granting the building of the house for the sake of the question, the two tasks remain incomplete precisely in the case that occasions the complaint. -/
theorem commission (builds gathers : Talmud.Person → Bool)
    (granted : builds Catalog.cyrus = true) :
    (CyrusAndTheAscentFromExile.inPassage Catalog.cyrus = true ∧
      CyrusAndTheAscentFromExile.fulfilled (builds Catalog.cyrus) (gathers Catalog.cyrus) ≠ true) ↔
    CyrusAndTheAscentFromExile.complaint true (gathers Catalog.cyrus) = true := by
  have h := CyrusAndTheAscentFromExile.textualCase (builds Catalog.cyrus) (gathers Catalog.cyrus)
  have c : CyrusAndTheAscentFromExile.inPassage Catalog.cyrus = true := h.1.2.1
  rw [c,Ne,h.2,granted,(CyrusAndTheAscentFromExile.consequence _).2]
  cases gathers Catalog.cyrus <;> decide

/-! Isa.3.16 Isa.3.17 Isa.3.24 | jerusalem | Do the walk and the reversal of fragrance test the same detail of the passage?
Shabbat 62b gives an interpretation of the bearing of the daughters of Sion and another of the change where perfume was applied. With pride and the application of perfume assumed, the two tests disagree exactly when the upright gait and the decay differ. -/
theorem scent (walked decay : Catalog.Entry → Bool) :
    DaughtersOfZionAndTheirPunishment.punished true (walked Catalog.jerusalem) ≠ DaughtersOfZionAndTheirPunishment.samePlace true (decay Catalog.jerusalem) ↔
    walked Catalog.jerusalem ≠ decay Catalog.jerusalem := by
  rw [(DaughtersOfZionAndTheirPunishment.textualCase _).2,(DaughtersOfZionAndTheirPunishment.consequence _).2]

/-! Isa.66.1 |  | Which explanation of the earthquake refers to the feet beneath the throne?
Berakhot 59a records four explanations. In order, their key phrases begin at words 5, 22, 34 and 52. The last, attributed to Rav Aḥa bar Yaakov, leads into Isaiah’s image of the footstool. Positions in the Lean list start at zero. -/
theorem footstool (i start : Nat)
    (candidate : i < 4)
    (ordered : [4,21,33,51][i]? = some start) :
    (EarthquakeExplanations.words.drop start).take 6 = ["דוחק","את","רגליו","תחת","כסא","הכבוד"] ↔ i = 3 := by
  have h := EarthquakeExplanations.consequence i
  rcases h.2 candidate with rfl | rfl | rfl | rfl
  · have : start = 4 := (Option.some.inj ordered).symm
    rw [this]
    decide
  · have : start = 21 := (Option.some.inj ordered).symm
    rw [this]
    decide
  · have : start = 33 := (Option.some.inj ordered).symm
    rw [this]
    decide
  · have : start = 51 := (Option.some.inj ordered).symm
    rw [this,h.1.2.2.2]
    decide

/-! Isa.31.9 Jon.2.2 Jon.2.3 | jonah jerusalem | Does the sea in the prayer of Jonas have to be identified with Jerusalem?
Eruvin 19a uses the cry from the fish for the sea, then the furnace in Isaiah for Jerusalem. Either location suffices for the model of an entrance. If the two locations are kept separate, success requires exactly one of the two marks. -/
theorem seaAndCity (atSea : Talmud.Person → Bool)
    (inCity : Catalog.Entry → Bool)
    (apart : ¬ (atSea Catalog.jonah = true ∧ inCity Catalog.jerusalem = true)) :
    EntranceToGehennaInJerusalem.isEntrance (atSea Catalog.jonah) (inCity Catalog.jerusalem) = true ↔
    atSea Catalog.jonah ≠ inCity Catalog.jerusalem := by
  cases s : atSea Catalog.jonah <;> cases c : inCity Catalog.jerusalem
  · rw [EntranceToGehennaInJerusalem.textualCase.2.2]
    decide
  · rw [EntranceToGehennaInJerusalem.consequence.2.2]
    decide
  · rw [EntranceToGehennaInJerusalem.textualCase.2.1]
    decide
  · exact (apart ⟨s,c⟩).elim

/-! 2Ki.25.9 Isa.42.21 2Ki.8.4 | elisha | Which of the two readings of the great house fits a change from synagogue to study hall?
Megillah 27a uses magnifying the law for the study reading and the great deeds of Eliseus for the prayer reading. Its discussion assigns the former view to Rabbi Yehoshua ben Levi. Restrict the alternatives to those two uses and apply the stated rule for a synagogue. -/
theorem greatHouse (study prayer : Bool)
    (choice : GreatHouseOfTorahOrPrayer.disputeShape study prayer = true) :
    (GreatHouseOfTorahOrPrayer.inPassage Catalog.elisha = true ∧
      GreatHouseOfTorahOrPrayer.mayConvert true study = true) ↔ prayer = false := by
  have h := GreatHouseOfTorahOrPrayer.consequence prayer
  have e : GreatHouseOfTorahOrPrayer.inPassage Catalog.elisha = true := h.1.2.2.2.1
  rw [e]
  cases study <;> cases prayer
  · rw [(GreatHouseOfTorahOrPrayer.textualCase false).2.2] at choice
    contradiction
  · rw [h.2.2.1]
    decide
  · rw [h.2.1]
    decide
  · rw [(GreatHouseOfTorahOrPrayer.textualCase true).2.2] at choice
    contradiction

/-! Isa.48.17 Num.22.12 Num.22.20 Pro.3.34 | balaam | When does the answer to Balaam’s request change?
Makkot 10b cites Balaam, the promise of guidance in Isaiah, and the verse on scorners in Proverbs. In the model the first answer is negative. Permission first appears at request two and persists, so just one pair of consecutive requests records the change. -/
theorem road (request : Talmud.Person → Nat)
    (n : Nat)
    (first : 1 ≤ n)
    (asked : request Catalog.balaam = n) :
    (LedOnThePathHeWants.allowed (request Catalog.balaam) false = false ∧
      LedOnThePathHeWants.allowed (n+1) false = true) ↔ n = 1 := by
  rw [asked]
  constructor
  · intro h
    by_cases hn : n = 1
    · exact hn
    have h2 : 2 ≤ n := by omega
    simp [LedOnThePathHeWants.allowed,h2] at h
  · rintro rfl
    exact LedOnThePathHeWants.consequence.2

/-! Isa.49.8 Job.36.5 |  | When can the two signs of a favourable hearing differ?
Berakhot 8a quotes the acceptable time in Isaiah and the verse in Job about the mighty. One test uses the time and the other the congregation. If no prayer is offered, neither test can distinguish the two circumstances. -/
theorem favour (prays favourable communal : Bool) :
    (TimeOfFavourForPrayer.answered prays favourable = true ↔
      TimeOfFavourForPrayer.notRejected communal prays = true) ↔
    prays = false ∨ favourable = communal := by
  rw [(TimeOfFavourForPrayer.textualCase _ _).2,(TimeOfFavourForPrayer.consequence _ _).2]
  cases prays <;> cases favourable <;> cases communal <;> decide

end Bible.IsaiahInDiscussion
