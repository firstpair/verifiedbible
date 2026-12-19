import Bible.Catalog
import VerifiedTalmud.ScriptNeverChanged
import VerifiedTalmud.BoilingWatersOfTheFlood
import VerifiedTalmud.DryLandAndTheBoilingFlood
import VerifiedTalmud.FestivalForYourselves
import VerifiedTalmud.ThirdYearSettledMind
import VerifiedTalmud.ScriptsForScrollAndTefillin
import VerifiedTalmud.JudahMyrrhCitation
import VerifiedTalmud.ShevatTevetCalendar
import VerifiedTalmud.AgraOnFowlAndCheese
import VerifiedTalmud.FrightLoosensBlood
import VerifiedTalmud.HornetAndMarten
import VerifiedTalmud.NoMiracleStories
import VerifiedTalmud.LightJoyGladnessHonor
import VerifiedTalmud.RavaOneDayResident
import VerifiedTalmud.EleventhToFifteenthOfAdarFromAsTheDays
import VerifiedTalmud.ShushanAndWalledCities
import VerifiedTalmud.MegillaOnParchmentAndTheTraveler

namespace Bible.EstherAgreements
open Talmud

/-! Est.8.9 | mordecai | Where does the attribution for the reading about script stop?
The verse distinguishes language from script. This checks the chain of attribution in the associated discussion. The final named authority has no further source recorded in that chain. -/
theorem source (p : Talmud.Person) : ScriptNeverChanged.source Talmud.Catalog.«rabbi-elazar-b-parta» = some p ↔ p = Talmud.Catalog.«rabbi-elazar-hamodai» := by
  rw [ScriptNeverChanged.textualCase.2]; simp [eq_comm]

/-! Est.7.10 | haman | Why does the same quotation about the king’s anger occur in two flood discussions?
The discussions use the Hebrew expression for subsiding as a verbal parallel. In the imported models, set aside the alternative astronomical explanation and local rainfall respectively. With a common heat premise, the two remaining conditions agree. This links interpretive rules without identifying the narratives. -/
theorem ceased (heat : Bool) : BoilingWatersOfTheFlood.changeExplained false heat = true ↔ DryLandAndTheBoilingFlood.diedInLand false heat = true := by
  obtain ⟨a,b⟩ := (BoilingWatersOfTheFlood.consequence heat).2
  obtain ⟨_,c,d⟩ := DryLandAndTheBoilingFlood.textualCase.2
  cases heat
  · rw [b,d]
  · rw [a,c]

/-! Est.9.22 Est.10.13 | purim adar | What is the inclusive length of the consecutive festival dates?
The discussion citing the feast also computes an inclusive span from the ninth to the tenth for another observance. Translate both endpoints by five days to check the same counting convention for the fourteenth and fifteenth. -/
theorem inclusive (days : Nat) : days = 15 - 14 + 1 ↔ days = 2 := by
  have h := (FestivalForYourselves.consequence 9 10).2 rfl rfl
  exact ⟨fun d => d.trans h, fun d => d.trans h.symm⟩

/-! Est.1.2 Est.1.3 Est.11.2 | ahasuerus artaxerxes-esther | How many years precede the third regnal year?
Rava reads the settled throne in light of a calculation. Counting from one, exactly two years precede the third. This checks the ordinal against the second year in the opening of the dream, without assuming a historical chronology. -/
theorem years (year : Nat) : year = 3 ↔ year - 1 = 2 := by
  exact ⟨(ThirdYearSettledMind.textualCase year).2, fun h => by omega⟩

/-! Est.1.20 Est.9.29 | esther mordecai | How do script and language combine with the material of the scroll?
Combine two distinct discussions of the scroll. Once script and parchment are supplied, the two remaining requirements in these checks are language and ink. This is a conjunction of the two tests, not an exhaustive account of all rules. -/
theorem writing (language ink : Bool) :
    (ScriptsForScrollAndTefillin.megillaFit true language = true ∧
     MegillaOnParchmentAndTheTraveler.valid true ink = true) ↔ language = true ∧ ink = true := by
  rw [(ScriptsForScrollAndTefillin.textualCase true language).2,
    (MegillaOnParchmentAndTheTraveler.textualCase true ink).2]; simp

/-! Est.2.12 | esther | Why are there two matches for the myrrh expression?
The commentary contains both the report and its quotation. With one occurrence assigned to the report, exactly one remains. The count is of phrases, not separate periods of anointing. -/
theorem myrrh (other : Nat) : 1 + other = JudahMyrrhCitation.hits.length ↔ other = 1 := by
  rw [JudahMyrrhCitation.textualCase.2]; omega

/-! Est.2.16 | esther | Which month follows the tenth in the calendar comparison?
The Esther citation supplies Tevet. The companion citation gives Shevat. Compare ordinals in the same cycle, leaving the dates of the events separate. -/
theorem month (tevet shevat : Nat) (ht : tevet = 10) : shevat = 11 ↔ shevat = tevet + 1 := by
  exact ⟨(ShevatTevetCalendar.textualCase tevet shevat).2 ht, fun _ => by omega⟩

/-! Est.2.21 Est.2.22 Est.2.23 Est.12.1 Est.12.2 Est.12.3 Est.12.4 | esther mordecai bigthan teresh | Who receives credit when Esther reports the plot?
In the court account Esther names Mordecai. The Talmud uses the report as an example of attribution. The addition also records Mordecai’s discovery. Distinguish source from reporter. -/
theorem credit (named : Bool) : AgraOnFowlAndCheese.creditedTo named = some Catalog.mordecai ↔ named = true := by
  cases named
  · decide
  · exact ⟨fun _ => rfl, fun _ => AgraOnFowlAndCheese.textualCase.2.2⟩

/-! Est.4.4 | esther | Which contrast in the discussion depends on the kind of fear?
Esther’s distress is used as a textual example. The model distinguishes two labels for the effects attributed to fear in the discussion. This only compares the textual categories. -/
theorem distress (label : String) : label = FrightLoosensBlood.effect 2 ↔ label = "releases" := by
  rw [FrightLoosensBlood.consequence.2.2.1]

/-! Est.4.16 Est.5.1 Est.15.4 | esther | How are three days counted in the fast?
Esther asks for three days, night and day. The commentary counts three units. The third-day audience is an ordinal marker, which by itself fixes no exact number of elapsed hours. -/
theorem fast (days : Nat) : days = 3 ↔ days = 1 + 1 + 1 := by
  exact ⟨(NoMiracleStories.consequence days).2, fun h => h⟩

/-! Est.5.1 Est.15.4 Est.15.5 | esther | What does the prophetic reading add to the royal clothing?
Given the royal appearance, the commentary’s conclusion turns on interpreting the clothing as investiture with the spirit. The added premise distinguishes that reading from the narrative description. -/
theorem royalty (spirit : Bool) : HornetAndMarten.prophetess spirit true = true ↔ spirit = true := by
  obtain ⟨a,b⟩ := (HornetAndMarten.textualCase true).2
  cases spirit
  · rw [b]
  · rw [a]

/-! Est.8.16 | purim | What happens when the discussion adds honour to the first three terms?
Use the four Hebrew expressions in the order interpreted by the discussion. Given the three previous terms the total reaches four exactly when one further term is counted. -/
theorem four (honour : Nat) : (1 + 1 + 1 : Nat) + honour = 4 ↔ honour = 1 := by
  constructor
  · omega
  · exact (LightJoyGladnessHonor.consequence _ honour).2 ((LightJoyGladnessHonor.textualCase 1 1 1).2 rfl rfl rfl)

/-! Est.9.19 | purim | When do two visitors read with the same group in Rava’s model?
The relevant plan is whether to return that night. Negating the imported disagreement criterion gives the matching criterion. -/
theorem visitor (a b : Bool) : RavaOneDayResident.readsWithTown a = RavaOneDayResident.readsWithTown b ↔ a = b := by
  have h := (RavaOneDayResident.textualCase a b).2
  exact ⟨fun eq => Classical.byContradiction (fun ne => h.mpr ne eq), fun eq => congrArg _ eq⟩

/-! Est.9.22 Est.10.13 | purim adar | How can the earliest reading day precede both festival dates?
The argument about the plural days counts two additional days back from thirteen. The resulting reading date precedes both days of observance named in the dream interpretation. -/
theorem earliest (extra : Nat) : EleventhToFifteenthOfAdarFromAsTheDays.earliestDay extra = 11 ↔ extra = 2 := by
  refine ⟨?_, (EleventhToFifteenthOfAdarFromAsTheDays.textualCase extra).2⟩
  unfold EleventhToFifteenthOfAdarFromAsTheDays.earliestDay
  omega

/-! Est.9.18 Est.9.28 Est.10.13 | purim susa | Why is Susan treated separately in the reading calendar?
The discussion gives the event in Susan its own role. Being walled only by the time of Assuerus fails the separate antiquity criterion. Under those assumptions the two tests disagree exactly when the event condition holds. -/
theorem city (event ancient : Bool) :
    ShushanAndWalledCities.readsOnFifteenth true event ≠ ShushanAndWalledCities.readsAsWalled ancient true ↔ event = true := by
  rw [(ShushanAndWalledCities.textualCase event).2, (ShushanAndWalledCities.consequence ancient).2]
  cases event <;> decide

end Bible.EstherAgreements
