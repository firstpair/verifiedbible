import VerifiedTalmud.LeavingTheHolyPlaceFacingIt
import VerifiedTalmud.ScholarsCreditedWithService
import VerifiedTalmud.MouthOrInstrumentForTheSong
import VerifiedTalmud.FacingJerusalemAndPrayingEarly
import VerifiedTalmud.NewCourtDecree
import VerifiedTalmud.MyrtleIsEstherAndNoKiTov
import VerifiedTalmud.JehoiakimTwoYearsOlder
import VerifiedTalmud.SlavesLikeLandThatDoesNotMove
import VerifiedTalmud.AhabWroteOnTheDoorsOfSamaria
import VerifiedTalmud.VesselsAhazDefiled
import VerifiedTalmud.TerumaForTheUnlearnedPriest
import VerifiedTalmud.AcademyAtTheGrave
import VerifiedTalmud.ManassehReignedFiftyFive
import VerifiedTalmud.AmonAndJehoiakimProvocations
import VerifiedTalmud.NechoConfidence

namespace Bible.TempleAgreements
open Talmud

/-! 2Ch.1.13 | solomon jerusalem | Which premise changes the direction of departure?
Solomon’s return from the high place is compared with his approach. Fix the moment as departure. Facing the shrine then depends on applying the comparison to arrival. -/
theorem leaving (compareArrival : Bool) :
    LeavingTheHolyPlaceFacingIt.facesShrine false compareArrival = true ↔ compareArrival = true := by
  rw [(LeavingTheHolyPlaceFacingIt.consequence compareArrival).2]

/-! 2Ch.2.4 Psa.133.1 | solomon | What counts as service in the reading about scholars at night?
The discussion brings the continuing obligation of service alongside the psalm about those who stand at night. Fix Torah study and test the remaining condition in this reading. -/
theorem night (atNight : Bool) :
    ScholarsCreditedWithService.countedAsService true atNight = true ↔ atNight = true := by
  exact (ScholarsCreditedWithService.textualCase atNight).2

/-! 2Ch.5.12 2Ch.5.13 | solomon | Does making one sound settle which part is essential?
The account brings singers and trumpeters together. Sukkah considers two opinions about the essential part of the song. In each view exactly one of the two parts is selected, although both are present. -/
theorem music (voiceView instrument : Bool) :
    MouthOrInstrumentForTheSong.essential voiceView instrument = true ↔ voiceView ≠ instrument := by
  obtain ⟨no,other⟩ := (MouthOrInstrumentForTheSong.consequence instrument).2
  cases voiceView
  · rw [other]
    cases instrument <;> decide
  · cases instrument
    · rw [MouthOrInstrumentForTheSong.textualCase.2]
      decide
    · rw [no]
      decide

/-! 2Ch.6.32 1Ki.8.35 1Ki.8.48 Sng.4.4 | solomon jerusalem | How does the direction of prayer depend on location?
Berakhot distinguishes three starting places. Number the destinations from zero for the land through one for Jerusalem to two for the Temple. Assume that anyone in Jerusalem is in the land. -/
theorem direction (land city : Bool) (consistent : city = true → land = true) (target : Nat) :
    FacingJerusalemAndPrayingEarly.focusToward land city = target ↔
      target = (if land then 1 else 0) + (if city then 1 else 0) := by
  obtain ⟨a,b,c⟩ := FacingJerusalemAndPrayingEarly.textualCase.2
  cases land <;> cases city
  · rw [a]
    exact eq_comm
  · exact (Bool.false_ne_true (consistent rfl)).elim
  · rw [b]
    exact eq_comm
  · rw [c]
    exact eq_comm

/-! 2Ch.20.5 | jehoshaphat jerusalem | What makes the court new in this explanation?
The description of the new court is taken to refer to a new decree. In the imported classification that reading gives the restriction a later origin. -/
theorem court (decree : Bool) :
    NewCourtDecree.toraitic decree = false ↔ decree = true := by
  exact (NewCourtDecree.consequence decree).2

/-! 2Ch.20.21 Deu.28.63 | jehoshaphat | Why can thanksgiving omit the words “for he is good”?
Megillah distinguishes giving thanks from celebrating a downfall. In the model the additional formula occurs when there is thanksgiving without the fall of the wicked as its occasion. -/
theorem thanks (fall gratitude : Bool) :
    MyrtleIsEstherAndNoKiTov.saysKiTov fall gratitude = true ↔ gratitude = true ∧ fall = false := by
  obtain ⟨skipped,includeIt⟩ := (MyrtleIsEstherAndNoKiTov.consequence gratitude).2
  cases fall
  · rw [includeIt]
    simp
  · rw [skipped]
    simp

/-! 2Ch.21.3 2Ki.23.31 2Ki.23.36 2Ch.36.2 2Ch.36.5 | jehoiakim jehoahaz-h3059h | Why is the firstborn precedent relevant to a disputed succession?
The discussion contrasts succession by birth order with the accession of Jehoahaz before Jehoiakim. The two stated accession ages differ by two. Their reigns began three months apart, so subtracting the ages does not determine the exact interval between births. -/
theorem ages (gap : Nat) : JehoiakimTwoYearsOlder.ageGap 25 23 = gap ↔ gap = 2 := by
  rw [JehoiakimTwoYearsOlder.textualCase.2]
  exact eq_comm

/-! 2Ch.21.3 |  | What does the comparison with gifts and fortified cities add?
The legal discussion distinguishes classification as land from the additional requirement of being stationary. In the disputed case the first condition holds and the second fails. Acceptance then turns on whether the stricter requirement applies. -/
theorem gifts (strict : Bool) :
    SlavesLikeLandThatDoesNotMove.acquiresMovables strict true false = true ↔ strict = false := by
  obtain ⟨yes,no⟩ := SlavesLikeLandThatDoesNotMove.textualCase.2
  cases strict
  · rw [yes]
    simp
  · rw [no]
    simp

/-! 2Ch.22.9 | ahaziah | What two acts are joined in Rabbi Levi’s reading about Ahaziah?
Sanhedrin follows the report of hiding in Samaria with an interpretation about removing sacred names and writing another name in their place. The model requires both acts for substitution. The verse itself reports the hiding. -/
theorem substitution (removed inscribed : Bool) :
    AhabWroteOnTheDoorsOfSamaria.replaced removed inscribed = true ↔ removed = true ∧ inscribed = true := by
  exact (AhabWroteOnTheDoorsOfSamaria.consequence removed inscribed).2

/-! 2Ch.29.19 | ahaz hezekiah | Do the two readings of the vessels agree about what was done?
The objection understands preparation as immersion and sanctification as rededication. The reply understands the old vessels as set aside and new ones supplied. Assuming immersion in the first account and replacement in the second, compare the two remaining conditions. Equal verdicts do not identify the objects used. -/
theorem vessels (rededicated setAside : Bool) :
    VesselsAhazDefiled.objectorReads true rededicated = VesselsAhazDefiled.answerReads setAside true ↔ rededicated = setAside := by
  rw [(VesselsAhazDefiled.textualCase rededicated).2, (VesselsAhazDefiled.consequence setAside).2]

/-! 2Ch.31.4 | hezekiah jerusalem | What condition accompanies the priestly portion?
The instruction connects support with devotion to the law. In this interpretation, once priesthood is given, adherence to Torah determines eligibility. -/
theorem portion (adheres : Bool) :
    TerumaForTheUnlearnedPriest.hasPortion true adheres = true ↔ adheres = true := by
  exact (TerumaForTheUnlearnedPriest.textualCase adheres).2

/-! 2Ch.32.33 | hezekiah jerusalem | What form of honor does the burial discussion propose?
The account records honor at death. Bava Kamma gives a teaching session at the grave as an interpretation of that honor. The model tests this particular proposal and leaves its duration open. -/
theorem honor (session : Bool) :
    AcademyAtTheGrave.honored session = true ↔ session = true := by
  exact (AcademyAtTheGrave.textualCase session).2

/-! 2Ch.33.1 | manasseh-h4519h jerusalem | What does adding Manasseh’s accession age and reign yield?
The text gives twelve years at accession and fifty-five years of rule. Their sum gives a nominal age of sixty-seven. Exact birthdays and partial regnal years are outside this calculation. -/
theorem reign (age : Nat) :
    age = ManassehReignedFiftyFive.ageAtAccession + ManassehReignedFiftyFive.reignYears ↔ age = 67 := by
  exact ⟨(ManassehReignedFiftyFive.textualCase age).2, fun h => h⟩

/-! 2Ch.33.23 | amon | Must both explanations of Amon’s added guilt be accepted?
Sanhedrin records two explanations. The first concerns burning the Torah and the second a family transgression. Each is an alternative explanation. The model leaves their attribution open. -/
theorem guilt (first second : Bool) :
    AmonAndJehoiakimProvocations.charged first second = true ↔ first = true ∨ second = true := by
  exact (AmonAndJehoiakimProvocations.textualCase first second).2

/-! 2Ch.35.21 2Ch.35.22 | josiah | Which ordering allows the warning to precede the encounter?
The messengers speak before the encounter. Put both events on the same time scale. An encounter no later than the message would contradict that ordering. -/
theorem message (sent encounter : Nat) :
    sent < encounter ↔ ¬ encounter ≤ sent := by
  exact ⟨(NechoConfidence.textualCase sent encounter).2, fun h => by omega⟩

end Bible.TempleAgreements
