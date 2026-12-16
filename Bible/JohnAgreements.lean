import VerifiedTalmud.BreakingTheBoneOfAnUnfitLamb
import VerifiedTalmud.LeftoverPaschalNoLashes
import VerifiedTalmud.MajorityPaschalArgument
import VerifiedTalmud.RabbiAndTheTwoTimesOfFitness
import VerifiedTalmud.RabbiOnBreakingBonesOfThePaschalLamb
import VerifiedTalmud.AbrahamRepaidMeasureForMeasure
import VerifiedTalmud.RainForOneSustenanceForMany
import VerifiedTalmud.BuildersNotChildrenAtNazirsClose
import VerifiedTalmud.BuildersTaughtOfTheLord
import VerifiedTalmud.ScholarsBuildPeace
import VerifiedTalmud.TaughtOfTheLordIncreasePeace
import VerifiedTalmud.SecondPesachEvenInImpurity
import VerifiedTalmud.ProverbsWithVerses
import VerifiedTalmud.TeacherColleagueStudent

namespace Bible.JohnAgreements
open Talmud

/-! Jhn.19.36 Exo.12.46 | jesus | What if the offering once qualified?
John cites the unbroken bone. The discussion of Exodus distinguishes previous validity from present unfitness. With present unfitness fixed, the earlier status decides the test. -/
theorem valid (everValid : Bool) : BreakingTheBoneOfAnUnfitLamb.boneBreakingCounts everValid true = true ↔ everValid = true := by
  cases everValid
  · simp [(BreakingTheBoneOfAnUnfitLamb.consequence true).2.1]
  · exact ⟨fun _ => rfl,fun _ => (BreakingTheBoneOfAnUnfitLamb.textualCase true).2⟩

/-! Jhn.19.36 Exo.12.46 | jesus | Which distinction enters the comparison of prohibitions?
The Talmud compares the prohibition about bones with that concerning leftovers. In the branch without a following positive command, the presence of an act decides the modeled consequence. -/
theorem action (act : Bool) : LeftoverPaschalNoLashes.lashes false act = true ↔ act = true := by
  exact (LeftoverPaschalNoLashes.consequence act).2

/-! Jhn.19.36 Exo.12.46 | jesus | How far apart are the citation and the appeal to a majority?
In this Talmud paragraph the clause from Exodus and the later majority principle have distinct starting positions. The difference counts word positions from the beginning of each phrase. -/
theorem citation (distance : Nat) :
    MajorityPaschalArgument.atWords ["משום","דאמרינן","זיל","בתר","רובא"] =
      (MajorityPaschalArgument.atWords ["ועצם","לא","תשברו","בו"]).map (· + distance) ↔ distance = 12 := by
  rw [MajorityPaschalArgument.analysis.2.2,MajorityPaschalArgument.premise.2.2]
  simp
  omega

/-! Jhn.19.36 Exo.12.46 | jesus | When do the two time tests disagree?
The discussion asks whether earlier fitness counts when the current condition has changed. These are criteria in the commentary on the Passover text. -/
theorem fitness (earlier current size : Bool) :
    RabbiAndTheTwoTimesOfFitness.earlierTest earlier current size ≠ RabbiAndTheTwoTimesOfFitness.nowTest current size ↔
    earlier = true ∧ current = false ∧ size = true := by
  exact (RabbiAndTheTwoTimesOfFitness.textualCase earlier current size).2

/-! Jhn.19.36 Exo.12.46 | jesus | What criterion does Rabbi use for the Passover offering?
In this reading the decisive feature is suitability for eating. The register keeps Rabbi’s view distinct from the other positions in the discussion. -/
theorem edible (valid edible : Bool) : RabbiOnBreakingBonesOfThePaschalLamb.boneProhibition Talmud.Catalog.«rabi» valid edible = true ↔ edible = true := by
  rw [(RabbiOnBreakingBonesOfThePaschalLamb.textualCase valid edible).2]

/-! Jhn.6.31 Jhn.6.32 Exo.16.4 | moses jesus | How does mediation enter the comparison with manna?
John distinguishes Moses from the giver of bread. The reading of Exodus in the Talmud contrasts direct provision with provision through an agent in its account of Abraham’s hospitality. -/
theorem manna (himself : Bool) : AbrahamRepaidMeasureForMeasure.repaidDirectly himself false = true ↔ himself = true := by
  cases himself
  · simp [(AbrahamRepaidMeasureForMeasure.consequence false).2]
  · exact ⟨fun _ => rfl,fun _ => (AbrahamRepaidMeasureForMeasure.textualCase true).2.1⟩

/-! Jhn.6.31 Jhn.6.32 Exo.16.4 | moses jesus | How does the commentary distinguish rain from sustenance?
In the Talmud reading of the wilderness provision, consider a petition by one person. Rain is granted in this model, but the sustenance test also requires the collective condition. -/
theorem bread (many : Bool) : RainForOneSustenanceForMany.rainGranted true many ≠ RainForOneSustenanceForMany.sustenanceGranted true many ↔ many = false := by
  rw [(RainForOneSustenanceForMany.textualCase many).2]
  cases many
  · simp [(RainForOneSustenanceForMany.consequence true).2]
  · decide

/-! Jhn.6.45 Isa.54.13 | jesus isaiah | Which reading of Isaiah yields the builders?
John appeals to being taught. The closing homily of Nazir reads the consonants of children as builders. Among the two registered vocalizations the second alone yields that reading. -/
theorem builders (i : Nat) (choice : i = 1 ∨ i = 2) : BuildersNotChildrenAtNazirsClose.reading i = "bonayikh" ↔ i = 2 := by
  obtain ⟨a,b⟩ := BuildersNotChildrenAtNazirsClose.consequence.2
  rw [a] at b
  rcases choice with rfl|rfl <;> simp [a,b]

/-! Jhn.6.45 Isa.54.13 | jesus isaiah | What condition remains when the scholars are already identified?
Isaiah joins teaching and peace. In this discussion, fixing the scholar condition leaves the teaching condition decisive. -/
theorem lesson (taught : Bool) : BuildersTaughtOfTheLord.increasePeace true taught = true ↔ taught = true := by
  rw [(BuildersTaughtOfTheLord.textualCase taught).2]

/-! Jhn.6.45 Isa.54.13 | jesus isaiah | How does the builders reading connect scholarship to peace?
The teaching cited in John also appears in a Talmud discussion of peace. This formulation requires both the scholars and the reading of the word as builders. -/
theorem peace (scholar builders : Bool) : ScholarsBuildPeace.increasesPeace scholar builders = true ↔ scholar = true ∧ builders = true := by
  exact (ScholarsBuildPeace.textualCase scholar builders).2

/-! Jhn.6.45 Isa.54.13 | jesus isaiah | How does the word all affect the peace inference?
The commentary tests the assertion that all are taught against a possible exception. Holding the general assertion fixed, even one exception defeats this consistency test. -/
theorem allTaught (exceptional : Bool) : TaughtOfTheLordIncreasePeace.greatPeace true exceptional = true ↔ exceptional = false := by
  obtain ⟨a,b⟩ := (TaughtOfTheLordIncreasePeace.consequence true).2
  cases exceptional <;> simp [a,b]

/-! Jhn.19.36 Num.9.12 | jesus | What condition is disputed at the second Passover?
Numbers repeats the command about the bones. In the related discussion of the second occasion the permission depends on either purity or the specified opinion. -/
theorem second (yehuda pure : Bool) : SecondPesachEvenInImpurity.mayBring yehuda pure = true ↔ yehuda = true ∨ pure = true := by
  exact (SecondPesachEvenInImpurity.textualCase yehuda pure).2

/-! Jhn.13.18 Psa.40.10 | jesus judas david | How does the discussion pair sayings with proof texts?
The psalm of the companion at table appears among sayings given scriptural counterparts. The count reflects one text for each saying and counts uses even when quotations repeat. -/
theorem saying (uses sayings : Nat) : uses = sayings * 1 ↔ uses = sayings := by
  exact ⟨(ProverbsWithVerses.consequence uses sayings).2,fun h => by simpa using h⟩

/-! Jhn.13.18 Psa.40.10 | jesus judas david | How does the commentary order the titles of a former companion?
The same psalm about a trusted companion figures in the sequence of teacher, colleague and student attributed to David. The first rank exceeds both later ranks. -/
theorem rank (stage : Nat) (listed : stage = 1 ∨ stage = 2 ∨ stage = 3) :
    TeacherColleagueStudent.rankGiven Talmud.Catalog.«king-david» stage = 3 ↔ stage = 1 := by
  obtain ⟨a,b,c⟩ := TeacherColleagueStudent.consequence.2
  rcases listed with rfl|rfl|rfl <;> omega

end Bible.JohnAgreements
