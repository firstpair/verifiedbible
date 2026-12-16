import VerifiedTalmud.ShieldInTheHourOfArrogance
import VerifiedTalmud.NoahsRebukeAndTheDelay
import VerifiedTalmud.PrinceOfTheSeaRefuses
import VerifiedTalmud.LeviathanHungry
import VerifiedTalmud.LeviathanFeastAndMarket
import VerifiedTalmud.LeviathanSigns
import VerifiedTalmud.DeepSeventyYears
import VerifiedTalmud.BeastsOfTheThousandHillsAndLeviathan
import VerifiedTalmud.MitzvaPrecedesTransgressionBinds
import VerifiedTalmud.WineForTheThroatsOfScholars
import VerifiedTalmud.PreventingAStudentFromServing
import VerifiedTalmud.TorahNotFoundInTheSelfIndulgent
import VerifiedTalmud.YohananAndTheMaternalHome
import VerifiedTalmud.FearOfHeavenAndGarlic

namespace Bible.JobAgreements
open Talmud

/-! Job.6.14 | job | How many losses are counted when kindness is withheld?
The discussion applies Job’s complaint to withholding a student’s opportunity to serve. The second reading adds loss of reverence to loss of kindness. -/
theorem kindness (second : Bool) :
    PreventingAStudentFromServing.losses true second = 2 ↔ second = true := by
  cases second
  · rw [PreventingAStudentFromServing.textualCase.2]; decide
  · rw [PreventingAStudentFromServing.consequence.2.1]; decide

/-! Job.6.15 Job.41.6 | job leviathan | How does the word for passing connect two distant images?
The commentary brings the passing torrent into its reading of Leviathan’s scales. In the ensuing lesson restraint and the occasion must coincide. -/
theorem restraint (restrained occasion : Bool) :
    ShieldInTheHourOfArrogance.troublesSealed restrained occasion = true ↔
      restrained = true ∧ occasion = true := by
  cases restrained
  · rw [(ShieldInTheHourOfArrogance.consequence occasion).2]; simp
  · obtain ⟨yes,no⟩ := (ShieldInTheHourOfArrogance.textualCase true).2
    cases occasion
    · rw [no]; decide
    · rw [yes]; decide

/-! Job.6.18 | job | When do the two readings of the entangled paths diverge?
The discussion applies the path image to what accompanies a person. Its two accounts agree on a good deed and give different results for a transgression. -/
theorem paths (wrong : Bool) :
    MitzvaPrecedesTransgressionBinds.escort false wrong ≠
    MitzvaPrecedesTransgressionBinds.escort true wrong ↔ wrong = true := by
  cases wrong
  · rw [(MitzvaPrecedesTransgressionBinds.textualCase false).2.1,
        (MitzvaPrecedesTransgressionBinds.textualCase true).2.1]; decide
  · rw [(MitzvaPrecedesTransgressionBinds.textualCase true).2.2,
        MitzvaPrecedesTransgressionBinds.consequence.2]; decide

/-! Job.14.8 Job.14.9 | job | How does the discussion apply the image of a root that revives?
In the interpretation about interrupted learning, fix the interruption as present. The remaining condition is the family connection proposed by the commentator. -/
theorem root (kin : Bool) :
    WineForTheThroatsOfScholars.torahReturns true kin = true ↔ kin = true := by
  rw [(WineForTheThroatsOfScholars.consequence true kin).2]; simp

/-! Job.24.18 | job noah | What postpones the flood in the discussion of Noah’s rebuke?
The discussion reads the verse in the setting of the flood. With repentance absent, the remaining condition is the departure of one unnamed person. -/
theorem delay (departed : Bool) :
    NoahsRebukeAndTheDelay.floodComes false departed = true ↔ departed = true :=
  (NoahsRebukeAndTheDelay.consequence departed).2

/-! Job.24.18 | job noah | Once the delay ends, what changes the outcome?
Fix the other condition in the flood interpretation and allow the response to the warning to vary. -/
theorem response (repented : Bool) :
    NoahsRebukeAndTheDelay.floodComes repented true = true ↔ repented = false :=
  (NoahsRebukeAndTheDelay.textualCase repented).2

/-! Job.26.12 | job | What does the discussion read into the sea’s refusal?
The commentary personifies the sea. Its model attaches a consequence to refusal and distinguishes that from the separate condition of being covered by water. -/
theorem sea (obeys covered : Bool) :
    (PrinceOfTheSeaRefuses.struck obeys = true ∧ PrinceOfTheSeaRefuses.unbearable covered = true) ↔
    (obeys = false ∧ covered = false) := by
  rw [(PrinceOfTheSeaRefuses.textualCase obeys).2, (PrinceOfTheSeaRefuses.consequence covered).2]

/-! Job.28.13 Job.28.14 | job | What does the interpretation about finding Torah add to the search for wisdom?
Job asks where wisdom can be found. The imported discussion requires study and excludes self-indulgence in its interpretation of the land of the living. -/
theorem study (indulges learns : Bool) :
    TorahNotFoundInTheSelfIndulgent.torahFound indulges learns = true ↔
      learns = true ∧ indulges = false := by
  cases indulges
  · rw [(TorahNotFoundInTheSelfIndulgent.consequence learns).2]; simp
  · rw [(TorahNotFoundInTheSelfIndulgent.textualCase learns).2]; simp

/-! Job.28.23 | job | When does the maternal-home analogy change the explanation?
The discussion quotes the line about knowing the way and offers several reasons for a destination. An additional sufficient reason changes the verdict precisely when none of the others is present. -/
theorem destination (a b c : Bool) :
    YohananAndTheMaternalHome.reason a b c false ≠ YohananAndTheMaternalHome.reason a b c true ↔
    a = false ∧ b = false ∧ c = false :=
  (YohananAndTheMaternalHome.textualCase a b c).2

/-! Job.28.28 | job | What remains decisive in the reading of wisdom as reverence?
The commentary asks which quality is treasured. Changing the second flag cannot substitute for the first. -/
theorem reverence (fear other : Bool) :
    FearOfHeavenAndGarlic.treasured fear other = true ↔ fear = true :=
  (FearOfHeavenAndGarlic.textualCase fear other).2

/-! Job.40.11 Job.40.20 | behemoth leviathan | Are the two creatures assigned the same outcome in the discussion?
The imported tale distinguishes the beasts from Leviathan. Keeping the same flag in both cases never produces the same outcome code. -/
theorem creatures (flag : Bool) :
    BeastsOfTheThousandHillsAndLeviathan.preserved 1 flag =
    BeastsOfTheThousandHillsAndLeviathan.preserved 2 flag ↔ False := by
  obtain ⟨a,b⟩ := BeastsOfTheThousandHillsAndLeviathan.textualCase.2
  obtain ⟨c,d⟩ := BeastsOfTheThousandHillsAndLeviathan.consequence.2
  cases flag
  · rw [b,c]; decide
  · rw [a,d]; decide

/-! Job.40.25 | leviathan job | How does the commentary distinguish participants in the feast from merchants?
The interpretation of friends as scholars supplies an additional condition for the feast. The market has a separate condition involving a remainder. -/
theorem feast (right scholar : Bool) :
    LeviathanFeastAndMarket.atTheFeast right scholar = true ↔ right = true ∧ scholar = true :=
  (LeviathanFeastAndMarket.textualCase right scholar).2

/-! Job.40.25 | leviathan job | Is the presence of merchants sufficient for a market?
The discussion assigns the market only what remains. Both a remainder and merchants are needed. -/
theorem market (left merchants : Bool) :
    LeviathanFeastAndMarket.soldInMarket left merchants = true ↔ left = true ∧ merchants = true := by
  obtain ⟨a,b⟩ := (LeviathanFeastAndMarket.consequence merchants).2
  cases left
  · rw [b]; simp
  · rw [a]; simp

/-! Job.41.6 Job.41.21 | leviathan | Which two signs does the Hebrew interpretation require?
The discussion reads two phrases as scales and fins. Both signs must be retained for that particular argument. The English wording of the second passage differs. -/
theorem signs (kept : LeviathanSigns.Sign → Prop) :
    LeviathanSigns.sufficient Talmud.Catalog.«rabbi-yose-b-dormasqit» kept ↔
      kept .scales ∧ kept .fins :=
  LeviathanSigns.exact kept

/-! Job.41.22 | leviathan | In the reading about hunger, when can the other creatures endure?
The Talmud develops the image of the boiling deep into a story. Fix hunger as present and compare the two possibilities for the creature’s head. -/
theorem hunger (inGarden : Bool) :
    LeviathanHungry.creaturesEndure true inGarden = true ↔ inGarden = true := by
  rw [(LeviathanHungry.consequence inGarden).2]

/-! Job.41.23 | leviathan | How does the seventy-year reading divide elapsed and remaining time?
The Talmud takes the image of old age as seventy years. Under that total, time remains exactly while fewer than seventy years have passed. -/
theorem deep (elapsed remaining : Nat) (total : elapsed + remaining = 70) :
    0 < remaining ↔ elapsed < 70 :=
  ⟨fun _ => by omega, (DeepSeventyYears.textualCase elapsed remaining).2 total⟩

end Bible.JobAgreements
