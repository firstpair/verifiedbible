import Bible.Catalog
import VerifiedTalmud.ScorpionTailInTheRiverOfFire
import VerifiedTalmud.AshIsTheLambsTail

namespace Bible.SkyAndSea

def words (k : Catalog.Entry) :=
    if k = Catalog.orion then "כסיל" else if k = Catalog.pleiades then "כימה"
    else if k = Catalog.mazzaroth then "מזרות" else if k = Catalog.bear then "עיש" else ""

/-! Job.9.9 Job.38.31 Amo.5.8 | orion pleiades | In which order do the two names occur in the Hebrew lists?
After Ash the opening list in Job has Kesil followed by Kimah. The question from the whirlwind and the appeal in Amos both put Kimah first. The proof removes the conjunction from the pair and keeps each passage’s order. -/
theorem order :
    let first := [Catalog.orion,Catalog.pleiades]
    let second := [Catalog.pleiades,Catalog.orion]
    first.map words = ["כסיל","כימה"] ∧
      second.map words = ["כימה","כסיל"] ∧ first.reverse = second ∧ first ≠ second := by
  decide

/-! Job.38.31 | pleiades orion | Does the discussion preserve the order of binding and loosening?
The first question pairs binding with Kimah. The verb about releasing follows Kesil at the close. The discussion keeps those two names in place and distinguishes a sting with the tail in the river from one without it. -/
theorem bonds (inRiver : Bool) :
    ((Talmud.ScorpionTailInTheRiverOfFire.words.drop 25).take 3 =
         ["התקשר","מעדנות",words Catalog.pleiades] ∧
       (Talmud.ScorpionTailInTheRiverOfFire.words.drop 30).take 2 = [words Catalog.orion,"תפתח"] ∧
       Talmud.ScorpionTailInTheRiverOfFire.survives inRiver true = true) ↔ inRiver = true := by
  rw [(Talmud.ScorpionTailInTheRiverOfFire.textualCase inRiver).2]
  cases inRiver <;> decide

/-! Job.9.9 Job.38.32 | bear mazzaroth | Which words about the children are quoted in the discussion of Ash?
Job first uses the shorter form Ash. The later question names Mazzaroth and Ayish. The cited clause begins with Ayish and the conjunction. The title Bear in the index reflects one identification. The proof compares spellings without deciding which stars are meant. -/
theorem children (tail : Bool) :
    ((Talmud.AshIsTheLambsTail.words.drop 25).take 4 =
        ["ו" ++ words Catalog.bear,"על","בניה","תנחם"] ∧
      words Catalog.mazzaroth ∉ (Talmud.AshIsTheLambsTail.words.drop 25).take 4 ∧
      Talmud.AshIsTheLambsTail.preferredReading tail true = true) ↔ tail = true := by
  obtain ⟨yes,no⟩ := (Talmud.AshIsTheLambsTail.textualCase true).2
  cases tail
  · rw [no]
    decide
  · rw [yes]
    decide

/-! Job.38.31 Amo.5.8 | pleiades orion | How much intervenes between the constellations and the call to the waters of the sea in Amos?
The closing name in the first pair is followed by a description of light and darkness. The next six words mark the two reversals before the participle introducing the call to the waters. -/
theorem transitions :
    let line := ["עשה", words Catalog.pleiades, "ו" ++ words Catalog.orion, "והפך", "לבקר", "צלמות",
        "ויום","לילה","החשיך","הקורא","למי","הים"]
    line[2]? = some "וכסיל" ∧ (line.drop 3).take 6 =
      ["והפך","לבקר","צלמות","ויום","לילה","החשיך"] ∧
      line.drop 9 = ["הקורא","למי","הים"] := by
  decide

end Bible.SkyAndSea
