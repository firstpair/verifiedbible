import Bible.Catalog
import VerifiedTalmud.WhenTheDispatcherIsImpure
import VerifiedTalmud.ScapegoatsAlikeAndTheMajority

namespace Bible.LotOfTheGoat

def phrase (k : Catalog.Entry) := if k = Catalog.azazel then "לעזאזל" else ""

/-! Lev.16.7 Lev.16.8 Lev.16.10 Lev.16.26 | azazel | Why do three indexed references yield four occurrences in Hebrew?
One occurrence marks the lot. In the next line the designation appears when the lot falls and again when the animal is sent away. The fourth occurrence identifies the person who must wash. This count does not require choosing a referent for Azazel. -/
theorem threeLines :
    let lines := [["גורל","אחד","ליהוה","וגורל","אחד","לעזאזל"],
        ["והשעיר","אשר","עלה","עליו","הגורל","לעזאזל","יעמד","חי","לפני","יהוה","לכפר","עליו","לשלח","אתו","לעזאזל","המדברה"],
        ["והמשלח","את","השעיר","לעזאזל","יכבס","בגדיו"]]
    lines.map (fun l => l.count (phrase Catalog.azazel)) = [1,2,1] ∧
      lines.flatten.count (phrase Catalog.azazel) = 4 := by
  decide

/-! Lev.16.7 Lev.16.8 Lev.16.9 Lev.16.10 | azazel | Does a matched pair require identical lots?
The imported comparison requires likeness and equal value of the animals. The text assigns one lot for the Lord and the other for Azazel. Distinct assignments are compatible with a matched pair. -/
theorem lots (look value : Bool) :
    Talmud.ScapegoatsAlikeAndTheMajority.equalPair look value = true ∧
      "ליהוה" ≠ phrase Catalog.azazel ↔ look = true ∧ value = true := by
  rw [(Talmud.ScapegoatsAlikeAndTheMajority.consequence look value).2,
      and_iff_left (by decide : "ליהוה" ≠ phrase Catalog.azazel)]

/-! Lev.16.10 Lev.16.26 | azazel | At what stage do all three views agree about the garments of the dispatcher?
In the discussion, leaving the city wall, reaching the cliff and pushing the animal over are stages two, three and four. The last threshold suffices for the earlier two. Combining the three therefore gives the last one. The verse supplies the instruction to wash clothes and body. -/
theorem dispatcher (stage : Nat) :
    ((Talmud.WhenTheDispatcherIsImpure.paragraph12.drop 14).take 4 =
        ["והמשלח","את","השעיר",phrase Catalog.azazel] ∧
      Talmud.WhenTheDispatcherIsImpure.garmentsImpure stage 2 ∧
      Talmud.WhenTheDispatcherIsImpure.garmentsImpure stage 3 ∧
      Talmud.WhenTheDispatcherIsImpure.garmentsImpure stage 4) ↔ 4 ≤ stage := by
  constructor
  · exact fun h => h.2.2.2
  · intro finalStage
    obtain ⟨third,second⟩ := (Talmud.WhenTheDispatcherIsImpure.consequence stage).2 finalStage
    exact ⟨by decide,second,third,finalStage⟩

/-! Lev.16.26 | azazel | What must precede return to camp when the two washing times differ?
The verse mentions both washings before reentry. Even when no order between them is assumed, reentry must be later than the later of the two times. -/
theorem returnToCamp (washedClothes washedBody returnAt : Catalog.Entry → Nat) :
    washedClothes Catalog.azazel < returnAt Catalog.azazel ∧ washedBody Catalog.azazel < returnAt Catalog.azazel ↔
      max (washedClothes Catalog.azazel) (washedBody Catalog.azazel) < returnAt Catalog.azazel := by
  omega

end Bible.LotOfTheGoat
