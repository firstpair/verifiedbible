import Bible.Catalog
import VerifiedTalmud.BezalelJoinedTheLetters
import VerifiedTalmud.FourAcquisitions
import VerifiedTalmud.JobsGoatsKillWolves
import VerifiedTalmud.TorahAndRepentanceBeforeTheWorld
import VerifiedTalmud.WisdomWealthAndPrayer

namespace Bible.WisdomAndGifts

open Talmud

/-! Pro.3.19 Pro.3.20 Exo.35.30 Exo.35.31 | bezalel | Which of the three gifts of Beseleel is supplied by the verse about the depths?
Berakhot 55a traces wisdom and understanding to the earth and heavens. The next Hebrew verse starts with בדעתו, “by his knowledge”. The Douay text repeats “wisdom” here. In the three-gift reading, the third gift is still required when the first two are present. -/
theorem threeGifts (wisdom understanding knowledge : Bool) :
    (BezalelJoinedTheLetters.inPassage Catalog.bezalel = true ∧
      BezalelJoinedTheLetters.words[42]? = some "בדעתו" ∧
      BezalelJoinedTheLetters.joinsLetters wisdom understanding knowledge = true) ↔
    wisdom = true ∧ understanding = true ∧ knowledge = true := by
  have b : BezalelJoinedTheLetters.inPassage Catalog.bezalel = true := (BezalelJoinedTheLetters.consequence knowledge).1.2.2.1
  have k : BezalelJoinedTheLetters.words[42]? = some "בדעתו" := rfl
  rw [b,k]
  cases knowledge
  · rw [(BezalelJoinedTheLetters.textualCase _ _).2]
    simp
  · cases wisdom <;> cases understanding
    · decide
    · decide
    · decide
    · rw [(BezalelJoinedTheLetters.consequence true).2]
      decide

/-! Pro.8.22 Gen.14.19 Psa.77.54 Exo.15.16 |  | How can heaven and earth both occur in a list of four acquisitions?
Pesachim 87b counts the Torah, the pair heaven and earth, the sanctuary and Israel. Once the other three entries are counted, the count of four forces the pair to occupy one slot. The Torah citation matches the one used to put Torah before creation in Nedarim 39b. -/
theorem acquisitions (pair : Nat)
    (q : List String) :
    (FourAcquisitions.acquisitions 1 pair 1 1 = 4 ∧
      (FourAcquisitions.paragraph6.drop 7).take 4 = q ∧
      (TorahAndRepentanceBeforeTheWorld.words.drop 5).take 4 = q) ↔
    pair = 1 ∧ q = ["ה'","קנני","ראשית","דרכו"] := by
  have e : (FourAcquisitions.paragraph6.drop 7).take 4 = ["ה'","קנני","ראשית","דרכו"] := rfl
  rw [e,(TorahAndRepentanceBeforeTheWorld.textualCase true).1]
  constructor
  · rintro ⟨n,_,h⟩
    unfold FourAcquisitions.acquisitions at n
    exact ⟨by omega,h.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨FourAcquisitions.consequence.2,rfl,rfl⟩

/-! Job.1.10 Job.1.11 Job.1.12 | job | Does the exception made for Job’s body extend to his herd?
The permission in the first trial concerns Job’s property and expressly spares his person. Bava Batra 15b tells an extraordinary story about his goats and wolves. Whether or not that reversal holds, it does not change the permission concerning the herd. -/
theorem herd (reversal body : Bool) :
    (JobsGoatsKillWolves.inPassage Catalog.job = true ∧
      JobsGoatsKillWolves.satanMayTouch true body = true ∧
      JobsGoatsKillWolves.goatsKillWolves true reversal = true) ↔
    body = false ∧ reversal = true := by
  have h := JobsGoatsKillWolves.textualCase reversal
  have j : JobsGoatsKillWolves.inPassage Catalog.job = true := h.1.2.1
  rw [j,h.2.1]
  cases body
  · rw [(JobsGoatsKillWolves.consequence true).2.2]
    simp
  · rw [(JobsGoatsKillWolves.consequence true).2.1]
    simp

/-! Pro.2.3 Pro.2.4 Pro.2.5 Pro.2.6 |  | Can either asking or seeking alone yield wisdom in the discussion of this verse?
The passage moves from calling for wisdom and digging for treasure to the Lord who gives wisdom. Niddah 70b uses the king’s table to explain the need for prayer alongside effort. Among proposed pairs of actions the model accepts exactly those with both. -/
theorem seeking (plans : List (Bool × Bool)) :
    (∃ p ∈ plans, WisdomWealthAndPrayer.attains p.1 p.2 = true) ↔ (true,true) ∈ plans := by
  constructor
  · rintro ⟨⟨e,p⟩,m,h⟩
    change WisdomWealthAndPrayer.attains e p = true at h
    cases p
    · rw [(WisdomWealthAndPrayer.textualCase e).2] at h
      contradiction
    · cases e
      · rw [(WisdomWealthAndPrayer.consequence true).2.1] at h
        contradiction
      · exact m
  · exact fun h => ⟨(true,true),h,(WisdomWealthAndPrayer.consequence true).2.2⟩

end Bible.WisdomAndGifts
