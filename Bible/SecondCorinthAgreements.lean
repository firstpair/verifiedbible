import Bible.Catalog
import VerifiedTalmud.OathOfAWifeAgainstOneWitness
import VerifiedTalmud.OneWitnessInference
import VerifiedTalmud.LashesForConspiringWitnesses
import VerifiedTalmud.LashesInPlaceOfDeath
import VerifiedTalmud.InclinationNamesByProphets
import VerifiedTalmud.BenZomaBetweenTheWaters
import VerifiedTalmud.BlessingOfTheRighteousCurseOfTheWicked
import VerifiedTalmud.AbbahuRainAndGrowth
import VerifiedTalmud.CupOfBlessingForTheGenerous
import VerifiedTalmud.CityOfTheSunAndTheExiles
import VerifiedTalmud.PilgrimageBannedAndAnOrdainedTime

namespace Bible.SecondCorinthAgreements

open Talmud

/-! 2Co.3.3 Ezk.36.26 | isaiah ezekiel | Who gives the name “stone” in the comparison with the heart of flesh?
Paul describes writing on hearts of flesh. Ezekiel contrasts flesh with stone, and Sukkah 52a uses that same verse in a list of names for the inclination. Its wording ties stone to Ezekiel, with Isaiah's stumbling block before it. The proof checks both imported person keys and the exact three words about stone. -/
theorem stone (phrase : List String) :
    InclinationNamesByProphets.inPassage Catalog.isaiah = true ∧ InclinationNamesByProphets.inPassage Catalog.ezekiel = true ∧ (InclinationNamesByProphets.words.drop 47).take 3 = phrase ↔ phrase = ["יחזקאל","קראו","אבן"] := by
  have h := (InclinationNamesByProphets.consequence 3).1
  have a : InclinationNamesByProphets.inPassage Catalog.isaiah = true := h.2.1
  have b : InclinationNamesByProphets.inPassage Catalog.ezekiel = true := h.2.2.1
  rw [a,b,h.2.2.2.2.1]
  simp [eq_comm]

/-! 2Co.4.6 Gen.1.2 Gen.1.3 Gen.1.4 Gen.1.5 Gen.1.6 Gen.1.7 Gen.1.8 | jesus | How does the order of the waters frame the command for light?
Paul recalls the command for light out of darkness. In Genesis the hovering over the waters precedes that command, while division of the waters belongs to day two. Chagigah 15a notices the difference in days in considering a proposed distance between the waters. With light on the day of hovering, division comes one day after that light. -/
theorem waters (hover light division gap : Nat)
    (dayOne : hover = 1)
    (lightDay : light = hover)
    (next : division = 2) : division = light + gap ↔ gap = 1 := by
  have h := (BenZomaBetweenTheWaters.consequence hover division).2 dayOne next
  omega

/-! 2Co.4.6 Gen.1.3 Gen.1.4 | jesus | What minimum does the Yoma comparison with the goodness of light require?
Paul uses the command for light to describe knowledge of divine glory. Yoma 38b discusses the following description of light as good and applies it to a righteous person. Its imported creation test with the goodness condition fixed draws the line at one person. This is a comparison of uses of the adjacent lines in Genesis. -/
theorem light (n : Nat) : BlessingOfTheRighteousCurseOfTheWicked.worldCreated n true = true ↔ 0 < n := by
  cases n with
  | zero => rw [(BlessingOfTheRighteousCurseOfTheWicked.consequence 0).2.2]
            decide
  | succ k => rw [(BlessingOfTheRighteousCurseOfTheWicked.consequence k).2.1]
              simp

/-! 2Co.6.1 2Co.6.2 Isa.49.8 |  | Which time is associated with Isaiah’s favorable hearing in Sanhedrin?
Paul applies the accepted time to the present. Sanhedrin 102a contrasts an appointed time for good, illustrated by Isaiah, with one for calamity. With the appointed-time flag fixed, the imported classification gives the good case the first value and the calamity case twice that value. -/
theorem occasion (good calamity : Nat) :
    PilgrimageBannedAndAnOrdainedTime.ordained true true = good ∧ PilgrimageBannedAndAnOrdainedTime.ordained false true = calamity ↔ good = 1 ∧ calamity = 2 * good := by
  have h := PilgrimageBannedAndAnOrdainedTime.consequence.2
  rw [h.1,h.2.1]
  omega

/-! 2Co.6.18 Isa.43.6 |  | How is the pair of sons and daughters used in the account of the exiles?
Paul uses the two terms in an inclusive promise. Menachot 110a applies Isaiah's language to groups of exiles. For those in Babylon the imported comparison with sons holds exactly in the case of settled minds. This distinction belongs to that discussion and places no further condition on the letter's promise. -/
theorem sons (settled : Bool) : CityOfTheSunAndTheExiles.likeSons true settled = true ↔ settled = true := by
  have h := (CityOfTheSunAndTheExiles.consequence true).2
  cases settled
  · rw [h.2]
  · rw [h.1]

/-! 2Co.9.6 2Co.9.7 2Co.9.8 2Co.9.9 Pro.22.9 |  | Which condition does the cup of blessing comparison add to the description of giving?
Paul commends cheerful giving, and Proverbs links generosity with distributing bread. Sotah 38b uses the verse in its rule about the cup of blessing. Fix the case where the cup is given. In that case the model accepts the leader precisely when the person is generous. -/
theorem generous (generous : Bool) :
    CupOfBlessingForTheGenerous.leadsGrace generous true = true ↔ generous = true := by
  have h := (CupOfBlessingForTheGenerous.textualCase true).2
  cases generous
  · rw [h.1]
  · rw [h.2]

/-! 2Co.9.10 Isa.55.10 |  | In what order do the verbs about rain precede the seed and bread in Isaiah?
Paul recalls seed for the sower and bread to eat. Taanit 6b reads the earlier verbs in Isaiah from the descent of rain to the growth of the crop. The imported proof fixes a strictly ordered sequence with four entries. Both introductory comments occur before every position in that sequence. -/
theorem rain (n : Nat) :
    AbbahuRainAndGrowth.phases.Pairwise (· < ·) ∧ AbbahuRainAndGrowth.phases.length = n ∧ AbbahuRainAndGrowth.phases.all (fun i => 7 < i && 16 < i) = true ↔ n = 4 := by
  have h := AbbahuRainAndGrowth.textualCase.2
  rw [h.2,AbbahuRainAndGrowth.consequence.2]
  exact ⟨fun p => p.2.1.symm,fun e => ⟨h.1,e.symm,rfl⟩⟩

/-! 2Co.11.24 Deu.25.2 Deu.25.3 | judah | How does the rounding rule in Sanhedrin compare with forty less one?
Deuteronomy caps the number at forty. The letter describes receiving one fewer. Sanhedrin 10a uses a model which rounds the estimate down to a multiple of three. Its checked example at twenty gives eighteen. At the cap the same function yields thirty-nine. Agreement on this number does not establish the procedure at any of the five events. -/
theorem forty (single total : Nat) :
    LashesInPlaceOfDeath.lashesGiven 20 = 18 ∧ LashesInPlaceOfDeath.lashesGiven 40 = single ∧ total = 5 * single ↔ single = 39 ∧ total = 195 := by
  have small := (LashesInPlaceOfDeath.consequence 20).2 rfl
  have cap : LashesInPlaceOfDeath.lashesGiven 40 = 39 := by decide
  rw [small,cap]
  omega

/-! 2Co.11.24 2Co.13.1 Deu.19.15 Deu.19.16 Deu.19.18 Deu.19.19 Deu.25.2 |  | Why does a count of lashes not by itself answer a question about witnesses?
Paul mentions both receiving lashes and the minimum witnesses. Makkot 2b brings the adjacent laws into a question about conspiring witnesses. In the imported general rule the absence of an action prevents that rule from yielding lashes. This describes a test within the discussion, not a classification of Paul's own case. -/
theorem falseWitness (action : Bool) : LashesForConspiringWitnesses.lashes action = true ↔ action = true := by
  have h := (LashesForConspiringWitnesses.consequence action).2
  cases action <;> simp_all

/-! 2Co.13.1 Deu.19.15 |  | What does importing the count of two do to a proposed one-witness inference?
Paul quotes the Deuteronomy rule. Sotah 3b considers an inference from a later to an earlier stage and tests it against the verse. With the earlier count set by the comparison to two, a single witness cannot supply the count. The proposed inference and the numerical check are kept distinct. -/
theorem threshold (later : Bool)
    (sourceCount count : Nat)
    (pair : sourceCount = 2)
    (transfer : count = sourceCount) :
    OneWitnessInference.earlierByOne later = true ∧ 1 < count ↔ later = true := by
  have h := (OneWitnessInference.consequence sourceCount count).2 pair transfer
  rw [(OneWitnessInference.textualCase later).2]
  exact ⟨And.left,fun l => ⟨l,h⟩⟩

/-! 2Co.13.1 Deu.19.15 |  | Can a discussion of a single witness turn on further facts about the oath?
The letter quotes the ordinary rule of witnesses. Ketubot 87b applies the same verse in a discussion of a wife's collection claim. Its model excludes a Torah oath both when she swears to collect and when the denial is about liened land. Neither disqualification can be dropped from the affirmative test. -/
theorem oath (collect land : Bool) :
    OathOfAWifeAgainstOneWitness.torahOathPossible collect land = true ↔ collect = false ∧ land = false := by
  cases collect
  · cases land
    · rw [(OathOfAWifeAgainstOneWitness.consequence true).2.1]
      decide
    · rw [(OathOfAWifeAgainstOneWitness.textualCase true false).2.2]
      decide
  · rw [(OathOfAWifeAgainstOneWitness.consequence land).2.2]
    simp

end Bible.SecondCorinthAgreements
