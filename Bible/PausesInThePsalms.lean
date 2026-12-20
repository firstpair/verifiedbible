import Bible.Catalog
import VerifiedTalmud.NearInMouthAndHeart
import VerifiedTalmud.LeviNinePrayerHours
import VerifiedTalmud.DaughterOfTheSonInBenjamin

namespace Bible.PausesInThePsalms

def cue (key : Catalog.Entry) : String :=
    if key = Catalog.selah then "סלה" else if key = Catalog.higgaion then "הגיון" else ""

def marks (key : Catalog.Entry) : List (Nat × List Nat) :=
    if key = Catalog.selah then
      [(3,[3,5,9]),(4,[3,5]),(7,[6]),(9,[17,21]),(19,[4]),(20,[3]),
     (23,[6,10]),(31,[4,5,7]),(38,[6,12]),(43,[9]),(45,[4,8,12]),(46,[5]),
     (47,[9]),(48,[14,16]),(49,[6]),(51,[5,7]),(53,[5]),(54,[8,20]),
     (56,[4,7]),(58,[6,14]),(59,[6]),(60,[5]),(61,[5,9]),(65,[4,7,15]),
     (66,[2,5]),(67,[8,20,33]),(74,[4]),(75,[4,10]),(76,[4,10,16]),(80,[8]),
     (81,[2]),(82,[9]),(83,[5,9]),(84,[3]),(86,[3,6]),(87,[8,11]),
     (88,[5,38,46,49]),(139,[4,6,9]),(142,[6])]
    else if key = Catalog.higgaion then [(9,[17])] else []

def sites (key : Catalog.Entry) : List (Nat × Nat) :=
    (marks key).flatMap fun (psalm, vs) => vs.map (psalm, ·)

def perBook (key : Catalog.Entry) : List Nat :=
    [(1,40),(41,71),(72,88),(89,105),(106,150)].map fun (lo, hi) =>
      ((sites key).filter fun (p,_) => lo ≤ p && p ≤ hi).length

/-! Psa.3.3 Psa.3.5 Psa.3.9 Psa.4.3 Psa.4.5 Psa.7.6 Psa.9.17 Psa.9.21 Psa.19.4 Psa.20.3 Psa.23.6 Psa.23.10 Psa.31.4 Psa.31.5 Psa.31.7 Psa.38.6 Psa.38.12 Psa.43.9 Psa.45.4 Psa.45.8 Psa.45.12 Psa.46.5 Psa.47.9 Psa.48.14 Psa.48.16 Psa.49.6 Psa.51.5 Psa.51.7 Psa.53.5 Psa.54.8 Psa.54.20 Psa.56.4 Psa.56.7 Psa.58.6 Psa.58.14 Psa.59.6 Psa.60.5 Psa.61.5 Psa.61.9 Psa.65.4 Psa.65.7 Psa.65.15 Psa.66.2 Psa.66.5 Psa.67.8 Psa.67.20 Psa.67.33 Psa.74.4 Psa.75.4 Psa.75.10 Psa.76.4 Psa.76.10 Psa.76.16 Psa.80.8 Psa.81.2 Psa.82.9 Psa.83.5 Psa.83.9 Psa.84.3 Psa.86.3 Psa.86.6 Psa.87.8 Psa.87.11 Psa.88.5 Psa.88.38 Psa.88.46 Psa.88.49 Psa.139.4 Psa.139.6 Psa.139.9 Psa.142.6 | selah | How are the seventy-one occurrences of Selah distributed across the five books of the Psalms?
The address list follows the Hebrew word in the reader and uses the corresponding Douay lines. Douay leaves the marker unprinted. The first three books account for sixty-seven occurrences. None occurs in the fourth, and the last four are in two psalms of the fifth. -/
theorem fiveBooks :
    (marks Catalog.selah).length = 39 ∧ (sites Catalog.selah).length = 71 ∧
    perBook Catalog.selah = [17,30,20,0,4] ∧
    ((marks Catalog.selah).filter fun (_, vs) => vs.length ≥ 4) = [(88,[5,38,46,49])] := by
  decide

/-! Psa.9.17 Psa.9.21 | higgaion selah | Which of the two directions follows the other in Hebrew Psalm 9?
The first passage ends with Higgaion and Selah in that order. The second has Selah alone. In the compiled Psalter the joined Douay chapter continues where Hebrew Psalm 10 begins. -/
theorem together :
    sites Catalog.higgaion = [(9,17)] ∧ (9,17) ∈ sites Catalog.selah ∧
    (9,21) ∈ sites Catalog.selah ∧ (9,21) ∉ sites Catalog.higgaion ∧
    [Catalog.higgaion,Catalog.selah].map cue = ["הגיון","סלה"] := by
  decide

/-! Psa.20.3 Deu.30.14 | selah | Which word closes the interpretation of the king’s desire?
The psalm pairs the heart’s desire with the expression of the lips. Rava’s reading in the discussion of mouth and heart repeats the ending through Selah. The proof checks the last word and then the effect of granting the case in which the lips have spoken. -/
theorem lips (desire : Bool) :
    (Talmud.NearInMouthAndHeart.words.drop 42 |> List.take 6).getLast? = some (cue Catalog.selah) ∧
    Talmud.NearInMouthAndHeart.granted true desire = true ↔ desire = true := by
  obtain ⟨⟨_,_,words⟩,_,said⟩ := Talmud.NearInMouthAndHeart.consequence desire
  rw [words,said]
  simp [cue]

/-! Psa.54.20 Psa.56.4 | selah | Does Selah always end the Hebrew line?
Psalm 55 continues after Selah with the absence of change. In 57 the next clause tells of mercy and truth. The corresponding Douay passages have two clauses with no printed Selah. The check locates the first word after each mark in these Hebrew excerpts. -/
theorem inside :
    let a := ["קדם","סלה","אשר","אין","חליפות"]
    let b := ["שאפי","סלה","ישלח","אלהים"]
    (a.dropWhile (· != cue Catalog.selah)).drop 1 = ["אשר","אין","חליפות"] ∧
    (b.dropWhile (· != cue Catalog.selah)).drop 1 = ["ישלח","אלהים"] := by
  decide

/-! Psa.54.20 | selah | Does the clause after Selah force the son and student tests to agree?
The discussion gives two readings of the word for changes or successors. In its test case the person leaves a student and no son. Switching the test changes the answer, while the words following the marker stay fixed. -/
theorem successor (studentView : Bool) :
    ((54,20) ∈ sites Catalog.selah ∧
      Talmud.DaughterOfTheSonInBenjamin.lacksSuccessor false true studentView = true) ↔
      studentView = false := by
  obtain ⟨absent,present⟩ := Talmud.DaughterOfTheSonInBenjamin.consequence.2
  have h : (54,20) ∈ sites Catalog.selah := by decide
  cases studentView <;> simp only [h,absent,present] <;> decide

/-! Psa.83.5 | selah | In the reading about dwelling in the house, which prayer duration accounts for nine hours?
The Hebrew verse beginning with the blessing on those who dwell ends in Selah. The cited discussion counts an hour before and after each of three prayers. The time assigned to prayer itself is then determined. -/
theorem hours (d : Nat) :
    ((83,5) ∈ sites Catalog.selah ∧ Talmud.LeviNinePrayerHours.hours 3 d = 9) ↔ d = 1 := by
  rw [show (83,5) ∈ sites Catalog.selah ↔ True by decide, true_and]
  exact (Talmud.LeviNinePrayerHours.consequence d).2

/-! Psa.45.4 Psa.61.5 Psa.80.8 Psa.87.8 Psa.142.6 | selah | Which of the five water passages with Selah occur before the song of the vineyard?
Roaring waters and the image of thirst precede Psalm 79. Testing at the waters, the weight of waves and the comparison to dry earth follow it. The tally uses the water index’s English addresses and the Hebrew marker. -/
theorem water :
    let water : List (Nat × Nat) := [(45,4),(61,5),(80,8),(87,8),(142,6)]
    water.all (fun v => (sites Catalog.selah).contains v) = true ∧
    water.partition (fun v => v.1 < 79) = ([(45,4),(61,5)],[(80,8),(87,8),(142,6)]) := by
  decide

/-! Hab.3.3 Hab.3.9 Hab.3.13 Psa.76.16 Psa.76.17 | selah | Does the marker precede a water image in both the prayer and the psalm?
In Habacuc the bow and the rivers occupy one verse, with Selah before the rivers. The psalm closes the redemption of Jacob and Joseph with Selah. The waters see God in the following verse. The two sequences cross different verse boundaries. -/
theorem rivers :
    let prayer := ["עריה","תעור","קשתך","שבעות","מטות","אמר","סלה","נהרות","תבקע","ארץ"]
    let psalm := ["גאלת","בזרוע","עמך","בני","יעקב","ויוסף","סלה"]
    (prayer.dropWhile (· != cue Catalog.selah)).drop 1 = ["נהרות","תבקע","ארץ"] ∧
    psalm.getLast? = some (cue Catalog.selah) ∧ (76,16) ∈ sites Catalog.selah ∧ (76,17) ∉ sites Catalog.selah := by
  decide

/-! Hab.3.3 Hab.3.9 Hab.3.13 Psa.54.20 Psa.56.4 | selah | Which of the three passages in Habacuc continues after Selah?
The third marker comes after the final word about the neck. The first two introduce language about heaven and rivers. In the two psalm passages words remain after the marker as well. -/
theorem continuations :
    let lines := [["פארן","סלה","כסה","שמים"], ["אמר","סלה","נהרות","תבקע"],
                 ["עד","צואר","סלה"], ["קדם","סלה","אשר"], ["שאפי","סלה","ישלח"]]
    (lines.map fun line => (line.dropWhile (· != cue Catalog.selah))[1]?) =
      [some "כסה",some "נהרות",none,some "אשר",some "ישלח"] := by
  decide

end Bible.PausesInThePsalms
