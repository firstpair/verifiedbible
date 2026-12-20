import Bible.Catalog
import VerifiedTalmud.JehoiakimHearsLamentations
import VerifiedTalmud.RendingForTheBurnedScroll
import VerifiedTalmud.TwoLamentationsGlosses
import VerifiedTalmud.JerusalemAndSodom
import VerifiedTalmud.ThreeOverWhomGodWeeps
import VerifiedTalmud.EightyThousandTrumpetsOfBeitar
import VerifiedTalmud.SpiesSpokeBeforeTheySaw
import VerifiedTalmud.NamesOfTheWickedRot
import VerifiedTalmud.ElamAndBabylonLearning
import VerifiedTalmud.ElazarGatesOfTears
import VerifiedTalmud.EleazarGatesOfTears
import VerifiedTalmud.SabbathEveWashing
import VerifiedTalmud.BowedToTheImageOnlyOutwardly
import VerifiedTalmud.InclinationInTheHourOfMourning
import VerifiedTalmud.EyesDownHeartUp
import VerifiedTalmud.NoBloodInTheYearsOfFamine
import VerifiedTalmud.JeremiahAndTheWolves
import VerifiedTalmud.EldersCeasedFromTheGate

namespace Bible.LamentAgreements
open Talmud

/-! Lam.1.1 Lam.1.2 Lam.1.3 Lam.1.4 | jeremiah jehoiakim | How many replies does the king give before the fifth verse?
The account pairs each of the four opening verses with the same assertion of kingship. Count one reading and one reply per exchange. -/
theorem replies (r : Nat) :
    4 + r = 8 ↔ r = 4 := by
  exact ⟨by omega, (JehoiakimHearsLamentations.consequence 4 r).2 rfl⟩

/-! Lam.1.5 Jer.36.24 | jehoiakim jeremiah | What if the news was already known?
When the fifth verse turns to the adversaries, the story reaches the burning of the scroll. Remove the novelty of the news and test the independent ground for tearing garments. -/
theorem scroll (burned : Bool) :
    RendingForTheBurnedScroll.mustRend burned false = true ↔ burned = true := by
  cases burned
  · rw [RendingForTheBurnedScroll.consequence.2.1]
  · rw [RendingForTheBurnedScroll.consequence.2.2]

/-! Lam.1.10 | jerusalem | Which gloss comes after the later citation?
The discussion places two interpretations around a second quotation. Filter the recorded word positions to identify the teacher whose example follows it. -/
theorem gloss (p : Person) :
    p ∈ (TwoLamentationsGlosses.readings.filter fun x => x.2 > 56).map Prod.fst ↔ p = Talmud.Catalog.«rav» := by
  rw [TwoLamentationsGlosses.textualCase.2]
  simp

/-! Lam.1.13 Lam.4.10 Lam.4.6 Ezk.16.49 | jerusalem sodom | Why does the comparison with Sodom raise a question of partiality?
The lament ranks the offenses unequally. The reply introduces a further measure in Jerusalem. Given the ranking, test what removes the objection within this interpretation. -/
theorem cities (offence : Catalog.Entry → Nat)
    (rank : offence Catalog.sodom < offence Catalog.jerusalem) (extra : Bool) :
    (offence Catalog.jerusalem ≠ offence Catalog.sodom ∧
      JerusalemAndSodom.favoritism extra = false) ↔ extra = true := by
  rw [(JerusalemAndSodom.consequence extra).2]
  exact ⟨And.right, fun h => ⟨(JerusalemAndSodom.textualCase _ _).2 rank,h⟩⟩

/-! Lam.2.1 | jerusalem | What gives the fall its magnitude?
The verse sets heaven and earth together. The comparison in the discussion needs both a high starting point and a deep destination. With the height fixed, vary the destination. -/
theorem fall (deep : Bool) :
    ThreeOverWhomGodWeeps.greatFall true deep = true ↔ deep = true := by
  rw [(ThreeOverWhomGodWeeps.consequence true deep).2]
  simp

/-! Lam.2.3 | jerusalem | What is the unit in the account of Beitar?
The discussion invokes the cutting off of a horn in the lament. The number in its account is expressed in thousands. Convert the reported number without treating it as a count supplied by the verse. -/
theorem thousands (n : Nat) :
    EightyThousandTrumpetsOfBeitar.officers n = 80000 ↔ n = 80 := by
  constructor
  · unfold EightyThousandTrumpetsOfBeitar.officers
    omega
  · rintro rfl
    exact EightyThousandTrumpetsOfBeitar.consequence.2

/-! Lam.2.16 Lam.2.17 | jerusalem | Why does the mouth come before the eye?
The discussion reads pe before ayin as speaking before seeing. Compare the initial letters of these two lines with their usual alphabetic ranks. -/
theorem letters (mouthFirst : Bool) :
    SpiesSpokeBeforeTheySaw.alphabetical (if mouthFirst then 17 else 16) (if mouthFirst then 16 else 17) = false ↔ mouthFirst = true := by
  cases mouthFirst
  · change SpiesSpokeBeforeTheySaw.alphabetical 16 17 = false ↔ false = true
    rw [SpiesSpokeBeforeTheySaw.textualCase.2.2]
    decide
  · exact iff_of_true SpiesSpokeBeforeTheySaw.textualCase.2.1 rfl

/-! Lam.2.20 | jerusalem | How can one example challenge a rule about names?
Ravina introduces Doeg ben Yosef as a counterexample to a general claim about names falling out of use. Keep the disputed category fixed and vary the evidence of reuse. -/
theorem reuse (exampleFound : Bool) :
    NamesOfTheWickedRot.nameUsed true exampleFound = true ↔ exampleFound = true := by
  cases exampleFound
  · rw [(NamesOfTheWickedRot.textualCase false).2.1]
  · decide

/-! Lam.3.6 Sng.8.8 |  | What distinguishes acquiring learning from passing it on?
The discussion closes with the image of darkness in Lamentations. Its preceding comparison of Elam distinguishes the opportunity to learn from the opportunity to teach. -/
theorem learning (taught : Bool) :
    ElamAndBabylonLearning.elamLike true taught = true ↔ taught = false := by
  rw [(ElamAndBabylonLearning.textualCase true taught).2]
  simp

/-! Lam.3.8 Lam.3.48 Lam.3.49 | jerusalem | Do both accounts leave the gates of tears open?
The prayer is obstructed in verse 8. Two discussions contrast tears with prayer. One says tear in the singular and the other uses the plural. In both, the third occurrence of the verb for closing is negated. Word positions start at zero. -/
theorem tears (i : Nat) :
    i ∈ ElazarGatesOfTears.hits.filter (fun k => ElazarGatesOfTears.letters (ElazarGatesOfTears.words.getD (k-1) "") == ElazarGatesOfTears.letters "לא") ↔
    (ElazarGatesOfTears.words.drop 23).take 4 = ["שערי","דמעה","לא","ננעלו"] ∧
    i = EleazarGatesOfTears.hits.getLast?.getD 0 ∧
      (EleazarGatesOfTears.words.drop 23).take 4 = ["שערי","דמעות","לא","ננעלו"] := by
  rw [ElazarGatesOfTears.textualCase.1.2.2.2, ElazarGatesOfTears.textualCase.2.2, EleazarGatesOfTears.textualCase.2.2, EleazarGatesOfTears.textualCase.1.2.2]
  simp

/-! Lam.3.17 |  | What belongs to the account of lost comforts?
The discussion distinguishes three parts washed before the Sabbath from two comforts named in interpreting the loss of well-being. Count the fine bed and its bedding as one item. -/
theorem comforts (n : Nat) :
    n = 3 + 2 ↔ n = (1+1+1) + (1+1) := by
  have a := (SabbathEveWashing.textualCase 1 1 1).2 rfl rfl rfl
  have b := (SabbathEveWashing.consequence 1 1).2 rfl rfl
  exact (congrArg (fun k => n = k) ((congrArg (· + 2) a.symm).trans (congrArg (3 + ·) b.symm))).to_iff

/-! Lam.3.33 |  | What changes when the act is outward only?
The discussion reads the verse about affliction from the heart alongside an outward act of submission. In its analogy the outward appearance alone does not bring the threatened outcome. -/
theorem outward (inner : Bool) :
    BowedToTheImageOnlyOutwardly.destroyed true inner = true ↔ inner = true := by
  cases inner
  · rw [(BowedToTheImageOnlyOutwardly.consequence true).2.1]
  · rw [(BowedToTheImageOnlyOutwardly.consequence true).2.2]

/-! Lam.3.39 |  | Does acute mourning change the concern about wrongdoing?
Abba Shaul treats the inclination as broken during immediate mourning. The other opinion retains the concern. Test when both descriptions hold in their respective models. -/
theorem grief (mourning : Bool) :
    (InclinationInTheHourOfMourning.inclinationBroken true mourning = true ∧ InclinationInTheHourOfMourning.inclinationStrong mourning true = true) ↔ mourning = true := by
  rw [(InclinationInTheHourOfMourning.textualCase mourning).2.1, (InclinationInTheHourOfMourning.consequence mourning true).2.1]
  simp

/-! Lam.3.41 |  | Can a lowered gaze accompany a lifted heart?
The instruction to lift the heart concerns a different direction from that of the eyes. Holding the gaze downward leaves the heart’s direction as the remaining condition. -/
theorem heart (raised : Bool) :
    EyesDownHeartUp.fulfils true raised = true ↔ raised = true := by
  rw [(EyesDownHeartUp.textualCase true raised).2]
  simp

/-! Lam.4.8 |  | What can a missing observation establish in the famine story?
The historical argument gives the same observation under both alternatives during famine. That makes the observation insufficient to distinguish them within the story. This checks only the structure of the reported argument. -/
theorem famine (fed : Bool) :
    NoBloodInTheYearsOfFamine.bloodFound fed false = NoBloodInTheYearsOfFamine.bloodFound fed true ↔ fed = false := by
  cases fed
  · rw [(NoBloodInTheYearsOfFamine.textualCase false).2, (NoBloodInTheYearsOfFamine.textualCase true).2]
  · rw [(NoBloodInTheYearsOfFamine.consequence false).2, (NoBloodInTheYearsOfFamine.consequence true).2]
    decide

/-! Lam.4.20 | jeremiah josiah | Does seeing the king’s lips move settle what he means?
Jeremiah listens to Josiah in the account. The interpretation depends on whether the words are a complaint or an acceptance of judgment. -/
theorem lips (complaint : Bool) :
    JeremiahAndTheWolves.justifiesJudgment true complaint = true ↔ complaint = false := by
  rw [(JeremiahAndTheWolves.textualCase complaint).2]
  simp

/-! Lam.5.14 | jerusalem | How wide is the restriction inferred from the silence at the gate?
The verse pairs the absence of elders with the cessation of music. The discussion specifies singing over wine after the council ceases. Test each condition separately. -/
theorem music (ceased wine : Bool) :
    EldersCeasedFromTheGate.musicStops ceased wine = true ↔ ceased = true ∧ wine = true := by
  cases ceased
  · rw [(EldersCeasedFromTheGate.textualCase wine).2.2]; simp
  · cases wine
    · rw [(EldersCeasedFromTheGate.consequence true).2]; simp
    · rw [(EldersCeasedFromTheGate.textualCase true).2.1]; simp

end Bible.LamentAgreements
