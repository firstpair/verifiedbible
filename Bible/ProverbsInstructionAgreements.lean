import Bible.Catalog
import VerifiedTalmud.ScribesWhoMustNotGrowRich
import VerifiedTalmud.TorahAsAnEscort
import VerifiedTalmud.TwoDaughtersOfTheLeech
import VerifiedTalmud.CrownNotToBeUsed
import VerifiedTalmud.BezalelJoinedTheLetters
import VerifiedTalmud.ElevenConditionsAndSolomonsPaths
import VerifiedTalmud.BlessingForTheBadAsForTheGood
import VerifiedTalmud.YannaiAndShimonBenShetach
import VerifiedTalmud.CrookedMouthAndOneAgainstTwo
import VerifiedTalmud.TakingLeaveTwiceAndWeighingMitzvot
import VerifiedTalmud.HindAndBreastForTorahStudy
import VerifiedTalmud.IsaacAppeasementBranches
import VerifiedTalmud.HowLongWillYouSleepSluggard
import VerifiedTalmud.AviraAlternatingSources
import VerifiedTalmud.HorayotLotAndShechem
import VerifiedTalmud.LotAndShechemEcho
import VerifiedTalmud.SeclusionMeasures
import VerifiedTalmud.ScholarBornBeforeTerm
import VerifiedTalmud.WineForTheThroatsOfScholars
import VerifiedTalmud.WisdomBringsCunning
import VerifiedTalmud.PatchedShoesAndStains
import VerifiedTalmud.PhlegmBeforeOnesTeacher
import VerifiedTalmud.WineMixedByAGentile
import VerifiedTalmud.AkivaPunishedAndLovedMore
import VerifiedTalmud.FourThingsTearUpTheDecree
import VerifiedTalmud.FourPensBetweenHisFingers
import VerifiedTalmud.HugrasAndBenKamtzarWithheld
import VerifiedTalmud.LaddersForTheWoodOffering
import VerifiedTalmud.PraiseWhenTheNameIsMentioned
import VerifiedTalmud.JosephAndMosesAtBurials

namespace Bible.ProverbsInstructionAgreements
open Talmud Talmud.Catalog

/-! Pro.1.8 |  | Does lack of means cancel an accepted family custom?
The children describe a journey their fathers could forgo. In the discussion of a mother’s instruction, the earlier acceptance supplies the obligation even if present ability fails. (Pesachim 50b:10–11.) -/
theorem inheritedCustom (accepted able : Bool) :
    ScribesWhoMustNotGrowRich.keepCustom accepted able = true ↔
      accepted = true ∨ able = true := by
  cases accepted
  · cases able
    · rw [(ScribesWhoMustNotGrowRich.consequence false).2.2] <;> decide
    · decide
  · rw [(ScribesWhoMustNotGrowRich.consequence able).2.1] <;> simp

/-! Pro.1.9 |  | Can someone travelling alone still have an escort?
The ornament in the verse becomes a companion in the reading of the Hebrew word for a garland. When no human escort is present, the model asks only whether the traveller studies Torah. (Eruvin 54a:6–7.) -/
theorem escort (studies : Bool) :
    TorahAsAnEscort.escorted false studies = true ↔
      studies = true := by
  have h := (TorahAsAnEscort.textualCase studies).2
  cases studies
  · rw [h.2.1]
  · rw [h.1]

/-! Pro.2.19 Pro.30.15 |  | Is returning the same as regaining the paths of life?
The reading names two insistent daughters, heresy and government. For the first, a return alone does not settle the separate question of recovering life’s paths. (Avodah Zarah 17a:7–8.) -/
theorem pathsOfLife (entered returned : Bool) :
    TwoDaughtersOfTheLeech.attains entered returned = true ↔
      entered = false := by
  have h := (TwoDaughtersOfTheLeech.consequence returned).2
  cases entered
  · rw [h.2] <;> decide
  · rw [h.1] <;> decide

/-! Pro.3.18 |  | When does a scholar regret using his standing?
The tree of life is for holding fast. The episode distinguishes using the standing of Torah from the possibility of settling the dispute out of one’s own funds. The regret in this model requires both. (Nedarim 62a:6–9.) -/
theorem scholar (used couldPay : Bool) :
    CrownNotToBeUsed.regret used couldPay = true ↔
      used = true ∧ couldPay = true := by
  exact (CrownNotToBeUsed.textualCase used couldPay).2

/-! Pro.3.20 |  | Which quality completes the comparison with creation?
The Hebrew wording concerning the depths supplies knowledge alongside wisdom and understanding in the preceding line. The account of Bezalel uses the same three qualities. With the first two fixed, knowledge decides whether he can join the letters. (Berakhot 55a:13.) -/
theorem letters (knowledge : Bool) :
    BezalelJoinedTheLetters.joinsLetters true true knowledge = true ↔
      knowledge = true := by
  rw [(BezalelJoinedTheLetters.consequence knowledge).2]

/-! Pro.3.27 | solomon | Is the path through a harvested field one of Joshua’s ten rules?
The discussion attributes passage across a reaped field to Solomon’s call to do good when able. Subtracting that additional rule leaves the ten attributed to Joshua. The classification also identifies the author of the added rule. (Bava Kamma 81b:19–20.) -/
theorem paths (p : Person) :
    ElevenConditionsAndSolomonsPaths.author p = true ↔
      p = Catalog.solomon ∧ ElevenConditionsAndSolomonsPaths.listed = ElevenConditionsAndSolomonsPaths.joshua + 1 := by
  constructor
  · intro h
    exact ⟨(ElevenConditionsAndSolomonsPaths.consequence).2 p h, by decide⟩
  · rintro ⟨rfl, _⟩
    decide

/-! Pro.4.2 |  | Does a blessing require something good to have happened?
The gift called good is read as Torah. The discussion also asks when a blessing is said. Rabbi Meir’s rule includes bad news and leaves out only the case where neither event occurred. (Berakhot 48b:11–12.) -/
theorem gift (good bad : Bool) :
    BlessingForTheBadAsForTheGood.blesses good bad = true ↔
      good = true ∨ bad = true := by
  exact (BlessingForTheBadAsForTheGood.textualCase good bad).2

/-! Pro.4.8 |  | Who is available to bless after the sages have been killed?
Shimon cites wisdom’s power to exalt when the king claims to have honoured him. In this episode the queen’s success in bringing Shimon supplies the missing person at the table. (Berakhot 48a:5.) -/
theorem atTheTable (brought : Bool) :
    YannaiAndShimonBenShetach.blesserAvailable true brought = true ↔
      brought = true := by
  rw [(YannaiAndShimonBenShetach.textualCase brought).2]

/-! Pro.4.24 |  | Can a favourable balance of testimony still leave an objection?
Rav Asi applies the warning about crooked speech to the initial decision about remarriage. Even favourable testimony cannot remove that particular concern. Dropping it restores the ordinary test. (Ketubot 22b:6–7.) -/
theorem detractingLips (concern : Bool) :
    CrookedMouthAndOneAgainstTwo.mayRemarryAtFirst true concern = true ↔
      concern = false := by
  have h := (CrookedMouthAndOneAgainstTwo.textualCase true).2
  cases concern
  · rw [h.2] <;> decide
  · rw [h.1] <;> decide

/-! Pro.4.26 |  | When may someone pause to weigh duties?
Two sayings about weighing a path are reconciled by asking whether another person could carry out the commandment. With a duty already in view, the availability of another worker decides the question. (Moed Katan 9a:22–24.) -/
theorem weigh (others : Bool) :
    TakingLeaveTwiceAndWeighingMitzvot.mustWeigh true others = true ↔
      others = true := by
  rw [(TakingLeaveTwiceAndWeighingMitzvot.consequence others).2.1]

/-! Pro.5.19 |  | What makes repeated attention fruitful in the comparison with nursing?
The image of delight at all times prompts a comparison with studying Torah. Fixing the child as nursing, the model makes finding milk depend on looking for it each time. (Eruvin 54b:2–3.) -/
theorem searching (searches : Bool) :
    HindAndBreastForTorahStudy.findsMilk true searches = true ↔
      searches = true := by
  rw [(HindAndBreastForTorahStudy.consequence searches).2]

/-! Pro.6.1 |  | Can friends take the place of repayment?
The discussion reads the pledged hand as a financial grievance and the words of the mouth as a verbal one. With friends enlisted and nothing paid, the step prescribed for a verbal grievance suffices only in the absence of a debt. Actual forgiveness is a further question. (Yoma 87a:11.) -/
theorem surety (money : Bool) :
    IsaacAppeasementBranches.address money true false true ↔
      money = false := by
  exact (IsaacAppeasementBranches.consequence money).2

/-! Pro.6.9 |  | Are the sleeper and the speaker interchangeable?
When the question about sleep is applied on a journey, Abaye dozes and Rav Yosef voices the rebuke. Keeping the two observations separate, the roles in the account require both actions. (Sukkah 26b:4.) -/
theorem sleeper (dozed spoke : Bool) :
    (HowLongWillYouSleepSluggard.rebuked «abaye» dozed = true ∧ HowLongWillYouSleepSluggard.rebuker «rav-yosef-b-chiyya» spoke = true) ↔
      dozed = true ∧ spoke = true := by
  rw [(HowLongWillYouSleepSluggard.textualCase dozed).2.1, (HowLongWillYouSleepSluggard.consequence spoke).2.1]

/-! Pro.6.26 |  | How far apart are the two introductions to the saying about bread?
The teaching attributed by Rav Avira sometimes to Rabbi Ammi and sometimes to Rabbi Asi begins after the second formula. Subtracting the two starting offsets measures the gap without counting the saying twice. (Sotah 4b:4.) -/
theorem loafIntroductions (gap : Nat) :
    AviraAlternatingSources.hits.headD 0 + gap = AviraAlternatingSources.hits.getLast?.getD 0 ↔
      gap = 6 := by
  have h := (AviraAlternatingSources.consequence).2
  rw [h.1,h.2.1]
  omega

/-! Pro.6.26 |  | How many words can be taken before the two readings diverge?
The exposition in Horayot echoes the loaf of Proverbs in the account of Lot. Its common run with Nazir has length 38. The following spelling differs. For a requested prefix of this run, the length gives an inclusive upper bound. (Horayot 10b:11.) -/
theorem sharedWords (n : Nat) :
    n ≤ HorayotLotAndShechem.shared.length ↔
      n ≤ 38 := by
  rw [(HorayotLotAndShechem.textualCase).2.2.1]

/-! Pro.6.26 |  | Which word connects a plain to a loaf?
The reading moves from seeing to the plain and then the watered land. The shared noun in the expression for a loaf is ככר. The next word לחם, bread, is outside the two later cues. (Nazir 23a:17.) -/
theorem plainAndLoaf (word : String) :
    word ∈ LotAndShechemEcho.echoes.drop 1 ↔
      word = "ככר" ∨ word = "משקה" := by
  rw [(LotAndShechemEcho.consequence).2.1]
  simp

/-! Pro.6.26 |  | Does reaching for a loaf exhaust the comparison?
The basket measure counts reaching in and taking the loaf as separate actions. Counting one unit for each establishes the length of that example without assigning a duration in minutes. (Sotah 4a:4–8.) -/
theorem basket (reach take : Nat) (hr : reach = 1) (ht : take = 1) (n : Nat) :
    reach + take = n ↔
      n = 2 := by
  rw [(SeclusionMeasures.textualCase reach take).2 hr ht, eq_comm]

/-! Pro.7.26 |  | Can both speaking and remaining silent cause harm?
The two clauses about the wounded are applied to a scholar who rules prematurely and a qualified scholar who refuses to rule. The danger in the model is the mismatch between qualification and action. (Sotah 22a:12–13.) -/
theorem rashRulings (qualified rules : Bool) :
    ScholarBornBeforeTerm.fells qualified rules = true ↔
      qualified ≠ rules := by
  rw [(ScholarBornBeforeTerm.consequence qualified rules).2]
  cases qualified <;> cases rules <;> decide

/-! Pro.8.4 |  | What turns a drink into the comparison with a libation?
Rabbi Berekhya hears an echo of offerings in the Hebrew address to men. His image of pouring at the altar specifies both the recipients of the drink and its contents. (Yoma 71a:18–19.) -/
theorem libation (scholars wine : Bool) :
    WineForTheThroatsOfScholars.likeLibation «rabbi-berekhyah» scholars wine = true ↔
      scholars = true ∧ wine = true := by
  exact (WineForTheThroatsOfScholars.textualCase scholars wine).2

/-! Pro.8.12 |  | Does the presence of cunning prove that study came first?
The reading associates wisdom with cunning. Study suffices in the model, but a person may already have the trait. Absence of study therefore leaves the earlier condition decisive. (Sotah 21b:1–2.) -/
theorem counsel (learned prior : Bool) :
    WisdomBringsCunning.cunningPresent learned prior = true ↔
      learned = true ∨ prior = true := by
  have h := (WisdomBringsCunning.consequence prior).2
  cases learned
  · rw [h.2] <;> simp
  · rw [h.1] <;> simp

/-! Pro.8.36 |  | Does any repair to a shoe count as disgraceful?
In the discussion of conduct that brings learning into disrepute, a patched shoe prompts a challenge. The reply distinguishes one repair from a patch on top of another. (Shabbat 114a:2–3.) -/
theorem doublePatch (doublePatch : Bool) :
    PatchedShoesAndStains.disgrace doublePatch = true ↔
      doublePatch = true := by
  exact (PatchedShoesAndStains.textualCase doublePatch).2

/-! Pro.8.36 |  | Does a cough alone incur the reproach?
Reading the verse as a warning against making wisdom hated, the discussion distinguishes coughing from also spitting in a teacher’s presence. Both details are necessary here. (Eruvin 99a:16–17.) -/
theorem beforeTheTeacher (beforeTeacher spits : Bool) :
    PhlegmBeforeOnesTeacher.culpable beforeTeacher spits = true ↔
      beforeTeacher = true ∧ spits = true := by
  exact (PhlegmBeforeOnesTeacher.textualCase beforeTeacher spits).2

/-! Pro.9.2 |  | If the protective rule applies, which cup remains permitted?
Wisdom’s mixed wine supplies the verbal point of contact. The discussion adds a precaution about who mixed the cup. Holding that precaution fixed prevents confusing the act of dilution with the disputed handling. (Avodah Zarah 58b:4–6.) -/
theorem mixture (mixed : Bool) :
    WineMixedByAGentile.mayDrink mixed true = true ↔
      mixed = false := by
  have h := (WineMixedByAGentile.textualCase true).2
  cases mixed
  · rw [h.1] <;> decide
  · rw [h.2] <;> decide

/-! Pro.9.8 |  | Why could a rebuke deepen affection?
Akiva’s affection grew after correction. The verse contrasts the scoffer and the wise listener. In the two cases considered, the response depends on the kind of listener even when rebuke is held fixed. (Arakhin 16b:7.) -/
theorem rebuke (scoffer : Bool) :
    AkivaPunishedAndLovedMore.lovesRebuker true scoffer = true ↔
      scoffer = false := by
  exact (AkivaPunishedAndLovedMore.textualCase scoffer).2

/-! Pro.10.2 |  | When does the list of ways to avert a decree exceed four?
Justice that delivers from death is read here as charity. Prayer, a new name and changed conduct complete the four. Only the reading that adds a change of place reaches five. (Rosh Hashanah 16b:6–7.) -/
theorem additionalRemedy (addPlace : Bool) :
    FourThingsTearUpTheDecree.tearing addPlace > 4 ↔
      addPlace = true := by
  have h := (FourThingsTearUpTheDecree.textualCase).2
  cases addPlace
  · rw [h.1] <;> decide
  · rw [h.2] <;> decide

/-! Pro.10.7 |  | Could the same four pens write a longer word in a single stroke?
The recollection of Ben Kamtzar describes four letters at once. In the model each letter needs a pen. Extending the reported word by even one letter exceeds that bound. (Yoma 38b:2–3.) -/
theorem pens (extra : Nat) :
    FourPensBetweenHisFingers.writesAtOnce 4 (4 + extra) ↔
      extra = 0 := by
  constructor
  · intro h
    have limit := (FourPensBetweenHisFingers.consequence (4 + extra)).2.2 h
    omega
  · rintro rfl
    exact (FourPensBetweenHisFingers.consequence 4).2.1

/-! Pro.10.7 |  | What earns the unfavourable memory in the account of the singer?
The story of Hugras ben Levi separates possessing a skill from refusing to teach it. The judgment attaches to their conjunction. A learner who cannot yet teach does not meet it. (Yoma 38a:5–6.) -/
theorem withholdingSkill (knows refuses : Bool) :
    HugrasAndBenKamtzarWithheld.rots knows refuses = true ↔
      knows = true ∧ refuses = true := by
  exact (HugrasAndBenKamtzarWithheld.consequence knows refuses).2

/-! Pro.10.7 |  | When do the guards actually stop the wood offering?
The families remembered with praise carried ladders and later dismantled them. The ban alone fails to stop the wood if its use is disguised. Without a ban the disguise is unnecessary. (Taanit 28a:10–12.) -/
theorem ladders (decree disguised : Bool) :
    LaddersForTheWoodOffering.woodArrives decree disguised = false ↔
      decree = true ∧ disguised = false := by
  cases decree
  · rw [(LaddersForTheWoodOffering.textualCase disguised).2.2] <;> simp
  · cases disguised
    · rw [(LaddersForTheWoodOffering.textualCase false).2.1] <;> decide
    · rw [(LaddersForTheWoodOffering.consequence true).2.1] <;> decide

/-! Pro.10.7 |  | What changes when a righteous person is mentioned?
The verse associates the remembrance of the just with blessing. In the branch about a human name the decisive fact is a righteous person’s mention. The command to answer the divine name supplies a separate case. (Yoma 37a:3.) -/
theorem answering (named righteous : Bool) :
    PraiseWhenTheNameIsMentioned.respond named righteous false = true ↔
      righteous = true := by
  cases righteous
  · cases named
    · rw [(PraiseWhenTheNameIsMentioned.consequence false false).2.2]
    · decide
  · rw [(PraiseWhenTheNameIsMentioned.consequence named false).2.1]

/-! Pro.10.8 |  | Which son takes the lead at Jacob’s burial?
All the sons participate. The explanation for giving Joseph precedence joins his position as a ruler to his kinship. The surrounding account also contrasts Moses taking charge of burial with collecting spoils. (Sotah 13a:12–13.) -/
theorem burial (ruler son : Bool) :
    JosephAndMosesAtBurials.leadsBurial ruler son = true ↔
      ruler = true ∧ son = true := by
  exact (JosephAndMosesAtBurials.textualCase ruler son).2

end Bible.ProverbsInstructionAgreements
