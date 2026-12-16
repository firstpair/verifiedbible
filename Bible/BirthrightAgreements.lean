import VerifiedTalmud.PriestStabbedOnTheRamp
import VerifiedTalmud.MeasuringToACityWithACourt
import VerifiedTalmud.AddedPlowingProhibitions
import VerifiedTalmud.DewForTheWorthyRainForTheUnworthy
import VerifiedTalmud.MiriamsDeathAndTheHeifer
import VerifiedTalmud.PriestThenLeviteReading
import VerifiedTalmud.BreadOfTheStingyAndTheHeifer
import VerifiedTalmud.BrokenNeckHeiferAndTheEldersDeclaration
import VerifiedTalmud.PappaAndTheScopeOfRedemption
import VerifiedTalmud.YomKippurAndTheBrokenNeckedHeifer
import VerifiedTalmud.ChooseForHimAnEasyDeath
import VerifiedTalmud.ConvertAndFreedSlaveAcceptCommandments
import VerifiedTalmud.BetrothalWithForbiddenRelatives
import VerifiedTalmud.PappaTwoUnions
import VerifiedTalmud.TumtumFoundMaleFromBirth
import VerifiedTalmud.BerokahInheritanceRuling
import VerifiedTalmud.InheritanceByDay
import VerifiedTalmud.DoubleShareFromFatherOnly
import VerifiedTalmud.GrowthAfterTheFathersDeath
import VerifiedTalmud.HangingTheExecutedMan
import VerifiedTalmud.NoExecutionsOnShabbat
import VerifiedTalmud.EightyWomenAshkelon
import VerifiedTalmud.LeavingTheBodyOvernight
import VerifiedTalmud.SaulsSonsAndMephibosheth

namespace Bible.BirthrightAgreements
open Talmud

/-! Deu.21.1 Deu.21.2 |  | Why does the Temple narrative raise a question of jurisdiction?
The speaker invokes the unsolved death passage and asks whether responsibility rests with the city or the Temple courtyards. Those are the two candidates in the question. The count does not decide that either is responsible. -/
theorem jurisdictions (n : Nat) :
    PriestStabbedOnTheRamp.places n = true ↔ n = 2 := by
  have two := PriestStabbedOnTheRamp.consequence.2.1
  constructor
  · simp [PriestStabbedOnTheRamp.places]
  · rintro rfl
    exact two

/-! Deu.21.1 Deu.21.2 Deu.21.3 |  | Is distance alone enough to select the city?
The discussion passes over a town without a court. Hold proximity fixed at the nearest town. Within this comparison the deciding condition is whether it has a court. -/
theorem court (hasCourt : Bool) :
    MeasuringToACityWithACourt.measuredTo true hasCourt = true ↔ hasCourt = true := by
  obtain ⟨no,yes⟩ := (MeasuringToACityWithACourt.consequence true).2
  cases hasCourt
  · rw [no]
  · rw [yes]

/-! Deu.21.4 Deu.12.3 Deu.24.8 |  | How do the proposed additions change the count of prohibitions?
The starting list has eight. One objection adds the uncultivated valley. Two more invoke the divine name and the rule about a skin mark. Counting all three proposals instead of the valley alone adds two to the first revised list. This counts objections without deciding them. -/
theorem additions (difference : Nat) :
    AddedPlowingProhibitions.listed 8 3 = AddedPlowingProhibitions.listed 8 1 + difference ↔ difference = 2 := by
  rw [AddedPlowingProhibitions.textualCase.2,AddedPlowingProhibitions.consequence.2]
  omega

/-! Deu.21.4 Deu.32.2 Pro.3.8 Pro.3.18 | moses | How does Rava distinguish rain from dew in the teaching metaphor?
The discussion links a Hebrew verb in the valley passage to Moses’ rain image. It also cites Proverbs about healing and a tree of life. In Rava’s contrast the severe reading of the rain clause applies only to the student described as unworthy. -/
theorem rain (worthy : Bool) :
    DewForTheWorthyRainForTheUnworthy.harsh worthy true = true ↔ worthy = false := by
  exact (DewForTheWorthyRainForTheUnworthy.textualCase worthy).2

/-! Deu.21.4 Deu.21.8 Num.20.1 | miriam | How does “there” connect Miriam’s burial with the valley?
The discussion uses the repeated Hebrew word for “there” to transfer a restriction on benefit. Fix that verbal analogy and the reference to atonement. In the resulting chain, the remaining premise is the comparison of the heifer to offerings. -/
theorem there (likeOffering : Bool) :
    MiriamsDeathAndTheHeifer.corpseForbidden true (MiriamsDeathAndTheHeifer.heiferForbidden true likeOffering) = true ↔
    likeOffering = true := by
  obtain ⟨base,absent⟩ := (MiriamsDeathAndTheHeifer.consequence true).2
  obtain ⟨yes,no⟩ := (MiriamsDeathAndTheHeifer.textualCase true).2
  cases likeOffering
  · rw [absent,no]
  · rw [base,yes]

/-! Deu.21.5 Deu.31.9 | moses levi | What order does the discussion infer from the two references to the priests and Levi?
Both verses name the priests before the sons of Levi. The discussion takes this as a pattern for public reading. Among the two roles, only the priest followed by the Levite gives increasing turn numbers. -/
theorem turns (first second : Bool) :
    PriestThenLeviteReading.turn first < PriestThenLeviteReading.turn second ↔
    (first = true ∧ second = false) := by
  exact (PriestThenLeviteReading.textualCase first second).2

/-! Deu.21.7 Pro.23.6 |  | Why is the count of warnings about a meal disputed?
Proverbs joins a warning against eating to one against desiring the food. The discussion of hospitality that leads into the elders’ declaration counts either the first warning alone or both. -/
theorem bread (desire : Bool) :
    BreadOfTheStingyAndTheHeifer.prohibitionsBroken desire 1 = 2 ↔ desire = true := by
  obtain ⟨both,one⟩ := (BreadOfTheStingyAndTheHeifer.textualCase 1).2
  cases desire
  · rw [one]
    decide
  · rw [both]
    decide

/-! Deu.21.6 Deu.21.7 |  | What do the two readings of the elders’ declaration agree on?
One discussion mentions food and escort. The other asks whether the traveller was sent away unescorted. Assume food was supplied and the traveller departed. Reversing the wording from “without escort” to “escorted” makes the two tests agree. -/
theorem escort (accompanied : Bool) :
    BreadOfTheStingyAndTheHeifer.eldersAnswerable false (!accompanied) = true ↔
    BrokenNeckHeiferAndTheEldersDeclaration.eldersAnswerable true accompanied = true := by
  rw [(BreadOfTheStingyAndTheHeifer.consequence (!accompanied)).2.2]
  obtain ⟨yes,no⟩ := (BrokenNeckHeiferAndTheEldersDeclaration.consequence true).2
  cases accompanied
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Deu.21.3 Deu.21.4 |  | Is a blemish treated like previous work under a yoke?
The comparison tests the explicit yoke condition. In this model a blemish makes no difference to that test. Other requirements in the passage are held fixed. -/
theorem yoke (worked blemish : Bool) :
    BrokenNeckHeiferAndTheEldersDeclaration.heiferValid worked blemish = true ↔ worked = false := by
  obtain ⟨yes,no⟩ := (BrokenNeckHeiferAndTheEldersDeclaration.textualCase blemish).2
  cases worked
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Deu.21.8 |  | Where does Rav Pappa’s discussion return to the words about redemption?
The two-word clause occurs twice. The second copy closes the paragraph, so its starting position can be recovered from the total word count. Positions start at zero in the imported text. -/
theorem redemption (offset : Nat) :
    PappaAndTheScopeOfRedemption.hits.getLast?.getD 0 = offset ↔ offset + 2 = PappaAndTheScopeOfRedemption.words.length := by
  rw [← PappaAndTheScopeOfRedemption.textualCase.2.2.2]
  omega

/-! Deu.21.8 Lev.16.30 Num.35.33 |  | Does an intervening Day of Atonement settle the valley case?
Abaye points to the perpetrator’s knowledge and Rava to the special treatment of bloodshed. The discussion also asks about the wider scope of the valley prayer. Even assuming prior atonement, that wider scope remains a distinct reason for the rite. -/
theorem scope (allIsrael : Bool) :
    YomKippurAndTheBrokenNeckedHeifer.heiferStillBrought true allIsrael = true ↔ allIsrael = true := by
  obtain ⟨yes,no⟩ := (YomKippurAndTheBrokenNeckedHeifer.consequence true).2
  cases allIsrael
  · rw [no]
  · rw [yes]

/-! Deu.21.9 Lev.19.18 |  | Who transmits the appeal to love of neighbour in this discussion?
The discussion of innocent blood invokes the command to love one’s neighbour. Rav Nahman reports the teaching in Rabba bar Avuh’s name. This check concerns the presence of both names in the same passage. -/
theorem attribution (p : Person) (named : p = Catalog.«rav-nachman-b-yaakov» ∨ p = Catalog.«rabbah-b-avuha») :
    ChooseForHimAnEasyDeath.inPassage p = true ↔
    (p = Catalog.«rav-nachman-b-yaakov» ∨ p = Catalog.«rabbah-b-avuha») := by
  obtain ⟨a,b,_⟩ := ChooseForHimAnEasyDeath.consequence.1
  refine iff_of_true ?_ named
  rcases named with rfl|rfl
  · exact a
  · exact b

/-! Deu.21.13 |  | How do the two rulings about acceptance fit together?
The discussion compares the captive passage with conversion and emancipation. The reading that waives a fresh acceptance for a freed person also allows immersion without that new declaration. The comparison is limited to the two reported views. -/
theorem acceptance (shimon : Bool) :
    ConvertAndFreedSlaveAcceptCommandments.needsAcceptance true shimon = false ↔
    ConvertAndFreedSlaveAcceptCommandments.mayImmerse false shimon = true := by
  rw [(ConvertAndFreedSlaveAcceptCommandments.textualCase shimon).2.1, (ConvertAndFreedSlaveAcceptCommandments.consequence shimon).2.1]
  cases shimon <;> decide

/-! Deu.21.15 |  | How can a disfavoured union still count in the inheritance passage?
The discussion distinguishes an ordinary prohibition from a union subject to karet. Holding the ordinary prohibition fixed in the model, the additional exclusion is exactly what prevents betrothal from taking effect. -/
theorem unionCase (karet : Bool) :
    BetrothalWithForbiddenRelatives.effective true karet = true ↔ karet = false := by
  obtain ⟨yes,no⟩ := (BetrothalWithForbiddenRelatives.consequence true).2
  cases karet
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Deu.21.15 |  | How does the repeated opening frame Rav Pappa’s interpretation?
Rav Pappa applies “loved” and “hated” to the two unions. The interpreted adjectives occur between the two appearances of the opening words. The proof checks both positions against the bounds of the repeated phrase. -/
theorem framing (position : Nat) (adjective : position = 35 ∨ position = 38) :
    (PappaTwoUnions.hits.headD 0 < position ∧ position < PappaTwoUnions.hits.getLast?.getD 0) ↔
    (PappaTwoUnions.hits.headD 0 < position ∧ position + 2 < PappaTwoUnions.words.length) := by
  have close := PappaTwoUnions.textualCase.2.2
  obtain ⟨first,order,last⟩ := PappaTwoUnions.consequence.2
  exact iff_of_true (by omega) (by omega)

/-! Deu.21.15 Deu.21.17 Deu.21.18 |  | What connection does the discussion draw between the two mentions of a son?
The two arguments read the wording as a condition on status at birth. The Talmud considers someone whose sex was indeterminate at birth. Assuming the other conditions in each example, the two historical classifications apply the same exclusion. -/
theorem birth (indeterminate : Bool) :
    TumtumFoundMaleFromBirth.doublePortion true indeterminate = true ↔
    TumtumFoundMaleFromBirth.rebelliousSonCase true indeterminate = true := by
  refine Iff.trans (TumtumFoundMaleFromBirth.textualCase true indeterminate).2 ?_
  obtain ⟨no,yes⟩ := (TumtumFoundMaleFromBirth.consequence true).2
  cases indeterminate
  · rw [yes]
    decide
  · rw [no]
    decide

/-! Deu.21.16 |  | Do the two reports endorse the same authority on inheritance?
Rav Yehuda transmits Shmuel’s ruling and Rava gives another ruling. The register identifies Rabbi Yohanan ben Berokah in both. A proposed attribution therefore fits the first report exactly when it fits the second. -/
theorem authority (teacher : Person) :
    BerokahInheritanceRuling.follows Catalog.«shmuel-(amora)» = some teacher ↔
    BerokahInheritanceRuling.follows Catalog.«rava» = some teacher := by
  rw [BerokahInheritanceRuling.consequence.2]

/-! Deu.21.16 Num.27.11 |  | Which event is restricted to daytime?
The literal proposal attaches daytime to death. The discussion instead attaches it to the court’s sitting in judgment. Keeping the two times independent shows when a death at night would be excluded by the literal proposal despite a daytime hearing. -/
theorem hearing (deathByDay sitsByDay : Bool) :
    (InheritanceByDay.literalInherits deathByDay = false ∧ InheritanceByDay.courtSits sitsByDay = true) ↔
    (deathByDay = false ∧ sitsByDay = true) := by
  rw [(InheritanceByDay.textualCase deathByDay).2, (InheritanceByDay.consequence sitsByDay).2]

/-! Deu.21.15 Deu.21.16 Deu.21.17 |  | Does the double portion apply to either parent’s property?
The discussion reads “all that is found to him” as limiting this extra portion to the father’s estate. It also requires firstborn status. This test concerns the extra share only. -/
theorem double (firstborn paternal : Bool) :
    DoubleShareFromFatherOnly.doubleShare firstborn paternal = true ↔
    (firstborn = true ∧ paternal = true) := by
  obtain ⟨mother,father,other⟩ := (DoubleShareFromFatherOnly.textualCase paternal).2
  cases firstborn
  · rw [other]
    simp
  · cases paternal
    · rw [mother]
      decide
    · rw [father]
      decide

/-! Deu.21.17 |  | When do the two readings give different answers about later growth?
The Rabbis require the property to have reached the father’s possession. Rabbi Yehuda HaNasi compares the firstborn’s share to an ordinary heir’s share. In the imported example the views diverge precisely where prior possession is missing. -/
theorem growth (received : Bool) :
    GrowthAfterTheFathersDeath.doubleShareOfGrowth true received ≠ GrowthAfterTheFathersDeath.doubleShareOfGrowth false received ↔
    received = false := by
  rw [(GrowthAfterTheFathersDeath.consequence received).2, (GrowthAfterTheFathersDeath.textualCase received).2]
  cases received <;> decide

/-! Deu.21.18 Deu.21.21 Deu.21.22 |  | Which reading excludes the preceding son case from the following verse?
The discussion asks which category the pronoun excludes. For the preceding son case, the two readings give opposite results. This compares the scope of the ancient text. -/
theorem pronoun (rabbis : Bool) :
    HangingTheExecutedMan.hanged true true rabbis = true ↔ rabbis = true := by
  cases rabbis
  · rw [HangingTheExecutedMan.consequence.2]
  · rw [(HangingTheExecutedMan.textualCase true).2.2.2]

/-! Deu.21.22 Exo.31.14 Exo.35.3 Num.35.29 |  | What happens when the Sabbath rule is applied to the court?
The discussion weighs a general rule of judgment against the Sabbath restriction. For the Sabbath case the restriction on court action follows exactly when the particular verse is read as extending to the court. -/
theorem sabbath (applies : Bool) :
    NoExecutionsOnShabbat.executeOn true applies = false ↔ applies = true := by
  rw [(NoExecutionsOnShabbat.consequence true applies).2]
  simp

/-! Deu.21.23 |  | Why is the Ashkelon report challenged as an ordinary precedent?
The Sages compare the reported eighty cases with an ordinary daily maximum of one. Their numerical objection concerns a difference of seventy-nine. It explains why the example is exceptional within the argument. -/
theorem precedent (reported maximum excess : Nat) (r : reported = 80) (m : maximum = 1) :
    excess = reported - maximum ↔ excess = 79 := by
  rw [((EightyWomenAshkelon.textualCase reported maximum).2 r m).1]

/-! Deu.21.23 |  | How does a delay for the honour of the deceased affect the reading?
The discussion distinguishes an overnight delay for the deceased’s honour from neglect. The particular transgression in this comparison requires both an overnight delay and absence of that reason. -/
theorem burial (overnight honor : Bool) :
    LeavingTheBodyOvernight.transgresses overnight honor = true ↔
    (overnight = true ∧ honor = false) := by
  obtain ⟨yes,no⟩ := (LeavingTheBodyOvernight.textualCase honor).2
  cases overnight
  · rw [no]
    simp
  · cases honor
    · rw [yes]
      decide
    · rw [(LeavingTheBodyOvernight.consequence true).2]
      decide

/-! Deu.21.23 Deu.24.16 2Sa.21.7 2Sa.21.10 2Sa.21.14 | david saul jonathan mephibosheth | Why is the account of Saul’s sons treated as exceptional?
Samuel names David’s oath to Jonathan when explaining why Mephibosheth was spared. The discussion asks how the larger account fits individual responsibility and burial. In Rabbi Yohanan’s explanation, descent alone is insufficient. The proposed exception depends on public desecration. -/
theorem descendants (child : Bool) :
    SaulsSonsAndMephibosheth.executed child false = true ↔ False := by
  rw [(SaulsSonsAndMephibosheth.textualCase child).2]
  decide

end Bible.BirthrightAgreements
