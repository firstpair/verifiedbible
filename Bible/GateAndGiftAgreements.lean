import VerifiedTalmud.KernelsFoundInDung
import VerifiedTalmud.RinsingTheInnardsOfAnUnfitOffering
import VerifiedTalmud.StrainerExposureAndTheAltar
import VerifiedTalmud.WineFitForLibation
import VerifiedTalmud.WoodenServiceVessels
import VerifiedTalmud.RavAndShimiOnTheGodOfGods
import VerifiedTalmud.FourImagesOfDecay
import VerifiedTalmud.CompromiseAfterTheVerdict
import VerifiedTalmud.AngelLikeTeacher
import VerifiedTalmud.PriestsHelpingAtTheThreshingFloor
import VerifiedTalmud.ThreeReadingsForBlessing
import VerifiedTalmud.RavForgotTheZealotRuling
import VerifiedTalmud.RedemptionWithOrWithoutRepentance
import VerifiedTalmud.RobbedHowWithWhatWhy
import VerifiedTalmud.MournNeitherNotAtAllNorTooMuch
import VerifiedTalmud.DivinePresenceWithTenThreeAndTwo
import VerifiedTalmud.PrincipalAndFruitsOfDeeds
import VerifiedTalmud.SabbathSunAndRainBlessing
import VerifiedTalmud.WhatIsSoldWithAShip
import VerifiedTalmud.BlessingEldersQuorum
import VerifiedTalmud.WithinTheYearForPunishment

import Bible.Parallels

namespace Bible.GateAndGiftAgreements
open Talmud

/-! Mal.1.8 | malachi | Can the absence of one defect suffice for a grain offering?
The prophet asks whether a governor would welcome a poor gift. In the discussion of recovered kernels the model distinguishes an objection to their appearance from weakness of the grain. Either defect defeats suitability. -/
theorem grain (appearance weak : Bool) :
    KernelsFoundInDung.fitForMealOffering appearance weak = true ↔ appearance = false ∧ weak = false := by
  cases appearance
  · rw [(KernelsFoundInDung.consequence weak).2.1]
    simp
  · rw [(KernelsFoundInDung.consequence weak).2.2]
    simp

/-! Mal.1.8 |  | Why does a rejected offering still raise a question about preparation?
The discussion asks whether another priest might mistakenly present the offering. Given the earlier rejection, this possibility is what remains of the reason for care. -/
theorem preparation (mistake : Bool) :
    RinsingTheInnardsOfAnUnfitOffering.rinse true mistake = true ↔ mistake = true := by
  rw [(RinsingTheInnardsOfAnUnfitOffering.consequence mistake).2]

/-! Mal.1.8 |  | Does a permission in one setting carry over to the altar?
The reading distinguishes an opinion about a strained liquid from the standard for an offering. Its permission requires the more permissive opinion and a purpose outside the altar service. -/
theorem altar (offering opinion : Bool) :
    StrainerExposureAndTheAltar.usableStrained offering opinion = true ↔ offering = false ∧ opinion = true := by
  exact (StrainerExposureAndTheAltar.consequence offering opinion).2

/-! Mal.1.8 |  | Which two objections does the discussion distinguish for wine?
The model for the proposed libation considers both an objectionable smell and prior exposure. Removing one objection does not settle the other. -/
theorem wine (odour exposed : Bool) :
    WineFitForLibation.fit odour exposed = true ↔ odour = false ∧ exposed = false := by
  exact (WineFitForLibation.textualCase odour exposed).2

/-! Pro.23.31 |  | What does the wine discussion add from Proverbs?
A separate question concerns colour. The discussion invokes the redness mentioned in Proverbs. The comparison isolates that preference from the prior questions about fitness for an offering. -/
theorem colour (red : Bool) :
    WineFitForLibation.favored red = false ↔ red = false := by
  exact (WineFitForLibation.consequence red).2

/-! Mal.1.8 |  | Which wooden vessels separate the two rulings?
Rabbi rejects the class under discussion. Rabbi Yose son of Rabbi Yehuda allows only vessels of distinction. The opinions therefore differ precisely in the distinguished case. -/
theorem vessels (important : Bool) :
    WoodenServiceVessels.rabbiRule important ≠ WoodenServiceVessels.yoseRule important ↔ important = true := by
  exact (WoodenServiceVessels.textualCase important).2

/-! Mal.1.11 |  | Does using a title of honour settle the question of worship?
Rav and Shimi distinguish calling God the God of gods from the worship described in the verse. Even when the title is granted, service to idols is a separate issue. -/
theorem title (idols : Bool) :
    RavAndShimiOnTheGodOfGods.worshipsGod true idols = true ↔ idols = false := by
  cases idols
  · rw [(RavAndShimiOnTheGodOfGods.consequence false).2.2.1]
    decide
  · rw [(RavAndShimiOnTheGodOfGods.consequence true).2.1]
    decide

/-! Mal.2.3 Ecc.12.6 |  | Which four images precede the quotation from Malachi?
The discussion moves from the silver cord, golden bowl, pitcher and wheel in Ecclesiastes to the image in Malachi. Counting each earlier image once gives the size of the first group. -/
theorem images (a b c d total : Nat) (ha : a = 1) (hb : b = 1) (hc : c = 1) (hd : d = 1) :
    total = a+b+c+d ↔ total = 4 := by
  rw [(FourImagesOfDecay.textualCase a b c d).2 ha hb hc hd]

/-! Mal.2.6 Deu.1.17 | aaron moses | When can the pursuit of peace allow a compromise?
The discussion contrasts the judgment associated with Moses and the pursuit of peace associated with Aaron. Its more permissive opinion allows compromise only before the verdict. -/
theorem compromise (verdict forbids : Bool) :
    CompromiseAfterTheVerdict.mayCompromise verdict forbids = true ↔ verdict = false ∧ forbids = false := by
  cases verdict
  · cases forbids
    · rw [(CompromiseAfterTheVerdict.textualCase false).2.2]
      decide
    · rw [(CompromiseAfterTheVerdict.consequence false).2]
      decide
  · rw [(CompromiseAfterTheVerdict.textualCase forbids).2.1]
    simp

/-! Mal.2.7 |  | Can a teacher’s learning settle whether to seek instruction from him?
The prophet calls the priest a messenger. In the Talmud’s reading the scholar’s learning is already acknowledged. The question that remains is whether his conduct befits the messenger. -/
theorem teacher (exampleSet : Bool) :
    AngelLikeTeacher.seekTorahFrom exampleSet true = true ↔ exampleSet = true := by
  exact (AngelLikeTeacher.consequence exampleSet true).2.2

/-! Mal.2.8 Num.18.32 |  | How can payment for labour change the character of a gift?
The discussion distinguishes an ordinary wage from a sacred gift used as wages. Its objection requires a gift set apart for sacred use and its treatment as payment. -/
theorem wages (payment sacred : Bool) :
    PriestsHelpingAtTheThreshingFloor.profaned payment sacred = true ↔ payment = true ∧ sacred = true := by
  exact (PriestsHelpingAtTheThreshingFloor.textualCase payment sacred).2

/-! Mal.2.9 Lam.1.17 |  | How many passages does the discussion read for an unexpected blessing?
The reading of low standing in Malachi accompanies two earlier images of distress. When each reading is counted once, the three distinct examples yield a total of three. -/
theorem blessings (a b c n : Nat) (ha : a = 1) (hb : b = 1) (hc : c = 1) :
    n = a+b+c ↔ n = 3 := by
  rw [(ThreeReadingsForBlessing.textualCase a b c).2 ha hb hc]

/-! Mal.2.11 Lev.18.22 | judah | How does the discussion divide the wording of the accusation against Judah?
A reported dream prompts a reading of successive clauses. The proof counts the four interpretations in that discussion. It makes no independent judgment about the people described. -/
theorem clauses (n : Nat) :
    n = RavForgotTheZealotRuling.clauses.length ↔ n = 4 := by
  rw [RavForgotTheZealotRuling.consequence.2.1]

/-! Mal.3.7 Isa.30.15 Isa.52.3 Jer.3.14 Jer.3.22 |  | When do the two readings of the call to return differ?
One opinion requires repentance for redemption. Rabbi Yehoshua appeals to an unconditional promise. When repentance has occurred both readings agree. Its absence separates them. -/
theorem returnCall (repented : Bool) :
    RedemptionWithOrWithoutRepentance.redeemed true repented = RedemptionWithOrWithoutRepentance.redeemed false repented ↔ repented = true := by
  rw [(RedemptionWithOrWithoutRepentance.consequence repented).2]
  exact (RedemptionWithOrWithoutRepentance.textualCase repented).2

/-! Mal.3.8 |  | How could three questions illuminate an unfamiliar word?
The discussion explains how the word for robbery might be learned from context. It proposes asking how, with what and why. In the model the full inquiry requires all three questions. -/
theorem inquiry (how what why : Bool) :
    RobbedHowWithWhatWhy.wouldHaveLearned how what why = true ↔ how = true ∧ what = true ∧ why = true := by
  exact (RobbedHowWithWhatWhy.textualCase how what why).2

/-! Mal.3.9 |  | Why does the discussion of mourning raise the question of water?
Rabbi Yehoshua tests the proposed abstention from things once used in the Temple. Carried through consistently, it would include even water because of the water libation. The equivalence records the proposal under examination. -/
theorem water (used : Bool) :
    MournNeitherNotAtAllNorTooMuch.forbiddenByTheirLogic used = true ↔ used = true := by
  cases used
  · rw [MournNeitherNotAtAllNorTooMuch.textualCase.2.2]
  · rw [MournNeitherNotAtAllNorTooMuch.textualCase.2.1]

/-! Mal.3.16 Psa.81.1 |  | What separates a pair in study from a court and a congregation?
Malachi describes one speaking to another. The discussion sets this pair beside three judges and a congregation of ten. Reaching the largest numerical threshold entails reaching both smaller thresholds, independent of who is eligible. -/
theorem gathering (n : Nat) :
    n ≥ DivinePresenceWithTenThreeAndTwo.prayerQuorum ↔
    n ≥ DivinePresenceWithTenThreeAndTwo.prayerQuorum ∧ n ≥ DivinePresenceWithTenThreeAndTwo.courtSize ∧ n ≥ DivinePresenceWithTenThreeAndTwo.studyPair := by
  constructor
  · intro h
    have court := ((DivinePresenceWithTenThreeAndTwo.textualCase n).2 h).1
    exact ⟨h,court,((DivinePresenceWithTenThreeAndTwo.consequence n).2 court).1⟩
  · exact And.left

/-! Mal.3.16 Pro.1.31 |  | When does a good intention enter the record without a completed act?
The discussion of remembrance considers an intention frustrated by an obstacle. With good intent given and the act unfinished, the obstacle is what distinguishes the credited case. -/
theorem intention (prevented : Bool) :
    PrincipalAndFruitsOfDeeds.credited true false prevented = true ↔ prevented = true := by
  cases prevented
  · rw [PrincipalAndFruitsOfDeeds.consequence.2.2.2]
  · rw [PrincipalAndFruitsOfDeeds.consequence.2.1]

/-! Mal.4.2 |  | Why is sunshine described as charity on the Sabbath?
The teaching pictures people free from work enjoying the warmth. For a sunny day the distinguishing condition of this saying is the Sabbath. -/
theorem sun (sabbath : Bool) :
    SabbathSunAndRainBlessing.charityForPoor true sabbath = true ↔ sabbath = true := by
  cases sabbath
  · rw [(SabbathSunAndRainBlessing.textualCase true).2.2]
  · rw [(SabbathSunAndRainBlessing.textualCase true).2.1]

/-! Deu.28.12 |  | Does the blessing of a rainy day depend on the size of the coin?
The adjacent saying extends the imagery of blessing to the purse. In its model even a small coin shares the blessing on a rainy day. The equivalence states the saying without forecasting a financial return. -/
theorem rain (day small : Bool) :
    SabbathSunAndRainBlessing.purseBlessed day small = true ↔ day = true := by
  cases day
  · rw [(SabbathSunAndRainBlessing.consequence small).2.2]
  · rw [(SabbathSunAndRainBlessing.consequence small).2.1]

/-! Rut.1.13 Ezk.27.5 Ezk.27.7 | naomi ruth orpah ezekiel tyre | Why does a discussion of anchors quote Naomi?
The discussion cites Ezekiel for the mast and sail, then sets the term for anchors beside Naomi’s question about remaining bound to wait. The four ordinary categories include anchors. Exactly four remain when the language about everything inside is absent. This is the complementary case of the seven-category ship sale. -/
theorem anchors (inclusive : Bool) :
    WhatIsSoldWithAShip.soldItems 4 3 inclusive = 4 ↔ inclusive = false := by
  constructor
  · intro four
    cases h : inclusive
    · rfl
    · have seven := (Bible.Parallels.shipSale inclusive).mp h
      omega
  · rintro rfl
    exact WhatIsSoldWithAShip.textualCase.2.1

/-! Rut.1.13 Ezk.27.5 Ezk.27.7 | naomi | Which Hebrew words connect the anchors with waiting?
The opening inventory counts mast, sail and anchors among the fittings. The explanation cites the word תעגנה from Ruth after the word for anchors. The comparison verifies the two words at their positions in the cited discussion. -/
theorem wording (a b : String) :
    (a = WhatIsSoldWithAShip.paragraph4[31]! ∧ b = WhatIsSoldWithAShip.paragraph4[50]! ∧ WhatIsSoldWithAShip.inPassage Catalog.«rabbi-chiyya» = true) ↔
    (a = "עוגין" ∧ b = "תעגנה") := by
  have named := WhatIsSoldWithAShip.textualCase.1.1
  rw [show WhatIsSoldWithAShip.paragraph4[31]! = "עוגין" by decide, show WhatIsSoldWithAShip.paragraph4[50]! = "תעגנה" by decide]
  simp [named]

/-! Rut.4.1 Rut.4.2 Rut.4.11 | boaz ruth | How many more people would be needed to reach ten?
Boaz seats ten elders at the gate. The discussion of the wedding blessing uses the number ten. Assuming everyone counted is eligible, an addition suffices exactly when it covers the shortfall. -/
theorem elders (present extra : Nat) :
    10 ≤ present + extra ↔ BlessingEldersQuorum.need present ≤ extra := by
  exact (BlessingEldersQuorum.textualCase present extra).2

/-! Rut.4.7 |  | Why does a discussion about a boundary year cite the former custom in Israel?
The word for “formerly” serves as a memory aid for two pairs of teachers. The proof compares the assignments of Rav and Rabbi Yohanan on the two sides of the boundary. The custom of the sandal is the source of the mnemonic. -/
theorem mnemonic (answer : Bool) :
    answer = WithinTheYearForPunishment.likeBefore Catalog.«rav» ↔ answer = WithinTheYearForPunishment.likeAfter Catalog.«rabbi-yochanan-b-napacha» := by
  rw [WithinTheYearForPunishment.textualCase.2.1, WithinTheYearForPunishment.consequence.2.1]


end Bible.GateAndGiftAgreements
