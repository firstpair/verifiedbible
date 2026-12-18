import VerifiedTalmud.SanctifiedSanctifiedTwice
import VerifiedTalmud.LambsBeforeTheBread
import VerifiedTalmud.PeaFromTheDough
import VerifiedTalmud.FestivalReadingsFromLeviticusAndNumbers
import VerifiedTalmud.RavaAndTheTempleObjection
import VerifiedTalmud.ShabbatonMeansRest
import VerifiedTalmud.VisitedOnTheNewYear
import VerifiedTalmud.AfflictionThatLosesTheSoul

import VerifiedTalmud.SeventhMonthIngathering
import VerifiedTalmud.AppointedTimesForAllOfferings
import VerifiedTalmud.FestivalOfferingsExtension
import VerifiedTalmud.GilgalThenJosiah
import VerifiedTalmud.ThreeLaymenFromTheFestivalsOfTheLord
import VerifiedTalmud.SparingIsraelsMoneyAndTheLamp
import VerifiedTalmud.AlMeansAdjacent
import VerifiedTalmud.FrankincenseBesideTheRow

import VerifiedTalmud.HalfForAaron
import VerifiedTalmud.YosefAndTheCalfObjection
import VerifiedTalmud.FloggedOneDoesNotPayExceptWhereIncluded
import VerifiedTalmud.GivingMeansMoneyForInjury
import VerifiedTalmud.RavDidNotFallOnFace
import VerifiedTalmud.ProsbulForRichAndPoor
import VerifiedTalmud.MurdererBySword
import VerifiedTalmud.AhasuerusOpeningVerses

namespace Bible.FestivalAgreements
open Talmud Talmud.Catalog

/-! Lev.23.2 Lev.23.44 | moses | Who must declare the month sanctified?
Douay calls the feasts “which you shall call holy.” The Talmud learns from the verse about Moses that the head of the court declares it, and Rav Pappa adds the people’s answer. The month is sanctified only when both speak. -/
theorem declare (headDeclares peopleAnswer : Bool) :
    SanctifiedSanctifiedTwice.sanctified headDeclares peopleAnswer = true ↔ headDeclares = true ∧ peopleAnswer = true := by
  have k := (SanctifiedSanctifiedTwice.textualCase peopleAnswer).2
  revert k; cases headDeclares <;> cases peopleAnswer <;> decide

/-! Lev.23.2 Lev.23.44 |  | How many times is “sanctified” said?
The Hebrew says “holy convocations” in the plural, so the answer is said at least twice. A count is left unchanged by that minimum exactly when it already reaches two. -/
theorem twice (n : Nat) : SanctifiedSanctifiedTwice.answers n = n ↔ 2 ≤ n := by
  have k := (SanctifiedSanctifiedTwice.consequence n).2
  unfold SanctifiedSanctifiedTwice.answers at *
  omega

/-! Lev.23.18 |  | Do the lambs wait for the loaves?
Douay lists the lambs “with the leaves.” The baraita makes the lambs an obligation even without the bread, once the bread’s obligation has begun on entering the land. The lambs depend on that obligation alone. -/
theorem lambs (obligationBegan breadAvailable : Bool) :
    LambsBeforeTheBread.lambsOffered obligationBegan breadAvailable = true ↔ obligationBegan = true :=
  (LambsBeforeTheBread.consequence obligationBegan breadAvailable).2

/-! Lev.23.22 Lev.19.9 |  | Can the corner still be given once the grain is dough?
The harvest rule is repeated beside the festivals. On Rabbi Yishmael’s view the corner is still separated from the dough, which refutes Abaye. Separation from dough requires both his view and kneaded grain. -/
theorem dough (yishmaelView kneaded : Bool) :
    PeaFromTheDough.fromDough yishmaelView kneaded = true ↔ yishmaelView = true ∧ kneaded = true := by
  have k := (PeaFromTheDough.consequence kneaded).2
  revert k; cases yishmaelView <;> cases kneaded <;> decide

/-! Lev.23.24 |  | Which festival readings come from Leviticus?
Passover reads the festival portion and the New Year “In the seventh month,” both from Leviticus 23. The reading comes from Leviticus exactly when the day is one of these two. -/
theorem readings (passover newYear : Bool) :
    FestivalReadingsFromLeviticusAndNumbers.fromLeviticus passover newYear = true ↔ passover = true ∨ newYear = true := by
  have k := (FestivalReadingsFromLeviticusAndNumbers.textualCase passover newYear).2
  revert k; cases passover <;> cases newYear <;> decide

/-! Lev.23.24 Num.29.1 |  | When does the Temple exception change the shofar rule?
Leviticus calls the day a sabbath and Numbers a day of trumpets. Rava compares a ban keyed to Shabbat alone with one that excepts the Temple. The two rules disagree exactly when the day is Shabbat and the place is the Temple. -/
theorem temple (sabbath temple : Bool) :
    RavaAndTheTempleObjection.blanket sabbath ≠ RavaAndTheTempleObjection.localRule sabbath temple ↔ sabbath = true ∧ temple = true :=
  (RavaAndTheTempleObjection.textualCase sabbath temple).2

/-! Lev.23.24 |  | Which verses supply remembrances and trumpets?
Douay has “a sabbath, a memorial, with the sound of trumpets.” The memorial yields remembrances and the blast yields shofarot. The verse supplies both only when both words are present. -/
theorem memorial (remembrance blast : Bool) :
    ShabbatonMeansRest.versesSupply remembrance blast = true ↔ remembrance = true ∧ blast = true :=
  (ShabbatonMeansRest.textualCase remembrance blast).2

/-! Lev.23.24 Gen.21.1 1Sa.2.21 | sarah hannah | What ties Sara and Anna to the New Year?
“The Lord visited Sara” and “the Lord visited Anna.” The Talmud links the visiting to the New Year through a word shared with Hannah’s verses. The link holds only when the word is shared and those verses tie her to the New Year. -/
theorem visited (sharesWord linkedToNewYear : Bool) :
    VisitedOnTheNewYear.visitedOnNewYear sharesWord linkedToNewYear = true ↔ sharesWord = true ∧ linkedToNewYear = true := by
  have k := (VisitedOnTheNewYear.consequence linkedToNewYear).2
  revert k; cases sharesWord <;> cases linkedToNewYear <;> decide

/-! Lev.23.27 Lev.23.29 Lev.23.30 |  | Which affliction is commanded on the day of atonement?
The soul that is not afflicted perishes from among the people. The Gemara takes the affliction to be one whose absence would cost a life, eating and drinking, and rules out forbidden relations. -/
theorem afflict (lossOfSoul forbiddenRelations : Bool) :
    AfflictionThatLosesTheSoul.isAffliction lossOfSoul forbiddenRelations = true ↔ lossOfSoul = true ∧ forbiddenRelations = false :=
  (AfflictionThatLosesTheSoul.consequence lossOfSoul forbiddenRelations).2

/-! Lev.23.39 |  | Which month is first if the ingathering is in the seventh?
Douay places the feast in the seventh month, “when you shall have gathered in all the fruits.” Rav Ḥisda counts back from that month. Six months before the seventh leaves Nisan as the first. -/
theorem ingathering (first : Nat) : first + 6 = 7 ↔ first = 1 :=
  ⟨(SeventhMonthIngathering.consequence 7 first).2 rfl, fun h => by omega⟩

/-! Lev.23.44 Num.28.2 | moses | Which offerings override Shabbat?
Moses spoke “concerning the feasts of the Lord,” and Numbers requires the offering “in their due seasons.” An offering overrides exactly when the verse gives it an appointed time. -/
theorem appointed (appointedTime : Bool) :
    AppointedTimesForAllOfferings.overrides appointedTime = true ↔ appointedTime = true :=
  (AppointedTimesForAllOfferings.textualCase appointedTime).2

/-! Lev.23.44 |  | What does the festival list add to the daily and Paschal offerings?
The final festival verse supplies a basis even without an earlier classification. The fuller list differs from the daily and Paschal pair exactly when neither of those applies but a communal or festival ground does. -/
theorem extension (daily paschal communal festival : Bool) :
    FestivalOfferingsExtension.scheduled daily paschal communal festival ≠ (daily || paschal) ↔
      daily = false ∧ paschal = false ∧ (communal = true ∨ festival = true) :=
  (FestivalOfferingsExtension.textualCase daily paschal communal festival).2

/-! Lev.23.44 Jos.5.10 2Ki.23.21 | gilgal josiah | When is a festival’s own portion read?
Each festival reads its portion in its own time. The first day of Passover reads the Passover at Galgal and the added day reads Josias’s Passover. A festival’s own reading applies only to that festival at its time. -/
theorem ownTime (festival inItsTime : Bool) :
    GilgalThenJosiah.readOwn festival inItsTime = true ↔ festival = true ∧ inItsTime = true := by
  have k := (GilgalThenJosiah.textualCase festival).2
  revert k; cases festival <;> cases inItsTime <;> decide

/-! Lev.23.44 Num.30.2 | moses | How many laymen may release vows?
Moses spoke the feasts to the children of Israel and the vows to the princes of the tribes. Without an expert, the release requires at least three judges. -/
theorem laymen (judges : Nat) :
    ThreeLaymenFromTheFestivalsOfTheLord.mayRelease judges false = true ↔ 3 ≤ judges := by
  have k := ThreeLaymenFromTheFestivalsOfTheLord.textualCase.2
  simp [ThreeLaymenFromTheFestivalsOfTheLord.mayRelease] at *

/-! Lev.24.2 |  | Is the lamp for the Lord’s light?
Douay commands “the finest and dearest oil” for the lamps. The Talmud says God needs no light, and the lamp is a testimony. Under this model the lamp is for light only if God needs light and the lamp is not a testimony. -/
theorem lamp (godNeedsLight testimony : Bool) :
    SparingIsraelsMoneyAndTheLamp.forLight godNeedsLight testimony = true ↔ godNeedsLight = true ∧ testimony = false := by
  have k := (SparingIsraelsMoneyAndTheLamp.consequence testimony).2
  revert k; cases godNeedsLight <;> cases testimony <;> decide

/-! Lev.24.7 Exo.40.3 |  | Does “upon” the rows mean on top of them?
Douay puts the frankincense “upon them.” In Exodus the veil screens the ark but hangs before it. Rabbi reads “al” as adjacent there and for the frankincense. The adjacent reading holds on Rabbi’s view or where the literal sense is impossible. -/
theorem adjacent (rabbiView literalImpossible : Bool) :
    AlMeansAdjacent.adjacentReading rabbiView literalImpossible = true ↔ rabbiView = true ∨ literalImpossible = true := by
  have k := (AlMeansAdjacent.consequence rabbiView literalImpossible).2
  revert k; cases rabbiView <;> cases literalImpossible <;> decide

/-! Lev.24.7 |  | Is the frankincense beside the row?
Rabbi reads al as beside, as the veil hung beside the ark. The beside reading follows exactly when Rabbi’s reading is adopted. -/
theorem beside (rabbiReading : Bool) :
    FrankincenseBesideTheRow.besideTheArk (FrankincenseBesideTheRow.meaning rabbiReading) = true ↔ rabbiReading = true := by
  cases rabbiReading
  · rw [FrankincenseBesideTheRow.textualCase.2.2]
    exact ⟨fun h => absurd h (by rw [FrankincenseBesideTheRow.consequence.2.2]; decide), fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => FrankincenseBesideTheRow.consequence.2.1⟩

/-! Lev.24.9 | aaron | How is the bread shared between Aaron and his sons?
Douay says the bread “shall be Aaron’s and his sons’.” Rabbi reads half to Aaron and half to his sons together. If Aaron’s share and the sons’ share make twice Aaron’s, the two shares are equal. -/
theorem half (aaronShare sonsShare : Nat) : aaronShare + sonsShare = 2 * aaronShare ↔ aaronShare = sonsShare :=
  ⟨(HalfForAaron.consequence aaronShare sonsShare).2, fun h => by omega⟩

/-! Lev.24.18 Exo.12.16 |  | When does the scope of “eating” change the festival rule?
Exodus excepts “those things that belong to eating.” The two readings of its scope disagree only for food that suits animals but not people. -/
theorem eating (human animal : Bool) :
    YosefAndTheCalfObjection.serves human animal true ≠ YosefAndTheCalfObjection.serves human animal false ↔ human = false ∧ animal = true :=
  (YosefAndTheCalfObjection.textualCase human animal).2

/-! Lev.24.19 Lev.24.20 |  | Does one who is flogged also pay?
Rabbi Ile’a reads the retaliation verses to include conspiring witnesses and one who injures. A flogged offender pays exactly when his case is one of those included. -/
theorem flogged (case : Nat) :
    FloggedOneDoesNotPayExceptWhereIncluded.paysMoney true (FloggedOneDoesNotPayExceptWhereIncluded.included case) = true ↔ case ≤ 1 := by
  have k := FloggedOneDoesNotPayExceptWhereIncluded.textualCase.2
  simp [FloggedOneDoesNotPayExceptWhereIncluded.paysMoney, FloggedOneDoesNotPayExceptWhereIncluded.included] at *

/-! Lev.24.19 Lev.24.20 |  | Does “so shall it be given” mean money?
Douay renders “as he hath done, so shall it be done to him.” The school of Rabbi Yishmael reads the Hebrew verb of giving as money, but only in a superfluous clause. Money follows only when the verb is giving and the clause is superfluous. -/
theorem giving (usesGive superfluous : Bool) :
    GivingMeansMoneyForInjury.isMoney usesGive superfluous = true ↔ usesGive = true ∧ superfluous = true := by
  have k := (GivingMeansMoneyForInjury.consequence superfluous).2
  revert k; cases usesGive <;> cases superfluous <;> decide

/-! Lev.26.1 |  | May one prostrate on a stone floor?
Douay forbids “a remarkable stone in your land, to adore it.” Rav did not fall on his face on a stone floor. On stone, prostration is allowed only in the Temple. -/
theorem stone (temple : Bool) : RavDidNotFallOnFace.mayProstrate true temple = true ↔ temple = true :=
  (RavDidNotFallOnFace.consequence temple).2

/-! Lev.26.19 |  | Whom does the prosbul serve?
Douay has “the pride of your stubbornness.” Rav Yosef reads the word for pride as the wealthy councillors. The Talmud then holds that the enactment serves both lenders and borrowers. -/
theorem richAndPoor (wealthy poor : Bool) :
    ProsbulForRichAndPoor.benefits wealthy poor = true ↔ wealthy = true ∧ poor = true := by
  have k := (ProsbulForRichAndPoor.textualCase poor).2
  revert k; cases wealthy <;> cases poor <;> decide

/-! Lev.26.19 Deu.15.2 |  | When is a debt collectible after the Sabbatical year?
The prosbul is an arrangement that keeps a debt collectible after the release. After the Sabbatical year, collection depends on the prosbul. -/
theorem prosbul (prosbul sabbatical : Bool) :
    ProsbulForRichAndPoor.collectible prosbul sabbatical = true ↔ (sabbatical = true → prosbul = true) := by
  have k := (ProsbulForRichAndPoor.consequence prosbul).2
  revert k; cases prosbul <;> cases sabbatical <;> decide

/-! Lev.26.25 Deu.13.15 |  | Where does the murderer’s sword come from?
Douay speaks of “the sword that shall avenge my covenant.” For the condemned city the verse says “edge of the sword” explicitly. For the murderer the Talmud joins vengeance to the avenging sword. Both premises are required. -/
theorem sword (vengeance covenantSword : Bool) :
    MurdererBySword.sword vengeance covenantSword = true ↔ vengeance = true ∧ covenantSword = true :=
  (MurdererBySword.consequence vengeance covenantSword).2

/-! Lev.26.44 Est.1.1 | ahasuerus | How many periods does Shmuel match to the verse?
Douay says “I did not cast them off altogether, neither did I so despise them.” Shmuel matches five phrases to five periods. The verse of Assuerus opens the scroll. With five phrases, the total reaches ten exactly when there are five periods. -/
theorem periods (periods : Nat) : 5 + periods = 10 ↔ periods = 5 :=
  ⟨fun h => by omega, fun h => (AhasuerusOpeningVerses.consequence 5 periods).2 rfl h⟩

end Bible.FestivalAgreements
