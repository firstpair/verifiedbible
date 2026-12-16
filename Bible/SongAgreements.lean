import VerifiedTalmud.DimiSongVerseSequence
import VerifiedTalmud.LeaveThisElderWorthyOfGlory
import VerifiedTalmud.BarleyBetweenTheHooves
import VerifiedTalmud.DeepCallsToDeepAtTheLibation
import VerifiedTalmud.ScarAndVoiceBlemish
import VerifiedTalmud.ThreeExposuresNamed
import VerifiedTalmud.JudgeBetweenDangers
import VerifiedTalmud.SixtyArmedAroundSolomonsBed
import VerifiedTalmud.SixtyMightyMenAroundTheBed
import VerifiedTalmud.SolomonAndTheThousandAndTwoHundred
import VerifiedTalmud.WhiteGarmentsAndTheWeddingDay
import VerifiedTalmud.GehennaAndTheGoldenAltarCoating
import VerifiedTalmud.VineAndFigDreams
import VerifiedTalmud.TeachingTheChariot
import VerifiedTalmud.GamalielFieldsAndGardens
import VerifiedTalmud.RetreatAndReturnAtSinai
import VerifiedTalmud.BlackenedFaceForTorah
import VerifiedTalmud.AbrahamRaisesTheRebellious
import VerifiedTalmud.DrainpipesFromCreationToTheDepths
import VerifiedTalmud.RavaPsalmThreeInvocations
import VerifiedTalmud.OneClusterOfThree
import VerifiedTalmud.LipsMoveInTheGrave
import VerifiedTalmud.LipsMovingInTheGrave
import VerifiedTalmud.MandrakesAndTheYouthsOfIsrael
import VerifiedTalmud.CedarRotAndTheDivineVoice
import VerifiedTalmud.BrideAtEaseInHerFatherInLawsHouse
import VerifiedTalmud.BrideEagerForHerFathersHouse
import VerifiedTalmud.EilamAndTheWallOfTorah
import VerifiedTalmud.SandAndTheWall
import VerifiedTalmud.LeviathanFeastAndMarket

namespace Bible.SongAgreements
open Talmud

/-! Sng.1.1 |  | Does the discussion follow the order of the poem?
The speaker comments on a later clause before returning to the opening words. The advice comes five words after that return. Compare positions in the discussion, using zero as the first position. -/
theorem order (n : Nat) :
    (DimiSongVerseSequence.firstCitation < DimiSongVerseSequence.openingWords ∧ DimiSongVerseSequence.advice = n) ↔ DimiSongVerseSequence.openingWords + 5 = n := by
  rw [DimiSongVerseSequence.consequence.2]
  exact ⟨And.right, fun h => ⟨DimiSongVerseSequence.textualCase.2.1,h⟩⟩

/-! Sng.1.3 |  | Why does the elder remain?
The discussion applies the invitation to follow to the elder’s ascent. Even granting the angels’ wish to push him away, the judgment that he deserves honor changes the outcome. -/
theorem elder (worthy : Bool) :
    LeaveThisElderWorthyOfGlory.pushedAway true worthy = false ↔ worthy = true := by
  cases worthy
  · rw [(LeaveThisElderWorthyOfGlory.textualCase false).2.2.1]; decide
  · rw [(LeaveThisElderWorthyOfGlory.textualCase true).2.1]; simp

/-! Sng.1.6 Sng.1.7 |  | How does the reading move from the flock to the people?
The speaker asks for a path to avoid wandering. The response names the young goats. A later wordplay takes the expression as referring to bodies. The alternative interpretation requires both adopting the new reading and setting aside the literal one. -/
theorem flock (alternative discardLiteral : Bool) :
    BarleyBetweenTheHooves.readsBodies alternative discardLiteral = true ↔ alternative = true ∧ discardLiteral = true := by
  exact (BarleyBetweenTheHooves.consequence alternative discardLiteral).2

/-! Sng.2.12 |  | What brings the two depths into the festival reading?
The appearance of flowers enters a discussion of rain. The call from deep to deep is linked to the water libation at Sukkot. Hold the libation fixed and vary the festival setting. -/
theorem deep (festival : Bool) :
    DeepCallsToDeepAtTheLibation.deepCalls true festival = true ↔ festival = true := by
  rw [(DeepCallsToDeepAtTheLibation.textualCase festival).2]

/-! Sng.2.14 |  | Why does one favorable observation leave another question open?
The verse praises a voice. In a historical legal discussion two independent criteria are considered. Excluding the first alone leaves the outcome dependent on the second. -/
theorem voice (second : Bool) :
    ScarAndVoiceBlemish.blemish false second = false ↔ second = false := by
  rw [(ScarAndVoiceBlemish.consequence false second).2]
  simp

/-! Sng.2.14 |  | Which teacher cites the voice of the dove?
In the paragraph about three teachings, Shmuel’s statement is second. The zero-based list places it between those of Rav Ḥisda and Rav Sheshet. -/
theorem teacher (p : Person) :
    ThreeExposuresNamed.taught 1 = p ↔ Catalog.«shmuel-(amora)» = p := by
  rw [ThreeExposuresNamed.textualCase.2.2.1]

/-! Sng.3.7 Sng.3.8 | solomon | Does a division of sixty require two equal groups?
The poem gives sixty and mentions fear at night. The judicial analogy considers two dangers. For any division of the sixty into two groups one must contain at least thirty. Only when neither exceeds thirty must the division be equal. -/
theorem division (a b : Nat) (total : a+b = 60) :
    (30 ≤ a ∨ 30 ≤ b) ∧ (a ≤ 30 ∧ b ≤ 30) ↔ a = 30 ∧ b = 30 := by
  constructor
  · omega
  · intro h
    exact ⟨(JudgeBetweenDangers.consequence 60 a b).2 rfl total,by omega⟩

/-! Sng.3.7 | solomon | Do the two ways of counting give the same total?
One account counts the entire company together. Another gives a count of sixty for the full company. Compare a single group of arbitrary size to that fixed total. -/
theorem company (n : Nat) :
    SixtyMightyMenAroundTheBed.guards n 1 = SixtyArmedAroundSolomonsBed.armed 60 true ↔ n = 60 := by
  rw [(SixtyMightyMenAroundTheBed.textualCase n).2.2, (SixtyArmedAroundSolomonsBed.textualCase n).2.1]

/-! Sng.3.7 Sng.8.12 | solomon | Is the keepers’ share a fifth or a sixth?
The vineyard gives a thousand to Solomon and two hundred to its keepers. Shmuel’s calculation takes a sixth of the combined sum. A fifth uses only Solomon’s portion. Either equation fixes the same share. -/
theorem vineyard (k x : Nat) (positive : 0 < k) :
    6*x = SolomonAndTheThousandAndTwoHundred.royal k + x ↔ 5*x = SolomonAndTheThousandAndTwoHundred.royal k := by
  rw [(SolomonAndTheThousandAndTwoHundred.consequence k x).2]
  have h := ((SolomonAndTheThousandAndTwoHundred.textualCase k).2 positive).2.1
  omega

/-! Sng.3.11 Pro.31.30 Pro.31.31 | solomon | Who borrows white garments when the aim is to spare embarrassment?
The festival account joins the king’s wedding day with a call to look beyond beauty. When avoiding shame governs the custom, possession of a garment makes no difference. -/
theorem borrowed (owns : Bool) :
    WhiteGarmentsAndTheWeddingDay.mustBorrow owns true = true ↔ WhiteGarmentsAndTheWeddingDay.mustBorrow (!owns) true = true := by
  exact iff_of_true (WhiteGarmentsAndTheWeddingDay.textualCase owns).2 (WhiteGarmentsAndTheWeddingDay.textualCase (!owns)).2

/-! Sng.4.3 Sng.6.6 |  | What remains common to the two pomegranate readings?
The same fruit appears in two descriptions. The discussions compare fullness of good deeds to the seeds within. Set aside the separate premises concerning a scholar and the altar coating. Both arguments then turn on fullness. -/
theorem seeds (full : Bool) :
    GehennaAndTheGoldenAltarCoating.spared false full = true ↔ AbrahamRaisesTheRebellious.spared false full = true := by
  cases full
  · rw [(GehennaAndTheGoldenAltarCoating.consequence false).2.2, (AbrahamRaisesTheRebellious.textualCase false).2.2.2]
  · rw [(GehennaAndTheGoldenAltarCoating.consequence true).2.1, (AbrahamRaisesTheRebellious.textualCase true).2.2.1]

/-! Sng.4.3 Sng.8.2 |  | How many size classes does the dream interpretation consider?
The poem supplies the cut fruit and the juice of pomegranates. The discussion distinguishes small and large pomegranates. Count one case in each class without counting a citation as another class. -/
theorem fruit (n : Nat) :
    n = 1 + 1 ↔ n = 2 := by
  exact (congrArg (n = ·) ((VineAndFigDreams.consequence 1 1).2 rfl rfl)).to_iff

/-! Sng.4.11 Ezk.2.1 |  | Does a request after teaching compel disclosure?
The image of honey and milk under the tongue supplies an argument for keeping certain matters unspoken. Under that restriction a request leaves the outcome unchanged. -/
theorem honey (asked : Bool) :
    TeachingTheChariot.revealed asked true = false ↔ TeachingTheChariot.revealed false true = false := by
  exact iff_of_true (TeachingTheChariot.textualCase asked).2 (TeachingTheChariot.textualCase false).2

/-! Sng.4.13 |  | What does adding fields to gardens change?
The orchard image supports one meaning of a disputed property term. A broader sale changes the result precisely for property classified as field but not garden. -/
theorem orchard (garden field : Bool) :
    GamalielFieldsAndGardens.expandedSale garden field ≠ GamalielFieldsAndGardens.firstSale garden field ↔ field = true ∧ garden = false := by
  exact (GamalielFieldsAndGardens.textualCase garden field).2

/-! Sng.5.6 Psa.67.10 |  | Does returning to the starting point mean no distance was traveled?
The soul departing at a word enters the Sinai narrative. Each retreat and return adds twenty-four mil while the net displacement is zero. Assume the same distance on each leg. -/
theorem returnPath (n distance : Nat) :
    (RetreatAndReturnAtSinai.outward n + RetreatAndReturnAtSinai.outward n = distance ∧ RetreatAndReturnAtSinai.outward n - RetreatAndReturnAtSinai.outward n = 0) ↔ 24*n = distance := by
  rw [(RetreatAndReturnAtSinai.consequence n).2.1, (RetreatAndReturnAtSinai.consequence n).2.2]
  simp

/-! Sng.5.15 |  | When does the comparison with Lebanon give the same result twice?
The reading links hardship in study with reward. Within that interpretation a difference in the stated effort is exactly what distinguishes the two modeled outcomes. -/
theorem effort (a b : Bool) :
    BlackenedFaceForTorah.reward a = BlackenedFaceForTorah.reward b ↔ a = b := by
  exact (BlackenedFaceForTorah.consequence a b).2

/-! Sng.7.1 Isa.5.1 Isa.5.2 Num.28.7 |  | What connects the channels to the depths?
In the Temple reading the hollows in the poem become channels for libations. The vineyard’s vat supplies another image. Given hollow channels, reaching the depths still depends on adopting Rabbi Yosei’s interpretation. -/
theorem channels (yose : Bool) :
    DrainpipesFromCreationToTheDepths.descendToDepths true yose = true ↔ yose = true := by
  rw [(DrainpipesFromCreationToTheDepths.textualCase true yose).2]
  simp

/-! Sng.7.1 Psa.46.10 | abraham | Why does the discussion repeat the name of Abraham?
Rava associates the pilgrim’s steps with Abraham through the word for noble. The discussion cites the psalm and immediately repeats the expression. A third occurrence follows the contrast with other names. -/
theorem invocations (n : Nat) :
    (RavaPsalmThreeInvocations.hits.length = n ∧ 44 < RavaPsalmThreeInvocations.hits.getLast?.getD 0) ↔ 3 = n := by
  rw [RavaPsalmThreeInvocations.textualCase.2.1]
  exact ⟨And.left,fun h => ⟨h,RavaPsalmThreeInvocations.textualCase.2.2⟩⟩

/-! Sng.7.8 |  | Does grasping one branch exhaust the palm?
The discussion counts three people together as a single branch. If the palm has more than one branch, at least one remains after that first selection. -/
theorem branch (total : Nat) :
    total - 1 ≥ 1 ↔ 1 < total := by
  exact ⟨by omega, (OneClusterOfThree.consequence total).2⟩

/-! Sng.7.9 |  | When do the two readings of moving lips agree?
Both passages connect the image with repeating a teaching in someone’s name. The second states that the person is a scholar. Hold this premise fixed when comparing the two accounts. -/
theorem lips (named : Bool) :
    LipsMoveInTheGrave.lipsMove named = true ↔ LipsMovingInTheGrave.lipsMove true named = true := by
  refine Iff.trans (LipsMoveInTheGrave.textualCase named).2 ?_
  cases named
  · rw [(LipsMovingInTheGrave.textualCase true false).2.2.2]
  · rw [(LipsMovingInTheGrave.textualCase true true).2.1]

/-! Sng.7.13 |  | Can fragrance refer to a future achievement?
The discussion offers more than one application of the fragrant plants. When the first description is absent, the reading about future righteousness can still account for the fragrance. -/
theorem scent (future : Bool) :
    MandrakesAndTheYouthsOfIsrael.fragrant false future = true ↔ future = true := by
  cases future
  · rw [MandrakesAndTheYouthsOfIsrael.textualCase.2.2.2]
  · rw [MandrakesAndTheYouthsOfIsrael.textualCase.2.1]

/-! Sng.8.9 | ezra | Why contrast the silver wall with the cedar door?
The interpretation asks what would have followed if all the exiles had returned together in Ezra’s time. Fix universal return and test the remaining image of collective strength. -/
theorem cedar (wall : Bool) :
    CedarRotAndTheDivineVoice.rots wall true = false ↔ wall = true := by
  cases wall
  · rw [(CedarRotAndTheDivineVoice.textualCase true).2.2]; decide
  · rw [(CedarRotAndTheDivineVoice.textualCase true).2.1]; simp

/-! Sng.8.10 Hos.2.16 |  | Do the two accounts of the bride answer the same question?
One describes feeling at ease in a new household. The other describes eagerness to tell her family of the welcome. Grant the favorable reception and compare when both descriptions apply. -/
theorem bride (home eager : Bool) :
    (BrideAtEaseInHerFatherInLawsHouse.atEase home true = true ∧ BrideEagerForHerFathersHouse.praisedBride true eager = true) ↔ home = true ∧ eager = true := by
  rw [(BrideEagerForHerFathersHouse.consequence true eager).2]
  cases home
  · rw [(BrideAtEaseInHerFatherInLawsHouse.textualCase true).2.2]; simp
  · rw [(BrideAtEaseInHerFatherInLawsHouse.textualCase true).2.1]; simp

/-! Sng.8.8 Sng.8.10 |  | How does the wall reading distinguish learning from teaching?
Identify the teacher who takes the wall as Torah. In the comparison with Elam, learning is granted and the opportunity to teach is the remaining question. -/
theorem wall (taught : Bool) :
    EilamAndTheWallOfTorah.eilamFits (EilamAndTheWallOfTorah.wallReading true) true taught = true ↔ taught = false := by
  rw [EilamAndTheWallOfTorah.consequence.2.1, (EilamAndTheWallOfTorah.textualCase true taught).2]
  simp

/-! Sng.8.10 |  | What makes the comparison from sand to deeds work?
The argument assumes that sand suffices as a boundary. If deeds provide at least as much as the sand, they meet the same threshold. The threshold itself remains a premise. -/
theorem boundary (need sand deeds : Nat) (enough : need ≤ sand) :
    (sand ≤ deeds ∧ need ≤ deeds) ↔ sand ≤ deeds := by
  exact ⟨And.left,fun h => ⟨h,(SandAndTheWall.textualCase need sand deeds).2 enough h⟩⟩

/-! Sng.8.13 Hos.12.7 Job.40.25 | leviathan job jerusalem | How do the garden friends and the merchants enter the Leviathan account?
Job’s question names friends and merchants. The Song supplies the friends listening together and Hosea the merchant. Grant righteousness and the presence of merchants. A scholar’s place at the feast and a remainder for the market are still separate conditions. -/
theorem feast (scholar remainder : Bool) :
    (LeviathanFeastAndMarket.atTheFeast true scholar = true ∧ LeviathanFeastAndMarket.soldInMarket remainder true = true) ↔ scholar = true ∧ remainder = true := by
  rw [(LeviathanFeastAndMarket.textualCase true scholar).2]
  cases remainder
  · rw [(LeviathanFeastAndMarket.consequence true).2.2]; simp
  · rw [(LeviathanFeastAndMarket.consequence true).2.1]; simp

end Bible.SongAgreements
