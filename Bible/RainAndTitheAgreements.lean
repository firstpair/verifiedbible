import VerifiedTalmud.CrownOrStranger
import VerifiedTalmud.ConceptionAngelQuestions
import VerifiedTalmud.FearException
import VerifiedTalmud.ThreePraisesAndMore
import VerifiedTalmud.DebtSwornBeforeTheKing
import VerifiedTalmud.RaisingAndNotLoweringSanctity
import VerifiedTalmud.SwearingToKeepACommandment
import VerifiedTalmud.SongAsServiceInTheName
import VerifiedTalmud.WindsWithheldOrNot
import VerifiedTalmud.WithheldRainLabor
import VerifiedTalmud.WomanAndRainExpressions
import VerifiedTalmud.ChildrenDieForMezuzaOrFringes
import VerifiedTalmud.MezuzahOnTheRight
import VerifiedTalmud.EatingWithinSightOfShiloh
import VerifiedTalmud.PureOneWhoAteImpureSacrifice
import VerifiedTalmud.SharedPhraseAndInstruction
import VerifiedTalmud.LimbLawAndPureCattle
import VerifiedTalmud.ThreeSuperfluousSlaughterings
import VerifiedTalmud.GazelleTeachesAndLearns
import VerifiedTalmud.YishmaelAndTheWildAnimalComparison
import VerifiedTalmud.BloodAboveAndBelowRamiBarHama
import VerifiedTalmud.BloodWithoutFlesh
import VerifiedTalmud.BloodWithoutFleshAndTheHide
import VerifiedTalmud.BrickSetUpForWorship
import VerifiedTalmud.CoatingOfAWorshippedAnimal
import VerifiedTalmud.WhoBringsVoluntaryOfferingsOnTheBama
import VerifiedTalmud.SacrificeInTheTempleOfOnias
import VerifiedTalmud.IssiOrlahChallenge
import VerifiedTalmud.MeatInMilkAndBenefit
import VerifiedTalmud.MeatInMilkBenefit
import VerifiedTalmud.MeatInMilkEatingOnly
import VerifiedTalmud.BenefitBannedWhereverItSaysDoNotEat
import VerifiedTalmud.FowlInMilkLocalCustom
import VerifiedTalmud.GivingAndSellingCarcass
import VerifiedTalmud.MeatAndMilkForbiddenToEatOnly
import VerifiedTalmud.TefillinHideParable
import VerifiedTalmud.ShimonOnTithingWhatIsSown
import VerifiedTalmud.WhoHasTheBenefitOfGivingTeruma
import VerifiedTalmud.ImpureSecondTitheBoughtProduce
import VerifiedTalmud.ProduceAtTheGateOfJerusalem
import VerifiedTalmud.AbayeHeapSeparation
import VerifiedTalmud.ThrowingACoinIntoTheSea
import VerifiedTalmud.TitheTakenAtThePile
import VerifiedTalmud.MeatMilkAbomination
import VerifiedTalmud.BehemaAndHayyaIncludeEachOther
import VerifiedTalmud.SireOfAPermittedLamb
import VerifiedTalmud.PriestWhoAteBeforeTheSprinkling

namespace Bible.RainAndTitheAgreements
open Talmud

/-! Deu.10.1 Exo.25.10 |  | Who is told to make the ark?
The address to Moses is singular. Exodus uses a plural verb. In the comparison the number addressed in the first instruction is smaller than any plural count. -/
theorem ark (p : Nat) (h : 2 ≤ p) : 1 < p ↔ 2 ≤ p := by
  exact ⟨fun _ => h, (CrownOrStranger.consequence 1 p).2 rfl⟩

/-! Deu.10.12 |  | Which question is absent from the angel’s list?
The discussion contrasts the questions an angel asks about a life with the command to fear God. Fear of heaven is the exception to what is decreed. -/
theorem decree (f : Bool) : ConceptionAngelQuestions.decreed f = false ↔ f = true :=
  (ConceptionAngelQuestions.consequence f).2

/-! Deu.10.12 |  | Do the two discussions agree about the exception?
Both readings leave fear of heaven outside the class of matters assigned to heaven. Applying the second test twice to the same matter gives the same answer as the first. -/
theorem fear (f : Bool) : ConceptionAngelQuestions.decreed f = false ↔ ¬ (FearException.heaven f = true ∧ FearException.heaven f = true) := by
  exact ((ConceptionAngelQuestions.consequence f).2).trans (Iff.trans (by cases f <;> decide) (not_congr (FearException.textualCase f f).2.symm))

/-! Deu.10.12 |  | How much does the longer list add to the traditional praises?
The fixed words great, mighty and awesome form a group of three. The longer enumeration doubles the count, adding three descriptions. -/
theorem praises (n : Nat) : 6 - 3 = n ↔ n = 3 := by
  rw [(ThreePraisesAndMore.textualCase 3 6).2 rfl rfl,eq_comm]

/-! Deu.10.17 |  | What remains for the debtor after the king forgives him?
The king can pardon the slight to himself. A wrong done to the creditor remains unresolved while the creditor has yet to be appeased. -/
theorem debt (f a : Bool) : DebtSwornBeforeTheKing.pardoned f a = false ↔ f = true ∧ a = false :=
  (DebtSwornBeforeTheKing.consequence f a).2

/-! Deu.10.2 Exo.40.16 Num.16.38 |  | What does the reading place in the ark?
The discussion of preserving sanctity includes both the whole tablets and the broken ones. Neither kind is represented exactly when both are absent. -/
theorem tablets (w b : Bool) : RaisingAndNotLoweringSanctity.keptInArk w b = false ↔ w = false ∧ b = false :=
  (RaisingAndNotLoweringSanctity.consequence w b).2

/-! Deu.10.20 |  | How close is the promise of fulfilment to the oath?
The discussion links swearing in God’s name with the psalmist’s vow. In the cited words, swearing, fulfilling and observing occur in succession, two positions from first to last. -/
theorem oath (n : Nat) : SwearingToKeepACommandment.words.idxOf "נשבעתי" + 2 = n ↔ SwearingToKeepACommandment.words.idxOf "לשמור" = n := by
  have h := SwearingToKeepACommandment.textualCase.2
  omega

/-! Deu.10.8 Deu.28.47 |  | What kind of service does this reading associate with song?
The blessing is listed separately from service. The comparison with Deuteronomy’s later warning looks for service marked by joy and gladness. -/
theorem song (j g : Bool) : SongAsServiceInTheName.joyfulService j g = true ↔ j = true ∧ g = true :=
  (SongAsServiceInTheName.consequence j g).2

/-! Deu.11.17 |  | Can the heavens close while the usual winds continue?
The discussion distinguishes ordinary winds from unusual ones. In the case of withholding, only the unusual wind is withheld in this model. -/
theorem wind (t : Bool) : WindsWithheldOrNot.withheld t true = true ↔ t = false := by
  rw [(WindsWithheldOrNot.textualCase t).2]
  simp

/-! Deu.11.17 |  | Why compare the withheld rain with labor?
The interpretation describes effort that has yet to yield a result. The analogy requires both labor and the absence of birth. -/
theorem labor (p b : Bool) : WithheldRainLabor.fruitless p b = true ↔ p = true ∧ b = false :=
  (WithheldRainLabor.textualCase p b).2

/-! Deu.11.17 Gen.20.18 Gen.30.23 |  | What makes an expression common to rain and childbirth?
The reading compares closing, giving birth and remembering. To count as a shared expression the wording must occur in each setting. -/
theorem language (w r : Bool) : WomanAndRainExpressions.shared w r = true ↔ w = true ∧ r = true :=
  (WomanAndRainExpressions.textualCase w r).2

/-! Deu.11.20 Jer.2.34 |  | Why read the promise of long life beside the doorposts?
One view rests on the command to write on the doorposts followed by the promise concerning children. Its argument from proximity needs both verses. -/
theorem doorposts (m f : Bool) : ChildrenDieForMezuzaOrFringes.longLifeVerse m f = true ↔ m = true ∧ f = true := by
  cases m
  · rw [(ChildrenDieForMezuzaOrFringes.textualCase f false).2.2.1]; simp
  · cases f
    · rw [(ChildrenDieForMezuzaOrFringes.textualCase false true).2.2.2]; decide
    · rw [(ChildrenDieForMezuzaOrFringes.textualCase true true).2.1]; decide

/-! Deu.11.21 |  | Which side of the entrance is meant?
The discussion takes the direction of entry as its reference. Once entry is fixed, the right side follows the foot used to enter. -/
theorem right (r : Bool) : MezuzahOnTheRight.onRight true r = true ↔ r = true := by rw [(MezuzahOnTheRight.consequence r).2]

/-! Deu.12.13 |  | What does the second verse change about the view from Shiloh?
The first reading allows eating within sight. A proposal to extend the rule to another part of the service encounters the second verse restricting its place. -/
theorem shiloh (s v : Bool) : EatingWithinSightOfShiloh.withinSight false s v = true ↔ s = true ∧ v = false :=
  (EatingWithinSightOfShiloh.consequence s v).2

/-! Deu.12.13 Lev.17.4 |  | Does impurity of the food alone establish the stated penalty?
The discussion distinguishes the condition of the person from the condition of the food. With personal impurity absent, changing the food condition leaves the result unchanged. -/
theorem impurity (f : Bool) : PureOneWhoAteImpureSacrifice.liableKaret false f = true ↔ PureOneWhoAteImpureSacrifice.liableKaret false (!f) = true := by
  rw [(PureOneWhoAteImpureSacrifice.textualCase f).2]

/-! Deu.12.2 |  | What supports a comparison based on repeated wording?
A verbal analogy needs the expression in both passages. A single occurrence does not establish the overlap. -/
theorem phrase (a b : Bool) : SharedPhraseAndInstruction.sharedPhrase a b = true ↔ a = true ∧ b = true :=
  (SharedPhraseAndInstruction.textualCase a b).2

/-! Deu.12.21 |  | Where does the reading find its two animal categories?
The teaching looks to the herd and the flock named in the verse. Its test fails only if neither category is present. -/
theorem herds (h f : Bool) : LimbLawAndPureCattle.limbLaw h f = false ↔ h = false ∧ f = false :=
  (LimbLawAndPureCattle.consequence h f).2

/-! Deu.12.21 |  | How many additional expressions does the argument count?
The comparison brings together three occurrences from Leviticus 3, in verses 2, 8 and 13. Each supplies one item in the count. -/
theorem repetitions (n : Nat) : ThreeSuperfluousSlaughterings.extraVerses 1 1 1 = n ↔ n = 3 := by
  rw [(ThreeSuperfluousSlaughterings.textualCase 1 1 1).2 rfl rfl rfl,eq_comm]

/-! Deu.12.22 |  | How can the gazelle supply an analogy and also receive one?
The comparison with disqualified offerings runs in both directions. Transferring the rule back requires the juxtaposition and the rule in the comparison class. -/
theorem gazelle (j o : Bool) : GazelleTeachesAndLearns.needsSlaughter j o = true ↔ j = true ∧ o = true :=
  (GazelleTeachesAndLearns.textualCase j o).2

/-! Deu.12.22 |  | When do the two readings agree about wild animals?
The proposed restriction is limited to animals eligible for sacrifice. For an animal outside that category the two answers coincide. -/
theorem wild (e : Bool) : YishmaelAndTheWildAnimalComparison.excluded true e = YishmaelAndTheWildAnimalComparison.excluded false e ↔ e = false :=
  (YishmaelAndTheWildAnimalComparison.textualCase e).2

/-! Deu.12.27 |  | How does the discussion distinguish one from none?
The comparison considers a service associated with four applications. In the stated case having one meets the minimum and having none fails it. -/
theorem four (a : Bool) : BloodAboveAndBelowRamiBarHama.oneSuffices (if a then 1 else 0) 4 = true ↔ a = true := by
  cases a
  · change BloodAboveAndBelowRamiBarHama.oneSuffices 0 4 = true ↔ false = true
    rw [BloodAboveAndBelowRamiBarHama.consequence.2.2]
  · change BloodAboveAndBelowRamiBarHama.oneSuffices 1 4 = true ↔ true = true
    rw [BloodAboveAndBelowRamiBarHama.consequence.2.1]

/-! Deu.12.27 |  | When do Rabbi Eliezer and Rabbi Yehoshua disagree about the offering?
The verse places blood and flesh together. The two readings diverge when blood is available but flesh is absent. -/
theorem dispute (b f : Bool) : BloodWithoutFlesh.eliezerValid b f ≠ BloodWithoutFlesh.yehoshuaValid b f ↔ b = true ∧ f = false :=
  (BloodWithoutFlesh.consequence b f).2

/-! Deu.12.27 |  | Whose view permits the service when the flesh is missing?
The second discussion returns to the same dispute. With the flesh absent, its positive answer corresponds to Rabbi Eliezer’s view. -/
theorem absence (e : Bool) : BloodWithoutFleshAndTheHide.bloodSprinkled false e = true ↔ e = true := by rw [(BloodWithoutFleshAndTheHide.textualCase e).2]

/-! Deu.12.3 |  | When does a brick acquire the status under discussion?
The case joins a particular intention in setting up the brick with another person’s subsequent act of worship. The two facts play separate roles. -/
theorem brick (s b : Bool) : BrickSetUpForWorship.forbidden s b = true ↔ s = true ∧ b = true :=
  (BrickSetUpForWorship.textualCase s b).2

/-! Deu.12.3 |  | Why can the covering be excluded on either ground?
The discussion gives a specific exclusion and a general rule about things made for idols. Either supplies a reason in the model. -/
theorem covering (v d : Bool) : CoatingOfAWorshippedAnimal.coatingForbidden v d = true ↔ v = true ∨ d = true := by
  cases v
  · cases d
    · decide
    · rw [(CoatingOfAWorshippedAnimal.consequence false).2]; decide
  · rw [(CoatingOfAWorshippedAnimal.textualCase d).2]; simp

/-! Deu.12.8 |  | What distinguishes a voluntary offering in the private altar case?
With the obligatory category set aside, the two views agree that the voluntary character of the offering determines the result. -/
theorem voluntary (v m : Bool) : WhoBringsVoluntaryOfferingsOnTheBama.offeredOnBama v false m = true ↔ v = true := by
  cases v
  · rw [(WhoBringsVoluntaryOfferingsOnTheBama.consequence false m).2]
  · rw [(WhoBringsVoluntaryOfferingsOnTheBama.textualCase m true).2.1]

/-! Deu.12.9 |  | Why distinguish rest from inheritance?
The comparison identifies rest with Shiloh and inheritance with Jerusalem. A permanent first sanctification blocks the return to private altars after Jerusalem in the proposed model. -/
theorem rest (s p : Bool) : SacrificeInTheTempleOfOnias.bamotAfter s p = false ↔ s = false ∧ p = true :=
  (SacrificeInTheTempleOfOnias.consequence s p).2.2

/-! Deu.14.2 Exo.22.31 |  | When does an objection to the comparison matter?
Issi’s proposed inference from the fruit restriction needs a prohibition in the source and an offense in the target. Only then can a relevant difference change its force. -/
theorem challenge (b o : Bool) : IssiOrlahChallenge.supports b o false ≠ IssiOrlahChallenge.supports b o true ↔ b = true ∧ o = true :=
  (IssiOrlahChallenge.textualCase b o).2

/-! Deu.14.2 Deu.23.17 |  | Where do the two opinions about eating and benefit diverge?
One view bars both uses of meat cooked in milk. The other permits benefit apart from eating. Switching the meaning of the input between the two registers aligns the cases. -/
theorem uses (b : Bool) : MeatInMilkAndBenefit.forbidden b ≠ (!MeatInMilkEatingOnly.permitted (!b)) ↔ b = true := by
  have a := (MeatInMilkAndBenefit.consequence b).2
  have h := (MeatInMilkEatingOnly.textualCase (!b)).2
  exact Iff.trans (show MeatInMilkAndBenefit.forbidden b ≠ (!MeatInMilkEatingOnly.permitted (!b)) ↔ MeatInMilkEatingOnly.permitted (!b) = true from by rw [a]; simp) (h.trans (by cases b <;> decide))

/-! Deu.14.2 Exo.22.31 |  | What role does a prohibition in the source case play?
The discussion compares the status of the source with that of the target. Under the stated analogy a prohibition in the source suffices even without the additional ground. -/
theorem analogy (s : Bool) : MeatInMilkBenefit.benefitForbidden false s = true ↔ s = true := by
  cases s
  · decide
  · rw [(MeatInMilkBenefit.consequence false).2]

/-! Deu.14.2 |  | What remains available on the narrower reading?
This view distinguishes the prohibition of eating from other benefit. Its answer depends on which use is proposed. -/
theorem eating (e : Bool) : MeatInMilkEatingOnly.permitted e = true ↔ e = false :=
  (MeatInMilkEatingOnly.textualCase e).2

/-! Deu.14.21 |  | How can a verse about eating also permit other use?
An explicit permission to give or sell limits the proposed extension of a food prohibition to every benefit. -/
theorem exception (x : Bool) : BenefitBannedWhereverItSaysDoNotEat.benefitBanned true x = true ↔ x = false := by
  cases x
  · rw [(BenefitBannedWhereverItSaysDoNotEat.textualCase false).2]; decide
  · rw [(BenefitBannedWhereverItSaysDoNotEat.consequence true).2]; decide

/-! Deu.14.21 |  | What distinguishes fowl in the Galilean reading?
The local practice turns on the phrase about a mother’s milk. The view in the discussion excludes a species lacking that characteristic. -/
theorem fowl (m : Bool) : FowlInMilkLocalCustom.galileanForbids m = false ↔ m = false :=
  (FowlInMilkLocalCustom.textualCase m).2

/-! Deu.14.21 |  | What distinguishes giving from selling under Rabbi Yehuda’s reading?
This reading assigns a gift to the resident stranger and a sale to the foreigner. The recipient and transaction have to match. -/
theorem gift (g s : Bool) : GivingAndSellingCarcass.allowed g s true = true ↔ g = s :=
  (GivingAndSellingCarcass.consequence g s).2

/-! Deu.14.21 |  | Do the two eating-only readings permit the same use?
One register marks eating and the other marks a benefit apart from eating. Reversing the input gives the same permission in both accounts. -/
theorem agreement (b : Bool) : MeatAndMilkForbiddenToEatOnly.allowedUse true b = true ↔ MeatInMilkEatingOnly.permitted (!b) = true := by
  exact (Iff.trans (show MeatAndMilkForbiddenToEatOnly.allowedUse true b = true ↔ b = true from by rw [(MeatAndMilkForbiddenToEatOnly.textualCase b).2]) (Iff.trans (by cases b <;> decide) (MeatInMilkEatingOnly.textualCase (!b)).2.symm))

/-! Deu.14.21 Exo.13.9 |  | When do suitability for writing and permission to eat differ?
The discussion about the material for tefillin distinguishes the species from the fate of this particular animal. The two tests diverge for a permitted species whose meat is excluded in this case. -/
theorem writing (p s : Bool) : TefillinHideParable.fitForWriting p s ≠ TefillinHideParable.mayEat p s ↔ p = true ∧ s = false :=
  (TefillinHideParable.consequence p s).2

/-! Deu.14.22 |  | How does the word seed narrow the scope of the tithe?
Rabbi Shimon’s reading asks whether the fruit is suitable for sowing. In this comparison that condition excludes produce only on his view. -/
theorem sowing (f s : Bool) : ShimonOnTithingWhatIsSown.titheDue f s = false ↔ s = true ∧ f = false :=
  (ShimonOnTithingWhatIsSown.textualCase f s).2

/-! Deu.14.22 |  | When can two people claim the choice of a recipient?
The dispute arises when someone supplies produce from a personal stock on behalf of another person’s pile. Both ownership facts matter. -/
theorem owner (o f : Bool) : WhoHasTheBenefitOfGivingTeruma.producePasses o f = true ↔ o = true ∧ f = true :=
  (WhoHasTheBenefitOfGivingTeruma.textualCase o f).2

/-! Deu.14.24 Gen.43.34 |  | What does the inability to carry the tithe mean in this reading?
A comparison with portions at Joseph’s table supports reading carrying as eating. Under the stated impurity condition the remaining question is whether tithe money bought the produce. -/
theorem carry (p : Bool) : ImpureSecondTitheBoughtProduce.redeemable true p = true ↔ p = false := by
  rw [(ImpureSecondTitheBoughtProduce.textualCase p).2]
  simp

/-! Deu.14.24 |  | Which side of the city gate counts?
The discussion separates the person carrying the produce from the burden itself. In this model both must be outside for the case to count as outside. -/
theorem gate (p b : Bool) : ProduceAtTheGateOfJerusalem.countsInside p b = false ↔ p = false ∧ b = false :=
  (ProduceAtTheGateOfJerusalem.consequence p b).2

/-! Deu.14.25 |  | When does the order of separation change Abaye’s answer?
The comparison varies whether the grain had already reached the heap. The difference matters when the tithe portion has been separated and the greater contribution has not. -/
theorem heap (t g : Bool) : AbayeHeapSeparation.cleared Catalog.«abaye» true t g ≠ AbayeHeapSeparation.cleared Catalog.«abaye» false t g ↔ t = true ∧ g = false :=
  (AbayeHeapSeparation.consequence t g).2

/-! Deu.14.25 |  | When does the account of the coin in the sea distinguish a push from taking possession?
The verse speaks of money in hand. The commentary compares a visible coin in clear water with a coin already taken into someone’s hand. Only visibility together with a push without possession gives the exception in this case. -/
theorem coin (c p : Bool) : ThrowingACoinIntoTheSea.throwerLiable c p = false ↔ c = true ∧ p = true := by
  cases c
  · rw [(ThrowingACoinIntoTheSea.textualCase p false).2.2.1]; simp
  · cases p
    · rw [(ThrowingACoinIntoTheSea.textualCase false true).2.2.2]; decide
    · rw [(ThrowingACoinIntoTheSea.textualCase true true).2.1]; decide

/-! Deu.14.25 |  | Does the second account agree on what changes at the heap?
With the tithe already separated, Abaye’s test for clearing the grain and the second account’s test for an additional obligation give opposite answers when the greater contribution is still outstanding. -/
theorem pile (p : Bool) : TitheTakenAtThePile.owesTeruma true p = true ↔ AbayeHeapSeparation.cleared Catalog.«abaye» p true false ≠ true := by
  have h := (AbayeHeapSeparation.textualCase p true false).2
  exact ((TitheTakenAtThePile.textualCase p).2).trans (by exact (show p = true ↔ p = true ∧ true = true ∧ false = false from by simp).trans h.symm)

/-! Deu.14.3 |  | What makes the classifications of two cases agree?
The argument applies the food prohibition to what has been declared an abomination. The outcomes coincide exactly when the two starting classifications agree. -/
theorem abomination (a b : Bool) : MeatMilkAbomination.barred a = MeatMilkAbomination.barred b ↔ a = b :=
  (MeatMilkAbomination.consequence a b).2

/-! Deu.14.4 |  | When can the two animal terms include one another?
The discussion compares domestic and wild animals within the same dietary class. The two flags record the status of each animal, so both must carry the same classification. -/
theorem animals (a b : Bool) : BehemaAndHayyaIncludeEachOther.includes a b = true ↔ a = b :=
  (BehemaAndHayyaIncludeEachOther.textualCase a b).2

/-! Deu.14.4 |  | Which view extends permission beyond the ordinary case?
The wider reading attributed to Rabbi Eliezer adds the case of a sire outside the permitted class. Otherwise the answer follows the sire’s status. -/
theorem sire (s e : Bool) : SireOfAPermittedLamb.permitted s e = true ↔ s = true ∨ e = true := by
  cases e
  · rw [(SireOfAPermittedLamb.textualCase s).2]; simp
  · rw [(SireOfAPermittedLamb.consequence s).2]; simp

/-! Deu.14.6 Deu.14.7 |  | Why supply an explicit negative rule after a positive description?
The animal list illustrates a question about inference. A separate negative statement does work where the prohibition inferred from a positive command lacks the same force. -/
theorem explicitRule (d : Bool) : PriestWhoAteBeforeTheSprinkling.explicitNeeded d true = true ↔ d = false :=
  (PriestWhoAteBeforeTheSprinkling.consequence d).2

/-! Deu.14.25 |  | Does seeing the coin in the sea make it available for redemption?
In the story the coin is out of reach. Even when the person who pushed it is exempt, the holder cannot use it for redemption. The conjunction separates the two questions. -/
theorem unavailable (c p : Bool) : (ThrowingACoinIntoTheSea.throwerLiable c p = false ∧ ThrowingACoinIntoTheSea.mayRedeemWith false = false) ↔ c = true ∧ p = true := by
  have absent := (ThrowingACoinIntoTheSea.consequence c).2.1
  exact ⟨fun h => (coin c p).mp h.1, fun h => ⟨(coin c p).mpr h, absent⟩⟩

end Bible.RainAndTitheAgreements
