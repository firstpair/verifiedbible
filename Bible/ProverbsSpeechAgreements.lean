import Bible.Catalog
import VerifiedTalmud.AdorningNewAndOldWares
import VerifiedTalmud.MaleWalksInFront
import VerifiedTalmud.GiftOfLearning
import VerifiedTalmud.AnxietyProverb
import VerifiedTalmud.OilForAHundredMyriads
import VerifiedTalmud.LearningInBundles
import VerifiedTalmud.HisdaDismissedTheSharecropper
import VerifiedTalmud.WrongMiriamBrought
import VerifiedTalmud.BundlesOfMishna
import VerifiedTalmud.SuddenlyAndInAnInstant
import VerifiedTalmud.PhylacteriesAndExcessiveJoy
import VerifiedTalmud.ReceivingAndPassingTheBlood
import VerifiedTalmud.OneShoeOn
import VerifiedTalmud.SickAtHomeGoToTheSage
import VerifiedTalmud.WhyEstherInvitedHaman
import VerifiedTalmud.ForgoingTheKetubahAndSustenance
import VerifiedTalmud.TorahWithoutFear
import VerifiedTalmud.DozingAtTheMomentOfWrath
import VerifiedTalmud.RoosterAtTheHourOfAnger
import VerifiedTalmud.LotWhoSeparatedFromAbraham
import VerifiedTalmud.ThreefoldTongueAndTheArrow
import VerifiedTalmud.MatzaOrMotzeForTheGroom
import VerifiedTalmud.UnworthyChildrenOfCoercion
import VerifiedTalmud.UnworthyStudentSayings
import VerifiedTalmud.ZeraAndYohananOnTwoReadingsOfSava
import VerifiedTalmud.GarmentForStrangerSurety
import VerifiedTalmud.BloodOfAStubbedThumb
import VerifiedTalmud.SlapAndRaisedHand
import VerifiedTalmud.SecretCharityAndWrath
import VerifiedTalmud.GiftAfterRepentance

namespace Bible.ProverbsSpeechAgreements
open Talmud Talmud.Catalog

/-! Pro.11.8 |  | Where does the burden fall when one buyer declines?
The account applies the exchange in the verse to a purchase refused by Rava and accepted by Rav Pappa bar Shmuel. Fixing the age of the person sold, the model distinguishes the buyer from the one who declined. (Bava Metzia 60b:4–6.) -/
theorem purchase (bought : Bool) :
    AdorningNewAndOldWares.burdened bought true = true ↔
      bought = true := by
  exact (AdorningNewAndOldWares.consequence bought).2

/-! Pro.11.21 |  | Can a large store of merit offset the deliberate look in this example?
The interpretation of the linked hands denies exemption even for great merit. At the comparison value of one hundred, the model distinguishes the purpose of looking from the act of walking alone. (Eruvin 18b:2–4.) -/
theorem merits (intendsLook : Bool) :
    MaleWalksInFront.punished intendsLook 100 = true ↔
      intendsLook = true := by
  have h := (MaleWalksInFront.consequence).2
  cases intendsLook
  · rw [h.2.2]
  · rw [h.1]

/-! Pro.11.26 | joseph | How does the word for the seller of grain point to Joseph?
The provider blessed in Proverbs is called משביר. The discussion identifies Joseph by the corresponding form with the definite article in Genesis. Replacing one term by the other preserves any proposed reading of that word. (Sanhedrin 92a:3.) -/
theorem provider (word : String) :
    word = GiftOfLearning.definite (GiftOfLearning.words[18]!) ↔
      word = GiftOfLearning.words[33]! ∧ GiftOfLearning.named Catalog.joseph = true := by
  have a := GiftOfLearning.identification
  rw [a.2.2.2.2.2.2,show GiftOfLearning.named Catalog.joseph = true from a.2.2.1]
  simp

/-! Pro.12.25 |  | Do the two responses to worry have to differ?
Putting worry out of one’s mind and telling someone else are assigned one to each of two teachers. The wording does not assign names to the individual answers. Either order works if the answers differ. (Sanhedrin 100b:6.) -/
theorem anxiety (first second : Bool) :
    AnxietyProverb.fits first second = true ↔
      first ≠ second := by
  rw [(AnxietyProverb.alternatives first second).2.2.2.2.2]
  cases first <;> cases second <;> decide

/-! Pro.13.7 |  | How much of the apparently poor seller’s credit remains unpaid?
The man who seemed poor supplied more oil on credit. Against the additional eighteen myriads, a proposed balance is correct precisely when it and the payment account for the full eighteen. (Menachot 85b:17–18.) -/
theorem oilCredit (paid balance : Nat) (within : paid ≤ 18) :
    OilForAHundredMyriads.oilDebt 18 paid = balance ↔
      balance + paid = 18 := by
  have h := (OilForAHundredMyriads.consequence paid).2 within
  omega

/-! Pro.13.11 |  | Why gather a little at a time?
The contrast between haste and gradual accumulation is read as a comparison of ways to study. The large bundle is the alternative to the gradual gathering that the model associates with growth. (Eruvin 54b:9–10.) -/
theorem bundles (bundles : Bool) :
    LearningInBundles.grows bundles = true ↔
      bundles = false := by
  exact (LearningInBundles.textualCase bundles).2

/-! Pro.13.22 |  | Does honesty alone secure the sharecropper’s place?
Rav Hisda’s example distinguishes dishonest conduct from insisting on weighing out one’s own share. The model requires honesty and also leaves the division of the produce to another. (Bava Kamma 119a:8.) -/
theorem sharecropper (weighs honest : Bool) :
    HisdaDismissedTheSharecropper.keptOn weighs honest = true ↔
      honest = true ∧ weighs = false := by
  cases honest
  · rw [(HisdaDismissedTheSharecropper.consequence weighs).2] <;> simp
  · cases weighs
    · decide
    · rw [(HisdaDismissedTheSharecropper.textualCase).2] <;> decide

/-! Pro.13.23 |  | How can the right name bring the wrong person?
In the reading about being taken without judgment, both women answer to Miriam. The story distinguishes them by occupation. Comparing the two occupational descriptions detects the mistake in either direction. (Chagigah 4b:11–12.) -/
theorem twoMiriams (sentFor brought : Bool) :
    WrongMiriamBrought.mistaken sentFor brought = true ↔
      sentFor ≠ brought := by
  exact (WrongMiriamBrought.textualCase sentFor brought).2

/-! Pro.14.4 |  | What supplies the strength in the image of the ox?
The store of Mishnah is compared to abundant grain. Sharp reasoning alone cannot replace it. Holding the reasoning ability arbitrary isolates the need for the stored material. (Sanhedrin 42a:6.) -/
theorem ox (store sharp : Bool) :
    BundlesOfMishna.torahWarrior store sharp = true ↔
      store = true := by
  have h := (BundlesOfMishna.textualCase sharp).2
  cases store
  · rw [h.2]
  · rw [h.1]

/-! Pro.14.15 Pro.22.3 |  | Why are two words for suddenness needed in the argument?
The simple person in these proverbs helps the discussion read one term as inadvertence. Only with that work already done does the other term extend the offering rule to deliberate impurity. (Keritot 9a:20–23.) -/
theorem sudden (pitom peta : Bool) :
    SuddenlyAndInAnInstant.coversDeliberate pitom peta = true ↔
      pitom = true ∧ peta = true := by
  have h := (SuddenlyAndInAnInstant.consequence peta).2
  cases pitom
  · rw [h.2] <;> simp
  · rw [h.1] <;> simp

/-! Pro.14.23 |  | What answers the rebuke for excessive joy?
The discussion quotes the first half of the proverb with the sense of sorrow or toil. The reply points to the restraining weight of phylacteries. Under this reading ordinary joy needs no such reply. (Berakhot 30b:23–25.) -/
theorem restraint (excessive wearing : Bool) :
    PhylacteriesAndExcessiveJoy.permitted excessive wearing = true ↔
      excessive = false ∨ wearing = true := by
  have h := (PhylacteriesAndExcessiveJoy.consequence wearing).2
  cases excessive
  · rw [h.2.2] <;> simp
  · cases wearing
    · rw [h.2.1] <;> decide
    · rw [h.1] <;> decide

/-! Pro.14.28 |  | Does the honour of a large assembly make every service interchangeable?
Many people take part in the offering. The model still distinguishes the act of slaughter from receiving the blood. A non-priest’s act passes the service test only on the earlier side of that boundary. (Pesachim 64b:14–16.) -/
theorem service (receiving : Bool) :
    ReceivingAndPassingTheBlood.validService false receiving = true ↔
      receiving = false := by
  have h := (ReceivingAndPassingTheBlood.textualCase).2
  cases receiving
  · rw [h.1] <;> decide
  · rw [h.2] <;> decide

/-! Pro.15.30 Pro.17.22 |  | Why does the second saying about bones suggest a reversal?
In the story one shoe is on and the other cannot be put on after good news. The two sayings about joy and grief are taken as opposite effects on the bones. The change of effect in this anecdote requires a change of news. (Gittin 56b:3–4.) -/
theorem shoe (first second : Bool) :
    OneShoeOn.swells first ≠ OneShoeOn.swells second ↔
      first ≠ second := by
  exact (OneShoeOn.consequence first second).2

/-! Pro.16.14 |  | How does the recommendation to seek a sage parallel the proverb?
In the application to illness in a household, the wise person’s role is to pray for mercy. Fixing the need in each example, the presence of the sage aligns the recommendation with the proverb’s image of pacification. (Bava Batra 116a:15.) -/
theorem intercession (sage : Bool) :
    SickAtHomeGoToTheSage.shouldGo true sage = true ↔
      SickAtHomeGoToTheSage.appeased true sage = true := by
  cases sage
  · rw [(SickAtHomeGoToTheSage.consequence true).2.2]
    decide
  · rw [(SickAtHomeGoToTheSage.textualCase true).2.1, (SickAtHomeGoToTheSage.consequence true).2.1]

/-! Pro.16.18 |  | Does pride before a fall exclude other explanations of Esther’s invitation?
One explanation is to encourage Haman’s pride before his fall. The inclusive reading of Esther’s purpose takes in reasons given by both generations of teachers. Selecting just one group of explanations fails that reading. (Megillah 15b:14–16.) -/
theorem esther (early later : Bool) :
    WhyEstherInvitedHaman.intended early later = true ↔
      early = true ∧ later = true := by
  exact (WhyEstherInvitedHaman.consequence early later).2

/-! Pro.17.13 |  | Why might a loss of maintenance be called an evil return?
The objection treats relinquishing a marriage settlement as a favour to the husband. After fixing the loss of maintenance in the disputed case, that description of the concession is what makes the loss a return of evil for good. (Ketubot 53a:12.) -/
theorem repayment (favour : Bool) :
    ForgoingTheKetubahAndSustenance.evilForGood favour (!ForgoingTheKetubahAndSustenance.getsSustenance true true) = true ↔
      favour = true := by
  rw [(ForgoingTheKetubahAndSustenance.consequence favour).2]

/-! Pro.17.16 |  | Can study alone place someone outside the warning about wisdom?
The reading applies the warning to learning without fear of Heaven. Either the absence of study or the presence of fear puts a case outside this particular description. (Yoma 72b:11.) -/
theorem fear (study fear : Bool) :
    TorahWithoutFear.woe study fear = false ↔
      study = false ∨ fear = true := by
  exact (TorahWithoutFear.consequence study fear).2

/-! Pro.17.26 |  | Does provocation settle whether to curse an opponent?
The warning against punishing is applied even to the provoking opponent. The two readings differ on this case precisely over whether the restraint extends to him. (Sanhedrin 105b:9–10.) -/
theorem provocation (extendRule : Bool) :
    DozingAtTheMomentOfWrath.shouldCurse true extendRule = true ↔
      extendRule = false := by
  have h := (DozingAtTheMomentOfWrath.textualCase true).2
  cases extendRule
  · rw [h.2] <;> decide
  · rw [h.1] <;> decide

/-! Pro.17.26 |  | Would staying awake have been enough?
The man falls asleep while waiting for the hour of anger. The later reflection on mercy supplies an independent obstacle. Both wakefulness and judging the act proper would have been needed. (Avodah Zarah 4b:8–9.) -/
theorem moment (awake proper : Bool) :
    RoosterAtTheHourOfAnger.curseFulfilled awake proper = true ↔
      awake = true ∧ proper = true := by
  cases awake
  · rw [(RoosterAtTheHourOfAnger.textualCase proper).2] <;> simp
  · cases proper
    · rw [(RoosterAtTheHourOfAnger.consequence true).2.1] <;> decide
    · rw [(RoosterAtTheHourOfAnger.consequence true).2.2] <;> decide

/-! Pro.18.1 | abraham lot | Does the reproach of separation require both places of teaching?
The homily identifies the departing friend with Lot and the other party with Abraham. The law about his descendants becomes public in either of two settings, a reading in the synagogue or instruction in the study hall. (Nazir 23b:1–2.) -/
theorem departure (read taught : Bool) :
    (LotWhoSeparatedFromAbraham.separatedFrom Catalog.lot = Catalog.abraham ∧ LotWhoSeparatedFromAbraham.shameRevealed read taught = true) ↔
      read = true ∨ taught = true := by
  have who : LotWhoSeparatedFromAbraham.separatedFrom Catalog.lot = Catalog.abraham := (LotWhoSeparatedFromAbraham.textualCase).2
  rw [and_iff_right who]
  cases read
  · cases taught <;> decide
  · rw [(LotWhoSeparatedFromAbraham.consequence taught).2] <;> simp

/-! Pro.18.21 |  | How does the third tongue reach three people?
The telling, the acceptance of the report and being its target each contribute a role. With a single teller and a single subject, the total exceeds two as soon as the report gains a hearer who accepts it. The count treats roles separately. (Arakhin 15b:21–23.) -/
theorem tongue (receivers : Nat) :
    ThreefoldTongueAndTheArrow.victims 1 receivers 1 > 2 ↔
      receivers > 0 := by
  rw [(ThreefoldTongueAndTheArrow.textualCase 1 receivers 1).2.2]
  omega

/-! Pro.18.22 |  | Who hears the question about the two sayings on marriage?
The western custom contrasts the favourable finding in Proverbs with the bitter finding in Ecclesiastes. The question addresses a newly married man. The model for asking it needs the custom as well as the occasion. (Yevamot 63b:4.) -/
theorem groom (western married : Bool) :
    MatzaOrMotzeForTheGroom.askedMatza western married = true ↔
      western = true ∧ married = true := by
  have h := (MatzaOrMotzeForTheGroom.consequence married).2
  cases western
  · rw [h.2] <;> simp
  · cases married
    · decide
    · rw [h.1] <;> decide

/-! Pro.19.2 |  | Does the appeal to a marital duty permit force?
The reading of a soul without knowledge rejects forcing a spouse even when an obligation is invoked. Within this particular test the appeal to duty cannot reverse the prohibition. (Eruvin 100b:14–15.) -/
theorem coercion (duty forced : Bool) :
    UnworthyChildrenOfCoercion.permitted duty forced = true ↔
      forced = false := by
  have h := (UnworthyChildrenOfCoercion.textualCase duty).2
  cases forced
  · rw [h.2] <;> decide
  · rw [h.1] <;> decide

/-! Pro.19.10 Pro.26.8 |  | Do the two sayings about honouring a fool share a reported source?
The discussion about teaching an unworthy student cites sayings in the names of Rav Yehuda and Rabbi Zeira. Following both chains by one step reaches Rav. The comparison makes no claim about a further source. (Chullin 133a:15–16.) -/
theorem twoReports (teacher : Person) :
    UnworthyStudentSayings.source «rav-zera» = some teacher ∧ UnworthyStudentSayings.source «rav-yehudah-b-yechezkel» = some teacher ↔
      teacher = «rav» := by
  rw [(UnworthyStudentSayings.consequence).2.1,(UnworthyStudentSayings.textualCase).2]
  simp [eq_comm]

/-! Pro.19.23 |  | How can week and satiety belong to the same written saying?
One reading concerns a week without a dream and another being sated with Torah. The printed forms differ. After retaining the consonants, a proposed sequence fits either version exactly when it fits the other. (Berakhot 14a:18–19.) -/
theorem consonants (spelling : List (List Char)) :
    ZeraAndYohananOnTwoReadingsOfSava.verseA.map ZeraAndYohananOnTwoReadingsOfSava.letters = spelling ↔
      ZeraAndYohananOnTwoReadingsOfSava.verseB.map ZeraAndYohananOnTwoReadingsOfSava.letters = spelling := by
  rw [(ZeraAndYohananOnTwoReadingsOfSava.textualCase).2.2.1]

/-! Pro.20.16 |  | Which undertaking exposes the garment to seizure?
The imperative to take the garment is cited as evidence of the guarantor’s liability. The model singles out assuming responsibility for a stranger. Being acquainted with the debtor is not the specified undertaking. (Bava Batra 173b:11.) -/
theorem garment (guaranteed : Bool) :
    GarmentForStrangerSurety.seized guaranteed = true ↔
      guaranteed = true := by
  exact (GarmentForStrangerSurety.textualCase guaranteed).2

/-! Pro.20.24 |  | What is still required when the journey is for a commandment?
In the discussion of guided steps, the comparison of a bleeding injury to an offering is restricted. Even on the specified journey, Rava requires the right thumb and a second blow. (Chullin 7b:15.) -/
theorem misstep (rightThumb second : Bool) :
    BloodOfAStubbedThumb.atones rightThumb second true = true ↔
      rightThumb = true ∧ second = true := by
  rw [(BloodOfAStubbedThumb.consequence rightThumb second).2]
  simp

/-! Pro.20.25 |  | Must the blow have landed before the rebuke?
The account of striking is followed by the wording addressed to the man who would strike. The latter supplies the case of a hand already raised. When no blow has landed the gesture makes the difference. (Sanhedrin 58b:18–19.) -/
theorem raisedHand (raised : Bool) :
    SlapAndRaisedHand.calledWicked raised false = true ↔
      raised = true := by
  have h := (SlapAndRaisedHand.consequence raised).2
  cases raised
  · rw [h.2.1]
  · rw [h.1]

/-! Pro.21.14 |  | Does the secret gift subdue both anger and wrath?
The two effects occupy separate places in the comparison. Both readings subdue anger. Only the reading other than Rabbi Yitzhak’s also credits the hidden gift with subduing wrath. (Bava Batra 9b:7.) -/
theorem hiddenGift (yitzhak : Bool) :
    SecretCharityAndWrath.subdued true true yitzhak = (true, true) ↔
      yitzhak = false := by
  have h := (SecretCharityAndWrath.textualCase).2
  cases yitzhak
  · rw [h.1] <;> decide
  · rw [h.2] <;> decide

/-! Pro.21.27 |  | Can an accepted offering supply a forgiveness still missing in Rava’s argument?
For the neglected positive commandment considered here, the unrepentant offering is rejected, while repentance already brings forgiveness. Acceptance therefore carries both repentance and forgiveness. This is the distinction behind describing the offering as a gift. (Zevachim 7b:7.) -/
theorem giftAfterRepentance (repent accepted forgiven : Prop) (h : GiftAfterRepentance.needed «rava» repent accepted forgiven) :
    accepted ↔
      accepted ∧ repent ∧ forgiven := by
  exact ⟨fun a => ⟨a, GiftAfterRepentance.alternatives h a⟩, fun a => a.1⟩

end Bible.ProverbsSpeechAgreements
