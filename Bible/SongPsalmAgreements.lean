import Bible.Catalog
import VerifiedTalmud.RewardForVisitingTheSick
import VerifiedTalmud.AwakenersAndStrikersAbolished
import VerifiedTalmud.WeaponsInTheMessianicAge
import VerifiedTalmud.ShegalAsConsortOrDog
import VerifiedTalmud.WitnessesNotLitigantsAndNotWomen
import VerifiedTalmud.TheNameRuth
import VerifiedTalmud.ScholarsAgreeableInHalakha
import VerifiedTalmud.RavaAndTheRepetitionOfTheGodOfAbraham
import VerifiedTalmud.WordsHeardAbroad
import VerifiedTalmud.GreetingHisTeacherDaily
import VerifiedTalmud.NoPangsAtTheirDeath
import VerifiedTalmud.GehennaEndsTheyDoNot
import VerifiedTalmud.OrchardGuardsJointCapacity
import VerifiedTalmud.OathInAngerRetracted
import VerifiedTalmud.EveryOfferingToHeavenAlike
import VerifiedTalmud.AxeThatNeverReachedTheBottom
import VerifiedTalmud.ThirteenSynagogues
import VerifiedTalmud.YehoshuaBenLeviOnTheLowlyInSpirit
import VerifiedTalmud.ConceptionNearImmersion
import VerifiedTalmud.SevenNamesOfInclination
import VerifiedTalmud.FearThenLaughter
import VerifiedTalmud.TeacherColleagueStudent
import VerifiedTalmud.WomenPrayAndFixMezuzot
import VerifiedTalmud.TimeOfFavourForPrayer
import VerifiedTalmud.DaughterOfTheSonInBenjamin
import VerifiedTalmud.BenaiahThenJoabAndTheLyre
import VerifiedTalmud.MoleWithoutEyes
import VerifiedTalmud.SodomWallAndBalsam
import VerifiedTalmud.InterpretersOfSigns

namespace Bible.SongPsalmAgreements
open Talmud

/-! Psa.40.2 2Sa.13.4 |  | How does the discussion connect concern for the weak with a visit?
The commentary relates the word for weakness in the two verses. Its example of a visit to someone ill requires both the visit and the condition of the person visited. -/
theorem visit (v i : Bool) : RewardForVisitingTheSick.spared v i = true ↔ v = true ∧ i = true := by
  refine ⟨(RewardForVisitingTheSick.textualCase v i).2.2,?_⟩
  rintro ⟨rfl,rfl⟩
  exact (RewardForVisitingTheSick.textualCase true true).2.1

/-! Psa.43.23 Psa.120.4 |  | Why question the daily call to awaken?
The plea to awake is compared with the assurance that the guardian of Israel never sleeps. The model distinguishes the established practice from the objection that a daily recital might mislead. -/
theorem awaken (misleading : Bool) : AwakenersAndStrikersAbolished.abolished true misleading = true ↔ misleading = true := by
  cases misleading
  · rw [(AwakenersAndStrikersAbolished.textualCase true).2.2]
  · rw [(AwakenersAndStrikersAbolished.consequence true).2.1]

/-! Psa.44.4 Psa.44.5 |  | What role does the word for splendour play in the interpretation?
The sword is in Douay 44:4. The description of beauty begins 44:5. Both are in Hebrew 45:4. The argument about poetic description uses the verse’s language of splendour as its criterion for ornament. This checks only the interpretation of that word. -/
theorem splendour (s : Bool) : WeaponsInTheMessianicAge.ornament s = true ↔ s = true :=
  (WeaponsInTheMessianicAge.consequence s).2

/-! Psa.44.10 |  | Does the second explanation give the same meaning to shegal in both settings?
The discussion compares the psalm’s royal setting with a passage about Cyrus. Its second answer restricts the alternative sense to the latter context, leaving the consort reading available in the psalm. -/
theorem consort (cyrus : Bool) : ShegalAsConsortOrDog.meansDog 2 cyrus = true ↔ cyrus = true := by
  cases cyrus
  · rw [ShegalAsConsortOrDog.consequence.2.1]
  · rw [ShegalAsConsortOrDog.consequence.2.2]

/-! Psa.44.14 |  | What rules out the proposed reading about litigants?
The discussion considers whether another passage concerns witnesses or litigants. In this argument, a description restricted to men cannot exhaust the litigants if women also bring cases. -/
theorem litigants (men women : Bool) : WitnessesNotLitigantsAndNotWomen.versAboutLitigants men women = false ↔ men = true ∧ women = true :=
  (WitnessesNotLitigantsAndNotWomen.textualCase men women).2

/-! Psa.45.9 | ruth david | How does the wordplay about names apply to Ruth?
The commentary connects Ruth’s name to David’s songs of praise. In its model, the proposed meaning fits when it agrees with the destiny attributed to her line. -/
theorem ruth (destiny : Bool) : TheNameRuth.nameFits true destiny = true ↔ destiny = true := by
  cases destiny
  · rw [(TheNameRuth.textualCase false).2.2.1]
  · rw [(TheNameRuth.textualCase true).2.1]

/-! Psa.46.4 |  | What does the interpretation ask of scholars discussing law?
The wordplay in this reading connects a gracious manner with a particular setting. The model combines the two conditions before attributing attention from heaven. -/
theorem scholars (pleasant law : Bool) : ScholarsAgreeableInHalakha.heavenListens pleasant law = true ↔ pleasant = true ∧ law = true :=
  (ScholarsAgreeableInHalakha.consequence pleasant law).2

/-! Psa.46.10 | abraham | Is every repetition of the God of Abraham part of the psalm?
The imported passage contains the phrase three times. Two occurrences touch at the transition from quotation to comment. The count describes the discussion as a whole. -/
theorem repeated (n : Nat) : n = RavaAndTheRepetitionOfTheGodOfAbraham.hits.length ↔ n = 3 := by
  rw [RavaAndTheRepetitionOfTheGodOfAbraham.textualCase.2.1]

/-! Psa.47.3 Gen.50.5 |  | Do reports of two words require visits to two places?
The discussion uses expressions heard abroad to interpret biblical wording. Its record for Resh Lakish gives two expressions but only one place, so the two counts need not match. -/
theorem words (p w : Nat) :
    (p = WordsHeardAbroad.placesVisited Talmud.Catalog.«rabbi-shimon-b-lakish» ∧ w = WordsHeardAbroad.wordsReported Talmud.Catalog.«rabbi-shimon-b-lakish») ↔
    p = 1 ∧ w = 2 := by
  rw [WordsHeardAbroad.consequence.2.2.2,WordsHeardAbroad.consequence.2.2.1]

/-! Psa.48.10 Psa.48.11 |  | Which encounters enter the comparison about greeting a teacher?
Hebrew 49:10 joins living on with avoiding the pit. Douay begins 48:11 with the second clause. The story contrasts seeing the wise after death with visiting them during life. The imported comparison accepts either case. It expresses the teaching in the account, without predicting an individual lifespan. -/
theorem greeting (death life : Bool) : GreetingHisTeacherDaily.livesLonger death life = true ↔ death = true ∨ life = true :=
  (GreetingHisTeacherDaily.consequence death life).2

/-! Psa.48.14 |  | How many words enter the expansion about anxiety and sadness?
The discussion expands a phrase into two expressions. Keeping the first and omitting the second gives a count of one instead of two. -/
theorem expansion (both first : Nat) :
    (both = NoPangsAtTheirDeath.acronym true true ∧ first = NoPangsAtTheirDeath.acronym true false) ↔ both = 2 ∧ first = 1 := by
  rw [NoPangsAtTheirDeath.textualCase.2.1,NoPangsAtTheirDeath.textualCase.2.2]

/-! Psa.48.15 1Ki.8.13 |  | What does it mean for one duration to exceed another?
The interpretation compares two durations without supplying a calendar. If the second consists of the first plus an interval, the comparison is strict exactly when that interval is positive. -/
theorem duration (g extra s : Nat) (sum : g + extra = s) : g < s ↔ 0 < extra := by
  exact ⟨by omega,(GehennaEndsTheyDoNot.textualCase g extra s).2 sum⟩

/-! Psa.49.4 |  | How can the two orchard guards act together?
In the parable, one guard can see and the other can move. Neither has both capacities alone. Given a first guard who can see and cannot move and a second who cannot see, joint capacity depends on the second guard’s mobility. -/
theorem guards (moves : Bool) : OrchardGuardsJointCapacity.capable (true || false) (false || moves) = true ↔ moves = true := by
  have h := (OrchardGuardsJointCapacity.consequence true false false moves).2
    ⟨(OrchardGuardsJointCapacity.textualCase true moves).2.1,(OrchardGuardsJointCapacity.textualCase true moves).2.2.1⟩
  exact h.trans (by cases moves <;> decide)

/-! Psa.49.5 |  | How does retraction affect the oath in the interpretation?
The account joins the covenant to a discussion of an oath made in anger. In that case, retraction and continued force are opposed in the model. -/
theorem oath (retracted : Bool) : OathInAngerRetracted.bindingOath true retracted = false ↔ retracted = true := by
  rw [(OathInAngerRetracted.consequence retracted).2.1]
  cases retracted <;> decide

/-! Psa.49.10 Psa.49.12 |  | Can the size of an offering replace its intention?
The psalm denies that the creatures of the world must be supplied to God. The interpretation compares one unit and a hundred given with the same intention. Their modeled acceptance agrees. -/
theorem offerings (result : Bool) :
    result = EveryOfferingToHeavenAlike.pleasing 1 true ↔ result = EveryOfferingToHeavenAlike.pleasing 100 true := by
  rw [(EveryOfferingToHeavenAlike.textualCase 1).2.1]

/-! Psa.49.11 |  | Why does the travel story distinguish appearance from the water below?
The psalm names birds. In the story attached to it a bird appears to stand in shallow water, but the narrator describes turbulence below. With the appearance held fixed, turbulence reverses the verdict in the story. This is a literary comparison. -/
theorem water (turbulent : Bool) : AxeThatNeverReachedTheBottom.safeToBathe true turbulent = false ↔ turbulent = true := by
  cases turbulent
  · rw [(AxeThatNeverReachedTheBottom.textualCase false).2.2.2]; decide
  · rw [(AxeThatNeverReachedTheBottom.textualCase true).2.1]; decide

/-! Psa.49.16 Jer.4.30 |  | How does the account reach thirteen synagogues?
The two quotations occur during a sequence of visits. The first synagogue and the twelve that follow give a total of thirteen. -/
theorem visits (first later n : Nat) (a : first = 1) (b : later = 12) :
    n = first + later ↔ n = 13 := by
  rw [(ThirteenSynagogues.consequence first later).2 a b]

/-! Psa.49.23 Psa.50.19 |  | How does the commentary compare a lowly spirit with offerings?
The teaching distinguishes the offerings brought from the full set credited by analogy. Its attribution of the full set to the lowly in spirit does not change the number physically brought. -/
theorem lowly (brought total credited : Nat) :
    credited = YehoshuaBenLeviOnTheLowlyInSpirit.creditedOfferings true brought total ↔ credited = total := by
  rw [(YehoshuaBenLeviOnTheLowlyInSpirit.textualCase brought total).2.1]

/-! Psa.50.7 Psa.50.9 |  | Does the second quotation supply an additional source or replace the first?
The discussion offers an alternative verse about cleansing after quoting the earlier line. Count one source in each position. The count concerns citations, without making a medical claim. -/
theorem alternatives (a b n : Nat) (first : a = 1) (second : b = 1) :
    n = ConceptionNearImmersion.sources a b ↔ n = 2 := by
  rw [(ConceptionNearImmersion.consequence a b).2 first second]

/-! Psa.50.12 Deu.10.16 | moses david | Where do Moses and David occur in the list of names for the inclination?
The homily assigns an order to its speakers. The two passages about the heart are linked to the second and third positions respectively. -/
theorem namers (m d : Option Nat) :
    (m = SevenNamesOfInclination.namer Catalog.moses ∧ d = SevenNamesOfInclination.namer Catalog.david) ↔
    m = some 2 ∧ d = some 3 := by
  unfold Catalog.moses Catalog.david
  rw [SevenNamesOfInclination.textualCase.2.1,SevenNamesOfInclination.textualCase.2.2]

/-! Psa.51.8 |  | How can fear and laughter occur in the same account?
The interpretation places fear before a change and laughter at or after it. Such a dividing point exists exactly when fear precedes laughter. -/
theorem order (fear laugh : Nat) :
    (∃ change, fear < change ∧ change ≤ laugh) ↔ fear < laugh := by
  constructor
  · rintro ⟨c,a,b⟩
    exact (FearThenLaughter.textualCase fear c laugh).2 a b
  · exact fun h => ⟨laugh,h,Nat.le_refl _⟩

/-! Psa.54.14 Psa.54.15 | david | How many roles are distinguished in the account of David’s companion?
The comparison moves through teacher, colleague and student. Counting each role once gives three descriptions of one relationship. -/
theorem roles (t c s n : Nat) (a : t = 1) (b : c = 1) (d : s = 1) :
    n = t + c + s ↔ n = 3 := by
  rw [(TeacherColleagueStudent.textualCase t c s).2 a b d]

/-! Psa.54.18 |  | Does the reference to set hours decide the discussion of prayer?
The passage lists evening, morning and noon. In the imported argument, treating prayer as a plea for mercy gives the same verdict under either classification of the times. -/
theorem times (a b : Bool) : WomenPrayAndFixMezuzot.obligated a true = true ↔ WomenPrayAndFixMezuzot.obligated b true = true := by
  rw [(WomenPrayAndFixMezuzot.textualCase a).2,(WomenPrayAndFixMezuzot.textualCase b).2]

/-! Psa.54.19 Job.36.5 |  | What two conditions appear in the account of communal prayer?
The discussion reads the psalm’s reference to many together with the passage in Job. It distinguishes participation in a community from the act of prayer itself. -/
theorem communal (community prayer : Bool) :
    TimeOfFavourForPrayer.notRejected community prayer = true ↔ community = true ∧ prayer = true :=
  (TimeOfFavourForPrayer.consequence community prayer).2

/-! Psa.54.20 |  | Can two readings disagree about whether someone left a successor?
Consider a person who left a student but no son. The answer depends on which kind of succession the interpreter has in view. -/
theorem successor (studentView : Bool) :
    DaughterOfTheSonInBenjamin.lacksSuccessor false true studentView = true ↔ studentView = false := by
  cases studentView
  · rw [DaughterOfTheSonInBenjamin.consequence.2.1]; decide
  · rw [DaughterOfTheSonInBenjamin.consequence.2.2]; decide

/-! Psa.56.9 | david | Who appears at either end of the list of advisers in the lyre discussion?
The account about David’s lyre also sets out an order of consultation. The first and last entries of the imported list identify Benaiah and Joab. -/
theorem advisers (first last : Option Person) :
    (first = BenaiahThenJoabAndTheLyre.counsel.head? ∧ last = BenaiahThenJoabAndTheLyre.counsel.getLast?) ↔
    first = some Talmud.Catalog.«beniyahu» ∧ last = some Talmud.Catalog.«yoav» := by
  rw [BenaiahThenJoabAndTheLyre.textualCase.2.1,BenaiahThenJoabAndTheLyre.textualCase.2.2]

/-! Psa.57.9 |  | What distinction does the discussion make about the creature in its reading?
The Douay line uses the image of melting wax. The commentary reads the Hebrew differently. The following equivalence records the classification inside the imported model, without treating it as a claim about zoology. -/
theorem creature (mole : Bool) : MoleWithoutEyes.hasEyes mole = false ↔ mole = true :=
  (MoleWithoutEyes.textualCase mole).2

/-! Psa.58.7 Job.24.16 Psa.61.4 |  | How does the account of Sodom use the two images of a wall and a scent?
The discussion distinguishes two stories of theft. The model has two conditions for each account. Both descriptions hold exactly when each pair is satisfied. -/
theorem stories (a b c d : Bool) :
    (SodomWallAndBalsam.robbedByWall a b = true ∧ SodomWallAndBalsam.robbedByScent c d = true) ↔
    (a = true ∧ b = true) ∧ (c = true ∧ d = true) := by
  rw [(SodomWallAndBalsam.textualCase a b).2,(SodomWallAndBalsam.consequence c d).2]

/-! Psa.59.9 |  | What order do the interpreters give the first two identifications?
The discussion numbers the phrases from zero. Its opening identifications are Ahab and Manasseh. These belong to the interpretation of the place names. -/
theorem signs (a b : Option Person) :
    (a = InterpretersOfSigns.reading 0 ∧ b = InterpretersOfSigns.reading 1) ↔
    a = some Talmud.Catalog.«ahab» ∧ b = some Talmud.Catalog.«menasseh-(king-of-judah)» := by
  rw [InterpretersOfSigns.textualCase.2,InterpretersOfSigns.consequence.2.1]

end Bible.SongPsalmAgreements
