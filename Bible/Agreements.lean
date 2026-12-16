import VerifiedTalmud.AnsweringHereticsLikeRavIdit
import VerifiedTalmud.KarmelAFullKernel
import VerifiedTalmud.SeedOrderAndChild
import VerifiedTalmud.JudahsGuaranteeForBenjamin
import VerifiedTalmud.JobAfterMosesMustBeAnIsraelite
import VerifiedTalmud.MosesPresenceRequests
import VerifiedTalmud.ArkOfTheCommunityOrOfMoses
import VerifiedTalmud.BloodCalledBull
import VerifiedTalmud.SevenDaysAndOne
import VerifiedTalmud.RabbiYoseisReasoningAndTwoThousandCubits
import VerifiedTalmud.HeatReleasedPatient
import VerifiedTalmud.ImpureAndDistantStillEatMatza
import VerifiedTalmud.WomanEquatedForTheRansom
import VerifiedTalmud.AbayeOxPanel
import VerifiedTalmud.OxAimedAtOneKillsAnother
import VerifiedTalmud.OxKillsWithoutIntent
import VerifiedTalmud.AhimaazOvertookTheKushite
import VerifiedTalmud.OverMeansPrecedence
import VerifiedTalmud.OverMeansAheadThreeVerses
import VerifiedTalmud.JacobAndTheAngelWhoWept
import VerifiedTalmud.DavidKeilahReply
import VerifiedTalmud.KeilahOrder
import VerifiedTalmud.NoahsBirdsAndBeasts
import VerifiedTalmud.CommandsAtMarah
import VerifiedTalmud.JordanLodging
import VerifiedTalmud.NaamanOfferDistinction
import VerifiedTalmud.RiverFromTheHolyOfHolies
import Bible.Catalog
import VerifiedTalmud.RavenObjection
import VerifiedTalmud.ArkFeedingShifts
import VerifiedTalmud.ArkAdmissionAndClassification
import VerifiedTalmud.ArkFamilyContinuity
import VerifiedTalmud.HunaAndNoahsTimeSignals
import VerifiedTalmud.JordanHeightBounds
import VerifiedTalmud.FishVowSizes
import VerifiedTalmud.Flood
import VerifiedTalmud.KalVachomer
import VerifiedTalmud.ArkAtTheJordanAndThreeCarryings
import VerifiedTalmud.ArkAnimalEligibility
import VerifiedTalmud.WindInTheAccountOfJonah
import VerifiedTalmud.JonahAndTheThirdProphecy
import VerifiedTalmud.NoahAdditionalAnimals

namespace Bible.Agreements
open Talmud

-- The numerical assertions in Genesis leave the choice of calendar open.
def floodDate (origin month day : Nat) : Prop :=
  (origin = 1 ∨ origin = 7) ∧ month = origin + 1 ∧ day = 17

/-! Gen.7.11 | noah | Which day of the Flood is common to both calendars?
The second month is relative to a chosen year start. Restrict origins to the two reported readings, with Nisan numbered one. -/
theorem calendars (o m d : Nat) :
    floodDate o m d ↔ Flood.dated Talmud.Catalog.«rabbi-yehoshua-b-hananyah» Bible.Catalog.noah o m d ∨
                       Flood.dated Person.eliezer Bible.Catalog.noah o m d := by
  unfold Bible.Catalog.noah
  rw [Flood.spring_reading, Flood.autumn_reading]
  unfold floodDate
  omega

def generation (birth age elapsed : Nat) :=
  age = 100 ∧ elapsed = 2 ∧ birth + age = 600 + elapsed

/-! Gen.7.6 Gen.11.10 | noah shem arpachshad | How old was Shem at the Flood?
Noah is six hundred at the Flood. Shem is a hundred two years later. Birth positions count whole years in Noah’s life, without assuming the order of the sons. -/
theorem age_at_flood (birth age elapsed : Nat) :
    generation birth age elapsed ↔
    Flood.ages Bible.Catalog.noah Bible.Catalog.shem Bible.Catalog.arpachshad birth elapsed age ∧
    birth = 502 ∧ 600 - birth = 98 := by
  constructor
  · intro h
    have shared : Flood.ages Bible.Catalog.noah Bible.Catalog.shem Bible.Catalog.arpachshad birth elapsed age :=
      ⟨rfl, rfl, rfl, h.2.1, h.1, h.2.2⟩
    exact ⟨shared, Flood.birth_position _ _ _ shared⟩
  · rintro ⟨⟨_, _, _, e, a, balance⟩, _⟩
    exact ⟨a, e, balance⟩

/-! Gen.7.2 | noah | How many candidates can be set aside while keeping seven?
Model one group of seven, leaving open how the pairs are counted. Start with enough eligible animals. -/
theorem spare_animals (n excluded extra : Nat) (enough : excluded + 7 ≤ n) :
    excluded + extra + 7 ≤ n ↔
    ArkAnimalEligibility.test Talmud.Catalog.«rabbi-shmuel-b-nahmani» n (excluded + extra) := by
  have ok : ArkAnimalEligibility.test Talmud.Catalog.«rabbi-shmuel-b-nahmani» n excluded :=
    ⟨rfl, by omega, by omega⟩
  rw [ArkAnimalEligibility.criterion n excluded extra ok]
  omega

/-! Gen.7.2 Gen.8.20 Gen.9.3 | noah | Does the common permission for food distinguish two groups?
In the Talmudic reading the clean animals are distinguished by eligibility for offerings. Hold the later permission for food fixed. -/
theorem offerings (a b : Bool) :
    a ≠ b ↔ NoahAdditionalAnimals.singledOut true a ≠ NoahAdditionalAnimals.singledOut true b :=
  (NoahAdditionalAnimals.difference a b).2.symm

/-! Num.12.14 Num.12.15 | miriam | When can Miriam rejoin the camp?
Compare the stated interval with both dayo calculations. Fourteen days belongs to the uncapped comparison in Bava Kamma. -/
theorem isolation (days : Nat) :
    days = 7 ↔ days = KalVachomer.sages KalVachomer.miriam ∧
               days = KalVachomer.tarfon KalVachomer.miriam := by
  obtain ⟨hs,ht⟩ := KalVachomer.miriam_seven_days
  rw [hs,ht]
  exact ⟨fun h => ⟨h,h⟩, And.left⟩

/-! Jos.3.11 Jos.3.13 Jos.6.12 1Ki.8.3 | jordan joshua jericho | How many occasions of priestly carrying are counted?
Count one occurrence at the Jordan, one at Jericho and one at the return of the ark. The restriction to these three episodes follows Sotah. -/
theorem three_carryings (n : Nat) :
    n = 3 ↔ n = ArkAtTheJordanAndThreeCarryings.priestsCarried 1 1 1 := by
  rw [(ArkAtTheJordanAndThreeCarryings.consequence 1 1 1).2 rfl rfl rfl]

/-! Jon.4.8 | jonah | Can even one other wind still be blowing?
The indices range over the other winds. Their silence is an interpretation in Gittin, additional to the description of the east wind. -/
theorem no_other_wind (w : Nat → Bool) :
    (¬ ∃ i, w i = true) ↔ WindInTheAccountOfJonah.silenced w :=
  ⟨(WindInTheAccountOfJonah.consequence w).2, (WindInTheAccountOfJonah.textualCase w).2⟩

/-! Jon.3.1 2Ki.14.25 | jonah nineveh | Does a second call about Nineveh exclude another subject?
Use Ravina’s subject restriction in Yevamot. A third call is allowed on a different subject. -/
theorem third_call (aboutNineveh : Bool) :
    aboutNineveh = false ↔ JonahAndTheThirdProphecy.spokeAbout 3 aboutNineveh = true := by
  cases aboutNineveh
  · exact ⟨fun _ => JonahAndTheThirdProphecy.consequence.2, fun _ => rfl⟩
  · rw [JonahAndTheThirdProphecy.textualCase.2.2]
    decide

/-! Gen.7.2 Gen.7.3 Gen.8.6 Gen.8.7 | noah | When does the raven’s objection distinguish two from seven?
Compare losing the same number from each group. The raven in Sanhedrin uses the need for two survivors. Two survivors alone do not guarantee reproduction. -/
theorem raven (loss : Nat) :
    2 - loss < 2 ∧ 2 ≤ 7 - loss ↔
    RavenObjection.short Bible.Catalog.noah 2 loss ∧ ¬RavenObjection.short Bible.Catalog.noah 7 loss := by
  unfold Bible.Catalog.noah
  rw [RavenObjection.range]
  omega

/-! Gen.6.21 Gen.7.13 | noah shem | Can one feeding shift cover all the animals?
Genesis requires food for the whole ark. In Shem’s account in Sanhedrin, suppose both day feeders and night feeders need care at their own times. -/
theorem two_shifts (day night fedByDay fedByNight : Prop) (d : day) (n : night) :
    fedByDay ∧ fedByNight ↔ ArkFeedingShifts.matched Bible.Catalog.shem day night fedByDay fedByNight :=
  (ArkFeedingShifts.continuousWorkload _ _ _ _ d n).symm

/-! Gen.7.2 Gen.7.8 Gen.7.9 | noah | Can the ark test distinguish the two classifications?
Assume Rav Ḥisda’s admission test applies to both cases. This is a rule of classification in the commentary. Genesis also records unclean beasts aboard the ark. -/
theorem classification (a b first second : Bool)
    (p : ArkAdmissionAndClassification.consistent a first = true)
    (q : ArkAdmissionAndClassification.consistent b second = true) :
    a ≠ b ↔ first ≠ second :=
  not_congr ((ArkAdmissionAndClassification.consequence a b first second).2 p q).symm

/-! Gen.7.9 Gen.8.19 | noah | Can a family leave the ark without its original members?
Count one represented family with no surviving entrants. Rabbi Yoḥanan’s distinction in Sanhedrin permits continuity through descendants. -/
theorem family (entered born : Nat) :
    1 ≤ entered ∧ 1 ≤ born ↔
    ArkFamilyContinuity.test Talmud.Catalog.«rabbi-yochanan-b-napacha» entered 0 born := by
  rw [ArkFamilyContinuity.boundary]
  omega

/-! Gen.6.21 Gen.8.22 | noah | How many feeding groups are due at one signal?
Read day and night through Rav Huna’s account of light inside the ark. Under that convention a bright signal indicates night. -/
theorem signal (x : HunaAndNoahsTimeSignals.Light) :
    HunaAndNoahsTimeSignals.scheduled true x ↔ ¬HunaAndNoahsTimeSignals.scheduled false x :=
  (HunaAndNoahsTimeSignals.consequence x).2

/-! Jos.3.16 | joshua jordan | How far apart are two readings of the Jordan’s height?
Joshua describes a heap without a number. Sotah reports twelve mil and more than three hundred mil. Use whole mil and compare the readings without combining them into one height. -/
theorem height_gap (y : Nat) :
    289 ≤ y - 12 ↔ JordanHeightBounds.test Talmud.Catalog.«rabbi-elazar-b-shimon» y := by
  constructor
  · intro h
    exact Or.inr ⟨rfl, by omega⟩
  · intro h
    exact (JordanHeightBounds.criterion 12 y (Or.inl ⟨rfl,rfl⟩) h).2

/-! Jon.2.1 Jon.2.2 | jonah | Which fish sizes does a vow cover if both words are used?
The Hebrew narrative uses dag and dagah. Apply Rabbi Shimon ben Elazar’s rule for a vow to both sizes. The size rule concerns vows and leaves open whether Jonah encountered one fish or two. -/
theorem both_fish_words (dag dagah : Bool) :
    dag = true ∧ dagah = true ↔ ∀ large, FishVowSizes.forbidden dag dagah large = true := by
  constructor
  · rintro ⟨rfl,rfl⟩ large
    exact (FishVowSizes.textualCase large).2
  · intro h
    have big := (FishVowSizes.consequence dag dagah true).2.mp (h true)
    have small := (FishVowSizes.consequence dag dagah false).2.mp (h false)
    simp at big small
    exact ⟨big, small⟩

/-! Gen.8.20 | noah | Does the reading of “animal” require domestication?
Limit the domain to clean animals classified as domestic or wild. The earlier rule in Zevachim includes both categories. -/
theorem animal_classes (domestic wild : Bool) :
    (domestic = true ∨ wild = true) ↔ NoahsBirdsAndBeasts.fitBeforeTabernacle domestic wild = true := by
  constructor
  · rintro (rfl | rfl)
    · exact (NoahsBirdsAndBeasts.textualCase wild).2
    · exact (NoahsBirdsAndBeasts.consequence domestic).2.2
  · cases domestic <;> cases wild <;> decide

/-! Exo.15.25 Deu.5.12 Deu.5.16 | moses | How many obligations does the Marah reading add?
Exodus mentions ordinances. Sanhedrin takes the total as ten and seven as preexisting. Compare the difference with the length of the named list. -/
theorem at_marah (k : Nat) :
    k + 7 = 10 ↔ k = CommandsAtMarah.addedAtMarah.length := by
  rw [CommandsAtMarah.consequence.2]
  omega

/-! Jos.4.3 Jos.4.8 | joshua jordan | On which night are stones deposited?
Count only new deposits. Restrict the model to the reported twelve stones at the first lodging, with no later deposit of those same stones. -/
theorem lodging (day stones : Nat)
    (h : JordanLodging.deposit Bible.Catalog.joshua day stones) :
    day = 1 ↔ 0 < stones :=
  (JordanLodging.singleNight day stones h).1.symm

/-! 2Ki.5.15 2Ki.5.16 2Ki.5.23 | naaman elisha gehazi | Whose receipt reduced Naaman’s store?
Measure only silver in a common unit. Under the Jerusalem account Elisha refuses and the attendant accepts a positive share. -/
theorem payment (a r e g : Nat)
    (h : NaamanOfferDistinction.test Bible.Catalog.naaman Bible.Catalog.elisha
          Talmud.Catalog.gechazi a r e g) (amount : Nat) :
    r + amount = a ↔ g = amount := by
  obtain ⟨_,eq,_⟩ := NaamanOfferDistinction.criterion a r e g h
  have lt := (NaamanOfferDistinction.criterion a r e g h).1
  omega

/-! Ezk.47.1 Ezk.47.12 | ezekiel | What remains to corroborate the river teaching after the verse has been cited?
The Talmudic report requires the scriptural citation and Rabbi Yoḥanan’s agreement. Hold the first condition fixed. This is a test of the report’s two sources. -/
theorem spring_sources (sageAgrees : Bool) :
    sageAgrees = true ↔ RiverFromTheHolyOfHolies.supported true sageAgrees = true := by
  rw [(RiverFromTheHolyOfHolies.textualCase sageAgrees).2]

/-! Gen.32.26 Gen.32.28 | israel | Who prevails in the struggle at the ford?
In the angel reading, Jacob is the speaker asking for a blessing and the other party asks to be released. Party two denotes the angel. The inference about men uses this first premise. -/
theorem jacob_at_ford (party : Nat) :
    party = 2 ↔ JacobAndTheAngelWhoWept.overcame Bible.Catalog.israel = some party := by
  unfold Bible.Catalog.israel
  rw [JacobAndTheAngelWhoWept.textualCase.2]
  simp [eq_comm]

/-! 1Sa.23.2 1Sa.23.3 1Sa.23.4 | david keilah | Does the objection fall between David’s two inquiries?
Number the two replies in their reported order. Compare the reply positions in the imported Hebrew segment with the positions surrounding the objection there. -/
theorem keilah_replies (a b : Nat) :
    a = 36 ∧ b = 66 ↔ DavidKeilahReply.hits = [a,b] ∧ a < 46 ∧ 58 < b := by
  have order := DavidKeilahReply.consequence.2
  rw [DavidKeilahReply.textualCase.2] at order ⊢
  simp at order ⊢
  omega

/-! 1Sa.23.11 1Sa.23.12 | david saul keilah | Why can the first answer concern Saul if surrender was mentioned first?
Compare the written order with the order of dependence in the Jerusalem Talmud. To identify the same question the two positions must be opposite. -/
theorem keilah_order (writtenFirst orderedFirst : Bool) :
    writtenFirst ≠ orderedFirst ↔
    KeilahOrder.response writtenFirst (KeilahOrder.written Bible.Catalog.david Bible.Catalog.saul) =
    KeilahOrder.response orderedFirst (KeilahOrder.ordered Bible.Catalog.david Bible.Catalog.saul) :=
  (KeilahOrder.observationalEquivalence writtenFirst orderedFirst).symm

/-! Num.12.14 Num.12.15 | miriam | When would the two rules for limiting a stronger inference agree?
Generalize the case of Miriam to a proposed result, a prior obligation and a limit taken from the comparison case. Distinguish no increase from an increase surviving the limit. -/
theorem transfer_limit (k : KalVachomer.Inference) :
    (k.raw ≤ k.baseline ∨ k.baseline < k.source) ↔
    KalVachomer.sages k = KalVachomer.tarfon k := by
  have h := KalVachomer.disagree_iff k
  unfold KalVachomer.Defeated at h
  omega

/-! Exo.12.48 | moses | Which household member delays participation in the Passover reading?
Use Rava’s restriction to those currently eligible. The family condition fails if there exists an eligible household member who does not meet it. -/
theorem household {Member : Type} (fit ready : Member → Bool) :
    (∀ m, fit m = true → ready m = true) ↔
    ¬∃ m, HeatReleasedPatient.delays (fit m) (ready m) = true := by
  constructor
  · rintro all ⟨m,h⟩
    obtain ⟨yes,no⟩ := (HeatReleasedPatient.consequence _ _).2.mp h
    exact Bool.false_ne_true (no.symm.trans (all m yes))
  · intro no m yes
    cases eq : ready m with
    | true => rfl
    | false => exact (no ⟨m,(HeatReleasedPatient.consequence _ _).2.mpr ⟨yes,eq⟩⟩).elim

/-! Exo.12.48 Exo.12.18 | moses | Does exclusion from one part of the observance extend to the unleavened bread?
Distinguish the two foods following Pesachim. Keep the exclusion flag for the Passover offering separate from the bread rule. -/
theorem two_foods (other exclusion : Bool) :
    exclusion = true ↔ exclusion = true ∧ ImpureAndDistantStillEatMatza.eatsMatza other exclusion = true :=
  ⟨fun h => ⟨h,(ImpureAndDistantStillEatMatza.textualCase other exclusion).2⟩, And.left⟩

/-! Exo.21.29 Exo.21.30 |  | Does the wording about a man or a woman distinguish ransom coverage?
Consider only the victim category. The imported model takes the inclusive reading as a fixed condition. All other premises of that reading remain fixed. -/
theorem ransom_coverage (coverage : Bool) :
    coverage = true ↔ ∀ woman, WomanEquatedForTheRansom.ownerPaysRansom woman coverage = true := by
  constructor
  · rintro rfl woman
    exact (WomanEquatedForTheRansom.textualCase woman).2
  · intro h
    exact h true

/-! Exo.21.29 |  | What number would a parallel court rule require?
The verse mentions owner and animal together. Under the imported procedural analogy, take twenty-three for the human panel. The analogy is an additional premise. -/
theorem parallel_courts (owner animal : Nat) (h : owner = 23) :
    animal = 23 ↔ AbayeOxPanel.parallelPanel owner animal :=
  ((AbayeOxPanel.textualCase owner animal).2 h).symm

/-! Exo.21.29 Exo.21.30 |  | Do two different intent tests always agree?
Compare the owner condition with Rabba’s ransom condition, holding the intended outcome fixed. The imported discussions model distinct legal questions. -/
theorem intent_test (intent : Bool) :
    OxAimedAtOneKillsAnother.ownerLiable intent true = true ↔
    OxKillsWithoutIntent.ransomDue intent true = true := by
  rw [(OxKillsWithoutIntent.consequence intent).2]
  cases intent
  · rw [(OxAimedAtOneKillsAnother.consequence true).2.2]
  · rw [(OxAimedAtOneKillsAnother.consequence true).2.1]

/-! 2Sa.18.23 | ahimaaz | Does running alone imply that the messenger came first?
Use the actual run. Under the reading of “passed” as precedence, coming first supplies exactly the missing fact. -/
theorem messenger (passed : Bool) :
    AhimaazOvertookTheKushite.overtook true passed = true ↔
    OverMeansPrecedence.precedence true passed = true := by
  rw [(OverMeansPrecedence.textualCase true passed).2.1]
  cases passed
  · rw [(AhimaazOvertookTheKushite.textualCase true).2.2]
  · rw [(AhimaazOvertookTheKushite.textualCase true).2.1]

/-! 2Sa.18.23 Gen.33.3 Mic.2.13 | ahimaaz israel | How many examples support the reading of precedence?
Count the three passages in the parallel discussions once each. The two named sources and one alternative give the same total as the three individual contributions. -/
theorem messenger_examples (n : Nat) :
    n = OverMeansAheadThreeVerses.proofs 1 1 1 ↔
    n = AhimaazOvertookTheKushite.proofs 1 1 1 ∧ n = OverMeansPrecedence.sources 2 1 := by
  rw [(OverMeansAheadThreeVerses.textualCase 1 1 1).2 rfl rfl rfl,
      (AhimaazOvertookTheKushite.consequence 1).2.1,
      (OverMeansPrecedence.consequence 2).2 rfl]
  simp

/-! Exo.16.29 | moses | Which two distances does the discussion assign to the two clauses?
The cubit counts belong to the Talmudic interpretation of staying and going out. Exodus supplies the phrases. Fixing the smaller measure and the ratio is equivalent to the two reported measures. -/
theorem sabbath_limits (stay travel : Nat) :
    (stay = 4 ∧ travel = 500 * stay) ↔
    (stay = RabbiYoseisReasoningAndTwoThousandCubits.limit 0 ∧
     travel = RabbiYoseisReasoningAndTwoThousandCubits.limit 1) := by
  obtain ⟨small, large, _⟩ := RabbiYoseisReasoningAndTwoThousandCubits.consequence.2
  rw [small, large]
  omega

/-! Gen.43.9 Gen.44.32 | judah benjamin israel | Which parts of Judah’s pledge establish the unconditional guarantee?
The discussion pairs taking responsibility with promising return. The model distinguishes making the commitment from later fulfilling it. -/
theorem pledge (takes promises : Bool) :
    (takes = true ∧ promises = true) ↔
      JudahsGuaranteeForBenjamin.unconditionalGuarantee takes promises = true :=
  (JudahsGuaranteeForBenjamin.consequence takes promises).2.symm

/-! Gen.43.9 | judah benjamin israel | When do the two tests of guarantee agree?
The general rule uses reliance. Judah’s wording uses a promise of return. Identify the two indicators explicitly for this comparison and leave the undertaking variable. -/
theorem reliance (takes relies promises : Bool) (reading : relies = promises) :
    JudahsGuaranteeForBenjamin.guarantorBound takes relies = true ↔
      JudahsGuaranteeForBenjamin.unconditionalGuarantee takes promises = true := by
  rw [(JudahsGuaranteeForBenjamin.textualCase takes relies).2,
      (JudahsGuaranteeForBenjamin.consequence takes promises).2, reading]

/-! Exo.33.16 | moses | How many request markers occur in the excerpt that quotes the verse twice?
The count includes the introductory announcement. Only two requests are detailed in the excerpt. The count concerns the report in Berakhot. -/
theorem requests (n : Nat) :
    n = 1 + 2 ↔ n = MosesPresenceRequests.hits.length := by
  have count := congrArg List.length MosesPresenceRequests.textualCase.2
  simp only [List.length_map, List.length_cons, List.length_nil] at count
  rw [count]

/-! Exo.33.16 | moses | How does the later discussion apply the distinction requested by Moses?
Compare the two representative periods of the Job discussion for a prophet. The exclusion of gentile prophecy after Moses belongs to that interpretation. -/
theorem periods (period : Nat) (cases : period = 0 ∨ period = 1) :
    period = 0 ↔ JobAfterMosesMustBeAnIsraelite.gentilePossible
      (JobAfterMosesMustBeAnIsraelite.afterMoses period) true = true := by
  obtain ⟨later, earlier⟩ := JobAfterMosesMustBeAnIsraelite.consequence.2
  rcases cases with h | h
  · simp only [h, earlier]
  · simp [h, later]

/-! Lev.16.3 Lev.16.6 | aaron | When does the textual argument assign the bull to Aaron personally?
The possessive expression must both be present and count as additional under the cited interpretation. -/
theorem personalOffering (written additional : Bool) :
    (written = true ∧ additional = true) ↔
    ArkOfTheCommunityOrOfMoses.ownBull written additional = true :=
  (ArkOfTheCommunityOrOfMoses.consequence written additional).2.symm

/-! Lev.16.3 Lev.16.14 | aaron | When do two readings of the word bull agree about the blood?
The cited dispute is represented by two truth values. Agreement in the resulting classifications recovers agreement of the underlying readings. -/
theorem offeringReading (first second : Bool) :
    first = second ↔ BloodCalledBull.bullIncludes first = BloodCalledBull.bullIncludes second := by
  constructor
  · intro same
    rw [same]
  · intro same
    exact Classical.byContradiction (fun diff => (BloodCalledBull.textualCase first second).2.mpr diff same)

/-! Lev.16.3 Lev.8.33 Lev.9.1 | aaron moses | How does the count of preparation days compare with that of instructors?
The discussion adds one service day to seven days of separation and counts two instructors per preparation day. These quantities come from the discussion’s analogy. -/
theorem preparation (days service total teachers : Nat) (seven : days = 7) (one : service = 1) :
    (total = 8 ∧ teachers = 14) ↔ (total = days + service ∧ teachers = 2 * days) := by
  rw [(SevenDaysAndOne.textualCase days service).2 seven one,
      (SevenDaysAndOne.consequence days).2 seven]

/-! Exo.33.15 Exo.33.16 | moses | Can the proposed guide substitute for the presence requested by Moses?
Rav Idit’s reading rejects the angel as a substitute. In the two-case model acceptance requires the guiding role and the absence of substitution. -/
theorem guide (angel guides : Bool) :
    (angel = false ∧ guides = true) ↔
    AnsweringHereticsLikeRavIdit.accepted angel guides = true := by
  obtain ⟨reject, allow⟩ := (AnsweringHereticsLikeRavIdit.consequence guides).2
  cases angel
  · rw [allow]
    simp
  · rw [reject]
    simp

/-! Num.22.32 Num.22.33 | balaam | How many parts of the wordplay precede the turn?
The commentary reads three actions into a word. Counting fear and sight before turning is distinct from counting the three incidents in the narrative. -/
theorem turning (prior : Nat) :
    prior = 2 ↔ prior + 1 = KarmelAFullKernel.yaratParts := by
  obtain ⟨total, recover⟩ := (KarmelAFullKernel.textualCase prior).2
  exact ⟨fun two => by rw [total, two], recover⟩

/-! Gen.30.16 Gen.30.17 | leah israel | What follows within the ancient commentary’s two-case interpretation of Leah’s story?
This compares the two labels in the historical model of the reported birth. The correspondence is an assumption of the commentary and has no evidential force as biology. -/
theorem reportedBirth (caseLabel : Bool) :
    caseLabel = true ↔ SeedOrderAndChild.male caseLabel = true := by
  constructor
  · intro h
    rw [h]
  · intro h
    exact Classical.byContradiction (fun no =>
      (SeedOrderAndChild.consequence caseLabel true).2.mpr no h)

end Bible.Agreements
