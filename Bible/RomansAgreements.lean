import Bible.Catalog
import VerifiedTalmud.DebtSwornBeforeTheKing
import VerifiedTalmud.SevenNamesOfInclination
import VerifiedTalmud.ImpudentWhoSpellsOutHisSin
import VerifiedTalmud.AbrahamLineageChallenge
import VerifiedTalmud.DustAndTheTwelveMonths
import VerifiedTalmud.TogetherAndBrothersInLevirateMarriage
import VerifiedTalmud.IshmaelEsauAndKeturah
import VerifiedTalmud.YearsFilledToTheDay
import VerifiedTalmud.ThreeFirstsAgainstEsau
import VerifiedTalmud.NearInMouthAndHeart
import VerifiedTalmud.TwoReadingsOfTheFoolishNation
import VerifiedTalmud.WhoSlaughteredForJehoshaphat
import VerifiedTalmud.EstherInvitesHamanToTheBanquet
import VerifiedTalmud.RepentanceOverridesAndRedeems
import VerifiedTalmud.InclinationNamesByProphets
import VerifiedTalmud.BloodlettingForAFather
import VerifiedTalmud.ExactingToAnOliveBulk

namespace Bible.RomansAgreements

open Talmud

/-! Rom.2.6 Rom.2.7 Rom.2.8 Rom.2.9 Rom.2.10 Rom.2.11 Deu.10.17 | judah greeks-nt | How does the parable of the debt distinguish pardon from partiality?
Romans applies the same judgment to Jew and Greek. Rosh Hashanah sets Deuteronomy’s refusal of partiality beside a blessing of favour. In the parable the king can forgive a slight to himself while a creditor still needs appeasement. The unresolved case is precisely an offence against a fellow who has yet to be appeased. -/
theorem impartial (againstFellow appeased : Bool) :
    DebtSwornBeforeTheKing.pardoned againstFellow appeased = true ↔ (againstFellow = false ∨ appeased = true) := by
  have test := (DebtSwornBeforeTheKing.consequence againstFellow appeased).2
  cases againstFellow <;> cases appeased <;> simp_all

/-! Rom.2.28 Rom.2.29 Deu.10.16 Psa.50.12 | moses david judah | Who supplies the wording from the command about the heart in the list of names for the inclination?
Paul speaks of circumcision of the heart. Sukkah takes the wording in Deuteronomy as one name for the inclination. In its ordering Moses and David occupy the second and third places. The comparison establishes the order of the two shared speakers, leaving each application of the image with its source. -/
theorem heart (position : Nat) :
    SevenNamesOfInclination.namer Catalog.moses = some position ∧ SevenNamesOfInclination.namer Catalog.david = some (position + 1) ↔ position = 2 := by
  have ranks : SevenNamesOfInclination.namer Catalog.moses = some 2 ∧ SevenNamesOfInclination.namer Catalog.david = some 3 := SevenNamesOfInclination.textualCase.2
  rw [ranks.1,ranks.2]
  simp
  omega

/-! Rom.4.6 Rom.4.7 Rom.4.8 Psa.31.1 | david | What further condition enters the discussion of a covered sin?
Paul quotes David’s blessing of forgiveness and covering. Berakhot uses the same psalm in discussing a person who spells out a sin. Holding covering fixed, the imported test praises the case precisely when the sin is left unspecified. That further condition belongs to the discussion in Berakhot. -/
theorem cover (specified : Bool) :
    ImpudentWhoSpellsOutHisSin.praised true specified = true ↔ specified = false := by
  cases specified
  · rw [ImpudentWhoSpellsOutHisSin.consequence.2]
    simp
  · rw [(ImpudentWhoSpellsOutHisSin.textualCase true).2]
    simp

/-! Rom.4.13 Rom.4.14 Rom.4.15 Rom.4.16 Rom.4.17 Gen.17.7 | abraham | Where does the lineage question place Abraham relative to the promise about his seed?
Romans asks who shares the promise. Yevamot quotes the covenant formula in a question about descent. In that paragraph the sole position of Abraham’s name is five positions before the cited words about his descendants, counting words from zero. This checks a location in the argument without equating its account of descent with Paul’s. -/
theorem seed (n : Nat) :
    AbrahamLineageChallenge.witness Catalog.abraham = [n] ∧ AbrahamLineageChallenge.atWords ["להיות","לך","לאלהים","ולזרעך","אחריך"] = [n + 5] ↔ n = 7 := by
  have names : AbrahamLineageChallenge.witness Catalog.abraham = [7] := AbrahamLineageChallenge.premise.2.1
  rw [names,AbrahamLineageChallenge.premise.2.2.2]
  simp
  omega

/-! Rom.5.12 Rom.5.13 Rom.5.14 Gen.3.19 | adam moses | Does the statement about death settle the instant of returning to dust?
Romans describes death reigning from Adam to Moses. Shabbat asks about the time of the return to dust in Genesis. With the righteous case fixed, the imported calculation depends on the hour before resurrection. The narrower timing question goes beyond the interval Paul names. -/
theorem dust (hour : Bool) : DustAndTheTwelveMonths.toDust true hour = true ↔ hour = true := by
  obtain ⟨earlier,last,_⟩ := (DustAndTheTwelveMonths.textualCase hour).2
  cases hour
  · rw [earlier]
  · rw [last]

/-! Rom.7.2 Rom.7.3 Rom.7.4 Deu.25.5 |  | Which further tests apply to a proposed levirate marriage after a death?
Paul’s illustration speaks of release at a husband’s death. Yevamot treats a particular question about brothers under Deuteronomy. In its model both overlap of their lives and a common father are needed. The equivalence concerns those two tests within the stated family case. -/
theorem brothers (overlap sameFather : Bool) :
    TogetherAndBrothersInLevirateMarriage.leviratePossible overlap sameFather = true ↔ (overlap = true ∧ sameFather = true) := by
  cases overlap
  · rw [(TogetherAndBrothersInLevirateMarriage.textualCase _).2]
    simp
  · cases sameFather
    · rw [(TogetherAndBrothersInLevirateMarriage.consequence _).2]
      decide
    · decide

/-! Rom.9.6 Rom.9.7 Rom.9.8 Gen.21.12 Gen.17.14 | abraham isaac ishmael esau keturah | What qualification does the discussion of the promise through Isaac attach to descent?
Romans uses the promise through Isaac to distinguish descent and reckoning. Sanhedrin reads the same words when discussing circumcision, distinguishing the full line through Isaac and also considering Keturah. In the imported model those are two sufficient grounds. Its result concerns that obligation, leaving Paul’s criterion of promise distinct. -/
theorem isaac (fullLine keturahLine : Bool) :
    IshmaelEsauAndKeturah.obliged fullLine keturahLine = true ↔ (fullLine = true ∨ keturahLine = true) := by
  cases fullLine
  · cases keturahLine
    · rw [(IshmaelEsauAndKeturah.textualCase false).2.1]
      decide
    · rw [(IshmaelEsauAndKeturah.consequence false).2]
      decide
  · rw [(IshmaelEsauAndKeturah.textualCase _).2.2]
    simp

/-! Rom.9.7 Rom.9.8 Rom.9.9 Gen.18.14 | isaac sarah | How does the discussion of the appointed time identify Sarah’s son?
Paul links the promise of a son at an appointed time to the line through Isaac. Rosh Hashanah considers proposed intervals between the promise and Isaac’s birth. Its named witness and the inequality for fifty days against five thirty-day months can be checked together. Their difference on that scale is a hundred days. The arithmetic supplies no birth date. -/
theorem appointed (days months gap : Nat)
    (interval : days = 50 ∧ months = 5) :
    YearsFilledToTheDay.inPassage Catalog.isaac = true ∧ days < 30 * months ∧ days + gap = 30 * months ↔ gap = 100 := by
  have report := YearsFilledToTheDay.consequence days months
  constructor
  · intro h
    omega
  · intro h
    exact ⟨report.1.1,report.2 interval.1 interval.2,by omega⟩

/-! Rom.9.10 Rom.9.11 Rom.9.12 Rom.9.13 Gen.25.23 Gen.25.24 Gen.25.25 | esau israel rebekah | Which twin supplies the example of a first in Pesachim?
Romans recalls the two sons of Rebecca and the saying about elder and younger. Genesis names Esau first. Pesachim invokes his priority in a pattern of three firsts. Of the two counts tested against three in that discussion, only three satisfies the match. The scope of the count is the homily. -/
theorem firstborn (n : Nat)
    (options : n = 2 ∨ n = 3) :
    ThreeFirstsAgainstEsau.inPassage Catalog.esau = true ∧ ThreeFirstsAgainstEsau.rewarded n 3 = true ↔ n = 3 := by
  obtain ⟨names,yes,no⟩ := ThreeFirstsAgainstEsau.consequence
  rcases options with h | h
  · rw [h,no]
    simp
  · rw [h,yes]
    exact ⟨fun _ => rfl,fun _ => ⟨names.1,rfl⟩⟩

/-! Rom.10.6 Rom.10.7 Rom.10.8 Rom.10.9 Rom.10.10 Deu.30.14 | jesus | What must be present together in the two readings of the near word?
Paul pairs confession with the mouth and belief with the heart. Eruvin reads the nearness of the word in Deuteronomy with both mouth and heart present for doing it. The equivalence compares the two required positions. It makes no equation between the distinct acts in the passages. -/
theorem near (mouth heart : Bool) :
    NearInMouthAndHeart.near mouth heart = true ↔ (mouth = true ∧ heart = true) := by
  obtain ⟨yes,no⟩ := (NearInMouthAndHeart.textualCase heart).2
  cases mouth
  · rw [no]
    simp
  · rw [yes]
    simp

/-! Rom.10.19 Deu.32.21 Psa.13.1 | israel moses | Does citing the foolish nation require a unique interpretation of it?
Paul quotes Moses concerning Israel. Yevamot compares two citations, the second about a foolish nation, and reports readings of that second verse from Rav and Rabbi Eliezer. In the imported table, where three marks a missing report, both speakers have readings precisely for the second citation. Paul’s use is a further context. -/
theorem nation (second : Bool) :
    (TwoReadingsOfTheFoolishNation.target Talmud.Catalog.«rav» second ≠ 3 ∧ TwoReadingsOfTheFoolishNation.target Talmud.Catalog.«rabbi-eliezer-b-hyrcanus» second ≠ 3) ↔ second = true := by
  exact (TwoReadingsOfTheFoolishNation.textualCase second).2

/-- Chullin 4b reads the steward as the prophet. The directory keeps the
two records distinct outside this reading. -/
def chullinReading (p : Person) : Person :=
  if p = Catalog.obadiah then Catalog.«obadiah-h5662r» else p

/-! Rom.11.2 Rom.11.3 Rom.11.4 Rom.11.5 1Ki.19.18 1Ki.18.3 2Ch.18.1 2Ch.18.2 | jehoshaphat elijah israel obadiah obadiah-h5662r jezebel ahab | Why does the existence of seven thousand leave a question about the king’s meal?
Romans uses the reply to Elijah to establish a remnant. Chullin considers those seven thousand as possible slaughterers and raises their concealment from Jezebel. Its account of what Jehoshaphat ate identifies Obadiah. The model distinguishes supplying the king from a single man supplying a feast in abundance. In this reading alone the steward’s name maps to the prophet’s key, following the identification in the imported model. -/
theorem sevenThousand (plentiful : Bool) :
    WhoSlaughteredForJehoshaphat.ateFrom Catalog.jehoshaphat = chullinReading Catalog.obadiah ∧
    WhoSlaughteredForJehoshaphat.manages Catalog.«obadiah-h5662r» plentiful = true ↔
    plentiful = false := by
  have meal : WhoSlaughteredForJehoshaphat.ateFrom Catalog.jehoshaphat =
      chullinReading Catalog.obadiah := WhoSlaughteredForJehoshaphat.consequence.2
  have limit : WhoSlaughteredForJehoshaphat.manages Catalog.«obadiah-h5662r» plentiful =
      !plentiful := (WhoSlaughteredForJehoshaphat.textualCase plentiful).2
  rw [meal, limit]
  cases plentiful <;> decide

/-! Rom.11.9 Rom.11.10 Psa.68.23 Psa.68.24 Est.5.4 | david esther haman | When does a table become a trap in the banquet reading?
Paul repeats the psalm’s petition about the table. Megillah applies it to Esther’s invitation of Haman to the banquet. That model needs the invitation and table together. This identifies the conditions used in the banquet illustration without transferring its cast to Romans. -/
theorem table (invited table : Bool) :
    EstherInvitesHamanToTheBanquet.trapSet invited table = true ↔ (invited = true ∧ table = true) := by
  obtain ⟨yes,no⟩ := (EstherInvitesHamanToTheBanquet.consequence table).2
  cases invited
  · rw [no]
    simp
  · rw [yes]
    simp

/-! Rom.11.25 Rom.11.26 Rom.11.27 Isa.59.20 | israel jerusalem | What happens when the direction of travel in Isaiah is held fixed?
Romans speaks of a deliverer out of Sion. Yoma quotes Isaiah about a redeemer coming to Sion and connects that coming to those turning from sin in Jacob. Fixing the latter direction in its model leaves precisely the condition on returners. This comparison preserves the different prepositions. -/
theorem redeemer (returners : Bool) :
    RepentanceOverridesAndRedeems.redeemerComes true returners = true ↔ returners = true := by
  rw [(RepentanceOverridesAndRedeems.consequence returners).2]

/-! Rom.12.19 Rom.12.20 Rom.12.21 Pro.25.21 Pro.25.22 | solomon | Which use of the word enemy does the discussion of a thirsty enemy illustrate?
Paul uses the directions about food and drink from Proverbs. In Sukkah the enemy supplies Solomon’s name for the inclination. The comparison fixes just the three Hebrew words that identify his designation. It leaves intact the practical application to a hungry or thirsty enemy in Romans. -/
theorem enemy (phrase : List String) :
    (InclinationNamesByProphets.words.drop 0).take 3 = phrase ↔ phrase = ["שלמה","קראו","שונא"] := by
  rw [(InclinationNamesByProphets.textualCase 1 3).1.2.2.2]
  exact eq_comm

/-! Rom.13.8 Rom.13.9 Rom.13.10 Lev.19.18 |  | How does the discussion of a wound for healing qualify a simple test of harm?
Paul connects love of neighbour with doing no evil. Sanhedrin uses the command from Leviticus in a question about medical care for a father. With wounding held fixed, the imported model makes the result turn on healing intent. The equivalence is limited to its particular test of liability. -/
theorem healing (healing : Bool) : BloodlettingForAFather.liable true healing = false ↔ healing = true := by
  obtain ⟨yes,no⟩ := BloodlettingForAFather.consequence.2
  cases healing
  · rw [no]
    decide
  · rw [yes]
    decide

/-! Rom.14.2 Rom.14.3 Rom.14.4 Rom.14.5 Rom.14.6 Deu.8.10 |  | What additional case enters the comparison of eating and giving thanks?
Romans mentions thanksgiving by both eater and abstainer. Berakhot considers the blessing after eating, distinguishing satiety and the smaller quantity accepted in the discussion. Its rule holds on either flag. It supplies no rule for the different question of an abstainer’s thanksgiving in Romans. -/
theorem thanksgiving (sated oliveBulk : Bool) :
    ExactingToAnOliveBulk.mustBless sated oliveBulk = true ↔ (sated = true ∨ oliveBulk = true) := by
  obtain ⟨full,small,neither⟩ := (ExactingToAnOliveBulk.textualCase oliveBulk).2
  cases sated
  · cases oliveBulk
    · rw [neither]
      decide
    · rw [small]
      decide
  · rw [full]
    simp

end Bible.RomansAgreements
