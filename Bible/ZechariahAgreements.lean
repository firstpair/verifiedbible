import VerifiedTalmud.ShevatTevetCalendar
import VerifiedTalmud.RedHorsesTurnedWhite
import VerifiedTalmud.WindsNeverWithheld
import VerifiedTalmud.DwellingInBabylon
import VerifiedTalmud.TwoDryBrandsAndAMoistOne
import VerifiedTalmud.WholeTorahCalledAScroll
import VerifiedTalmud.FastAndTheCry
import VerifiedTalmud.MountainsOfIsraelYieldFruit
import VerifiedTalmud.NoPeaceForWhoLeavesHalakha
import VerifiedTalmud.JudgmentWithPeace
import VerifiedTalmud.YouthsAsTheTemple
import VerifiedTalmud.StonesAndDar
import VerifiedTalmud.CityContainingAll
import VerifiedTalmud.FortyYearsTempleSigns
import VerifiedTalmud.SearchingTheRecords
import VerifiedTalmud.TwoMourningsInTheTargum
import VerifiedTalmud.MenAndWomenApartAFortiori
import VerifiedTalmud.SukkotReadingsOverTwoDays
import VerifiedTalmud.PresenceAboveTenHandbreadths
import VerifiedTalmud.JerusalemRaisedThreeParasangs
import VerifiedTalmud.KenaaniMeansMerchant

namespace Bible.ZechariahAgreements
open Talmud

/-! Zec.1.7 | zechariah-h2148v darius | Which month immediately precedes Shevat in the ordinal comparison?
The vision names the eleventh month. Rosh Hashanah takes Tevet as month ten. Reading the two ordinal numbers within one cycle makes Shevat the next month without making any claim about the years of the two events. -/
theorem calendar (tevet shevat : Nat) (t : tevet = 10) :
    shevat = tevet + 1 ↔ shevat = 11 := by
  exact ⟨fun h => by omega, (ShevatTevetCalendar.textualCase tevet shevat).2 t⟩

/-! Zec.1.8 | zechariah-h2148v | Why does the intended change fail in the reading of the red horses?
The commentary interprets the change in color as an intention interrupted by the sight of the righteous. The vision itself lists the colors. The two conditions here belong to the interpretation. -/
theorem riders (intended seen : Bool) :
    RedHorsesTurnedWhite.worldTurned intended seen = true ↔ intended = true ∧ seen = false := by
  cases seen
  · rw [(RedHorsesTurnedWhite.textualCase intended).2]
    simp
  · rw [(RedHorsesTurnedWhite.consequence intended).2]
    simp

/-! Zec.2.6 | zechariah-h2148v | What does the comparison with the four winds require?
Taanit reads the scattering to the winds as a comparison of two necessities. In this model the world continues only with both the winds and Israel present. -/
theorem winds (wind people : Bool) :
    WindsNeverWithheld.worldStands wind people = true ↔ wind = true ∧ people = true := by
  exact (WindsNeverWithheld.textualCase wind people).2

/-! Zec.2.7 | zechariah-h2148v | Can the description of Zion in Babylon include a resident outside the land?
The discussion uses the wording about Zion dwelling with Babylon to extend a status to residents there. The geographic locations remain distinct. -/
theorem babylon (there inLand : Bool) :
    DwellingInBabylon.likeEretzYisrael there inLand = true ↔ inLand = true ∨ there = true := by
  obtain ⟨yes,no,land⟩ := (DwellingInBabylon.textualCase there).2
  cases inLand
  · cases there
    · rw [no]
      simp
    · rw [yes]
      simp
  · rw [land]
    simp

/-! Zec.3.1 Zec.3.2 | zechariah-h2148v joshua-h3091j | What conditions accompany the singed brand in the account of Joshua?
Sanhedrin connects the high priest to an episode with two false prophets. In the comparison with a moist brand, the effect requires their company and permission for the fire to act. -/
theorem brand (companions licensed : Bool) :
    TwoDryBrandsAndAMoistOne.singed companions licensed = true ↔ companions = true ∧ licensed = true := by
  exact (TwoDryBrandsAndAMoistOne.consequence companions licensed).2.2

/-! Zec.5.2 | zechariah-h2148v | Does calling the vision a scroll decide how the Torah was written?
Gittin allows two explanations. The whole Torah can bear the name scroll, or the passage can allude to eight sections. Either explanation accounts for the expression. -/
theorem scroll (whole eight : Bool) :
    WholeTorahCalledAScroll.explained whole eight = true ↔ whole = true ∨ eight = true := by
  obtain ⟨yes,no⟩ := (WholeTorahCalledAScroll.consequence whole).2
  cases whole
  · cases eight
    · rw [no]
      simp
    · rw [yes]
      simp
  · rw [(WholeTorahCalledAScroll.textualCase eight).2]
    simp

/-! Zec.5.8 | zechariah-h2148v | How many periods are counted in the fast before the cry?
Yoma recalls the vessel and lead cover in a story about a cry. The three days and three nights in that account count as six separate periods. The count comes from the story. -/
theorem fast (days nights total : Nat) (d : days = 3) (n : nights = 3) :
    total = days + nights ↔ total = 6 := by
  rw [(FastAndTheCry.textualCase days nights).2 d n]

/-! Zec.5.8 | zechariah-h2148v | What is half the reported reach of the cry?
The four hundred parasangs belong to Yoma’s account. If divided into two equal lengths, each length must be two hundred. -/
theorem cry (half : Nat) : 2 * half = 400 ↔ half = 200 := by
  exact ⟨(FastAndTheCry.consequence half).2, fun h => by omega⟩

/-! Zec.8.10 Ezk.36.8 | zechariah-h2148v | Do fruit on the mountains and the absence of peace have to coincide?
The discussion puts Ezekiel’s fruit and Zechariah’s lack of wages and peace alongside one another as signs. In the combined list either suffices. -/
theorem signs (fruit unrest : Bool) :
    MountainsOfIsraelYieldFruit.endSign fruit unrest = true ↔ fruit = true ∨ unrest = true := by
  obtain ⟨yes,no⟩ := (MountainsOfIsraelYieldFruit.consequence fruit).2
  cases fruit
  · cases unrest
    · rw [no]
      simp
    · rw [yes]
      simp
  · rw [(MountainsOfIsraelYieldFruit.textualCase unrest).2]
    simp

/-! Zec.8.10 | zechariah-h2148v | When do Rav and Shmuel give matching verdicts on leaving study?
Rav considers leaving halakha for Scripture. Shmuel considers leaving Talmud for Mishnah. Fix the first departure and the second destination. Their verdicts then agree precisely when the two remaining conditions match. -/
theorem studies (toScripture fromTalmud : Bool) :
    NoPeaceForWhoLeavesHalakha.ravLoses true toScripture = NoPeaceForWhoLeavesHalakha.shmuelLoses fromTalmud true ↔ toScripture = fromTalmud := by
  rw [(NoPeaceForWhoLeavesHalakha.textualCase toScripture).2.1, (NoPeaceForWhoLeavesHalakha.consequence fromTalmud).2.1]

/-! Zec.8.16 | zechariah-h2148v | Why does the instruction at the gates support mediation?
Rabbi Yehoshua ben Korḥa reads judgment with peace as a reason to mediate. A settlement meeting only one of these aims falls short of this test. -/
theorem mediation (judgment peace : Bool) :
    JudgmentWithPeace.mediation judgment peace = true ↔ judgment = true ∧ peace = true := by
  exact (JudgmentWithPeace.consequence judgment peace).2

/-! Zec.9.15 Psa.143.13 | zechariah-h2148v | Who shares in the Temple comparison?
The imagery of the altar enters a reading of the psalm about sons and daughters. The imported comparison gives the joint credit where both groups fulfill the description. -/
theorem temple (youths maidens : Bool) :
    YouthsAsTheTemple.asTemple youths maidens = true ↔ youths = true ∧ maidens = true := by
  obtain ⟨yes,no⟩ := (YouthsAsTheTemple.textualCase maidens).2
  cases youths
  · rw [no]
    simp
  · cases maidens
    · rw [(YouthsAsTheTemple.consequence true).2]
      simp
    · rw [yes]
      simp

/-! Zec.9.16 | zechariah-h2148v | How many readings of dar belong to the discussion of stones?
Megillah brings Zechariah’s stones into a discussion of the royal pavement. Count the three readings of dar separately from a nearby gloss explaining different words. -/
theorem stones (readings extra total : Nat) (r : readings = 3) (g : extra = 0) :
    total = readings + extra ↔ total = 3 := by
  rw [(StonesAndDar.consequence readings extra).2 r g]

/-! Zec.10.4 | zechariah-h2148v | When can a city supply all its own needs?
The discussion lists priests, prophets, officers and kings. Divide required positions into those filled locally and those brought from outside. With that accounting, local sufficiency is equivalent to zero outside positions. -/
theorem city (total localCount external : Nat) (split : total = localCount + external) :
    localCount = total ↔ external = 0 := by
  exact ⟨fun h => by omega, (CityContainingAll.consequence total localCount external).2 split⟩

/-! Zec.11.1 | zechariah-h2148v | What interval does the reading of the opening doors use?
Yoma associates the doors of Lebanon with the Temple and counts forty years before its destruction. Assume the beginning precedes the end so that subtraction on natural numbers measures an elapsed interval. -/
theorem doors (a b : Nat) (ordered : a ≤ b) : b - a = 40 ↔ b = a + 40 := by
  exact ⟨fun h => by omega, (FortyYearsTempleSigns.textualCase a b).2⟩

/-! Zec.12.9 | zechariah-h2148v jerusalem | Why does a search alone leave the outcome open?
Rabbi Alexandri reads the verb as searching the records. The model of destruction requires both a search and the absence of merit. -/
theorem records (searched merit : Bool) :
    SearchingTheRecords.destroyed searched merit = true ↔ searched = true ∧ merit = false := by
  exact (SearchingTheRecords.consequence searched merit).2

/-! Zec.12.11 | zechariah-h2148v jerusalem | How many mournings does the Targum bring together?
The interpretation in Megillah names Ahab and Josiah in explaining the comparison. Count the named subjects in that interpretation while leaving the wording of the biblical verse intact. -/
theorem mournings (n : Nat) : TwoMourningsInTheTargum.mourned.length = n ↔ n = 2 := by
  rw [TwoMourningsInTheTargum.consequence.2.1]
  exact eq_comm

/-! Zec.12.12 Zec.12.13 Zec.12.14 | zechariah-h2148v david | How does the argument from mourning to rejoicing gain force?
The discussion starts with separation at a time of mourning. In its illustrative count, rejoicing and the inclination each add a reason for concern. If a threshold is reached in the lesser case, the greater case also reaches it. -/
theorem greater (threshold : Nat) :
    (threshold ≤ MenAndWomenApartAFortiori.levityRisk false false ∧ threshold ≤ MenAndWomenApartAFortiori.levityRisk true true) ↔
      threshold ≤ MenAndWomenApartAFortiori.levityRisk false false := by
  exact ⟨And.left, fun h => ⟨h, Nat.le_trans h (Nat.le_of_lt MenAndWomenApartAFortiori.consequence.2.2)⟩⟩

/-! Zec.14.1 1Ki.8.2 1Ki.9.1 | zechariah-h2148v | What changes when two festival days are kept?
The discussion assigns prophetic readings to successive days while repeating the festival portion. The condition below selects that shared Torah portion on either of the two specified days. -/
theorem festival (first secondAbroad : Bool) :
    SukkotReadingsOverTwoDays.festivalPortion first secondAbroad = true ↔ first = true ∨ secondAbroad = true := by
  obtain ⟨a,b,c⟩ := (SukkotReadingsOverTwoDays.textualCase first secondAbroad).2
  cases first
  · cases secondAbroad
    · rw [c]
      simp
    · rw [b]
      simp
  · rw [a]
    simp

/-! Zec.14.4 | zechariah-h2148v | Where does the boundary fall in the discussion of the Mount of Olives?
Sukkah uses a boundary of ten handbreadths in interpreting the language of standing on the mount. Compare heights nine and ten on the discussion’s scale. -/
theorem boundary (atTen : Bool) :
    PresenceAboveTenHandbreadths.divineRealm true (if atTen then 10 else 9) = true ↔ atTen = true := by
  obtain ⟨ten,nine,_⟩ := PresenceAboveTenHandbreadths.textualCase.2
  cases atTen
  · change PresenceAboveTenHandbreadths.divineRealm true 9 = true ↔ false = true
    rw [nine]
  · change PresenceAboveTenHandbreadths.divineRealm true 10 = true ↔ true = true
    rw [ten]

/-! Zec.14.10 | zechariah-h2148v jerusalem | How high must the cloud reach in the reading of the raised city?
The elder’s figure of three parasangs supplies the scale for the reading of Jerusalem rising in its place. The city’s extent sets the height in that discussion. -/
theorem cloud (height : Nat) :
    JerusalemRaisedThreeParasangs.cloudReaches height (JerusalemRaisedThreeParasangs.raisedBy JerusalemRaisedThreeParasangs.jerusalemArea) ↔ height ≥ 3 := by
  exact (JerusalemRaisedThreeParasangs.consequence height).2

/-! Zec.14.21 | zechariah-h2148v jerusalem | When do the merchant and poverty readings agree?
One reading looks for the absence of merchants. The other looks for the absence of poverty. For a specified setting the tests give the same verdict exactly when the presence of a merchant and the presence of a poor person have matching truth values. -/
theorem merchant (merchant poor : Bool) :
    KenaaniMeansMerchant.noKenaani true merchant poor = KenaaniMeansMerchant.noKenaani false merchant poor ↔ merchant = poor := by
  obtain ⟨none,absent,present⟩ := (KenaaniMeansMerchant.textualCase merchant poor).2
  cases merchant <;> cases poor <;> simp_all [KenaaniMeansMerchant.noKenaani]

end Bible.ZechariahAgreements
