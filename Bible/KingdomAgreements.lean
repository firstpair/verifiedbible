import Bible.Catalog
import VerifiedTalmud.AbishagAndBathshebaInTheNarrativeSequence
import VerifiedTalmud.SixFiresAndTheSmoke
import VerifiedTalmud.FestivalJourneyFirstAndSecondTemple
import VerifiedTalmud.MeribBaalAndMephibosheth
import VerifiedTalmud.ElijahDoublePortion
import VerifiedTalmud.ServiceAboveStudy
import VerifiedTalmud.SaulsSonsAndMephibosheth
import VerifiedTalmud.SweetenedInTheClouds
import VerifiedTalmud.WhenceTheWorldDrinks
import VerifiedTalmud.DavidAsksAboutTheConcealed
import VerifiedTalmud.LifeHungOnAnImpureThing
import VerifiedTalmud.RavensOfElijah

namespace Bible.KingdomAgreements
open Talmud

/-! 1Ki.1.3 1Ki.1.4 1Ki.1.15 | abishag bathsheba david | Who is sought across the territory and who enters the chamber?
The search throughout the “coasts” is for Abishag. The discussion then quotes the entrance of Bathsheba. A prefixed form in the summons differs from the exact two-word name. The first exact match occurs at word 67 when counting from one. -/
theorem entrance (ordinal : Nat) :
    (AbishagAndBathshebaInTheNarrativeSequence.inPassage Bible.Catalog.abishag = true ∧
     ordinal = AbishagAndBathshebaInTheNarrativeSequence.hits.headD 0 + 1) ↔ ordinal = 67 := by
  obtain ⟨names,_,first,_⟩ := AbishagAndBathshebaInTheNarrativeSequence.textualCase
  exact ⟨fun h => h.2.trans (congrArg (· + 1) first),
    fun h => ⟨names.1,h.trans (congrArg (· + 1) first.symm)⟩⟩

/-! 1Ki.18.38 | elijah | How many kinds of fire remain if Elijah’s example is omitted?
The verse describes fire consuming the offering and taking up water in the trench. The discussion counts this combination as one of six kinds. Removing that single combined case leaves five even though the verse names several things consumed. -/
theorem trench (others : Nat) :
    others + 1 = SixFiresAndTheSmoke.kindsOfFire 1 1 1 1 1 1 ↔ others = 5 := by
  rw [SixFiresAndTheSmoke.textualCase.2]
  omega

/-! 1Ki.4.20 |  | Why might a larger population shorten a journey?
The comparison to sea sand is used for the many travelers of the First Temple period. Abaye’s reading treats numerous caravans as an advantage and reverses the assignment of travel times. Fixing the first period, the shorter interval identifies his reading. -/
theorem caravans (abaye : Bool) :
    FestivalJourneyFirstAndSecondTemple.travelDays abaye true = 3 ↔ abaye = true :=
  (FestivalJourneyFirstAndSecondTemple.consequence abaye).2

/-! 1Sa.15.5 | saul | Is the Saul in the account at the torrent the father or grandfather in the gloss?
The discussion hears an echo of contention in the torrent episode and connects it with the name Merib Baal. Following the family links from either of the two names for Jonathan’s son, the second step reaches Saul. This statement concerns that genealogy. -/
theorem generations (name : String) (eitherName : name = "מריב בעל" ∨ name = "מפיבשת")
    (person : Talmud.Person) :
    ((MeribBaalAndMephibosheth.bearer name).bind MeribBaalAndMephibosheth.father).bind
      MeribBaalAndMephibosheth.father = some person ↔ Bible.Catalog.saul = person := by
  have h := ((MeribBaalAndMephibosheth.consequence name).2 eitherName).1
  rw [h, Option.some.injEq]
  rfl

/-! 2Ki.2.9 | elijah elisha jordan | Where does the double portion enter the exchange?
After the crossing Elisha asks for a double share. Rav Pappa brings this request into a question addressed to Abaye. The cited phrase begins at index 17 and the reply follows at index 21. The proof locates the words without settling the proposed interpretation. -/
theorem portion (start : Nat) :
    (ElijahDoublePortion.atWords ["פי","שנים","ברוחך","אלי"] = [start] ∧
     ElijahDoublePortion.atWords ["אמר","ליה"] = [0,start + 4]) ↔ start = 17 := by
  rw [ElijahDoublePortion.alternative.2.2.2.2, ElijahDoublePortion.reply.2.2.1]
  simp
  omega

/-! 2Ki.3.11 | elijah elisha jehoshaphat | What does the servant actually say about Elisha?
The testimony recalls pouring water on Elijah’s hands. The discussion draws a lesson about service from the choice of verb. The two flags concern what the verse says explicitly. They leave open what Elisha learned. -/
theorem service (poured learned : Bool) :
    ServiceAboveStudy.verseSays poured learned = true ↔ poured = true ∧ learned = false :=
  (ServiceAboveStudy.textualCase poured learned).2

/-! 2Sa.21.10 | rizpah saul | What additional premise does the discussion of Rizpah’s vigil require?
The vigil lasts from the harvest until rain. In the surrounding legal argument Rabbi Yoḥanan invokes public desecration to explain an exception. In the model, for the sons in question that premise is necessary and sufficient for the exception. -/
theorem vigil (publicWrong : Bool) :
    SaulsSonsAndMephibosheth.executed true publicWrong = true ↔ publicWrong = true := by
  cases publicWrong
  · rw [(SaulsSonsAndMephibosheth.textualCase true).2]
  · decide

/-! 2Sa.22.12 | david | How do two discussions of clouds fit together?
The two discussions ask where rain comes from and how ocean water could become sweet. Under Eliezer’s reading the ocean condition selected by the first model is precisely the condition for sweetening in the second. These are the assumptions of the discussions. -/
theorem clouds (ocean above : Bool) :
    WhenceTheWorldDrinks.wateredFrom ocean above true = true ↔
    SweetenedInTheClouds.sweetInClouds true ocean = true := by
  rw [(WhenceTheWorldDrinks.textualCase ocean above).2.1]
  cases ocean
  · decide
  · rw [(SweetenedInTheClouds.textualCase true).2.1]

/-! 2Sa.23.15 2Sa.23.16 | david bethlehem | Which opinion would hold someone liable for concealed property?
David longs for water from Bethlehem. One interpretation treats the journey of the three men as seeking a legal answer. Given that the goods were burned, the two opinions in that discussion differ on liability for concealed goods. -/
theorem concealed (strict : Bool) :
    DavidAsksAboutTheConcealed.liableForConcealed true strict = true ↔ strict = true :=
  (DavidAsksAboutTheConcealed.consequence strict).2

/-! Jdg.15.18 Jdg.15.19 | samson en-hakkore lehi | How does the discussion read Samson’s relief from thirst?
The interpretation finds a correspondence between an earlier desire and the source of the water. The imported measure-for-measure reading requires both features. The Douay wording identifies a jawbone. -/
theorem spring (desire jaw : Bool) :
    LifeHungOnAnImpureThing.hungOn desire jaw = true ↔ desire = true ∧ jaw = true :=
  (LifeHungOnAnImpureThing.textualCase desire jaw).2

/-! Jdg.7.25 | oreb | Can the two occurrences of Oreb provide two men of that name?
The verse names Oreb and the rock of Oreb. The discussion of Elijah’s ravens asks about two men bearing the same name. On the reading with one person and one landmark, the count of two expressions leaves room for exactly one reference to a person. -/
theorem rock (people : Nat) :
    people + 1 = 2 ↔ people = 1 :=
  ⟨fun _ => by omega, fun h => (RavensOfElijah.textualCase people 1).2 h rfl⟩

end Bible.KingdomAgreements
