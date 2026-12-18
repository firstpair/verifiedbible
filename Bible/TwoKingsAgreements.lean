import VerifiedTalmud.WhatElishaSaw
import VerifiedTalmud.PresenceRestsFromJoyOfMitzva
import VerifiedTalmud.ThreeThingsNotCommanded
import VerifiedTalmud.HowSheKnewHeWasHoly
import VerifiedTalmud.WalkingBehindAWoman
import VerifiedTalmud.YomaPlantWord
import VerifiedTalmud.ElishaDidNotIntercalateInFamine
import VerifiedTalmud.RavAnanDisqualifiedByAGift
import VerifiedTalmud.LittleYouths
import VerifiedTalmud.RavensOfElijah
import VerifiedTalmud.NaamanBowsInTheHouseOfRimmon
import VerifiedTalmud.ElishaAndGehaziWhoCausedTheManyToSin
import VerifiedTalmud.HealingFromHereticsWhenDeathIsCertain
import VerifiedTalmud.NabothCousinHeir
import VerifiedTalmud.FineLinenGifts
import VerifiedTalmud.ImportantPersonAndTownRules
import VerifiedTalmud.ElishasThreeIllnesses
import VerifiedTalmud.ElishaThreeIllnesses
import VerifiedTalmud.ThreeIllnessesOfElisha
import VerifiedTalmud.SalamanderSavedHezekiah
import VerifiedTalmud.NehushtanLeftForHezekiah
import VerifiedTalmud.SennacheribsVowOfTwoSons
import VerifiedTalmud.AhazManassehAmonAndTheIdol
import VerifiedTalmud.AbsalomAndManasseh
import VerifiedTalmud.CauselessHatredWeighsAsThreeSins
import VerifiedTalmud.WhichIncidentCameFirst
import VerifiedTalmud.HuldahJeremiahKinship
import VerifiedTalmud.GreatHouseOfTorahOrPrayer

namespace Bible.TwoKingsAgreements
open Talmud Talmud.Catalog

/-! 2Ki.2.24 2Ki.2.23 | elisha bethel | Do the readings of what Eliseus saw coincide?
“Looking back, he saw them”: Rav and Shmuel differ, as do Rabbi Yitzḥak and Rabbi Yoḥanan. -/
theorem sawThem : WhatElishaSaw.view «rav» ≠ WhatElishaSaw.view «shmuel-(amora)» ↔ WhatElishaSaw.view «rabbi-yochanan-b-napacha» = 4 :=
  ⟨fun _ => WhatElishaSaw.consequence.2.2, fun _ => WhatElishaSaw.textualCase.2⟩

/-! 2Ki.3.15 | elisha | When does the hand of the Lord rest?
“Bring me a minstrel”: from the joy of a mitzva, never with sadness. -/
theorem minstrel (j : Bool) : PresenceRestsFromJoyOfMitzva.presenceRests j true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (PresenceRestsFromJoyOfMitzva.textualCase j).2.2⟩

/-! 2Ki.3.15 |  | What excludes the Presence?
Levity or laziness: either one. -/
theorem levity (l : Bool) : PresenceRestsFromJoyOfMitzva.excluded l true = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (PresenceRestsFromJoyOfMitzva.consequence l true).2.1⟩

/-! 2Ki.3.27 Jer.19.5 | mesha-h4338 moab israel | Whom does each clause concern?
“He offered him for a burnt offering upon the wall.” Not commanded, not spoken, not in my heart: Mesha, Jephte, Isaac. -/
theorem notCommanded : ThreeThingsNotCommanded.clauseAbout 2 = some «yiftach» ↔ ThreeThingsNotCommanded.clauses.length = 3 :=
  ⟨fun _ => ThreeThingsNotCommanded.consequence.2, fun _ => ThreeThingsNotCommanded.textualCase.2.1⟩

/-! 2Ki.4.9 2Ki.4.27 | elisha gehazi shunammites | How did she know he was holy?
On the first view by no fly at his table; on the other by a clean sheet. -/
theorem holyMan (f c : Bool) : HowSheKnewHeWasHoly.knewHoly f c true = f ↔ HowSheKnewHeWasHoly.knewHoly f c false = c :=
  ⟨fun _ => (HowSheKnewHeWasHoly.textualCase f c).2.2, fun _ => (HowSheKnewHeWasHoly.textualCase f c).2.1⟩

/-! 2Ki.4.27 | gehazi elisha | Who is holy, master or servant?
The master, not the servant: Giezi came to thrust her away. -/
theorem servant (m : Bool) : HowSheKnewHeWasHoly.holy m true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (HowSheKnewHeWasHoly.consequence m).2.2⟩

/-! 2Ki.4.30 | elisha shunammites | Who followed behind the woman?
“He arose, therefore, and followed her”: Eliseus, like Elcana and Manue. -/
theorem followed (w : Bool) : WalkingBehindAWoman.proper w = true ↔ w = true :=
  (WalkingBehindAWoman.consequence w).2

/-! 2Ki.4.39 | elisha | Whose citation reads the herbs as shining?
“To gather wild herbs”: only Rabbi Yoḥanan’s. -/
theorem herbs (p : Person) : YomaPlantWord.citation p = some "שמאירות" ↔ p = «rabbi-yochanan-b-napacha» :=
  YomaPlantWord.distinguish p

/-! 2Ki.4.42 | elisha | Why was the year not intercalated?
“Bread of the firstfruits” came from Baalsalisa in famine: no intercalation in famine. -/
theorem famine (f : Bool) : ElishaDidNotIntercalateInFamine.intercalate f true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (ElishaDidNotIntercalateInFamine.consequence f).2⟩

/-! 2Ki.4.42 |  | Without famine, when is a year intercalated?
Exactly when it is fit. -/
theorem fit (f : Bool) : ElishaDidNotIntercalateInFamine.intercalate f false = true ↔ f = true := by
  rw [(ElishaDidNotIntercalateInFamine.textualCase f).2]

/-! 2Ki.4.42 | elisha | When is a gift to a scholar like firstfruits?
When there is no case pending; with a case it disqualifies. -/
theorem gift (g : Bool) : RavAnanDisqualifiedByAGift.disqualified g false = false ↔ RavAnanDisqualifiedByAGift.likeFirstFruits g false = false :=
  ⟨fun _ => (RavAnanDisqualifiedByAGift.consequence g).2.2, fun _ => (RavAnanDisqualifiedByAGift.textualCase g).2.2⟩

/-! 2Ki.5.2 | naaman syria israel | Why “a little maid”?
Raiders are called youths when empty of commandments. -/
theorem youths (e : Bool) : LittleYouths.calledYouths e = true ↔ e = true :=
  (LittleYouths.textualCase e).2

/-! 2Ki.5.2 |  | When is the place reading open?
Exactly when the place is not stated. -/
theorem place (s : Bool) : LittleYouths.placeReadingOpen s = true ↔ s = false :=
  (LittleYouths.consequence s).2

/-! 2Ki.5.2 1Ki.17.6 | elijah | Are the ravens one or two?
Counting each once gives two, not one. -/
theorem ravens (a b : Nat) (ha : a = 1) (hb : b = 1) : a + b = 2 ↔ a + b ≠ 1 :=
  ⟨fun _ => ((RavensOfElijah.consequence a b).2 ha hb).2, fun _ => (RavensOfElijah.textualCase a b).2 ha hb⟩

/-! 2Ki.5.18 2Ki.5.19 | naaman rimmon-h7417a elisha | Why was Naaman answered in peace?
A gentile asking pardon for bowing is not commanded to die rather. -/
theorem rimmon (p : Bool) : NaamanBowsInTheHouseOfRimmon.mustDieRather false p = false ↔ NaamanBowsInTheHouseOfRimmon.answeredInPeace true true = true :=
  ⟨fun _ => (NaamanBowsInTheHouseOfRimmon.consequence p).2.1, fun _ => (NaamanBowsInTheHouseOfRimmon.textualCase p).2.1⟩

/-! 2Ki.7.3 2Ki.5.27 | gehazi elisha | Who were the four lepers?
Giezi and his three sons. -/
theorem fourLepers (g s : Nat) (hg : g = 1) (hs : s = 3) : ElishaAndGehaziWhoCausedTheManyToSin.lepers g s = 4 ↔ True :=
  ⟨fun _ => trivial, fun _ => (ElishaAndGehaziWhoCausedTheManyToSin.textualCase g s).2 hg hs⟩

/-! 2Ki.7.3 | gehazi | Who is not given to repent?
One who sinned and caused the many to sin. -/
theorem many (s : Bool) : ElishaAndGehaziWhoCausedTheManyToSin.givenToRepent s false = true ↔ True :=
  ⟨fun _ => trivial, fun _ => (ElishaAndGehaziWhoCausedTheManyToSin.consequence s).2.2⟩

/-! 2Ki.7.4 | samaria syria | When may healing be taken from a heretic?
“If we remain here, we must also die”: when death is certain, not otherwise. -/
theorem certain : HealingFromHereticsWhenDeathIsCertain.mayAccept 2 true = true ↔ HealingFromHereticsWhenDeathIsCertain.weighs false true = true :=
  ⟨fun _ => HealingFromHereticsWhenDeathIsCertain.consequence.2.2.1, fun _ => HealingFromHereticsWhenDeathIsCertain.textualCase.2.2.1⟩

/-! 2Ki.9.26 | naboth jehu | Who inherits Naboth?
“The blood of his children”: a cousin inherits only when no sons are alive. -/
theorem cousin (s : Bool) : NabothCousinHeir.cousinInherits s = true ↔ s = false :=
  (NabothCousinHeir.textualCase s).2

/-! 2Ki.10.22 | jehu baal | What were the garments?
Fine linen, rubbed and stretched. -/
theorem linen (r : Bool) : FineLinenGifts.malmala r = true ↔ r = true :=
  (FineLinenGifts.textualCase r).2

/-! 2Ki.12.15 | joash | Who is not audited?
“They reckoned not with the men”: those trusted. -/
theorem faithfully (t : Bool) : ImportantPersonAndTownRules.audited t = false ↔ t = true :=
  (ImportantPersonAndTownRules.consequence t).2

/-! 2Ki.12.15 |  | When does a town rule bind an important person?
Exactly with his consent. -/
theorem consent (c : Bool) : ImportantPersonAndTownRules.binding true c = true ↔ c = true := by
  rw [(ImportantPersonAndTownRules.textualCase c).2.1]

/-! 2Ki.13.14 | elisha joash gehazi | How many illnesses did Eliseus have?
“The illness whereof he died” was the third: one for the bears, one for Giezi. -/
theorem threeIllnesses : ElishasThreeIllnesses.clauses.length = 3 ↔ ElishasThreeIllnesses.words.count "ואחד" = 2 :=
  ⟨fun _ => ElishasThreeIllnesses.consequence.2.2.1, fun _ => ElishasThreeIllnesses.textualCase.2.1⟩

/-! 2Ki.13.14 | elisha gehazi | How should one rebuke?
The left hand pushes and the right draws near; without the drawing the rebuke is not proper. -/
theorem rebuke (l : Bool) : ElishaThreeIllnesses.properRebuke l false = false ↔ ElishaThreeIllnesses.illnesses true true true = 3 :=
  ⟨fun _ => ElishaThreeIllnesses.textualCase.2.1, fun _ => (ElishaThreeIllnesses.consequence l).2.2⟩

/-! 2Ki.13.14 | elisha | How do the illnesses add up?
With one for the bears and one for Giezi, the last makes the count two more. -/
theorem lastIllness (d : Nat) : ThreeIllnessesOfElisha.illnesses 1 1 d = d + 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => (ThreeIllnessesOfElisha.consequence d).2⟩

/-! 2Ki.17.30 2Ki.16.3 | hezekiah ahaz | How did Ezechias pass through the fire?
Shielded by the salamander’s blood, he was not burned. -/
theorem salamander (p : Bool) : SalamanderSavedHezekiah.burned p true = false ↔ True :=
  ⟨fun _ => trivial, fun _ => (SalamanderSavedHezekiah.consequence p).2⟩

/-! 2Ki.18.4 | hezekiah moses nehushtan asa jehoshaphat | Why was the brazen serpent left for Ezechias?
Asa and Josaphat came before and did not remove it; an idol is gone only when all were eradicated. -/
theorem nehushtan (i e : Bool) : NehushtanLeftForHezekiah.leftStanding i e = false ↔ i = true ∧ e = true :=
  (NehushtanLeftForHezekiah.consequence i e).2

/-! 2Ki.19.37 | sennacherib nisroch adrammelech sharezer | What did Sennacherib vow?
His two sons, Adramelech and Sarasar, to his god: two promised. -/
theorem twoSons (s : Nat) (h : s = SennacheribsVowOfTwoSons.sonsPromised) : s = 2 ↔ True :=
  ⟨fun _ => trivial, fun _ => (SennacheribsVowOfTwoSons.consequence s).2 h⟩

/-! 2Ki.21.7 Isa.28.20 | manasseh-h4519h ahaz amon | Who placed the idol where?
Achaz on the roof, Manasses in the sanctuary, Amon in the Holy of Holies. -/
theorem placement : AhazManassehAmonAndTheIdol.placement «ahaz» = 1 ↔ AhazManassehAmonAndTheIdol.placement «amon» = 3 :=
  ⟨fun _ => AhazManassehAmonAndTheIdol.consequence.2.1, fun _ => AhazManassehAmonAndTheIdol.textualCase.2.1⟩

/-! 2Ki.21.16 2Sa.18.15 | manasseh-h4519h jerusalem | Who has no share in the world to come?
One struck here and slain for the next: both together. -/
theorem noShare (a b : Bool) : AbsalomAndManasseh.noShare a b = true ↔ a = true ∧ b = true :=
  (AbsalomAndManasseh.textualCase a b).2

/-! 2Ki.21.16 | manasseh-h4519h jerusalem | How heavy is causeless hatred?
Weighed against idolatry, incest and bloodshed, it is as heavy as all three. -/
theorem hatred (i n : Bool) : CauselessHatredWeighsAsThreeSins.firstTempleFalls i n true = true ↔ CauselessHatredWeighsAsThreeSins.sinWeight true false false false = CauselessHatredWeighsAsThreeSins.sinWeight false true true true :=
  ⟨fun _ => (CauselessHatredWeighsAsThreeSins.consequence i n true).2.1, fun _ => (CauselessHatredWeighsAsThreeSins.textualCase i n).2⟩

/-! 2Ki.21.16 | jerusalem | Which incident came first?
“Very much innocent blood”: the order is plausible exactly when bloodshed was not first. -/
theorem order (b : Bool) : WhichIncidentCameFirst.plausibleOrder b true = true ↔ b = false := by
  rw [(WhichIncidentCameFirst.consequence b).2]; cases b <;> decide

/-! 2Ki.22.14 | huldah hilkiah shaphan jeremiah | Why go to Holda and not Jeremias?
She was his kinswoman, and he would not resent it; the kinship runs from Holda to Jeremias. -/
theorem huldah : HuldahJeremiahKinship.kin «huldah» = some «jeremiah» ↔ HuldahJeremiahKinship.kin «jeremiah» = none :=
  ⟨fun _ => HuldahJeremiahKinship.consequence.2.1, fun _ => HuldahJeremiahKinship.textualCase.2⟩

/-! 2Ki.25.9 | nebuzaradan jerusalem | What was “every great house”?
The house where Torah is magnified, or prayer: the two views differ. -/
theorem greatHouse (p : Bool) : GreatHouseOfTorahOrPrayer.disputeShape p p = false ↔ GreatHouseOfTorahOrPrayer.mayConvert true true = true :=
  ⟨fun _ => (GreatHouseOfTorahOrPrayer.consequence p).2.1, fun _ => (GreatHouseOfTorahOrPrayer.textualCase p).2.2⟩

end Bible.TwoKingsAgreements
