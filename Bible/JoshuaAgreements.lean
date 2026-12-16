import Bible.Catalog
import VerifiedTalmud.FourThingsNeedBolstering
import VerifiedTalmud.WhoseGrainIsIt
import VerifiedTalmud.FragrantTreesBlessing
import VerifiedTalmud.ZutraAndTheDoubleExceptionForFlax
import VerifiedTalmud.HuldahsAncestry
import VerifiedTalmud.UncoveringNotGivenToAbraham
import VerifiedTalmud.OmerFromGrainBelowAThird
import VerifiedTalmud.GreetingAtNightNearJericho
import VerifiedTalmud.JoshuaTwoOmissions
import VerifiedTalmud.JerichoTreesException
import VerifiedTalmud.JairAndThirtySix
import VerifiedTalmud.AchanFiveGam
import VerifiedTalmud.AchanAndTheBetrothedMaiden
import VerifiedTalmud.AchanChildrenQuestion
import VerifiedTalmud.WhyHeMayNotTakeHerBack
import VerifiedTalmud.ThreeForWhomSunShone
import VerifiedTalmud.YasharAsTheBookOfPatriarchs
import VerifiedTalmud.HamstringingAndSuffering
import VerifiedTalmud.BalaamSufferedFourDeaths
import VerifiedTalmud.JosephsSeedAboveTheEvilEye
import VerifiedTalmud.NoOneWithoutAPortion
import VerifiedTalmud.CalebsSuburbsOfHebron

namespace Bible.JoshuaAgreements
open Talmud

/-! Jos.1.7 | joshua | How many items remain after study and good deeds?
The interpretation connects strength and courage to two items. The full list also names prayer and occupation. The remainder follows from its imported length. -/
theorem strength (rest : Nat) :
    2 + rest = FourThingsNeedBolstering.bolstered ["תורה","מעשים טובים","תפלה","דרך ארץ"] ↔ rest = 2 := by
  rw [FourThingsNeedBolstering.textualCase.2]
  omega

/-! Jos.1.8 | joshua | Can the command to study day and night be reconciled with ordinary work?
Hold fixed the literal reading of the time expression. In the shared model the answer depends on adopting Rabbi Yishmael’s interpretation of gathering grain. -/
theorem work (view : Bool) :
    WhoseGrainIsIt.mayWork view true = true ↔ view = true := by
  obtain ⟨yes,no⟩ := (WhoseGrainIsIt.consequence true).2
  cases view
  · rw [no]
  · rw [yes]

/-! Jos.2.6 | rahab | Why does flax on Rahab’s roof enter a discussion of fragrant trees?
The wording about the stalks of flax extends the classification of a woody stem. In the discussion of the blessing the plant must also be fragrant. -/
theorem stalks (fragrant woody : Bool) :
    FragrantTreesBlessing.blessTrees fragrant woody = true ↔ fragrant = true ∧ woody = true :=
  (FragrantTreesBlessing.textualCase fragrant woody).2

/-! Jos.2.6 | rahab | When does flax give the positive exception in the second classification?
The discussion compares a rule for lighting with one for tent material. Restricting the two classes to products of trees gives flax the exceptional pairing. -/
theorem flax (tree flax : Bool) :
    (ZutraAndTheDoubleExceptionForFlax.included tree flax = true ∧ ZutraAndTheDoubleExceptionForFlax.excluded tree flax = false) ↔ flax = true ∧ tree = true :=
  (ZutraAndTheDoubleExceptionForFlax.consequence tree flax).2

/-! Jos.2.18 | rahab joshua huldah | Do the two speakers name the same ancestor of Huldah?
The thread at the window enters a comparison of names. The two attributed answers name Joshua and Rahab respectively. Different answers can coexist in one genealogy. -/
theorem ancestry (p : Person) :
    HuldahsAncestry.ancestor Catalog.«rav-nachman-b-yaakov» = some p ↔ p = Bible.Catalog.joshua := by
  rw [HuldahsAncestry.textualCase.2]
  change some Bible.Catalog.joshua = some p ↔ _
  simp [eq_comm]

/-! Jos.5.2 | joshua abraham | How does the reading explain the word again?
The commentary assumes an earlier covenantal observance and a requirement that was absent from it. With the earlier observance fixed, the new obligation depends on that distinction. -/
theorem again (earlier : Bool) :
    UncoveringNotGivenToAbraham.secondCircumcisionNeeded earlier true = true ↔ earlier = false := by
  obtain ⟨no,yes⟩ := (UncoveringNotGivenToAbraham.consequence true).2
  cases earlier
  · exact iff_of_true yes rfl
  · rw [no]
    decide

/-! Jos.5.11 | joshua | Which of the two festival days satisfies the proposed reading?
The discussion interprets the next day as the sixteenth, after the offering. Restrict the alternatives to days fifteen and sixteen as in the imported comparison. -/
theorem grain (day : Nat) (dates : day = 15 ∨ day = 16) :
    OmerFromGrainBelowAThird.ateAfterOmer day = true ↔ day = 16 := by
  obtain ⟨yes,no⟩ := OmerFromGrainBelowAThird.textualCase.2
  rcases dates with rfl | rfl
  · rw [no]
    decide
  · exact iff_of_true yes rfl

/-! Jos.5.13 Jos.5.14 | joshua jericho | What makes the visitor’s words persuasive in the night reading?
The discussion supplies the nighttime setting and a tradition about invoking the divine name. Under that premise, recognition turns on the invocation. -/
theorem visitor (invokes : Bool) :
    GreetingAtNightNearJericho.trusted true invokes = true ↔ invokes = true := by
  obtain ⟨yes,no,_⟩ := (GreetingAtNightNearJericho.consequence invokes).2
  cases invokes
  · rw [no]
  · rw [yes]

/-! Jos.5.13 Jos.8.13 | joshua | How does the word now select between two omissions?
The commentary links the encounter near Jericho and the later night in the valley. Assume the missed afternoon offering came before the missed study and that the complaint concerns one of them. A time later than the first then identifies the second. -/
theorem omissions (early night complainedOf : Nat) (order : early < night)
    (options : complainedOf = early ∨ complainedOf = night) :
    early < complainedOf ↔ complainedOf = night :=
  (JoshuaTwoOmissions.textualCase early night complainedOf).2 order options

/-! Jos.6.17 | jericho rahab | Where does attachment of the tree cease to change the judgment?
The discussion compares two cities. In the case identified as Jericho the result is unchanged when attachment is reversed. -/
theorem trees (jericho attached : Bool) :
    JerichoTreesException.forbidden jericho attached = JerichoTreesException.forbidden jericho (!attached) ↔ jericho = true :=
  (JerichoTreesException.consequence jericho attached).2

/-! Jos.7.5 | jair ai shebarim | Why does Rabbi Nehemiah compare Jair with thirty-six?
The Hebrew has an approximation. Rabbi Yehuda takes the number literally. Rabbi Nehemiah compares the standing of Jair son of Manasseh with a majority of seventy-one. The name comes from the discussion. -/
theorem majority (n : Nat) :
    (JairAndThirtySix.inPassage Bible.Catalog.jair = true ∧
     JairAndThirtySix.majority n 71 ∧ ¬ JairAndThirtySix.majority (n-1) 71) ↔ n = 36 := by
  obtain ⟨names, size⟩ := JairAndThirtySix.textualCase n
  exact ⟨fun h => size.mp h.2, fun h => ⟨names.2.2.1, size.mpr h⟩⟩

/-! Jos.7.11 | achan israel | Does the name Israel survive the accusation?
The commentary reads the address to Israel as retaining the name even after wrongdoing. Compare the model’s label before and after the accusation. -/
theorem israel (sinned : Bool) :
    AchanFiveGam.stillIsrael sinned = true ↔ AchanFiveGam.stillIsrael false = true := by
  rw [(AchanFiveGam.textualCase sinned false).2]

/-! Jos.7.15 | achan | What does the proposed verbal analogy require?
The reading compares the expression for a disgraceful act in two legal settings. Holding the first case fixed, the proposed link depends on the second classification. -/
theorem analogy (second : Bool) :
    AchanAndTheBetrothedMaiden.nevala true second = true ↔ second = true := by
  obtain ⟨yes,no,_⟩ := (AchanAndTheBetrothedMaiden.textualCase second).2
  cases second
  · rw [no]
  · rw [yes]

/-! Jos.7.24 | achan | What prompts the question about Achan’s children?
The commentary questions the inference from the children’s presence to their punishment. The difficulty arises if someone without the offense receives the penalty. -/
theorem children (sinned punished : Bool) :
    AchanChildrenQuestion.puzzling sinned punished = true ↔ sinned = false ∧ punished = true :=
  (AchanChildrenQuestion.textualCase sinned punished).2

/-! Jos.9.18 | gibeon joshua | Why is the oath to Gibeon cited in a discussion about vows?
The princes’ oath supplies an example of public knowledge. In the separate marriage case the discussion combines publicity with a divorce prompted by a vow. With publicity fixed, the second condition decides the outcome. -/
theorem vow (cause : Bool) :
    WhyHeMayNotTakeHerBack.mayRemarry true cause = true ↔ cause = false := by
  rw [(WhyHeMayNotTakeHerBack.consequence cause).2.2]
  cases cause <;> decide

/-! Jos.10.13 | joshua moses | Which member of the list still needs a source?
The paragraph gives Joshua a verse and Nakdimon a tradition. Filtering the three names leaves Moses as the person whose source the discussion still seeks. -/
theorem sun (p : Person) :
    p ∈ (ThreeForWhomSunShone.listed.filter fun x => !ThreeForWhomSunShone.hasSource x) ↔ p = Bible.Catalog.moses := by
  rw [ThreeForWhomSunShone.consequence.2]
  exact List.mem_singleton

/-! Jos.10.13 | joshua | How does the term upright support the identification of the book?
The discussion proposes Genesis as the book of the patriarchs. Given that candidate, the identification depends on applying the title upright to them. -/
theorem upright (title : Bool) :
    YasharAsTheBookOfPatriarchs.bookOfYashar true title = true ↔ title = true := by
  obtain ⟨yes,no⟩ := (YasharAsTheBookOfPatriarchs.textualCase true).2
  cases title
  · rw [no]
  · rw [yes]

/-! Jos.11.6 | joshua | Why does the commentator distinguish an explicit command from an ordinary case?
The passage raises a question about animal suffering. Outside the specific scriptural exception, the general rule in this discussion requires absence of suffering. -/
theorem ordinary (suffering : Bool) :
    HamstringingAndSuffering.permitted suffering false = true ↔ suffering = false :=
  (HamstringingAndSuffering.textualCase suffering).2

/-! Jos.13.22 | balaam beor | How many legal categories does Rav’s reading collect?
Rav’s interpretation brings together four categories in discussing Balaam. This verifies the size of that interpretation without treating the verse as four separate reports. -/
theorem balaam (n : Nat) :
    BalaamSufferedFourDeaths.executions true true true true = n ↔ n = 4 := by
  rw [BalaamSufferedFourDeaths.textualCase.2]
  exact eq_comm

/-! Jos.17.14 | joseph | Does the reading make concealment necessary for Joseph’s descendants?
In the discussion the descendants claim protection even without concealment. With concealment absent, the model’s exception tracks that descent. -/
theorem descendants (joseph : Bool) :
    JosephsSeedAboveTheEvilEye.eyeRules joseph false = false ↔ joseph = true := by
  obtain ⟨sheltered,_,ordinary⟩ := (JosephsSeedAboveTheEvilEye.textualCase false).2
  cases joseph
  · rw [ordinary]
    decide
  · exact iff_of_true sheltered rfl

/-! Jos.17.15 | joshua joseph | Why record a protest even if it did not change the allotment?
The discussion asks why the complaint was preserved. For an unsuccessful protest the model makes the presence of useful advice decisive. -/
theorem protest (advice : Bool) :
    NoOneWithoutAPortion.recorded true false advice = true ↔ advice = true := by
  rw [(NoOneWithoutAPortion.textualCase advice).2]

/-! Jos.21.12 | caleb hebron | How does the commentary distinguish Caleb’s land from the city?
The discussion assigns the surrounding land to Caleb while preserving the separate role of the city of refuge. The two conditions explain why the grants can coexist. -/
theorem hebron (land city : Bool) :
    CalebsSuburbsOfHebron.calebsPart land city = true ↔ land = true ∧ city = false :=
  (CalebsSuburbsOfHebron.consequence land city).2

end Bible.JoshuaAgreements
