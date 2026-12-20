import VerifiedTalmud.HouseOfTheGodOfJacob
import VerifiedTalmud.WhoseGrainIsIt
import VerifiedTalmud.JoyfulFestivalsOfBabylonia
import VerifiedTalmud.ThreeTannaimOneVerse
import VerifiedTalmud.FifteenthOfNisanReading
import VerifiedTalmud.BrokenTabletsAndTheErringScholar
import VerifiedTalmud.TwoScholarsOneCity
import VerifiedTalmud.AshmedaiAndTheWinePit
import VerifiedTalmud.BitterWatersAndClustersCeased
import VerifiedTalmud.PilgrimageBannedAndAnOrdainedTime
import VerifiedTalmud.BreadGivenToOneWithoutKnowledge
import VerifiedTalmud.AdamShownTheGenerations
import VerifiedTalmud.AmbushersOfGileadAndShechem
import VerifiedTalmud.JeremiahBroughtThemBack
import VerifiedTalmud.JosiahSonOfAmonRuledTheTenTribes
import VerifiedTalmud.FourGroupsBarredFromThePresence
import VerifiedTalmud.RedeemedButTheySpokeLies
import VerifiedTalmud.SongForbiddenAfterDestruction
import VerifiedTalmud.LinenStallsAndPeor
import VerifiedTalmud.FortyYearsToAMastersMind
import VerifiedTalmud.TorahAndKindnessEarnTwoPortions
import VerifiedTalmud.JacobDrawnWithCordsOfLove
import VerifiedTalmud.TwoEvilsAgainstTwentyFour
import VerifiedTalmud.JacobAndTheAngelWhoWept
import VerifiedTalmud.KenaaniMeansMerchant
import VerifiedTalmud.HarpanyaAndTheServantsOfSolomon
import VerifiedTalmud.YohananAndTheMaternalHome
import VerifiedTalmud.YehudaDistinguishesMotivesForReturn
import VerifiedTalmud.AppeasedByWords
import VerifiedTalmud.OnePathTwoWalkers

namespace Bible.HoseaAgreements
open Talmud

/-! Hos.1.11 Gen.1.5 | hosea | What does the comparison of the two days require?
The reading connects the day of Jezreel, when the people gather, to the first day of creation through a shared word. Keep the word in Hosea and test the second occurrence. -/
theorem day (genesis : Bool) :
    HouseOfTheGodOfJacob.sameWord true genesis = true ↔ genesis = true := by
  rw [(HouseOfTheGodOfJacob.consequence true genesis).2]
  simp

/-! Hos.2.9 Deu.11.14 | hosea | Why does one passage call it your grain and the other my grain?
The discussion places the promised harvest and its withdrawal under different conditions. For one growing year, the reading connects gathering with doing the divine will. -/
theorem grain (obeys : Bool) :
    WhoseGrainIsIt.israelGathers obeys 1 = true ↔ obeys = true := by
  rw [(WhoseGrainIsIt.textualCase obeys).2.1]

/-! Hos.2.11 Isa.1.14 Isa.27.6 | hosea | Is the loss of festival joy universal?
The comparison with Babylonia asks where the pronouncement applies. Grant the festival and vary whether the place falls under the pronouncement. -/
theorem joy (included : Bool) :
    JoyfulFestivalsOfBabylonia.joyful included true = true ↔ included = false := by
  cases included
  · rw [(JoyfulFestivalsOfBabylonia.textualCase true).2.1]; simp
  · rw [(JoyfulFestivalsOfBabylonia.textualCase true).2.2]; decide

/-! Hos.2.11 | hosea | Do three opinions require three sources?
Festival, new moon and Sabbath appear in one verse. The discussion gives three readings of that verse. Compare the claim of a single source with a proposed second verse. -/
theorem source (second : Bool) :
    ThreeTannaimOneVerse.sameSource 3 (if second then 2 else 1) = true ↔ second = false := by
  cases second
  · exact iff_of_true ThreeTannaimOneVerse.textualCase.2.1 rfl
  · exact iff_of_false (by change ThreeTannaimOneVerse.sameSource 3 2 ≠ true; rw [ThreeTannaimOneVerse.textualCase.2.2]; decide) (by decide)

/-! Hos.3.2 Gen.50.5 Pro.7.20 | hosea | How does the reading arrive at the fifteenth?
The discussion interprets the purchase language through related expressions in Genesis and Proverbs. In the thirty-day calculation the fifteenth leaves exactly fifteen days. The equation also identifies the starting value. -/
theorem fifteen (d : Nat) :
    30 - d = 15 ↔ d = 15 := by
  exact ⟨by omega, (FifteenthOfNisanReading.consequence d).2⟩

/-! Hos.4.5 | hosea | Does the reported fault change the instruction about public disgrace?
The reading of the prophet’s fall at night concerns the treatment of an erring scholar. With that status fixed the rule against public disgrace survives either answer about fault. -/
theorem discretion (fault : Bool) :
    BrokenTabletsAndTheErringScholar.disgracePublicly true fault = false ↔ BrokenTabletsAndTheErringScholar.disgracePublicly true (!fault) = false := by
  exact iff_of_true (BrokenTabletsAndTheErringScholar.consequence fault).2 (BrokenTabletsAndTheErringScholar.consequence (!fault)).2

/-! Hos.4.6 | hosea | What condition matters in the account of two scholars?
The loss of knowledge in the verse is applied to two scholars in one city. The warning concerns their failure to treat each other agreeably in legal discussion. -/
theorem scholars (agreeable : Bool) :
    TwoScholarsOneCity.fate agreeable = true ↔ agreeable = false := by
  exact (TwoScholarsOneCity.textualCase agreeable).2

/-! Hos.4.11 | hosea | Does reciting a warning about wine change the story’s outcome?
The story places the quotation before the decision to drink. Hold thirst fixed and compare the two cases with and without a quotation. -/
theorem wine (thirst : Bool) :
    AshmedaiAndTheWinePit.drank thirst true = true ↔ AshmedaiAndTheWinePit.drank thirst false = true := by
  rw [(AshmedaiAndTheWinePit.textualCase thirst true).2, (AshmedaiAndTheWinePit.textualCase thirst false).2]

/-! Hos.4.14 | hosea | Why does the discussion say the bitter waters ceased?
The verse is cited in the account of discontinuing the rite. Once the community condition is granted, changing the individual premise cannot restore the practice in this model. -/
theorem bitter (innocent : Bool) :
    BitterWatersAndClustersCeased.watersGiven true innocent = false ↔ BitterWatersAndClustersCeased.watersGiven true (!innocent) = false := by
  exact iff_of_true (BitterWatersAndClustersCeased.textualCase innocent).2 (BitterWatersAndClustersCeased.textualCase (!innocent)).2

/-! Hos.5.2 1Ki.11.29 Exo.32.34 Isa.49.8 | hosea | Does an appointed time necessarily promise favor?
The discussion of pilgrimage turns to a verbal parallel between appointed occasions. Keep the shared expression and compare the favorable and unfavorable occasions. Code one represents the favorable occasion. -/
theorem appointed (favor : Bool) :
    PilgrimageBannedAndAnOrdainedTime.ordained favor true = 1 ↔ favor = true := by
  cases favor
  · rw [PilgrimageBannedAndAnOrdainedTime.consequence.2.2.1]; decide
  · rw [PilgrimageBannedAndAnOrdainedTime.consequence.2.1]; simp

/-! Hos.5.13 Isa.5.13 | hosea | How does lack of knowledge enter the comparison with exile?
The discussion joins Hosea’s account of seeking help with Isaiah’s explanation of exile. In its reading of the final outcome, lack of knowledge is the distinguishing premise. -/
theorem knowledge (lacks : Bool) :
    BreadGivenToOneWithoutKnowledge.endsInExile lacks true = true ↔ lacks = true := by
  exact (BreadGivenToOneWithoutKnowledge.consequence lacks).2

/-! Hos.6.7 | hosea adam | How does the discussion identify Adam’s reaction?
The citation of Adam occurs in an account of the generations shown to him. Grant the sight of Rabbi Akiva’s learning. The account distinguishes joy in that learning from grief at his death. -/
theorem adam (death : Bool) :
    AdamShownTheGenerations.rejoiced true death = true ↔ death = false := by
  rw [(AdamShownTheGenerations.textualCase true death).2]
  simp

/-! Hos.6.8 Hos.6.9 | hosea | What connects the two comparisons about cities of refuge?
The arguments about Gilead and Shechem ask different questions about the number of cities and their spacing. Grant each regional premise and compare the common explanation in terms of frequent homicide. -/
theorem refuge (common : Bool) :
    AmbushersOfGileadAndShechem.moreRefuge true common = true ↔ AmbushersOfGileadAndShechem.nearRefuge true common = true := by
  cases common
  · rw [(AmbushersOfGileadAndShechem.textualCase true).2.2, (AmbushersOfGileadAndShechem.consequence true).2.2]
  · rw [(AmbushersOfGileadAndShechem.textualCase true).2.1, (AmbushersOfGileadAndShechem.consequence true).2.1]

/-! Hos.6.11 2Ki.23.17 Ezk.7.13 | hosea josiah jeremiah | What connects the harvest for Judah to the Jubilee?
One account appeals to a return of the tribes to explain the Jubilee. Another reads the harvest for Judah with the return from captivity. Assume the tribes were initially absent and grant the harvest clause. The two tests then depend on the same return. -/
theorem jubilee (returned : Bool) :
    JeremiahBroughtThemBack.jubileeInForce false returned = true ↔ JosiahSonOfAmonRuledTheTenTribes.tribesReturned true returned = true := by
  cases returned
  · rw [(JeremiahBroughtThemBack.textualCase false).2.2.1, (JosiahSonOfAmonRuledTheTenTribes.consequence true false).2.2.1]
  · rw [(JeremiahBroughtThemBack.textualCase true).2.1, (JosiahSonOfAmonRuledTheTenTribes.consequence true true).2.1]

/-! Hos.7.5 Job.13.16 Psa.5.5 Psa.5.6 | hosea | Can a single category change the conclusion?
The second negative in Hebrew 5:5 begins the next Douay verse, where the wicked cannot dwell near God. The scoffers in Hosea enter a list alongside flatterers, liars and slanderers. Exclude the other three descriptions and test the remaining one. -/
theorem scoffers (scoffs : Bool) :
    FourGroupsBarredFromThePresence.greets scoffs false false false = true ↔ scoffs = false := by
  rw [(FourGroupsBarredFromThePresence.consequence scoffs false false false).2]
  simp

/-! Hos.7.13 Hos.7.15 | hosea | When does the response count as ingratitude in this reading?
The interpretation treats a present loss as intended for later good. Even with that interpretation granted, the accusation still depends on the response. -/
theorem response (evil : Bool) :
    RedeemedButTheySpokeLies.ingratitude (RedeemedButTheySpokeLies.meantForGood true true) evil = true ↔ evil = true := by
  rw [(RedeemedButTheySpokeLies.consequence evil).2.1]

/-! Hos.9.1 Isa.24.9 | hosea | When does the choice of verse change the scope of the restriction?
The discussion contrasts the broader reading of Hosea with a narrower inference about instrumental music. Compare their results as the kind of music changes. -/
theorem song (instrumental : Bool) :
    SongForbiddenAfterDestruction.songForbidden true instrumental = SongForbiddenAfterDestruction.songForbidden false instrumental ↔ instrumental = true := by
  rw [(SongForbiddenAfterDestruction.textualCase instrumental).2, (SongForbiddenAfterDestruction.consequence instrumental).2]
  exact eq_comm

/-! Hos.9.10 | hosea | What is the price difference in the story about Peor?
The account of linen stalls illustrates the transition from an ordinary purchase to the episode recalled by Hosea. Compare the discounted offer to the initial price of ten in the model. -/
theorem linen (young : Bool) :
    LinenStallsAndPeor.price 10 1 young < LinenStallsAndPeor.price 10 1 false ↔ young = true := by
  cases young
  · exact iff_of_false (Nat.lt_irrefl _) (by decide)
  · exact iff_of_true LinenStallsAndPeor.textualCase.2.2 rfl

/-! Hos.10.12 | hosea | Do the two harvest readings agree about kindness?
The discussions interpret sowing and reaping in terms of study and kindness. One describes mastery and the other inheritance. With study granted, the qualifying conditions agree even though the outcomes differ. -/
theorem sow (kindness : Bool) :
    FortyYearsToAMastersMind.masters true kindness = true ↔ TorahAndKindnessEarnTwoPortions.inherits true kindness = true := by
  refine Iff.trans (FortyYearsToAMastersMind.consequence true kindness).2 ?_
  cases kindness
  · rw [(TorahAndKindnessEarnTwoPortions.consequence true).2.2]; simp
  · rw [(TorahAndKindnessEarnTwoPortions.consequence true).2.1]; simp

/-! Hos.11.4 | hosea israel | Does a journey into exile determine how Jacob travels?
The reading contrasts iron chains with cords of love. Even if the destination is fixed, the account allows merit to change the manner of the journey. -/
theorem cords (merit : Bool) :
    JacobDrawnWithCordsOfLove.ironChains true merit = true ↔ merit = false := by
  cases merit
  · rw [(JacobDrawnWithCordsOfLove.textualCase false).2.1]; simp
  · rw [(JacobDrawnWithCordsOfLove.consequence true).2]; decide

/-! Hos.11.9 Jer.10.15 Jer.10.8 Psa.121.3 | hosea jerusalem | What comes first in the reading of the two cities?
The discussion links Hosea’s city with the psalm’s joined Jerusalem. Grant the existence of the upper city. Entry above then turns on entry below. -/
theorem cities (below : Bool) :
    TwoEvilsAgainstTwentyFour.entersAbove below true = true ↔ below = true := by
  cases below
  · rw [(TwoEvilsAgainstTwentyFour.textualCase true).2.1]
  · rw [(TwoEvilsAgainstTwentyFour.textualCase true).2.2]

/-! Hos.12.4 Gen.32.26 Gen.32.28 | hosea israel | Who pleaded with whom?
The reading uses Jacob’s new name to settle who prevailed and the request to be released to identify the one pleading. In this argument Jacob is party one and the angel party two. -/
theorem angel (recipient : Nat) :
    (JacobAndTheAngelWhoWept.overcame Catalog.«jacob»).bind JacobAndTheAngelWhoWept.weptTo = some recipient ↔ recipient = 1 := by
  rw [JacobAndTheAngelWhoWept.textualCase.2]
  change JacobAndTheAngelWhoWept.weptTo 2 = some recipient ↔ _
  rw [JacobAndTheAngelWhoWept.consequence.2.1]
  simp [eq_comm]

/-! Hos.12.7 Gen.38.2 | hosea | Why does the merchant reading matter to the account of Judah?
Hosea pairs the disputed word with deceptive scales. In the Genesis discussion, accepting the ancestors’ warning makes the literal ethnic reading difficult. Test the proposed marriage under both readings. -/
theorem merchant (literal : Bool) :
    KenaaniMeansMerchant.wouldMarry literal true = true ↔ literal = false := by
  cases literal
  · rw [(KenaaniMeansMerchant.consequence true).2.2]; simp
  · rw [(KenaaniMeansMerchant.consequence true).2.1]; decide

/-! Hos.13.14 | hosea | Which missing information matters in the Harpanya account?
One application of the verse turns on a story about uncertain descent. Grant knowledge of the family and ask whether the story’s conclusion still follows without knowledge of the tribe. -/
theorem family (tribe : Bool) :
    HarpanyaAndTheServantsOfSolomon.turnsToHarpanya true tribe = true ↔ tribe = false := by
  cases tribe
  · rw [(HarpanyaAndTheServantsOfSolomon.textualCase true false).2.2.2]; simp
  · rw [(HarpanyaAndTheServantsOfSolomon.textualCase true true).2.1]; decide

/-! Hos.13.14 | hosea | When does the maternal home analogy change the conclusion?
The discussion offers several explanations of the same destination. Adding Rabbi Yoḥanan’s analogy changes the result precisely when none of the three earlier reasons is available. -/
theorem home (a b c : Bool) :
    YohananAndTheMaternalHome.reason a b c false ≠ YohananAndTheMaternalHome.reason a b c true ↔ a = false ∧ b = false ∧ c = false := by
  exact (YohananAndTheMaternalHome.textualCase a b c).2

/-! Hos.14.2 | hosea | Must love and fear exclude one another?
The first reading accepts love or fear, including both together. Compare it with suffering as a separate motive. The two classifications differ exactly when suffering is present in the absence of both earlier motives or absent in the presence of either. -/
theorem motives (love fear suffering : Bool) :
    YehudaDistinguishesMotivesForReturn.firstReading love fear ≠ suffering ↔ (suffering = true ↔ love = false ∧ fear = false) := by
  exact (YehudaDistinguishesMotivesForReturn.consequence love fear suffering).2

/-! Hos.14.3 | hosea | Why distinguish willingness to be reconciled from the means?
Hosea invites the people to bring words. The discussion asks separately whether the injured party will be appeased and whether words will suffice. -/
theorem words (willing sufficient : Bool) :
    AppeasedByWords.reconciled willing sufficient = true ↔ willing = true ∧ sufficient = true := by
  exact (AppeasedByWords.textualCase willing sufficient).2

/-! Hos.14.10 | hosea | How can two people walk the same path and fare differently?
The comparison holds the act of eating the offering fixed. It changes the motive. In this example the model attributes stumbling to eating for gluttony. -/
theorem path (gluttony : Bool) :
    OnePathTwoWalkers.stumbles true gluttony = true ↔ gluttony = true := by
  cases gluttony
  · rw [(OnePathTwoWalkers.textualCase false).2.1]
  · rw [(OnePathTwoWalkers.textualCase true).2.2.1]

end Bible.HoseaAgreements
