import Bible.Catalog

namespace Bible.JohnBranches

/-! Jhn.15.1 Jhn.15.2 Jhn.15.3 |  | How does the figure distinguish taking away a branch from purging it?
The husbandman removes a branch bearing no fruit. He tends the fruitful branch so it will bear more. The next saying concerns being clean through the word. Within the figure a branch that has escaped removal must be fruitful under the first rule and therefore a subject for tending under the second. -/
theorem pruning (fruit removed tended : Prop)
    (first : ¬ fruit → removed)
    (second : fruit → tended) : ¬ removed → fruit ∧ tended := by
  grind

/-! Jhn.15.4 Jhn.15.5 Jhn.15.6 |  | What is necessary for fruit and what more does the promise mention?
The branch cannot bear fruit apart from the vine. The promise of much fruit is made in terms of mutual abiding. The withering branch illustrates separation. The mutual condition therefore suffices for fruit, while fruit alone allows the inference to the branch’s abiding. The two directions have different premises. -/
theorem vine (branchAbides vineAbides fruit much : Prop)
    (need : fruit → branchAbides)
    (promise : branchAbides ∧ vineAbides → much)
    (quantity : much → fruit) :
    (branchAbides ∧ vineAbides → fruit) ∧ (¬ branchAbides → ¬ much) := by
  grind

/-! Jhn.15.7 Jhn.15.8 Jhn.15.16 |  | What condition accompanies the broad language about asking?
Verse seven joins abiding in the speaker to his words abiding in the disciples. Bearing much fruit glorifies the Father. The later commission speaks of lasting fruit and asking in the speaker’s name. Under the first promise an unfulfilled request would challenge at least one of its two conditions. -/
theorem requests (abide wordsStay : Prop)
    (asked granted : Nat → Prop)
    (promise : abide ∧ wordsStay → ∀ r, asked r → granted r) :
     (∃ r, asked r ∧ ¬ granted r) → ¬ abide ∨ ¬ wordsStay := by
  grind

/-! Jhn.15.9 Jhn.15.10 Jhn.15.11 Jhn.15.12 |  | Which instruction is explained by the comparison with the Father’s commandments?
After comparing the two acts of love, Jesus tells the disciples to abide in his love. Keeping the commandments is the stated way to abide, and loving one another is commanded. Joy is the stated aim of the words. On compliance, abiding and mutual love both follow. No measure of joy is inferred. -/
theorem love (keeps abides loves : Prop)
    (promise : keeps → abides)
    (command : keeps → loves) : ¬ abides ∨ ¬ loves → ¬ keeps := by
  grind

/-! Jhn.15.12 Jhn.15.13 Jhn.15.14 Jhn.15.15 Jhn.15.16 Jhn.15.17 |  | How is being called friends related to the direction of the choice?
Giving one’s life for friends measures love. Obedience is linked to friendship. Making the Father’s words known explains the change in address. The choice is then attributed to the speaker and denied in the opposite direction. Friendship in this discourse does not require symmetrical initiation of the choice. -/
theorem friendship (obey friends informed choseSpeaker speakerChose : Prop)
    (test : obey → friends)
    (confidence : informed)
    (direction : speakerChose ∧ ¬ choseSpeaker) :
    informed ∧ speakerChose ∧ (obey → friends ∧ ¬ choseSpeaker) := by
  grind

/-! Jhn.15.18 Jhn.15.19 Jhn.15.20 Jhn.15.21 Jhn.13.16 |  | What two possible responses are carried from the master to the servant?
After the warning about hatred, the saying about a servant’s rank returns. The parallel concerns both persecution and keeping a word. If neither response occurs toward the disciples, each corresponding antecedent concerning the teacher is excluded. The two rules do not require uniform hostility from everyone. -/
theorem servant (persecuteMaster persecuteServant keepHis keepTheirs : Prop)
    (first : persecuteMaster → persecuteServant)
    (second : keepHis → keepTheirs) :
    ¬ (persecuteServant ∨ keepTheirs) → ¬ (persecuteMaster ∨ keepHis) := by
  grind

/-! Jhn.15.22 Jhn.15.23 Jhn.15.24 Jhn.15.25 Psa.34.19 Psa.68.5 |  | What is the difference between having no excuse and hating without cause?
The speech and the works are said to leave no excuse. Two psalm passages use the phrase about hating without cause. One question is whether the opponents can excuse their conduct, the other whether the object of hatred gave them grounds. Under the two stated denials, neither serves as a defense. -/
theorem cause (spoken worked excuse grounds : Prop)
    (word : spoken ∧ worked)
    (charge : spoken ∧ worked → ¬ excuse)
    (citation : ¬ grounds) : ¬ (excuse ∨ grounds) := by
  grind

/-! Jhn.15.26 Jhn.15.27 Jhn.14.26 | paraclete-john | What distinguishes the two promised testimonies?
The Paraclete previously described as a teacher and reminder is now described as giving testimony. The disciples also testify, with their presence from the beginning given as the reason. A shared function can be asserted while keeping the ground of the disciples’ testimony distinct. -/
theorem witnesses (teaches testifies : Catalog.Entry → Prop)
    (disciplesPresent disciplesTestify : Prop)
    (earlier : teaches Catalog.«paraclete-john»)
    (first : testifies Catalog.«paraclete-john»)
    (reason : disciplesPresent)
    (second : disciplesPresent → disciplesTestify) :
    disciplesTestify ∧ ∃ p, teaches p ∧ testifies p := by
  exact ⟨second reason,_,earlier,first⟩

end Bible.JohnBranches
