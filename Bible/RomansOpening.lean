import Bible.Catalog

namespace Bible.RomansOpening

/-! Rom.1.1 Rom.1.2 Rom.1.3 Rom.1.4 | paul jesus david | How does Paul connect his commission with a promise already on record?
Paul introduces himself as a servant of Jesus called to preach a gospel already promised through the prophets. Its subject is the Son, descended from David according to the flesh and described in connection with power and resurrection. The two descriptions attach to the same subject. The order of promise and commission concerns the gospel. -/
theorem subject (serves descended : Talmud.Person → Talmud.Person → Prop)
    (power : Talmud.Person → Prop)
    (promised commissioned : Nat)
    (earlier : promised < commissioned)
    (preacher : serves Catalog.paul Catalog.jesus)
    (son : descended Catalog.jesus Catalog.david ∧ power Catalog.jesus) :
    promised ≠ commissioned ∧ ∃ p, serves Catalog.paul p ∧ descended p Catalog.david ∧ power p := by
  exact ⟨Nat.ne_of_lt earlier,_,preacher,son⟩

/-! Rom.1.5 Rom.1.6 Rom.1.7 Rom.1.8 | jesus rome | How do the addressees fit inside the scope of the commission?
The apostleship received through Jesus reaches the nations. Paul includes his readers among the called, addresses them at Rome and gives thanks through the same person for their faith. Instantiating the wider commission for this community leaves room for other recipients. -/
theorem beloved (through thanks : Talmud.Person → Catalog.Entry → Prop)
    (called scope : Catalog.Entry → Prop)
    (mission : ∀ c, scope c → through Catalog.jesus c)
    (included : scope Catalog.rome ∧ called Catalog.rome)
    (report : thanks Catalog.jesus Catalog.rome) :
    ∃ p, through p Catalog.rome ∧ called Catalog.rome ∧ thanks p Catalog.rome := by
  exact ⟨_,mission _ included.1,included.2,report⟩

/-! Rom.1.9 Rom.1.10 Rom.1.11 Rom.1.12 Rom.1.13 | paul rome gentile | Does a repeated request settle when Paul will reach Rome?
Paul prays for an opportunity to come. He hopes to strengthen his readers and to share comfort with them through their common faith, seeking fruit as among other Gentiles. His repeated plans and the hindrance so far give a counterexample to the inference from intention to arrival. -/
theorem visit (plans : Talmud.Person → Catalog.Entry → Nat)
    (arrived hopesForFruit : Catalog.Entry → Prop)
    (often : 1 < plans Catalog.paul Catalog.rome)
    (aim : hopesForFruit Catalog.rome ∧ hopesForFruit Catalog.gentile)
    (delay : ¬ arrived Catalog.rome) :
    hopesForFruit Catalog.gentile ∧ ¬ (∀ c, 0 < plans Catalog.paul c → hopesForFruit c → arrived c) := by
  refine ⟨aim.2,fun h => delay (h _ ?_ aim.1)⟩
  omega

/-! Rom.1.11 Rom.1.12 |  | Which direction of comfort does the clarification add?
The first formulation runs from Paul to those he hopes to strengthen. The clarification involves his own comfort through their faith as well. If each side’s faith can comfort the other, both directions follow even though the roles in imparting the proposed gift differ. -/
theorem sharedComfort (faithOfPaul faithOfReaders strengthened comforted : Prop)
    (gift : faithOfPaul → strengthened)
    (reply : faithOfReaders → comforted)
    (common : faithOfReaders ∧ faithOfPaul) : strengthened ∧ comforted := by
  exact ⟨gift common.2,reply common.1⟩

/-! Rom.1.14 Rom.1.15 Rom.1.16 Rom.1.17 | greeks-nt rome judah | Does giving the Jew first place exclude the Greek believer?
Paul’s debt spans Greeks and barbarians, wise and unwise. He is ready to preach at Rome. He then extends salvation to every believer, giving the Jew priority and including the Greek. Taking one believer from each group tests the reach of the universal claim independently of the order. -/
theorem priority (owes ready : Catalog.Entry → Prop)
    (ofLine : Nat → Talmud.Person → Prop)
    (among : Nat → Catalog.Entry → Prop)
    (believes offered : Nat → Prop)
    (j g : Nat)
    (debt : owes Catalog.«greeks-nt» ∧ ready Catalog.rome)
    (first : ofLine j Catalog.judah ∧ believes j)
    (also : among g Catalog.«greeks-nt» ∧ believes g)
    (scope : ∀ n, believes n → offered n) :
    ready Catalog.rome ∧ owes Catalog.«greeks-nt» ∧ (∃ n, ofLine n Catalog.judah ∧ offered n) ∧ ∃ n, among n Catalog.«greeks-nt» ∧ offered n := by
  exact ⟨debt.2,debt.1,⟨_,first.1,scope _ first.2⟩,_,also.1,scope _ also.2⟩

/-! Rom.1.18 Rom.1.19 Rom.1.20 Rom.1.21 |  | Why does the argument deny an excuse based on ignorance?
Paul says that what can be known was made manifest through created things. He then describes knowledge without the corresponding glory or thanks. If the proposed excuse requires that the knowledge was unavailable, manifestation rules it out even though recognition failed to issue in thanksgiving. -/
theorem excuse (manifest known thanked excused : Prop)
    (disclosed : manifest)
    (accessible : manifest → known)
    (neglect : ¬ thanked)
    (defense : excused → ¬ known) : known ∧ ¬ thanked ∧ ¬ excused := by
  grind

/-! Rom.1.21 Rom.1.22 Rom.1.23 Rom.1.24 Rom.1.25 |  | Can a profession of wisdom establish right worship in this account?
The description combines a profession of wisdom with folly, an exchange of glory for images and service of the creature in place of the Creator. This supplies a case against treating the profession as sufficient evidence of worship directed to the Creator. -/
theorem exchange (professed changed servedCreature servedCreator : Prop)
    (claim : professed)
    (exchange : changed ∧ servedCreature)
    (instead : changed → servedCreature → ¬ servedCreator) : ¬ (professed → servedCreator) := by
  grind

/-! Rom.1.24 Rom.1.25 Rom.1.26 Rom.1.27 Rom.1.28 |  | How many times does the account repeat the act of handing over?
Verse 24 speaks of desires and uncleanness, verse 26 of affections followed by two illustrations, and verse 28 of a reprobate mind. The two illustrations in verses 26 and 27 belong to one occurrence of the refrain. Counting the introductions keeps both examples together. -/
theorem refrain :
    ([24,26,28] : List Nat).length = 3 ∧ 27 ∉ ([24,26,28] : List Nat) ∧ ([26,27] : List Nat).length < ([24,26,28] : List Nat).length := by
  decide

/-! Rom.1.28 Rom.1.29 Rom.1.30 Rom.1.31 Rom.1.32 |  | Does the closing judgment cover a person who consents without doing the act?
The catalogue runs from injustice and malice through pride and disobedience to lack of mercy. At the close Paul distinguishes doing these things from consenting to those who do them. In the stated rule either ground is sufficient. Its second application does not require a further premise of personal performance. -/
theorem consent (does consents liable : Prop)
    (rule : does ∨ consents → liable)
    (assent : consents)
    (abstains : ¬ does) : liable ∧ ¬ (liable → does) := by
  grind

end Bible.RomansOpening
