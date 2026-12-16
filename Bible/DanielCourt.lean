import Bible.Catalog

namespace Bible.DanielCourt

/-! Dan.1.1 Dan.1.2 Dan.5.1 Dan.5.2 Dan.5.3 Dan.5.4 Dan.5.23 | jerusalem babylon jehoiakim nebuchadnezzar belshazzar | How do the vessels connect the two royal courts?
The opening account follows vessels from Jerusalem to Babylon. The feast recalls their origin. Assuming the recalled vessels are among those transferred, their use at the feast establishes that at least one transferred vessel was used. -/
theorem transfer {Vessel : Type} (taken served : Vessel → Prop) (origin : ∀ v, served v → taken v)
    (feast : ∃ v, served v) : ∃ v, taken v ∧ served v := by
  obtain ⟨v,h⟩ := feast; exact ⟨v, origin v h,h⟩

/-! Dan.1.3 Dan.1.4 Dan.1.5 Dan.1.6 Dan.1.7 Dan.2.26 Dan.4.5 Dan.4.6 Dan.5.1 Dan.5.12 Dan.5.13 | daniel belshazzar hananiah mishael azariah ashpenaz | Does Baltassar name the king who calls for Daniel?
The naming scene assigns Baltassar to Daniel. Chapter five has King Baltasar summon him. Resolve the two Douay spellings to their separate records and check the four trainees together. -/
theorem names  : Catalog.daniel ≠ Catalog.belshazzar ∧
    [Catalog.daniel, Catalog.hananiah, Catalog.mishael, Catalog.azariah].Nodup := by
  decide

/-! Dan.1.5 Dan.1.8 Dan.1.9 Dan.1.10 Dan.1.11 Dan.1.12 Dan.1.13 Dan.1.14 Dan.1.15 Dan.1.16 | daniel melzar | Does a ten-day comparison establish a result for every later day?
Daniel proposes assessing appearance after ten days. A sequence with a favorable observation on day ten and an unfavorable one later shows why that limited observation alone cannot guarantee the future. -/
theorem trial  : ∃ favorable : Nat → Prop, favorable 10 ∧ ¬ (∀ d, 10 ≤ d → favorable d) := by
  refine ⟨fun d => d = 10, rfl, ?_⟩
  intro h; have k : 11 = 10 := h 11 (by decide); omega

/-! Dan.1.17 Dan.1.18 Dan.1.19 Dan.1.20 Dan.1.21 | daniel cyrus | Does the gift of general learning distinguish Daniel from the other three?
The text attributes learning to all four and mentions understanding visions separately for Daniel. Universal learning leaves the individual distribution of the second gift open. -/
theorem skills {Person : Type} (learned visions : Person → Prop) (d : Person)
    (all : ∀ p, learned p) (gift : visions d) : learned d ∧ visions d := by
  exact ⟨all d,gift⟩

/-! Dan.2.1 Dan.2.2 Dan.2.3 Dan.2.4 Dan.2.5 Dan.2.6 Dan.2.7 Dan.2.8 Dan.2.9 Dan.2.10 Dan.2.11 Dan.2.26 Dan.2.27 Dan.2.28 Dan.2.29 Dan.2.30 | nebuchadnezzar daniel | Why does the king ask for the dream before accepting an interpretation?
The king wants evidence of independent knowledge. If the same explanation could follow two different dreams, that explanation alone cannot recover which dream he had. A successful recovery for every dream requires an injective explanation. -/
theorem demand {Dream Reading : Type} (explain : Dream → Reading) (recover : Reading → Dream)
    (test : ∀ d, recover (explain d) = d) {a b : Dream} (same : explain a = explain b) : a = b := by
  exact (test a).symm.trans ((congrArg recover same).trans (test b))

/-! Dan.2.12 Dan.2.13 Dan.2.14 Dan.2.15 Dan.2.16 Dan.2.17 Dan.2.18 Dan.2.19 Dan.2.24 Dan.2.25 | arioch daniel | What changes between the order against the wise men and Daniel’s appeal?
The proposed reason for the order is that nobody can make the matter known. The newly available report provides a counterexample if Daniel can make it known. -/
theorem appeal {Person : Type} (canTell : Person → Prop) (d : Person) (answer : canTell d) : ¬ ∀ p, ¬ canTell p := by
  exact fun all => all d answer

/-! Dan.2.18 Dan.2.19 Dan.2.20 Dan.2.21 Dan.2.22 Dan.2.23 Dan.2.27 Dan.2.28 Dan.2.29 Dan.2.30 Dan.2.46 Dan.2.47 Dan.2.48 Dan.2.49 | daniel nebuchadnezzar | Does the answer require Daniel to claim exceptional personal wisdom?
Daniel distinguishes receiving the secret from originating it through superior wisdom. In the stated model, receiving what one could not independently derive is enough to distinguish the two abilities. -/
theorem revelation (received own canTell : Prop) (h : received) (share : received → canTell) (limit : ¬ own) :
    ¬ (canTell → own) := by
  exact fun infer => limit (infer (share h))

inductive Material where
  | gold | silver | brass | iron | clay
  deriving DecidableEq

def statue : List (List Material) :=
  [[.gold], [.silver], [.brass], [.iron], [.iron, .clay]]

/-! Dan.2.31 Dan.2.32 Dan.2.33 Dan.2.34 Dan.2.35 Dan.2.36 Dan.2.37 Dan.2.38 Dan.2.39 Dan.2.40 Dan.2.41 Dan.2.42 Dan.2.43 | daniel nebuchadnezzar | Do five material descriptions require a fifth numbered kingdom?
The feet share iron with the legs and add clay. The interpretation calls the iron kingdom fourth and describes division at the feet. The test identifies which material spans the final two zones. -/
theorem materials (m : Material) : (m ∈ statue[3]! ∧ m ∈ statue[4]!) ↔ m = .iron := by
  cases m <;> decide

/-! Dan.2.34 Dan.2.35 Dan.2.44 Dan.2.45 | daniel | How does the final kingdom differ from the earlier ones in the interpretation?
Each earlier rule has an end. A kingdom that continues beyond every proposed ending cannot share that finite duration. -/
theorem duration (continues : Nat → Prop) (lasting : ∀ n, continues n) :
    ¬ ∃ last, ∀ n, last < n → ¬ continues n := by
  rintro ⟨last,ends⟩; exact ends (last+1) (by omega) (lasting _)

/-! Dan.4.1 Dan.4.2 Dan.4.3 Dan.4.4 Dan.4.5 Dan.4.6 Dan.4.7 Dan.4.8 Dan.4.9 Dan.4.15 Dan.4.16 Dan.4.17 Dan.4.18 Dan.4.19 | daniel nebuchadnezzar | Who is addressed by the tree interpretation?
The king describes the tree and Daniel identifies it with the person being addressed. If both identifications are accepted, the tree and the king have the same referent in the interpretation. -/
theorem tree {P : Type} (king address tree : P) (audience : address = king) (meaning : tree = address) : tree = king := by
  exact meaning.trans audience

/-! Dan.4.10 Dan.4.11 Dan.4.12 Dan.4.13 Dan.4.14 Dan.4.20 Dan.4.21 Dan.4.22 Dan.4.23 Dan.4.28 Dan.4.29 Dan.4.30 Dan.4.31 Dan.4.32 Dan.4.33 Dan.4.34 | daniel nebuchadnezzar | Why is the surviving root important for the restoration?
Read the remaining root as the promise that rule will be restored after acknowledgment. Given that promise and the acknowledgment, restoration follows even after the earlier loss. The sequence distinguishes loss at one time from restoration at another. -/
theorem stump (root acknowledges restored : Prop) (r : root) (a : acknowledges)
    (promise : root → acknowledges → restored) : restored := by
  exact promise r a

/-! Dan.4.24 Dan.4.25 Dan.4.26 Dan.4.27 Dan.4.28 Dan.4.29 Dan.4.30 | daniel nebuchadnezzar | Does the twelve-month delay by itself establish that the king followed the advice?
The advice precedes the interval. A model in which time passes without compliance shows why elapsed months alone cannot prove compliance. -/
theorem counsel  : ¬ (∀ (months : Nat) (complied : Prop), months = 12 → complied) := by
  intro h; exact h 12 False rfl

/-! Dan.5.5 Dan.5.6 Dan.5.7 Dan.5.8 Dan.5.9 Dan.5.10 Dan.5.11 Dan.5.12 Dan.5.13 Dan.5.14 Dan.5.15 Dan.5.16 Dan.5.17 Dan.5.29 | daniel belshazzar | Is accepting the promised gifts a condition for explaining the writing?
Daniel offers to explain the words while declining the gifts. The later order conferring honours is a separate act. Under the offer the act of interpretation does not require prior acceptance. -/
theorem authority (accepted explains : Prop) (declines : ¬ accepted) (explainsNow : explains) : ¬ (explains → accepted) := by
  exact fun prior => declines (prior explainsNow)

/-! Dan.5.18 Dan.5.19 Dan.5.20 Dan.5.21 Dan.5.22 Dan.5.23 Dan.5.24 | nebuchadnezzar belshazzar daniel | What does Daniel say the king knew before acting?
Daniel cites the humiliation and restoration of the earlier ruler. He explicitly joins knowledge of that example with failure to humble oneself. It is a counterexample to assuming knowledge ensures imitation. -/
theorem precedent (knows humble : Prop) (history : knows) (rebuke : ¬ humble) : ¬ (knows → humble) := by
  exact fun sufficient => rebuke (sufficient history)

/-! Dan.5.25 Dan.5.26 Dan.5.27 Dan.5.28 Dan.5.29 Dan.5.30 Dan.5.31 | daniel belshazzar darius-h1867i | Which parts of the interpretation concern weighing and which concern division?
Numbering, weighing and division are distinct claims. Assign the third word to the transfer of rule. Counting words alone cannot turn the second word into a second transfer. -/
theorem writing  : ["MANE","THECEL","PHARES"][1]? = some "THECEL" ∧
    ["MANE","THECEL","PHARES"][2]? = some "PHARES" := by
  decide

/-! Dan.6.1 Dan.6.2 Dan.6.3 | daniel darius-h1867i | If the administrative work were shared equally, how many governors would report to each prince?
The text states 120 governors and three princes. Forty follows if reporting groups are equal and disjoint. No equality of workloads is asserted by the passage itself. -/
theorem division (perPrince : Nat) : 3 * perPrince = 120 ↔ perPrince = 40 := by
  omega

/-! Dan.6.4 Dan.6.5 Dan.6.6 Dan.6.7 Dan.6.8 Dan.6.9 Dan.6.10 Dan.6.11 Dan.6.12 Dan.6.13 | daniel darius-h1867i | Why does the exception in the decree fail to protect Daniel’s customary prayers?
During the thirty days, the exception is limited to petitions addressed to the king. A prayer to another recipient falls outside that exception even if it is habitual. -/
theorem exception {Recipient : Type} (king other : Recipient) (distinct : other ≠ king) (day : Nat)
    (first : 1 ≤ day) (last : day ≤ 30) : ¬ (day < 1 ∨ 30 < day ∨ other = king) := by
  intro h; rcases h with early | late | same
  · omega
  · omega
  · exact distinct same

/-! Dan.6.14 Dan.6.15 Dan.6.16 Dan.6.17 Dan.6.18 | daniel darius-h1867i | Why does the desire to rescue Daniel fail to reverse the decree?
The officials assert that a signed decree cannot be altered. With that premise, the king’s preference cannot produce a permitted amendment. -/
theorem sealedOrder (signed change : Prop) (sealedOrder : signed) (fixed : signed → ¬ change) : ¬ change := by
  exact fixed sealedOrder

/-! Dan.6.19 Dan.6.20 Dan.6.21 Dan.6.22 Dan.6.23 Dan.6.24 Dan.6.25 Dan.6.26 Dan.6.27 Dan.6.28 Dan.14.30 Dan.14.31 Dan.14.39 | daniel darius-h1867i | Are the two lions’ den scenes on the same timetable?
The first king returns at dawn after the night. The other account gives six days before a visit on the seventh. Under the convention that the next morning is day two, the two visit numbers differ by five. -/
theorem morning (first second : Nat) (a : first = 2) (b : second = 7) : first ≠ second ∧ second - first = 5 := by
  omega

end Bible.DanielCourt
