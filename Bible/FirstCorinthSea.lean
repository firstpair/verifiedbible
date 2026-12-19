import Bible.Catalog

namespace Bible.FirstCorinthSea

/-! 1Co.10.1 1Co.10.2 Exo.13.21 Exo.14.22 Heb.11.29 | israel red-sea moses | How can the sea crossing be indexed without putting the words “Red Sea” in Paul's mouth?
Paul says that all the fathers passed through the sea under the cloud and were baptized in Moses. Exodus names the children of Israel and describes the path between the waters. Hebrews supplies the sea's name. Matching the event across these witnesses connects the named sea and Moses without changing the wording of the letter. -/
theorem passage (crossingOf : Talmud.Person → Catalog.Entry)
    (passed : Nat → Catalog.Entry → Prop)
    (underCloud : Nat → Prop)
    (baptizedInto : Nat → Talmud.Person → Prop)
    (identified : crossingOf Catalog.israel = Catalog.«red-sea»)
    (passage : ∀ x, passed x (crossingOf Catalog.israel) ∧ underCloud x)
    (reading : ∀ x, passed x Catalog.«red-sea» → underCloud x → baptizedInto x Catalog.moses) :
    ∀ x, passed x Catalog.«red-sea» ∧ baptizedInto x Catalog.moses := by
  intro x
  obtain ⟨wet,cloud⟩ := passage x
  rw [identified] at wet
  exact ⟨wet,reading x wet cloud⟩

/-! 1Co.10.2 1Co.10.3 1Co.10.4 Exo.16.4 Exo.17.6 | moses sinai jesus | How do the food and drink extend the crossing comparison?
Paul follows baptism in Moses with common food and drink and identifies the spiritual rock with Christ. Exodus places the order about the rock at Horeb and the act of Moses before the elders of Israel. Follow one participant across the three gifts, preserving the distinction between the actor in Exodus and the identification in the letter. -/
theorem rock (baptized drinksFrom : Nat → Talmud.Person → Prop)
    (ate : Nat → Prop)
    (struckAt : Talmud.Person → Catalog.Entry → Prop)
    (rock : Talmud.Person)
    (exodus : struckAt Catalog.moses Catalog.sinai)
    (gifts : ∀ p, baptized p Catalog.moses ∧ ate p ∧ drinksFrom p rock)
    (reading : rock = Catalog.jesus) :
    struckAt Catalog.moses Catalog.sinai ∧ Catalog.moses ≠ Catalog.jesus ∧ ∀ p, baptized p Catalog.moses ∧ ate p ∧ drinksFrom p Catalog.jesus := by
  rw [reading] at gifts
  exact ⟨exodus,by decide,gifts⟩

/-! 1Co.10.1 1Co.10.2 1Co.10.3 1Co.10.4 1Co.10.5 |  | How large can the group receiving approval be under a strict reading of “most”?
The repeated “all” applies to the crossing, baptism, food and drink. Verse 5 changes the quantifier. Read “most” as strictly more than half and partition the same travelers into those approved and the remainder. Fewer than half can then be in the first group, even though everyone shared the passage. -/
theorem most (travelers approved others shared : Nat)
    (partition : travelers = approved + others)
    (allShared : shared = travelers)
    (majority : travelers < others + others) :
    approved + approved < shared ∧ approved < others ∧ 0 < others := by
  omega

/-! 1Co.10.5 1Co.10.6 1Co.10.7 1Co.10.11 Exo.32.6 |  | How does a meal recalled from Exodus become a warning to later readers?
Paul quotes the people sitting to eat and drink and rising to play. He describes earlier events as figures written for correction. The meal need not be repeated by the readers for the warning against idolatry to reach them. Distinct times and a shared instruction suffice. -/
theorem figure (meal writing readers : Nat)
    (figures corrects : Nat → Nat → Prop)
    (story : meal < writing)
    (received : writing ≤ readers)
    (link : figures meal readers)
    (use : ∀ t r, figures t r → corrects t r) : meal ≠ readers ∧ corrects meal readers := by
  exact ⟨by omega,use _ _ link⟩

/-! 1Co.10.8 Num.25.9 |  | Do the two death tolls have the same stated scope?
The letter counts twenty-three thousand in one day. Numbers gives twenty-four thousand without that phrase. The figures differ. If one treats the smaller count as included in the larger and partitions the latter accordingly, the remainder is a thousand. The arithmetic does not show when or how that remainder died. -/
theorem counts (day total rest : Nat)
    (letter : day = 23000)
    (book : total = 24000) : day ≠ total ∧ (day + rest = total ↔ rest = 1000) := by
  omega

/-! 1Co.10.9 1Co.10.10 1Co.10.11 Num.21.6 | jesus | Are the two dangers in the warning interchangeable?
The warning about tempting Christ recalls deaths by serpents, as in Numbers. The next warning connects murmuring with the destroyer. Distinguishing the stated responses allows both examples to instruct readers without applying each outcome to every offense. -/
theorem serpents (warnsAgainstTesting : Talmud.Person → Prop)
    (tested murmured serpents destroyer : Nat → Prop)
    (warning : warnsAgainstTesting Catalog.jesus)
    (first : ∃ n, tested n ∧ serpents n)
    (second : ∃ n, murmured n ∧ destroyer n) :
    warnsAgainstTesting Catalog.jesus ∧ ∃ a b, tested a ∧ murmured b ∧ serpents a ∧ destroyer b := by
  obtain ⟨a,t,s⟩ := first
  obtain ⟨b,m,d⟩ := second
  exact ⟨warning,a,b,t,m,s,d⟩

/-! 1Co.10.11 1Co.10.12 1Co.10.13 1Co.10.14 |  | Does a limit on temptation make the warning superfluous?
Paul tells a person who thinks he stands to take heed. He says a way of enduring is made available and then calls for flight from idolatry. Model capacity as an upper bound on the trial. Availability of an adequate response does not assert its use. -/
theorem escape (trial capacity : Nat)
    (limit : trial ≤ capacity) : ∃ used : Nat, used ≤ capacity ∧ (0 < trial → used < trial) := by
  exact ⟨0,Nat.le_trans (Nat.zero_le _) limit,fun h => h⟩

end Bible.FirstCorinthSea
