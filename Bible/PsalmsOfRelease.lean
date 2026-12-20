import Bible.Catalog
import VerifiedTalmud.GehennaEndsTheyDoNot
import VerifiedTalmud.RecitationOpinions

namespace Bible.PsalmsOfRelease

def words (key : Catalog.Entry) : List String :=
    if key = Catalog.sheol then ["שאול","שחת"] else
    if key = Catalog.abaddon then ["אבדון"] else
    if key = Catalog.alleluia then ["הללו","יה"] else []

def readings (key : Catalog.Entry) : List ((Nat × Nat) × List String) :=
    if key = Catalog.sheol then
      [((6,6),["בשאול"]),((9,18),["לשאולה"]),((15,10),["לשאול","שחת"]),
       ((17,6),["שאול"]),((29,4),["שאול"]),((29,10),["שחת"]),((30,18),["לשאול"]),
       ((48,11),["השחת"]),((48,15),["לשאול","שאול"]),((48,16),["שאול"]),
       ((54,16),["שאול"]),((54,24),["שחת"]),((85,13),["משאול"]),((87,4),["לשאול"]),
       ((88,49),["שאול"]),((102,4),["משחת"]),((114,3),["שאול"]),((138,8),["שאול"]),
       ((140,7),["שאול"])]
    else if key = Catalog.abaddon then [((87,12),["באבדון"])] else []

/-! Psa.6.6 Psa.9.18 Psa.15.10 Psa.17.6 Psa.29.4 Psa.29.10 Psa.30.18 Psa.48.11 Psa.48.15 Psa.48.16 Psa.54.16 Psa.54.24 Psa.85.13 Psa.87.4 Psa.88.49 Psa.102.4 Psa.114.3 Psa.138.8 Psa.140.7 | sheol | Why are there more indexed words than references under Sheol in the Psalms?
The inherited entry includes forms of both Sheol and the pit. In 15:10 the speaker mentions both. In 48:15 the same noun occurs twice. Counting a reference only once leaves nineteen verses for twenty-one forms. The lists preserve the attached letters in the Hebrew text. -/
theorem pit :
    let lines := readings Catalog.sheol
    lines.length = 19 ∧ (lines.flatMap Prod.snd).length = 21 ∧
    ((lines.filter fun row => row.2.length > 1).map Prod.fst) = [(15,10),(48,15)] ∧
    (lines.map Prod.fst).eraseDups.length = 19 := by
  decide

/-! Psa.29.4 Psa.29.10 Psa.48.11 Psa.54.24 Psa.87.4 Psa.87.12 Psa.102.4 | abaddon sheol | Is the word translated as destruction always the same in the two laments?
The question about truth in destruction in Psalm 87 has Abaddon. The blessing for rescue from destruction in Psalm 102 has a form of the pit. Psalm 87 has already used Sheol in the complaint about approaching death. The three forms have separate addresses. -/
theorem destruction :
    (readings Catalog.abaddon).lookup (87,12) = some ["באבדון"] ∧
    (readings Catalog.sheol).lookup (87,4) = some ["לשאול"] ∧
    (readings Catalog.sheol).lookup (102,4) = some ["משחת"] ∧
    (readings Catalog.sheol).lookup (87,12) = none ∧
    (words Catalog.abaddon).all (fun w => !(words Catalog.sheol).contains w) = true := by
  decide

/-! Psa.48.15 Psa.48.16 Psa.88.49 | sheol | How does the promise of redemption answer the question about delivering oneself?
The question concerns a person delivering his own soul. The promise makes God the deliverer. A distinction between the two agents allows the promise and the denial of self-rescue to hold together. -/
theorem hand (rescues : Bool → Catalog.Entry → Prop)
    (promise : rescues true Catalog.sheol)
    (unable : ¬rescues false Catalog.sheol)
    (agent : Bool) : rescues agent Catalog.sheol ↔ agent = true := by
  cases agent <;> simp [promise,unable]

/-! Psa.48.15 1Ki.8.13 | sheol | What must be added to the length of a place’s endurance to obtain a strictly longer duration?
The first Hebrew expression for Sheol in the psalm governs the comparison with sheep. The imported discussion quotes the later expression and refers also to the dwelling in Kings. Its arithmetic distinguishes the duration assigned to the place from that assigned to its occupants. -/
theorem duration (duration : Catalog.Entry → Nat)
    (extra total : Nat)
    (sum : duration Catalog.sheol + extra = total) :
    duration Catalog.sheol < total ↔ 0 < extra := by
  constructor
  · omega
  · exact (Talmud.GehennaEndsTheyDoNot.textualCase _ _ _).2 sum

/-! Psa.17.11 Psa.79.2 Psa.98.1 | cherubim | Do the three descriptions of the cherubim have the same number and action in Hebrew?
The storm passage speaks of riding on a cherub. The shepherd of Israel and the declaration of kingship use plural forms with sitting. Douay uses a plural in all three. The comparison selects the two Hebrew plurals and keeps the order of the passages. -/
theorem cherubs :
    let forms : List (Nat × Catalog.Entry × String) :=
      [(17,Catalog.cherubim,"כרוב"),(79,Catalog.cherubim,"הכרובים"),(98,Catalog.cherubim,"כרובים")]
    ((forms.filter fun row => ["הכרובים","כרובים"].contains row.2.2).map Prod.fst) = [79,98] ∧
    (forms.map (fun row => row.2.1)).eraseDups = [Catalog.cherubim] := by
  decide

/-! Psa.86.4 Psa.88.10 Psa.88.11 | rahab-h7294 babylon philistia tyre cush | Does the second Rahab passage repeat the list of peoples in the first?
In the city song Rahab stands beside Babylon. In the song about ruling the waves the same Hebrew name occurs in the image that Douay renders “the proud one”. The place list belongs to the former passage. Neither occurrence uses the personal name of the woman at Jericho. -/
theorem rahab :
    let first := [Catalog.«rahab-h7294»,Catalog.babylon,Catalog.philistia,Catalog.tyre,Catalog.cush]
    let second := [Catalog.«rahab-h7294»]
    first.filter second.contains = [Catalog.«rahab-h7294»] ∧ Catalog.babylon ∉ second ∧
    Catalog.«rahab-h7294».kind ≠ Catalog.babylon.kind := by
  decide

/-! Psa.108.6 Psa.108.31 | satan | Is the right hand in both lines the place of the accuser?
The early imprecation puts the adversary at a right hand. The final line places a rescuer at the right hand of the poor. Under the reading that distinguishes their roles, the shared position cannot identify the agents. -/
theorem rightHand (stands : Catalog.Entry → Nat → Prop)
    (rescuer : Catalog.Entry)
    (first : stands Catalog.satan 6)
    (last : stands rescuer 31)
    (roles : ¬stands Catalog.satan 31) :
    stands Catalog.satan 6 ∧ stands rescuer 31 ∧ rescuer ≠ Catalog.satan := by
  exact ⟨first,last,fun e => roles (e ▸ last)⟩

/-! Psa.104.1 Psa.105.1 Psa.145.1 Psa.147.9 Psa.148.14 Psa.149.9 Psa.150.6 | alleluia | How many of the printed Alleluias close a psalm?
In this English text the first three appearances are at the beginning, including the heading naming Aggeus and Zacharias. The four following appearances close four consecutive psalms. The count concerns the printed English form. -/
theorem praise :
    let positions : List (Nat × Nat × Catalog.Entry) :=
      [(104,1,Catalog.alleluia),(105,1,Catalog.alleluia),(145,1,Catalog.alleluia),(147,9,Catalog.alleluia),
       (148,14,Catalog.alleluia),(149,9,Catalog.alleluia),(150,6,Catalog.alleluia)]
    (positions.partition (fun p => p.2.1 == 1)).1.length = 3 ∧
    (positions.filter (fun p => p.2.1 != 1)).map Prod.fst = [147,148,149,150] := by
  decide

/-! Psa.150.6 | alleluia | Does the proof offered for Rav Huna continue through the final Alleluia?
The four words quoted in support end with the short divine name. Two further words form the final call to praise. The equivalence identifies exactly what must be added to the cited support to recover all six words. -/
theorem breath (ending : List String) :
    Talmud.RecitationOpinions.support Talmud.Catalog.rava Talmud.Catalog.«rav-huna» ++ ending =
      ["כל","הנשמה","תהלל","יה","הללו","יה"] ↔ ending = words Catalog.alleluia := by
  rw [Talmud.RecitationOpinions.explanation.1]
  change (["כל","הנשמה","תהלל","יה"] ++ ending =
      ["כל","הנשמה","תהלל","יה"] ++ ["הללו","יה"]) ↔ ending = ["הללו","יה"]
  simp

end Bible.PsalmsOfRelease
