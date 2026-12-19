import Bible.Catalog
import Bible.MarkHouse

namespace Bible.LukePlain

/-! Luk.6.1 Luk.6.2 Luk.6.3 Luk.6.4 Luk.6.5 1Sa.21.3 1Sa.21.4 1Sa.21.5 1Sa.21.6 | pharisee jesus david | What does the bread given to David show in the dispute over plucking ears of grain?
The Pharisees challenge the Sabbath action. Jesus cites David’s hunger, the bread ordinarily set aside for priests and its use by another recipient. The instance refutes a claim that only priests ever ate such bread. An inference about the lawfulness of every action would require more. -/
theorem precedent (asks : Catalog.Entry → Prop)
    (cites : Talmud.Person → Talmud.Person → Prop)
    (ate priest : Talmud.Person → Prop)
    (charge : asks Catalog.pharisee)
    (answer : cites Catalog.jesus Catalog.david)
    (bread : ate Catalog.david ∧ ¬ priest Catalog.david) :
    asks Catalog.pharisee ∧ ∃ p, cites Catalog.jesus p ∧ ate p ∧ ¬ priest p := by
  exact ⟨charge,_,answer,bread⟩

/-! Luk.6.6 Luk.6.7 Luk.6.8 Luk.6.9 Luk.6.10 Luk.6.11 | pharisee jesus | What choice is enacted before the watchers deliberate?
On another Sabbath scribes and Pharisees watch for a healing. Jesus calls forward a man whose right hand is withered and asks about doing good or evil. The man stretches out his hand before the watchers discuss what to do to Jesus. Their hostility is compatible with a complete restoration. -/
theorem hand (watch : Catalog.Entry → Talmud.Person → Prop)
    (heals opposed : Talmud.Person → Prop)
    (looking : watch Catalog.pharisee Catalog.jesus)
    (rightHand : heals Catalog.jesus)
    (reaction : opposed Catalog.jesus) :
    ∃ p, watch Catalog.pharisee p ∧ heals p ∧ ¬ (heals p → ¬ opposed p) := by
  grind

def chosen : List Talmud.Person :=
  [Catalog.peter,Catalog.andrew,Catalog.james,Catalog.«john-g2491h»,Catalog.«philip-g5376g»,Catalog.bartholomew,
   Catalog.matthew,Catalog.thomas,Catalog.«james-g2385h»,Catalog.«simon-g4613g»,Catalog.«judas-g2455g»,Catalog.judas]

/-! Luk.6.12 Luk.6.13 Luk.6.14 Luk.6.15 Luk.6.16 Mrk.3.13 Mrk.3.14 Mrk.3.15 Mrk.3.16 Mrk.3.17 Mrk.3.18 Mrk.3.19 | james-g2385h alphaeus judas-g2455g james-g2385j simon-g4613g zealot peter andrew james john-g2491h philip-g5376g bartholomew matthew thomas judas | Do the different positions of Andrew and Jude change membership in the twelve?
After the night of prayer Luke places Andrew next to Peter and Jude immediately before Judas Iscariot. Mark places Andrew fourth and Thaddeus before Simon. Using the directory identification of Jude and Thaddeus, both lists have the same twelve distinct keys. The order differs at five positions. Alpheus, the epithet Zelotes and the James named as Jude’s brother disambiguate the entries. -/
theorem names (son brother : Talmud.Person → Talmud.Person → Prop)
    (epithet : Talmud.Person → Catalog.Entry)
    (family : son Catalog.«james-g2385h» Catalog.alphaeus ∧ brother Catalog.«judas-g2455g» Catalog.«james-g2385j»)
    (name : epithet Catalog.«simon-g4613g» = Catalog.zealot) :
    chosen.length = 12 ∧ chosen.Nodup ∧ chosen.take 6 = [Catalog.peter,Catalog.andrew,Catalog.james,Catalog.«john-g2491h»,Catalog.«philip-g5376g»,Catalog.bartholomew] ∧
  chosen.drop 6 = [Catalog.matthew,Catalog.thomas,Catalog.«james-g2385h»,Catalog.«simon-g4613g»,Catalog.«judas-g2455g»,Catalog.judas] ∧
  (∀ p, p ∈ chosen ↔ p ∈ MarkHouse.called) ∧
  ((chosen.zip MarkHouse.called).filter fun t => decide (t.1 ≠ t.2)).length = 5 ∧
  son Catalog.«james-g2385h» Catalog.alphaeus ∧ epithet Catalog.«simon-g4613g» = Catalog.zealot ∧ brother Catalog.«judas-g2455g» Catalog.«james-g2385j» := by
  refine ⟨rfl,by decide,rfl,rfl,?_,by decide,family.1,name,family.2⟩
  intro p
  simp only [chosen, MarkHouse.called, List.mem_cons, List.not_mem_nil]
  grind

/-! Luk.6.17 Luk.6.18 Luk.6.19 | judea jerusalem tyre sidon | Which coastal districts join the inland audience on the plain?
The descent from the mountain brings the company to a level place. People from Judea and Jerusalem are joined by those from the seacoast of Tyre and Sidon. They come to hear and to be healed. The healing report applies to the assembled crowd, without claiming that every resident of those places came. -/
theorem coast (attends : Catalog.Entry → Nat → Prop)
    (healed : Nat → Prop)
    (origins : ∀ d ∈ [Catalog.judea,Catalog.jerusalem,Catalog.tyre,Catalog.sidon], ∃ i, attends d i)
    (allHere : ∀ d i, attends d i → healed i) :
    ∀ d ∈ [Catalog.tyre,Catalog.sidon], ∃ i, attends d i ∧ healed i := by
  intro d hd
  obtain ⟨i,h⟩ := origins d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
  exact ⟨i,h,allHere d i h⟩

/-! Luk.6.20 Luk.6.21 Luk.6.22 Luk.6.23 Luk.6.24 Luk.6.25 Luk.6.26 |  | Does the contrast between hunger and fullness persist in the same direction?
Today's hunger and tears are paired with later filling and laughter. The woes reverse the direction for the presently full and merry. Exclusion for the Son of man and praise like that of false prophets likewise qualify immediate public esteem. The proof isolates the explicit reversal about hunger. -/
theorem reversal (hungry fullLater : Nat → Prop)
    (a b : Nat)
    (now : hungry a ∧ ¬ hungry b)
    (blessed : ∀ i, hungry i → fullLater i)
    (woe : ¬ fullLater b) : a ≠ b ∧ fullLater a ∧ ¬ fullLater b := by
  grind

/-! Luk.6.27 Luk.6.28 Luk.6.29 Luk.6.30 Luk.6.31 |  | What does the rule of reciprocity demand in the absence of reciprocity from an enemy?
The imperatives about cursing, blows and demands on possessions are addressed to the hearers. The final comparison takes as its standard the treatment one wishes to receive. A rule limiting good treatment to those who have already returned it will conflict with that standard in the hostile case. -/
theorem enemies (enemy wantsGood givesGood receivedGood : Nat → Prop)
    (hostile : ∃ i, enemy i ∧ wantsGood i ∧ ¬ receivedGood i)
    (rule : ∀ i, wantsGood i → givesGood i) : ¬ ∀ i, enemy i → givesGood i → receivedGood i := by
  grind

/-! Luk.6.32 Luk.6.33 Luk.6.34 Luk.6.35 Luk.6.36 |  | Why is the prospect of equal repayment insufficient to distinguish the lending Jesus commends?
Love, good turns and loans among those who repay are already found among sinners. The direction to lend without expectation adds a case excluded by a rule requiring repayment in prospect. The appeal to mercy includes the ungrateful. -/
theorem loans (lend hopes : Nat → Prop)
    (gift : ∃ i, lend i ∧ ¬ hopes i) : ¬ (∀ i, lend i ↔ hopes i) := by
  grind

/-! Luk.6.37 Luk.6.38 |  | What follows about a measure chosen for another person?
Judging, condemnation and forgiveness are paired with corresponding outcomes. The image of a measure pressed down, shaken and running over ends with a rule about which measure comes back. Under that rule two givers cannot reverse the ordering of the measures they used. -/
theorem measure (given received : Nat → Nat)
    (rule : ∀ i, received i = given i)
    (a b : Nat) : received a < received b ↔ given a < given b := by
  rw [rule,rule]

/-! Luk.6.39 Luk.6.40 Luk.6.41 Luk.6.42 |  | What must precede offering clear-sighted help to a brother?
The blind guide endangers both travellers. The pupil aspires to be like the teacher. In the eye comparison the speaker must deal first with the beam in his own eye. Seeing another’s mote does not imply the clarity required for removing it. -/
theorem sight (seesMote beam clear helps : Prop)
    (observation : seesMote ∧ beam)
    (blocked : beam → ¬ clear)
    (need : helps → clear) : ¬ helps ∧ ¬ (seesMote → clear) := by
  grind

/-! Luk.6.43 Luk.6.44 Luk.6.45 |  | Which direction of inference from fruit requires an exhaustive division of trees?
Good and evil trees exclude the opposite fruit. A bad yield excludes a good source. Classifying that source as evil adds the assumption that the two kinds exhaust the possibilities. The examples of figs and grapes prepare the application to speech from the heart. -/
theorem fruit (good evil badFruit : Prop)
    (exclusion : good → ¬ badFruit) : badFruit → ¬ good ∧ ((good ∨ evil) → evil) := by
  grind

/-! Luk.6.46 Luk.6.47 Luk.6.48 Luk.6.49 |  | What separates the houses when the water strikes both?
Calling out and hearing are common to the comparison. One hearer acts and digs to rock. The other builds without a foundation. With both houses exposed to the flood, standing distinguishes the two in the model. Exposure alone cannot account for the collapse. -/
theorem flood (acts rock stands : Nat → Prop)
    (foundation : ∀ i, acts i ↔ rock i)
    (tested : ∀ i, rock i ↔ stands i)
    (pair : ∃ i j, acts i ∧ ¬ acts j) :
    (∀ i, stands i ↔ acts i) ∧ ∃ i j, i ≠ j ∧ stands i ∧ ¬ stands j := by
  obtain ⟨i,j,h,k⟩ := pair
  exact ⟨fun p => ((foundation p).trans (tested p)).symm,i,j,by grind,(tested i).mp ((foundation i).mp h),fun s => k ((foundation j).mpr ((tested j).mpr s))⟩

end Bible.LukePlain
