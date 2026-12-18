import Bible.Catalog

namespace Bible.LamentVoices

/-! Lam.1.6 Lam.1.7 Lam.1.11 Lam.1.14 Lam.1.15 | jerusalem judah | What has become of the city’s former wealth?
Jerusalem remembers her treasures as beauty and strength depart. Valuables traded for food can be counted among former possessions even when none of those items remains in hand. -/
theorem treasures (former traded held : Nat → Prop)
    (exchange : ∃ x, former x ∧ traded x)
    (gone : ∀ x, traded x → ¬held x) : ∃ x, former x ∧ ¬held x := by
  obtain ⟨x,h,t⟩ := exchange; exact ⟨x,h,gone x t⟩

/-! Lam.1.18 Lam.1.19 Lam.1.20 |  | Can those in distress find safety by going indoors?
The appeal to the peoples and the failed call to friends culminate in a pair of dangers. Death within complements the sword outside. -/
theorem shelter (inside danger : Prop)
    (house : inside → danger)
    (street : ¬inside → danger) : danger := by
  exact (Classical.em inside).elim house street

/-! Lam.1.21 Lam.1.22 |  | Is hearing the sigh enough to establish comfort?
The enemies hear and rejoice while the speaker lacks comfort and asks for judgment. The two responses cannot be equated. -/
theorem listeners (heard comforted : Prop)
    (sigh : heard)
    (alone : ¬comforted) : ¬(heard → comforted) := by
  exact fun h => alone (h sigh)

/-! Lam.2.2 Lam.2.4 Lam.2.5 Lam.2.6 Lam.2.7 | israel judah jerusalem sabbath | Does the noise at the sanctuary establish a feast?
The destruction stretches from the strongholds to the tent and altar. The enemies make a sound like a festival even as observance ceases. -/
theorem noise (sound feast : Prop)
    (clamour : sound)
    (ceased : ¬feast) : ¬(sound ↔ feast) := by
  exact fun h => ceased (h.mp clamour)

/-! Lam.2.8 Lam.2.9 Lam.2.10 Lam.2.14 Lam.2.15 | jerusalem gentile | Do the two reports about prophecy conflict?
After the collapse of wall and gates the prophets lack a vision from the Lord. The later accusation of false visions amid public mockery supplies a vision outside that category. -/
theorem visions (seen divine : Nat → Prop)
    (absence : ∀ n, seen n → ¬divine n)
    (falseVision : ∃ n, seen n) : ∃ n, seen n ∧ ¬divine n := by
  obtain ⟨n,h⟩ := falseVision; exact ⟨n,h,absence n h⟩

/-! Lam.2.11 Lam.2.12 Lam.2.21 Lam.2.22 |  | Does youth exempt anyone from the lament?
The witness weeps as children ask for food. The closing festival of terrors includes young and old among the fallen, defeating any blanket exemption for the young. -/
theorem ages (young fallen : Nat → Prop)
    (child : ∃ n, young n ∧ fallen n) : ¬(∀ n, young n → ¬fallen n) := by
  obtain ⟨n,y,f⟩ := child; exact fun h => h n y f

/-! Lam.3.1 Lam.3.2 Lam.3.3 Lam.3.4 Lam.3.5 Lam.3.6 Lam.3.7 Lam.3.8 Lam.3.9 |  | How are the first three complaints distributed?
The speaker moves from darkness under Aleph to bodily injury under Beth and blocked paths under Ghimel. Numbering groups from zero puts both ends of each three-verse unit together. -/
theorem opening : ([1,2,3,4,5,6,7,8,9] : List Nat).map (fun n => (n-1)/3) = [0,0,0,1,1,1,2,2,2] := by
  decide

/-! Lam.3.10 Lam.3.11 Lam.3.12 Lam.3.13 Lam.3.14 Lam.3.15 |  | Does the arrow land within the stanza where the bow is bent?
After the hidden beasts, Daleth ends with the speaker as a target. He begins with the piercing arrows before moving to ridicule and wormwood. Consecutive verses cross a stanza boundary. -/
theorem arrows : (12-1)/3 + 1 = (13-1)/3 ∧ (13-1)/3 = (15-1)/3 := by
  decide

/-! Lam.3.16 Lam.3.17 Lam.3.18 Lam.3.19 Lam.3.20 Lam.3.21 |  | Does the declaration of lost hope hold for every later verse?
The ashes and broken teeth precede the loss of hope. Remembering the affliction leads into renewed hope at the end of the next triplet. -/
theorem memory (hope : Nat → Prop)
    (lost : ¬hope 18)
    (again : hope 21) : ∃ a b, a < b ∧ ¬hope a ∧ hope b := by
  exact ⟨18,21,by decide,lost,again⟩

/-! Lam.3.25 Lam.3.26 Lam.3.27 Lam.3.28 Lam.3.29 Lam.3.30 |  | How many lines separate the first affirmation of goodness from the offered cheek?
The Teth triplet commends seeking, waiting and bearing the yoke. Jod carries silence into the response to a blow. The two triplets occupy six lines with four interior lines. -/
theorem waiting : (List.range 31).filter (fun n => 25 < n && n < 30) = [26,27,28,29] := by
  decide

/-! Lam.3.34 Lam.3.35 Lam.3.36 Lam.3.37 Lam.3.38 |  | Does the question about command imply approval of injustice?
The rejection of crushing prisoners, diverting judgment and wrongful condemnation precedes the question about divine command. A wrong that occurs without approval defeats a universal inference from occurrence to approval. -/
theorem approval (occurs approved : Nat → Prop)
    (wrong : ∃ n, occurs n ∧ ¬approved n) : ¬(∀ n, occurs n → approved n) := by
  obtain ⟨n,h,d⟩ := wrong; exact fun rule => d (rule n h)

/-! Lam.3.43 Lam.3.44 Lam.3.45 Lam.3.46 Lam.3.47 Lam.3.52 Lam.3.53 Lam.3.54 Lam.3.55 Lam.3.56 |  | Does the cloud block every later appeal?
Wrath, the cloud and enemies’ taunts give way to pursuit and confinement under a stone. The call heard from the pit sets a limit on how far to extend the earlier image of obstruction. -/
theorem pit (heard : Nat → Prop)
    (answer : heard 56) : ¬(∀ n, 44 ≤ n → ¬heard n) := by
  exact fun h => h 56 (by decide) answer

/-! Lam.3.58 Lam.3.59 Lam.3.60 Lam.3.61 Lam.3.62 Lam.3.63 Lam.3.64 Lam.3.65 Lam.3.66 |  | How is the final appeal divided?
Res asks for judgment on what was seen, Sin invokes what was heard and Thau asks for recompense. These last three triplets exhaust the remaining nine lines. -/
theorem close : ([58,59,60,61,62,63,64,65,66] : List Nat).map (fun n => (n-1)/3 + 1) = [20,20,20,21,21,21,22,22,22] := by
  decide

/-! Lam.4.1 Lam.4.2 Lam.4.4 Lam.4.5 | jerusalem | Does former privilege protect against hunger?
The change from gold to clay introduces starving children and the deaths of those once fed delicately. One such death rules out a guarantee from past abundance. -/
theorem gold (privileged died : Nat → Prop)
    (street : ∃ p, privileged p ∧ died p) : ¬(∀ p, privileged p → ¬died p) := by
  obtain ⟨p,a,b⟩ := street; exact fun h => h p a b

/-! Lam.4.7 Lam.4.8 Lam.4.9 |  | Can the earlier appearance still identify the Nazarites?
The contrast between their earlier brightness and their later blackened appearance precedes the comparison of famine with the sword. Distinct descriptions require a change in the recorded appearance. -/
theorem colour (appearance : Nat → String)
    (before : appearance 7 = "bright")
    (after : appearance 8 = "dark") : appearance 7 ≠ appearance 8 := by
  rw [before,after]; decide

/-! Lam.4.11 Lam.4.12 Lam.4.13 Lam.4.16 Lam.4.17 | jerusalem | Did confidence in the gates and expectation of help prove reliable?
Fire reaches the foundations, an enemy enters despite disbelief, and the sins of prophets and priests are recalled. The later watch for help also fails. Either failed prediction defeats a requirement that both hold. -/
theorem watch (entry rescue : Prop)
    (breach : entry)
    (vain : ¬rescue) : ¬(¬entry ∨ rescue) := by
  exact fun h => h.elim (fun no => no breach) vain

/-! Lam.4.18 Lam.4.19 |  | Do the two routes away from the streets avoid pursuit?
As the end approaches, the pursuers follow on the mountains and wait in the wilderness. Each of the two routes encounters a threat. -/
theorem pursuit (mountain followed ambush : Prop)
    (high : mountain → followed)
    (low : ¬mountain → ambush) : followed ∨ ambush := by
  exact (Classical.em mountain).elim (fun h => Or.inl (high h)) (fun h => Or.inr (low h))

/-! Lam.4.21 Lam.4.22 | jerusalem edom uz | Who receives the cup and who receives the promise?
Edom in Hus is warned about the cup. The promise of no further exile addresses Sion. The two addressees occupy separate entries in the directory. -/
theorem cup (warned released : String → Prop)
    (warning : warned Catalog.edom.slug)
    (promise : released Catalog.jerusalem.slug) : ∃ x y, warned x ∧ released y ∧ x ≠ y := by
  exact ⟨_,_,warning,promise,by decide⟩

/-! Lam.5.1 Lam.5.2 Lam.5.3 Lam.5.5 Lam.5.6 Lam.5.7 Lam.5.8 | egypt assyria | To whom does the dispossessed community reach out for bread?
The appeal remembers lost homes, fatherless families and forced labour. Egypt and Assyria are named in the search for bread even though the lament reports no deliverer. -/
theorem bread (appeal : String → Prop)
    (west : appeal Catalog.egypt.slug)
    (east : appeal Catalog.assyria.slug) : ∃ a b, a ≠ b ∧ appeal a ∧ appeal b := by
  exact ⟨Catalog.egypt.slug,Catalog.assyria.slug,by decide,west,east⟩

/-! Lam.5.10 Lam.5.11 Lam.5.12 Lam.5.13 |  | Do the injuries stop with the rulers?
The famine and violence extend through princes and elders to young men and children. An injured child outside the ruling group refutes a restriction to rulers. -/
theorem children (hurt ruler : Nat → Prop)
    (child : ∃ n, hurt n ∧ ¬ruler n) : ¬(∀ n, hurt n → ruler n) := by
  obtain ⟨n,h,c⟩ := child; exact fun rule => c (rule n h)

/-! Lam.5.19 Lam.5.20 Lam.5.21 Lam.5.22 |  | Does the closing petition itself assert that renewal has happened?
Between the enduring throne and the final complaint of rejection the prayer gives a conditional promise of return. The implication alone can hold while renewal remains unfulfilled. -/
theorem petition : ¬(∀ (turn restore : Prop), (turn → restore) → restore) := by
  exact fun h => h False False id

end Bible.LamentVoices
