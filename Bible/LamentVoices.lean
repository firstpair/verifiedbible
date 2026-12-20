import Bible.Catalog

namespace Bible.LamentVoices

/-! Lam.1.6 Lam.1.7 Lam.1.11 Lam.1.14 Lam.1.15 | jerusalem judah | Does remembering the treasures mean the city still possesses them?
The voice that remembers Jerusalem’s earlier possessions describes the exchange for bread. Within the lament for Juda, an object surrendered in the exchange is an example of something that belongs to the past but is no longer held. -/
theorem treasures (former traded held : Catalog.Entry → Nat → Prop)
    (pleadsFor : Catalog.Entry → Talmud.Person → Prop)
    (voice : pleadsFor Catalog.jerusalem Catalog.judah)
    (exchange : ∃ x, former Catalog.jerusalem x ∧ traded Catalog.jerusalem x)
    (gone : ∀ x, traded Catalog.jerusalem x → ¬ held Catalog.jerusalem x) :
    ∃ city, pleadsFor city Catalog.judah ∧ ∃ x, former city x ∧ ¬ held city x := by
  obtain ⟨x,h,t⟩ := exchange
  exact ⟨Catalog.jerusalem,voice,x,h,gone x t⟩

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

/-! Lam.2.2 Lam.2.4 Lam.2.5 Lam.2.6 Lam.2.7 | israel judah jerusalem | Can the sound in the sanctuary establish that a feast is taking place?
The strongholds of Israel and Juda fall and the feasts are forgotten in Sion. Yet the enemy’s noise in the sanctuary sounds like a feast. The city itself supplies a counterexample to deciding the occasion from the sound. -/
theorem noise (fallen : Talmud.Person → Prop)
    (clamour feast : Catalog.Entry → Prop)
    (loss : fallen Catalog.israel)
    (walls : fallen Catalog.judah)
    (heard : clamour Catalog.jerusalem)
    (ceased : ¬ feast Catalog.jerusalem) :
    (∀ p ∈ [Catalog.israel,Catalog.judah], fallen p) ∧ ¬ (∀ city, clamour city → feast city) := by
  constructor
  · simp [loss,walls]
  · exact fun sign => ceased (sign _ heard)

/-! Lam.2.8 Lam.2.9 Lam.2.10 Lam.2.14 Lam.2.15 | jerusalem gentile | Can the prophets see something while no vision from the Lord is found?
Jerusalem’s rulers are among the nations. The prophetic visions for the city are called false. Distinguish the report of a vision from its source. A false one can occur precisely where the report denies any vision from the Lord. -/
theorem visions (rulersAmong : Catalog.Entry → Catalog.Entry → Prop)
    (seen divine : Catalog.Entry → Nat → Prop)
    (exile : rulersAmong Catalog.jerusalem Catalog.gentile)
    (absence : ∀ n, seen Catalog.jerusalem n → ¬ divine Catalog.jerusalem n)
    (report : ∃ n, seen Catalog.jerusalem n) :
    ∃ city n, rulersAmong city Catalog.gentile ∧ seen city n ∧ ¬ divine city n := by
  obtain ⟨n,h⟩ := report
  exact ⟨Catalog.jerusalem,n,exile,h,absence n h⟩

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

/-! Lam.4.1 Lam.4.2 Lam.4.4 Lam.4.5 | jerusalem | Which earlier privilege fails to guarantee survival in the streets?
The lament compares the sons of Sion in their gold to earthen vessels. It also recalls the deaths of people once fed delicately. A single one of those deaths excludes a general guarantee based on earlier nourishment. -/
theorem gold (delicately survived : Catalog.Entry → Nat → Prop)
    (person : Nat)
    (food : delicately Catalog.jerusalem person)
    (street : ¬ survived Catalog.jerusalem person) :
    ¬ (∀ p, delicately Catalog.jerusalem p → survived Catalog.jerusalem p) := by
  exact fun guarantee => street (guarantee _ food)

/-! Lam.4.7 Lam.4.8 Lam.4.9 | nazirites | Can a single unchanging description cover both portraits of the Nazarites?
The first line compares the Nazarites’ brightness to snow. The next describes their faces as blacker than coals. Under a single group identification, keeping both descriptions requires a change of state. -/
theorem colour (appearance : Catalog.Entry → Nat → String)
    (before : appearance Catalog.nazirites 7 = "bright")
    (after : appearance Catalog.nazirites 8 = "dark") :
    appearance Catalog.nazirites 7 ≠ appearance Catalog.nazirites 8 ∧ ¬ ∃ colour, ∀ v ∈ [7,8], appearance Catalog.nazirites v = colour := by
  have diff : appearance Catalog.nazirites 7 ≠ appearance Catalog.nazirites 8 := by rw [before,after]; decide
  refine ⟨diff,?_⟩
  rintro ⟨c,one⟩
  exact diff ((one 7 (by decide)).trans (one 8 (by decide)).symm)

/-! Lam.4.11 Lam.4.12 Lam.4.13 Lam.4.16 Lam.4.17 | jerusalem | Did either the confidence in the gates or the watch for help prove reliable?
Kings would not have believed that an enemy could enter Jerusalem. He entered, and the nation to which the watchers looked could not save them. Neither route to security succeeded. -/
theorem watch (entry rescue : Catalog.Entry → Prop)
    (breach : entry Catalog.jerusalem)
    (vain : ¬ rescue Catalog.jerusalem) :
    ¬ (¬ entry Catalog.jerusalem ∨ rescue Catalog.jerusalem) := by
  exact fun either => either.elim (fun closed => closed breach) vain

/-! Lam.4.18 Lam.4.19 |  | Do the two routes away from the streets avoid pursuit?
As the end approaches, the pursuers follow on the mountains and wait in the wilderness. Each of the two routes encounters a threat. -/
theorem pursuit (mountain followed ambush : Prop)
    (high : mountain → followed)
    (low : ¬mountain → ambush) : followed ∨ ambush := by
  exact (Classical.em mountain).elim (fun h => Or.inl (high h)) (fun h => Or.inr (low h))

/-! Lam.4.21 Lam.4.22 | edom uz jerusalem | Who in the last two lines receives the warning about the cup?
Edom, addressed in the land of Hus, is warned that the cup will reach her too. The promise of no further exile is addressed to Sion. The two addresses cannot be exchanged by treating both as one occurrence of “daughter”. -/
theorem cup (dwells : Catalog.Entry → Catalog.Entry → Prop)
    (warned released : Catalog.Entry → Prop)
    (land : dwells Catalog.edom Catalog.uz)
    (warning : warned Catalog.edom)
    (promise : released Catalog.jerusalem) :
    ∃ x y, dwells x Catalog.uz ∧ warned x ∧ released y ∧ x ≠ y := by
  exact ⟨Catalog.edom,Catalog.jerusalem,land,warning,promise,by decide⟩

/-! Lam.5.1 Lam.5.2 Lam.5.3 Lam.5.5 Lam.5.6 Lam.5.7 Lam.5.8 | egypt assyria | To whom does the dispossessed community reach out for bread?
The appeal remembers lost homes, fatherless families and forced labour. Egypt and Assyria are named in the search for bread even though the lament reports no deliverer. -/
theorem bread (appeal : String → Prop)
    (west : appeal Catalog.egypt.slug)
    (east : appeal Catalog.assyria.slug) : ∃ a b, a ≠ b ∧ appeal a ∧ appeal b := by
  exact ⟨Catalog.egypt.slug,Catalog.assyria.slug,by decide,west,east⟩

/-! Lam.5.10 Lam.5.11 Lam.5.12 Lam.5.13 | jerusalem judah | Can a list restricted to rulers describe all the sufferers named here?
The poem mentions women in Sion and in the cities of Juda as well as princes, young men and children. A child outside the class of rulers is sufficient to show the restriction is too narrow. -/
theorem children (inCity : Catalog.Entry → Prop)
    (inTowns : Talmud.Person → Prop)
    (hurt ruler : Nat → Prop)
    (city : inCity Catalog.jerusalem)
    (towns : inTowns Catalog.judah)
    (child : ∃ n, hurt n ∧ ¬ ruler n) :
    inCity Catalog.jerusalem ∧ inTowns Catalog.judah ∧ ¬ (∀ n, hurt n → ruler n) := by
  obtain ⟨n,h,nr⟩ := child
  exact ⟨city,towns,fun all => nr (all n h)⟩

/-! Lam.5.19 Lam.5.20 Lam.5.21 Lam.5.22 |  | Does the closing petition itself assert that renewal has happened?
Between the enduring throne and the final complaint of rejection the prayer gives a conditional promise of return. The implication alone can hold while renewal remains unfulfilled. -/
theorem petition : ¬(∀ (turn restore : Prop), (turn → restore) → restore) := by
  exact fun h => h False False id

end Bible.LamentVoices
