import Bible.Fleets
import Bible.RedSea
import Bible.Springs
import Bible.LawAndHistory
import Bible.DeuWaters

namespace Bible.Gates

/-! Ezr.3.7 2Ch.2.16 | cyrus lebanon joppa tyre sidon | Which section of the cedar journey does Ezra specify?
Ezra names the starting region and the port. Chronicles also describes the road from Joppa. Keeping that second leg as a separate premise shows precisely how the earlier transport argument can be reused. -/
theorem cedar (Place : Type) (ship haul : Place → Place → Prop) (forest port city : Place)
    (contract : ship forest port) (road : haul port city) :
    (∃ p, ship forest p ∧ haul p city) ∧ ship forest port :=
  ⟨Bible.Fleets.timber ship haul forest port city contract road,contract⟩

/-! Ezr.10.6 | ezra | Does abstinence from bread alone establish the full fast described here?
Ezra avoids both bread and water. A single exception to either exclusion would break this particular description, even if the other exclusion held. -/
theorem mourning (bread water : Prop) :
    (¬ bread ∧ ¬ water) ↔ ¬ (bread ∨ water) :=
  ⟨fun h x => x.elim h.1 h.2,fun h => ⟨fun b => h (.inl b),fun w => h (.inr w)⟩⟩

/-! Neh.2.13 Neh.2.14 Neh.2.15 | nehemiah fountain-gate jerusalem | Where does the night inspection end?
Trace the landmarks named in order, retaining the point where the animal cannot pass. Returning to the valley gate closes the walk even though the fountain gate is visited only once. -/
theorem circuit :
    let route := ["valley gate","dragon fountain","dung gate","fountain gate","aqueduct","torrent","valley gate"]
    route.head? = route.getLast? ∧ route.count "fountain gate" = 1 ∧
      route.count "valley gate" = 2 := by decide

/-! Neh.3.15 Neh.3.16 | shallum-h7968 nehemiah-h5166i fountain-gate shelah-h7975a | Do the neighboring assignments give both builders the same pool?
Shallum’s section reaches the steps. The next builder, Nehemiah son of Azbuk, works by another description of a pool. Adjacency at the steps alone cannot decide whether two pool references coincide. -/
theorem pools (Place : Type) (steps : Place) (a b : Place) (apart : a ≠ b) :
    ∃ first next other : Place × Place, first.2 = steps ∧ first.2 = next.1 ∧
    first.2 = other.1 ∧ first.1 = next.2 ∧ first.1 ≠ other.2 :=
  ⟨(a,steps),(steps,a),(steps,b),rfl,rfl,rfl,rfl,apart⟩

/-! Neh.3.26 Neh.8.1 Neh.8.3 Neh.8.16 Neh.12.35 Neh.12.36 | water-gate fountain-gate ezra | Which gate joins the building account, the public reading, the booths and the procession?
Compare only the gates named in these selections. The booths are also at Ephraim’s gate and the procession also passes the Fountain Gate. Only the Water Gate appears in both lists and at the public reading. -/
theorem meeting (gate : String) :
    (gate ∈ ["water"] ∧ gate ∈ ["water","ephraim"] ∧ gate ∈ ["fountain","water"]) ↔
      gate = "water" := by
  constructor
  · intro h
    simpa using h.1
  · rintro rfl
    decide

/-! Neh.9.15 Neh.9.20 | israel | What provision recurs in the two recollections?
The first passage mentions bread, water and land. In the second, manna occupies the food category alongside the Spirit and water. Compare categories while preserving the order of the first list. -/
theorem provision :
    ["food","water","land"].filter (fun x => ["instruction","food","water"].contains x) =
    ["food","water"] := by decide

/-! Neh.9.25 Deu.6.11 | israel | What inference about ownership does the inherited cistern defeat?
Nehemiah describes the cisterns anticipated in Deuteronomy. Apply the earlier distinction between the resident and the digger to rule out an inference from possession to construction. -/
theorem inherited (P : Type) (resident worker : P) (dug owns : P → Prop)
    (labor : dug worker) (gift : owns resident) (other : ¬ dug resident) :
    ¬ (∀ p, owns p → dug p) :=
  (Bible.DeuWaters.cistern resident worker dug owns labor gift other).2

/-! Neh.13.2 | balaam israel | Does the purpose for hiring Balaam establish the result?
The intention was a curse and the reported outcome a blessing. For distinct outcomes the transformation cannot have left the intention unchanged. -/
theorem reversal (Outcome : Type) (curse blessing : Outcome) (turn : Outcome → Outcome)
    (different : curse ≠ blessing) (result : turn curse = blessing) :
    turn ≠ id := by
  intro same
  rw [same] at result
  exact different result

/-! Tob.8.7 Jdt.9.17 | tobias-younger judith-douay | How does the general invocation include creatures of the waters?
Tobias names waters and their creatures. Judith addresses the creator of waters and of all creation. Restrict a universal claim to sea, spring and river creatures without assuming that the three habitats exhaust creation. -/
theorem invocation (C : Type) (sea spring river allMade bless : C → Prop)
    (includeWater : ∀ c, sea c ∨ spring c ∨ river c → allMade c)
    (call : ∀ c, allMade c → bless c) :
    ∀ c, sea c ∨ spring c ∨ river c → bless c :=
  fun c h => call c (includeWater c h)

/-! Jdt.2.15 | cilicia japheth-coast | Which end of the boundary is qualified as southern?
The account moves from Cilicia to the coasts of Japheth and locates the latter toward the south. Knowing the endpoint’s direction alone leaves the origin’s direction undetermined. -/
theorem boundary (origin coast : Nat) (distinct : origin ≠ coast) :
    ∃ south : Nat → Prop, south coast ∧ ¬ south origin :=
  ⟨fun p => p = coast,rfl,distinct⟩

/-! Jdt.5.12 Jdt.5.13 Jdt.9.8 Exo.14.22 Exo.14.28 | achior-judith judith-douay egypt israel | Do Achior’s two groups have the same outcome in the sea?
Both groups enter the same place. The contrast between the dry crossing and the loss of the pursuers supplies exactly the two cases needed for the Exodus argument. -/
theorem history (G : Type) (entered crossed : G → Prop) (a b : G)
    (pass : entered a ∧ crossed a) (lost : entered b ∧ ¬ crossed b) :
    ¬ ∀ g h, entered g → entered h → (crossed g ↔ crossed h) :=
  (Bible.RedSea.passage entered crossed a b pass lost).2

/-! Jdt.5.15 Exo.15.23 Exo.15.25 | achior-judith moses | Does the description of the fountains imply a change?
Achior compresses the change from bitter to sweet into a single line. The two conditions distinguish moments even if the spring is the same one throughout. -/
theorem springs (drink : Nat → Prop) (a b : Nat) (bitter : ¬ drink a)
    (sweet : drink b) : a ≠ b :=
  (Bible.Springs.bitter drink a b bitter sweet).1

/-! Jdt.7.6 Jdt.7.7 Jdt.7.9 Jdt.7.11 Jdt.11.10 | bethulia judith-douay | Is a little refreshment compatible with a shortage?
The narrative distinguishes receiving some water from having enough. A positive ration smaller than the need leaves a positive deficit. Calling this a shortage therefore does not imply that nobody drank. -/
theorem ration (received need : Nat) (someWater : 0 < received) (short : received < need) :
    0 < need - received ∧ need - received < need ∧ received ≠ 0 := by omega

def periods : List (String × String × Nat × Nat) := [
  ("en","watch",20,5),
  ("it","watch",20,5),
  ("la","watch",20,5),
  ("ru","encirclement",34,5)]

/-! Jdt.7.11 Jdt.7.23 Jdt.7.24 Jdt.7.25 | bethulia ozias-bethulia | Which of the two intervals agrees across the four editions?
The Douay, Martini and Vulgate readings count twenty days of watch. The Synodal reading counts thirty-four days with the army around the city. The proposed wait is five days in each. The arithmetic compares the stated numbers without identifying their starting events. -/
theorem durations :
    periods.map (fun p => p.2.2.2) = [5,5,5,5] ∧
    periods.map (fun p => p.2.2.1) = [20,20,20,34] ∧
    periods.map (fun p => p.2.1) = ["watch","watch","watch","encirclement"] := by decide

/-! Jdt.7.23 Jdt.7.24 Jdt.7.25 Jdt.8.10 Jdt.8.13 | ozias-bethulia judith-douay bethulia | Does the five-day proposal rule out later help?
Ozias gives a conditional plan for the city. Judith objects to putting a date on mercy. The earlier deadline argument supplies a possible later day on which the condition for the plan has already been met. -/
theorem later (today : Nat) (act : Prop) (plan : ∀ day, today + 5 < day → act) :
    ∃ day, today + 5 < day ∧ act := by
  obtain ⟨day,_,late⟩ := Bible.LawAndHistory.deadline today
  have h := Nat.lt_of_not_ge late
  exact ⟨day,h,plan day h⟩

/-! Jdt.16.5 Jdt.16.18 | judith-douay assyria | What changes in the song’s use of the mountains?
At the start the mountains mark the army’s origin. Near the close the mountains themselves move. Keeping the subject and the action together distinguishes the two uses of the same landscape. -/
theorem mountains :
    let lines := [("army","from mountains"),("mountains","move with waters")]
    lines.map Prod.fst = ["army","mountains"] ∧ lines[0]? ≠ lines[1]? := by decide

end Bible.Gates
