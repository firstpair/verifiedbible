
namespace Bible.GospelBoats

/-! Mat.4.21 Mat.4.22 Luk.5.11 | jesus | Did bringing the boats ashore amount to continuing the occupation?
Luke distinguishes landing the boats from leaving everything. Matthew names the boat among what the brothers leave. Their response refutes the claim that landing guarantees a return to work. -/
theorem leave (landed left : Prop) (ashore : landed) (followed : left) : ¬ (landed → ¬ left) :=
  fun rule => rule ashore followed

/-! Mat.8.23 Mat.8.24 Mat.8.25 Luk.8.22 Luk.8.23 Luk.8.24 Mrk.4.36 Mrk.4.38 | jesus | Can the passengers infer that the lake is calm because Jesus sleeps?
The accounts place sleep and the storm together. The disciples wake him because they believe themselves in danger. Sleep is an unreliable test for calm here. -/
theorem sleep (asleep storm calm : Prop) (rest : asleep) (waves : storm)
    (incompatible : storm → ¬ calm) : ¬ (asleep → calm) :=
  fun test => incompatible waves (test rest)

/-! Mat.9.1 Mrk.5.2 Mrk.5.21 Luk.8.26 Luk.8.37 | jesus | Does a return crossing erase the outward journey?
The accounts describe a landing and a return. Reading them together as two legs gives a round trip. With different shores, the two ordered routes cannot coincide. -/
theorem returnTrip {Shore : Type} (home away : Shore) (distinct : home ≠ away)
    (sails : Shore → Shore → Prop) (outward : sails home away) (back : sails away home) :
    (∃ via, sails home via ∧ sails via home) ∧ (home, away) ≠ (away, home) :=
  ⟨⟨away, outward, back⟩, fun same => distinct (congrArg Prod.fst same)⟩

/-! Mat.13.2 Mrk.3.9 Mrk.4.1 Luk.5.2 Luk.5.3 | jesus peter | Does every use of a boat require a crossing?
Mark describes a boat kept available because of the crowd. Matthew and Luke describe teaching from a boat. A lesson just offshore supplies a use even without completing a crossing. -/
theorem platform {Use : Type} (aboard crossing : Use → Prop) (lesson : Use)
    (seat : aboard lesson) (nearShore : ¬ crossing lesson) : ¬ ∀ u, aboard u → crossing u :=
  fun rule => nearShore (rule lesson seat)

/-! Mat.14.13 Mat.14.14 Mrk.6.32 Mrk.6.33 | jesus | Did going away by boat ensure solitude?
The crowd follows on foot. Even if the purpose of leaving was to be alone, the reported arrival of the crowd rules out guaranteed solitude. -/
theorem crowds (boat crowd alone : Prop) (trip : boat) (follow : crowd)
    (incompatible : crowd → ¬ alone) : ¬ (boat → alone) :=
  fun rule => incompatible follow (rule trip)

/-! Mat.14.22 Mat.14.24 Mrk.6.45 Jhn.6.17 Jhn.6.19 Jhn.6.21 | jesus | Was Jesus in the disciples’ boat from the outset?
John distinguishes departure without him from their subsequent willingness to receive him. If he had been aboard throughout, he would have been aboard at departure. -/
theorem ahead {Time : Type} (aboard : Time → Prop) (start : Time)
    (apart : ¬ aboard start) : ¬ ∀ t, aboard t :=
  fun always => apart (always start)

/-! Mat.14.33 Mrk.6.51 Mrk.6.52 Mrk.6.54 | jesus | Is recognizing Jesus the same as understanding the loaves?
Mark describes astonished disciples who had failed to understand and later recognition at the landing. Matthew records a confession in the boat. The earlier lack of understanding is compatible with later recognition by another group. -/
theorem responses (understood recognized confess : Prop) (missed : ¬ understood)
    (shore : recognized) (boat : confess) : (recognized ∧ confess) ∧ ¬ (recognized → understood) :=
  ⟨⟨shore, boat⟩, fun back => missed (back shore)⟩

/-! Mrk.5.18 Mrk.5.19 Mrk.5.20 | jesus | Does being sent home prevent the man from bearing witness?
The request to accompany Jesus is refused. The man is given a task at home and goes on to report what happened. Accompanying Jesus is therefore unnecessary for this testimony. -/
theorem request (aboard tells : Prop) (refusal : ¬ aboard) (report : tells) : ¬ (tells → aboard) :=
  fun needed => refusal (needed report)

/-! Mat.15.39 Mrk.8.10 Mrk.8.13 Mrk.8.14 Mrk.8.19 Mrk.8.20 | jesus | Does forgetting to bring provisions mean that the boat contained no bread?
After the feeding, the boat journeys resume. Mark explicitly counts one loaf on board. The remembered basket counts refer to earlier meals and cannot be added to the present stock. -/
theorem loaf (loaves first second : Nat) (aboard : loaves = 1)
    (earlier : first = 12) (later : second = 7) : loaves ≠ 0 ∧ first - second = 5 := by
  omega

/-! Jhn.6.22 Jhn.6.23 Jhn.6.24 Jhn.6.25 | jesus | How can the crowd find boats after seeing only one?
One boat is reported at the earlier observation. Other boats arrive from Tiberias. With distinct arrivals, the earlier claim of uniqueness cannot be extended to every time. -/
theorem otherBoats {Time Boat : Type} (present : Time → Boat → Prop) (first next : Time)
    (original other : Boat) (only : ∀ b, present first b → b = original)
    (arrival : present next other) (different : other ≠ original) :
    first ≠ next ∧ ¬ ∀ t b, present t b → b = original :=
  ⟨fun same => different (only other (same.symm ▸ arrival)),
    fun permanent => different (permanent next other arrival)⟩

/-! Jhn.21.3 Jhn.21.6 Jhn.21.8 Jhn.21.11 | peter jesus | Can the empty night and the full net refer to the same haul?
John distinguishes an empty night from the later catch counted on shore. With a fixed count for each haul the two observations must concern different hauls. -/
theorem twoHauls {Haul : Type} (count : Haul → Nat) (night morning : Haul)
    (none : count night = 0) (fullNet : count morning = 153) : night ≠ morning := by
  intro same
  rw [same] at none
  omega

end Bible.GospelBoats
