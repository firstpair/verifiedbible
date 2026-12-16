
namespace Bible.BrookCrossings

/-! 1Sa.30.9 1Sa.30.10 1Sa.30.21 | david besor | How many of the original six hundred remained at Besor?
The pursuit party and the exhausted men account for the original company. The count on David’s return checks the subtraction independently. -/
theorem company (remaining : Nat) : 400 + remaining = 600 ↔ remaining = 200 := by
  omega

/-! 1Sa.30.21 1Sa.30.22 1Sa.30.23 1Sa.30.24 1Sa.30.25 | besor david | Does equal treatment give the two groups equal totals?
David gives the same portion to each person. With four hundred in pursuit and two hundred at the baggage, the larger group receives twice as much in aggregate. The proposed exclusion would instead leave two hundred people without a share. -/
theorem shares (share : Nat) (positive : 0 < share) :
    400 * share = 2 * (200 * share) ∧ 200 * share > 0 ∧
    400 * share + 200 * share = 600 * share := by
  omega

/-! 2Sa.15.23 Jhn.18.1 | kidron david jesus | What can be inferred from the common crossing by David and Jesus?
Both passages take a party across the Kidron. One continues toward the wilderness and the other enters a garden. The shared crossing is a prefix of the two itineraries. -/
theorem crossing {Site : Type} (brook wilderness garden : Site) (h : wilderness ≠ garden) :
    [brook,wilderness].take 1 = [brook,garden].take 1 ∧ [brook,wilderness] ≠ [brook,garden] := by
  simp [h]

/-! 1Ki.2.36 1Ki.2.37 1Ki.2.39 1Ki.2.40 1Ki.2.41 1Ki.2.42 1Ki.2.43 | kidron solomon shimei | Is proof of a particular crossing needed to establish that Shimei left Jerusalem?
The general order requires remaining in Jerusalem. The warning mentions the Kidron. The later account reports travel to Geth. Under the general order, departure is sufficient irrespective of the route. -/
theorem condition (left crossed : Prop) (trip : left) : ¬ (¬ left ∧ ¬ crossed) := by
  exact fun stayed => stayed.1 trip

/-! 1Ki.15.13 2Ch.15.16 | kidron asa maacah-h4601k | What elements of Asa’s decision appear in both accounts?
In both Kings and Chronicles Maacha loses her position and the object is destroyed at the Kidron. Extract the common pair of actions even when Chronicles also describes breaking it up. -/
theorem authority (removed broken burned : Prop) (chronicles : removed ∧ broken ∧ burned) : removed ∧ burned := by
  exact ⟨chronicles.1, chronicles.2.2⟩

/-! 2Ki.23.4 2Ki.23.6 2Ki.23.12 2Ch.30.14 | kidron | Must everything taken to the Kidron have remained there?
The report of the vessels follows their ashes onward to Bethel. That onward movement suffices to refute the claim that the Kidron was the final destination of everything brought there. -/
theorem routes {Item : Type} (reached continued : Item → Prop) (ashes : Item)
    (k : reached ashes) (b : continued ashes) : ¬ (∀ x, reached x → ¬ continued x) := by
  exact fun rule => rule ashes k b

/-! Jer.31.40 Jol.3.2 Jol.3.12 | kidron | Does reading Joel’s valley alongside Jeremiah require identifying the two locations?
Joel repeats the valley of Josaphat as the gathering place and seat of judgment. The STEP connection to the Kidron is a separate geographical premise. Transferring Joel’s descriptions to the Kidron requires supplying that premise. -/
theorem valley {Site : Type} (gather judge : Site → Prop) (valley kidron : Site)
    (identified : valley = kidron) (g : gather valley) (j : judge valley) : gather kidron ∧ judge kidron := by
  exact identified ▸ And.intro g j

/-! 1Ma.16.5 1Ma.16.6 1Ma.16.9 | cedron-town john-simon judas-simon | Who crosses first on the way to Cedron?
The men see John cross before following him. The later pursuit reaches a built settlement called Cedron. The sequence gives no name to the intervening river. -/
theorem town (john followers arrival : Nat) (first : john < followers) (later : followers < arrival) : john < arrival := by
  omega

/-! Jdg.4.7 Jdg.4.13 Jdg.4.15 Psa.82.10 | kishon sisera | Does Sisera’s arrival with the chariots establish the outcome?
Separate the gathering predicted at the Kishon from the subsequent defeat recalled by the psalm. The arrival report alone supplies only the first part of the prediction. -/
theorem assembly (arrived defeated : Prop) (a : arrived) : (arrived ∧ defeated) ↔ defeated := by
  exact ⟨And.right, fun h => ⟨a,h⟩⟩

/-! Jdg.4.13 1Ki.18.40 | kishon sisera elijah | Does the common spelling Cison identify a single episode?
The gathering of Sisera’s force and the passage about Elijah use the same place. In a register keyed by both location and participant the records remain distinct. -/
theorem different {Site Actor : Type} (kishon : Site) (sisera elijah : Actor) (h : sisera ≠ elijah) : (kishon,sisera) ≠ (kishon,elijah) := by
  simp [h]

end Bible.BrookCrossings
