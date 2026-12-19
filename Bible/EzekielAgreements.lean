import Bible.Catalog
import VerifiedTalmud.CordOfTwins
import VerifiedTalmud.InfantsBeneathTheField
import VerifiedTalmud.WillowOfTheBrookNotOfTheMountains
import VerifiedTalmud.ResponsesToGreatness
import VerifiedTalmud.FishSoughtForTheSick
import VerifiedTalmud.InclinationNamesByProphets
import VerifiedTalmud.PappaMySpiritWithinYou
import VerifiedTalmud.HisdaAndTheThirteenthShare
import VerifiedTalmud.AllotmentsOfTheWorldToCome

namespace Bible.EzekielAgreements
open Talmud

/-! Ezk.16.4 | ezekiel | How many acts does the discussion count alongside the birth?
The passage describes missing care, including washing. The discussion counts five acts including delivery. Counting delivery once leaves four other items in its enumeration. -/
theorem care (other : Nat) : 1 + other = 1 + 1 + 1 + 1 + 1 ↔ other = 4 := by
  have count := (CordOfTwins.consequence 1 1 1 1 1).2 rfl rfl rfl rfl rfl
  rw [count]; omega

/-! Ezk.16.4 | ezekiel | How does the story of the infants use the language of birth?
The cited narrative imagines the children concealed beneath the ground. With that concealment given, the model makes later visibility depend on reappearance. -/
theorem field (emerged : Bool) : InfantsBeneathTheField.visible true emerged = true ↔ emerged = true :=
  (InfantsBeneathTheField.consequence emerged).2

/-! Ezk.17.5 | ezekiel | Does a location beside water settle the identification of a willow?
Fix the brook location in the discussion of the willow. The mountain variety remains excluded in the Talmud model, so the identification still matters. -/
theorem willow (mountain : Bool) : WillowOfTheBrookNotOfTheMountains.fitWillow true mountain = true ↔ mountain = false := by
  cases mountain
  · exact ⟨fun _ => rfl,fun _ => (WillowOfTheBrookNotOfTheMountains.textualCase true).2.2⟩
  · rw [(WillowOfTheBrookNotOfTheMountains.textualCase true).2.1]; decide

/-! Ezk.28.2 | tyre hiram ezekiel | Whom does the discussion associate with the boast from the heart of the sea?
Ezekiel addresses the prince of Tyre. In the Talmud’s list of responses to greatness, excluding the other four proud speakers singles out Hiram. This identifies the speaker in that interpretation. -/
theorem tyre (person : Person) : person = Catalog.hiram ↔
    person ∈ ResponsesToGreatness.proud ∧ person ∉ [Talmud.Catalog.«nimrod»,Talmud.Catalog.«pharaoh»,Talmud.Catalog.«sennacherib»,Talmud.Catalog.«nebuchadnezzar»] :=
  (ResponsesToGreatness.lastKing person).symm

/-! Ezk.32.14 | ezekiel | In the reading of the quiet river, which outcome counts as a sign?
The discussion first assumes a search for fish. In the imported reading the sign is precisely that the search fails. The verse itself describes a change in the waters. -/
theorem fish (found : Bool) : FishSoughtForTheSick.signFulfilled true found = true ↔ found = false := by
  rw [(FishSoughtForTheSick.textualCase found).2]; cases found <;> decide

/-! Ezk.36.26 | ezekiel isaiah solomon | How many images occur in the group that includes the heart of stone?
The discussion sets Solomon’s one expression beside three prophetic expressions, including Ezekiel’s stone. Subtracting Solomon’s contribution from the combined four recovers three. -/
theorem stone (prophetic : Nat) : 1 + prophetic = 4 ↔ prophetic = 3 := by
  have count := (InclinationNamesByProphets.textualCase 1 3).2 rfl rfl
  exact ⟨fun h => Nat.add_left_cancel (h.trans count.symm),fun eq => eq ▸ count⟩

/-! Ezk.36.27 | ezekiel | How does Rav Pappa read the promise after the cleansing?
The imported reading gives the gift of the spirit a sufficient role. With independent willingness absent, the model makes walking in the statutes equivalent to receiving that gift. -/
theorem spirit (given : Bool) : PappaMySpiritWithinYou.walksInStatutes given false = true ↔ given = true := by
  cases given
  · rw [PappaMySpiritWithinYou.consequence.2]
  · exact ⟨fun _ => rfl,fun _ => (PappaMySpiritWithinYou.textualCase false).2⟩

/-! Ezk.48.21 Ezk.48.22 | ezekiel | Under what condition does the prince count as a thirteenth full share?
The text locates the prince’s portion beside the central district. Rav Ḥisda’s model assumes twelve equal ordinary shares. Their sum with the extra portion totals thirteen ordinary shares exactly when the extra portion is a full one. -/
theorem prince (unit extra : Nat) : extra = unit ↔ HisdaAndTheThirteenthShare.total unit extra = 13 * unit :=
  (HisdaAndTheThirteenthShare.textualCase unit extra).2.symm

/-! Ezk.48.29 Ezk.48.31 | ezekiel | How does the future allotment combine different kinds of ground?
The reading of the future allotment asks about mountain, lowland and valley for each recipient. With mountain and lowland present, holding the valley is exactly the remaining condition. -/
theorem terrain (valley : Bool) : AllotmentsOfTheWorldToCome.holdsAll true true valley = true ↔ valley = true := by
  rw [(AllotmentsOfTheWorldToCome.textualCase true true valley).2]; simp

/-! Ezk.47.21 Ezk.47.22 Ezk.47.23 Ezk.48.29 Ezk.48.31 | israel ezekiel | Does allocating to tribes settle the direct allocation to individuals?
The verses mention both tribes and individual recipients. The Talmud model distinguishes the initial tribal division from a direct initial allocation to individuals. Under the first premise the second must be absent for this classification. -/
theorem tribes (direct : Bool) : AllotmentsOfTheWorldToCome.dividedByTribe true direct = true ↔ direct = false := by
  exact ⟨(AllotmentsOfTheWorldToCome.consequence true direct).2,fun eq => by subst direct; decide⟩

end Bible.EzekielAgreements
