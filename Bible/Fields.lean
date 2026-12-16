import Bible.LawAndHistory

namespace Bible.Fields

/-! Jdg.4.19 Jdg.5.25 | jael sisera | Do the narrative and the song agree on Jael’s answer?
The song adds the dish and butter. Restrict the comparison to the request and the drink and both witnesses give the same ordered pair. The additional gift leaves that pair unchanged. -/
theorem milk (extra : List String) :
    let account := ["water","milk"]
    let song := ["water","milk"] ++ extra
    song.take 2 = account ∧ song[0]? ≠ song[1]? := by
  exact ⟨rfl,by simp⟩

/-! Jdg.5.4 Jdg.5.19 Jdg.5.20 Jdg.5.21 | kishon sisera deborah | Does fighting by the waters guarantee spoils?
The song opens with rain, names the waters of Megiddo and recalls the Kishon. It explicitly denies that the kings took spoils. Their participation defeats an inference from presence in the battle to gain. -/
theorem spoils (fought gain : Prop) (present : fought) (empty : ¬ gain) :
    ¬ (fought → gain) := fun h => empty (h present)

/-! Jdg.7.1 Jdg.7.3 Jdg.7.4 Jdg.7.5 Jdg.7.6 Jdg.7.7 Jdg.7.8 | harod gideon | How do the two departures at the spring add up?
The first departure leaves ten thousand. Reuse the earlier partition of that group at the water. Adding the two groups sent home recovers all but the three hundred retained from the original assembly. -/
theorem departures (start first second kept : Nat) (initial : start = first + 10000)
    (left : first = 22000) (groups : kept + second = 10000) (chosen : kept = 300) :
    start = 32000 ∧ first + second = 31700 ∧ start - (first + second) = kept := by
  have other := Bible.LawAndHistory.at_the_water kept second groups chosen
  omega

/-! Jdg.7.6 Jdg.7.12 | gideon midian | Can the sand comparison give a numerical ratio to Gideon’s three hundred?
The account counts the selected men but describes the camels by comparison to sand. Even granting an arbitrary lower bound on the second quantity leaves two possible totals with distinct whole-number ratios to three hundred. -/
theorem sand (bound : Nat) :
    ∃ a b, bound < a ∧ bound < b ∧ a / 300 ≠ b / 300 := by
  exact ⟨300 * (bound + 1),300 * (bound + 2),by omega,by omega,by omega⟩

/-! Jdg.10.15 Jdg.10.16 |  | What follows the plea in the account of the districts?
The Douay “coasts” here describes territory. Confessing and asking for help precede the removal of idols and the change of service. If the account is read as an ordered sequence, the plea comes before the change of service even without a direct comparison of those two steps. -/
theorem districts (plea removal service : Nat) (first : plea < removal)
    (next : removal ≤ service) : plea < service := Nat.lt_of_lt_of_le first next

/-! Rut.2.8 Rut.2.9 Rut.2.10 | ruth boaz | Does permission at the vessels imply that Ruth was already thirsty?
Boaz gives Ruth instructions for a future need. A standing permission conditional on thirst is compatible with her feeling no thirst at the moment of speaking. The same language can cover a later visit to the vessels. -/
theorem vessels (thirst : Nat → Prop) (now later : Nat)
    (noneYet : ¬ thirst now) (need : thirst later) :
    ∃ allowed : Nat → Prop, (∀ t, thirst t → allowed t) ∧ allowed later ∧ ¬ thirst now :=
  ⟨thirst,fun _ h => h,need,noneYet⟩

end Bible.Fields
