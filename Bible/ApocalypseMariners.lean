import Bible.Catalog
import Bible.Apocalypse

namespace Bible.ApocalypseMariners

/-! Rev.18.9 Rev.18.10 Rev.18.11 Rev.18.15 Rev.18.16 Rev.18.17 Rev.18.18 Rev.18.19 | kings-babylon merchants-babylon mariners-babylon | At which point does the second lament give way to the third?
Kings stand afar off, then merchants, then the seafarers. Verse 17 closes the merchants' speech and introduces the shipmasters and mariners. The end of one account and the beginning of the next share a verse number. Counting the two intervals separately would count that verse twice. -/
theorem voices :
    let speakers := [(Catalog.«kings-babylon»,9,10),(Catalog.«merchants-babylon»,11,17),(Catalog.«mariners-babylon»,17,19)]
  let spans := speakers.flatMap (fun p => (List.range (p.2.2 + 1 - p.2.1)).map (fun i => p.2.1 + i))
  (speakers.map Prod.fst).Nodup ∧ spans.length = 12 ∧ spans.eraseDups.length = 11 ∧ spans.count 17 = 2 ∧ spans.count 19 = 1 := by
  decide

/-! Rev.18.17 Rev.18.18 | mariners-babylon | Who stands at a distance in the third lament?
The description gives shipmasters, people sailing into the lake, mariners and those who work at sea. Membership of any of those classes suffices to place someone in the group standing at a distance. The proof allows people to qualify under several descriptions at once. -/
theorem seafarers (master sailing sailor works far : Nat → Prop)
    (member : Nat → Catalog.Entry → Prop)
    (crew : ∀ x, member x Catalog.«mariners-babylon» ↔ master x ∨ sailing x ∨ sailor x ∨ works x)
    (response : ∀ x, member x Catalog.«mariners-babylon» → far x) :
    ∀ x, ¬ far x → ¬ master x ∧ ¬ sailing x ∧ ¬ sailor x ∧ ¬ works x := by
  intro x near
  have n : ¬ (master x ∨ sailing x ∨ sailor x ∨ works x) := fun h => near (response x ((crew x).mpr h))
  grind

/-! Rev.18.17 Rev.18.18 Rev.18.19 | shipowners-babylon mariners-babylon | Does speaking of those who owned ships make every mariner an owner?
The mariners recall the prosperity of the shipowners. Their words name a group that benefited from the city's trade. An example with a sailor who does not own a ship and an owner who does shows that a statement about the owners' prosperity need not describe every speaker. -/
theorem owners :
    ∃ (member : Bool → Catalog.Entry → Prop) (wealthy : Bool → Prop), (∃ p, member p Catalog.«shipowners-babylon») ∧ (∀ p, member p Catalog.«shipowners-babylon» → wealthy p) ∧ (∃ p, member p Catalog.«mariners-babylon» ∧ ¬ member p Catalog.«shipowners-babylon» ∧ ¬ wealthy p) := by
  refine ⟨fun p g => (p = true ∧ g = Catalog.«shipowners-babylon») ∨ (p = false ∧ g = Catalog.«mariners-babylon»),fun p => p = true,?_⟩
  exact ⟨⟨true,by decide⟩,by decide,⟨false,by decide⟩⟩

/-! Rev.18.18 Rev.18.19 Rev.18.20 Rev.18.21 | angel-millstone babylon mariners-babylon | Who throws dust and who throws the stone into the sea?
The mariners cast dust on their heads. After a call for rejoicing in heaven, a mighty angel throws a stone like a great millstone into the sea. Listing the two actions with their recipients leaves only the second as a sign concerning the fall of Babylon. -/
theorem gestures (sign : Talmud.Person → Catalog.Entry → Prop)
    (speaks : sign Catalog.«angel-millstone» Catalog.babylon) :
    let acts := [(Catalog.«mariners-babylon».slug,"dust","heads"),(Catalog.«angel-millstone».slug,"stone","sea")]
  (acts.filter (fun p => p.2.2 == "sea")).map Prod.fst = [Catalog.«angel-millstone».slug] ∧ (acts.map Prod.fst).Nodup ∧ sign Catalog.«angel-millstone» Catalog.babylon := by
  exact ⟨by decide,by decide,speaks⟩

/-! Rev.18.19 Rev.18.20 Rev.18.21 | angel-millstone babylon | What connects the sign in the sea to the permanence of the city's fall?
The angel interprets the gesture by saying that Babylon will be thrown down and found no more. Given the throwing and the announced connection, the absence of any later finding follows. The sign by itself gives no general rule about cities beside the sea. -/
theorem fall (throws : Talmud.Person → Prop)
    (found : Catalog.Entry → Nat → Prop)
    (time : Nat)
    (stone : throws Catalog.«angel-millstone»)
    (word : throws Catalog.«angel-millstone» → ¬ ∃ t, time < t ∧ found Catalog.babylon t) :
    ∀ t, time < t → ¬ found Catalog.babylon t := by
  have h := (Apocalypse.millstone _ _ stone).mp word
  exact fun t later f => h ⟨t,later,f⟩

/-! Rev.18.21 Rev.18.22 Rev.18.23 Rev.18.24 | merchants-babylon babylon | What is lost beyond the market when Babylon falls?
The merchants' former prominence is recalled as the angel enumerates absences. The passage includes the sound of the mill and the voices of the bride and bridegroom. The lamp belongs to the visual list and craft to the work list. The accusation of bloodshed closes the account. -/
theorem silence (greatIn : Catalog.Entry → Catalog.Entry → Prop)
    (merchants : greatIn Catalog.«merchants-babylon» Catalog.babylon) :
    let lost := [("music","sound"),("craft","work"),("mill","sound"),("lamp","light"),("wedding voices","sound")]
  greatIn Catalog.«merchants-babylon» Catalog.babylon ∧ (lost.filter (fun item => item.2 == "sound")).map Prod.fst = ["music","mill","wedding voices"] ∧ lost.lookup "lamp" = some "light" := by
  exact ⟨merchants,by decide⟩

end Bible.ApocalypseMariners
