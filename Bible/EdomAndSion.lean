import Bible.Catalog

namespace Bible.EdomAndSion

/-! Oba.1.1 Oba.1.6 Oba.1.8 Oba.1.9 | obadiah-h5662r edom esau esau-mount teman-h8487h | What can the loss of counsel on the mountain tell us about the bravest of its defenders?
Obadiah addresses Edom. The parallel names Edom and the mountain of Esau when counsel disappears. Even if the warriors of the south have lost no strength, fear on the same mountain rules out a guarantee of security from strength. -/
theorem mountain (addresses : Talmud.Person → Catalog.Entry → Prop)
    (lost : Catalog.Entry → Prop)
    (mountain : Talmud.Person → Catalog.Entry)
    (afraid brave : Catalog.Entry → Catalog.Entry → Prop)
    (oracle : addresses Catalog.«obadiah-h5662r» Catalog.edom)
    (land : mountain Catalog.esau = Catalog.«esau-mount»)
    (wisdom : lost Catalog.edom ∧ lost Catalog.«esau-mount»)
    (valiant : brave Catalog.«teman-h8487h» Catalog.«esau-mount»)
    (fear : afraid Catalog.«teman-h8487h» Catalog.«esau-mount») :
    ∃ land, addresses Catalog.«obadiah-h5662r» land ∧ lost land ∧ lost (mountain Catalog.esau) ∧
    ¬ (∀ x, brave x (mountain Catalog.esau) → ¬ afraid x (mountain Catalog.esau)) := by
  rw [land]
  exact ⟨_,oracle,wisdom.1,wisdom.2,fun rule => rule _ valiant fear⟩

/-! Oba.1.10 Oba.1.11 Oba.1.12 Oba.1.13 Oba.1.14 | edom israel jerusalem judah | Can a bystander avoid all the charges simply by refraining from plunder?
The brother is called Jacob. The warning concerns the children of Judah, and the lots fall on Jerusalem. Read the onlooker’s stance as solidarity with the attackers. Even without taking goods, rejoicing at Judah’s ruin would violate the additional warning. -/
theorem bystander (brother gloats : Catalog.Entry → Talmud.Person → Prop)
    (stands loots : Catalog.Entry → Catalog.Entry → Prop)
    (kin : brother Catalog.edom Catalog.israel)
    (against : stands Catalog.edom Catalog.jerusalem)
    (glad : gloats Catalog.edom Catalog.judah)
    (empty : ¬ loots Catalog.edom Catalog.jerusalem) :
    ∃ g, brother g Catalog.israel ∧ stands g Catalog.jerusalem ∧ ¬ loots g Catalog.jerusalem ∧
    ¬ (¬ loots g Catalog.jerusalem → ¬ gloats g Catalog.judah) := by
  exact ⟨_,kin,against,empty,fun h => h empty glad⟩

/-! Oba.1.17 Oba.1.18 Oba.1.21 | israel jerusalem joseph esau | Which two houses have a part in the burning, and which is compared to stubble?
The prophecy locates deliverance on Sion. Fire and flame have different images but the same target. Removing from the three houses those whose image kindles the fire leaves the house of Esau. -/
theorem flame (rescued : Talmud.Person → Catalog.Entry → Prop)
    (promise : rescued Catalog.israel Catalog.jerusalem) :
    let pictures := [(Catalog.israel,"fire",true),(Catalog.joseph,"flame",true),(Catalog.esau,"stubble",false)]
    rescued pictures[0].1 Catalog.jerusalem ∧ (pictures.filter (·.2.2)).map Prod.fst = [Catalog.israel,Catalog.joseph] ∧
    (pictures.filter (!·.2.2)).map Prod.fst = [Catalog.esau] := by
  exact ⟨promise,by decide,by decide⟩

/-! Oba.1.19 Oba.1.20 Oba.1.21 | negeb esau-mount shephelah philistia sepharad jerusalem | Which region occurs as both a point of departure and an inheritance?
The southerners take the mountain of Esau. The captives of Jerusalem gain the cities of the south. Of the four movements in this model, only the south occurs on both sides. Sion also has a role in the final judgment of the mountain. -/
theorem south (takes : Catalog.Entry → Catalog.Entry → Prop)
    (judges : Catalog.Entry → Catalog.Entry → Prop)
    (hill : takes Catalog.negeb Catalog.«esau-mount»)
    (plain : takes Catalog.shephelah Catalog.philistia)
    (fromExile : takes Catalog.sepharad Catalog.negeb)
    (seat : judges Catalog.jerusalem Catalog.«esau-mount») :
    let starts := [Catalog.negeb,Catalog.shephelah,Catalog.sepharad,Catalog.jerusalem]
    let ends := [Catalog.«esau-mount»,Catalog.philistia,Catalog.negeb,Catalog.«esau-mount»]
    starts.filter (fun g => ends.contains g) = [Catalog.negeb] ∧
    (∃ territory, takes Catalog.sepharad territory ∧ takes territory Catalog.«esau-mount») ∧
    takes Catalog.shephelah Catalog.philistia ∧ judges Catalog.jerusalem Catalog.«esau-mount» := by
  exact ⟨by decide,⟨_,fromExile,hill⟩,plain,seat⟩

/-! Oba.1.19 Oba.1.20 | ephraim samaria benjamin gilead israel canaan zarephath | Does the list give Benjamin the only named share?
The list includes the land of Ephraim and Samaria. The other named beneficiaries include the children of Israel in captivity with a claim extending to Sarepta. The host’s share extends to a stated boundary, while Benjamin’s is expressed by a region. The two beneficiary labels differ even if one population is part of the other. -/
theorem lands (field : Talmud.Person → Catalog.Entry)
    (possessed : Catalog.Entry → Prop)
    (share : Talmud.Person → Catalog.Entry → Prop)
    (boundary : Catalog.Entry → Catalog.Entry)
    (regions : possessed (field Catalog.ephraim) ∧ possessed Catalog.samaria)
    (east : share Catalog.benjamin Catalog.gilead)
    (host : share Catalog.israel Catalog.canaan)
    (limit : boundary Catalog.canaan = Catalog.zarephath) :
    possessed (field Catalog.ephraim) ∧ possessed Catalog.samaria ∧ share Catalog.benjamin Catalog.gilead ∧
    ∃ p region, p ≠ Catalog.benjamin ∧ share p region ∧ boundary region = Catalog.zarephath := by
  exact ⟨regions.1,regions.2,east,Catalog.israel,_,by decide,host,limit⟩

/-! Oba.1.20 | jerusalem sepharad negeb | How many different places do the five editions name for the captives of Jerusalem?
Three editions locate the captives in the Bosphorus. The other two read Sepharad. The text comparison counts names and keeps the destination in the south fixed. It makes no claim identifying the two places geographically. -/
theorem captivity :
    let forms := [("Bosphorus",false),("Bosphoro",false),("Bosphoro",false),("Сефараде",true),("בִּסְפָרַ֑ד",true)]
    let route := fun x : String × Bool => (Catalog.jerusalem, if x.2 then some Catalog.sepharad else none, Catalog.negeb)
    ((forms.map route).filter (fun r => r.2.1.isSome)).length = 2 ∧
    ((forms.map route).map (fun r => (r.1,r.2.2))).eraseDups = [(Catalog.jerusalem,Catalog.negeb)] ∧
    (forms.map route).eraseDups.length = 2 := by
  decide

end Bible.EdomAndSion
