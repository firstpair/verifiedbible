import Bible.Catalog

namespace Bible.ApocalypseLocusts

/-! Rev.9.1 Rev.9.2 Rev.9.3 |  | What intervenes between receipt of the key and the appearance of the locusts?
The sequence gives the key, the opening, the smoke and then the locusts from the smoke. It also places the darkening of sun and air after the smoke. These dependencies make the key earlier than either effect even if the two effects are not ranked against each other. -/
theorem pit (key opening smoke darkness locusts : Nat)
    (sequence : key < opening ∧ opening < smoke)
    (first : smoke < darkness)
    (second : smoke < locusts) : key + 3 ≤ min darkness locusts := by
  omega

/-! Rev.9.4 Rev.9.5 Rev.9.6 Rev.7.3 |  | What restriction links the locusts to the earlier marking of foreheads?
Their power is restricted to unmarked people, and killing is excluded. A marked person or a tree cannot be a permitted target. The five months concern torment. A wish for death is distinct from the permission to kill. -/
theorem sign (attacked marked tree killed : Nat → Prop)
    (scope : ∀ x, attacked x → ¬ marked x ∧ ¬ tree x)
    (limit : ∀ x, attacked x → ¬ killed x) :
    ∀ x, marked x ∨ tree x ∨ killed x → ¬ attacked x := by
  intro x bad hurt
  obtain ⟨a,b⟩ := scope x hurt
  have c := limit x hurt
  grind

/-! Rev.9.7 Rev.9.8 Rev.9.9 Rev.9.10 Rev.9.17 Rev.9.18 Rev.9.19 |  | How do the two descriptions of tails differ despite both being dangerous?
The locusts' faces are likened to human faces, their teeth to lions' teeth and their tails to scorpions. The horses' heads are likened to lions' heads and their tails to serpents. The shared lion comparison applies to different parts. -/
theorem tails :
    let first := [("face","man"),("teeth","lion"),("tail","scorpion")]
  let second := [("head","lion"),("tail","serpent")]
  first.lookup "tail" ≠ second.lookup "tail" ∧ first.lookup "teeth" = second.lookup "head" ∧ first.lookup "head" = none := by
  decide

/-! Rev.9.10 Rev.9.11 | hebrew abaddon greek latin | How many kings does the English list of three names place over the locusts?
Hebrew, Greek and Latin are language labels for three forms given to the angel of the pit. The spelling entries have different language keys, and lookup by these keys recovers one king. The forms are retained in their printed order. -/
theorem king :
    let readings := [(Catalog.hebrew,"Abaddon",Catalog.abaddon),(Catalog.greek,"Apollyon",Catalog.abaddon),(Catalog.latin,"Exterminans",Catalog.abaddon)]
  (readings.map Prod.fst).Nodup ∧ (readings.map (fun p => p.2.1)).Nodup ∧ (readings.map (fun p => p.2.2)).eraseDups = [Catalog.abaddon] := by
  decide

/-! Rev.9.12 Rev.9.13 Rev.9.14 Rev.9.15 Rev.16.12 | angels-euphrates euphrates kings-east | What distinguishes those released at the sixth trumpet from those given a way through the river at the sixth vial?
The earlier command is addressed to the sixth angel and concerns four angels at the Euphrates. The later drying of that river prepares a route for kings. Matching the river in the two records still leaves two different actions and two different groups. -/
theorem river (count : Catalog.Entry → Nat)
    (four : count Catalog.«angels-euphrates» = 4) :
    let scenes := [(Catalog.euphrates,"released",Catalog.«angels-euphrates»),(Catalog.euphrates,"way prepared",Catalog.«kings-east»)]
  (scenes.map Prod.fst).eraseDups = [Catalog.euphrates] ∧ (scenes.map (fun p => p.2.2)).Nodup ∧ count Catalog.«angels-euphrates» = 4 := by
  exact ⟨by decide,by decide,four⟩

/-! Rev.9.15 Rev.9.16 |  | What does the product heard by the seer count?
Twenty thousand times ten thousand is the number of horsemen. The text gives four for the angels and a third for the human losses. The product therefore fixes the army size without applying a third to the riders or dividing them among the angels. -/
theorem army (horsemen : Nat)
    (number : horsemen = 20000 * 10000) : horsemen = 200000000 ∧ horsemen % 3 = 2 := by
  subst horsemen
  decide

/-! Rev.9.17 Rev.9.18 Rev.9.19 |  | Which three things come from the mouths of the horses?
Fire, smoke and brimstone are the three named plagues. The description adds the tails as a means of injury. The enumeration of plagues remains three and the list of places of power remains two. -/
theorem plagues :
    let plagues := ["fire","smoke","brimstone"]
  let sources := ["mouths","tails"]
  plagues.length = 3 ∧ plagues.Nodup ∧ sources.length = 2 ∧ "tails" ∉ plagues := by
  decide

/-! Rev.9.18 Rev.9.19 Rev.9.20 Rev.9.21 |  | Does survival of the three plagues guarantee repentance?
Using the exact third for those killed, an exhaustive partition leaves two survivors per person killed. The report on those left says they did not repent. A positive population then excludes the claim that all remaining people repented. -/
theorem survivors (total dead left repenting : Nat)
    (somePeople : 0 < total)
    (third : 3 * dead = total)
    (rest : dead + left = total)
    (report : repenting = 0) : left = 2 * dead ∧ repenting < left := by
  omega

end Bible.ApocalypseLocusts
