import Bible.Catalog

namespace Bible.MatthewRock

/-! Mat.16.1 Mat.16.2 Mat.16.3 Mat.16.4 | pharisee sadducee jonah | Why does the colour red fail to determine a single forecast in the reply about signs?
The Pharisees and Sadducees request a sign from heaven. Evening redness and a red, lowering morning have opposite readings. A rule looking only at redness could not reproduce both. The exception about Jonas belongs to the further question of discerning the times. -/
theorem sky (ask : Catalog.Entry → Prop)
    (exception : Talmud.Person → Prop)
    (request : ask Catalog.pharisee ∧ ask Catalog.sadducee)
    (answer : exception Catalog.jonah) :
    ask Catalog.pharisee ∧ ask Catalog.sadducee ∧ exception Catalog.jonah ∧ ¬ ∃ forecast : String → String, forecast "red" = "fair" ∧ forecast "red" = "storm" := by
  exact ⟨request.1,request.2,answer,fun ⟨_,h,k⟩ => (by decide : "fair" ≠ "storm") (h.symm.trans k)⟩

/-! Mat.16.5 Mat.16.6 Mat.16.7 Mat.16.8 Mat.16.9 Mat.16.10 Mat.16.11 Mat.16.12 | jesus pharisee sadducee | What changes in the interpretation of the warning after the crossing?
The disciples have forgotten bread and first take the warning literally. Jesus reminds them of the two feedings. They then understand the reference to teaching. The same groups remain in the warning while its object changes in their understanding. -/
theorem leaven (warns : Talmud.Person → Catalog.Entry → Prop)
    (first finalReading : Catalog.Entry → String)
    (warning : warns Catalog.jesus Catalog.pharisee ∧ warns Catalog.jesus Catalog.sadducee)
    (before : ∀ g, warns Catalog.jesus g → first g = "bread")
    (afterward : ∀ g, warns Catalog.jesus g → finalReading g = "teaching") :
    ∀ g ∈ [Catalog.pharisee,Catalog.sadducee], first g ≠ finalReading g := by
  intro g h
  have w : warns Catalog.jesus g := by simp at h <;> grind
  rw [before g w,afterward g w]
  decide

/-! Mat.14.17 Mat.14.20 Mat.14.21 Mat.15.34 Mat.15.37 Mat.15.38 Mat.16.9 Mat.16.10 |  | Can both answers to the basket questions be recovered by matching just the two starting quantities?
The reminder gives the loaves and the men for each feeding and asks for baskets. Matching the two keys against the accounts retrieves twelve and seven respectively. Swapping the numbers of the crowds would find neither row. -/
theorem remember :
    let meals := [((5,5000),12),((7,4000),7)]
  let answer := fun pair => (meals.find? (fun m => m.1 == pair)).map Prod.snd
  [answer (5,5000),answer (7,4000)] = [some 12,some 7] ∧ answer (5,4000) = none ∧ answer (7,5000) = none := by
  decide

/-! Mat.16.13 Mat.16.14 Mat.16.15 Mat.16.16 Mat.16.17 | jesus caesarea-philippi peter john-g2491k john elijah jeremiah | Which identifications at Cesarea Philippi are reports of other people’s opinions?
Jesus asks first about public opinion and then about his disciples’ own answer. John the Baptist, Elias and Jeremias are individually named in the first report. Simon Peter, addressed as Bar-Jona, gives the confession. His father’s key differs from the Baptist’s. The reply attributes the revelation to the heavenly Father. -/
theorem voices (asks : Talmud.Person → Catalog.Entry → Prop)
    (answers father : Talmud.Person → Talmud.Person → Prop)
    (place : asks Catalog.jesus Catalog.«caesarea-philippi»)
    (reply : answers Catalog.peter Catalog.jesus)
    (family : father Catalog.«john-g2491k» Catalog.peter) :
    let proposed := [Catalog.john,Catalog.elijah,Catalog.jeremiah]
  asks Catalog.jesus Catalog.«caesarea-philippi» ∧ answers Catalog.peter Catalog.jesus ∧ father Catalog.«john-g2491k» Catalog.peter ∧
  proposed.Nodup ∧ Catalog.«john-g2491k» ∉ proposed ∧ Catalog.jesus ∉ proposed := by
  exact ⟨place,reply,family,by decide,by decide,by decide⟩

/-! Mat.16.17 Mat.16.18 Mat.16.19 Mat.16.20 | jesus peter | What is the direction of the two assurances accompanying the keys?
Jesus addresses Peter with the saying about the rock and promises the keys. Binding and loosing on earth each receive a corresponding result in heaven. The separate command to the disciples concerns disclosure of his identity. No converse for either assurance is needed to reason from an absent heavenly result. -/
theorem keys (gives : Talmud.Person → Talmud.Person → Prop)
    (bind loose : Talmud.Person → Nat → Prop)
    (bound freed : Nat → Prop)
    (keys : gives Catalog.jesus Catalog.peter)
    (one : ∀ x, bind Catalog.peter x → bound x)
    (two : ∀ x, loose Catalog.peter x → freed x) :
    gives Catalog.jesus Catalog.peter ∧ ∀ x, ¬ bound x ∧ ¬ freed x → ¬ (bind Catalog.peter x ∨ loose Catalog.peter x) := by
  grind

/-! Mat.16.21 Mat.16.22 Mat.16.23 | peter jesus jerusalem | Does Peter’s confession guarantee assent to the next announcement?
Jesus announces the journey to Jerusalem, suffering, death and rising on the third day. Peter objects and is sharply rebuked. Agreement about the title and disagreement over the path can both be attributed to Peter. -/
theorem correction (confesses objects : Talmud.Person → Talmud.Person → Prop)
    (goes : Talmud.Person → Catalog.Entry → Prop)
    (title : confesses Catalog.peter Catalog.jesus)
    (road : goes Catalog.jesus Catalog.jerusalem)
    (rebuke : objects Catalog.peter Catalog.jesus) :
    goes Catalog.jesus Catalog.jerusalem ∧ ¬ ∀ p, confesses p Catalog.jesus → ¬ objects p Catalog.jesus := by
  grind

/-! Mat.16.24 Mat.16.25 Mat.16.26 | jesus | What does the case of gaining the world test in the rule of following?
Jesus calls for denial of self and taking the cross. Finding life through loss for his sake is distinguished from gaining the world at the cost of one’s soul. Taking the hypothetical gain seriously yields a counterexample to a rule that worldly gain by itself preserves life. -/
theorem gain (after : Talmud.Person → Prop)
    (deny cross gain lose : Prop)
    (follow : after Catalog.jesus → deny ∧ cross)
    (cost : gain ∧ lose) : (after Catalog.jesus → cross) ∧ ¬ (gain → ¬ lose) := by
  grind

/-! Mat.16.27 Mat.16.28 |  | Is the last promise made of everyone standing there?
The language changes from recompense to each according to works to some present who will see before death. With two people present the first scope can be universal and the second can have a witness without covering everyone. -/
theorem somePresent : ∃ recompensed sees : Bool → Prop, (∀ p, recompensed p) ∧ (∃ p, sees p) ∧ ¬ ∀ p, sees p := by
  exact ⟨fun _ => True,fun p => p = true,fun _ => trivial,⟨true,rfl⟩,fun h => Bool.noConfusion (h false)⟩

/-! Mat.17.1 Mat.17.2 Mat.17.3 Mat.17.4 | peter james john-g2491h jesus moses elijah | How do the three taken up the mountain compare with the three proposed shelters?
After six days Jesus takes Peter, James and John. Moses and Elias appear in conversation with Jesus. Peter proposes one shelter for each of those three speakers. The two groups of three have no shared person. -/
theorem three :
    let disciples := [Catalog.peter,Catalog.james,Catalog.«john-g2491h»]
  let shelters := [Catalog.jesus,Catalog.moses,Catalog.elijah]
  disciples.length = shelters.length ∧ shelters.length = 3 ∧ (disciples ++ shelters).Nodup := by
  decide

/-! Mat.17.2 |  | What is the comparison for the white garments in the five editions?
The face is compared with the sun. English snow, Latin nix and Italian neve describe the garments in the first three readings. The Russian свет and Greek φως compare the garments with light. The snow tag is anchored in the English reading. -/
theorem snow :
    let terms := [("snow","snow"),("nix","snow"),("neve","snow"),("свет","light"),("φως","light")]
  (terms.map Prod.snd).count "snow" = 3 ∧ (terms.map Prod.snd).count "light" = 2 ∧ (terms.map Prod.fst).Nodup := by
  decide

/-! Mat.17.5 Mat.17.6 Mat.17.7 Mat.17.8 Mat.17.9 | jesus | What is the limit on telling others about the vision?
The disciples hear the voice from the cloud, fall in fear and rise at the touch of Jesus. They see only him. On the descent he orders them to keep the vision until his resurrection. The boundary excludes earlier disclosure but does not specify the first day of telling. -/
theorem silence (touch rises : Talmud.Person → Nat)
    (descend tell : Nat)
    (order : touch Catalog.jesus < descend ∧ descend < rises Catalog.jesus)
    (obey : rises Catalog.jesus ≤ tell) : touch Catalog.jesus < tell ∧ ¬ tell ≤ descend := by
  omega

/-! Mat.17.10 Mat.17.11 Mat.17.12 Mat.17.13 | john elijah | Does arrival suffice for recognition in the question about Elias?
The disciples ask about the expected coming of Elias. Jesus speaks of an arrival that was missed, and they understand the reference to John the Baptist. Represent Elias as the expected role and John as the bearer here. An arrival without recognition rules out the proposed implication. -/
theorem recognition (role : Talmud.Person → Talmud.Person → Prop)
    (came recognized : Talmud.Person → Prop)
    (understand : role Catalog.john Catalog.elijah)
    (missed : came Catalog.john ∧ ¬ recognized Catalog.john) :
    ¬ ∀ p, role p Catalog.elijah → came p → recognized p := by
  grind

/-! Mat.17.14 Mat.17.15 Mat.17.16 Mat.17.17 Mrk.9.16 Mrk.9.17 Mrk.9.20 Mrk.9.21 Luk.9.38 Luk.9.43 | father-after-descent jesus boy-after-descent | Who asks for help at the foot of the mountain, and who is restored?
All three accounts distinguish the father who brings the request from his son. Matthew and Mark include danger from fire and water. Luke explicitly records the boy’s return to his father. These roles connect the descriptions without assigning either person a proper name. -/
theorem child (asks father restores : Talmud.Person → Talmud.Person → Prop)
    (plea : asks Catalog.«father-after-descent» Catalog.jesus)
    (kin : father Catalog.«father-after-descent» Catalog.«boy-after-descent»)
    (returnTo : restores Catalog.«boy-after-descent» Catalog.«father-after-descent») :
    ∃ p b, asks p Catalog.jesus ∧ father p b ∧ restores b p ∧ p ≠ b := by
  exact ⟨_,_,plea,kin,returnTo,by decide⟩

/-! Mat.17.14 Mat.17.15 Mat.17.16 Mat.17.17 | jesus | How does the five-edition numbering locate the plea about fire and water?
The father approaches and describes the child’s falls into fire and water in one English verse. Greek and Russian give the plea its own verse 15. The failure of the disciples, the reply of Jesus and the healing follow with a shift of one. The shift at the end is the same as at the plea. -/
theorem falls (heals : Talmud.Person → Prop)
    (result : heals Catalog.jesus) :
    let summaries := [(14,17),(14,17),(14,17),(15,18),(15,18)]
  heals Catalog.jesus ∧ summaries.all (fun p => p.1 + 3 == p.2) ∧ (summaries.map Prod.fst).count 15 = 2 := by
  exact ⟨result,by decide,by decide⟩

/-! Mat.17.18 Mat.17.19 Mat.17.20 | jesus | What does the private reply require in this kind of case?
The disciples ask Jesus about the failed attempt. The answer speaks of unbelief, the mustard seed and the moving of a mountain, then of prayer and fasting. Read the last clause as a necessary condition for this kind. Failure does not determine which of the two practices was missing. -/
theorem privateQuestion (ask : Talmud.Person → Prop)
    (success prayer fast : Prop)
    (question : ask Catalog.jesus)
    (need : success → prayer ∧ fast) : ask Catalog.jesus ∧ (¬ prayer ∨ ¬ fast → ¬ success) := by
  grind

/-! Mat.16.21 Mat.17.21 Mat.17.22 | jesus galilee | Which prediction is repeated in Galilee despite the disciples’ sorrow?
Again Jesus speaks of being handed over, killed and raised on the third day. The grief clause reports the disciples’ reaction. The ordinal in the prediction is shared with the preceding announcement of the Jerusalem journey. -/
theorem thirdDay (speaks : Talmud.Person → Catalog.Entry → Prop)
    (earlier later : Nat)
    (sorrow : Prop)
    (galilee : speaks Catalog.jesus Catalog.galilee)
    (prediction : earlier = 3 ∧ later = 3)
    (reaction : sorrow) : speaks Catalog.jesus Catalog.galilee ∧ sorrow ∧ earlier = later := by
  grind

/-! Mat.17.23 Mat.17.24 Mat.17.25 Mat.17.26 | didrachma-collectors peter capernaum jesus | Which fish is specified in the instruction to Peter at Capharnaum?
The collectors ask Peter about his master. Jesus discusses children and strangers and tells him to avoid offence. The instruction specifies a hook, the first fish, a stater in its mouth and the two people for whom it is to be given. Model the direction for any nonempty catch without presuming that a subsequent payment is narrated. -/
theorem firstFish (asks : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (question : asks Catalog.«didrachma-collectors» Catalog.peter Catalog.capernaum)
    (fish : Nat)
    (others : List Nat)
    (coin : Nat → Option String)
    (promise : coin fish = some "stater") :
    let haul := fish :: others
  let payFor := [Catalog.jesus,Catalog.peter]
  asks Catalog.«didrachma-collectors» Catalog.peter Catalog.capernaum ∧ haul.head?.bind coin = some "stater" ∧ payFor.length = 2 ∧ payFor.Nodup := by
  exact ⟨question,promise,rfl,by decide⟩

end Bible.MatthewRock
