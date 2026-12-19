import Bible.Catalog
import Bible.Patmos

namespace Bible.ApocalypseOpening

/-! Rev.1.1 Rev.1.2 | jesus john-patmos | Who receives the revelation and who testifies to what he saw?
Jesus receives what God gives. The message reaches John by an angel. For any matter made known in this way and seen by the servant, the rule about his testimony supplies a witness. No premise that the servant saw everything given to Jesus is needed. -/
theorem testimony (given seen attests : Talmud.Person → Nat → Prop)
    (delivered : Nat → Prop)
    (viaAngel : ∀ x, delivered x → given Catalog.jesus x ∧ seen Catalog.«john-patmos» x)
    (reports : ∀ x, seen Catalog.«john-patmos» x → attests Catalog.«john-patmos» x) :
    ∀ x, delivered x → given Catalog.jesus x ∧ attests Catalog.«john-patmos» x := by
  exact fun x h => ⟨(viaAngel x h).1, reports x (viaAngel x h).2⟩

/-! Rev.1.3 |  | Does the line about blessing let the hearer dispense with keeping the words?
In the English sentence reading, hearing and keeping appear together. Once reading and hearing are given, the stated condition reduces to keeping. This test concerns the combination in this line and gives no converse about every blessing. -/
theorem keeping (reads hears keeps : Prop)
    (r : reads)
    (h : hears) : reads ∧ hears ∧ keeps ↔ keeps := by
  grind

/-! Rev.1.4 Rev.1.9 Rev.1.10 Rev.1.11 Rev.2.1 Rev.2.8 Rev.2.12 Rev.2.18 Rev.3.1 Rev.3.7 Rev.3.14 | john-patmos patmos asia ephesus smyrna pergamum thyatira sardis philadelphia laodicea | How does the island of the writer differ from the region and the seven destinations?
The address names Asia, the account gives Patmos as John's location and the instructions name seven cities in order. The list used in the letters begins with Ephesus and ends at Laodicea. Removing the island and the region leaves that list unchanged. -/
theorem dispatch (writes : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (address : writes Catalog.«john-patmos» Catalog.patmos Catalog.asia) :
    writes Catalog.«john-patmos» Catalog.patmos Catalog.asia ∧ Patmos.churches = [Catalog.ephesus,Catalog.smyrna,Catalog.pergamum,Catalog.thyatira,Catalog.sardis,Catalog.philadelphia,Catalog.laodicea] ∧ (Patmos.churches.erase Catalog.patmos).erase Catalog.asia = Patmos.churches ∧ Patmos.churches.length = 7 := by
  exact ⟨address,by decide⟩

/-! Rev.1.4 Rev.1.5 Rev.1.6 | jesus | Which predicates attach to Jesus in the greeting and the following praise?
The passage goes from Jesus as witness and firstborn to the one who loved and washed the speakers and made them a kingdom and priests. Group the actions by their subject. That subject is a witness with all three actions, without assuming that the seven spirits perform them. -/
theorem greeting (witness loves washes appoints : Talmud.Person → Prop)
    (faithful : witness Catalog.jesus)
    (praise : loves Catalog.jesus ∧ washes Catalog.jesus ∧ appoints Catalog.jesus) :
    ∃ p, witness p ∧ loves p ∧ washes p ∧ appoints p := by
  exact ⟨Catalog.jesus,faithful,praise⟩

/-! Rev.1.7 |  | Are those who pierced him excepted from the statement about every eye?
The further clause names a part of the audience. Anyone in it is already included in the universal statement about seeing the one who comes with the clouds. The converse about who pierced him does not follow from seeing. -/
theorem clouds (eye pierced sees : Nat → Prop)
    (human : ∀ x, pierced x → eye x)
    (allEyes : ∀ x, eye x → sees x) : ∀ x, pierced x → sees x := by
  exact fun x h => allEyes x (human x h)

/-! Rev.1.8 Rev.1.17 Rev.21.6 Rev.22.13 | alpha omega | How do the first and last titles connect to the two letters?
The paired titles Alpha and Omega have the order beginning and end. The last chapter also says first and last. If the two descriptions and the two letters designate one speaker, the first and last descriptions have the same bearer even though the letter keys are different. -/
theorem ends (bearer : Catalog.Entry → Nat)
    (first last : Nat)
    (a : first = bearer Catalog.alpha)
    (b : last = bearer Catalog.omega)
    (one : bearer Catalog.alpha = bearer Catalog.omega) :
    first = last ∧ Catalog.alpha ≠ Catalog.omega := by
  exact ⟨a.trans (one.trans b.symm),by decide⟩

/-! Rev.1.9 Rev.1.10 | john-patmos patmos jesus | What does the testimony on Patmos establish about the witness and the island?
John calls himself a companion in tribulation and says why he is on Patmos. This gives a particular place where a companion testifies to Jesus. It gives no itinerary for reaching the island. -/
theorem island (onIsland : Talmud.Person → Catalog.Entry → Prop)
    (testifies : Talmud.Person → Talmud.Person → Prop)
    (companion : Talmud.Person → Prop)
    (location : onIsland Catalog.«john-patmos» Catalog.patmos)
    (reason : testifies Catalog.«john-patmos» Catalog.jesus)
    (shares : companion Catalog.«john-patmos») :
    ∃ p, companion p ∧ onIsland p Catalog.patmos ∧ testifies p Catalog.jesus := by
  exact ⟨Catalog.«john-patmos»,shares,location,reason⟩

/-! Rev.1.12 Rev.1.13 Rev.1.14 Rev.1.15 Rev.1.16 Rev.1.20 |  | Are the seven lamps and the seven stars a single set of seven objects?
The explanation assigns the stars to angels and the lamps to churches. Give the two kinds different tags and each member a position. There are fourteen distinct tagged positions, even though both kinds have the same seven indices. -/
theorem signs :
    let positions := List.range 7
  let lamps := positions.map (fun i => (false,i))
  let stars := positions.map (fun i => (true,i))
  (lamps ++ stars).Nodup ∧ (lamps ++ stars).length = 14 ∧ lamps.map Prod.snd = stars.map Prod.snd := by
  decide

/-! Rev.1.13 Rev.1.14 Rev.1.15 Rev.1.16 |  | Which appearances in this description are compared to fire, snow and waters?
The eyes have a fiery appearance. Hair is compared to snow and the voice to many waters. Reading the comparisons as descriptions of parts and of a sound preserves the distinction even though the same figure has all three. -/
theorem likeness :
    let images := [("hair","snow"),("eyes","fire"),("feet","brass"),("voice","waters"),("face","sun")]
  (images.filter (fun x => x.2 == "waters")).map Prod.fst = ["voice"] ∧ (images.map Prod.fst).Nodup ∧ images[1]? = some ("eyes","fire") := by
  decide

/-! Rev.1.17 Rev.1.18 |  | Does the statement that the speaker was dead conflict with the claim of enduring life?
John falls as if dead. The speaker, by contrast, speaks of having died and of being alive now and thereafter. If death at a time excludes life at that time, the death he reports must precede the period of enduring life. -/
theorem living (living dead : Nat → Prop)
    (thenTime now : Nat)
    (past : dead thenTime)
    (forever : ∀ t, now ≤ t → living t)
    (exclusive : ∀ t, dead t → ¬ living t) : thenTime < now := by
  by_cases h : now ≤ thenTime
  · exact False.elim (exclusive thenTime past (forever thenTime h))
  · omega

/-! Rev.1.19 Rev.1.20 |  | What happens when one of the things already seen also has a present explanation?
The writing instruction includes what has been seen, what is, and what is to follow. A symbol can meet two conditions at once. For a subject already seen, adding the condition that its explanation holds now cannot remove it from the scope of the instruction. -/
theorem writing (seen present future : Nat → Prop)
    (symbols : Nat)
    (vision : seen symbols)
    (explained : present symbols) :
    (seen symbols ∨ present symbols ∨ future symbols) ∧ ¬ (seen symbols → ¬ present symbols) := by
  grind

end Bible.ApocalypseOpening
