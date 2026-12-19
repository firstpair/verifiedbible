import Bible.Catalog

namespace Bible.JohnAbode

/-! Jhn.14.1 Jhn.14.2 Jhn.14.3 Jhn.14.4 |  | What follows from the proposed departure to prepare a place?
The opening assurance speaks of many dwellings. The conditional joins going and preparing a place to returning and receiving the disciples so that they may be with him. Excluding either promised consequence defeats the joint antecedent. The number of dwellings supplies no timetable. -/
theorem preparation (goes prepares returns receives : Prop)
    (promise : goes ∧ prepares → returns ∧ receives) :
    ¬ returns ∨ ¬ receives → ¬ goes ∨ ¬ prepares := by
  grind

/-! Jhn.14.4 Jhn.14.5 Jhn.14.6 Jhn.14.7 | thomas jesus | What answer does Thomas receive to a question about knowing the way?
Thomas asks how they can know the way without knowing where Jesus is going. Jesus identifies himself as the way and states a necessary condition for coming to the Father. The condition rules out an arrival that bypasses him. It does not claim that naming a route suffices for arrival. -/
theorem way (asks : Talmud.Person → Talmud.Person → Prop)
    (byWay : Nat → Talmud.Person → Prop)
    (arrives : Nat → Prop)
    (question : asks Catalog.thomas Catalog.jesus)
    (answer : ∀ d, arrives d → byWay d Catalog.jesus) :
    asks Catalog.thomas Catalog.jesus ∧ ¬ ∃ d, arrives d ∧ ¬ byWay d Catalog.jesus := by
  grind

/-! Jhn.14.8 Jhn.14.9 Jhn.14.10 Jhn.14.11 Jhn.14.12 | philip-g5376g jesus | Why does the answer to Philip appeal to what he has already seen?
Philip asks to be shown the Father. Jesus asks about the time spent together and connects seeing him with seeing the Father. He also appeals to works. Under the stated connection, granting the first sight while denying the second would contradict the reply. -/
theorem sight (asks sees : Talmud.Person → Talmud.Person → Prop)
    (seesFather : Talmud.Person → Prop)
    (request : asks Catalog.«philip-g5376g» Catalog.jesus)
    (word : ∀ d, sees d Catalog.jesus → seesFather d) :
    asks Catalog.«philip-g5376g» Catalog.jesus ∧ ¬ (sees Catalog.«philip-g5376g» Catalog.jesus ∧ ¬ seesFather Catalog.«philip-g5376g») := by
  grind

/-! Jhn.14.12 Jhn.14.13 Jhn.14.14 Jhn.14.15 |  | Which qualification belongs to both formulations of the promise about asking?
The saying about works is followed by two formulations about asking in the speaker’s name. The second uses a direct request to him. Restriction to such requests follows by narrowing a rule for all requests in that name. The command about love and keeping the commandments follows separately. -/
theorem requests (inName addressed fulfilled : Nat → Prop)
    (first : ∀ r, inName r → fulfilled r) : ∀ r, addressed r ∧ inName r → fulfilled r := by
  exact fun r h => first r h.2

/-! Jhn.14.16 Jhn.14.17 Jhn.14.18 Jhn.14.19 Jhn.14.20 Jhn.14.25 Jhn.14.26 | paraclete-john | How does the explanation of the Paraclete connect teaching with remembrance?
The promise introduces another Paraclete, the Spirit of truth, who stays with the disciples. Jesus speaks of coming to them and of their future knowledge. The later identification as Holy Ghost adds teaching and bringing his words to mind. The title and the two descriptions are indexed together here without making three messengers. -/
theorem titles (spiritOfTruth holyGhost : Catalog.Entry)
    (stays teaches reminds : Catalog.Entry → Prop)
    (first : spiritOfTruth = Catalog.«paraclete-john» ∧ stays spiritOfTruth)
    (second : holyGhost = Catalog.«paraclete-john» ∧ teaches holyGhost ∧ reminds holyGhost) :
    spiritOfTruth = holyGhost ∧ ∃ p, stays p ∧ teaches p ∧ reminds p := by
  have h := first.1.trans second.1.symm
  exact ⟨h,_,h ▸ first.2,second.2⟩

/-! Jhn.14.21 Jhn.14.22 Jhn.14.23 Jhn.14.24 | judas-g2455g jesus judas | Why do two entries for Judas appear beside a single question?
The narrator excludes Iscariot while identifying the Judas who asks about manifestation to the disciples. Jesus responds in terms of loving and keeping his word and the promise of a dwelling. Only the other Judas is assigned the question. The negative mention remains searchable. -/
theorem judas (asks answers : Talmud.Person → Talmud.Person → Prop)
    (love keeps abode : Prop)
    (request : asks Catalog.«judas-g2455g» Catalog.jesus)
    (exclusion : ¬ asks Catalog.judas Catalog.jesus)
    (word : answers Catalog.jesus Catalog.«judas-g2455g» ∧ (love → keeps ∧ abode)) :
    ∃ d, asks d Catalog.jesus ∧ answers Catalog.jesus d ∧ d ≠ Catalog.judas ∧ (¬ abode → ¬ love) := by
  exact ⟨_,request,word.1,fun h => exclusion (h ▸ request),by grind⟩

/-! Jhn.14.25 Jhn.14.26 Jhn.14.27 Jhn.14.28 Jhn.14.29 |  | How does the time of telling relate to the stated purpose of the prediction?
The assurance of peace is followed by a reminder of the promised departure and return. Jesus tells the disciples in advance so that when the event occurs they may believe. A report given only after that event cannot serve as the prior announcement described here. -/
theorem advance (told event report : Nat)
    (prediction : told < event)
    (afterEvent : event ≤ report) : told < report ∧ report ≠ told := by
  omega

/-! Jhn.14.30 Jhn.14.31 |  | What is the closing action intended to make known?
The speaker says the coming prince has nothing in him and refers his own action to the Father’s command so that the world may know his love. In this case carrying out a command can be affirmed alongside denial of a claim by the prince. The dismissal follows. -/
theorem obedience (princeHasClaim obeys loves : Prop)
    (denial : ¬ princeHasClaim)
    (word : obeys ∧ loves) : loves ∧ ¬ (obeys → princeHasClaim) := by
  grind

end Bible.JohnAbode
