import Bible.Catalog

namespace Bible.JohnPavement

/-! Jhn.19.1 Jhn.19.2 Jhn.19.3 Jhn.19.4 Jhn.19.5 Jhn.19.6 Jhn.19.7 | pilate jesus judah | What is the disagreement after Jesus is brought out wearing the crown?
Pilate has Jesus scourged. The soldiers mock the title king of the Jews. Pilate twice denies finding a cause, while the Jews appeal to their law and the claim of divine sonship. An assertion of liability under one judgment can stand alongside a contrary assessment by another speaker. The assessments cannot be treated as the same verdict. -/
theorem cause (scourges findsCause : Talmud.Person → Talmud.Person → Prop)
    (action : scourges Catalog.pilate Catalog.jesus)
    (first : ¬ findsCause Catalog.pilate Catalog.jesus)
    (second : findsCause Catalog.judah Catalog.jesus) :
    scourges Catalog.pilate Catalog.jesus ∧ findsCause Catalog.pilate ≠ findsCause Catalog.judah := by
  exact ⟨action,fun h => first (h.symm ▸ second)⟩

/-! Jhn.19.7 Jhn.19.8 Jhn.19.9 Jhn.19.10 Jhn.19.11 | pilate jesus | Does the answer about authority deny that Pilate has power to act?
Pilate fears, asks about origin and then claims power to release or crucify. Jesus makes that authority dependent on a grant from above and speaks of greater sin on the part of the one handing him over. The conditional allows the inference from exercised authority to its source. It does not require the absence of authority. -/
theorem power (power : Talmud.Person → Talmud.Person → Prop)
    (given : Talmud.Person → Prop)
    (reply : ¬ given Catalog.pilate → ¬ power Catalog.pilate Catalog.jesus) :
    power Catalog.pilate Catalog.jesus → given Catalog.pilate := by
  grind

/-! Jhn.19.12 Jhn.19.13 Jhn.19.14 Jhn.19.15 Jhn.19.16 | judah pilate jesus tiberius gabbatha | How is the appeal to Caesar used against the attempt to release Jesus?
The Jews put loyalty to Caesar in opposition to release. The directory identifies the imperial title with Tiberius in this setting. At the pavement Pilate presents a king and the priests answer with Caesar. Under their proposed test, retaining the designation of friend would exclude release. The test is attributed to its speakers. -/
theorem caesar (warns : Talmud.Person → Talmud.Person → Prop)
    (releases friend : Talmud.Person → Talmud.Person → Prop)
    (seat : Talmud.Person → Catalog.Entry)
    (crowd : warns Catalog.judah Catalog.pilate)
    (challenge : releases Catalog.pilate Catalog.jesus → ¬ friend Catalog.pilate Catalog.tiberius)
    (place : seat Catalog.pilate = Catalog.gabbatha) :
    warns Catalog.judah Catalog.pilate ∧ seat Catalog.pilate = Catalog.gabbatha ∧ (friend Catalog.pilate Catalog.tiberius → ¬ releases Catalog.pilate Catalog.jesus) := by
  grind

/-! Jhn.19.13 Jhn.19.16 Jhn.19.17 Jhn.19.18 | pilate gabbatha jesus golgotha | Which two place names belong to the judgment seat and which to the crucifixion?
Lithostrotos and Gabbatha name the place of judgment. The place of Calvary is called Golgotha. Jesus carries the cross to the latter and is placed between two others. Two pairs of names therefore refer to two distinct locations in the itinerary. -/
theorem locations (judgment diesAt : Talmud.Person → Catalog.Entry)
    (pavement calvary : Catalog.Entry)
    (first : judgment Catalog.pilate = pavement ∧ pavement = Catalog.gabbatha)
    (second : diesAt Catalog.jesus = calvary ∧ calvary = Catalog.golgotha) :
    judgment Catalog.pilate ≠ diesAt Catalog.jesus := by
  rw [first.1,first.2,second.1,second.2]
  decide

/-! Jhn.19.19 Jhn.19.20 Jhn.19.21 Jhn.19.22 | pilate jesus nazareth judah | What revision of the title do the priests request?
Pilate has Jesus of Nazareth designated king of the Jews. The inscription is read in three languages. The priests want the title recast as a claim made by Jesus. Pilate declines. Translating a title into three languages does not itself add the requested qualification about who made the claim. -/
theorem inscription (writes : Talmud.Person → Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (languages : Talmud.Person → Nat)
    (asked revised : Prop)
    (title : writes Catalog.pilate Catalog.jesus Catalog.nazareth Catalog.judah)
    (count : languages Catalog.jesus = 3)
    (exchange : asked ∧ ¬ revised) :
    writes Catalog.pilate Catalog.jesus Catalog.nazareth Catalog.judah ∧ languages Catalog.jesus > 1 ∧ ¬ (asked → revised) := by
  exact ⟨title,by omega,by grind⟩

/-! Jhn.19.23 Jhn.19.24 Psa.21.19 | jesus | Why are there four shares and also a lot?
The garments are divided into four parts, one per soldier. The seamless coat is kept whole and assigned by lot. The two actions match the paired expressions in the psalm. If one soldier receives that coat the other three can have shares without receiving it. The count concerns recipients, without valuing the shares. -/
theorem coat (shares : Talmud.Person → Nat)
    (withCoat withoutCoat : Nat)
    (distribution : shares Catalog.jesus = 4)
    (whole : withCoat = 1)
    (partition : withCoat + withoutCoat = shares Catalog.jesus) :
    withoutCoat = 3 ∧ withCoat < shares Catalog.jesus := by
  omega

/-! Jhn.19.25 Jhn.19.26 Jhn.19.27 Luk.24.18 | mary jesus mary-g3137k clopas mary-magdalene beloved-disciple cleopas | Who is entrusted to the disciple and how is Mary of Cleophas indexed?
John mentions the mother of Jesus, Mary of Cleophas and Mary Magdalen. The direction to the disciple whom Jesus loved concerns his mother. Mary of Cleophas has a separate key, and so does the speaker on the road to Emmaus in Luke. The syntax concerning the mother’s sister need not be resolved to distinguish these entries. -/
theorem marys (mother related receives presentWith : Talmud.Person → Talmud.Person → Prop)
    (relation : mother Catalog.mary Catalog.jesus ∧ related Catalog.«mary-g3137k» Catalog.clopas)
    (scene : presentWith Catalog.«mary-magdalene» Catalog.jesus)
    (home : receives Catalog.«beloved-disciple» Catalog.mary) :
    ∃ m, mother m Catalog.jesus ∧ receives Catalog.«beloved-disciple» m ∧ related Catalog.«mary-g3137k» Catalog.clopas ∧ presentWith Catalog.«mary-magdalene» Catalog.jesus ∧ m ≠ Catalog.«mary-g3137k» ∧ m ≠ Catalog.«mary-magdalene» ∧ Catalog.clopas ≠ Catalog.cleopas := by
  exact ⟨_,relation.1,home,relation.2,scene,by decide,by decide,by decide⟩

/-! Jhn.19.28 Jhn.19.29 Jhn.19.30 Jhn.19.31 Jhn.19.32 Jhn.19.33 Jhn.19.34 Jhn.19.35 | jesus judah pilate | How does the order distinguish the drink from the water reported by the witness?
Jesus says he thirsts and receives vinegar from a sponge. His death comes before the request to Pilate and the examination by the soldiers. The water reported with blood follows the opening of the side. It cannot on this sequence be the earlier drink offered from the vessel. -/
theorem liquids (drink dies opened : Talmud.Person → Nat)
    (request : Talmud.Person → Talmud.Person → Nat)
    (water : Nat)
    (sponge : drink Catalog.jesus < dies Catalog.jesus)
    (petition : dies Catalog.jesus < request Catalog.judah Catalog.pilate)
    (act : request Catalog.judah Catalog.pilate < opened Catalog.jesus)
    (report : opened Catalog.jesus ≤ water) :
    drink Catalog.jesus < water ∧ dies Catalog.jesus < water ∧ drink Catalog.jesus ≠ water := by
  omega

/-! Jhn.19.31 Jhn.19.32 Jhn.19.33 Jhn.19.34 Jhn.19.35 Jhn.19.36 Jhn.19.37 Exo.12.46 Num.9.12 Zec.12.10 | judah pilate jesus | What two different observations support the two closing citations?
The request concerns breaking legs and taking the bodies down. The soldiers break the legs of the two others but find Jesus already dead. His legs are left unbroken and his side is pierced. The witness reports blood and water. The two citations concern an omitted act and a performed act. Piercing alone cannot be substituted for a broken bone. -/
theorem twoTexts (asks : Talmud.Person → Talmud.Person → Prop)
    (broken pierced : Talmud.Person → Prop)
    (request : asks Catalog.judah Catalog.pilate)
    (first : ¬ broken Catalog.jesus)
    (second : pierced Catalog.jesus) :
    asks Catalog.judah Catalog.pilate ∧ ¬ ∀ p, pierced p → broken p := by
  grind

/-! Jhn.19.38 Jhn.19.39 Jhn.19.40 Jhn.3.1 Jhn.3.2 | joseph-g2501i arimathea judah pilate jesus nicodemus | How do Joseph and Nicodemus contribute separately to the burial?
Joseph of Arimathea, a disciple in secret for fear of the Jews, obtains permission from Pilate for the body of Jesus. Nicodemus is identified by his earlier night visit and brings the mixture of myrrh and aloes. The body is wrapped according to custom. The two contributions come from distinct people. -/
theorem burial (town : Talmud.Person → Catalog.Entry)
    (fears nightVisit brings : Talmud.Person → Talmud.Person → Prop)
    (permits : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (first : town Catalog.«joseph-g2501i» = Catalog.arimathea ∧ fears Catalog.«joseph-g2501i» Catalog.judah)
    (leaveGiven : permits Catalog.pilate Catalog.«joseph-g2501i» Catalog.jesus)
    (second : nightVisit Catalog.nicodemus Catalog.jesus ∧ brings Catalog.nicodemus Catalog.jesus) :
    ∃ a b, town a = Catalog.arimathea ∧ fears a Catalog.judah ∧ permits Catalog.pilate a Catalog.jesus ∧ nightVisit b Catalog.jesus ∧ brings b Catalog.jesus ∧ a ≠ b := by
  exact ⟨_,_,first.1,first.2,leaveGiven,second.1,second.2,by decide⟩

/-! Jhn.19.40 Jhn.19.41 Jhn.19.42 | judah jesus | What makes the garden tomb suitable under the time constraint?
The garden is at the place of crucifixion. The tomb is new and has never held anyone. The narrator links the choice to nearness on the Jewish day of preparation. Treating previous use and proximity as separate questions identifies one tomb satisfying both conditions. No estimate of distance is needed. -/
theorem garden (preparation : Talmud.Person → Prop)
    (laid : Talmud.Person → Nat)
    (near usedBefore : Nat → Prop)
    (day : preparation Catalog.judah)
    (site : near (laid Catalog.jesus) ∧ ¬ usedBefore (laid Catalog.jesus)) :
    preparation Catalog.judah ∧ ¬ ∀ t, near t → usedBefore t := by
  exact ⟨day,fun h => site.2 (h _ site.1)⟩

end Bible.JohnPavement
