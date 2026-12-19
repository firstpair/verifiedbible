import Bible.Catalog

namespace Bible.MarkBurial

/-! Mrk.15.1 Mrk.15.2 Mrk.15.3 Mrk.15.4 Mrk.15.5 | pilate jesus judah | Does Jesus’ silence extend to every question from Pilate?
The morning consultation results in delivery to Pilate. The question about kingship of the Jews receives a reply. The later question about the accusations receives none. Pilate’s surprise concerns the latter silence. A single response disproves the claim that there was no answer at all. -/
theorem silence (askedKing : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (answers : Talmud.Person → Talmud.Person → Nat → Prop)
    (first later : Nat)
    (title : askedKing Catalog.pilate Catalog.jesus Catalog.judah)
    (reply : answers Catalog.jesus Catalog.pilate first)
    (quiet : ¬ answers Catalog.jesus Catalog.pilate later) :
    askedKing Catalog.pilate Catalog.jesus Catalog.judah ∧ first ≠ later ∧ ¬ (∀ i, ¬ answers Catalog.jesus Catalog.pilate i) := by
  grind

/-! Mrk.15.6 Mrk.15.7 Mrk.15.8 Mrk.15.9 Mrk.15.10 Mrk.15.11 | pilate jesus judah barabbas | Does the customary release of one prisoner settle which prisoner is chosen?
Barabbas is held with participants in a revolt. Pilate proposes releasing the king of the Jews. The chief priests persuade the crowd to ask for Barabbas. A release of one man could satisfy the custom in either case, yet the two selections cannot both be carried out under that limit. -/
theorem custom (proposes : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (requests freed : Talmud.Person → Prop)
    (offer : proposes Catalog.pilate Catalog.jesus Catalog.judah)
    (choice : requests Catalog.barabbas)
    (one : ∀ a b, freed a → freed b → a = b) :
    proposes Catalog.pilate Catalog.jesus Catalog.judah ∧ requests Catalog.barabbas ∧ ¬ (freed Catalog.jesus ∧ freed Catalog.barabbas) := by
  exact ⟨offer,choice,fun h => (by decide : Catalog.jesus ≠ Catalog.barabbas) (one _ _ h.1 h.2)⟩

/-! Mrk.15.12 Mrk.15.13 Mrk.15.14 Mrk.15.15 | pilate judah barabbas jesus | Which two actions does Pilate take in response to the crowd?
Pilate asks what to do with the one called king of the Jews and then asks what wrong he has done. The demand is repeated more loudly. Barabbas is released while Jesus is scourged and delivered for crucifixion. The repetition supplies no new answer to the question about wrongdoing. -/
theorem decision (asks : Talmud.Person → Talmud.Person → Prop)
    (releases handsOver : Talmud.Person → Talmud.Person → Prop)
    (question : asks Catalog.pilate Catalog.judah)
    (first : releases Catalog.pilate Catalog.barabbas)
    (next : handsOver Catalog.pilate Catalog.jesus) :
    ∃ p a b, asks p Catalog.judah ∧ releases p a ∧ handsOver p b ∧ a ≠ b := by
  exact ⟨_,_,_,question,first,next,by decide⟩

/-! Mrk.15.16 Mrk.15.17 Mrk.15.18 Mrk.15.19 Mrk.15.20 Mrk.15.26 | judah | What passes from the mock salute to the inscription after the purple is removed?
The band uses a crown and purple while saluting Jesus as king of the Jews. They remove the purple and restore his garments before leading him out. The title is still on the inscription. The title can persist in the record through a change of clothing. -/
theorem purple (title : Nat → Talmud.Person)
    (purple : Nat → Prop)
    (salute inscription : Nat)
    (mock : title salute = Catalog.judah ∧ purple salute)
    (written : title inscription = Catalog.judah ∧ ¬ purple inscription) :
    title salute = title inscription ∧ salute ≠ inscription := by
  grind

/-! Mrk.15.21 Mrk.15.22 | simon-g4613j cyrene alexander-g0223g rufus golgotha | Which Simon is made to carry the cross on the way to Golgotha?
The passer-by comes from the country, is identified with Cyrene and is called father of Alexander and Rufus. The destination has both the name Golgotha and the explanatory form Calvary. Neither name designates the man’s place of origin. -/
theorem passer (fromPlace : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person → Prop)
    (site : String → Catalog.Entry)
    (road : fromPlace Catalog.«simon-g4613j» = Catalog.cyrene)
    (sons : father Catalog.«simon-g4613j» Catalog.«alexander-g0223g» ∧ father Catalog.«simon-g4613j» Catalog.rufus)
    (gloss : site "Golgotha" = Catalog.golgotha ∧ site "Calvary" = Catalog.golgotha) :
    ∃ p, father p Catalog.«alexander-g0223g» ∧ father p Catalog.rufus ∧ site "Golgotha" = site "Calvary" ∧ fromPlace p ≠ site "Calvary" := by
  exact ⟨_,sons.1,sons.2,gloss.1.trans gloss.2.symm,by rw [road,gloss.2] <;> decide⟩

/-! Mrk.15.23 Mrk.15.24 Mrk.15.25 Mrk.15.26 Mrk.15.27 Mrk.15.28 Isa.53.12 |  | How is the saying about being numbered with wrongdoers illustrated?
The wine is offered and refused, lots are cast for the garments and the crucifixion is dated to the third hour. The inscription is followed by a count of two others, one on each side. The resulting group of three describes placement without assigning the charge against one man to all three. -/
theorem between (offered accepted : Prop)
    (left right middle hour : Nat)
    (wine : offered ∧ ¬ accepted)
    (time : hour = 3)
    (company : left = 1 ∧ right = 1 ∧ middle = 1) :
    offered ∧ ¬ accepted ∧ hour = 3 ∧ left + middle + right = 3 := by
  exact ⟨wine.1,wine.2,time,by omega⟩

/-! Mrk.15.29 Mrk.15.30 Mrk.15.31 Mrk.15.32 | jesus israel | Does the challenge to come down follow from the claim that others were saved?
Passers-by invoke the temple. The priests and scribes distinguish saving others from saving oneself. The challenge to Jesus as king of Israel couples coming down with belief. Even if that conditional is granted, a statement about saving others says nothing about whether the challengers actually believe. -/
theorem challenge (calledKing : Talmud.Person → Talmud.Person → Prop)
    (savedOthers descends believe : Prop)
    (title : calledKing Catalog.jesus Catalog.israel)
    (admission : savedOthers)
    (challenge : descends → believe) :
    calledKing Catalog.jesus Catalog.israel ∧ savedOthers ∧ (¬ believe → ¬ descends) := by
  grind

/-! Mrk.15.25 Mrk.15.33 Mrk.15.34 | jesus | How does the interval of darkness divide the time specified by Mark?
The third hour marks the crucifixion. Darkness begins at the sixth and lasts until the ninth, when Jesus cries out. In hour numbers the two intervals have equal length. No conversion to a modern clock is needed. -/
theorem hours (fixed cries : Talmud.Person → Nat)
    (dark : Nat)
    (hours : fixed Catalog.jesus = 3 ∧ dark = 6 ∧ cries Catalog.jesus = 9) :
    dark - fixed Catalog.jesus = cries Catalog.jesus - dark ∧ cries Catalog.jesus - fixed Catalog.jesus = 6 := by
  omega

/-! Mrk.15.34 Mrk.15.35 Mrk.15.36 Mrk.15.37 Psa.21.2 | jesus elijah | How does the interpretation of Eloi differ from what some bystanders hear?
The narrator gives the sense of Jesus’ cry as the question to God in the Psalm. Some bystanders hear a summons to Elias and one waits to see if Elias comes. Reporting that hearing does not make it the narrator’s interpretation. The offered sponge falls between the cry and the death. -/
theorem hearing (says : Talmud.Person → String)
    (heardAsCalling : Talmud.Person → Talmud.Person → Prop)
    (word : says Catalog.jesus = "Eloi")
    (bystanders : heardAsCalling Catalog.jesus Catalog.elijah) :
    heardAsCalling Catalog.jesus Catalog.elijah ∧ says Catalog.jesus ≠ "Elias" ∧ "My God" ≠ "Elias" := by
  exact ⟨bystanders,by rw [word] <;> decide,by decide⟩

/-! Mrk.15.37 Mrk.15.38 Mrk.15.39 Mrk.15.44 Mrk.15.45 | centurion-cross jesus pilate joseph-g2501i | What qualifies the centurion to answer Pilate’s later inquiry?
The account places the rending of the veil after the death of Jesus and identifies the officer standing opposite as an observer. Pilate subsequently asks the centurion about the death. The earlier testimony concerns the identity of Jesus, the later report the fact of death before the release of the body. -/
theorem officer (sees asks grants : Talmud.Person → Talmud.Person → Nat)
    (early : sees Catalog.«centurion-cross» Catalog.jesus < asks Catalog.pilate Catalog.«centurion-cross»)
    (late : asks Catalog.pilate Catalog.«centurion-cross» < grants Catalog.pilate Catalog.«joseph-g2501i») :
    ∃ witness, sees witness Catalog.jesus + 2 ≤ grants Catalog.pilate Catalog.«joseph-g2501i» ∧ asks Catalog.pilate witness < grants Catalog.pilate Catalog.«joseph-g2501i» := by
  exact ⟨Catalog.«centurion-cross»,by omega,late⟩

/-! Mrk.15.40 Mrk.15.41 Mrk.15.47 Mrk.16.1 | galilee jerusalem mary-g3137k james-g2385h joses mary-magdalene salome | Which two women are named at the watching, the burial and the purchase of spices?
The women had followed from Galilee to Jerusalem. The first list names Mary Magdalen, Mary the mother of James and Joseph, and Salome. At the burial the second Mary is identified through Joseph. At the purchase she is identified through James. The two descriptions are joined by the first list. -/
theorem women (mother : Talmud.Person → Talmud.Person → Prop)
    (followed : Catalog.Entry → Catalog.Entry → Prop)
    (road : followed Catalog.galilee Catalog.jerusalem)
    (sons : mother Catalog.«mary-g3137k» Catalog.«james-g2385h» ∧ mother Catalog.«mary-g3137k» Catalog.joses) :
    let watch := [Catalog.«mary-magdalene»,Catalog.«mary-g3137k»,Catalog.salome]
  let burial := [Catalog.«mary-magdalene»,Catalog.«mary-g3137k»]
  let spices := [Catalog.«mary-magdalene»,Catalog.«mary-g3137k»,Catalog.salome]
  followed Catalog.galilee Catalog.jerusalem ∧ watch.filter (fun p => burial.contains p && spices.contains p) = burial ∧
  burial.length = 2 ∧ ∃ p ∈ burial, mother p Catalog.«james-g2385h» ∧ mother p Catalog.joses := by
  exact ⟨road,by decide,rfl,Catalog.«mary-g3137k»,by simp,sons⟩

/-! Mrk.15.42 Mrk.15.43 Mrk.15.44 Mrk.15.45 Mrk.15.46 Mrk.15.47 | joseph-g2501i arimathea pilate jesus mary-magdalene mary-g3137k joses | Whose request precedes the burial, and which Joseph is named by the witnesses’ description?
Joseph of Arimathea asks Pilate for the body of Jesus, obtains linen, wraps the body and closes the tomb. Mary Magdalen and Mary the mother of Joseph observe the place. The Joseph in the latter description has a different key from the counsellor. -/
theorem linen (city : Talmud.Person → Catalog.Entry)
    (requests : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (buries observes : Talmud.Person → Nat)
    (origin : city Catalog.«joseph-g2501i» = Catalog.arimathea)
    (petition : requests Catalog.«joseph-g2501i» Catalog.pilate Catalog.jesus)
    (watch : observes Catalog.«mary-magdalene» = buries Catalog.«joseph-g2501i» ∧ observes Catalog.«mary-g3137k» = buries Catalog.«joseph-g2501i») :
    ∃ p, city p = Catalog.arimathea ∧ requests p Catalog.pilate Catalog.jesus ∧ p ≠ Catalog.joses ∧ observes Catalog.«mary-magdalene» = observes Catalog.«mary-g3137k» := by
  exact ⟨_,origin,petition,by decide,watch.1.trans watch.2.symm⟩

/-! Mrk.16.1 Mrk.16.2 Mrk.16.3 Mrk.16.4 | mary-magdalene mary-g3137k salome jesus | When is the women’s practical question answered?
After the sabbath three women buy spices for Jesus. They ask who will move the stone. By the time they look, the stone is already rolled back. Observing that result does not determine who moved it, or whether the movement preceded their question. -/
theorem stone (buys : Talmud.Person → Talmud.Person → Prop)
    (three : ∀ p ∈ [Catalog.«mary-magdalene»,Catalog.«mary-g3137k»,Catalog.salome], buys p Catalog.jesus)
    (question look : Nat)
    (road : 0 < question ∧ question + 1 < look) :
    buys Catalog.salome Catalog.jesus ∧ ∃ a b, a < question ∧ question < b ∧ a < look ∧ b < look := by
  exact ⟨three _ (by simp),0,question+1,by omega,by omega,by omega,by omega⟩

/-! Mrk.16.5 Mrk.16.6 Mrk.16.7 Mrk.14.28 | jesus nazareth galilee young-man-tomb peter | How does the message to Peter recall the promise on the mount of Olives?
In the tomb the young man in white identifies the one sought as Jesus of Nazareth. The report to the disciples specifically includes Peter. The destination named for the meeting repeats the earlier promise of going before them into Galilee. The text does not require a personal name for the messenger. -/
theorem message (origin promised : Talmud.Person → Catalog.Entry)
    (sendsWord : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (sought : origin Catalog.jesus = Catalog.nazareth)
    (before : promised Catalog.jesus = Catalog.galilee)
    (now : sendsWord Catalog.«young-man-tomb» Catalog.peter Catalog.galilee) :
    ∃ p, origin p = Catalog.nazareth ∧ sendsWord Catalog.«young-man-tomb» Catalog.peter (promised p) := by
  exact ⟨_,sought,by rw [before] <;> exact now⟩

/-! Mrk.16.8 Mrk.16.9 Mrk.16.10 Mrk.16.11 | mary-magdalene | Can silence at the flight and Mary’s later report both be recorded in the Douay ending?
The women leave in fear. The next scene names Mary Magdalen as the first recipient of an appearance. She speaks to those mourning, who do not believe. A time-limited reading of the silence allows the later report. A claim that she never speaks to anyone again would conflict with it. -/
theorem later (speaks : Talmud.Person → Nat → Prop)
    (flight appearance report : Nat)
    (quiet : ¬ speaks Catalog.«mary-magdalene» flight)
    (thenSeen : flight ≤ appearance ∧ appearance < report)
    (told : speaks Catalog.«mary-magdalene» report) :
    flight < report ∧ ¬ (∀ t, flight ≤ t → ¬ speaks Catalog.«mary-magdalene» t) ∧ ¬ speaks Catalog.«mary-magdalene» flight := by
  exact ⟨by omega,fun h => h report (by omega) told,quiet⟩

/-! Mrk.16.9 Mrk.16.10 Mrk.16.11 Mrk.16.12 Mrk.16.13 Mrk.16.14 | mary-magdalene | Which reports have the eleven failed to believe before the rebuke at table?
The account proceeds from Mary Magdalen to two walking into the country and then to the eleven. Hearing the first and second reports does not secure belief. The three sizes describe encounters and need not be added to count different individuals. -/
theorem reports (reports : Talmud.Person → Prop)
    (heard accepted : Nat → Prop)
    (first : reports Catalog.«mary-magdalene»)
    (one : heard 1 ∧ ¬ accepted 1)
    (pair : heard 2 ∧ ¬ accepted 2) :
    reports Catalog.«mary-magdalene» ∧ (∀ n ∈ [1,2], heard n ∧ ¬ accepted n) ∧ ¬ (∀ n, heard n → accepted n) := by
  exact ⟨first,by simp [one,pair],fun h => one.2 (h _ one.1)⟩

/-! Mrk.16.15 Mrk.16.16 |  | Does the negative clause state a consequence for every unbaptized believer?
The commission is followed by two conditions. Belief together with baptism implies salvation. Unbelief implies condemnation. For a believer without baptism the two antecedents are both false. With only those two implications, opposite assignments of salvation remain possible. This test concerns the logical form of this verse. -/
theorem baptism :
    let rule := fun (believes baptized saved condemned : Prop) => (believes ∧ baptized → saved) ∧ (¬ believes → condemned)
  rule True False True False ∧ rule True False False True ∧ ¬ rule True True False True ∧ ¬ rule False True True False := by
  simp

/-! Mrk.16.17 Mrk.16.18 Mrk.16.19 Mrk.16.20 | jesus | Which claims about signs are conditional, and which action is commanded?
The explicit commission is to preach. The list that follows includes tongues, healing and a conditional about an exposure to danger. A conditional about what follows an exposure cannot require the exposure itself. The account ends with Jesus taken up and the others preaching. This is a distinction about grammar only. -/
theorem signs (takenUp : Talmud.Person → Prop)
    (preach : Prop)
    (ending : takenUp Catalog.jesus ∧ preach) :
    takenUp Catalog.jesus ∧ preach ∧ ¬ (∀ exposed unharmed : Prop, (exposed → unharmed) → exposed) := by
  exact ⟨ending.1,ending.2,fun h => h False True (fun _ => True.intro)⟩

end Bible.MarkBurial
