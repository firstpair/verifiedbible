import Bible.Catalog

namespace Bible.LukePilate

/-! Luk.23.1 Luk.23.2 Luk.23.3 Luk.23.4 Luk.20.22 Luk.20.23 Luk.20.24 Luk.20.25 | pilate jesus judah tiberius | How does the charge before Pilate compare with the earlier public answer about tribute?
The accusers say Jesus forbids tribute to Caesar and presents himself as king. Pilate asks about kingship over the Jews and reports finding no cause. Earlier Jesus directed the return of Caesar’s due. Under the explicit premise that the tribute in question is due, a prohibition on paying every such due would conflict with that direction. -/
theorem tribute (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (pay : Talmud.Person → Nat → Prop)
    (due : Nat → Talmud.Person → Prop)
    (hearing : asks Catalog.pilate Catalog.jesus Catalog.judah)
    (coin : Nat)
    (premise : due coin Catalog.tiberius)
    (answer : ∀ c, due c Catalog.tiberius → pay Catalog.jesus c) :
    asks Catalog.pilate Catalog.jesus Catalog.judah ∧ ¬ ∀ c, due c Catalog.tiberius → ¬ pay Catalog.jesus c := by
  exact ⟨hearing,fun h => h _ premise (answer _ premise)⟩

/-! Luk.23.5 Luk.23.6 Luk.23.7 Luk.23.8 | jesus galilee judea pilate herod jerusalem | Which geographical detail leads Pilate to send Jesus to Herod?
The renewed accusation describes teaching throughout Judea beginning in Galilee. Pilate asks about Galilean origin. Having ascertained the jurisdiction, he sends Jesus to Herod, who is in Jerusalem. The region governing the referral and the place where the hearing occurs are different. -/
theorem jurisdiction (asks : Talmud.Person → Catalog.Entry → Prop)
    (starts reaches : Talmud.Person → Catalog.Entry)
    (under : Talmud.Person → Talmud.Person → Prop)
    (present : Talmud.Person → Catalog.Entry)
    (claim : starts Catalog.jesus = Catalog.galilee ∧ reaches Catalog.jesus = Catalog.judea)
    (question : asks Catalog.pilate Catalog.galilee)
    (referral : under Catalog.jesus Catalog.herod)
    (city : present Catalog.herod = Catalog.jerusalem) :
    asks Catalog.pilate (starts Catalog.jesus) ∧ reaches Catalog.jesus = Catalog.judea ∧ ∃ ruler, under Catalog.jesus ruler ∧ present ruler ≠ starts Catalog.jesus := by
  exact ⟨by rw [claim.1]; exact question,claim.2,_,referral,by rw [city,claim.1]; decide⟩

/-! Luk.23.8 Luk.23.9 Luk.23.10 Luk.23.11 Luk.23.12 | jesus herod pilate | What changes between the rulers even though Herod receives no answer?
Herod hopes for a sign and asks many questions. Jesus gives him no reply. After mockery Herod sends him back to Pilate. The two rulers become friends that day after prior hostility. The new relation between rulers does not require an answer from the prisoner. -/
theorem friendship (answers sends : Talmud.Person → Talmud.Person → Prop)
    (friendsBefore friendsAfter : Talmud.Person → Talmud.Person → Prop)
    (silence : ¬ answers Catalog.jesus Catalog.herod)
    (back : sends Catalog.herod Catalog.pilate)
    (change : ¬ friendsBefore Catalog.herod Catalog.pilate ∧ friendsAfter Catalog.herod Catalog.pilate) :
    sends Catalog.herod Catalog.pilate ∧ friendsBefore ≠ friendsAfter ∧ ¬ (friendsAfter Catalog.herod Catalog.pilate → answers Catalog.jesus Catalog.herod) := by
  grind

/-! Luk.23.13 Luk.23.14 Luk.23.15 Luk.23.16 Luk.23.17 Luk.23.20 Luk.23.21 Luk.23.22 | pilate jesus herod | Do the findings Pilate reports supply a capital charge?
Pilate recalls his own examination and the referral to Herod. He says neither yielded anything worthy of death. He proposes chastisement and release and repeats the question about evil a third time. A requirement of an adverse finding by at least one of these two would remain unmet. -/
theorem findings (findsDeath : Talmud.Person → Talmud.Person → Prop)
    (wantsRelease : Talmud.Person → Talmud.Person → Prop)
    (reviews : ¬ findsDeath Catalog.pilate Catalog.jesus ∧ ¬ findsDeath Catalog.herod Catalog.jesus)
    (proposal : wantsRelease Catalog.pilate Catalog.jesus) :
    wantsRelease Catalog.pilate Catalog.jesus ∧ ¬ ∃ j ∈ [Catalog.pilate,Catalog.herod], findsDeath j Catalog.jesus := by
  exact ⟨proposal,by simp [reviews.1,reviews.2]⟩

/-! Luk.23.17 Luk.23.18 Luk.23.19 Luk.23.20 Luk.23.21 Luk.23.22 Luk.23.23 Luk.23.24 Luk.23.25 | pilate jesus barabbas | Whose demand determines the actual release on the feast?
The crowd asks for Barabbas, imprisoned for sedition and murder. Pilate wants to release Jesus. The voices prevail and the sentence follows their demand. Using the single release in the story, the identity requested by the crowd and the identity Pilate wanted differ. -/
theorem release (wants : Talmud.Person → Talmud.Person)
    (requested freed : Talmud.Person)
    (proposal : wants Catalog.pilate = Catalog.jesus)
    (cry : requested = Catalog.barabbas)
    (sentence : freed = requested) :
    freed = Catalog.barabbas ∧ freed ≠ wants Catalog.pilate := by
  rw [sentence,cry,proposal]
  decide

/-! Luk.23.26 Luk.23.27 Luk.23.28 Luk.23.29 Luk.23.30 Luk.23.31 | simon-g4613j cyrene jesus jerusalem | Who carries the cross and who receives the warning along the way?
Simon of Cyrene is made to carry the cross behind Jesus. Among the following multitude are women lamenting. Jesus addresses daughters of Jerusalem about themselves and their children, ending with the contrast of green and dry wood. The city of the address differs from Simon’s place of origin. -/
theorem behind (fromCity : Talmud.Person → Catalog.Entry)
    (carriesAfter : Talmud.Person → Talmud.Person → Prop)
    (addresses : Talmud.Person → Catalog.Entry → Prop)
    (man : fromCity Catalog.«simon-g4613j» = Catalog.cyrene)
    (burden : carriesAfter Catalog.«simon-g4613j» Catalog.jesus)
    (words : addresses Catalog.jesus Catalog.jerusalem) :
    ∃ p, carriesAfter p Catalog.jesus ∧ addresses Catalog.jesus Catalog.jerusalem ∧ fromCity p ≠ Catalog.jerusalem := by
  exact ⟨_,burden,words,by rw [man]; decide⟩

/-! Luk.23.32 Luk.23.33 Luk.23.34 Luk.23.35 Luk.23.36 Luk.23.37 | jesus golgotha | How many are being executed at the place called Calvary?
Two others are led with Jesus. A robber is placed on either side. The prayer for forgiveness, the division of garments and the demands that he save himself occur in that setting. The two positions plus the central one give three distinct places, with the central figure the subject of the mockery. -/
theorem places (place : Talmud.Person → Catalog.Entry)
    (left right : Nat)
    (site : place Catalog.jesus = Catalog.golgotha)
    (others : left = 1 ∧ right = 1) :
    place Catalog.jesus = Catalog.golgotha ∧ left + 1 + right = 3 := by
  exact ⟨site,by omega⟩

/-! Luk.23.37 Luk.23.38 Jhn.19.19 Jhn.19.20 | jesus judah greek latin hebrew | In what order do Luke and John name the languages of the title?
Luke lists Greek, Latin and Hebrew. John begins with Hebrew and continues with Greek and Latin. Both accounts identify the title with Jesus and the Jews. Moving Luke’s final language to the front produces John’s list. The language Hebrew and the people referred to in the title occupy different fields. -/
theorem languages (title : Talmud.Person → Talmud.Person → Prop)
    (inscription : title Catalog.jesus Catalog.judah) :
    let luke := [Catalog.greek,Catalog.latin,Catalog.hebrew]
  let other := [Catalog.hebrew,Catalog.greek,Catalog.latin]
  title Catalog.jesus Catalog.judah ∧ luke.Nodup ∧ other.Nodup ∧ luke ≠ other ∧ luke.drop 2 ++ luke.take 2 = other := by
  exact ⟨inscription,by decide,by decide,by decide,rfl⟩

/-! Luk.23.39 Luk.23.40 Luk.23.41 Luk.23.42 Luk.23.43 | robber-paradise jesus | How does the answer to the second robber go beyond the request?
One robber demands rescue. The other rebukes him and acknowledges the justice of their sentence while denying wrongdoing by Jesus. He asks for remembrance when Jesus comes into his kingdom. The reply promises companionship that very day. It need not assign a date to the kingdom mentioned in the request. -/
theorem paradise (asks promises : Talmud.Person → Talmud.Person → Prop)
    (day : Nat)
    (withHim : Talmud.Person → Talmud.Person → Nat → Prop)
    (appeal : asks Catalog.«robber-paradise» Catalog.jesus)
    (word : promises Catalog.jesus Catalog.«robber-paradise»)
    (when : ∀ p, promises Catalog.jesus p → withHim p Catalog.jesus day) :
    ∃ p, asks p Catalog.jesus ∧ withHim p Catalog.jesus day := by
  exact ⟨_,appeal,when _ word⟩

/-! Luk.23.44 Luk.23.45 Luk.23.46 Luk.23.47 Luk.23.48 Luk.23.49 Psa.30.6 | jesus galilee | What separates the centurion’s judgment from the other responses at the death?
Near the sixth hour darkness begins and continues to the ninth. Jesus commits his spirit to the Father in the words of the Psalm. The centurion calls him just. The crowd returns beating their breasts, while acquaintances and women from Galilee stand at a distance. Seeing the events does not require the same public response. -/
theorem witness (commended : Talmud.Person → Prop)
    (comesFrom : Nat → Catalog.Entry)
    (watches withdraws : Nat → Prop)
    (prayer : commended Catalog.jesus)
    (women : ∃ i, comesFrom i = Catalog.galilee ∧ watches i ∧ ¬ withdraws i)
    (crowd : ∃ j, watches j ∧ withdraws j) :
    commended Catalog.jesus ∧ ∃ i j, comesFrom i = Catalog.galilee ∧ watches i ∧ watches j ∧ i ≠ j := by
  obtain ⟨i,o,w,n⟩ := women
  obtain ⟨j,v,h⟩ := crowd
  exact ⟨prayer,i,j,o,w,v,fun e => n (e.symm ▸ h)⟩

/-! Luk.23.50 Luk.23.51 Luk.23.52 Luk.23.53 | joseph-g2501i arimathea judea pilate jesus | Does membership of the council imply consent to its action?
Joseph is a councillor from Arimathea, called a city of Judea in the English text. He has not consented to the decision and goes to Pilate for the body of Jesus. The man preparing the burial is therefore a counterexample to inferring assent from membership alone. -/
theorem councillor (member assents : Talmud.Person → Prop)
    (town : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (asksFor : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (home : town Catalog.«joseph-g2501i» = Catalog.arimathea ∧ region Catalog.arimathea = Catalog.judea)
    (dissent : member Catalog.«joseph-g2501i» ∧ ¬ assents Catalog.«joseph-g2501i»)
    (body : asksFor Catalog.«joseph-g2501i» Catalog.pilate Catalog.jesus) :
    ∃ p, region (town p) = Catalog.judea ∧ asksFor p Catalog.pilate Catalog.jesus ∧ member p ∧ ¬ assents p := by
  exact ⟨Catalog.«joseph-g2501i»,by rw [home.1,home.2],body,dissent⟩

/-! Luk.23.52 Luk.23.53 Luk.23.54 Luk.23.55 Luk.23.56 Luk.24.1 | galilee joseph-g2501i | How do the women know where to bring the spices after the Sabbath?
Joseph lays the body in a new tomb. The women from Galilee see the tomb and how the body is laid. Preparation precedes Sabbath rest. The return with the spices follows it. Equating the place they revisit with the place they observed identifies the burial site across the interruption. -/
theorem spices (laid : Talmud.Person → Nat)
    (seen revisited : Catalog.Entry → Nat)
    (burial : seen Catalog.galilee = laid Catalog.«joseph-g2501i»)
    (returning : revisited Catalog.galilee = seen Catalog.galilee)
    (prepared rest brought : Nat)
    (times : prepared < rest ∧ rest < brought) :
    revisited Catalog.galilee = laid Catalog.«joseph-g2501i» ∧ prepared + 2 ≤ brought := by
  exact ⟨returning.trans burial,by omega⟩

end Bible.LukePilate
