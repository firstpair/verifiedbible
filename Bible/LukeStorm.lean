import Bible.Catalog

namespace Bible.LukeStorm

/-! Luk.8.1 Luk.8.2 Luk.8.3 | mary-magdalene joanna susanna chuza herod | Which named woman links the travelling party to Herod’s household?
The twelve accompany Jesus. Mary Magdalen, Joanna and Susanna are named among the women who provide from their own substance. The number seven concerns Mary’s deliverance. The connection through the steward Chusa belongs to Joanna. -/
theorem companions (provides : Talmud.Person → Prop)
    (freed : Talmud.Person → Nat)
    (wife steward : Talmud.Person → Talmud.Person → Prop)
    (women : provides Catalog.«mary-magdalene» ∧ provides Catalog.joanna ∧ provides Catalog.susanna)
    (seven : freed Catalog.«mary-magdalene» = 7)
    (link : wife Catalog.joanna Catalog.chuza ∧ steward Catalog.chuza Catalog.herod) :
    (∃ p, provides p ∧ freed p = 7) ∧ (∃ p h, provides p ∧ wife p h ∧ steward h Catalog.herod) ∧ provides Catalog.susanna := by
  exact ⟨⟨_,women.1,seven⟩,⟨_,_,women.2.1,link⟩,women.2.2⟩

/-! Luk.8.4 Luk.8.5 Luk.8.6 Luk.8.7 Luk.8.8 Luk.8.9 Luk.8.10 Luk.8.11 Luk.8.12 Luk.8.13 Luk.8.14 Luk.8.15 |  | How can both the rock and good earth show growth but differ at harvest?
The wayside seed disappears and thorns choke another portion. The rock supports an early shoot that lacks moisture. The good soil gives a hundredfold yield. The interpretation distinguishes hearing with short-lived joy from retention and patient fruit. An early shoot alone fails as a harvest test. -/
theorem soil (grows : Nat → Prop)
    (yieldAt : Nat → Nat)
    (rock soil : Nat)
    (early : grows rock ∧ grows soil)
    (harvest : yieldAt rock = 0 ∧ yieldAt soil = 100) :
    (∃ i, grows i ∧ 0 < yieldAt i) ∧ ¬ (∀ i, grows i → 0 < yieldAt i) := by
  exact ⟨⟨_,early.2,by omega⟩,fun h => by have := h rock early.1; omega⟩

/-! Luk.8.16 Luk.8.17 Luk.8.18 Luk.8.19 Luk.8.20 Luk.8.21 |  | Which members of the crowd can meet the stated condition despite being unable to draw near?
The lit candle belongs where entrants can see it. The warning about how one hears leads into the report that the family is outside. Hearing and doing the word are the stated conditions for kinship in the reply. A hearer who acts can satisfy both without getting through the crowd. -/
theorem hearing (hears does near kin : Nat → Prop)
    (reply : ∀ p, hears p → does p → kin p)
    (outside : ∃ p, hears p ∧ does p ∧ ¬ near p) : ¬ ∀ p, kin p → near p := by
  grind

/-! Luk.8.22 Luk.8.23 Luk.8.24 Luk.8.25 Luk.8.26 Luk.5.1 | chinnereth jesus gerasa galilee | How is the lake in the storm linked to a named destination?
The earlier account names Genesareth. This crossing says only lake, gives the destination as the country of the Gerasens and places it opposite Galilee. The directory uses the same lake key. That identification joins the earlier name and later route without inventing a departure town. -/
theorem crossing (sails : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (opposite : Catalog.Entry → Catalog.Entry → Prop)
    (earlier here : Catalog.Entry)
    (named : earlier = Catalog.chinnereth)
    (identification : here = earlier)
    (route : sails Catalog.jesus here Catalog.gerasa)
    (shore : opposite Catalog.gerasa Catalog.galilee) :
    ∃ landing, sails Catalog.jesus Catalog.chinnereth landing ∧ opposite landing Catalog.galilee := by
  exact ⟨_,by rw [← named,← identification]; exact route,shore⟩

/-! Luk.8.22 Luk.8.23 Luk.8.24 Luk.8.25 | chinnereth jesus | What lies between the boat filling and the question about faith?
The storm descends while Jesus sleeps during the crossing. The disciples wake him because they are in danger. His rebuke and the calm intervene before the question. Their subsequent wonder at the obedience of the winds and water follows the rescue. -/
theorem calm (fills : Catalog.Entry → Nat)
    (awake rebukes asks : Talmud.Person → Nat)
    (calm : Nat)
    (storm : fills Catalog.chinnereth < awake Catalog.jesus)
    (action : awake Catalog.jesus ≤ rebukes Catalog.jesus ∧ rebukes Catalog.jesus < calm)
    (reply : calm < asks Catalog.jesus) :
    fills Catalog.chinnereth + 3 ≤ asks Catalog.jesus ∧ awake Catalog.jesus < calm := by
  omega

/-! Luk.8.26 Luk.8.27 Luk.8.28 Luk.8.29 Luk.8.30 | man-gerasa jesus gerasa legion | Is the name given after the landing a count of people met on shore?
The man who meets Jesus has lived among the tombs and broken his bonds. Jesus asks a question in the singular. The reply Legion is explained by a plurality of spirits in this man. The explanation supports a lower bound of two and gives no precise count. -/
theorem legion (meets : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (answer : Talmud.Person → Catalog.Entry)
    (spirits : Talmud.Person → Nat)
    (shore : meets Catalog.«man-gerasa» Catalog.jesus Catalog.gerasa)
    (word : answer Catalog.«man-gerasa» = Catalog.legion)
    (many : 1 < spirits Catalog.«man-gerasa») :
    ∃ p, meets p Catalog.jesus Catalog.gerasa ∧ answer p = Catalog.legion ∧ 2 ≤ spirits p := by
  exact ⟨_,shore,word,many⟩

/-! Luk.8.29 Luk.8.30 Luk.8.31 Luk.8.32 Luk.8.33 | jesus man-gerasa chinnereth | Does the requested entry into the herd describe its final destination?
The speakers beg to avoid an order to enter the abyss and obtain leave to enter the swine. Departure from the man and entry into the herd precede its rush down the slope into the lake. The object of permission and the place where the herd perishes belong to different stages. -/
theorem herd (permits leaves : Talmud.Person → Nat)
    (enters : Nat)
    (plunge : Catalog.Entry → Nat)
    (order : permits Catalog.jesus < leaves Catalog.«man-gerasa» ∧ leaves Catalog.«man-gerasa» ≤ enters ∧ enters < plunge Catalog.chinnereth) :
    permits Catalog.jesus + 2 ≤ plunge Catalog.chinnereth ∧ leaves Catalog.«man-gerasa» < plunge Catalog.chinnereth := by
  omega

/-! Luk.8.33 Luk.8.34 Luk.8.35 Luk.8.36 Luk.8.37 | herdsmen-gerasa gerasa man-gerasa jesus | Do witnesses of the restored man ask Jesus to stay?
The herdsmen carry news to town and country. The people find the man clothed, sane and seated at Jesus’ feet. Eyewitnesses explain the change. The reaction is fear and a request that Jesus depart by ship. Knowledge of the healing thus coexists with the request to leave. -/
theorem fear (report : Catalog.Entry → Catalog.Entry → Prop)
    (sees asksAway : Catalog.Entry → Talmud.Person → Prop)
    (atFeet : Talmud.Person → Talmud.Person → Prop)
    (news : report Catalog.«herdsmen-gerasa» Catalog.gerasa)
    (scene : sees Catalog.gerasa Catalog.«man-gerasa» ∧ atFeet Catalog.«man-gerasa» Catalog.jesus)
    (response : asksAway Catalog.gerasa Catalog.jesus) :
    ∃ d, report Catalog.«herdsmen-gerasa» d ∧ (∃ p, sees d p ∧ atFeet p Catalog.jesus) ∧ asksAway d Catalog.jesus := by
  exact ⟨_,news,⟨_,scene⟩,response⟩

/-! Luk.8.37 Luk.8.38 Luk.8.39 Luk.8.40 | jesus gerasa man-gerasa | Who goes back across the lake and who is sent home to speak?
Jesus leaves the Gerasens by ship. The healed man asks to accompany him, but is sent home and publishes what Jesus did throughout the city. A waiting crowd receives Jesus on his return. The two responses to the crossing lead in different directions. -/
theorem returnVoyage (departs : Talmud.Person → Catalog.Entry → Prop)
    (asks tells : Talmud.Person → Talmud.Person → Prop)
    (embarks received : Talmud.Person → Prop)
    (voyage : departs Catalog.jesus Catalog.gerasa ∧ embarks Catalog.jesus ∧ received Catalog.jesus)
    (request : asks Catalog.«man-gerasa» Catalog.jesus)
    (localNews : tells Catalog.«man-gerasa» Catalog.jesus ∧ ¬ embarks Catalog.«man-gerasa») :
    ∃ traveller witness, departs traveller Catalog.gerasa ∧ received traveller ∧ asks witness traveller ∧ tells witness traveller ∧ witness ≠ traveller := by
  exact ⟨_,_,voyage.1,voyage.2.2,request,localNews.1,fun h => localNews.2 (h.symm ▸ voyage.2.1)⟩

/-! Luk.8.41 Luk.8.42 Luk.8.43 Luk.8.44 Luk.8.48 Luk.8.49 | jairus jesus daughter-jairus woman-twelve-years | Do the two references to twelve describe equal durations in Luke?
Jairus asks Jesus to come to his dying only daughter. During the journey a woman with a twelve-year issue of blood touches the garment. Luke calls the girl almost twelve. Taking those durations literally in months, the illness has lasted longer than the girl’s life so far. -/
theorem overlap (asks : Talmud.Person → Talmud.Person → Prop)
    (daughter : Talmud.Person → Talmud.Person)
    (age ill : Talmud.Person → Nat)
    (plea : asks Catalog.jairus Catalog.jesus)
    (child : daughter Catalog.jairus = Catalog.«daughter-jairus»)
    (almost : age Catalog.«daughter-jairus» < 12 * 12)
    (span : ill Catalog.«woman-twelve-years» = 12 * 12) :
    asks Catalog.jairus Catalog.jesus ∧ age (daughter Catalog.jairus) < ill Catalog.«woman-twelve-years» := by
  exact ⟨plea,by rw [child,span]; exact almost⟩

/-! Luk.8.43 Luk.8.44 Luk.8.45 Luk.8.46 Luk.8.47 Luk.8.48 | peter jesus woman-twelve-years | How does Peter’s answer about the crowd differ from the woman’s testimony?
Peter points out the press of the crowd when Jesus asks who touched him. The woman comes forward and explains both the reason for the touch and the immediate result. Many contacts are compatible with one specified act of testimony. -/
theorem contact (answers touches : Talmud.Person → Talmud.Person → Prop)
    (tells healed : Talmud.Person → Prop)
    (reply : answers Catalog.peter Catalog.jesus)
    (press : ∃ p, touches p Catalog.jesus ∧ ¬ tells p)
    (woman : touches Catalog.«woman-twelve-years» Catalog.jesus ∧ tells Catalog.«woman-twelve-years» ∧ healed Catalog.«woman-twelve-years») :
    answers Catalog.peter Catalog.jesus ∧ ∃ p q, p ≠ q ∧ touches p Catalog.jesus ∧ touches q Catalog.jesus ∧ tells q ∧ healed q := by
  obtain ⟨p,h,n⟩ := press
  exact ⟨reply,p,_,fun e => n (e.symm ▸ woman.2.1),h,woman⟩

/-! Luk.8.49 Luk.8.50 Luk.8.51 Luk.8.52 Luk.8.53 Luk.8.54 Luk.8.55 Luk.8.56 | daughter-jairus jairus jesus peter james john-g2491h | How many people are permitted to enter with Jesus after the news of death?
Jesus encourages Jairus to believe. Only Peter, James, John and the girl’s parents go in with him. The girl rises, food is ordered and her astonished parents are charged to keep silence. Counting the mother without giving her a personal name yields five companions. -/
theorem house (father : Talmud.Person → Talmud.Person)
    (encourages : Talmud.Person → Talmud.Person → Prop)
    (girl : father Catalog.«daughter-jairus» = Catalog.jairus)
    (reply : encourages Catalog.jesus Catalog.jairus)
    (mother : Talmud.Person)
    (distinct : mother ∉ [Catalog.peter,Catalog.james,Catalog.«john-g2491h»,Catalog.jairus]) :
    encourages Catalog.jesus (father Catalog.«daughter-jairus») ∧ [mother,Catalog.peter,Catalog.james,Catalog.«john-g2491h»,Catalog.jairus].Nodup ∧ [mother,Catalog.peter,Catalog.james,Catalog.«john-g2491h»,Catalog.jairus].length = 5 := by
  exact ⟨by rw [girl]; exact reply,List.nodup_cons.mpr ⟨distinct,by decide⟩,rfl⟩

end Bible.LukeStorm
