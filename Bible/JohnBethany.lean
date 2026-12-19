import Bible.Catalog

namespace Bible.JohnBethany

/-! Jhn.11.1 Jhn.11.2 Jhn.11.3 Jhn.11.4 Jhn.11.5 Jhn.12.1 Jhn.12.2 Jhn.12.3 Luk.16.20 | lazarus bethany martha mary-g3137j jesus lazarus-g2976g | Which two later actions identify the siblings introduced at Bethany?
The sick man has two sisters. John points ahead to Mary’s anointing. At the later supper Martha serves and Lazarus is at table. The links identify the three people across both passages. The man of the same name laid at a rich man’s gate in Luke has a different directory key. -/
theorem household (fromTown : Talmud.Person → Catalog.Entry → Prop)
    (sister loves : Talmud.Person → Talmud.Person → Prop)
    (serves anoints : Talmud.Person → Prop)
    (home : fromTown Catalog.lazarus Catalog.bethany)
    (pair : sister Catalog.martha Catalog.lazarus ∧ sister Catalog.«mary-g3137j» Catalog.lazarus)
    (word : loves Catalog.jesus Catalog.lazarus)
    (later : serves Catalog.martha ∧ anoints Catalog.«mary-g3137j») :
    ∃ p a b, fromTown p Catalog.bethany ∧ loves Catalog.jesus p ∧ sister a p ∧ sister b p ∧ serves a ∧ anoints b ∧ a ≠ b ∧ p ≠ Catalog.«lazarus-g2976g» := by
  exact ⟨_,_,_,home,word,pair.1,pair.2,later.1,later.2,by decide,by decide⟩

/-! Jhn.11.3 Jhn.11.4 Jhn.11.5 Jhn.11.6 Jhn.11.7 Jhn.11.8 | jesus lazarus judea judah | Does love for Lazarus entail setting out immediately on hearing of the illness?
Jesus is said to love all three, yet he stays where he is two days. When he proposes returning to Judea the disciples recall the attempt by the Jews to stone him. The delay defeats an inference from love to immediate departure without deciding how far he had to travel. -/
theorem delay (loves warnedAbout : Talmud.Person → Talmud.Person → Prop)
    (nextPlace : Talmud.Person → Catalog.Entry)
    (heard left : Talmud.Person → Nat)
    (love : loves Catalog.jesus Catalog.lazarus)
    (delay : left Catalog.jesus = heard Catalog.jesus + 2)
    (road : nextPlace Catalog.jesus = Catalog.judea)
    (danger : warnedAbout Catalog.jesus Catalog.judah) :
    nextPlace Catalog.jesus = Catalog.judea ∧ warnedAbout Catalog.jesus Catalog.judah ∧ ¬ ∀ p, loves p Catalog.lazarus → left p = heard p := by
  exact ⟨road,danger,fun h => by have := h _ love; omega⟩

/-! Jhn.11.8 Jhn.11.9 Jhn.11.10 | jesus | What explains the difference between walking by day and by night in the reply?
The question about danger is answered with twelve hours of daylight. Seeing the light is the reason given for avoiding a stumble. The night walker stumbles. Applied to the same walk, the opposing results exclude counting it under both descriptions. -/
theorem daylight (hours : Talmud.Person → Nat)
    (day night stumbles : Prop)
    (figure : hours Catalog.jesus = 12)
    (dayRule : day → ¬ stumbles)
    (nightRule : night → stumbles) : hours Catalog.jesus = 12 ∧ ¬ (day ∧ night) := by
  grind

/-! Jhn.11.11 Jhn.11.12 Jhn.11.13 Jhn.11.14 Jhn.11.15 Jhn.11.16 | jesus lazarus thomas | Which word changes the disciples’ inference about recovery?
The disciples take sleep as ordinary rest and expect recovery. Jesus explains that Lazarus has died and calls for the journey. Thomas, also called Didymus, addresses the others. The distinction between the first understanding and the clarification prevents the word sleep alone from guaranteeing recovery by rest. -/
theorem sleep (speaksOf : Talmud.Person → Talmud.Person → Prop)
    (calledSleep dead ordinaryRest urgesJourney : Talmud.Person → Prop)
    (report : speaksOf Catalog.jesus Catalog.lazarus ∧ calledSleep Catalog.lazarus)
    (clarification : dead Catalog.lazarus)
    (distinction : ∀ p, dead p → ¬ ordinaryRest p)
    (reply : urgesJourney Catalog.thomas) :
    speaksOf Catalog.jesus Catalog.lazarus ∧ urgesJourney Catalog.thomas ∧ ¬ ∀ p, calledSleep p → ordinaryRest p := by
  exact ⟨report.1,reply,fun h => distinction _ clarification (h _ report.2)⟩

/-! Jhn.11.17 Jhn.11.18 Jhn.11.19 Jhn.11.20 | bethany jerusalem judah martha mary-g3137j jesus | How do the two sisters respond differently to news of the arrival?
Lazarus has been in the grave for four days. Bethany is about fifteen furlongs from Jerusalem and many have come to console his sisters. Martha goes to meet Jesus while Mary remains seated at home. The timing distinguishes this first meeting from the later call to Mary. -/
theorem meeting (distance : Catalog.Entry → Catalog.Entry → Nat)
    (comforts meets : Talmud.Person → Talmud.Person → Prop)
    (town : distance Catalog.bethany Catalog.jerusalem = 15)
    (visits : comforts Catalog.judah Catalog.martha ∧ comforts Catalog.judah Catalog.«mary-g3137j»)
    (first : meets Catalog.martha Catalog.jesus ∧ ¬ meets Catalog.«mary-g3137j» Catalog.jesus) :
    distance Catalog.bethany Catalog.jerusalem = 15 ∧ ∃ a b, comforts Catalog.judah a ∧ comforts Catalog.judah b ∧ meets a Catalog.jesus ∧ ¬ meets b Catalog.jesus ∧ a ≠ b := by
  exact ⟨town,_,_,visits.1,visits.2,first.1,first.2,by decide⟩

/-! Jhn.11.21 Jhn.11.22 Jhn.11.23 Jhn.11.24 Jhn.11.25 Jhn.11.26 Jhn.11.27 | jesus martha | What timing does Martha supply when she hears the promise of rising?
Jesus says her brother will rise. Martha locates this on the last day. Jesus speaks of himself as the resurrection and the life and asks about belief. A promise of rising on some day is compatible with her expectation. If there is an earlier day, that day alone would also satisfy an undated prediction. -/
theorem lastDay (speaksTo : Talmud.Person → Talmud.Person → Prop)
    (expects : Talmud.Person → Nat → Prop)
    (lastDay earlier : Nat)
    (beforeLast : earlier < lastDay)
    (word : speaksTo Catalog.jesus Catalog.martha)
    (answer : expects Catalog.martha lastDay) :
    speaksTo Catalog.jesus Catalog.martha ∧ (∃ t, expects Catalog.martha t) ∧ (∃ rises : Nat → Prop, (∃ t, rises t) ∧ ¬ rises lastDay) := by
  exact ⟨word,⟨_,answer⟩,fun d => d = earlier,⟨earlier,rfl⟩,by dsimp; omega⟩

/-! Jhn.11.20 Jhn.11.21 Jhn.11.28 Jhn.11.29 Jhn.11.30 Jhn.11.31 Jhn.11.32 | martha jesus mary-g3137j judah | What repeats when Mary comes to the place of the first meeting?
Martha calls Mary quietly. The Jews who follow Mary suppose she is going to the tomb. Instead she reaches Jesus outside the town and uses the same conditional words as her sister. Their speeches can be the same in content without making the two meetings simultaneous. -/
theorem sameWords (meeting : Talmud.Person → Talmud.Person → Nat)
    (follows : Talmud.Person → Talmud.Person → Prop)
    (words : Talmud.Person → String)
    (order : meeting Catalog.martha Catalog.jesus < meeting Catalog.«mary-g3137j» Catalog.jesus)
    (company : follows Catalog.judah Catalog.«mary-g3137j»)
    (parallel : words Catalog.martha = words Catalog.«mary-g3137j») :
    follows Catalog.judah Catalog.«mary-g3137j» ∧ ∃ a b, words a = words b ∧ meeting a Catalog.jesus ≠ meeting b Catalog.jesus := by
  exact ⟨company,_,_,parallel,Nat.ne_of_lt order⟩

/-! Jhn.11.32 Jhn.11.33 Jhn.11.34 Jhn.11.35 Jhn.11.36 Jhn.11.37 Jhn.11.38 Jhn.9.6 Jhn.9.7 | jesus mary-g3137j judah man-siloe | What earlier sign is recalled on the way to the tomb?
Jesus sees Mary and her companions weeping, asks where the body lies and weeps. Some read the tears as evidence of love. Others refer to the opening of blind eyes and ask about preventing death. That question concerns prevention, while a later command concerns an already dead man. -/
theorem weeping (seesWeep healed : Talmud.Person → Talmud.Person → Prop)
    (weeps : Talmud.Person → Prop)
    (asksAbout : Talmud.Person → Talmud.Person → Prop)
    (scene : seesWeep Catalog.jesus Catalog.«mary-g3137j» ∧ weeps Catalog.jesus)
    (crowd : asksAbout Catalog.judah Catalog.jesus)
    (earlier : healed Catalog.jesus Catalog.«man-siloe») :
    ∃ p, weeps p ∧ seesWeep p Catalog.«mary-g3137j» ∧ asksAbout Catalog.judah p ∧ healed p Catalog.«man-siloe» := by
  exact ⟨_,scene.2,scene.1,crowd,earlier⟩

/-! Jhn.11.17 Jhn.11.38 Jhn.11.39 Jhn.11.40 Jhn.11.41 Jhn.11.42 | jesus martha | Do the two mentions of four days describe two successive periods?
The arrival notice gives four days in the grave. Martha appeals to the same duration when Jesus asks for removal of the stone. After a reply about belief the stone is removed and Jesus gives thanks for the sake of those standing by. Reading the figures as repeated reports of one burial excludes treating eight days as the reported duration. -/
theorem stone (arrival : Talmud.Person → Nat)
    (objection : Talmud.Person → Nat)
    (first : arrival Catalog.jesus = 4)
    (second : objection Catalog.martha = 4) :
    arrival Catalog.jesus = objection Catalog.martha ∧ arrival Catalog.jesus + objection Catalog.martha ≠ objection Catalog.martha := by
  omega

/-! Jhn.11.41 Jhn.11.42 Jhn.11.43 Jhn.11.44 | jesus lazarus | Which action remains for the bystanders after Lazarus comes out?
The stone is removed and Jesus calls Lazarus by name after speaking to the Father. Lazarus emerges still bound. The subsequent command to loose him concerns a condition that has persisted through the emergence. Coming out therefore does not entail that the bindings have already been removed. -/
theorem bindings (calls : Talmud.Person → Talmud.Person → Prop)
    (out bound : Talmud.Person → Prop)
    (voice : calls Catalog.jesus Catalog.lazarus)
    (result : out Catalog.lazarus ∧ bound Catalog.lazarus) :
    calls Catalog.jesus Catalog.lazarus ∧ ¬ ∀ p, out p → ¬ bound p := by
  grind

/-! Jhn.11.45 Jhn.11.46 Jhn.11.47 Jhn.11.48 | judah mary-g3137j martha jesus pharisee rome romans | What separates the report of a sign from the council’s forecast?
Many Jews visiting Mary and Martha believe after seeing what Jesus did. Others report it to the Pharisees. In council the speakers reason from leaving him alone to general belief and a threat from the Romans. This is a predicted loss of place and nation. Its rendering here as a conditional yields no assertion that Rome has already intervened. -/
theorem council (visit : Talmud.Person → Talmud.Person → Prop)
    (reported : Talmud.Person → Catalog.Entry → Prop)
    (peopleOf : Catalog.Entry → Catalog.Entry)
    (alone allBelieve : Prop)
    (take : Catalog.Entry → Prop)
    (company : visit Catalog.judah Catalog.«mary-g3137j» ∧ visit Catalog.judah Catalog.martha)
    (news : reported Catalog.jesus Catalog.pharisee)
    (identity : peopleOf Catalog.rome = Catalog.romans)
    (forecast : alone → allBelieve ∧ take Catalog.romans) :
    visit Catalog.judah Catalog.«mary-g3137j» ∧ visit Catalog.judah Catalog.martha ∧ reported Catalog.jesus Catalog.pharisee ∧ (¬ take (peopleOf Catalog.rome) → ¬ alone) := by
  exact ⟨company.1,company.2,news,by rw [identity]; grind⟩

/-! Jhn.11.49 Jhn.11.50 Jhn.11.51 Jhn.11.52 Jhn.11.53 | caiaphas jesus | What does the narrator add to the argument of Caiphas?
Caiphas speaks of one dying for the people to prevent the loss of the nation. The narrator reads this as a prophecy about Jesus and adds the gathering of dispersed children. Even one beneficiary beyond the nation makes the larger account strictly wider in scope. The council then plans the death. -/
theorem widerScope (speaksOf : Talmud.Person → Talmud.Person → Prop)
    (inNation gathered : Nat → Prop)
    (prophecy : speaksOf Catalog.caiaphas Catalog.jesus)
    (wider : ∃ p, gathered p ∧ ¬ inNation p) :
    speaksOf Catalog.caiaphas Catalog.jesus ∧ ¬ ∀ p, gathered p → inNation p := by
  grind

/-! Jhn.11.53 Jhn.11.54 Jhn.11.55 Jhn.11.56 Jhn.11.57 | jesus ephraim-h0669l judah jerusalem pharisee | Which two destinations explain the renewed search at Passover?
Jesus withdraws from public movement among the Jews to Ephrem near the desert. Pilgrims go up to Jerusalem for purification and discuss his possible arrival. The priests and Pharisees order anyone knowing his whereabouts to report them. A question about attendance does not place him among those already in Jerusalem. -/
theorem withdrawal (stays : Talmud.Person → Catalog.Entry)
    (feastOf : Talmud.Person → Catalog.Entry)
    (seeks : Catalog.Entry → Talmud.Person → Prop)
    (retreat : stays Catalog.jesus = Catalog.«ephraim-h0669l»)
    (pilgrims : feastOf Catalog.judah = Catalog.jerusalem)
    (order : seeks Catalog.pharisee Catalog.jesus) :
    seeks Catalog.pharisee Catalog.jesus ∧ stays Catalog.jesus ≠ feastOf Catalog.judah := by
  exact ⟨order,by rw [retreat,pilgrims]; decide⟩

end Bible.JohnBethany
