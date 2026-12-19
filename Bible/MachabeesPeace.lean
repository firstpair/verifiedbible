import Bible.Catalog

namespace Bible.MachabeesPeace

/-! 2Ma.12.1 2Ma.12.2 | lysias-regent judah apollonius-genneus genneus nicanor-cyprus cyprus timotheus-captive hieronymus demophon nicanor-ma | Does the resumption of farming imply that the Jews can live undisturbed?
Lysias returns to the king after the agreements. The Jews resume cultivation, but Timotheus, Apollonius son of Genneus, Hieronymus, Demophon and Nicanor governor of Cyprus are named as obstacles to peace. The governor’s title distinguishes his entry from the Nicanor who led the earlier army. -/
theorem quiet (leaves cultivates : Talmud.Person → Prop)
    (son troubles : Talmud.Person → Talmud.Person → Prop)
    (governs : Talmud.Person → Catalog.Entry → Prop)
    (afterTreaty : leaves Catalog.«lysias-regent» ∧ cultivates Catalog.judah)
    (kin : son Catalog.«apollonius-genneus» Catalog.genneus)
    (office : governs Catalog.«nicanor-cyprus» Catalog.cyprus)
    (listOfMen : troubles Catalog.«timotheus-captive» Catalog.judah ∧ troubles Catalog.«apollonius-genneus» Catalog.judah ∧ troubles Catalog.hieronymus Catalog.judah ∧ troubles Catalog.demophon Catalog.judah ∧ troubles Catalog.«nicanor-cyprus» Catalog.judah) :
    ∃ p q, (leaves Catalog.«lysias-regent» ∧ cultivates Catalog.judah) ∧ son p Catalog.genneus ∧ governs q Catalog.cyprus ∧ q ≠ Catalog.«nicanor-ma» ∧ troubles Catalog.«timotheus-captive» Catalog.judah ∧ troubles p Catalog.judah ∧ troubles Catalog.hieronymus Catalog.judah ∧ troubles Catalog.demophon Catalog.judah ∧ troubles q Catalog.judah := by
  exact ⟨_,_,afterTreaty,kin,office,by decide,listOfMen⟩

/-! 2Ma.12.3 2Ma.12.4 2Ma.12.5 2Ma.12.6 2Ma.12.7 | joppa judah machabeus joppites | Does the report at Joppe give an exact number drowned?
The inhabitants invite Jewish families aboard boats under an assurance of peace. The account gives a lower bound of two hundred drowned. Judas hears and attacks the harbour by night, burning the boats. Both two hundred and a greater count satisfy that lower bound. -/
theorem joppe (invites : Catalog.Entry → Talmud.Person → Prop)
    (attacks : Talmud.Person → Catalog.Entry → Prop)
    (peopleAt : Catalog.Entry → Catalog.Entry → Prop)
    (offer : invites Catalog.joppa Catalog.judah)
    (night : attacks Catalog.machabeus Catalog.joppa)
    (people : peopleAt Catalog.joppites Catalog.joppa) :
    ∃ c, invites c Catalog.judah ∧ attacks Catalog.machabeus c ∧ peopleAt Catalog.joppites c ∧ ∃ a b : Nat, a ≠ b ∧ 200 ≤ a ∧ 200 ≤ b := by
  exact ⟨_,offer,night,people,200,201,by decide⟩

/-! 2Ma.12.3 2Ma.12.4 2Ma.12.5 2Ma.12.6 2Ma.12.7 2Ma.12.8 2Ma.12.9 | jabneel judah jamnites jerusalem joppa | What distinguishes the Jamnia report from that of Joppe?
At Joppe the narrative reports a drowning. It credits the men of Jamnia with a similar intention. The light of the second harbour fire is said to reach Jerusalem, 240 furlongs away. Modelling the intention as sufficient for the response leaves open whether the planned act took place at the second port. -/
theorem twoHarbours (planned : Catalog.Entry → Talmud.Person → Prop)
    (peopleAt : Catalog.Entry → Catalog.Entry → Prop)
    (seenFrom : Catalog.Entry → Catalog.Entry → Nat)
    (fire : Catalog.Entry → Prop)
    (threat : planned Catalog.jabneel Catalog.judah)
    (people : peopleAt Catalog.jamnites Catalog.jabneel)
    (response : ∀ c, planned c Catalog.judah → fire c)
    (distance : seenFrom Catalog.jabneel Catalog.jerusalem = 240) :
    ∃ c, peopleAt Catalog.jamnites c ∧ fire c ∧ seenFrom c Catalog.jerusalem = 240 ∧ ∃ drowned : Catalog.Entry → Prop, drowned Catalog.joppa ∧ ¬ drowned c := by
  exact ⟨_,people,response _ threat,distance,fun p => p = Catalog.joppa,rfl,by decide⟩

/-! 2Ma.12.10 2Ma.12.11 2Ma.12.12 | machabeus timotheus-captive arabia | What changes between the attack nine furlongs out and the return to the tents?
On the way to Timotheus the company is attacked by Arabian troops. Five thousand foot and five hundred horse give a ten-to-one ratio. After defeat the survivors offer pasture and assistance and Judas promises peace. The same group can furnish both attackers and negotiating partners. -/
theorem peace (marchesToward : Talmud.Person → Talmud.Person → Prop)
    (foot horse : Catalog.Entry → Nat)
    (agrees : Talmud.Person → Catalog.Entry → Prop)
    (route : marchesToward Catalog.machabeus Catalog.«timotheus-captive»)
    (counts : foot Catalog.arabia = 5000 ∧ horse Catalog.arabia = 500)
    (terms : agrees Catalog.machabeus Catalog.arabia) :
    ∃ p g, marchesToward p Catalog.«timotheus-captive» ∧ agrees p g ∧ foot g = 10 * horse g ∧ foot g + horse g = 5500 := by
  exact ⟨_,_,route,terms,by omega,by omega⟩

/-! 2Ma.12.13 2Ma.12.14 2Ma.12.15 2Ma.12.16 | machabeus casphin jericho joshua | Which city is beside the pool and which supplies the earlier example?
Casphin’s inhabitants rely on bridges, walls and stores. Judas appeals to the earlier overthrow of Jericho in Joshua’s day. The two-furlong pool belongs to the account of Casphin’s capture. These roles do not place that pool at the earlier city. -/
theorem pool (siege : Talmud.Person → Catalog.Entry → Prop)
    (recalls : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (poolWidth : Catalog.Entry → Nat)
    (current : siege Catalog.machabeus Catalog.casphin)
    (prayer : recalls Catalog.machabeus Catalog.jericho Catalog.joshua)
    (water : poolWidth Catalog.casphin = 2) :
    ∃ p c d, siege p c ∧ recalls p d Catalog.joshua ∧ c ≠ d ∧ poolWidth c = 2 := by
  exact ⟨_,_,_,current,prayer,by decide,water⟩

/-! 2Ma.12.17 2Ma.12.18 2Ma.12.19 2Ma.12.20 | tubianites judah characa timotheus-captive dositheus-captain machabeus sosipater-captain | How can the captains strike a garrison when Timotheus is absent?
The march reaches the Jewish Tubianites at Characa. Timotheus has left troops behind. Dositheus and Sosipater, captains with Judas, attack them. The departure of the commander and the presence of his garrison are simultaneously possible. -/
theorem absent (community : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (present leftTroops : Talmud.Person → Catalog.Entry → Prop)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (arrival : community Catalog.tubianites Catalog.judah Catalog.characa)
    (absence : ¬ present Catalog.«timotheus-captive» Catalog.characa)
    (post : leftTroops Catalog.«timotheus-captive» Catalog.characa)
    (officers : serves Catalog.«dositheus-captain» Catalog.machabeus ∧ serves Catalog.«sosipater-captain» Catalog.machabeus) :
    ∃ c p, community Catalog.tubianites Catalog.judah c ∧ (serves Catalog.«dositheus-captain» p ∧ serves Catalog.«sosipater-captain» p) ∧ ¬ ∀ k, leftTroops k c → present k c := by
  exact ⟨_,_,arrival,officers,fun h => absence (h _ post)⟩

/-! 2Ma.12.20 2Ma.12.21 2Ma.12.22 2Ma.12.23 | machabeus timotheus-captive carnion | How large is the opposing infantry relative to the bands formed by Judas?
Timotheus sends the families and baggage to Carnion before the first band comes into sight. The flight and the reported thirty thousand deaths follow. Against six thousand with Judas the opposing foot alone number twenty times as many. The cavalry are additional. -/
theorem bands (bands foot horse : Talmud.Person → Nat)
    (sheltersAt : Talmud.Person → Catalog.Entry → Prop)
    (forces : bands Catalog.machabeus = 6000 ∧ foot Catalog.«timotheus-captive» = 120000 ∧ horse Catalog.«timotheus-captive» = 2500)
    (fort : sheltersAt Catalog.«timotheus-captive» Catalog.carnion) :
    ∃ p, sheltersAt p Catalog.carnion ∧ foot p = 20 * bands Catalog.machabeus ∧ 20 * bands Catalog.machabeus < foot p + horse p := by
  exact ⟨_,fort,by omega,by omega⟩

/-! 2Ma.12.24 2Ma.12.25 2Ma.10.37 | dositheus-captain timotheus-captive sosipater-captain judah timotheus-gazara | Why keep the Timotheus released here distinct in the index from the earlier death report?
The band of Dositheus and Sosipater releases a captive after his pledge to restore Jewish relatives. The earlier Gazara account reports a death. If the reports are read in sequence and the dead cannot subsequently be released alive, their subjects cannot be equated under that reading. The two keys leave historical reconciliation open. -/
theorem captive (holds : Talmud.Person → Talmud.Person → Prop)
    (pledged : Talmud.Person → Talmud.Person → Prop)
    (earlierDead releasedAlive : Talmud.Person → Prop)
    (captors : holds Catalog.«dositheus-captain» Catalog.«timotheus-captive» ∧ holds Catalog.«sosipater-captain» Catalog.«timotheus-captive»)
    (terms : pledged Catalog.«timotheus-captive» Catalog.judah ∧ releasedAlive Catalog.«timotheus-captive»)
    (death : earlierDead Catalog.«timotheus-gazara»)
    (sequence : ∀ p, earlierDead p → ¬ releasedAlive p) :
    ∃ a b, (holds Catalog.«dositheus-captain» a ∧ holds Catalog.«sosipater-captain» a) ∧ (pledged a Catalog.judah ∧ releasedAlive a) ∧ earlierDead b ∧ a ≠ b := by
  exact ⟨_,_,captors,terms,death,fun h => sequence _ death (h ▸ terms.2)⟩

/-! 2Ma.12.26 2Ma.12.27 2Ma.12.28 2Ma.12.29 2Ma.12.30 2Ma.12.31 | machabeus carnion ephron-town scythopolis jerusalem judah scythopolitans | Why does the visit to Scythopolis end differently from the two preceding assaults?
Judas attacks Carnion and Ephron, each with a reported twenty-five thousand killed. At Scythopolis, six hundred furlongs from Jerusalem, local Jews testify to the kindness of the Scythopolitans. Thanks and a request for continued friendship follow. Equal tolls at the first two sites leave the testimony at the third distinct. -/
theorem testimony (loss : Talmud.Person → Catalog.Entry → Nat)
    (testifies : Talmud.Person → Catalog.Entry → Prop)
    (distance : Catalog.Entry → Catalog.Entry → Nat)
    (first : loss Catalog.machabeus Catalog.carnion = 25000)
    (second : loss Catalog.machabeus Catalog.«ephron-town» = 25000)
    (visit : distance Catalog.scythopolis Catalog.jerusalem = 600)
    (report : testifies Catalog.judah Catalog.scythopolitans) :
    ∃ c, distance c Catalog.jerusalem = 600 ∧ c ∉ [Catalog.carnion,Catalog.«ephron-town»] ∧ testifies Catalog.judah Catalog.scythopolitans ∧ loss Catalog.machabeus Catalog.carnion = loss Catalog.machabeus Catalog.«ephron-town» := by
  exact ⟨_,visit,by decide,report,by omega⟩

/-! 2Ma.12.32 2Ma.12.33 2Ma.12.34 2Ma.12.35 | gorgias idumea judah dositheus-horseman bacenor thracians mareshah | Does taking hold of Gorgias ensure his capture?
After Pentecost the force meets Gorgias of Idumea, with losses among the Jews. Dositheus of Bacenor’s band takes hold of him. A Thracian horseman intervenes and Gorgias escapes to Maresa. Contact falls short of secure custody. The directory retains the rider’s own designation. -/
theorem horseman (governs escapes : Talmud.Person → Catalog.Entry → Prop)
    (band seizes fights : Talmud.Person → Talmud.Person → Prop)
    (rescuedBy : Talmud.Person → Catalog.Entry → Prop)
    (enemy : governs Catalog.gorgias Catalog.idumea ∧ fights Catalog.gorgias Catalog.judah)
    (attack : band Catalog.«dositheus-horseman» Catalog.bacenor ∧ seizes Catalog.«dositheus-horseman» Catalog.gorgias)
    (relief : rescuedBy Catalog.gorgias Catalog.thracians ∧ escapes Catalog.gorgias Catalog.mareshah) :
    ∃ a b, (governs a Catalog.idumea ∧ fights a Catalog.judah) ∧ (band b Catalog.bacenor ∧ seizes b a) ∧ rescuedBy a Catalog.thracians ∧ escapes a Catalog.mareshah := by
  exact ⟨_,_,enemy,attack,relief⟩

/-! 2Ma.12.36 2Ma.12.37 2Ma.12.38 2Ma.12.39 2Ma.12.40 2Ma.12.41 | machabeus esdrin gorgias adullam judah jabneel | When are the prohibited objects associated with Jamnia found?
As the men with Esdrin tire, Judas calls for help and routs the soldiers of Gorgias. The army observes the sabbath at Odollam. The search for the dead on the following day brings to light objects from Jamnia prohibited to the Jews. The discovery comes after the rout and rest. -/
theorem discovery (helps routs : Talmud.Person → Talmud.Person → Prop)
    (rest : Talmud.Person → Catalog.Entry → Nat)
    (finds : Talmud.Person → Catalog.Entry → Nat)
    (battle : Nat)
    (action : helps Catalog.machabeus Catalog.esdrin ∧ routs Catalog.machabeus Catalog.gorgias)
    (earlier : battle < rest Catalog.machabeus Catalog.adullam)
    (later : finds Catalog.judah Catalog.jabneel = rest Catalog.machabeus Catalog.adullam + 1) :
    ∃ p, (helps p Catalog.esdrin ∧ routs p Catalog.gorgias) ∧ battle + 2 ≤ finds Catalog.judah Catalog.jabneel := by
  exact ⟨_,action,by omega⟩

/-! 2Ma.12.41 2Ma.12.42 2Ma.12.43 2Ma.12.44 2Ma.12.45 2Ma.12.46 | machabeus jerusalem | What premise about resurrection does the narrator use to interpret the collection for the dead?
Judas urges restraint from sin and sends twelve thousand drachms to Jerusalem for an offering. The narrator reasons that without hope of resurrection prayer for the dead would be vain and judges the prayer worthwhile. Those two premises entail the presence of that hope in the argument. -/
theorem prayer (sends : Talmud.Person → Catalog.Entry → Nat)
    (hope vain : Prop)
    (collection : sends Catalog.machabeus Catalog.jerusalem = 12000)
    (reason : ¬ hope → vain)
    (assessment : ¬ vain) : ∃ p c, sends p c = 12000 ∧ hope := by
  exact ⟨_,_,collection,Classical.byContradiction (fun n => assessment (reason n))⟩

/-! 2Ma.13.1 2Ma.13.2 2Ma.13.3 2Ma.13.4 | machabeus antiochus-eupator judea menelaus lysias-regent | How does Menelaus’s purpose in joining the expedition compare with the decision about him?
Judas hears of Eupator’s advance on Judea with Lysias in year 149. Menelaus joins in hope of rule. Instead, after the regent’s accusation, the king orders his execution. Joining a king and seeking promotion from him do not exclude a sentence from that same king. -/
theorem expectations (hears : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (joins seeksRuleFrom accuses sentences : Talmud.Person → Talmud.Person → Prop)
    (news : hears Catalog.machabeus Catalog.«antiochus-eupator» Catalog.judea)
    (aim : joins Catalog.menelaus Catalog.«antiochus-eupator» ∧ seeksRuleFrom Catalog.menelaus Catalog.«antiochus-eupator»)
    (charge : accuses Catalog.«lysias-regent» Catalog.menelaus)
    (order : sentences Catalog.«antiochus-eupator» Catalog.menelaus) :
    ∃ k p, hears Catalog.machabeus k Catalog.judea ∧ (joins p k ∧ seeksRuleFrom p k) ∧ accuses Catalog.«lysias-regent» p ∧ sentences k p := by
  exact ⟨_,_,news,aim,charge,order⟩

/-! 2Ma.13.4 2Ma.13.5 2Ma.13.6 2Ma.13.7 2Ma.13.8 | menelaus | What correspondence does the narrator draw between the offence and the death?
The description of a fifty-cubit tower and surrounding ashes explains the mode of execution. The author recalls offences against the altar with its consecrated fire and ashes. The same material enters the comparison without requiring the two deposits of ashes to be physically identical. -/
theorem ashes (offence death : Talmud.Person → Nat → Prop)
    (ash : Nat → Prop)
    (altar tower : Nat)
    (first : offence Catalog.menelaus altar ∧ ash altar)
    (second : death Catalog.menelaus tower ∧ ash tower) :
    ∃ p a b, offence p a ∧ death p b ∧ ash a ∧ ash b := by
  exact ⟨_,_,_,first.1,second.1,first.2,second.2⟩

/-! 2Ma.13.9 2Ma.13.10 2Ma.13.11 2Ma.13.12 2Ma.13.13 2Ma.13.14 | judah machabeus modin-ma judea | Why can a period of fasting precede the decision to move before the invader enters?
The threat against the Jews prompts prayer day and night for law, land and temple. Judas calls for readiness after three days. The elders decide to go out before the army enters Judea and place their force near Modin. As a plan, the dates require room for all three days before the intended limit. -/
theorem beforeEntry (begins : Talmud.Person → Nat)
    (ready : Talmud.Person → Nat)
    (position entry : Catalog.Entry → Nat)
    (fast : begins Catalog.judah + 3 ≤ ready Catalog.machabeus)
    (preparation : ready Catalog.machabeus ≤ position Catalog.«modin-ma»)
    (plan : position Catalog.«modin-ma» < entry Catalog.judea) :
    begins Catalog.judah + 3 < entry Catalog.judea := by
  omega

/-! 2Ma.13.2 2Ma.13.14 2Ma.13.15 2Ma.13.16 2Ma.13.17 | modin-ma | What remains of the reported elephant count after the night attack?
The force near Modin attacks the royal quarter by night, kills four thousand men and the largest elephant with its riders and withdraws at daybreak. From an initial twenty-two elephants, the one specified loss leaves at most twenty-one, allowing for further unreported losses. -/
theorem night (camp : Catalog.Entry → Prop)
    (start lost remaining : Nat)
    (place : camp Catalog.«modin-ma»)
    (first : start = 22)
    (one : 1 ≤ lost)
    (split : lost + remaining = start) :
    ∃ c, camp c ∧ remaining ≤ 21 ∧ (remaining = 21 ↔ lost = 1) := by
  exact ⟨_,place,by omega,by omega⟩

/-! 2Ma.13.18 2Ma.13.19 2Ma.13.20 2Ma.13.21 2Ma.13.22 | machabeus beth-zur rhodocus-ma judah | Does membership in the defending army rule out disclosure to the enemy?
The king fails to take Bethsura, Judas sends supplies and the king subsequently exchanges pledges. Rhodocus belongs to the Jewish force yet discloses secrets and is imprisoned. The account itself supplies an exception to a universal claim about loyalty. -/
theorem trust (supplies : Talmud.Person → Catalog.Entry → Prop)
    (memberOf : Talmud.Person → Talmud.Person → Prop)
    (informs detained : Talmud.Person → Prop)
    (aid : supplies Catalog.machabeus Catalog.«beth-zur»)
    (post : memberOf Catalog.«rhodocus-ma» Catalog.judah)
    (act : informs Catalog.«rhodocus-ma» ∧ detained Catalog.«rhodocus-ma») :
    ∃ c, supplies Catalog.machabeus c ∧ ¬ ∀ p, memberOf p Catalog.judah → detained p → ¬ informs p := by
  exact ⟨_,aid,fun h => h _ post act.2 act.1⟩

/-! 2Ma.13.23 2Ma.13.24 2Ma.13.25 2Ma.13.26 | philip-regent antioch judah machabeus acco cerrenians lysias-regent | Does reconciliation with the Jews imply immediate approval at Ptolemais?
The king loses to Judas and hears of Philip’s revolt at Antioch. Terms with the Jews and the appointment of Judas from Ptolemais to the Cerrenians follow. People in Ptolemais object until Lysias intervenes and returns to Antioch. The treaty and an initial local objection are both reported. -/
theorem settlement (rises returns : Talmud.Person → Catalog.Entry → Prop)
    (settlement : Talmud.Person → Prop)
    (appointed : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (objects : Catalog.Entry → Prop)
    (news : rises Catalog.«philip-regent» Catalog.antioch)
    (agreement : settlement Catalog.judah)
    (office : appointed Catalog.machabeus Catalog.acco Catalog.cerrenians)
    (resistance : objects Catalog.acco)
    (home : returns Catalog.«lysias-regent» Catalog.antioch) :
    ∃ c d, rises Catalog.«philip-regent» d ∧ appointed Catalog.machabeus c Catalog.cerrenians ∧ returns Catalog.«lysias-regent» d ∧ ¬ (settlement Catalog.judah → ¬ objects c) := by
  exact ⟨_,_,news,office,home,fun h => h agreement resistance⟩

/-! 2Ma.14.1 2Ma.14.2 2Ma.14.3 2Ma.14.4 | demetrius-seleucus seleucus machabeus tripolis antiochus-eupator lysias-regent alcimus | Which Demetrius comes with a navy by the haven of Tripolis?
Judas hears of the arrival of the son of Seleucus and the capture of territory against Antiochus and Lysias. Alcimus, excluded from the altar, presents gifts to Demetrius in year 150. The naval arrival and the audience are attributed to the same claimant. -/
theorem navy (son hearsOf opposes : Talmud.Person → Talmud.Person → Prop)
    (navy : Talmud.Person → Catalog.Entry → Prop)
    (gifts : Talmud.Person → Talmud.Person → Nat)
    (family : son Catalog.«demetrius-seleucus» Catalog.seleucus)
    (news : hearsOf Catalog.machabeus Catalog.«demetrius-seleucus» ∧ navy Catalog.«demetrius-seleucus» Catalog.tripolis)
    (campaign : opposes Catalog.«demetrius-seleucus» Catalog.«antiochus-eupator» ∧ opposes Catalog.«demetrius-seleucus» Catalog.«lysias-regent»)
    (audience : gifts Catalog.alcimus Catalog.«demetrius-seleucus» = 150) :
    ∃ k, son k Catalog.seleucus ∧ (hearsOf Catalog.machabeus k ∧ navy k Catalog.tripolis) ∧ (opposes k Catalog.«antiochus-eupator» ∧ opposes k Catalog.«lysias-regent») ∧ gifts Catalog.alcimus k = 150 := by
  exact ⟨_,family,news,campaign,audience⟩

/-! 2Ma.14.4 2Ma.14.5 2Ma.14.6 2Ma.14.7 2Ma.14.8 2Ma.14.9 2Ma.14.10 2Ma.14.11 2Ma.14.23 2Ma.14.24 2Ma.14.25 | alcimus assideans judah demetrius-seleucus machabeus nicanor-ma | How far does the claim that peace is impossible while Judas lives reach?
Asked by Demetrius about the Jews, Alcimus accuses the Assideans led by Judas and appeals for action. He says quiet is impossible while Judas lives. Later Judas lives quietly with Nicanor. This disproves a reading excluding every instance of local quiet. It leaves the separate question of a realm-wide peace open. -/
theorem allegation (accuses : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (appealsTo : Talmud.Person → Talmud.Person → Prop)
    (leader : Talmud.Person → Catalog.Entry → Prop)
    (quietWith : Talmud.Person → Talmud.Person → Prop)
    (charge : accuses Catalog.alcimus Catalog.assideans Catalog.judah)
    (king : appealsTo Catalog.alcimus Catalog.«demetrius-seleucus»)
    (role : leader Catalog.machabeus Catalog.assideans)
    (later : quietWith Catalog.machabeus Catalog.«nicanor-ma») :
    ∃ a g, accuses a g Catalog.judah ∧ appealsTo a Catalog.«demetrius-seleucus» ∧ ¬ ∀ p, leader p g → ∀ q, ¬ quietWith p q := by
  exact ⟨_,_,charge,king,fun h => h _ role _ later⟩

/-! 2Ma.14.11 2Ma.14.12 2Ma.14.13 2Ma.14.14 2Ma.14.15 2Ma.14.16 2Ma.14.17 2Ma.14.18 | demetrius-seleucus nicanor-ma judea machabeus alcimus judah dessau simon-thasi | Who is to be taken and who is to gain the office under the king’s orders?
Demetrius sends Nicanor to Judea to take Judas, disperse his company and appoint Alcimus. The Jews pray and move to Dessau. Simon’s clash with Nicanor and the latter’s fear precede negotiations. The order has different objects for capture and appointment. -/
theorem commission (sends : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (take appoint fight : Talmud.Person → Talmud.Person → Prop)
    (moves : Talmud.Person → Catalog.Entry → Prop)
    (charge : sends Catalog.«demetrius-seleucus» Catalog.«nicanor-ma» Catalog.judea)
    (terms : take Catalog.«nicanor-ma» Catalog.machabeus ∧ appoint Catalog.«nicanor-ma» Catalog.alcimus)
    (response : moves Catalog.judah Catalog.dessau)
    (clash : fight Catalog.«simon-thasi» Catalog.«nicanor-ma») :
    ∃ p a b, sends Catalog.«demetrius-seleucus» p Catalog.judea ∧ (take p a ∧ appoint p b) ∧ a ≠ b ∧ moves Catalog.judah Catalog.dessau ∧ fight Catalog.«simon-thasi» p := by
  exact ⟨_,_,_,charge,terms,by decide,response,clash⟩

/-! 2Ma.14.18 2Ma.14.19 2Ma.14.20 2Ma.14.21 2Ma.14.22 2Ma.14.23 2Ma.14.24 2Ma.14.25 | nicanor-ma posidonius theodotius matthias-envoy machabeus jerusalem | Is preparation against betrayal incompatible with a successful conference?
Nicanor sends Posidonius, Theodotius and Matthias to offer pledges. Agreement and preparation of seats follow. Judas stations men as a precaution. The conference succeeds and Nicanor remains in Jerusalem on friendly terms. Preparations against risk coexist with friendship. -/
theorem conference (sends friends : Talmud.Person → Talmud.Person → Prop)
    (guards : Talmud.Person → Prop)
    (stays : Talmud.Person → Catalog.Entry → Prop)
    (three : sends Catalog.«nicanor-ma» Catalog.posidonius ∧ sends Catalog.«nicanor-ma» Catalog.theodotius ∧ sends Catalog.«nicanor-ma» Catalog.«matthias-envoy»)
    (precaution : guards Catalog.machabeus)
    (city : stays Catalog.«nicanor-ma» Catalog.jerusalem)
    (peace : friends Catalog.«nicanor-ma» Catalog.machabeus) :
    ∃ p, (sends p Catalog.posidonius ∧ sends p Catalog.theodotius ∧ sends p Catalog.«matthias-envoy») ∧ stays p Catalog.jerusalem ∧ ¬ ∀ q, guards q → ¬ friends p q := by
  exact ⟨_,three,city,fun h => h _ precaution peace⟩

/-! 2Ma.14.26 2Ma.14.27 2Ma.14.28 2Ma.14.29 2Ma.14.30 | alcimus demetrius-seleucus nicanor-ma machabeus antioch | What comes between Alcimus’s accusation and Judas’s withdrawal?
Alcimus reports to Demetrius a supposed plan to make Judas successor to Nicanor. The king orders Nicanor to send Judas captive to Antioch. Nicanor reluctantly seeks an opportunity and Judas notices the changed behaviour and hides. The report thus precedes concealment even without proof of the alleged plan. -/
theorem changedOrders (reports : Talmud.Person → Talmud.Person → Nat)
    (orders : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (hides : Talmud.Person → Talmud.Person → Nat)
    (letter : reports Catalog.alcimus Catalog.«demetrius-seleucus» < orders Catalog.«nicanor-ma» Catalog.machabeus Catalog.antioch)
    (change : orders Catalog.«nicanor-ma» Catalog.machabeus Catalog.antioch < hides Catalog.machabeus Catalog.«nicanor-ma») :
    reports Catalog.alcimus Catalog.«demetrius-seleucus» + 2 ≤ hides Catalog.machabeus Catalog.«nicanor-ma» := by
  omega

/-! 2Ma.14.30 2Ma.14.31 2Ma.14.32 2Ma.14.33 2Ma.14.34 2Ma.14.35 2Ma.14.36 | machabeus nicanor-ma bacchus | What does the threat against the newly cleansed temple depend upon?
After Judas hides, the priests deny knowledge of his whereabouts. Nicanor threatens destruction of the temple and altar and dedication to Bacchus unless they deliver Judas. The priests ask that the house be preserved. Even the stated threat does not show that it was carried out. -/
theorem ultimatum (delivers : Talmud.Person → Prop)
    (threatens : Talmud.Person → Catalog.Entry → Prop)
    (threat : ¬ delivers Catalog.machabeus → threatens Catalog.«nicanor-ma» Catalog.bacchus)
    (hidden : ¬ delivers Catalog.machabeus) :
    threatens Catalog.«nicanor-ma» Catalog.bacchus ∧ ∃ carriedOut : Talmud.Person → Catalog.Entry → Prop, ¬ carriedOut Catalog.«nicanor-ma» Catalog.bacchus := by
  exact ⟨threat hidden,fun _ _ => False,id⟩

/-! 2Ma.14.37 2Ma.14.38 2Ma.14.39 2Ma.14.40 | razias-ma jerusalem judah nicanor-ma | What does the title given to Razias explain about Nicanor’s purpose?
Razias is an elder of Jerusalem, called father of the Jews for his affection and praised for fidelity. Nicanor sends five hundred to seize him, intending harm to the wider people. The honorific links the individual targeted to the community the action is meant to injure. -/
theorem elder (elder : Talmud.Person → Catalog.Entry → Prop)
    (calledFather intendsHarm : Talmud.Person → Talmud.Person → Prop)
    (sendsAfter : Talmud.Person → Talmud.Person → Nat)
    (place : elder Catalog.«razias-ma» Catalog.jerusalem)
    (name : calledFather Catalog.«razias-ma» Catalog.judah)
    (purpose : intendsHarm Catalog.«nicanor-ma» Catalog.judah)
    (troops : sendsAfter Catalog.«nicanor-ma» Catalog.«razias-ma» = 500) :
    ∃ p q h, elder p Catalog.jerusalem ∧ calledFather p h ∧ intendsHarm q h ∧ sendsAfter q p = 500 := by
  exact ⟨_,_,_,place,name,purpose,troops⟩

/-! 2Ma.14.37 2Ma.14.41 2Ma.14.42 2Ma.14.43 2Ma.14.44 2Ma.14.45 2Ma.14.46 | razias-ma | Why can the final appeal of Razias be placed after the first attempt to seize him?
The crowd forces its way in. The narrator distinguishes the first injury from the later report that Razias is still breathing, then records an appeal to the Lord of life before his death. The order excludes treating the first injury as the moment of death. -/
theorem lastAppeal (firstInjury stillAlive prayer death : Talmud.Person → Nat)
    (afterInjury : firstInjury Catalog.«razias-ma» < stillAlive Catalog.«razias-ma»)
    (appeal : stillAlive Catalog.«razias-ma» ≤ prayer Catalog.«razias-ma»)
    (last : prayer Catalog.«razias-ma» < death Catalog.«razias-ma») :
    firstInjury Catalog.«razias-ma» < prayer Catalog.«razias-ma» ∧ stillAlive Catalog.«razias-ma» < death Catalog.«razias-ma» := by
  omega

/-! 2Ma.15.1 2Ma.15.2 2Ma.15.3 2Ma.15.4 2Ma.15.5 | nicanor-ma machabeus samaria judah | What issue does the protest over the proposed attack on the sabbath raise?
Learning that Judas is in Samaria, Nicanor plans a sabbath attack. Jews compelled to follow him invoke the command to observe the seventh day. Nicanor asserts earthly authority to order arms. If taking arms for this attack violates the day, the two requirements cannot both be met in that instance. -/
theorem commands (plansAgainst : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (protests : Talmud.Person → Prop)
    (observes attacks : Prop)
    (design : plansAgainst Catalog.«nicanor-ma» Catalog.machabeus Catalog.samaria)
    (appeal : protests Catalog.judah)
    (conflict : attacks → ¬ observes) :
    ∃ p, plansAgainst p Catalog.machabeus Catalog.samaria ∧ protests Catalog.judah ∧ ¬ (observes ∧ attacks) := by
  exact ⟨_,design,appeal,fun h => conflict h.2 h.1⟩

/-! 2Ma.15.6 2Ma.15.7 2Ma.15.8 2Ma.15.9 2Ma.15.10 2Ma.15.11 2Ma.15.28 | nicanor-ma machabeus | Does planning a victory monument show that Nicanor will win?
Nicanor considers a monument for his victory over Judas. Judas recalls earlier help, the law and prophets, past battles and broken oaths, and tells a dream. News at the close of the battle concerns Nicanor’s death. A planned monument therefore cannot guarantee the planner’s survival. -/
theorem prediction (plansOver : Talmud.Person → Talmud.Person → Prop)
    (encourages dies : Talmud.Person → Prop)
    (boast : plansOver Catalog.«nicanor-ma» Catalog.machabeus)
    (appeal : encourages Catalog.machabeus)
    (outcome : dies Catalog.«nicanor-ma») :
    ¬ ∀ a b, plansOver a b → encourages b → ¬ dies a := by
  exact fun h => h _ _ boast appeal outcome

/-! 2Ma.15.11 2Ma.15.12 2Ma.15.13 2Ma.15.14 2Ma.15.15 2Ma.15.16 | onias-temple judah jeremiah israel machabeus | Who describes the prophet and who hands over the sword in the dream?
Onias prays for the Jews and identifies Jeremias as one who prays for Israel and the holy city. Jeremias then presents the golden sword to Judas. Tracking the two speech roles keeps the introduction separate from the presentation within the dream. -/
theorem dream (praysFor introduces givesSword : Talmud.Person → Talmud.Person → Prop)
    (opening : praysFor Catalog.«onias-temple» Catalog.judah)
    (identifies : introduces Catalog.«onias-temple» Catalog.jeremiah)
    (prayer : praysFor Catalog.jeremiah Catalog.israel)
    (gift : givesSword Catalog.jeremiah Catalog.machabeus) :
    ∃ a b c, [a,b,c].Nodup ∧ praysFor a Catalog.judah ∧ introduces a b ∧ praysFor b Catalog.israel ∧ givesSword b c := by
  exact ⟨_,_,_,by decide,opening,identifies,prayer,gift⟩

/-! 2Ma.15.17 2Ma.15.18 2Ma.15.19 2Ma.15.20 2Ma.15.21 | machabeus | Does describing the temple as the greatest concern exclude anxiety about relatives?
Judas’s speech resolves the men to fight. Concern for the holy place outranks concern for relatives, and those in the city fear for the fighters. The comparison permits a positive degree of concern for both even as the commander turns to prayer in sight of the opposing force. -/
theorem concern (prays : Talmud.Person → Prop)
    (appeal : prays Catalog.machabeus) :
    ∃ p, prays p ∧ ∃ family temple : Nat, 0 < family ∧ family < temple := by
  exact ⟨_,appeal,1,2,by decide⟩

/-! 2Ma.15.21 2Ma.15.22 2Ma.15.23 2Ma.15.24 2Ma.8.19 | machabeus hezekiah judah sennacherib | Which number is repeated in the earlier exhortation and in the final prayer?
The final prayer recalls the time of Ezechias king of Juda and the loss of 185,000 in Sennacherib’s army. The earlier speech cites the same number. The petition for another angel asks for help in the present danger without assigning that count to the coming battle. -/
theorem sameNumber (prays : Talmud.Person → Prop)
    (reigns : Talmud.Person → Talmud.Person → Prop)
    (early later : Talmud.Person → Nat)
    (appeal : prays Catalog.machabeus)
    (king : reigns Catalog.hezekiah Catalog.judah)
    (figures : early Catalog.sennacherib = 185000 ∧ later Catalog.sennacherib = 185000) :
    ∃ p k, prays p ∧ reigns k Catalog.judah ∧ early Catalog.sennacherib = later Catalog.sennacherib := by
  exact ⟨_,_,appeal,king,by omega⟩

/-! 2Ma.15.25 2Ma.15.26 2Ma.15.27 2Ma.15.28 2Ma.15.29 | nicanor-ma machabeus | Does the account describe prayer as stopping once the fighting begins?
Nicanor’s side advances with trumpets and songs. Judas and his people fight with their hands while praying in their hearts. They learn of Nicanor’s death after the engagement. The overlap in the description rules out any universal separation of the two activities. -/
theorem hands (advances dies : Talmud.Person → Prop)
    (fights prays : Talmud.Person → Nat → Prop)
    (start : advances Catalog.«nicanor-ma»)
    (both : ∃ t, fights Catalog.machabeus t ∧ prays Catalog.machabeus t)
    (result : dies Catalog.«nicanor-ma») :
    ∃ p, advances p ∧ dies p ∧ ¬ ∀ t, fights Catalog.machabeus t → ¬ prays Catalog.machabeus t := by
  obtain ⟨t,f,h⟩ := both
  exact ⟨_,start,result,fun u => u t f h⟩

/-! 2Ma.15.30 2Ma.15.31 2Ma.15.32 2Ma.15.33 2Ma.15.34 2Ma.15.35 2Ma.14.32 2Ma.14.33 2Ma.14.34 2Ma.14.35 2Ma.14.36 | machabeus nicanor-ma jerusalem | How does the display at Jerusalem refer back to the earlier threat?
Judas orders the remains of Nicanor brought to Jerusalem. The narrative explicitly connects the hand displayed opposite the temple to the hand extended in the earlier threat. The separate display at the castle is called a sign of help. The threat and the later thanksgiving concern the same sanctuary. -/
theorem sign (brings : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (threat display : Talmud.Person → Catalog.Entry → Nat)
    (place : brings Catalog.machabeus Catalog.«nicanor-ma» Catalog.jerusalem)
    (sequence : threat Catalog.«nicanor-ma» Catalog.jerusalem < display Catalog.«nicanor-ma» Catalog.jerusalem) :
    ∃ p c, brings Catalog.machabeus p c ∧ threat p c ≠ display p c := by
  exact ⟨_,_,place,Nat.ne_of_lt sequence⟩

/-! 2Ma.15.36 2Ma.15.37 2Ma.15.38 1Ma.7.43 1Ma.7.49 | nicanor-ma adar aramaic mordecai hebrews | What date for Mardochias’s day follows from the two notices about Nicanor?
Both accounts give the thirteenth of Adar for the observance following Nicanor’s defeat. The Syrian designation in the second account places it immediately before Mardochias’s day. With consecutive day numbers in the same month the latter is the fourteenth. The narrator closes with the Hebrews holding the city. -/
theorem eve (one two feast : Talmud.Person → Catalog.Entry → Nat)
    (designation : Catalog.Entry → Prop)
    (holds : Catalog.Entry → Prop)
    (first : one Catalog.«nicanor-ma» Catalog.adar = 13)
    (second : two Catalog.«nicanor-ma» Catalog.adar = 13)
    (language : designation Catalog.aramaic)
    (eve : two Catalog.«nicanor-ma» Catalog.adar + 1 = feast Catalog.mordecai Catalog.adar)
    (city : holds Catalog.hebrews) :
    ∃ g, holds g ∧ designation Catalog.aramaic ∧ one Catalog.«nicanor-ma» Catalog.adar = two Catalog.«nicanor-ma» Catalog.adar ∧ feast Catalog.mordecai Catalog.adar = 14 := by
  exact ⟨_,city,language,by omega,by omega⟩

/-! 2Ma.15.38 2Ma.15.39 2Ma.15.40 |  | What is the water comparison doing at the close of the abridgment?
Having concluded the history, the writer asks indulgence and compares uniform speech with always drinking one beverage. A sequence containing a time for wine and a time for water is neither all wine nor all water. The comparison concerns variety in the telling. -/
theorem alternation (wine : Nat → Bool)
    (one : ∃ t, wine t = true)
    (other : ∃ t, wine t = false) :
    (¬ ∀ t, wine t = true) ∧ (¬ ∀ t, wine t = false) ∧ ∃ i j, i ≠ j ∧ wine i ≠ wine j := by
  obtain ⟨i,a⟩ := one
  obtain ⟨j,b⟩ := other
  exact ⟨by grind,by grind,i,j,by grind,by grind⟩

end Bible.MachabeesPeace
