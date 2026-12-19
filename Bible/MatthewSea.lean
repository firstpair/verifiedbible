import Bible.Catalog

namespace Bible.MatthewSea

/-! Mat.14.1 Mat.14.2 Mat.14.3 Mat.14.4 Mat.14.5 Mrk.6.17 | herod jesus john herodias philip-g5376h | Whom does the tetrarch identify when he hears the report of Jesus?
Herod proposes that John has risen. The explanation recalls John’s imprisonment over Herodias, his brother’s wife. Mark 6:17 supplies the name Philip. The account also mentions Herod’s fear of the crowd. A reported identification need not collapse the separate directory entries for the speaker, the man reported and the imprisoned prophet. -/
theorem report (thinks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (prison wife : Talmud.Person → Talmud.Person → Prop)
    (report : thinks Catalog.herod Catalog.jesus Catalog.john)
    (history : prison Catalog.herod Catalog.john ∧ wife Catalog.herodias Catalog.«philip-g5376h») :
    ∃ p q, thinks Catalog.herod p q ∧ prison Catalog.herod q ∧ p ≠ q ∧ wife Catalog.herodias Catalog.«philip-g5376h» := by
  exact ⟨_,_,report,history.1,by decide,history.2⟩

/-! Mat.14.6 Mat.14.7 Mat.14.8 Mat.14.9 Mat.14.10 Mat.14.11 Mat.14.12 | herod salome-g2266h herodias john jesus | How do the directions of advice and delivery compare in the account of the feast?
The daughter of Herodias dances and obtains the oath. Her mother instructs her what to ask. The dish passes to the daughter and then to her mother, reversing the course of the advice. John’s disciples bury him and inform Jesus. The directory supplies a name for the daughter, whom Matthew identifies by relationship. -/
theorem daughter (promises advises carries : Talmud.Person → Talmud.Person → Prop)
    (about : Talmud.Person → Talmud.Person → Prop)
    (feast : promises Catalog.herod Catalog.«salome-g2266h»)
    (request : advises Catalog.herodias Catalog.«salome-g2266h»)
    (delivery : carries Catalog.«salome-g2266h» Catalog.herodias)
    (report : about Catalog.john Catalog.jesus) :
    ∃ d m, promises Catalog.herod d ∧ advises m d ∧ carries d m ∧ m ≠ d ∧ about Catalog.john Catalog.jesus := by
  exact ⟨_,_,feast,request,delivery,by decide,report⟩

/-! Mat.14.12 Mat.14.13 Mat.14.14 Mat.14.15 Mat.14.16 | jesus | What connects the report from John’s disciples to the first meal?
Jesus withdraws in a boat after hearing the news. People follow on foot from the cities. His response on seeing them is compassion and healing. By evening the disciples propose dismissal to buy provisions. The command to feed the people there precedes the actual dismissal after the meal. -/
theorem onFoot (hears sails sees commands : Talmud.Person → Nat)
    (evening : Nat)
    (report : hears Catalog.jesus < sails Catalog.jesus)
    (shore : sails Catalog.jesus < sees Catalog.jesus)
    (care : sees Catalog.jesus ≤ evening)
    (meal : evening ≤ commands Catalog.jesus) :
    hears Catalog.jesus < sees Catalog.jesus ∧ sails Catalog.jesus < commands Catalog.jesus := by
  omega

/-! Mat.14.16 Mat.14.17 Mat.14.18 Mat.14.19 Mat.14.20 Mat.14.21 Mat.15.32 Mat.15.33 Mat.15.34 Mat.15.35 Mat.15.36 Mat.15.37 Mat.15.38 | jesus | Which numbers would expose an exchange of the two feeding accounts?
The first meal starts with five loaves and two fish. The second starts with seven loaves and a few fish. Jesus gives the food through the disciples. The men counted differ by one thousand and the baskets by five. Women and children are outside those counts. The unspecified second fish count is kept open. -/
theorem baskets (distributes : Talmud.Person → Prop)
    (disciples : distributes Catalog.jesus) :
    let first := (5,some 2,5000,12)
  let second : Nat × Option Nat × Nat × Nat := (7,none,4000,7)
  distributes Catalog.jesus ∧ first.1 + 2 = second.1 ∧ first.2.1 ≠ second.2.1 ∧
  second.2.2.1 + 1000 = first.2.2.1 ∧ second.2.2.2 + 5 = first.2.2.2 := by
  exact ⟨disciples,rfl,by decide,rfl,rfl⟩

def walk : List (Nat × Talmud.Person × String) :=
  [(22,Catalog.jesus,"dispatch"),(23,Catalog.jesus,"pray"),(25,Catalog.jesus,"walk"),
   (27,Catalog.jesus,"speak"),(28,Catalog.peter,"ask"),(29,Catalog.jesus,"come"),
   (29,Catalog.peter,"leave boat"),(30,Catalog.peter,"call"),(31,Catalog.jesus,"grasp"),
   (32,Catalog.peter,"aboard"),(32,Catalog.jesus,"aboard")]

/-! Mat.14.22 Mat.14.23 Mat.14.24 Mat.14.25 Mat.14.26 Mat.14.27 | jesus | What is the position of the boat while Jesus is alone?
After sending the disciples ahead and dismissing the people, Jesus prays alone on the mountain. The boat is out on the sea with a contrary wind. During the fourth watch he walks towards them. They are frightened before he speaks. The boat’s distress lies between his prayer and approach in the order of narration. -/
theorem separation (distress watch : Nat)
    (wave : distress = 24)
    (night : watch = 4) :
    let actions := walk.take 4
  actions.map (fun x => x.2.1) = [Catalog.jesus,Catalog.jesus,Catalog.jesus,Catalog.jesus] ∧
  (actions.filter (fun x => x.1 < distress)).map (fun x => x.2.2) = ["dispatch","pray"] ∧
  (actions.filter (fun x => distress < x.1)).map (fun x => x.2.2) = ["walk","speak"] ∧ watch = 4 := by
  rw [wave,night]
  decide

/-! Mat.14.27 Mat.14.28 Mat.14.29 Mat.14.30 Mat.14.31 | peter jesus | How do the two requests by Peter differ in their answers?
The first request asks for a command to approach on the water. The reply is verbal and Peter leaves the boat. When the wind frightens him and he begins to sink, he asks to be saved. The immediate answer is the outstretched hand of Jesus. Both requests precede a response in the next verse. -/
theorem voices :
    let requests := walk.filter (fun x => x.2.1 == Catalog.peter && (x.2.2 == "ask" || x.2.2 == "call"))
  let responses := walk.filter (fun x => x.2.1 == Catalog.jesus && (x.2.2 == "come" || x.2.2 == "grasp"))
  requests.map (fun x => x.1 + 1) = responses.map Prod.fst ∧
  (requests.zip responses).map (fun p => (p.1.2.2,p.2.2.2)) = [("ask","come"),("call","grasp")] := by
  decide

/-! Mat.14.22 Mat.14.23 Mat.14.24 Mat.14.25 Mat.14.26 Mat.14.27 Mat.14.28 Mat.14.29 Mat.14.30 Mat.14.31 Mat.14.32 Mat.14.33 | peter jesus | Can the two entries for boarding at verse 32 be read as two successive stops?
The narrative describes Peter and Jesus coming into the boat together. The wind ceases and the occupants worship. The last two rows of the event list are two participants in one verse. Collapsing the repeated verse numbers also joins command and departure at verse 29, while the rescue retains its own position. -/
theorem returnToBoat :
    let boarded := walk.filter (fun x => x.2.2 == "aboard")
  (boarded.map Prod.fst).eraseDups = [32] ∧ boarded.map (fun x => x.2.1) = [Catalog.peter,Catalog.jesus] ∧
  (walk.map Prod.fst).eraseDups = [22,23,25,27,28,29,30,31,32] ∧
  walk[8]? = some (31,Catalog.jesus,"grasp") := by
  decide

/-! Mat.14.34 Mat.14.35 Mat.14.36 | chinnereth | Does the arrival report distinguish being brought from touching the hem?
At Genesar, recognition leads to a regional search for the sick. The concluding universal statement applies to those who touch the hem. Within the landing group, a claim that every person brought was healed follows if everyone brought also touched. The second premise is visible here. -/
theorem genesar (landing : Catalog.Entry → Prop)
    (brought touched healed : Nat → Prop)
    (coast : landing Catalog.chinnereth)
    (allTouch : ∀ p, touched p → healed p) :
    landing Catalog.chinnereth ∧ ((∀ p, brought p → touched p) → ∀ p, brought p → healed p) := by
  grind

/-! Mat.15.1 Mat.15.2 Mat.15.3 Mat.15.4 Mat.15.5 Mat.15.6 | pharisee jerusalem jesus | Which two standards are appealed to in the dispute over washing hands?
The scribes and Pharisees from Jerusalem challenge Jesus over the disciples’ practice before bread. The reply appeals to the command to honour parents and a case where a declaration of gift is used to withhold help. If tradition permits withholding and the command requires help here, compliance with tradition alone cannot imply compliance with the command. -/
theorem washing (challenge : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (tradition honours helps : Prop)
    (objection : challenge Catalog.pharisee Catalog.jerusalem Catalog.jesus)
    (gift : tradition ∧ ¬ helps)
    (command : honours → helps) :
    challenge Catalog.pharisee Catalog.jerusalem Catalog.jesus ∧ ¬ (tradition → honours) := by
  grind

/-! Mat.15.7 Mat.15.8 Mat.15.9 Mat.15.10 Mat.15.11 | isaiah | Why is the contrast between lips and heart relevant to what goes out of the mouth?
The words of Isaias juxtapose verbal honour and a distant heart. Jesus calls the crowd to attend to the direction of what enters and leaves. If genuine worship requires the heart, verbal honour alone does not entail it. -/
theorem lips (quote : Talmud.Person → Prop)
    (lips near worship : Prop)
    (prophecy : quote Catalog.isaiah ∧ lips ∧ ¬ near)
    (requiresHeart : worship → near) : quote Catalog.isaiah ∧ ¬ (lips → worship) := by
  grind

/-! Mat.15.12 Mat.15.13 Mat.15.14 | pharisee | Who falls in the illustration of the blind guide?
After hearing that the Pharisees took offence, Jesus speaks about uprooting a plant and then about blind leadership. The latter comparison has two people in the pit. If either escapes, at least one condition in the stated combination of blindness and guidance is absent. -/
theorem guides (offended : Catalog.Entry → Prop)
    (blindGuide blindFollower leads firstFalls nextFalls : Prop)
    (report : offended Catalog.pharisee)
    (pit : blindGuide ∧ blindFollower ∧ leads → firstFalls ∧ nextFalls) :
    offended Catalog.pharisee ∧ (¬ firstFalls ∨ ¬ nextFalls → ¬ leads ∨ ¬ blindGuide ∨ ¬ blindFollower) := by
  grind

/-! Mat.15.15 Mat.15.16 Mat.15.17 Mat.15.18 Mat.15.19 Mat.15.20 | peter jesus | What does the reply to Peter leave out of the list from the heart?
Peter asks Jesus for the meaning. The answer distinguishes the passage of food through the body from what comes from the heart. Seven examples follow. Eating with unwashed hands is expressly excluded as the source of defilement in this dispute. -/
theorem heart (asks : Talmud.Person → Talmud.Person → Prop)
    (request : asks Catalog.peter Catalog.jesus) :
    let sources := ["evil thoughts","murders","adulteries","fornications","thefts","false testimonies","blasphemies"]
  asks Catalog.peter Catalog.jesus ∧ sources.Nodup ∧ sources.length = 7 ∧ "unwashed hands" ∉ sources := by
  exact ⟨request,by decide,rfl,by decide⟩

/-! Mat.15.21 Mat.15.22 Mat.15.23 Mat.15.24 Mat.15.25 | jesus tyre sidon syrophoenician-mother canaan tyre-daughter david israel | Who asks for mercy, who needs healing, and where does the request occur?
On the coasts of Tyre and Sidon the woman of Canaan appeals to Jesus as son of David. Her daughter is the one in distress. Silence and the appeal to the lost sheep of Israel intervene before the answer. The two roles can be followed separately through the exchange. -/
theorem mother (visits : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (fromPlace : Talmud.Person → Catalog.Entry → Prop)
    (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (title sentTo : Talmud.Person → Talmud.Person → Prop)
    (coast : visits Catalog.jesus Catalog.tyre Catalog.sidon)
    (origin : fromPlace Catalog.«syrophoenician-mother» Catalog.canaan)
    (plea : asks Catalog.«syrophoenician-mother» Catalog.jesus Catalog.«tyre-daughter»)
    (response : title Catalog.jesus Catalog.david ∧ sentTo Catalog.jesus Catalog.israel) :
    ∃ p m d, visits p Catalog.tyre Catalog.sidon ∧ fromPlace m Catalog.canaan ∧ asks m p d ∧ m ≠ d ∧ title p Catalog.david ∧ sentTo p Catalog.israel := by
  exact ⟨_,_,_,coast,origin,plea,by decide,response⟩

/-! Mat.15.25 Mat.15.26 Mat.15.27 Mat.15.28 | jesus syrophoenician-mother tyre-daughter | What distinction in the mother’s reply allows a second recipient?
Taking the children’s bread is one action. Eating crumbs that have fallen is another. In the woman’s reply the latter can occur without the former. Jesus commends her faith and the daughter is cured that hour. Distinguish the person commended from the person healed. -/
theorem crumbs (commends : Talmud.Person → Talmud.Person → Prop)
    (healed : Talmud.Person → Prop)
    (faith : commends Catalog.jesus Catalog.«syrophoenician-mother»)
    (hour : healed Catalog.«tyre-daughter»)
    (onTable fallen : Nat)
    (crumbs : 0 < fallen) :
    ∃ m d, commends Catalog.jesus m ∧ healed d ∧ m ≠ d ∧ ∃ portion, 0 < portion ∧ onTable + portion ≤ onTable + fallen := by
  exact ⟨_,_,faith,hour,by decide,fallen,crumbs,Nat.le_refl _⟩

/-! Mat.15.29 Mat.15.30 Mat.15.31 | jesus chinnereth israel | Which responses are enumerated when the crowd glorifies the God of Israel?
Jesus sits on the mountain near the Sea of Galilee. The crowd brings several classes of people and others besides. The account of their amazement singles out speech, walking and sight. The response list is shorter than the open list of those brought. -/
theorem sea (bySea : Talmud.Person → Catalog.Entry → Prop)
    (glorifyGodOf : Talmud.Person → Prop)
    (place : bySea Catalog.jesus Catalog.chinnereth)
    (praise : glorifyGodOf Catalog.israel) :
    let responses := [("dumb","speak"),("lame","walk"),("blind","see")]
  bySea Catalog.jesus Catalog.chinnereth ∧ glorifyGodOf Catalog.israel ∧ responses.length = 3 ∧ (responses.map Prod.snd).Nodup := by
  exact ⟨place,praise,rfl,by decide⟩

/-! Mat.15.32 Mat.15.33 Mat.15.34 Mat.15.35 Mat.15.36 Mat.15.37 Mat.15.38 Mat.15.39 | jesus magadan | Why does the second departure follow the distribution of food?
After three days Jesus is concerned that the people might faint on their journey. The disciples ask about obtaining bread, report seven loaves and some small fish, and distribute them. The gathering of seven baskets follows the meal and precedes dismissal. Boarding for Magedan follows both. -/
theorem threeDays (stayed loaves baskets feed collect dismiss board : Nat)
    (lands : Talmud.Person → Catalog.Entry → Prop)
    (inventory : stayed = 3 ∧ loaves = 7 ∧ baskets = 7)
    (order : feed < collect ∧ collect < dismiss ∧ dismiss < board)
    (arrival : lands Catalog.jesus Catalog.magadan) :
    stayed = 3 ∧ loaves = baskets ∧ feed < board ∧ collect < board ∧ lands Catalog.jesus Catalog.magadan := by
  exact ⟨by omega,by omega,by omega,by omega,arrival⟩

/-! Mat.15.39 Mrk.8.10 | magadan | What changes across the five editions at the landing after the second feeding?
In English, Latin and Italian Matthew reads Magedan. Russian and Greek give forms of Magdala. All five readings in Mark have forms of Dalmanutha. The directory collects these landings for comparison and keeps the personal name Mary Magdalen separate. A comparison entry does not resolve their geographic identity. -/
theorem landings :
    let readings := [("Magedan","Dalmanutha"),("Magedan","Dalmanutha"),("Magedan","Dalmanuta"),
   ("Магдалинские","Далмануфские"),("μαγδαλα","δαλμανουθα")]
  let destinations := readings.map Prod.fst
  let parallel := readings.map Prod.snd
  destinations.count "Magedan" = 3 ∧ destinations.eraseDups.length = 3 ∧ parallel.eraseDups.length = 4 ∧
  destinations.any parallel.contains = false ∧ Catalog.magadan.kind = Catalog.Kind.place := by
  decide

end Bible.MatthewSea
