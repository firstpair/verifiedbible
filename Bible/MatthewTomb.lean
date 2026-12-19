import Bible.Catalog

namespace Bible.MatthewTomb

/-! Mat.27.1 Mat.27.2 Mat.27.3 Mat.27.4 Mat.27.5 | jesus pilate judas | Does returning the silver undo the handover to Pilate?
By morning Jesus is bound and delivered to Pilate. Judas sees that he has been condemned, brings the thirty pieces back and admits betraying innocent blood. He throws down the money in the temple and departs. The order separates the return of the price from any reversal of the earlier act. -/
theorem silverReturned (handed : Talmud.Person → Talmud.Person → Nat)
    (sees repays amount : Talmud.Person → Nat)
    (delivery : handed Catalog.jesus Catalog.pilate < sees Catalog.judas)
    (remorse : sees Catalog.judas ≤ repays Catalog.judas)
    (sum : amount Catalog.judas = 30) :
    amount Catalog.judas = 30 ∧ ¬ repays Catalog.judas ≤ handed Catalog.jesus Catalog.pilate := by
  exact ⟨sum,by omega⟩

/-! Mat.27.3 Mat.27.5 Mat.27.6 Mat.27.7 Mat.27.8 Mat.27.9 Mat.27.10 Zec.11.12 Zec.11.13 | judas akeldama corban jeremiah israel | Where does Matthew place the money, and what does the parallel in Zacharias share?
The priests exclude the money from the corbona and buy the potter’s field for the burial of strangers. Matthew calls the field Haceldama and explicitly attributes the cited words about the price set by the children of Israel to Jeremias. The Douay text of Zacharias also counts thirty silver pieces. The numerical parallel leaves Matthew’s attribution intact. -/
theorem field (returned : Talmud.Person → Nat)
    (spent : Catalog.Entry → Nat)
    (attribution : Talmud.Person → Talmud.Person → Prop)
    (wages : Nat)
    (sum : returned Catalog.judas = 30)
    (purchase : spent Catalog.akeldama = returned Catalog.judas)
    (treasury : spent Catalog.corban = 0)
    (citation : attribution Catalog.jeremiah Catalog.israel)
    (parallel : wages = 30) :
    attribution Catalog.jeremiah Catalog.israel ∧ spent Catalog.akeldama = wages ∧ spent Catalog.corban ≠ wages := by
  exact ⟨citation,by omega,by omega⟩

/-! Mat.27.11 Mat.27.12 Mat.27.13 Mat.27.14 | jesus judah pilate | Is the silence before Pilate a description of every reply?
Jesus answers the question about the title king of the Jews. He makes no reply to the accusations repeated before Pilate. The governor’s astonishment follows that silence. The same respondent can give a reply in the first exchange and withhold one in the second. -/
theorem questions (title : Talmud.Person → Talmud.Person → Prop)
    (answers : Talmud.Person → Talmud.Person → Nat → Prop)
    (royal : title Catalog.jesus Catalog.judah ∧ answers Catalog.jesus Catalog.pilate 11)
    (silent : ¬ answers Catalog.jesus Catalog.pilate 14) :
    title Catalog.jesus Catalog.judah ∧ (∃ v, answers Catalog.jesus Catalog.pilate v) ∧ ¬ ∀ v, answers Catalog.jesus Catalog.pilate v := by
  exact ⟨royal.1,⟨_,royal.2⟩,fun h => silent (h 14)⟩

/-! Mat.27.15 Mat.27.16 Mat.27.17 Mat.27.18 Mat.27.20 Mat.27.21 Mat.27.22 Mat.27.23 Mat.27.26 | pilate barabbas jesus | What constraint does the custom of releasing one prisoner impose on the two-name choice?
Pilate presents Barabbas and Jesus. Despite knowing the motive behind the delivery, he asks the crowd to choose. They call for Barabbas and demand crucifixion for Jesus. Given a single release, the grant to Barabbas excludes a second simultaneous release for Jesus. -/
theorem choice (releases : Talmud.Person → Talmud.Person → Prop)
    (one : ∀ a b, releases Catalog.pilate a → releases Catalog.pilate b → a = b)
    (answer : releases Catalog.pilate Catalog.barabbas) :
    ¬ releases Catalog.pilate Catalog.jesus := by
  intro other
  exact (by decide : Catalog.barabbas ≠ Catalog.jesus) (one _ _ answer other)

/-! Mat.27.19 Mat.27.20 Mat.27.21 Mat.27.22 Mat.27.23 Mat.27.24 | pilate-wife pilate | Where does the message about the dream fall in the proceedings?
While Pilate is on the judgement seat his wife sends a warning about the just man. Persuasion of the crowd, the renewed question and the washing of hands follow in the narrative. The sender is identified by her relation to Pilate, while her personal name is left open. -/
theorem message (wife : Talmud.Person → Talmud.Person → Prop)
    (message : Talmud.Person → Talmud.Person → Nat)
    (wash : Talmud.Person → Nat)
    (seat : Nat)
    (kin : wife Catalog.«pilate-wife» Catalog.pilate)
    (during : seat ≤ message Catalog.«pilate-wife» Catalog.pilate)
    (afterward : message Catalog.«pilate-wife» Catalog.pilate < wash Catalog.pilate) :
    ∃ p, wife p Catalog.pilate ∧ seat ≤ message p Catalog.pilate ∧ message p Catalog.pilate < wash Catalog.pilate ∧ seat < wash Catalog.pilate := by
  exact ⟨_,kin,during,afterward,by omega⟩

/-! Mat.27.22 Mat.27.23 Mat.27.24 Mat.27.25 Mat.27.26 | pilate barabbas jesus | What action follows Pilate’s public washing of hands?
Pilate takes water, washes his hands and declares himself innocent. The crowd answers. The narrative still records that he releases Barabbas and hands Jesus over after scourging. The proof distinguishes a public declaration from the acts recorded of the official. It assigns no liability to descendants or to a people. -/
theorem water (washes declares : Talmud.Person → Prop)
    (frees delivers : Talmud.Person → Talmud.Person → Prop)
    (gesture : washes Catalog.pilate ∧ declares Catalog.pilate)
    (outcome : frees Catalog.pilate Catalog.barabbas ∧ delivers Catalog.pilate Catalog.jesus) :
    frees Catalog.pilate Catalog.barabbas ∧ ¬ ∀ p, washes p ∧ declares p → ¬ delivers p Catalog.jesus := by
  grind

/-! Mat.27.27 Mat.27.28 Mat.27.29 Mat.27.30 Mat.27.31 | jesus judah | How do the clothes change around the mock salutation?
The soldiers strip Jesus, put on the scarlet cloak, crown him with thorns and give him a reed. The mock salutation uses the royal title. After the blows they remove the cloak and restore his clothes before leading him away. The cloak belongs to the middle stage. -/
theorem cloak (hail : Talmud.Person → Talmud.Person → Prop)
    (mock : hail Catalog.jesus Catalog.judah) :
    let clothes := ["own","stripped","scarlet","own"]
  hail Catalog.jesus Catalog.judah ∧ clothes.head? = clothes.getLast? ∧ clothes.count "scarlet" = 1 ∧ clothes[2]? = some "scarlet" := by
  exact ⟨mock,rfl,by decide,rfl⟩

/-! Mat.27.32 Mat.27.33 Mat.27.34 | simon-g4613j cyrene golgotha peter simon | Does the name Simon by itself identify the person carrying the cross?
The man compelled to carry the cross comes from Cyrene. Matthew then gives Golgotha as the destination and records the tasting and refusal of wine with gall. The bearer’s key is distinct from Simon Peter and Simon the host in Bethany. Origin and destination are also distinct. -/
theorem bearer (origin : Talmud.Person → Catalog.Entry)
    (place : Catalog.Entry)
    (man : origin Catalog.«simon-g4613j» = Catalog.cyrene)
    (hill : place = Catalog.golgotha) :
    origin Catalog.«simon-g4613j» ≠ place ∧ Catalog.«simon-g4613j» ∉ [Catalog.peter,Catalog.simon] := by
  rw [man,hill]
  decide

/-! Mat.27.35 Mat.27.36 Mat.27.37 Mat.27.38 Psa.21.19 | jesus judah | How many positions are described by the two sides of the inscription’s bearer?
After the division of garments by lot, recalled also in the psalm, the guards sit down. The written charge identifies Jesus as king of the Jews. Two others are crucified with him. Assign the central place to the person identified and one place on either side to the others. -/
theorem inscription (title : Talmud.Person → Talmud.Person → Prop)
    (written : title Catalog.jesus Catalog.judah) :
    let positions : List (Option Talmud.Person) := [none,some Catalog.jesus,none]
  title Catalog.jesus Catalog.judah ∧ positions.length = 3 ∧ positions[1]? = some (some Catalog.jesus) ∧ positions.count none = 2 := by
  exact ⟨written,rfl,rfl,by decide⟩

/-! Mat.27.39 Mat.27.40 Mat.27.41 Mat.27.42 Mat.27.43 Mat.27.44 Psa.21.8 Psa.21.9 | jesus israel | What test of kingship do the mockers propose?
Passers-by shake their heads and challenge the saying about the temple. The chief priests, scribes and elders demand descent from the cross and claim they would then believe. They speak of the king of Israel and deliverance, echoing the psalm. These are the conditions proposed by the mockers. Following both implications shows what their test would require. -/
theorem taunt (kingOf : Talmud.Person → Talmud.Person → Prop)
    (descends believes : Prop)
    (claim : kingOf Catalog.jesus Catalog.israel → descends)
    (promise : descends → believes) :
    (kingOf Catalog.jesus Catalog.israel → believes) ∧ (¬ believes → ¬ descends) := by
  grind

/-! Mat.27.45 Mat.27.46 Mat.27.47 Mat.27.48 Mat.27.49 Mat.27.50 | jesus elijah | What does the gloss on the cry distinguish from the reaction of the bystanders?
Darkness extends from the sixth hour to the ninth. Jesus cries out and the text explains the words as an address to God. Some bystanders hear a call to Elias. A sponge of vinegar is offered while others wait for Elias. The explanation and that report can be indexed separately before the final cry. -/
theorem hearing (cries : Talmud.Person → Nat)
    (heard : Talmud.Person → Talmud.Person → Prop)
    (start finish : Nat)
    (hours : start = 6 ∧ finish = 9)
    (nearNinth : cries Catalog.jesus = finish)
    (report : heard Catalog.jesus Catalog.elijah) :
    heard Catalog.jesus Catalog.elijah ∧ finish - start = 3 ∧ start < cries Catalog.jesus := by
  exact ⟨report,by omega,by omega⟩

/-! Mat.27.50 Mat.27.51 Mat.27.52 Mat.27.53 Mat.27.54 | centurion-cross jesus | Which event has an explicit later time within the description of the signs?
The veil tears, the earth shakes, rocks split and graves open. The centurion and companions respond to what they see at the death of Jesus. The clause about coming from the tombs specifies after his resurrection. The testimony of the guards need not be dated by the later appearance in the city. -/
theorem tombs (confesses : Talmud.Person → Talmud.Person → Prop)
    (death resurrection : Talmud.Person → Nat)
    (exitDay appear : Nat)
    (watch : confesses Catalog.«centurion-cross» Catalog.jesus)
    (order : death Catalog.jesus < resurrection Catalog.jesus)
    (afterward : resurrection Catalog.jesus < exitDay ∧ exitDay ≤ appear) :
    confesses Catalog.«centurion-cross» Catalog.jesus ∧ death Catalog.jesus < appear ∧ resurrection Catalog.jesus < appear := by
  exact ⟨watch,by omega,by omega⟩

/-! Mat.27.55 Mat.27.56 Mat.27.61 Mat.28.1 | jesus galilee mary-g3137k james-g2385h joses salome zebedee mary-magdalene | Which two women are named both opposite the tomb and on the visit at dawn?
The women who followed Jesus from Galilee include Mary Magdalen, the mother of James and Joseph, and the mother of the sons of Zebedee. The last is identified as Salome in the directory. On its reading the other Mary is the mother just named. The two later pairs agree, while the earlier group has a third member. This comparison concerns the enumerated people only. -/
theorem women (followedFrom : Talmud.Person → Catalog.Entry → Prop)
    (children : Talmud.Person → List Talmud.Person)
    (withFather : Talmud.Person → Talmud.Person → Prop)
    (travel : followedFrom Catalog.jesus Catalog.galilee)
    (family : children Catalog.«mary-g3137k» = [Catalog.«james-g2385h»,Catalog.joses])
    (indexLink : withFather Catalog.salome Catalog.zebedee) :
    let named := [Catalog.«mary-magdalene»,Catalog.«mary-g3137k»,Catalog.salome]
  let opposite := [Catalog.«mary-magdalene»,Catalog.«mary-g3137k»]
  let dawn := [Catalog.«mary-magdalene»,Catalog.«mary-g3137k»]
  followedFrom Catalog.jesus Catalog.galilee ∧ withFather Catalog.salome Catalog.zebedee ∧ children Catalog.«mary-g3137k» = [Catalog.«james-g2385h»,Catalog.joses] ∧
  named.take 2 = opposite ∧ opposite = dawn ∧ named.drop 2 = [Catalog.salome] ∧ named.Nodup := by
  exact ⟨travel,indexLink,family,rfl,rfl,rfl,by decide⟩

/-! Mat.27.57 Mat.27.58 Mat.27.59 Mat.27.60 Mat.27.61 | joseph-g2501i arimathea pilate jesus joseph-g2501g | How is the Joseph who requests the body identified?
The disciple is from Arimathea. Joseph goes to Pilate for the body of Jesus, wraps it and lays it in his own new tomb before rolling the stone into place. The two Marys remain opposite. The identity of the requester follows from the narrative without equating him with the Joseph in the genealogy. -/
theorem burial (fromTown : Talmud.Person → Catalog.Entry → Prop)
    (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (tombOf : Talmud.Person → Talmud.Person → Prop)
    (origin : fromTown Catalog.«joseph-g2501i» Catalog.arimathea)
    (request : asks Catalog.«joseph-g2501i» Catalog.pilate Catalog.jesus)
    (buried : tombOf Catalog.jesus Catalog.«joseph-g2501i») :
    ∃ p, fromTown p Catalog.arimathea ∧ asks p Catalog.pilate Catalog.jesus ∧ tombOf Catalog.jesus p ∧ p ≠ Catalog.«joseph-g2501g» := by
  exact ⟨_,origin,request,buried,by decide⟩

/-! Mat.27.60 Mat.27.62 Mat.27.63 Mat.27.64 Mat.27.65 Mat.27.66 | pharisee pilate | Where does the placement of the stone stand in relation to the guard?
On the next day the chief priests and Pharisees appeal to Pilate about the prediction of rising on the third day and the danger of a false report. Permission to secure the tomb is followed by sealing the stone and setting guards. These precautions follow the prior placement of the stone. -/
theorem stoneSealed (appeal : Catalog.Entry → Talmud.Person → Prop)
    (placed petition answer sealing guard : Nat)
    (concern : appeal Catalog.pharisee Catalog.pilate)
    (nextDay : placed < petition)
    (reply : petition ≤ answer)
    (security : answer ≤ sealing ∧ answer ≤ guard) :
    appeal Catalog.pharisee Catalog.pilate ∧ placed < min sealing guard := by
  exact ⟨concern,by omega⟩

/-! Mat.28.1 Mat.28.2 Mat.28.3 Mat.28.4 Mat.28.5 Mat.28.6 | mary-magdalene mary-g3137k jesus | Who are the two visitors at dawn, and whom do they seek?
The two Marys arrive at dawn. The angel rolls back the stone, his countenance like lightning and clothing like snow. The guards are paralysed by fear. The address to the women concerns the crucified Jesus and invites inspection of the place. The person sought is distinguished from both visitors. -/
theorem dawn :
    let visitors := [Catalog.«mary-magdalene»,Catalog.«mary-g3137k»]
  let seek := visitors.map (fun p => (p,Catalog.jesus))
  seek.length = 2 ∧ (seek.map Prod.fst).Nodup ∧ (seek.map Prod.snd).eraseDups = [Catalog.jesus] ∧ Catalog.jesus ∉ visitors := by
  decide

/-! Mat.28.5 Mat.28.6 Mat.28.7 Mat.28.8 Mat.28.9 Mat.28.10 Mat.28.16 | galilee jesus | Which destination is repeated by the angel, by Jesus and in the disciples’ journey?
The women hear that Jesus has risen, leave in fear and joy and meet him on the way. Both instructions send a message to the disciples about Galilee. The eleven then go there, to the appointed mountain. The reported destination stays fixed as the messenger changes. -/
theorem messages (angel journey : Catalog.Entry)
    (directs : Talmud.Person → Catalog.Entry)
    (first : angel = Catalog.galilee)
    (second : directs Catalog.jesus = Catalog.galilee)
    (visit : journey = Catalog.galilee) :
    [angel,directs Catalog.jesus,journey].eraseDups = [Catalog.galilee] := by
  rw [first,second,visit]
  decide

/-! Mat.28.11 Mat.28.12 Mat.28.13 Mat.28.14 Mat.28.15 | judah | What limitation is built into the version that the guards are paid to tell?
Some guards report to the priests and receive money to speak of a theft while they slept. The account is then circulated. On a model requiring an awake observer for direct identification, the proposed story undermines a claim to have watched the removal. Circulation and direct observation remain separate. -/
theorem guards (circulates : Talmud.Person → Prop)
    (asleep watched : Prop)
    (report : circulates Catalog.judah)
    (sleep : asleep)
    (condition : watched → ¬ asleep) : circulates Catalog.judah ∧ ¬ watched := by
  grind

/-! Mat.28.16 Mat.28.17 | jesus galilee | Does the statement that some doubted conflict with the group’s act of adoration?
Eleven disciples go to Galilee. The text reports that on seeing Jesus they adored and that some doubted. Even taking the first predicate of all eleven, doubt can be true of some and absent in others if those predicates are not declared mutually exclusive. -/
theorem eleven (meets : Talmud.Person → Catalog.Entry → Prop)
    (place : meets Catalog.jesus Catalog.galilee) :
    meets Catalog.jesus Catalog.galilee ∧ ∃ adores doubts : Fin 11 → Prop, (∀ p, adores p) ∧ (∃ p, doubts p) ∧ (∃ p, ¬ doubts p) := by
  exact ⟨place,fun _ => True,fun i => i = 0,fun _ => trivial,⟨0,rfl⟩,1,by decide⟩

/-! Mat.28.18 Mat.28.19 Mat.28.20 | jesus | How do the three names in the baptismal instruction relate to the scope of the mission?
Jesus speaks of authority in heaven and on earth. The instruction extends teaching to all nations, with baptism in the name of the Father, Son and Holy Ghost and teaching observance of the commands. The concluding promise concerns all days. The same formula can be required of every nation without putting a limit on the number of nations. -/
theorem allNations (commissions : Talmud.Person → Nat → Prop)
    (formula : Nat → List String)
    (allNations : ∀ n, commissions Catalog.jesus n)
    (command : ∀ n, commissions Catalog.jesus n → formula n = ["Father","Son","Holy Ghost"]) :
    ∀ a b, formula a = formula b ∧ (formula a).length = 3 ∧ (formula b).Nodup := by
  intro a b
  rw [command a (allNations a),command b (allNations b)]
  decide

end Bible.MatthewTomb
