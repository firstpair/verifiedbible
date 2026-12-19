import Bible.Catalog

namespace Bible.JohnCedron

/-! Jhn.18.1 Jhn.18.2 Jhn.18.3 | jesus kidron judas pharisee | Why does the crossing of the brook matter to the account of the arrest?
Jesus and his disciples go over Cedron into a garden. Judas knows the place because they have met there often. He brings the party supplied by the priests and Pharisees. Their destinations coincide beyond the brook, although the reason for Judas’s knowledge belongs to earlier visits. -/
theorem garden (beyond : Nat → Catalog.Entry → Prop)
    (destination : Talmud.Person → Nat)
    (knowsPlace : Talmud.Person → Nat → Prop)
    (party : Talmud.Person → Catalog.Entry → Prop)
    (crossing : beyond (destination Catalog.jesus) Catalog.kidron)
    (memory : knowsPlace Catalog.judas (destination Catalog.jesus))
    (route : destination Catalog.judas = destination Catalog.jesus)
    (company : party Catalog.judas Catalog.pharisee) :
    party Catalog.judas Catalog.pharisee ∧ ∃ site, beyond site Catalog.kidron ∧ knowsPlace Catalog.judas site ∧ destination Catalog.judas = site := by
  exact ⟨company,_,crossing,memory,route⟩

/-! Jhn.18.4 Jhn.18.5 Jhn.18.6 Jhn.18.7 Jhn.18.8 Jhn.18.9 | jesus nazareth judas | Which repeated answer grounds the request to let the others go?
Judas stands with the party. Both times the search is for Jesus of Nazareth. After identifying himself again, Jesus makes that search the reason to let the others go. The reference to preserving those given to him applies to the companions in this scene. -/
theorem twice (first second : Talmud.Person × Catalog.Entry)
    (standsWith : Talmud.Person → Prop)
    (letGo : Prop)
    (one : first = (Catalog.jesus,Catalog.nazareth))
    (two : second = (Catalog.jesus,Catalog.nazareth))
    (party : standsWith Catalog.judas)
    (request : second.1 = Catalog.jesus → letGo) :
    first = second ∧ standsWith Catalog.judas ∧ letGo := by
  exact ⟨one.trans two.symm,party,request (by rw [two])⟩

/-! Jhn.18.10 Jhn.18.11 Jhn.18.12 Jhn.18.26 | peter malchus jesus judah kinsman-malchus | How does a detail about the sword return during Peter’s denial?
Simon Peter strikes the right ear of Malchus. Jesus orders him to put the sword away, speaks of the cup and is bound by the party. A relative of the wounded servant later questions Peter. The wound identifies the servant whose relative asks the question. The two servants have different entries. -/
theorem kinsman (strikes orders binds kin asks : Talmud.Person → Talmud.Person → Prop)
    (blow : strikes Catalog.peter Catalog.malchus)
    (word : orders Catalog.jesus Catalog.peter)
    (capture : binds Catalog.judah Catalog.jesus)
    (later : kin Catalog.«kinsman-malchus» Catalog.malchus ∧ asks Catalog.«kinsman-malchus» Catalog.peter) :
    orders Catalog.jesus Catalog.peter ∧ binds Catalog.judah Catalog.jesus ∧ ∃ a b, strikes Catalog.peter a ∧ kin b a ∧ asks b Catalog.peter ∧ a ≠ b := by
  exact ⟨word,capture,_,_,blow,later.1,later.2,by decide⟩

/-! Jhn.18.12 Jhn.18.13 Jhn.18.14 Jhn.18.24 Jhn.11.49 Jhn.11.50 | jesus annas caiaphas judah daughter-of-annas | Which part of the family connection is supplied by the directory?
Jesus is taken first to Annas and sent bound to Caiphas, whose advice to the Jews is recalled. The text calls Annas father-in-law. A daughter linking the two is a family-tree inference. She receives no name here. The model makes the additional family relations explicit, keeping them separate from the order of custody. -/
theorem annas (toFirst toNext : Talmud.Person → Talmud.Person)
    (advises inLaw father spouse : Talmud.Person → Talmud.Person → Prop)
    (route : toFirst Catalog.jesus = Catalog.annas ∧ toNext Catalog.jesus = Catalog.caiaphas)
    (recorded : inLaw Catalog.annas Catalog.caiaphas ∧ advises Catalog.caiaphas Catalog.judah)
    (tree : father Catalog.annas Catalog.«daughter-of-annas» ∧ spouse Catalog.«daughter-of-annas» Catalog.caiaphas) :
    inLaw (toFirst Catalog.jesus) (toNext Catalog.jesus) ∧ advises (toNext Catalog.jesus) Catalog.judah ∧ ∃ d, father (toFirst Catalog.jesus) d ∧ spouse d (toNext Catalog.jesus) := by
  rw [route.1,route.2]
  exact ⟨recorded.1,recorded.2,_,tree⟩

/-! Jhn.18.15 Jhn.18.16 Jhn.18.17 Jhn.18.18 | peter jesus disciple-courtyard portress | Who enables Peter to pass the door before the first denial?
Two disciples follow Jesus. One, known to the high priest, goes in and then comes out to speak to the portress. He brings in Peter. She asks Peter about discipleship. Peter’s answer differs from his conduct in following. The other disciple is identified by this role alone. -/
theorem portress (follows speaks brings asks denies : Talmud.Person → Talmud.Person → Prop)
    (two : follows Catalog.peter Catalog.jesus ∧ follows Catalog.«disciple-courtyard» Catalog.jesus)
    (door : speaks Catalog.«disciple-courtyard» Catalog.portress ∧ brings Catalog.«disciple-courtyard» Catalog.peter)
    (reply : asks Catalog.portress Catalog.peter ∧ denies Catalog.peter Catalog.jesus) :
    follows Catalog.peter Catalog.jesus ∧ denies Catalog.peter Catalog.jesus ∧ ∃ d g, follows d Catalog.jesus ∧ speaks d g ∧ brings d Catalog.peter ∧ asks g Catalog.peter ∧ d ≠ Catalog.peter := by
  exact ⟨two.1,reply.2,_,_,two.2,door.1,door.2,reply.1,by decide⟩

/-! Jhn.18.19 Jhn.18.20 Jhn.18.21 Jhn.18.22 Jhn.18.23 | jesus judah | Why does the reply direct the high priest to people who heard the teaching?
Jesus points to public instruction in synagogue and temple where the Jews assemble, and to listeners who could report it. After being struck he asks for evidence if he spoke wrongly. Under the proposed standard a blow alone cannot meet the demand for testimony. -/
theorem listeners (taughtBefore : Talmud.Person → Talmud.Person → Prop)
    (blow testimony caseMade : Prop)
    (answer : taughtBefore Catalog.jesus Catalog.judah)
    (act : blow)
    (standard : caseMade → testimony) :
    taughtBefore Catalog.jesus Catalog.judah ∧ (¬ testimony → blow ∧ ¬ caseMade) := by
  grind

/-! Jhn.18.17 Jhn.18.18 Jhn.18.25 Jhn.18.26 Jhn.18.27 | peter kinsman-malchus malchus | How many denials occur between entry and the crowing of the cock?
The portress asks the first question. At the fire Peter denies again. The final question appeals to a sighting in the garden by a relative of Malchus. The three answers precede the crowing. Counting the last answer as another denial requires distinguishing it from the preceding challenge at the fire. -/
theorem threeQuestions (door fire garden : Talmud.Person → Nat)
    (crow : Nat)
    (kin asks : Talmud.Person → Talmud.Person → Prop)
    (first : door Catalog.peter < fire Catalog.peter)
    (second : fire Catalog.peter < garden Catalog.peter)
    (last : garden Catalog.peter < crow)
    (witness : kin Catalog.«kinsman-malchus» Catalog.malchus ∧ asks Catalog.«kinsman-malchus» Catalog.peter) :
    kin Catalog.«kinsman-malchus» Catalog.malchus ∧ asks Catalog.«kinsman-malchus» Catalog.peter ∧ door Catalog.peter + 3 ≤ crow := by
  exact ⟨witness.1,witness.2,by omega⟩

/-! Jhn.18.28 Jhn.18.29 Jhn.18.30 Jhn.18.31 Jhn.18.32 | jesus caiaphas pilate judah | Why does Pilate first come out to hear the accusation?
Jesus is led from Caiphas to the hall in the morning. The accusers stay out to avoid defilement before eating the pasch. Pilate comes outside. After his proposal that they judge by their law, the Jews deny having permission to put anyone to death. Their claim distinguishes an invitation to judge from authority to execute. -/
theorem hall (fromPerson : Talmud.Person → Talmud.Person)
    (goesOut : Talmud.Person → Prop)
    (offersJudgment : Talmud.Person → Talmud.Person → Prop)
    (mayExecute : Talmud.Person → Prop)
    (morning : fromPerson Catalog.jesus = Catalog.caiaphas ∧ goesOut Catalog.pilate)
    (proposal : offersJudgment Catalog.pilate Catalog.judah)
    (reply : ¬ mayExecute Catalog.judah) :
    fromPerson Catalog.jesus = Catalog.caiaphas ∧ goesOut Catalog.pilate ∧ ¬ ∀ p, offersJudgment Catalog.pilate p → mayExecute p := by
  grind

/-! Jhn.18.33 Jhn.18.34 Jhn.18.35 Jhn.18.36 Jhn.18.37 Jhn.18.10 Jhn.18.11 | pilate jesus judah peter | What sort of fighting enters the argument about kingship?
Pilate asks about the title king of the Jews. Jesus speaks of his servants fighting to prevent delivery if his kingdom were of this world. The relevant condition concerns defense of that kingdom. Peter’s individual stroke was followed by an order to put away the sword. The negative premise about organized defense is stated separately from that stroke. -/
theorem kingdom (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (stops : Talmud.Person → Talmud.Person → Prop)
    (worldly defense : Prop)
    (question : asks Catalog.pilate Catalog.jesus Catalog.judah)
    (order : stops Catalog.jesus Catalog.peter)
    (test : worldly → defense)
    (reading : ¬ defense) :
    asks Catalog.pilate Catalog.jesus Catalog.judah ∧ stops Catalog.jesus Catalog.peter ∧ ¬ worldly := by
  grind

/-! Jhn.18.37 Jhn.18.38 Jhn.18.39 Jhn.18.40 | pilate judah jesus barabbas | Whose name answers the proposal about release?
After the exchange on truth Pilate tells the Jews he finds no cause. He offers a release under their custom. The reply asks for Barabbas. The person requested differs from the one about whom Pilate has just spoken. The exchange alone does not specify when a release occurs. -/
theorem release (addresses : Talmud.Person → Talmud.Person → Prop)
    (offers : Talmud.Person → Talmud.Person)
    (requests : Talmud.Person → Talmud.Person)
    (word : addresses Catalog.pilate Catalog.judah)
    (proposal : offers Catalog.pilate = Catalog.jesus)
    (choice : requests Catalog.judah = Catalog.barabbas) :
    addresses Catalog.pilate Catalog.judah ∧ offers Catalog.pilate ≠ requests Catalog.judah := by
  exact ⟨word,by rw [proposal,choice]; decide⟩

end Bible.JohnCedron
