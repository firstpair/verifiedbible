import Bible.Catalog

namespace Bible.ActsFestus

/-! Act.25.1 Act.25.2 Act.25.3 Act.25.4 Act.25.5 | festus caesarea jerusalem judah paul | Who is asked to travel when Festus refuses the requested transfer?
After three days Festus goes from Caesarea to Jerusalem. The chief priests and leading Jews ask him to send Paul there, while planning an ambush. He replies that Paul is held in Caesarea. He proposes that those able to accuse him accompany the governor there. The proposed place for the hearing thus coincides with Paul’s custody and differs from the requested transfer. -/
theorem venue (fromCity goesTo heldAt requestedAt hearingAt : Talmud.Person → Catalog.Entry)
    (requestAmong : Talmud.Person → Prop)
    (trip : fromCity Catalog.festus = Catalog.caesarea ∧ goesTo Catalog.festus = Catalog.jerusalem)
    (demand : requestAmong Catalog.judah ∧ requestedAt Catalog.paul = Catalog.jerusalem)
    (answer : heldAt Catalog.paul = Catalog.caesarea ∧ hearingAt Catalog.paul = Catalog.caesarea) :
    requestAmong Catalog.judah ∧ requestedAt Catalog.paul = goesTo Catalog.festus ∧ heldAt Catalog.paul = hearingAt Catalog.paul ∧ fromCity Catalog.festus = hearingAt Catalog.paul ∧ hearingAt Catalog.paul ≠ requestedAt Catalog.paul := by
  rw [trip.1,trip.2,demand.2,answer.1,answer.2]
  exact ⟨demand.1,rfl,rfl,rfl,by decide⟩

/-! Act.25.6 Act.25.7 Act.25.8 | paul caesarea jerusalem judah caesar | How many distinct objects are named in Paul’s denial?
After the stay described as no more than eight or ten days, Festus returns to Caesarea. The hearing follows the next day. The accusers from Jerusalem present charges which the narrator says they cannot prove. Paul’s answer distinguishes the Jewish law, the temple and Caesar. The three denials together exclude the disjunction of these alleged offences. -/
theorem charges (placeOfHearing originOfAccusers : Talmud.Person → Catalog.Entry)
    (lawOf : Talmud.Person → Prop)
    (offenceAgainst : Catalog.Entry → Prop)
    (temple : Prop)
    (whereAt : placeOfHearing Catalog.paul = Catalog.caesarea ∧ originOfAccusers Catalog.paul = Catalog.jerusalem)
    (answer : ¬ lawOf Catalog.judah ∧ ¬ temple ∧ ¬ offenceAgainst Catalog.caesar) :
    placeOfHearing Catalog.paul = Catalog.caesarea ∧ originOfAccusers Catalog.paul = Catalog.jerusalem ∧ ¬ (lawOf Catalog.judah ∨ temple ∨ offenceAgainst Catalog.caesar) := by
  grind

/-! Act.25.9 Act.25.10 Act.25.11 Act.25.12 | festus jerusalem judah paul caesar | What conditional does Paul accept before appealing?
Festus asks about going up to Jerusalem, wishing to oblige the Jews. Paul says he stands before Caesar’s judgement seat. He does not refuse death if guilty of a capital wrong, but denies anyone may hand him over if the charges fail. Festus accepts the appeal after consultation. Willingness under a condition is compatible with denial of the condition. -/
theorem appeal (favours : Talmud.Person → Talmud.Person → Prop)
    (proposes appeals : Talmud.Person → Catalog.Entry → Prop)
    (guilty refuses : Prop)
    (offer : proposes Catalog.festus Catalog.jerusalem ∧ favours Catalog.festus Catalog.judah)
    (conditional : guilty → ¬ refuses)
    (denial : ¬ guilty)
    (decision : appeals Catalog.paul Catalog.caesar) :
    proposes Catalog.festus Catalog.jerusalem ∧ favours Catalog.festus Catalog.judah ∧ appeals Catalog.paul Catalog.caesar ∧ (guilty → ¬ refuses) ∧ ¬ guilty := by
  grind

/-! Act.25.13 Act.25.14 Act.25.15 Act.25.16 Act.25.17 | agrippa caesarea bernice festus felix paul judah jerusalem romans rome | What does Festus say must precede condemnation?
Agrippa and Bernice arrive at Caesarea. Festus reports that Felix left Paul a prisoner and that the Jewish leaders requested condemnation at Jerusalem. He describes Roman practice as requiring the accusers’ presence and opportunity to answer. Under the stated rule absence of either condition excludes condemnation. This models Festus’s own account. -/
theorem hearingRule (visits : Talmud.Person → Catalog.Entry → Prop)
    (leftBound tells : Talmud.Person → Talmud.Person → Prop)
    (demandAt : Talmud.Person → Catalog.Entry → Prop)
    (customOf : Catalog.Entry → Catalog.Entry → Prop)
    (condemned present canAnswer : Prop)
    (guests : visits Catalog.agrippa Catalog.caesarea ∧ visits Catalog.bernice Catalog.caesarea)
    (account : tells Catalog.festus Catalog.agrippa ∧ leftBound Catalog.felix Catalog.paul)
    (appeal : demandAt Catalog.judah Catalog.jerusalem)
    (custom : customOf Catalog.romans Catalog.rome)
    (rule : condemned → present ∧ canAnswer) :
    visits Catalog.agrippa Catalog.caesarea ∧ visits Catalog.bernice Catalog.caesarea ∧ tells Catalog.festus Catalog.agrippa ∧ leftBound Catalog.felix Catalog.paul ∧ demandAt Catalog.judah Catalog.jerusalem ∧ customOf Catalog.romans Catalog.rome ∧ (¬ present ∨ ¬ canAnswer → ¬ condemned) := by
  grind

/-! Act.25.18 Act.25.19 Act.25.20 Act.25.21 | paul jesus jerusalem augustus-douay caesar | Are the hearing of Augustus and the sending to Caesar two different appeals?
Festus describes a dispute about Jesus, whom Paul affirms to be alive. Unsure how to proceed he proposed Jerusalem. He then describes Paul’s appeal for a hearing by Augustus and his order to hold Paul until sending him to Caesar. One destination of the appeal can be referred to by two distinct printed titles. No personal identification follows here. -/
theorem titles (affirmsAlive : Talmud.Person → Talmud.Person → Prop)
    (proposed : Catalog.Entry → Prop)
    (office : Catalog.Entry → Nat)
    (hearing destination : Nat)
    (claim : affirmsAlive Catalog.paul Catalog.jesus)
    (place : proposed Catalog.jerusalem)
    (words : office Catalog.«augustus-douay» = hearing ∧ office Catalog.caesar = destination)
    (oneAppeal : hearing = destination) :
    affirmsAlive Catalog.paul Catalog.jesus ∧ proposed Catalog.jerusalem ∧ Catalog.«augustus-douay» ≠ Catalog.caesar ∧ office Catalog.«augustus-douay» = office Catalog.caesar := by
  exact ⟨claim,place,by decide,words.1.trans (oneAppeal.trans words.2.symm)⟩

/-! Act.25.22 Act.25.23 Act.25.24 | agrippa festus bernice paul judah jerusalem | When is Agrippa’s request to hear the prisoner fulfilled?
Festus tells Agrippa he shall hear Paul tomorrow. On the next day Agrippa and Bernice enter the hall and Festus orders Paul brought in. Festus addresses the king and reports demands from the Jews at Jerusalem and here. The announced interval and the interval to the appearance agree. -/
theorem nextDay (asks orders : Talmud.Person → Talmud.Person → Nat)
    (enters : Talmud.Person → Nat)
    (demandsAt : Talmud.Person → Catalog.Entry → Prop)
    (promised : Nat)
    (reply : promised = asks Catalog.agrippa Catalog.festus + 1)
    (event : enters Catalog.agrippa = asks Catalog.agrippa Catalog.festus + 1 ∧ enters Catalog.bernice = enters Catalog.agrippa ∧ orders Catalog.festus Catalog.paul = enters Catalog.agrippa)
    (report : demandsAt Catalog.judah Catalog.jerusalem) :
    demandsAt Catalog.judah Catalog.jerusalem ∧ enters Catalog.bernice = promised ∧ orders Catalog.festus Catalog.paul = promised := by
  grind

/-! Act.25.24 Act.25.25 Act.25.26 Act.25.27 | festus agrippa paul | Why ask Agrippa to examine a case already marked for transfer?
Festus has determined to send Paul because of the appeal even though he finds no capital charge. He lacks a definite account to write and says a prisoner should not be sent without stating the charges. A decision to transfer can thus precede completion of the letter. Under his rule the transfer still requires a written account. -/
theorem letter (asks decidesToSend : Talmud.Person → Talmud.Person → Prop)
    (capital definite readyToSend : Prop)
    (question : asks Catalog.festus Catalog.agrippa)
    (resolve : decidesToSend Catalog.festus Catalog.paul)
    (finding : ¬ capital ∧ ¬ definite)
    (principle : readyToSend → definite) :
    asks Catalog.festus Catalog.agrippa ∧ decidesToSend Catalog.festus Catalog.paul ∧ ¬ capital ∧ ¬ readyToSend := by
  grind

end Bible.ActsFestus
