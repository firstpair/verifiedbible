import Bible.Catalog

namespace Bible.ActsDefence

/-! Act.22.1 Act.22.2 Act.22.3 Act.22.4 Act.22.5 Act.21.39 Act.21.40 | paul tarsus cilicia judah jerusalem gamaliel-g1059 damascus | How does the defence distinguish birthplace and training?
Speaking Hebrew to the now quieter assembly, Paul calls himself a Jew born in Tarsus of Cilicia and educated in this city at the feet of Gamaliel. He cites earlier zeal, persecution and letters for Damascus to bring prisoners to Jerusalem. His birthplace and the intended destination of the prisoners differ. -/
theorem education (born raised : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (teacher : Talmud.Person → Talmud.Person)
    (peopleOf : Talmud.Person → Talmud.Person → Prop)
    (letters returnTo : Talmud.Person → Catalog.Entry)
    (origin : born Catalog.paul = Catalog.tarsus ∧ region Catalog.tarsus = Catalog.cilicia ∧ peopleOf Catalog.paul Catalog.judah)
    (education : raised Catalog.paul = Catalog.jerusalem ∧ teacher Catalog.paul = Catalog.«gamaliel-g1059»)
    (journey : letters Catalog.paul = Catalog.damascus ∧ returnTo Catalog.paul = Catalog.jerusalem) :
    region (born Catalog.paul) = Catalog.cilicia ∧ peopleOf Catalog.paul Catalog.judah ∧ teacher Catalog.paul = Catalog.«gamaliel-g1059» ∧ letters Catalog.paul = Catalog.damascus ∧ raised Catalog.paul = returnTo Catalog.paul ∧ born Catalog.paul ≠ returnTo Catalog.paul := by
  rw [origin.1,education.1,journey.2]
  exact ⟨origin.2.1,origin.2.2,education.2,journey.1,rfl,by decide⟩

/-! Act.22.6 Act.22.7 Act.22.8 Act.22.9 Act.22.10 Act.22.11 | paul damascus jesus nazareth | Which destination survives the encounter on the road?
Near Damascus at midday Paul sees a great light and hears the name Jesus of Nazareth. He asks what he should do and is directed to Damascus for instructions. Unable to see, he is led by his companions into the same city. The location of the encounter, the order and arrival agree on the city while the mode of entry changes. -/
theorem midday (near ordered arrived town : Talmud.Person → Catalog.Entry)
    (speaksTo : Talmud.Person → Talmud.Person → Prop)
    (led : Talmud.Person → Prop)
    (road : near Catalog.paul = Catalog.damascus)
    (voice : speaksTo Catalog.jesus Catalog.paul ∧ town Catalog.jesus = Catalog.nazareth)
    (reply : ordered Catalog.paul = Catalog.damascus)
    (endPoint : led Catalog.paul ∧ arrived Catalog.paul = Catalog.damascus) :
    speaksTo Catalog.jesus Catalog.paul ∧ town Catalog.jesus = Catalog.nazareth ∧ near Catalog.paul = ordered Catalog.paul ∧ ordered Catalog.paul = arrived Catalog.paul ∧ led Catalog.paul := by
  grind

/-! Act.22.9 Act.9.7 |  | Can a single undifferentiated hearing claim encode both accounts of the companions?
Acts 9 says they heard a voice but saw no man. Acts 22 says they saw the light but did not hear the voice of the one speaking to Paul. Seeing light and seeing a man have distinct objects. Identifying the two reported hearing propositions would give both affirmation and denial of the same claim. The comparison leaves the explanation open. -/
theorem companions (heardVoice heardSpeaker sawMan sawLight : Prop)
    (narrator : heardVoice ∧ ¬ sawMan)
    (defence : sawLight ∧ ¬ heardSpeaker) :
    sawLight ∧ ¬ sawMan ∧ ¬ (heardVoice ↔ heardSpeaker) := by
  exact ⟨defence.1,narrator.2,fun h => defence.2 (h.mp narrator.1)⟩

/-! Act.22.12 Act.22.13 Act.22.14 Act.22.15 Act.22.16 Act.9.17 Act.9.18 | ananias judah paul | How does the call for baptism follow the recovery of sight?
The defence describes the good testimony of the local Jews about Ananias, who calls Saul brother. Paul sees him that hour and hears the commission to witness to what he has seen and heard. The appeal to rise, be baptized and wash away sins comes after that address. The earlier narrative reports the baptism. -/
theorem brother (commendedByPeopleOf addresses : Talmud.Person → Talmud.Person → Prop)
    (sight commission callToBaptism baptized : Talmud.Person → Nat)
    (standing : commendedByPeopleOf Catalog.ananias Catalog.judah)
    (greeting : addresses Catalog.ananias Catalog.paul)
    (first : sight Catalog.paul ≤ commission Catalog.paul)
    (next : commission Catalog.paul < callToBaptism Catalog.paul)
    (rite : callToBaptism Catalog.paul ≤ baptized Catalog.paul) :
    commendedByPeopleOf Catalog.ananias Catalog.judah ∧ addresses Catalog.ananias Catalog.paul ∧ sight Catalog.paul < baptized Catalog.paul := by
  exact ⟨standing,greeting,by omega⟩

/-! Act.22.17 Act.22.18 Act.22.19 Act.22.20 Act.22.21 Act.7.57 Act.7.59 | paul jerusalem stephen gentile | What does Paul add about the garments at Stephen’s death?
Praying in Jerusalem he receives an order to leave. He recalls imprisonment of believers and his presence at Stephen’s death. The earlier account places the garments at Saul’s feet and reports consent. His defence adds that he kept the garments. The order to go far away to the Gentiles follows this recollection. -/
theorem garments (praysIn sentTo : Talmud.Person → Catalog.Entry → Prop)
    (clothesAt consentedTo guardedAt : Talmud.Person → Talmud.Person → Prop)
    (temple : praysIn Catalog.paul Catalog.jerusalem)
    (earlier : clothesAt Catalog.paul Catalog.stephen ∧ consentedTo Catalog.paul Catalog.stephen)
    (detail : guardedAt Catalog.paul Catalog.stephen)
    (mission : sentTo Catalog.paul Catalog.gentile) :
    ∃ p, praysIn p Catalog.jerusalem ∧ clothesAt p Catalog.stephen ∧ consentedTo p Catalog.stephen ∧ guardedAt p Catalog.stephen ∧ sentTo p Catalog.gentile := by
  exact ⟨Catalog.paul,temple,earlier.1,earlier.2,detail,mission⟩

/-! Act.22.21 Act.22.22 Act.22.23 Act.22.24 Act.22.25 Act.22.26 | paul gentile rome lysias | At what point does an inquiry about citizenship intervene?
The crowd listens until Paul mentions being sent to the Gentiles. The tribune orders an examination under scourging. Already bound with thongs, Paul asks the centurion about scourging an uncondemned Roman. The centurion alerts the tribune. The order precedes the question and the question precedes the warning. None of these events is the execution of the order. -/
theorem interrupted (mission : Talmud.Person → Catalog.Entry → Prop)
    (citizenOf : Talmud.Person → Catalog.Entry → Prop)
    (orders asks warned : Talmud.Person → Nat)
    (claim : mission Catalog.paul Catalog.gentile ∧ citizenOf Catalog.paul Catalog.rome)
    (constraint : orders Catalog.lysias < asks Catalog.paul ∧ asks Catalog.paul < warned Catalog.lysias) :
    mission Catalog.paul Catalog.gentile ∧ citizenOf Catalog.paul Catalog.rome ∧ orders Catalog.lysias < warned Catalog.lysias := by
  exact ⟨claim.1,claim.2,by omega⟩

/-! Act.22.26 Act.22.27 Act.22.28 Act.22.29 | paul rome lysias | What distinction can a common citizenship conceal?
The centurion tells the tribune that Paul is a Roman citizen. Lysias says he obtained the status at great expense. Paul says he was born with it. The examination stops and the tribune fears because he has bound a Roman. A common citizenship does not force a common manner of acquisition. -/
theorem citizenship (citizenship : Talmud.Person → Catalog.Entry)
    (paidFor bornWith : Talmud.Person → Prop)
    (standing : citizenship Catalog.paul = Catalog.rome ∧ citizenship Catalog.lysias = Catalog.rome)
    (cost : paidFor Catalog.lysias)
    (birth : bornWith Catalog.paul)
    (exclusive : ∀ p, paidFor p → ¬ bornWith p) :
    citizenship Catalog.lysias = citizenship Catalog.paul ∧ ¬ ∀ p q, citizenship p = citizenship q → (bornWith p ↔ bornWith q) := by
  exact ⟨standing.2.trans standing.1.symm,fun h => exclusive _ cost ((h _ _ (standing.1.trans standing.2.symm)).mp birth)⟩

/-! Act.22.29 Act.22.30 | lysias judah paul | Does stopping the examination end the inquiry?
Those preparing the examination withdraw. The next day the tribune still wants to know the accusation among the Jews. He loosens Paul and brings him before the priests and council. The change in procedure coexists with continued inquiry. -/
theorem nextDay (stopped seeksCharge : Talmud.Person → Prop)
    (chargeAmong broughtBeforeCouncil : Talmud.Person → Prop)
    (pause : stopped Catalog.lysias)
    (purpose : seeksCharge Catalog.lysias ∧ chargeAmong Catalog.judah)
    (step : broughtBeforeCouncil Catalog.paul) :
    chargeAmong Catalog.judah ∧ broughtBeforeCouncil Catalog.paul ∧ ¬ ∀ p, stopped p → ¬ seeksCharge p := by
  grind

end Bible.ActsDefence
