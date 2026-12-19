import Bible.Catalog

namespace Bible.ActsFelix

/-! Act.24.1 Act.24.2 Act.24.3 Act.24.4 | ananias-g0367i tertullus paul felix | Who speaks when the delegation presents its case to Felix?
After five days Ananias the high priest comes with elders and the orator Tertullus. Paul is called, Tertullus begins the accusation and addresses Felix with thanks and a request for a short hearing. The high priest, spokesman, accused and addressee have four distinct keys. -/
theorem roles (waitDays : Nat)
    (comesWith accuses addresses : Talmud.Person → Talmud.Person → Prop)
    (time : waitDays = 5)
    (party : comesWith Catalog.«ananias-g0367i» Catalog.tertullus)
    (court : accuses Catalog.tertullus Catalog.paul ∧ addresses Catalog.tertullus Catalog.felix) :
    waitDays = 5 ∧ comesWith Catalog.«ananias-g0367i» Catalog.tertullus ∧ accuses Catalog.tertullus Catalog.paul ∧ addresses Catalog.tertullus Catalog.felix ∧ [Catalog.«ananias-g0367i»,Catalog.tertullus,Catalog.paul,Catalog.felix].Nodup := by
  exact ⟨time,party,court.1,court.2,by decide⟩

/-! Act.24.5 Act.24.6 Act.24.7 Act.24.8 Act.24.9 Act.23.27 | judah nazareth paul lysias | What event can be identified across the accusation and the tribune’s letter?
Tertullus alleges sedition among the Jews, calls Paul a leader of the Nazarenes and alleges an attempt to profane the temple. The accusers describe a violent removal by Lysias. The letter portrays a rescue. Both descriptions place the tribune’s intervention between seizure and a hearing before the governor. They need not agree on its justification. -/
theorem intervention (chargesAmong : Talmud.Person → Prop)
    (sectNamedFor : Catalog.Entry → Prop)
    (seized heard : Talmud.Person → Nat)
    (removed : Talmud.Person → Talmud.Person → Nat)
    (caseMade : chargesAmong Catalog.judah ∧ sectNamedFor Catalog.nazareth)
    (first : seized Catalog.paul < removed Catalog.lysias Catalog.paul)
    (later : removed Catalog.lysias Catalog.paul < heard Catalog.paul) :
    chargesAmong Catalog.judah ∧ sectNamedFor Catalog.nazareth ∧ seized Catalog.paul < heard Catalog.paul := by
  exact ⟨caseMade.1,caseMade.2,by omega⟩

/-! Act.24.10 Act.24.11 Act.24.12 Act.24.13 | paul jerusalem | Which allegations does Paul challenge by appealing to observable conduct?
Paul counts twelve days since going up to Jerusalem for worship. He denies being found disputing or stirring crowds in the temple, synagogues or city and challenges the proof of the charges. The stated denials cover all three settings. Elapsed time is a separate claim and does not alone prove innocence. -/
theorem twelveDays (daysSince : Talmud.Person → Catalog.Entry → Nat)
    (temple synagogues city : Prop)
    (time : daysSince Catalog.paul Catalog.jerusalem = 12)
    (answer : ¬ temple ∧ ¬ synagogues ∧ ¬ city) :
    daysSince Catalog.paul Catalog.jerusalem = 12 ∧ ¬ (temple ∨ synagogues ∨ city) := by
  grind

/-! Act.24.14 Act.24.15 Act.24.16 |  | Does accepting the designation “way” concede disbelief in the law?
Paul distinguishes the name his accusers use from what he confesses. He affirms service to God, belief in the law and prophets and hope of resurrection for both just and unjust. He connects this hope with striving for a clear conscience. His confession is a counterexample to treating adherence to the way as denial of the law. -/
theorem confession (way law prophets justRise unjustRise clearConscienceSought : Prop)
    (faith : way ∧ law ∧ prophets)
    (hope : justRise ∧ unjustRise)
    (practice : clearConscienceSought) :
    ¬ (way → ¬ law) ∧ prophets ∧ justRise ∧ unjustRise ∧ clearConscienceSought := by
  grind

/-! Act.24.17 Act.24.18 Act.24.19 Act.24.20 Act.24.21 Act.23.6 | judah asia | How does the defence separate witnesses to the temple events from the council audience?
Paul recalls bringing alms and offerings and being found purified without a crowd or tumult. He says the Jews from Asia should be there to accuse him if they have a case. He invites those present to testify about the council, where he raised the question of resurrection. If even one council witness did not see the temple incident, council attendance alone cannot certify eyewitness knowledge of that incident. -/
theorem witnesses (fromRegion : Talmud.Person → Catalog.Entry → Prop)
    (atTemple atCouncil : Nat → Prop)
    (who : fromRegion Catalog.judah Catalog.asia)
    (distinction : ∃ p, atCouncil p ∧ ¬ atTemple p) :
    fromRegion Catalog.judah Catalog.asia ∧ ¬ ∀ p, atCouncil p → atTemple p := by
  grind

/-! Act.24.22 Act.24.23 | felix lysias paul | Does the adjournment forbid visitors?
Felix defers the hearing until Lysias comes down. The centurion must keep Paul but give him ease and permit his friends to attend him. The terms allow detention and access at once. -/
theorem delay (awaits : Talmud.Person → Talmud.Person → Prop)
    (guarded friendsAllowed : Talmud.Person → Prop)
    (delay : awaits Catalog.felix Catalog.lysias)
    (order : guarded Catalog.paul ∧ friendsAllowed Catalog.paul) :
    awaits Catalog.felix Catalog.lysias ∧ ¬ ∀ p, guarded p → ¬ friendsAllowed p := by
  grind

/-! Act.24.24 Act.24.25 Act.24.26 | felix drusilla judah paul jesus | Do repeated conversations establish that Felix accepted Paul’s message?
With Drusilla his Jewish wife, Felix hears Paul on faith in Jesus. Hearing of justice, chastity and judgement he fears and postpones the conversation. The account also gives hope of money as a reason for frequent interviews. Fear, further meetings and that expectation are compatible in one listener. -/
theorem audiences (spouse peopleOf hears expectsMoneyFrom : Talmud.Person → Talmud.Person → Prop)
    (speaksOf : Talmud.Person → Talmud.Person → Prop)
    (fears callsOften : Talmud.Person → Prop)
    (pair : spouse Catalog.felix Catalog.drusilla ∧ peopleOf Catalog.drusilla Catalog.judah)
    (faith : hears Catalog.felix Catalog.paul ∧ speaksOf Catalog.paul Catalog.jesus)
    (response : fears Catalog.felix ∧ expectsMoneyFrom Catalog.felix Catalog.paul ∧ callsOften Catalog.felix) :
    spouse Catalog.felix Catalog.drusilla ∧ peopleOf Catalog.drusilla Catalog.judah ∧ speaksOf Catalog.paul Catalog.jesus ∧ ∃ p, hears p Catalog.paul ∧ fears p ∧ expectsMoneyFrom p Catalog.paul ∧ callsOften p := by
  exact ⟨pair.1,pair.2,faith.2,Catalog.felix,faith.1,response⟩

/-! Act.24.26 Act.24.27 | felix festus paul judah | Does the end of the governor’s term release the prisoner?
After two years Portius Festus succeeds Felix. Felix, wishing to oblige the Jews, leaves Paul bound. The person holding the office changes while the person in custody remains Paul. The period is measured to the succession, without a date of release here. -/
theorem succession (successor leavesBound favours : Talmud.Person → Talmud.Person)
    (period : Nat)
    (time : period = 2)
    (office : successor Catalog.felix = Catalog.festus)
    (endState : leavesBound Catalog.felix = Catalog.paul ∧ favours Catalog.felix = Catalog.judah) :
    period = 2 ∧ favours Catalog.felix = Catalog.judah ∧ successor Catalog.felix ≠ Catalog.felix ∧ leavesBound Catalog.felix = Catalog.paul := by
  rw [office]
  exact ⟨time,endState.2,by decide,endState.1⟩

end Bible.ActsFelix
