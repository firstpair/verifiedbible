import Bible.Catalog

namespace Bible.ActsAgrippa

/-! Act.26.1 Act.26.2 Act.26.3 Act.26.4 Act.26.5 | agrippa paul judah jerusalem pharisee | Why does Paul single out Agrippa at the start of his answer?
Agrippa gives permission. Paul welcomes a hearer acquainted with Jewish customs and questions and asks for patience. He appeals to those who knew his early life at Jerusalem and could testify to his life as a Pharisee. Knowledge of customs and personal knowledge of that earlier life have different subjects. -/
theorem permission (permits knowsCustomsOf : Talmud.Person → Talmud.Person → Prop)
    (grewUp belongs : Talmud.Person → Catalog.Entry → Prop)
    (opening : permits Catalog.agrippa Catalog.paul ∧ knowsCustomsOf Catalog.agrippa Catalog.judah)
    (past : grewUp Catalog.paul Catalog.jerusalem ∧ belongs Catalog.paul Catalog.pharisee) :
    ∃ p q, permits p q ∧ knowsCustomsOf p Catalog.judah ∧ grewUp q Catalog.jerusalem ∧ belongs q Catalog.pharisee := by
  exact ⟨Catalog.agrippa,Catalog.paul,opening.1,opening.2,past⟩

/-! Act.26.6 Act.26.7 Act.26.8 | agrippa judah | What hope does Paul place alongside the charge against him?
Paul describes the promise to the fathers as the object of hope for the twelve tribes serving night and day. He tells Agrippa he is accused by the Jews for that hope and asks why the raising of the dead is thought incredible. The same object can figure both in the prayer of the tribes and in the account of the charge. -/
theorem sharedHope (addressed accusedBy : Talmud.Person → Prop)
    (tribes : Nat)
    (hope reasonForCharge : Nat)
    (king : addressed Catalog.agrippa)
    (number : tribes = 12)
    (charge : accusedBy Catalog.judah ∧ reasonForCharge = hope) :
    addressed Catalog.agrippa ∧ accusedBy Catalog.judah ∧ tribes = 12 ∧ ∃ p, p = hope ∧ p = reasonForCharge := by
  exact ⟨king,charge.1,number,hope,rfl,charge.2.symm⟩

/-! Act.26.9 Act.26.10 Act.26.11 Act.26.12 Act.26.13 Act.26.14 Act.26.15 | paul jesus nazareth jerusalem damascus hebrew | Who answers the man entrusted with authority against the name of Jesus?
Paul recalls opposing Jesus of Nazareth, imprisoning people in Jerusalem and pursuing them abroad. On the way to Damascus a light brighter than the sun surrounds the party at midday. After all fall he reports hearing a voice in Hebrew. Jesus identifies himself. The speaker is the one Paul had thought it his duty to oppose. -/
theorem voice (opposes speaksTo : Talmud.Person → Talmud.Person → Prop)
    (town imprisonedAt toward language : Talmud.Person → Catalog.Entry)
    (before : opposes Catalog.paul Catalog.jesus ∧ town Catalog.jesus = Catalog.nazareth)
    (road : imprisonedAt Catalog.paul = Catalog.jerusalem ∧ toward Catalog.paul = Catalog.damascus)
    (answer : speaksTo Catalog.jesus Catalog.paul ∧ language Catalog.jesus = Catalog.hebrew) :
    imprisonedAt Catalog.paul = Catalog.jerusalem ∧ toward Catalog.paul = Catalog.damascus ∧ ∃ p, town p = Catalog.nazareth ∧ opposes Catalog.paul p ∧ speaksTo p Catalog.paul ∧ language p = Catalog.hebrew := by
  exact ⟨road.1,road.2,Catalog.jesus,before.2,before.1,answer⟩

/-! Act.26.16 Act.26.17 Act.26.18 Act.26.19 Act.26.20 | paul gentile satan agrippa damascus jerusalem judea | How does the account of obedience correspond to the commission?
The commission concerns what Paul has seen and what will be shown later. It sends him to the nations to open eyes and turn from darkness and Satan’s power. Telling Agrippa he obeyed, Paul lists Damascus, Jerusalem, Judea and the Gentiles as audiences for repentance and corresponding deeds. The audience named in the commission recurs at the end of this list. -/
theorem witness (addresses : Talmud.Person → Talmud.Person → Prop)
    (sentTo : Talmud.Person → Catalog.Entry)
    (turnFrom : Catalog.Entry → Prop)
    (audiences : List Catalog.Entry)
    (call : sentTo Catalog.paul = Catalog.gentile ∧ turnFrom Catalog.satan)
    (answer : addresses Catalog.paul Catalog.agrippa)
    (report : audiences = [Catalog.damascus,Catalog.jerusalem,Catalog.judea,Catalog.gentile]) :
    addresses Catalog.paul Catalog.agrippa ∧ turnFrom Catalog.satan ∧ audiences.head? = some Catalog.damascus ∧ audiences.getLast? = some (sentTo Catalog.paul) ∧ audiences.Nodup := by
  rw [report,call.1]
  exact ⟨answer,call.2,rfl,rfl,by decide⟩

/-! Act.26.21 Act.26.22 Act.26.23 | judah jesus gentile moses | What does Paul claim about the range and content of his witness?
After recalling the attempt on his life in the temple, Paul credits divine help with his continuing testimony to small and great. He limits what he says to what Moses and the prophets anticipated. His account includes the suffering and raising of Christ and light to the Gentiles. Under that limitation the claim about light belongs within the anticipated message. -/
theorem continuity (oppositionAmong : Talmud.Person → Prop)
    (witness predictsWithProphets : Talmud.Person → Catalog.Entry → Prop)
    (threat : oppositionAmong Catalog.judah)
    (message : witness Catalog.jesus Catalog.gentile)
    (limit : ∀ g, witness Catalog.jesus g → predictsWithProphets Catalog.moses g) :
    oppositionAmong Catalog.judah ∧ predictsWithProphets Catalog.moses Catalog.gentile := by
  exact ⟨threat,limit _ message⟩

/-! Act.26.24 Act.26.25 Act.26.26 Act.26.27 | festus paul agrippa | Who accuses Paul of madness and whom does he ask about the prophets?
Festus interrupts, attributing madness to great learning. Paul denies the charge, appeals to the king’s acquaintance with events and asks Agrippa whether he believes the prophets. The man who interrupts and the one addressed by that last question are distinct. -/
theorem exchange (interrupts asks : Talmud.Person → Talmud.Person → Prop)
    (denies : Talmud.Person → Prop)
    (charge : interrupts Catalog.festus Catalog.paul)
    (reply : denies Catalog.paul)
    (question : asks Catalog.paul Catalog.agrippa) :
    interrupts Catalog.festus Catalog.paul ∧ denies Catalog.paul ∧ asks Catalog.paul Catalog.agrippa ∧ Catalog.festus ≠ Catalog.agrippa := by
  exact ⟨charge,reply,question,by decide⟩

/-! Act.26.27 Act.26.28 Act.26.29 | agrippa paul christians-nt | Does Paul’s wish extend to every feature of his situation?
Agrippa speaks of being persuaded to become a Christian. Paul extends his wish to all who hear him that day and expressly excepts his bonds. The king is included as a hearer, and the exception applies to him too. This does not say that he became a Christian. -/
theorem exceptBonds (hears wishesBondsFor : Talmud.Person → Prop)
    (mentions wishesFor : Talmud.Person → Catalog.Entry → Prop)
    (respondsTo : Talmud.Person → Talmud.Person → Prop)
    (reply : respondsTo Catalog.agrippa Catalog.paul ∧ mentions Catalog.agrippa Catalog.«christians-nt»)
    (listener : hears Catalog.agrippa)
    (wish : ∀ p, hears p → wishesFor p Catalog.«christians-nt» ∧ ¬ wishesBondsFor p) :
    respondsTo Catalog.agrippa Catalog.paul ∧ mentions Catalog.agrippa Catalog.«christians-nt» ∧ wishesFor Catalog.agrippa Catalog.«christians-nt» ∧ ¬ wishesBondsFor Catalog.agrippa := by
  exact ⟨reply.1,reply.2,wish _ listener⟩

/-! Act.26.30 Act.26.31 Act.26.32 Act.25.11 Act.25.12 | agrippa festus bernice paul caesar | Does Agrippa’s conditional establish that Paul was released?
Agrippa, Festus and Bernice rise with the others. They find nothing deserving death or bonds. Agrippa tells Festus that release would have been possible without the appeal. Paul has appealed. The conditional is compatible with either value for the possibility of release in that actual case, unless more is said. -/
theorem counterfactual (rises : Talmud.Person → Prop)
    (appeals : Talmud.Person → Catalog.Entry → Prop)
    (assembly : rises Catalog.agrippa ∧ rises Catalog.festus ∧ rises Catalog.bernice)
    (actual : appeals Catalog.paul Catalog.caesar) :
    rises Catalog.agrippa ∧ rises Catalog.festus ∧ rises Catalog.bernice ∧ ∀ possible : Prop, (¬ appeals Catalog.paul Catalog.caesar → possible) := by
  exact ⟨assembly.1,assembly.2.1,assembly.2.2,fun _ h => False.elim (h actual)⟩

end Bible.ActsAgrippa
