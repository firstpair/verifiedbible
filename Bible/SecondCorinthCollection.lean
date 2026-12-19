import Bible.Catalog
import Bible.GospelReadings

namespace Bible.SecondCorinthCollection

/-! 2Co.8.1 2Co.8.2 2Co.8.3 2Co.8.4 | churches-macedonia macedonia | Does the Macedonian example make poverty a disqualification for participation?
Paul names the churches of Macedonia and reports joy under trial, deep poverty and eagerness beyond their means. They ask to share in the service. This is a counterexample to excluding a group from willingness on grounds of poverty. The report of willingness alone does not give an amount actually delivered. -/
theorem poverty (region : Catalog.Entry → Catalog.Entry)
    (poor eager seeksShare : Catalog.Entry → Prop)
    (place : region Catalog.«churches-macedonia» = Catalog.macedonia)
    (condition : poor Catalog.«churches-macedonia»)
    (response : eager Catalog.«churches-macedonia» ∧ seeksShare Catalog.«churches-macedonia») :
    ∃ g, region g = Catalog.macedonia ∧ poor g ∧ eager g ∧ seeksShare g := by
  exact ⟨Catalog.«churches-macedonia»,place,condition,response⟩

/-! 2Co.8.3 2Co.8.4 2Co.8.5 2Co.8.6 | churches-macedonia titus | What is ordered in the report of service and in the request to Titus?
The Macedonian churches gave themselves first to the Lord, then to the writers. Paul also asks Titus to complete a work he had begun among the readers. Each pair has its own order. A strict order inside both pairs does not establish an order between the pairs. -/
theorem beginning (toLord toWriters : Catalog.Entry → Nat)
    (began proposedEnd : Talmud.Person → Nat)
    (first : toLord Catalog.«churches-macedonia» < toWriters Catalog.«churches-macedonia»)
    (second : began Catalog.titus < proposedEnd Catalog.titus) :
    toLord Catalog.«churches-macedonia» ≠ toWriters Catalog.«churches-macedonia» ∧ began Catalog.titus ≠ proposedEnd Catalog.titus := by
  exact ⟨Nat.ne_of_lt first,Nat.ne_of_lt second⟩

/-! 2Co.8.6 2Co.8.7 2Co.8.8 2Co.8.9 | jesus | Is the comparison with others being presented as a command?
The appeal to abound in giving follows a list of other gifts. Paul describes a test of charity and expressly disclaims speaking by command. He also names Christ's becoming poor for others as an example. Even a request supported by an example can lack the stated force of a command. -/
theorem motive (exampleOf : Talmud.Person → Prop)
    (appeal test command : Prop)
    (request : appeal)
    (purpose : test)
    (comparison : exampleOf Catalog.jesus)
    (limit : ¬ command) : test ∧ ¬ (appeal ∧ exampleOf Catalog.jesus → command) := by
  grind

/-! 2Co.8.10 2Co.8.11 2Co.8.12 |  | What distinction does the request to finish make between intention and execution?
Paul recalls willingness and a beginning a year before. Completion is sought now, in proportion to what the readers actually have. If a proposed total exceeds the resources now held, willingness alone cannot make full transfer possible within that limit. No sum for the Corinthians is supplied. -/
theorem willing (available intended actual : Nat)
    (willing : Prop)
    (condition : willing)
    (limit : actual ≤ available)
    (more : available < intended) : ¬ (willing → actual = intended) := by
  intro h
  have := h condition
  omega

/-! 2Co.8.12 2Co.8.13 2Co.8.14 |  | When can a transfer meet the need while leaving a reserve?
Use the earlier balance argument with a proposed transfer. Giving at least the shortfall and retaining at least the reserve are simultaneously possible exactly when the donor has at least their sum. The bound on the transfer prevents subtraction on natural numbers from masking overspending. -/
theorem reserve (available reserve shortfall : Nat) :
    (∃ gift, gift ≤ available ∧ shortfall ≤ gift ∧ reserve ≤ available - gift) ↔ reserve + shortfall ≤ available := by
  constructor
  · rintro ⟨gift,cap,enough,kept⟩
    have h := (GospelReadings.balance available reserve gift cap).mp kept
    omega
  · intro h
    have cap : shortfall ≤ available := by omega
    exact ⟨shortfall,cap,Nat.le_refl _,(GospelReadings.balance _ _ _ cap).mpr h⟩

/-! 2Co.8.13 2Co.8.14 2Co.8.15 Exo.16.18 |  | If two equal needs exactly exhaust the available supply, which transfer leaves neither surplus nor shortage?
Paul quotes the report about measuring the gathered manna. In a two-person example with equal needs, put the higher store first and assume the total is exactly sufficient. Once both needs are met, the amount passed to the second person is uniquely determined. Equal individual needs are an assumption of this example. -/
theorem manna (high low need gift : Nat)
    (total : high + low = need + need)
    (lower : low ≤ need)
    (cap : gift ≤ high)
    (remaining : need ≤ high - gift)
    (met : need ≤ low + gift) : gift = need - low ∧ high - gift = need ∧ low + gift = need := by
  omega

/-! 2Co.8.16 2Co.8.17 2Co.8.18 2Co.8.19 | titus brother-praised | Do the request to Titus and his voluntary action exclude each other?
Titus accepts exhortation and goes willingly. The writers send with him a brother whose praise is in the gospel and whom the churches chose as a traveling companion. The letter supplies evidence for both urging and initiative in Titus without identifying him with the chosen brother. -/
theorem companions (urged willing selected : Talmud.Person → Prop)
    (answer : urged Catalog.titus ∧ willing Catalog.titus)
    (churches : selected Catalog.«brother-praised») :
    selected Catalog.«brother-praised» ∧ Catalog.titus ≠ Catalog.«brother-praised» ∧ ¬ (∀ p, urged p → ¬ willing p) := by
  exact ⟨churches,by decide,fun rule => rule _ answer.1 answer.2⟩

/-! 2Co.8.18 2Co.8.19 2Co.8.20 2Co.8.21 2Co.8.22 | brother-praised brother-diligent | Why would an account before God alone fail the writers' stated test?
The administration of an abundant gift brings a concern about blame. The writers explicitly look to what is good before God and before people, and describe two fellow workers with distinct recommendations. Under the conjunction they state, failure before either audience suffices to fail the test. -/
theorem oversight (beforeGod beforePeople sound : Prop)
    (commended tested : Talmud.Person → Prop)
    (first : commended Catalog.«brother-praised»)
    (second : tested Catalog.«brother-diligent»)
    (standard : sound → beforeGod ∧ beforePeople) :
    commended Catalog.«brother-praised» ∧ tested Catalog.«brother-diligent» ∧ ((¬ beforeGod ∨ ¬ beforePeople) → ¬ sound) := by
  grind

/-! 2Co.8.22 2Co.8.23 2Co.8.24 | jesus titus brother-praised brother-diligent | How many places are there in the party when a further brother is sent with them?
Titus is named as companion and fellow worker. The earlier brother and a second man known for diligence are described as emissaries of the churches in connection with the glory of Christ. Counting these two descriptions with the named companion gives three places in the delegation. The Greek closing note does not supply names for the two here. -/
theorem delegation (gloryOf : Talmud.Person → Prop)
    (description : gloryOf Catalog.jesus) :
    let party := [Catalog.titus,Catalog.«brother-praised»,Catalog.«brother-diligent»]
  gloryOf Catalog.jesus ∧ party.length = 3 ∧ party.Nodup ∧ party.tail.length = 2 := by
  exact ⟨description,by decide,by decide,by decide⟩

end Bible.SecondCorinthCollection
