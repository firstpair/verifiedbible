import Bible.Catalog
import Bible.Conditions

namespace Bible.ActsWater

/-! Act.1.5 Act.11.15 Act.11.16 Act.11.17 | john peter cornelius | Why does Peter remember the earlier promise?
The promise concerns the gift of the Spirit. Peter identifies what happened to the new hearers with the earlier gift. The same description then applies to both. -/
theorem promise {Gift : Type} (promised : Gift → Prop) (first later : Gift)
    (same : first = later) (given : promised first) : promised later :=
  Bible.Conditions.equal_gifts promised first later same given

/-! Act.1.21 Act.1.22 Act.1.23 | john matthias peter | Would witnessing only the last day meet the stated condition?
The candidates must have accompanied the group throughout the stated interval. A witness absent at the baptism of John fails the condition even if present at the ascension. -/
theorem witness (start finish : Nat) (present : Nat → Prop) (days : start < finish)
    (late : present finish) (missed : ¬ present start) :
    present finish ∧ ¬ (∀ d, start ≤ d → d ≤ finish → present d) :=
  ⟨late, fun all => missed (all start (Nat.le_refl _) (Nat.le_of_lt days))⟩

/-! Act.2.38 Act.2.39 Act.2.40 Act.2.41 | peter jesus | Does the response of those who accepted the word count the entire audience?
Count the newly added people within the audience. Even if their number were known exactly, a positive remainder would make the audience larger. The narrator gives an approximate figure. -/
theorem invitation (added others audience : Nat) (partition : audience = added + others) :
    added ≤ audience ∧ (added = audience ↔ others = 0) := by
  omega

/-! Act.8.12 Act.8.13 Act.8.14 Act.8.15 Act.8.16 Act.8.17 | samaria philip simon-g4613m peter john-g2491h | At what point can Samaria distinguish baptism from reception of the Spirit?
The narrator describes an interval after baptism when the Spirit had yet to come upon the converts. The subsequent reception places the two events in strict order. -/
theorem samaria (water visit gift : Nat) (already : water ≤ visit) (pending : visit < gift) :
    water < gift ∧ water ≠ gift := by
  omega

/-! Act.8.13 Act.8.18 Act.8.19 Act.8.20 Act.8.21 | simon-g4613m philip peter | Does following Philip confer the authority Simon seeks?
Simon is described as baptized and as following Philip. Take Peter’s refusal as denying Simon a share in this ministry. Simon then refutes a proposed sufficient condition. -/
theorem simon {Person : Type} (baptized follows authorized : Person → Prop) (simon : Person)
    (a : baptized simon) (b : follows simon) (c : ¬ authorized simon) :
    ¬ ∀ x, baptized x → follows x → authorized x :=
  fun all => c (all simon a b)

/-! Act.9.17 Act.9.18 Act.9.19 Act.22.12 Act.22.13 Act.22.14 Act.22.15 Act.22.16 | paul ananias damascus | How does Paul’s retelling connect the speaker with the baptism?
In the first account Ananias comes to Saul, who regains sight and is baptized. Paul’s retelling supplies the invitation. With Saul and Paul identified, the invitation and response concern one recipient. -/
theorem damascus {Person : Type} (invited baptized : Person → Prop) (saul paul : Person)
    (aliasName : saul = paul) (call : invited paul) (response : baptized saul) :
    ∃ x, invited x ∧ baptized x :=
  ⟨paul,call,aliasName ▸ response⟩

/-! Act.9.43 Act.10.5 Act.10.6 Act.10.17 Act.10.18 Act.10.32 | peter simon-g4613n cornelius joppa | Which Simon is to be summoned from the seaside house?
Both directions identify the guest as Peter. The host is Simon the tanner. Projecting the guest out of the ordered pair gives a different directory entry from the host. -/
theorem lodging  : let lodging := (Catalog.«simon-g4613n»,Catalog.peter)
    lodging.2 = Catalog.peter ∧ lodging.1 ≠ lodging.2 := by
  decide

/-! Act.10.37 Act.10.38 Act.13.24 Act.13.25 Act.19.4 | john paul jesus peter | Whom does John’s preaching point toward?
Paul describes John’s message as directing belief toward the one who comes later. Identifying that person with Jesus transfers the direction of the message. -/
theorem beginning {Person : Type} (pointsTo : Person → Prop) (later jesus : Person)
    (message : pointsTo later) (identified : later = jesus) :
    pointsTo jesus ∧ ∃ p, pointsTo p ∧ p = jesus :=
  ⟨identified ▸ message,later,message,identified⟩

/-! Act.10.44 Act.10.45 Act.10.46 Act.10.47 Act.10.48 Act.11.15 Act.11.16 Act.11.17 Act.11.18 | peter cornelius caesarea | What premise supports Peter’s question about withholding water?
Peter appeals to an equal gift. Assume withholding is justified only where the gift differs. Under that premise, parity rules out withholding. The logical implication also runs back to that premise. -/
theorem withhold {Gift : Type} (ours theirs : Gift) (mayRefuse : Prop) :
    (mayRefuse → ours ≠ theirs) ↔ (ours = theirs → ¬ mayRefuse) :=
  ⟨fun h same deny => h deny same, fun h deny same => h same deny⟩

/-! Act.8.15 Act.8.16 Act.8.17 Act.10.44 Act.10.45 Act.10.46 Act.10.47 Act.10.48 Act.19.5 Act.19.6 | samaria caesarea ephesus peter paul | Do the three accounts follow a single order?
Read the water event in Caesarea as Peter’s command to baptize. Samaria and Ephesus place baptism before reception of the Spirit. Caesarea places the gift before the command. Neither strict order fits all three scenes. -/
theorem order (sw sg cg cw ew eg : Nat) (samaria : sw < sg) (caesarea : cg < cw)
    (ephesus : ew < eg) :
    sw < sg ∧ ew < eg ∧ ¬ (sw < sg ∧ cw < cg ∧ ew < eg) ∧
    ¬ (sg < sw ∧ cg < cw ∧ eg < ew) := by
  omega

/-! Act.16.30 Act.16.31 Act.16.32 Act.16.33 Act.16.34 | paul silas philippi | Are washing wounds and receiving baptism the same action?
In the first clause the jailer washes the prisoners’ wounds. In the second he receives baptism. If the recipients are distinct, the two descriptions cannot identify a single action with one recipient. -/
theorem jailer {Event Person : Type} (recipient : Event → Person) (washing baptism : Event)
    (prisoners jailer : Person) (a : recipient washing = prisoners)
    (b : recipient baptism = jailer) (apart : prisoners ≠ jailer) : washing ≠ baptism :=
  fun same => apart (a.symm.trans ((congrArg recipient same).trans b))

/-! Act.18.8 | crispus corinth paul | Does the reference to many Corinthians identify them all with one household?
The report describes the belief of the household and the response of many Corinthians. Knowing the first group believed and the second heard and believed leaves room for believers outside the household. -/
theorem crispus  : ∃ family hear believe : Bool → Prop,
    (∀ x, family x → believe x) ∧ (∀ x, hear x → believe x) ∧
    family true ∧ hear false ∧ ¬ family false :=
  ⟨fun x => x = true, fun _ => True, fun _ => True, fun _ _ => trivial,
    fun _ _ => trivial,rfl,trivial,by decide⟩

/-! Act.18.24 Act.18.25 Act.18.26 Act.18.27 Act.19.1 | apollos aquila priscilla ephesus corinth | Is Apollo one of the disciples Paul meets in Ephesus?
The narrative puts Apollo at Corinth during the meeting at Ephesus. Assume each person has one location at that time. Shared knowledge of John’s baptism does not make Apollo a member of the group. -/
theorem apollo {Person Place : Type} (whereAt : Person → Place) (group : Person → Prop)
    (apollo : Person) (corinth ephesus : Place) (away : whereAt apollo = corinth)
    (here : ∀ p, group p → whereAt p = ephesus) (apart : corinth ≠ ephesus) :
    ¬ group apollo :=
  fun member => apart (away.symm.trans (here apollo member))

/-! Act.19.1 Act.19.2 Act.19.3 Act.19.4 Act.19.5 Act.19.6 Act.19.7 | paul john jesus ephesus | Where does Paul’s explanation fall between the two baptisms?
The disciples report a prior baptism. Paul explains John’s testimony, the disciples are baptized in Jesus’ name, and then the Spirit comes upon them. The first and last events have at least two intermediate stages. -/
theorem ephesus (john explanation jesus gift : Nat) (a : john < explanation)
    (b : explanation < jesus) (c : jesus < gift) :
    john ≠ jesus ∧ 3 ≤ gift - john := by
  omega

/-! Act.4.24 Act.14.13 Act.14.14 Act.14.15 | barnabas paul lystra | What do the prayer and the appeal at Lystra have in common?
Both texts include the sea among the works of the Creator. Given the prayer’s premise that everything in the sea was also made, any inhabitant supplies a specific instance. -/
theorem creation {Thing : Type} (made inSea : Thing → Prop) (sea creature : Thing)
    (water : made sea) (contents : ∀ x, inSea x → made x) (lives : inSea creature) :
    made sea ∧ made creature :=
  ⟨water,contents creature lives⟩

/-! Act.13.4 Act.13.5 Act.13.6 Act.13.7 Act.13.8 Act.13.9 | bar-jesus paul sergius-paulus barnabas paphos cyprus | How many people are named by Saul, Paul, Bar-Jesu and Elymas?
The two pairs of names refer to the same two men in the encounter at Paphos. Replacing each alias leaves two distinct directory entries. -/
theorem paphos {Person : Type} (saul paul barJesus elymas : Person) (a : saul = paul)
    (b : barJesus = elymas) (different : paul ≠ elymas) :
    ∀ p, (p = saul ∨ p = paul ∨ p = barJesus ∨ p = elymas) ↔
      ((p = paul ∧ p ≠ elymas) ∨ (p = elymas ∧ p ≠ paul)) := by
  subst saul; subst barJesus; intro p; grind

/-! Act.13.50 Act.13.51 Act.13.52 | paul barnabas iconium | Do the coasts in this passage establish a voyage?
The travellers leave the district and go to Iconium. Departure and arrival alone are compatible with a journey entirely on land. A coastal keyword supplies no ship. -/
theorem border  : ∃ leaves arrives sails : Bool → Prop,
    (∀ t, leaves t → arrives t) ∧ leaves true ∧ ¬ sails true :=
  ⟨fun _ => True,fun _ => True,fun _ => False,fun _ _ => trivial,trivial,id⟩

/-! Act.17.14 Act.17.15 | paul silas timothy athens | Who remained behind when Paul was sent toward the sea?
Silas and Timothy stay behind while Paul travels on. A later request for both men to come is compatible with neither belonging to the departing party. -/
theorem escort (leaves called : Talmud.Person → Prop) (a : leaves Catalog.paul)
    (b : ¬ leaves Catalog.silas) (c : ¬ leaves Catalog.timothy)
    (request : called Catalog.silas ∧ called Catalog.timothy) :
    (∃ x, called x ∧ ¬ leaves x) ∧ ¬ (∀ x, called x → leaves x) ∧
    Catalog.paul ≠ Catalog.timothy :=
  ⟨⟨Catalog.timothy,request.2,c⟩,fun all => b (all _ request.1),fun h => c (h ▸ a)⟩

end Bible.ActsWater
