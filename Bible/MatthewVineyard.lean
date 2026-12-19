import Bible.Catalog

namespace Bible.MatthewVineyard

/-! Mat.20.1 Mat.20.2 Mat.20.3 Mat.20.4 Mat.20.5 Mat.20.6 Mat.20.7 Mat.20.8 |  | What does the instruction to begin with the last do to the five visits to the marketplace?
The first workers agree on a penny for the day. The owner returns about the third, sixth, ninth and eleventh hours, finding people still unhired. Reading the direction to pay from last to first as a reversal of cohorts gives the sixth-hour workers the same middle position. -/
theorem hiring :
    let calls := ["early","third","sixth","ninth","eleventh"]
  let pay := calls.reverse
  pay.head? = some "eleventh" ∧ pay.getLast? = some "early" ∧ pay[2]? = calls[2]? ∧ pay[2]? = some "sixth" ∧ pay.Nodup := by
  decide

/-! Mat.20.8 Mat.20.9 Mat.20.10 Mat.20.11 Mat.20.12 Mat.20.13 Mat.20.14 Mat.20.15 Mat.20.16 |  | Does a longer day of work guarantee a greater payment in this agreement?
The last cohort works one hour and receives a penny. The first had agreed on a penny and receive it too. The complaint concerns comparison with another gift. A rule requiring a strictly larger payment for every longer shift fails even though both recorded payments are made in full. -/
theorem penny (hours pay : Bool → Nat)
    (last : hours false = 1)
    (longer : 1 < hours true)
    (gift : pay false = 1)
    (agreed : pay true = 1) :
    pay true = pay false ∧ ¬ ∀ i j, hours i < hours j → pay i < pay j := by
  constructor
  · omega
  · intro h
    have := h false true (by omega)
    omega

/-! Mat.20.17 Mat.20.18 Mat.20.19 | jesus jerusalem gentile | Which handover is followed by a second in the prediction on the road?
Jesus takes the twelve aside on the ascent to Jerusalem. Betrayal to the chief priests and scribes and their condemnation precede delivery to the Gentiles. Mocking, scourging and crucifixion come before rising on the third day. The two deliveries have different recipients. -/
theorem ascent (goes : Talmud.Person → Catalog.Entry → Prop)
    (delivered : Talmud.Person → Catalog.Entry → Nat)
    (first sentence death rising : Nat)
    (road : goes Catalog.jesus Catalog.jerusalem)
    (trial : first < sentence ∧ sentence < delivered Catalog.jesus Catalog.gentile)
    (execution : delivered Catalog.jesus Catalog.gentile < death ∧ death < rising) :
    goes Catalog.jesus Catalog.jerusalem ∧ first < delivered Catalog.jesus Catalog.gentile ∧ sentence < rising := by
  exact ⟨road,by omega,by omega⟩

/-! Mat.20.20 Mat.20.21 Mat.20.22 Mat.20.23 Mat.20.24 | salome zebedee james john-g2491h jesus | Who are the two petitioners in relation to the other ten?
Matthew identifies the speaker as the mother of the sons of Zebedee. The index connects her with Salome. James and John are the brothers. The request for the two seats and the question of the chalice receive separate answers. The ten who object are the rest of the twelve. -/
theorem places (parents : Talmud.Person → Talmud.Person → List Talmud.Person)
    (answers : Talmud.Person → List Talmud.Person → Prop)
    (family : parents Catalog.salome Catalog.zebedee = [Catalog.james,Catalog.«john-g2491h»])
    (cup : answers Catalog.jesus [Catalog.james,Catalog.«john-g2491h»]) :
    let brothers := parents Catalog.salome Catalog.zebedee
  answers Catalog.jesus brothers ∧ brothers.Nodup ∧ brothers.length + 10 = 12 := by
  rw [family]
  exact ⟨cup,by decide,rfl⟩

/-! Mat.20.25 Mat.20.26 Mat.20.27 Mat.20.28 | gentile jesus | What distinguishes the model of greatness given to the twelve?
Jesus contrasts the dominion of Gentile princes with the requirement to serve. He invokes his own ministry and the giving of his life for many. Someone seeking first place while refusing to serve would fail this requirement regardless of power. -/
theorem minister (rulers : Catalog.Entry → Prop)
    (teaches : Talmud.Person → Prop)
    (first serves : Prop)
    (contrast : rulers Catalog.gentile ∧ teaches Catalog.jesus)
    (rule : first → serves) :
    rulers Catalog.gentile ∧ teaches Catalog.jesus ∧ (¬ serves → ¬ first) := by
  grind

/-! Mat.20.29 Mat.20.30 Mat.20.31 Mat.20.32 Mat.20.33 Mat.20.34 | jesus jericho david | Do the two calls for silence and for a response have the same effect near Jericho?
Two blind men call Jesus son of David as he leaves Jericho. The crowd’s rebuke prompts a louder repetition. Jesus stops and asks what they want. Their request for sight is followed by touch, immediate sight and following. The crowd’s order cannot be identified with the end of their appeals. -/
theorem jericho (leaves : Talmud.Person → Catalog.Entry → Prop)
    (address : Talmud.Person → Talmud.Person → Prop)
    (first rebuke again stop sight : Nat)
    (city : leaves Catalog.jesus Catalog.jericho)
    (title : address Catalog.jesus Catalog.david)
    (order : first < rebuke ∧ rebuke < again ∧ again < stop ∧ stop < sight) :
    leaves Catalog.jesus Catalog.jericho ∧ address Catalog.jesus Catalog.david ∧ first < again ∧ rebuke < stop ∧ again < sight := by
  exact ⟨city,title,by omega,by omega,by omega⟩

/-! Mat.21.1 Mat.21.2 Mat.21.3 Mat.21.4 Mat.21.5 Mat.21.6 Mat.21.7 | jesus bethphage olives-mount jerusalem | What does the errand near Bethphage require the two disciples to bring?
At Bethphage by the Mount of Olives, on the approach to Jerusalem, Jesus sends two disciples. The order, prophetic description and return all mention the ass and colt. The contingent answer to a challenge supplies no evidence that anyone actually objected. -/
theorem animals (sends : Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (mission : sends Catalog.jesus Catalog.bethphage Catalog.«olives-mount» Catalog.jerusalem) :
    let ordered := ["ass","colt"]
  let brought := ["ass","colt"]
  sends Catalog.jesus Catalog.bethphage Catalog.«olives-mount» Catalog.jerusalem ∧ brought = ordered ∧ brought.Nodup ∧ ∃ objection answer : Prop, (objection → answer) ∧ ¬ objection := by
  exact ⟨mission,rfl,by decide,False,False,id,id⟩

/-! Mat.21.8 Mat.21.9 Mat.21.10 Mat.21.11 | jesus david jerusalem nazareth galilee | Which terms in the acclamation and in the answer to the city refer to the same person?
As the crowd spreads garments and branches, the cry names the son of David. In Jerusalem the answer calls him Jesus the prophet from Nazareth of Galilee. A single person can be reached through the Davidic description and through the two geographic levels of the reply. -/
theorem entry (acclaims : Talmud.Person → Talmud.Person → Prop)
    (inCity : Talmud.Person → Catalog.Entry → Prop)
    (town : Talmud.Person → Catalog.Entry)
    (district : Catalog.Entry → Catalog.Entry)
    (cry : acclaims Catalog.jesus Catalog.david)
    (arrival : inCity Catalog.jesus Catalog.jerusalem)
    (answer : town Catalog.jesus = Catalog.nazareth ∧ district Catalog.nazareth = Catalog.galilee) :
    ∃ p, acclaims p Catalog.david ∧ inCity p Catalog.jerusalem ∧ district (town p) = Catalog.galilee := by
  exact ⟨_,cry,arrival,by rw [answer.1,answer.2]⟩

/-! Mat.21.12 Mat.21.13 Mat.21.14 Mat.21.15 Mat.21.16 | jesus david | Does the clearing of the courts imply that every person entering the temple was expelled?
Jesus expels traders and overturns the tables and seats. He calls the house a place of prayer. Blind and lame people come to him for healing. Children acclaim the son of David, to the indignation of the authorities. Retaining even one such visitor is incompatible with indiscriminate expulsion. -/
theorem temple (heals : Talmud.Person → Nat → Prop)
    (acclaims : Talmud.Person → Talmud.Person → Prop)
    (visitor expelled : Nat → Prop)
    (children : acclaims Catalog.jesus Catalog.david)
    (care : ∃ i, visitor i ∧ heals Catalog.jesus i ∧ ¬ expelled i) :
    acclaims Catalog.jesus Catalog.david ∧ ¬ ∀ i, visitor i → expelled i := by
  grind

/-! Mat.21.17 Mat.21.18 Mat.21.19 Mat.21.20 Mat.21.21 Mat.21.22 | jesus bethany | How does the move from the fig tree to the sea change the form of the claim?
After the night in Bethania the hungry traveller finds only leaves. The tree withers and the disciples ask how. Jesus speaks conditionally of moving a mountain into the sea and of prayer with belief. The reported withering and a conditional assurance need not entail a reported displacement of a mountain. -/
theorem figTree (stays : Talmud.Person → Catalog.Entry → Prop)
    (withered : Prop)
    (overnight : stays Catalog.jesus Catalog.bethany)
    (event : withered) :
    stays Catalog.jesus Catalog.bethany ∧ withered ∧ ∃ asks believes moved : Prop, (asks ∧ believes → moved) ∧ believes ∧ ¬ moved := by
  exact ⟨overnight,event,False,True,False,And.left,trivial,id⟩

/-! Mat.21.23 Mat.21.24 Mat.21.25 Mat.21.26 Mat.21.27 | jesus john | What makes the reply about baptism unattractive on either proposed answer?
Jesus asks about John’s baptism after being challenged on authority. The questioners anticipate a challenge about belief if they answer from heaven, and fear the crowd if they answer from men. Avoiding both consequences closes both proposed replies. They say they do not know, and the original question is left unanswered. -/
theorem dilemma (asks : Talmud.Person → Talmud.Person → Prop)
    (heaven men challenged fear : Prop)
    (question : asks Catalog.jesus Catalog.john)
    (one : heaven → challenged)
    (two : men → fear) :
    asks Catalog.jesus Catalog.john ∧ (¬ challenged ∧ ¬ fear → ¬ (heaven ∨ men)) := by
  grind

/-! Mat.21.28 Mat.21.29 Mat.21.30 Mat.21.31 Mat.21.32 | jesus john | What does comparing promises with performance show in the story of the two sons?
The first refuses and then repents and goes. The second assents but stays away. Jesus applies the contrast to the response to John. The two tests select different sons in all five editions. -/
theorem sons (pointsTo : Talmud.Person → Talmud.Person → Prop)
    (application : pointsTo Catalog.jesus Catalog.john) :
    let sons := [(1,false,true),(2,true,false)]
  pointsTo Catalog.jesus Catalog.john ∧ (sons.filter (fun s => s.2.1)).map Prod.fst = [2] ∧ (sons.filter (fun s => s.2.2)).map Prod.fst = [1] := by
  exact ⟨application,by decide,by decide⟩

/-! Mat.21.33 Mat.21.34 Mat.21.35 Mat.21.36 Mat.21.37 Mat.21.38 Mat.21.39 Mat.21.40 Mat.21.41 |  | What is the least number of messengers in the two delegations and the final sending?
The owner equips and leases a vineyard and later sends servants to receive fruit. The first group suffers three separately described attacks. The second is larger. Finally he sends his son, whom the tenants kill for the inheritance. Counting the first three as distinct yields a lower bound without fixing the size of either group. -/
theorem tenants (first second : Nat)
    (attacks : 3 ≤ first)
    (more : first < second) : 8 ≤ first + second + 1 ∧ 3 + 4 + 1 = 8 := by
  omega

/-! Mat.21.41 Mat.21.42 Mat.21.43 Mat.21.44 Mat.21.45 Mat.21.46 | pharisee jesus | How does recognition of the parable’s target differ from acting against the speaker?
After the answer about new tenants Jesus cites the rejected stone, speaks of fruit and warns about falling or being crushed. The chief priests and Pharisees recognize themselves. Fear of the crowds who regard him as a prophet intervenes between wanting and seizing. -/
theorem rejection (recognize seek seize : Catalog.Entry → Talmud.Person → Prop)
    (fear : Catalog.Entry → Prop)
    (target : recognize Catalog.pharisee Catalog.jesus)
    (aim : seek Catalog.pharisee Catalog.jesus)
    (crowds : fear Catalog.pharisee)
    (delay : ∀ g, fear g → ¬ seize g Catalog.jesus) :
    ∃ g, recognize g Catalog.jesus ∧ seek g Catalog.jesus ∧ ¬ seize g Catalog.jesus := by
  exact ⟨_,target,aim,delay _ crowds⟩

end Bible.MatthewVineyard
