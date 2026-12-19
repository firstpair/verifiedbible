import Bible.Catalog

namespace Bible.MatthewDebts

/-! Mat.18.1 Mat.18.2 Mat.18.3 Mat.18.4 Mat.18.5 | jesus | What changes when the question about the greatest is answered with a child?
Jesus puts a child among the disciples. Entry requires turning and becoming like children. Humbling oneself is associated with greatness, and receiving such a child in his name with receiving Jesus. These are different directions of implication. A claim to greatness inside the kingdom must still pass the entry test. -/
theorem child (receives : Talmud.Person → Prop)
    (great enters turns likeChild welcomes : Prop)
    (inside : great → enters)
    (entry : enters → turns ∧ likeChild)
    (welcome : welcomes → receives Catalog.jesus) :
    great ∧ welcomes → likeChild ∧ turns ∧ receives Catalog.jesus := by
  grind

/-! Mat.18.6 Mat.18.7 Mat.18.8 Mat.18.9 |  | Does the inevitability of offences remove individual responsibility?
The comparison with a millstone and the depth of the sea warns against causing a little one to stumble. The following sayings distinguish the occurrence of offences from the fate of the person causing one. The hand, foot and eye illustrate the priority of removing an occasion. If an offence has an agent, inevitability cannot ensure that every agent escapes the warning. -/
theorem millstone (causes warned : Nat → Prop)
    (occurs : ∃ p, causes p)
    (woe : ∀ p, causes p → warned p) : ¬ ∀ p, ¬ warned p := by
  grind

/-! Mat.18.10 Mat.18.11 Mat.18.12 Mat.18.13 Mat.18.14 |  | What is the difference between the number left in the mountains and the number sought?
The warning against despising a little one leads to a flock of a hundred with one missing. The search concerns the smaller group. The joy at recovery is compared with joy over the other ninety-nine. The arithmetic does not assume the search has already succeeded. -/
theorem hundred (left missing : Nat)
    (flock : left + missing = 100)
    (one : missing = 1) :
    left = 99 ∧ left - missing = 98 ∧ (∀ found ≤ missing, left + found = 100 ↔ found = missing) := by
  refine ⟨by omega,by omega,?_⟩
  intro found h
  omega

/-! Mat.18.15 Mat.18.16 Mat.18.17 | gentile | Can the final response be reached after the first private appeal succeeds?
The sequence moves from a private approach to additional hearers and then to the church only after refusals. Treating the offender as a heathen and publican is the final response. Under that sequence it requires refusal at each stage, and an early success interrupts it. -/
theorem stages (privateHeard groupHeard churchHeard takeOthers tellChurch : Prop)
    (asGroup : Catalog.Entry → Prop)
    (one : takeOthers → ¬ privateHeard)
    (two : tellChurch → takeOthers ∧ ¬ groupHeard)
    (three : asGroup Catalog.gentile → tellChurch ∧ ¬ churchHeard) :
    privateHeard ∨ groupHeard ∨ churchHeard → ¬ asGroup Catalog.gentile := by
  grind

/-! Mat.16.19 Mat.18.18 Mat.18.19 Mat.18.20 | peter | Which part of the promise to Peter recurs in the plural?
Binding and loosing on earth have their counterparts in heaven. The earlier address to Peter and the plural address share those implications. The next two sayings distinguish the agreement of two making a request from the gathering of two or three. Those numbers have a common case without being identical conditions. -/
theorem plural (given : Talmud.Person → Prop)
    (two three consent gathered answer present : Prop)
    (keys : given Catalog.peter)
    (prayer : two ∧ consent → answer)
    (meeting : (two ∨ three) ∧ gathered → present) :
    given Catalog.peter ∧ (two ∧ consent ∧ gathered → answer ∧ present) := by
  grind

/-! Mat.18.21 Mat.18.22 | peter jesus | How much larger is the number in the reply to Peter on the English multiplicative reading?
Peter proposes seven times. Jesus answers with seventy times seven. Reading these words as multiplication gives four hundred and ninety, an excess of four hundred and eighty-three over the proposal. The calculation makes no claim that forgiveness should cease at the next offence. -/
theorem seven (suggests answers : Talmud.Person → Nat)
    (proposal : suggests Catalog.peter = 7)
    (reply : answers Catalog.jesus = 70 * suggests Catalog.peter) :
    answers Catalog.jesus = 490 ∧ answers Catalog.jesus - suggests Catalog.peter = 483 := by
  omega

/-! Mat.18.23 Mat.18.24 Mat.18.25 Mat.18.26 Mat.18.27 Mat.18.28 Mat.18.29 Mat.18.30 |  | What assumption is needed before comparing the two sums owed in the parable?
The first servant owes ten thousand talents and is released from the debt. He demands a hundred pence from his fellow. The account uses different units. For any conversion giving a talent at least one whole penny, the first debt expressed in pence is at least a hundred times the second. No exact exchange rate is needed for this lower bound. -/
theorem units (pencePerTalent : Nat)
    (positive : 0 < pencePerTalent) :
    let first := 10000 * pencePerTalent
  let second := 100
  100 * second ≤ first ∧ second < first := by
  omega

/-! Mat.18.26 Mat.18.27 Mat.18.28 Mat.18.29 Mat.18.30 Mat.18.31 Mat.18.32 Mat.18.33 Mat.18.34 |  | Which response to a repeated plea brings the king’s rebuke?
Both servants ask for patience and promise payment. In the first encounter the king goes further and forgives the debt. In the second the released servant has his fellow imprisoned. The other servants report this reversal and the king recalls his own mercy. A uniform response to the same plea cannot describe the two encounters. -/
theorem patience (plea answer : Nat → String)
    (same : plea 1 = plea 2)
    (king : answer 1 = "release")
    (servant : answer 2 = "prison") :
    ¬ ∃ rule : String → String, ∀ i, answer i = rule (plea i) := by
  rintro ⟨rule,h⟩
  have eq : answer 1 = answer 2 := by rw [h 1,h 2,same]
  rw [king,servant] at eq
  exact (by decide : "release" ≠ "prison") eq

/-! Mat.18.32 Mat.18.33 Mat.18.34 Mat.18.35 |  | How does the closing application change the scope of the obligation?
The king asks why a specific fellow servant received no mercy. The conclusion requires forgiveness from the heart for each brother. Under that requirement even one exception defeats a claim of compliance, regardless of the number of people forgiven. -/
theorem everyBrother (brother forgives : Nat → Prop) :
    ¬ (∀ p, brother p → forgives p) ↔ ∃ p, brother p ∧ ¬ forgives p := by
  grind

/-! Mat.19.1 Mat.19.2 Mat.19.3 | jesus galilee jordan judea pharisee | Where does the next dispute occur relative to the move beyond Jordan?
Jesus leaves Galilee and comes to the borders of Judea beyond Jordan. Crowds follow and receive healing there. The question of the Pharisees about dismissal follows the change of region. The route records Jordan as the geographical reference without specifying a vessel. -/
theorem across (route : Talmud.Person → Catalog.Entry × Catalog.Entry × Catalog.Entry)
    (question : Catalog.Entry → Talmud.Person → Prop)
    (move : route Catalog.jesus = (Catalog.galilee,Catalog.jordan,Catalog.judea))
    (ask : question Catalog.pharisee Catalog.jesus) :
    ∃ p, question Catalog.pharisee p ∧ (route p).2 = (Catalog.jordan,Catalog.judea) ∧ (route p).1 ≠ (route p).2.2 := by
  refine ⟨_,ask,?_⟩
  rw [move]
  decide

/-! Mat.19.3 Mat.19.4 Mat.19.5 Mat.19.6 Mat.19.7 Mat.19.8 Mat.19.9 | moses | Does answering that Moses permitted something establish that he required it?
The Pharisees ask about every cause. The answer invokes the joining of two in creation. They restate the certificate as a command, and Jesus answers with permission on account of hardness and the qualification about remarriage. Even if every command implies permission, the reverse step would require an extra premise. -/
theorem permission (permits : Talmud.Person → Prop)
    (concession : permits Catalog.moses) :
    ∃ commands : Talmud.Person → Prop, (∀ p, commands p → permits p) ∧ permits Catalog.moses ∧ ¬ commands Catalog.moses := by
  exact ⟨fun _ => False,fun _ h => h.elim,concession,id⟩

/-! Mat.19.10 Mat.19.11 Mat.19.12 |  | Can the disciples’ inference about marrying be addressed to everyone in the same way?
The answer distinguishes capacity to receive the saying, then speaks of three cases, from birth, by others and for the kingdom. If a person lacks the stated condition for reception, listing the three cases cannot supply a universal claim of capacity. -/
theorem receive (given receives : Nat → Prop)
    (condition : ∀ p, receives p → given p)
    (lacks : ∃ p, ¬ given p) : ¬ ∀ p, receives p := by
  grind

/-! Mat.19.13 Mat.19.14 Mat.19.15 | jesus | Does rebuke by the disciples prevent the children from reaching Jesus?
The children are brought for blessing. The disciples rebuke, Jesus directs that they be allowed to come, and he lays hands on them before leaving. The final action rules out treating the rebuke as a successful permanent exclusion. -/
theorem children (blesses : Talmud.Person → Prop)
    (rebuke prevented : Prop)
    (objection : rebuke)
    (hands : blesses Catalog.jesus)
    (blocked : prevented → ¬ blesses Catalog.jesus) : ¬ (rebuke → prevented) := by
  grind

/-! Mat.19.16 Mat.19.17 Mat.19.18 Mat.19.19 Mat.19.20 Mat.19.21 Mat.19.22 | jesus | Does the young man’s claim cover the further invitation to follow?
Jesus lists four prohibitions, honour for parents and love for the neighbour. The young man claims observance and asks about what remains. The invitation to sell, give and follow is additional. His sorrowful departure shows why the six listed items cannot be substituted for a record of acceptance. -/
theorem youngMan (invites : Talmud.Person → Prop)
    (call : invites Catalog.jesus) :
    let commandments := ["murder","adultery","theft","false witness","honour parents","love neighbour"]
  let invitation := ["sell","give","follow"]
  invites Catalog.jesus ∧ commandments.length = 6 ∧ invitation.length = 3 ∧ invitation.any commandments.contains = false := by
  exact ⟨call,rfl,rfl,by decide⟩

/-! Mat.19.23 Mat.19.24 Mat.19.25 Mat.19.26 | jesus | Why does the answer to the disciples change the agent of possibility?
The comparison with a camel and a needle prompts a question about salvation. Jesus contrasts what is impossible with men and possible with God. The two assertions can hold together. Concluding impossibility without qualification would identify the two domains. -/
theorem camel (says : Talmud.Person → Prop)
    (human divine : Prop)
    (answer : says Catalog.jesus ∧ ¬ human ∧ divine) :
    says Catalog.jesus ∧ ¬ (divine → human) := by
  grind

/-! Mat.19.27 Mat.19.28 Mat.19.29 Mat.19.30 | peter jesus israel | What equality of numbers is given in the reply to Peter?
Peter asks about those who have left everything to follow. Jesus names twelve seats and twelve tribes of Israel. The hundredfold promise to a wider class and the reversal of first and last give no allocation of individual seats to tribes. Equal cardinalities alone permit at least two assignments. -/
theorem seats (asks : Talmud.Person → Talmud.Person → Prop)
    (tribes : Talmud.Person → Nat)
    (question : asks Catalog.peter Catalog.jesus)
    (number : tribes Catalog.israel = 12) :
    asks Catalog.peter Catalog.jesus ∧ (List.range 12).length = tribes Catalog.israel ∧ (List.range 12).reverse ≠ List.range 12 ∧ (List.range 12).reverse.Perm (List.range 12) := by
  exact ⟨question,by rw [List.length_range,number],by decide,List.reverse_perm _⟩

end Bible.MatthewDebts
