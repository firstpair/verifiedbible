import Bible.Catalog

namespace Bible.LukeSupper

/-! Luk.22.1 Luk.22.2 Luk.22.3 Luk.22.4 Luk.22.5 Luk.22.6 | satan judas jesus | What obstacle to the plot does Judas’s proposed opportunity address?
As the feast approaches, the authorities fear the people. Judas, one of the twelve, discusses betrayal for money after Satan enters him. The opportunity he seeks is one without the multitude. The two descriptions agree on what presence would impede the plan. -/
theorem crowd (enters : Catalog.Entry → Talmud.Person → Prop)
    (betrays : Talmud.Person → Talmud.Person → Prop)
    (crowd sought : Nat → Prop)
    (approach : enters Catalog.satan Catalog.judas)
    (plan : betrays Catalog.judas Catalog.jesus)
    (condition : ∀ t, sought t → ¬ crowd t) :
    ∃ p, enters Catalog.satan p ∧ betrays p Catalog.jesus ∧ (∀ t, crowd t → ¬ sought t) := by
  exact ⟨_,approach,plan,fun t c h => condition t h c⟩

/-! Luk.22.7 Luk.22.8 Luk.22.9 Luk.22.10 Luk.22.11 Luk.22.12 Luk.22.13 | jesus peter john-g2491h pitcher-bearer passover-host | How do Peter and John identify which room to prepare on the day of the pasch?
Jesus sends Peter and John. The man carrying water leads to a house. The householder is to show the furnished room. If both follow the designated carrier and ask at the same house, both can receive the same room assignment. The two roles can be indexed without giving either a personal name. -/
theorem pitcher (sent follows asks : Talmud.Person → Talmud.Person → Prop)
    (room : Talmud.Person → Nat)
    (word : sent Catalog.jesus Catalog.peter ∧ sent Catalog.jesus Catalog.«john-g2491h»)
    (sign : ∀ p, sent Catalog.jesus p → follows p Catalog.«pitcher-bearer»)
    (host : ∀ p, follows p Catalog.«pitcher-bearer» → asks p Catalog.«passover-host»)
    (directions : ∀ p, asks p Catalog.«passover-host» → room p = room Catalog.«passover-host») :
    room Catalog.peter = room Catalog.«john-g2491h» := by
  exact (directions _ (host _ (sign _ word.1))).trans (directions _ (host _ (sign _ word.2))).symm

/-! Luk.22.14 Luk.22.15 Luk.22.16 Luk.22.17 Luk.22.18 Luk.22.19 Luk.22.20 |  | What separates the two mentions of the chalice in Luke’s order?
Jesus sits with the apostles and speaks of eating the pasch before suffering. A chalice is divided among them. The bread and the words of commemoration intervene before the chalice after supper. These are two mentions at different positions. The order by itself gives no count of physical vessels. -/
theorem chalice (first bread second : Nat)
    (order : first < bread ∧ bread < second) :
    first + 2 ≤ second ∧ (∃ cup : Nat → Nat, cup first = cup second) ∧ (∃ cup : Nat → Nat, cup first ≠ cup second) := by
  exact ⟨by omega,⟨fun _ => 0,rfl⟩,⟨id,show first ≠ second by omega⟩⟩

/-! Luk.22.20 Luk.22.21 Luk.22.22 Luk.22.23 Luk.22.24 Luk.22.3 | judas | What does the announcement about the betrayer establish before the disciples ask who it is?
The hand at the table establishes the betrayer’s presence. The disciples inquire about identity and then dispute greatness. The earlier narrative names Judas. For those at the meal the presence of at least one betrayer rules out a guarantee of loyalty from table fellowship. -/
theorem table (present betrays : Talmud.Person → Prop)
    (one : present Catalog.judas ∧ betrays Catalog.judas) : ¬ ∀ p, present p → ¬ betrays p := by
  grind

/-! Luk.22.24 Luk.22.25 Luk.22.26 Luk.22.27 Luk.22.28 Luk.22.29 Luk.22.30 | gentile israel | How can a future place of judgment coexist with a present call to serve?
Kings of the Gentiles illustrate authority, while those at the table are directed to serve. The promise to those who stayed speaks of a table in the kingdom and judgment of the twelve tribes of Israel. Under that charge, a great one among those who stayed would have both a duty of service and a promised role. -/
theorem service (exampleOf : Catalog.Entry → Prop)
    (tribes : Talmud.Person → Nat)
    (great stayed serves judges : Nat → Prop)
    (contrast : exampleOf Catalog.gentile)
    (rule : ∀ i, great i → serves i)
    (promise : ∀ i, stayed i → judges i)
    (number : tribes Catalog.israel = 12) :
    exampleOf Catalog.gentile ∧ tribes Catalog.israel = 12 ∧ ∀ i, great i ∧ stayed i → serves i ∧ judges i := by
  exact ⟨contrast,number,fun i h => ⟨rule i h.1,promise i h.2⟩⟩

/-! Luk.22.31 Luk.22.32 Luk.22.33 Luk.22.34 Luk.22.60 Luk.22.61 Luk.22.62 | satan peter | Does the warning to Simon exclude a future task after his denials?
Simon hears of Satan’s demand, the prayer for his faith and a task of strengthening his brethren upon turning back. Peter declares readiness. The prediction of three denials is recalled at the cockcrow. The instruction concerning a later return is compatible with the count of denials. -/
theorem sifting (demands : Catalog.Entry → Prop)
    (denials : Talmud.Person → Nat)
    (turns strengthens : Talmud.Person → Prop)
    (warning : demands Catalog.satan)
    (count : denials Catalog.peter = 3)
    (charge : turns Catalog.peter → strengthens Catalog.peter) :
    demands Catalog.satan ∧ ∃ p, denials p = 3 ∧ (¬ strengthens p → ¬ turns p) := by
  exact ⟨warning,_,count,fun n t => n (charge t)⟩

/-! Luk.22.35 Luk.22.36 Luk.22.37 Luk.22.38 Luk.10.4 Isa.53.12 |  | Does later permission to take a purse imply that the earlier company lacked necessities?
The disciples report no lack on the earlier mission. The later instruction changes what to take and is followed by a citation about being reckoned with the wicked. The reply mentions two swords. The instructions distinguish occasions even though no shortage is reported on the earlier one. -/
theorem purse (purse lacks : Nat → Prop)
    (first later : Nat)
    (thenRule : ¬ purse first)
    (report : ¬ lacks first)
    (nowRule : purse later) : first ≠ later ∧ ¬ ∀ t, ¬ purse t → lacks t := by
  grind

/-! Luk.22.39 Luk.22.40 Luk.22.41 Luk.22.42 Luk.22.43 Luk.22.44 Luk.22.45 Luk.22.46 | jesus olives-mount | How does Luke frame the prayer on Olivet with a repeated instruction?
On Olivet Jesus urges prayer against temptation. He withdraws, submits his request about the chalice to the Father’s will, is strengthened by an angel and prays longer. After the comparison of sweat with drops of blood he finds the disciples asleep and repeats the instruction. Both appeals enclose the prayer. -/
theorem prayer (place : Talmud.Person → Catalog.Entry)
    (first kneels rises second : Talmud.Person → Nat)
    (mount : place Catalog.jesus = Catalog.«olives-mount»)
    (sequence : first Catalog.jesus < kneels Catalog.jesus ∧ kneels Catalog.jesus < rises Catalog.jesus ∧ rises Catalog.jesus < second Catalog.jesus) :
    ∃ p, place p = Catalog.«olives-mount» ∧ first p + 3 ≤ second p := by
  exact ⟨_,mount,by omega⟩

/-! Luk.22.47 Luk.22.48 Luk.22.49 Luk.22.50 Luk.22.51 | judas jesus servant-at-arrest | Who receives the healing when the arresting party arrives?
Judas leads the multitude and approaches Jesus with a kiss. A follower strikes the servant of the high priest on the right ear. Jesus touches and heals the person just injured. The roles of the one approaching to betray and the one healed are distinct in the account. -/
theorem kiss (approaches heals : Talmud.Person → Talmud.Person → Prop)
    (wounded : Talmud.Person → Prop)
    (kiss : approaches Catalog.judas Catalog.jesus)
    (rightEar : wounded Catalog.«servant-at-arrest»)
    (touch : heals Catalog.jesus Catalog.«servant-at-arrest») :
    ∃ p q, approaches p Catalog.jesus ∧ wounded q ∧ heals Catalog.jesus q ∧ p ≠ q := by
  exact ⟨_,_,kiss,rightEar,touch,by decide⟩

/-! Luk.22.52 Luk.22.53 Luk.22.54 Luk.22.55 | jesus peter | What changes between the daily opportunities in the temple and the arrest?
Jesus contrasts earlier restraint in the temple with the armed approach at this hour. After the arrest Peter follows at a distance and joins the group at the fire. The earlier absence of seizure cannot show that no later seizure occurred. -/
theorem hour (seizedBefore seizedNow : Talmud.Person → Prop)
    (follows : Talmud.Person → Talmud.Person → Prop)
    (temple : ¬ seizedBefore Catalog.jesus)
    (now : seizedNow Catalog.jesus)
    (distance : follows Catalog.peter Catalog.jesus) :
    follows Catalog.peter Catalog.jesus ∧ ¬ (∀ p, ¬ seizedBefore p → ¬ seizedNow p) := by
  grind

/-! Luk.22.54 Luk.22.55 Luk.22.56 Luk.22.57 Luk.22.58 Luk.22.59 Luk.22.60 Luk.22.61 Luk.22.62 | peter galilee jesus | How does the third accusation differ from the first two, and what follows it?
The maid and a second speaker associate Peter with Jesus. About an hour later another points to Galilee. Peter gives his third denial, the cock crows and Jesus turns to look at him. The recognition of the warning precedes Peter’s departure in tears. The hour is approximate. -/
theorem fire (origin : Talmud.Person → Catalog.Entry)
    (looks : Talmud.Person → Talmud.Person → Nat)
    (first second third tears : Talmud.Person → Nat)
    (crow : Nat)
    (claim : origin Catalog.peter = Catalog.galilee)
    (order : first Catalog.peter < second Catalog.peter ∧ second Catalog.peter < third Catalog.peter ∧ third Catalog.peter ≤ crow ∧ crow ≤ looks Catalog.jesus Catalog.peter ∧ looks Catalog.jesus Catalog.peter < tears Catalog.peter) :
    origin Catalog.peter = Catalog.galilee ∧ first Catalog.peter + 3 ≤ tears Catalog.peter := by
  exact ⟨claim,by omega⟩

/-! Luk.22.63 Luk.22.64 Luk.22.65 Luk.22.66 Luk.22.67 Luk.22.68 Luk.22.69 Luk.22.70 Luk.22.71 | jesus | What outcomes does Jesus rule out for the two exchanges he describes at the council?
Mockery and blows precede the daylight council. Jesus says that a direct answer will meet unbelief and a question will meet neither response nor release. When the question turns to sonship the hearers say they have his own words. Their claim of sufficient testimony differs from a promise to believe him. -/
theorem council (speaks asks believed answered released : Talmud.Person → Prop)
    (direct : speaks Catalog.jesus → ¬ believed Catalog.jesus)
    (question : asks Catalog.jesus → ¬ answered Catalog.jesus ∧ ¬ released Catalog.jesus) :
    believed Catalog.jesus ∧ released Catalog.jesus → ¬ (speaks Catalog.jesus ∨ asks Catalog.jesus) := by
  grind

end Bible.LukeSupper
