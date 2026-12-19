import Bible.Catalog

namespace Bible.LukeReturn

/-! Luk.17.1 Luk.17.2 Luk.17.3 Luk.17.4 |  | Why does the inevitability of offences give no individual an exemption from responsibility?
The warning with the millstone and sea addresses the person through whom an offence comes. The existence of such offences and the duty of each hearer to avoid them can both hold. The later instruction to forgive extends even to seven repentant returns in a day. -/
theorem offence (causes answerable : Nat → Prop)
    (offences : ∃ i, causes i)
    (woe : ∀ i, causes i → answerable i)
    (repents forgive : Fin 7 → Prop)
    (again : ∀ n, repents n)
    (rule : ∀ n, repents n → forgive n) : (∃ i, answerable i) ∧ (∀ n, forgive n) := by
  obtain ⟨i,h⟩ := offences
  exact ⟨⟨_,woe i h⟩,fun n => rule n (again n)⟩

/-! Luk.17.5 Luk.17.6 |  | Does the saying about a tree planted in the sea report an actual transplant?
The apostles ask for increased faith. The answer is conditional on faith compared with a mustard seed and a command to the mulberry tree. The conditional by itself fits both the absence of a command and the absence of the described response. -/
theorem mulberry (faith : Prop) : ∃ command obeys : Prop, (faith → command → obeys) ∧ ¬ command ∧ ¬ obeys := by
  exact ⟨False,False,fun _ h => h,id,id⟩

/-! Luk.17.7 Luk.17.8 Luk.17.9 Luk.17.10 |  | Which meal is prepared first when the servant comes back from work?
Returning from the field leads to preparing and serving the master’s meal before the servant’s own. The conclusion distinguishes performance of an obligation from a claim of special merit. In the sequence given, the end of field work is too early for the servant’s own meal. -/
theorem servant (field serves own : Nat)
    (order : field < serves ∧ serves < own) : field + 2 ≤ own ∧ own ≠ field := by
  omega

/-! Luk.17.11 Luk.17.12 Luk.17.13 Luk.17.14 | jesus samaria galilee jerusalem ten-lepers | When on the journey are the ten made clean?
On the way to Jerusalem through Samaria and Galilee the group stands at a distance and calls to Jesus. He sends them to the priests. The cleansing takes place as they go. It follows the appeal and the sending. No time of arrival before the priests is given. -/
theorem distance (route : Talmud.Person → Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (cry : Catalog.Entry → Talmud.Person → Nat)
    (sent cleansed : Catalog.Entry → Nat)
    (way : route Catalog.jesus Catalog.samaria Catalog.galilee Catalog.jerusalem)
    (order : cry Catalog.«ten-lepers» Catalog.jesus < sent Catalog.«ten-lepers» ∧ sent Catalog.«ten-lepers» < cleansed Catalog.«ten-lepers») :
    route Catalog.jesus Catalog.samaria Catalog.galilee Catalog.jerusalem ∧ cry Catalog.«ten-lepers» Catalog.jesus + 2 ≤ cleansed Catalog.«ten-lepers» := by
  exact ⟨way,by omega⟩

/-! Luk.17.14 Luk.17.15 Luk.17.16 Luk.17.17 Luk.17.18 Luk.17.19 Luk.10.33 | ten-lepers samaritan-thanks jesus samaria good-samaritan | What accounts for the nine in Jesus’ question?
Ten are cleansed. One returns to give thanks and is identified as a Samaritan. The nine count those missing from this return. They cannot be counted as nine failed cleansings. Sharing a regional description with the Samaritan in the road story does not merge their identities. -/
theorem nine (healed back : Catalog.Entry → Nat)
    (thanks : Talmud.Person → Talmud.Person → Prop)
    (region : Talmud.Person → Catalog.Entry)
    (ten : healed Catalog.«ten-lepers» = 10)
    (one : back Catalog.«ten-lepers» = 1)
    (returning : thanks Catalog.«samaritan-thanks» Catalog.jesus)
    (origin : region Catalog.«samaritan-thanks» = Catalog.samaria) :
    healed Catalog.«ten-lepers» - back Catalog.«ten-lepers» = 9 ∧ ∃ p, thanks p Catalog.jesus ∧ region p = Catalog.samaria ∧ p ≠ Catalog.«good-samaritan» := by
  exact ⟨by omega,_,returning,origin,by decide⟩

/-! Luk.17.20 Luk.17.21 Luk.17.22 Luk.17.23 Luk.17.24 Luk.17.25 | pharisee | How does the warning against following reports of a location relate to the image of lightning?
The Pharisees ask when the kingdom comes. The reply rejects pointing here or there. The disciples then hear that a summons to a place need not be followed. Lightning visible across the sky offers a comparison for that day, while suffering is explicitly placed first. -/
theorem lightning (asks : Catalog.Entry → Prop)
    (called follows : Nat → Prop)
    (suffers day : Nat)
    (question : asks Catalog.pharisee)
    (rule : ∀ i, called i → ¬ follows i)
    (first : suffers < day) :
    asks Catalog.pharisee ∧ day ≠ suffers ∧ ¬ ∃ i, called i ∧ follows i := by
  grind

/-! Luk.17.26 Luk.17.27 Luk.17.28 Luk.17.29 Luk.17.30 Gen.7.13 Gen.19.23 Gen.19.24 Gen.19.25 | noah lot sodom | What remains the same between Noe’s entry and Lot’s departure?
Ordinary activities continue up to the decisive day. Noe enters the ark and the flood comes. Lot goes out of Sodom and fire falls. Both comparisons connect a personal movement with a disaster on the corresponding day. Equality within each pair does not put the two disasters on one calendar day. -/
theorem days (entry : Talmud.Person → Nat)
    (exitDay : Talmud.Person → Catalog.Entry → Nat)
    (flood fire : Nat)
    (ark : entry Catalog.noah = flood)
    (city : exitDay Catalog.lot Catalog.sodom = fire) :
    (entry Catalog.noah = exitDay Catalog.lot Catalog.sodom ↔ flood = fire) ∧ (flood < fire → entry Catalog.noah < exitDay Catalog.lot Catalog.sodom) := by
  rw [ark,city]
  simp

/-! Luk.17.29 Luk.17.30 Luk.17.31 Luk.17.32 Luk.17.33 Gen.19.26 | a-wife-of-lot lot | Why is Lot’s wife recalled after the instructions about the roof and the field?
A person on the roof is told not to come down for goods. The person in the field is told not to turn back. Genesis supplies the action of Lot’s wife. An act of looking back fails the directional test even after leaving the place of danger. -/
theorem back (wife : Talmud.Person → Talmud.Person → Prop)
    (looks heeds : Talmud.Person → Prop)
    (kin : wife Catalog.«a-wife-of-lot» Catalog.lot)
    (action : looks Catalog.«a-wife-of-lot»)
    (warning : ∀ p, heeds p → ¬ looks p) : ∃ p, wife p Catalog.lot ∧ ¬ heeds p := by
  exact ⟨_,kin,fun h => warning _ h action⟩

/-! Luk.17.34 Luk.17.35 Luk.17.36 Luk.17.37 |  | How many pairs are mentioned before the question about where?
The English verse at 35 includes both grinding and working in a field. Together with the pair in one bed this gives three scenes, each with one taken and one left. Counting places in the examples gives six roles, divided equally. The closing question about where receives the image of the gathered eagles. -/
theorem pairs (bed mill field taken left : Nat)
    (pairs : bed = 2 ∧ mill = 2 ∧ field = 2)
    (oneEach : taken = 1 + 1 + 1)
    (total : taken + left = bed + mill + field) : taken + left = 6 ∧ left = taken := by
  omega

/-! Luk.18.1 Luk.18.2 Luk.18.3 Luk.18.4 Luk.18.5 Luk.18.6 Luk.18.7 Luk.18.8 | widow-persistent judge-unjust | What changes the unjust judge’s decision without changing his professed attitude?
The widow repeatedly asks for redress. At first the judge refuses. His eventual decision is attributed to her persistence and the prospect of being worn out. His own assessment of his regard for others has not changed. The application to prayer argues from even such a judge. -/
theorem widow (petitions rulesFor : Talmud.Person → Talmud.Person → Prop)
    (regards : Talmud.Person → Prop)
    (appeal : petitions Catalog.«widow-persistent» Catalog.«judge-unjust»)
    (decision : rulesFor Catalog.«judge-unjust» Catalog.«widow-persistent»)
    (attitude : ¬ regards Catalog.«judge-unjust») :
    ∃ p j, petitions p j ∧ rulesFor j p ∧ ¬ regards j := by
  exact ⟨_,_,appeal,decision,attitude⟩

/-! Luk.18.9 Luk.18.10 Luk.18.11 Luk.18.12 Luk.18.13 Luk.18.14 | pharisee | Which ranking is reversed when the two men leave the temple?
The Pharisee cites fasting and tithing and distinguishes himself from the publican. The latter asks for mercy. The judgment places the publican ahead in justification. These two orders cannot be the same if the first is the ranking claimed by the Pharisee. -/
theorem publican (claimed justified : Catalog.Entry → Nat)
    (collector : Catalog.Entry)
    (boast : claimed collector < claimed Catalog.pharisee)
    (verdict : justified Catalog.pharisee < justified collector) :
    collector ≠ Catalog.pharisee ∧ ¬ (∀ a b, claimed a < claimed b → justified a < justified b) := by
  constructor
  · intro h; rw [h] at boast; omega
  · intro h; have := h _ _ boast; omega

/-! Luk.18.15 Luk.18.16 Luk.18.17 | jesus | What does the saying about receiving the kingdom establish about entry?
Those bringing infants are rebuked. Jesus calls the children and forbids obstruction. The saying excludes entry without receiving the kingdom as a child. This yields a necessary condition for entrants. The conditional alone makes no promise about every individual child. -/
theorem children (calls : Talmud.Person → Prop)
    (receives enters : Nat → Prop)
    (invitation : calls Catalog.jesus)
    (rule : ∀ i, ¬ receives i → ¬ enters i) :
    calls Catalog.jesus ∧ ∀ i, enters i → receives i := by
  exact ⟨invitation,by grind⟩

/-! Luk.18.18 Luk.18.19 Luk.18.20 Luk.18.21 Luk.18.22 Luk.18.23 Exo.20.12 Exo.20.13 Exo.20.14 Exo.20.15 Exo.20.16 | jesus | What further request follows the ruler’s answer about the commandments?
Jesus names five commands, including honour of parents. The ruler claims to have observed them from youth. The next instruction joins sale, distribution to the poor and following. His sorrow accompanies the request. A claim to have observed five commands is compatible with still being asked for something. -/
theorem ruler (addresses : Talmud.Person → Prop)
    (claims : Fin 5 → Prop)
    (further sad : Prop)
    (answer : addresses Catalog.jesus)
    (allFive : ∀ i, claims i)
    (request : further)
    (reaction : sad) : addresses Catalog.jesus ∧ sad ∧ ¬ ((∀ i, claims i) → ¬ further) := by
  grind

/-! Luk.18.23 Luk.18.24 Luk.18.25 Luk.18.26 Luk.18.27 Luk.18.28 Luk.18.29 Luk.18.30 | jesus peter | How does the answer about possibility limit the inference from the camel comparison?
The difficulty of entry for the rich occasions the question of who can be saved. Jesus distinguishes what is impossible to men from what is possible with God. Peter then speaks of having left everything. The reply promises a return both now and in the time to come for the specified cause. -/
theorem possibility (answers leaves : Talmud.Person → Prop)
    (human divine leftForKingdom now later : Prop)
    (reply : answers Catalog.jesus)
    (contrast : ¬ human ∧ divine)
    (report : leaves Catalog.peter)
    (promise : leftForKingdom → now ∧ later) :
    answers Catalog.jesus ∧ leaves Catalog.peter ∧ ¬ (divine → human) ∧ (¬ later → ¬ leftForKingdom) := by
  grind

/-! Luk.18.31 Luk.18.32 Luk.18.33 Luk.18.34 | jesus jerusalem gentile | Does hearing what is about to happen imply that the twelve understood it?
Jesus takes them aside on the way to Jerusalem. The prediction orders delivery to the Gentiles, mistreatment, death and rising on the third day. The explicit failure of understanding distinguishes being addressed from grasping the account. -/
theorem prediction (travels mentions : Talmud.Person → Catalog.Entry → Prop)
    (understands : Prop)
    (road : travels Catalog.jesus Catalog.jerusalem)
    (word : mentions Catalog.jesus Catalog.gentile)
    (hidden : ¬ understands)
    (handover death rising : Nat)
    (order : handover < death ∧ death < rising) :
    travels Catalog.jesus Catalog.jerusalem ∧ ¬ (mentions Catalog.jesus Catalog.gentile → understands) ∧ handover + 2 ≤ rising := by
  exact ⟨road,fun h => hidden (h word),by omega⟩

/-! Luk.18.35 Luk.18.36 Luk.18.37 Luk.18.38 Luk.18.39 | blind-near-jericho jericho jesus nazareth david | What does the blind man add to the crowd’s identification of the passer-by?
As Jesus approaches Jericho the blind beggar is told that Jesus of Nazareth is passing. He cries out to the son of David and repeats the address despite rebuke. The town and the ancestor identify the same passer-by in two different ways. -/
theorem titles (near : Talmud.Person → Catalog.Entry → Prop)
    (hears : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (calls : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (road : near Catalog.«blind-near-jericho» Catalog.jericho)
    (crowd : hears Catalog.«blind-near-jericho» Catalog.jesus Catalog.nazareth)
    (appeal : calls Catalog.«blind-near-jericho» Catalog.jesus Catalog.david) :
    ∃ p q, near p Catalog.jericho ∧ hears p q Catalog.nazareth ∧ calls p q Catalog.david := by
  exact ⟨_,_,road,crowd,appeal⟩

/-! Luk.18.39 Luk.18.40 Luk.18.41 Luk.18.42 Luk.18.43 | blind-near-jericho jesus | Who goes from being rebuked by those in front to following Jesus?
The beggar persists, is brought near and specifies his request for sight. He sees immediately, follows and glorifies God. The people who observe the event then give praise. The recipient’s changed capacity and the public response are distinguishable outcomes. -/
theorem sight (rebuked sees : Talmud.Person → Prop)
    (follows : Talmud.Person → Talmud.Person → Prop)
    (praise : Prop)
    (before : rebuked Catalog.«blind-near-jericho»)
    (after : sees Catalog.«blind-near-jericho» ∧ follows Catalog.«blind-near-jericho» Catalog.jesus)
    (crowd : praise) : praise ∧ ∃ p, rebuked p ∧ sees p ∧ follows p Catalog.jesus := by
  exact ⟨crowd,_,before,after⟩

end Bible.LukeReturn
