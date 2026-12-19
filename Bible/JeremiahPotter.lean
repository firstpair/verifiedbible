import Bible.Catalog

namespace Bible.JeremiahPotter

/-! Jer.16.1 Jer.16.2 Jer.16.3 Jer.16.4 |  | Why does the command concerning children carry a place restriction?
The warning concerns sons and daughters born in this land and the parents there who will die without burial. A local prohibition alone cannot exclude a family in every possible place. -/
theorem household : ∃ born : Bool → Prop, ¬ born true ∧ born false ∧ ¬ (∀ p, ¬ born p) := by
  refine ⟨fun p => p = false,by decide,rfl,?_⟩
  exact fun h => h false rfl

/-! Jer.16.5 Jer.16.6 Jer.16.7 Jer.16.8 Jer.16.9 | israel | Which opposite occasions are silenced in Israel?
Bread and cup for mourners disappear, and so do feasting and the voices of bride and bridegroom. The two prohibitions close separate ways of joining a household. If these are the available invitations, no permitted visit remains. -/
theorem tables (mourning wedding invited : Talmud.Person → Nat → Prop)
    (choices : ∀ i, invited Catalog.israel i → mourning Catalog.israel i ∨ wedding Catalog.israel i) :
    ¬ ∃ i, invited Catalog.israel i ∧ ¬ mourning Catalog.israel i ∧ ¬ wedding Catalog.israel i := by
  grind

/-! Jer.16.10 Jer.16.11 Jer.16.12 Jer.16.13 |  | How does the answer to the people’s question rule out blaming only their fathers?
Their fathers forsook the law. The present generation is charged with doing worse and is sent to serve other gods in an unfamiliar land. In any nonnegative measure of offences a strict increase rules out a blameless second generation. -/
theorem worse (past now : Nat)
    (worse : past < now) : 0 < now ∧ now - past ≥ 1 := by
  omega

/-! Jer.16.14 Jer.16.15 | egypt israel | What changes in the future oath about bringing Israel home?
The remembered route out of Egypt gives way to the return from the north and all the lands of dispersal. Both descriptions retain the same people even if their points of departure differ. -/
theorem twoDepartures (north : Catalog.Entry)
    (distinct : north ≠ Catalog.egypt) :
    let exodus := (Catalog.israel,Catalog.egypt)
  let gathering := (Catalog.israel,north)
  exodus.1 = gathering.1 ∧ exodus ≠ gathering := by
  simp [Ne.symm distinct]

/-! Jer.16.16 Jer.16.17 Jer.16.18 |  | Does the dispatch to the hills simply repeat the mission of the fishers?
The fishers go first, then hunters search even the holes in the rocks. Under a model in which the second search reaches every person missed by the first, nobody escapes both. The order itself excludes simultaneous dispatch. -/
theorem fishers (fish hunt : Nat)
    (net tracked : Nat → Prop)
    (afterward : fish < hunt)
    (cover : ∀ i, ¬ net i → tracked i) : fish ≠ hunt ∧ ¬ ∃ i, ¬ net i ∧ ¬ tracked i := by
  grind

/-! Jer.16.19 Jer.16.20 Jer.16.21 | gentile | What distinction do the incoming nations make about inherited gods?
They can receive objects handed down by their fathers while declaring them worthless. A manufactured object can thus be an inheritance and fail the test of divinity at once. -/
theorem inherited (inherits : Catalog.Entry → Nat → Prop)
    (made divine : Nat → Prop)
    (legacy : ∃ x, inherits Catalog.gentile x ∧ made x)
    (challenge : ∀ x, made x → ¬ divine x) : ¬ ∀ x, inherits Catalog.gentile x → divine x := by
  grind

/-! Jer.17.1 Jer.17.2 Jer.17.3 Jer.17.4 | judah | Why can dispossession leave the record of Juda’s sin intact?
The iron pen marks the tablet of the heart and the horns of the altars. Loss of treasure and land affects holdings. An operation clearing those fields alone preserves both inscriptions. -/
theorem engraving (heart altar land wealth : Talmud.Person → Nat) :
    let after := (heart Catalog.judah, altar Catalog.judah, land Catalog.judah - land Catalog.judah, wealth Catalog.judah - wealth Catalog.judah)
  after.1 = heart Catalog.judah ∧ after.2.1 = altar Catalog.judah ∧ after.2.2 = (0,0) := by
  simp

/-! Jer.17.5 Jer.17.6 Jer.17.7 Jer.17.8 |  | Does the promise to the waterside tree amount to exemption from drought?
Dry salt land contrasts with roots reaching moisture. Heat can arrive while the leaf stays green and fruit continues. One dry, fruitful season disproves an inference from fruit to the absence of drought. -/
theorem roots (dry green fruit : Nat → Prop)
    (t : Nat)
    (drought : dry t)
    (rooted : ∀ n, dry n → green n ∧ fruit n) : green t ∧ ¬ (∀ n, fruit n → ¬ dry n) := by
  grind

/-! Jer.17.9 Jer.17.10 Jer.17.11 |  | Which ledger entry changes when unjust riches leave in midlife?
The search of the heart and recompense according to conduct precede the partridge simile. With a stable original holding and an unjust increment, loss of exactly that increment restores the original balance. -/
theorem partridge (own gain : Nat)
    (unjust : 0 < gain) : own + gain - gain = own ∧ own + gain - gain < own + gain := by
  omega

/-! Jer.17.12 Jer.17.13 Jer.17.14 | israel | What do those who abandon Israel’s hope leave behind?
The throne and sanctuary lead into the image of a vein of living water. If forsaking the source entails shame, someone spared that consequence cannot be among those who left it. The plea for healing does not assert that everyone stayed. -/
theorem vein (forsakes : Nat → Talmud.Person → Prop)
    (shamed : Nat → Prop)
    (warning : ∀ i, forsakes i Catalog.israel → shamed i) :
    ∀ i, ¬ shamed i → ¬ forsakes i Catalog.israel := by
  grind

/-! Jer.17.15 Jer.17.16 Jer.17.17 Jer.17.18 |  | Why would a reversal of the plea about terror matter?
The challenge asks where the word is, while the speaker distinguishes following a shepherd from being pursued. The requested distribution of shame excludes the speaker from the class of his own persecutors. -/
theorem pursuit (persecutes ashamed : Nat → Prop)
    (me : Nat)
    (spared : ¬ ashamed me)
    (plea : ∀ i, persecutes i → ashamed i) : ¬ persecutes me := by
  grind

/-! Jer.17.19 Jer.17.20 Jer.17.21 Jer.17.22 Jer.17.23 | people-s-gate judah jerusalem | Why can a check at the people’s gate alone miss a Sabbath violation?
Jeremias must stand both where the kings of Juda enter and at all the gates of Jerusalem. If the royal gate is a city gate, the general ban covers it. An unchecked second gate would still matter to the universal condition. -/
theorem gates (gate : Catalog.Entry → Catalog.Entry → Prop)
    (usedBy : Catalog.Entry → Talmud.Person → Prop)
    (load : Catalog.Entry → Prop)
    (royal : usedBy Catalog.«people-s-gate» Catalog.judah)
    (there : gate Catalog.«people-s-gate» Catalog.jerusalem) :
     (∀ g, gate g Catalog.jerusalem → ¬ load g) → usedBy Catalog.«people-s-gate» Catalog.judah ∧ ¬ load Catalog.«people-s-gate» ∧ ¬ ∃ g, gate g Catalog.jerusalem ∧ load g := by
  grind

/-! Jer.17.24 Jer.17.25 Jer.17.26 Jer.17.27 | jerusalem david judah benjamin shephelah negeb | Which traffic remains possible under the Sabbath restriction?
Compliance promises royal entry on David’s throne and offerings from Juda, Benjamin, the plain and the south. The threatened fire concerns disobedience. The restriction on burdens leaves the promised arrivals in the description of a compliant city. -/
theorem traffic (keeps burns : Catalog.Entry → Prop)
    (entry : Talmud.Person → Catalog.Entry → Prop)
    (brings : String → Prop)
    (king : keeps Catalog.jerusalem → entry Catalog.david Catalog.jerusalem)
    (pilgrims : keeps Catalog.jerusalem → ∀ s ∈ [Catalog.judah.slug,Catalog.benjamin.slug,Catalog.shephelah.slug,Catalog.negeb.slug], brings s)
    (fire : ¬ keeps Catalog.jerusalem → burns Catalog.jerusalem) :
    ¬ burns Catalog.jerusalem → entry Catalog.david Catalog.jerusalem ∧ brings Catalog.benjamin.slug ∧ brings Catalog.negeb.slug := by
  intro h
  have k : keeps Catalog.jerusalem := by grind
  exact ⟨king k,pilgrims k _ (by simp),pilgrims k _ (by simp)⟩

/-! Jer.18.1 Jer.18.2 Jer.18.3 Jer.18.4 Jer.18.5 Jer.18.6 | jeremiah israel | Who receives the message and what persists when the potter starts over?
The word comes to Jeremias. At the wheel he sees a second form made from the clay of the broken vessel. Israel is compared to what is in the potter’s hand. Keeping the material fixed is consistent with a different form. -/
theorem wheel (receives concerns : Talmud.Person → Prop)
    (word : receives Catalog.jeremiah ∧ concerns Catalog.israel)
    (clay a b : Nat)
    (change : a ≠ b) :
    receives Catalog.jeremiah ∧ concerns Catalog.israel ∧ (clay,a).1 = (clay,b).1 ∧ (clay,a) ≠ (clay,b) := by
  grind

/-! Jer.18.7 Jer.18.8 Jer.18.9 Jer.18.10 |  | Which changes of conduct alter an announced outcome in the two directions?
A threatened nation can repent and avert the evil. A promised planting can be withdrawn after disobedience. An unchanged outcome in either case excludes its corresponding reversal condition, given the announcement. -/
theorem reconsider (threat repent harm promise rebel benefit : Prop)
    (mercy : threat → repent → ¬ harm)
    (withdraw : promise → rebel → ¬ benefit) :
    (threat ∧ harm → ¬ repent) ∧ (promise ∧ benefit → ¬ rebel) := by
  grind

/-! Jer.18.11 Jer.18.12 Jer.18.13 | judah jerusalem israel | What distinguishes the reply to the potter from a request for another chance?
Juda and Jerusalem are told to turn. The answer announces a settled course, and the appeal to the nations asks who has heard the like of Israel’s conduct. A refusal following an invitation disproves any implication from summons alone to compliance. -/
theorem resolve (called refused heardOf : String → Prop)
    (appeal : called Catalog.judah.slug ∧ called Catalog.jerusalem.slug)
    (reply : refused Catalog.jerusalem.slug)
    (report : heardOf Catalog.israel.slug) :
    called Catalog.judah.slug ∧ heardOf Catalog.israel.slug ∧ ¬ (∀ x, called x → ¬ refused x) := by
  grind

/-! Jer.18.14 Jer.18.15 Jer.18.16 Jer.18.17 | hermon-mount lebanon | Which geographic identification is needed to compare the running water with the abandoned path?
The English line names Libanus. The directory also indexes Mount Hermon. A perennial source anywhere within that reading suffices for the contrast with leaving the old paths. It requires no equality of mountain and region. -/
theorem snow (within : Catalog.Entry → Catalog.Entry → Prop)
    (flows : Catalog.Entry → Nat → Prop)
    (reading : within Catalog.«hermon-mount» Catalog.lebanon)
    (water : ∀ t, flows Catalog.«hermon-mount» t) :
    ∃ x, within x Catalog.lebanon ∧ ∀ t, flows x t := by
  exact ⟨Catalog.«hermon-mount»,reading,water⟩

/-! Jer.18.18 Jer.18.19 Jer.18.20 Jer.18.21 Jer.18.22 Jer.18.23 | jeremiah | Can confidence in the office of prophet be combined with refusing a particular prophet a hearing?
The plotters expect the word to survive and propose ignoring Jeremias. He recalls intercession on their behalf and accuses them of digging a pit. Another voice satisfying an existential claim gives no hearing to the intercessor. -/
theorem pit (prophet heard pleads : Talmud.Person → Prop)
    (office : ∃ p, prophet p ∧ heard p)
    (ignored : ¬ heard Catalog.jeremiah)
    (defence : pleads Catalog.jeremiah) :
    pleads Catalog.jeremiah ∧ ∃ p, prophet p ∧ heard p ∧ p ≠ Catalog.jeremiah := by
  grind

/-! Jer.19.1 Jer.19.2 Jer.19.3 Jer.19.4 Jer.19.5 Jer.19.6 | israel judah jerusalem potsherd-gate topheth | Does renaming the valley change the destination of the elders?
They accompany the bottle to the valley by the earthen gate. The proclamation to Juda and Jerusalem in the name of the God of Israel gives the site a new name because of innocent blood. An itinerary can retain both its entry and destination under relabelling. -/
theorem valley (address : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (call : address Catalog.israel Catalog.judah Catalog.jerusalem) :
    let stop := fun label : String => ((Catalog.«potsherd-gate»,Catalog.topheth),label)
  address Catalog.israel Catalog.judah Catalog.jerusalem ∧ (stop "Ennom").1 = (stop "valley of slaughter").1 := by
  exact ⟨call,rfl⟩

/-! Jer.19.7 Jer.19.8 Jer.19.9 Jer.19.10 Jer.19.11 Jer.19.12 Jer.18.3 Jer.18.4 | topheth judah jerusalem | Can the outcome at the wheel be used as a general rule for the bottle?
The siege defeats the counsel of Juda and Jerusalem. Before witnesses at Topheth a finished bottle is broken beyond repair. This differs from reworking clay at the wheel. Any rule making all broken things repairable fails on the latter sign. -/
theorem shards (broken repaired : Nat → Prop)
    (sign : Catalog.Entry → Talmud.Person → Catalog.Entry → Nat)
    (clay : Nat)
    (wheel : repaired clay)
    (vessel : broken (sign Catalog.topheth Catalog.judah Catalog.jerusalem) ∧ ¬ repaired (sign Catalog.topheth Catalog.judah Catalog.jerusalem)) :
    clay ≠ sign Catalog.topheth Catalog.judah Catalog.jerusalem ∧ ¬ ∀ x, broken x → repaired x := by
  grind

/-! Jer.19.13 Jer.19.14 Jer.19.15 | jeremiah topheth israel jerusalem judah | What brings houses within the comparison to Topheth?
The roof offerings identify the houses in Jerusalem, including royal houses of Juda. Jeremias returns from Topheth to announce the judgment in the court. A roof used in this way remains within the comparison even when the owner is royal. -/
theorem roofs (returnsFrom : Talmud.Person → Catalog.Entry → Prop)
    (proclaims : Talmud.Person → Talmud.Person → Prop)
    (royal : Talmud.Person → Nat → Prop)
    (roof : Catalog.Entry → Nat → Prop)
    (likeSite : Nat → Catalog.Entry → Prop)
    (mission : returnsFrom Catalog.jeremiah Catalog.topheth ∧ proclaims Catalog.jeremiah Catalog.israel)
    (rule : ∀ h, roof Catalog.jerusalem h → likeSite h Catalog.topheth) :
    proclaims Catalog.jeremiah Catalog.israel ∧ ∀ h, royal Catalog.judah h ∧ roof Catalog.jerusalem h → likeSite h Catalog.topheth := by
  grind

/-! Jer.20.1 Jer.20.2 Jer.20.3 | pashhur-h6583i immer jeremiah benjamin-gate | Which Phassur holds the prophet at the upper gate?
The priest is the son of Emmur. He hears the prophecy, strikes Jeremias and releases him the next day from the stocks by the gate of Benjamin. The change of designation follows release, preserving the identity of the officer. -/
theorem stocks (sonOf : Talmud.Person → Talmud.Person → Prop)
    (held : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (freed renamed : Talmud.Person → Nat)
    (priest : sonOf Catalog.«pashhur-h6583i» Catalog.immer)
    (nextDay : freed Catalog.jeremiah = held Catalog.«pashhur-h6583i» Catalog.jeremiah Catalog.«benjamin-gate» + 1)
    (later : freed Catalog.jeremiah ≤ renamed Catalog.«pashhur-h6583i») :
    sonOf Catalog.«pashhur-h6583i» Catalog.immer ∧ held Catalog.«pashhur-h6583i» Catalog.jeremiah Catalog.«benjamin-gate» < renamed Catalog.«pashhur-h6583i» := by
  grind

/-! Jer.20.4 Jer.20.5 Jer.20.6 | judah babylon pashhur-h6583i | Which repeated destination ties the public sentence to the personal one?
Juda and the city’s treasure are to be taken to Babylon. For Phassur the destination of captivity is also the place of death and burial. The identity of destinations alone would not tell when the events occurred. -/
theorem destination (taken buried : Talmud.Person → Catalog.Entry)
    (people : taken Catalog.judah = Catalog.babylon)
    (officer : taken Catalog.«pashhur-h6583i» = Catalog.babylon)
    (grave : buried Catalog.«pashhur-h6583i» = Catalog.babylon) :
    buried Catalog.«pashhur-h6583i» = taken Catalog.judah ∧ taken Catalog.«pashhur-h6583i» = taken Catalog.judah := by
  grind

/-! Jer.20.7 Jer.20.8 Jer.20.9 |  | What would be required to carry out the resolve to be silent?
Ridicule occasions the resolve to say no more. The word becomes like fire held in the bones. If sustained silence requires power to contain it, the reported exhaustion defeats the plan even given the resolve. -/
theorem fire (intends silent bears : Prop)
    (resolve : intends)
    (constraint : silent → bears)
    (fire : ¬ bears) : intends ∧ ¬ silent := by
  grind

/-! Jer.20.10 Jer.20.11 Jer.20.12 Jer.20.13 |  | How can a report of terror on every side be followed by praise?
Friends watch for a fall, but the promise concerns the failure of the persecutors. Under that promise, every actual pursuit is an instance of attempted and unsuccessful harm. The two accounts can concern the same people. -/
theorem pursuers (pursues succeeds : Nat → Prop)
    (watch : ∃ i, pursues i)
    (protector : ∀ i, pursues i → ¬ succeeds i) : ∃ i, pursues i ∧ ¬ succeeds i := by
  grind

/-! Jer.20.14 Jer.20.15 Jer.20.16 Jer.20.17 Jer.20.18 |  | Whose joy stands beside the speaker’s wish never to have been born?
The messenger rejoices the father with news of a son. The son curses his birthday in view of toil and sorrow. One and the same report can therefore be welcomed by one hearer and repudiated by another. -/
theorem birthday (welcomes : Nat → Nat → Prop)
    (father son report : Nat)
    (glad : welcomes father report)
    (lament : ¬ welcomes son report) :
    father ≠ son ∧ ¬ (∀ x y, welcomes x report → welcomes y report) := by
  grind

end Bible.JeremiahPotter
