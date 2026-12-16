
namespace Bible.ArkAndShore

/-! Gen.6.14 Gen.6.17 Gen.6.18 Gen.6.22 Gen.7.1 Gen.7.5 Gen.7.7 Heb.11.7 | noah | How does the general report of obedience cover both preparation and entry?
The warning precedes the flood. Construction and household entry are separate instructions. Taking the reports of obedience across both stages yields both actions, even though the danger was initially unseen. -/
theorem obedience {Task : Type} (ordered done : Task → Prop) (build enter : Task)
    (prepare : ordered build) (board : ordered enter)
    (obedience : ∀ t, ordered t → done t) : done build ∧ done enter :=
  ⟨obedience build prepare, obedience enter board⟩

/-! Gen.6.19 Gen.6.20 Gen.7.14 Gen.7.15 Gen.7.16 | noah | How many animals are needed to form a pair for every represented kind?
Count two for each kind as a minimum. Additional animals, including the larger clean groups, do not invalidate the bound. -/
theorem pairs (kinds extra total : Nat) (account : total = 2*kinds + extra) :
    total ≥ 2*kinds ∧ (total = 2*kinds ↔ extra = 0) := by
  omega

/-! Gen.7.4 Gen.7.10 Gen.7.12 Gen.7.17 Gen.7.24 Gen.8.3 | noah | Should the forty rainy days be added to the 150 days of prevailing waters?
On the reading where the rain occupies the first forty days of the longer period, 110 days remain after the rain. The seven days of waiting precede both periods. -/
theorem rain (wait rain waters : Nat) (w : wait = 7) (r : rain = 40)
    (f : waters = 150) : waters - rain = 110 ∧ wait + rain + (waters - rain) = 157 := by
  omega

/-! Gen.7.18 Gen.7.19 Gen.7.20 |  | If the water stands fifteen cubits above a summit, what follows for lower ground?
Use the same vertical datum for the mountain, water and lower ground. The reported clearance then gives a lower bound for every point no higher than that summit. -/
theorem summit (summit surface ground : Nat) (height : surface = summit + 15)
    (below : ground ≤ summit) : 15 ≤ surface - ground := by
  omega

/-! Gen.7.21 Gen.7.22 Gen.7.23 Gen.8.1 | noah | What is the scope of the statement that all died?
Restrict the death report to exposed land creatures, as indicated by the exception for those in the ark. For a land creature known to have survived, exclusion of exposure forces shelter under this partition. -/
theorem survivors {Animal : Type} (land sheltered lives : Animal → Prop)
    (loss : ∀ a, land a → ¬ sheltered a → ¬ lives a) :
    ∀ a, land a → lives a → sheltered a :=
  fun a terrestrial alive => Classical.byContradiction fun out => loss a terrestrial out alive

/-! Gen.8.1 Gen.8.2 Gen.8.3 Gen.8.4 Gen.8.5 Gen.8.13 Gen.8.14 | noah | Was the ark’s resting place visible as dry land immediately?
The ark rests in month seven. The mountain tops become visible in month ten, and Noah inspects the surface in the following year. The chronology distinguishes resting, visibility and the later report of dry ground. -/
theorem recession (rest tops inspection dry : Nat) (a : rest = 7) (b : tops = 10)
    (c : inspection = 12+1) (d : dry = 12+2) : rest < tops ∧ tops < inspection ∧ inspection < dry := by
  omega

/-! Gen.8.15 Gen.8.16 Gen.8.17 Gen.8.18 Gen.8.19 Gen.9.10 Gen.9.15 Gen.9.18 | noah | Is the covenant confined to Noah’s sons?
The account names Noah’s sons as they leave the ark. The creatures brought out of the ark are explicitly included. Any one of them outside the family rules out a family-only covenant. -/
theorem exit {Being : Type} (animal family covered : Being → Prop)
    (promise : ∀ x, animal x → covered x)
    (passenger : ∃ x, animal x ∧ ¬ family x) : ¬ ∀ x, covered x → family x := by
  obtain ⟨x, creature, outside⟩ := passenger
  exact fun only => outside (only x (promise x creature))

/-! Gen.7.7 Mat.24.38 Mat.24.39 Luk.17.27 | noah jesus | What do the comparisons with Noah say about ordinary routines?
Eating, drinking and marrying continued up to entry into the ark. The flood followed. Ordinary activity therefore cannot guarantee that no interruption is imminent. -/
theorem ordinary (routine interruption : Prop) (usual : routine) (flood : interruption) :
    ¬ (routine → ¬ interruption) :=
  fun assurance => assurance usual flood

/-! Exo.2.5 Exo.2.6 | moses | Could the princess recognize a Hebrew child and still have compassion?
The discovery of the crying infant joins recognition to compassion. Her response refutes an inference from recognition to absence of pity. -/
theorem basket (recognized pity : Prop) (identified : recognized) (moved : pity) :
    ¬ (recognized → ¬ pity) :=
  fun exclude => exclude identified moved

/-! 1Ki.5.8 1Ki.5.9 1Ki.5.10 2Ch.2.15 2Ch.2.16 | hiram solomon | Does the account of the timber delivery establish that every promised provision was already received?
Hiram reports agreement and delivery of timber. The request for provisions in Chronicles can be modeled with delivery still pending. This counterexample separates a promise from a receipt. -/
theorem exchange (timber promised received : Prop) (logs : timber)
    (terms : promised) (pending : ¬ received) : ¬ (timber ∧ promised → received) :=
  fun settled => pending (settled ⟨logs, terms⟩)

/-! 2Ch.8.17 2Ch.8.18 | solomon hiram | Which participants actually make the voyage to Ophir?
Solomon goes to the coast. The next verse specifies Hiram’s and Solomon’s servants as travelers. If the account lists only servants as passengers, placing the king on the coast need not place him on board. -/
theorem shore (coast kingSails servantsSail : Prop) (visit : coast)
    (crew : servantsSail) (kingStays : ¬ kingSails) :
    coast ∧ servantsSail ∧ ¬ (coast → kingSails) :=
  ⟨visit, crew, fun infer => kingStays (infer visit)⟩

/-! Psa.106.24 Psa.106.26 Psa.106.28 Psa.106.29 Psa.106.30 Psa.106.31 Psa.106.32 |  | Why are the sailors called to give public thanks?
The psalm moves from frightening conditions through rescue to an appeal for praise. The final step depends on the psalm’s call to gratitude. It does not establish that every listener complied. -/
theorem thanks (distress rescue praiseDue : Prop) (waves : distress) (help : rescue)
    (appeal : distress ∧ rescue → praiseDue) : praiseDue :=
  appeal ⟨waves, help⟩

/-! Wis.5.9 Wis.5.10 Wis.5.11 |  | What do a ship and a bird have in common in the comparison?
Each traverses a different medium but leaves no lasting visible track. A test that requires such a track would miss both journeys. -/
theorem traces {Journey : Type} (trace detected : Journey → Prop)
    (ship bird : Journey) (test : ∀ j, detected j → trace j)
    (wake : ¬ trace ship) (air : ¬ trace bird) : ¬ detected ship ∧ ¬ detected bird :=
  ⟨fun d => wake (test ship d), fun d => air (test bird d)⟩

/-! Wis.14.5 Wis.14.6 Wis.14.7 | noah | Does the blessing attach to every piece of wood?
The verse attaches blessing to wood through which justice comes. In a model where this condition applies only to the saving vessel, the conditional blessing holds without a universal blessing. -/
theorem wood {Object : Type} (justice blessed : Object → Prop) (ark other : Object)
    (saving : justice ark) (rule : ∀ x, justice x → blessed x)
    (exception : ¬ blessed other) : blessed ark ∧ ¬ ∀ x, blessed x :=
  ⟨rule ark saving, fun all => exception (all other)⟩

/-! Ezk.27.3 Ezk.27.4 Ezk.27.30 Ezk.27.31 Ezk.27.32 | tyre | Could a city praised for beauty also be mourned as lost?
The lament begins with Tyre’s claim to beauty and ends with the seafarers’ grief. Reading the two stages together defeats a guarantee of permanence based on beauty. -/
theorem lament (beauty lost : Prop) (claim : beauty) (lament : lost) : ¬ (beauty → ¬ lost) :=
  fun guarantee => guarantee claim lament

/-! Jon.1.7 Jon.1.8 Jon.1.9 Jon.1.10 | jonah | What information does the lot leave for the crew to ask about?
The lot singles out Jonah. His account supplies the flight and his confession about the maker of the sea. Identifying a person need not yet explain the cause of the trouble. -/
theorem lot (identified explained : Prop) (lot : identified) (questions : ¬ explained) :
    ¬ (identified → explained) :=
  fun sufficient => questions (sufficient lot)

/-! Jon.1.14 Jon.1.15 Jon.1.16 | jonah | How does the crew’s response change after the sea grows calm?
Beforehand the sailors pray concerning responsibility. Afterward they make vows. The later response supplies no premise that they received an explicit verdict about guilt. -/
theorem vows (prayer vows verdict : Prop) (before : prayer)
    (after : vows) (noVerdict : ¬ verdict) : ¬ (prayer ∧ vows → verdict) :=
  fun infer => noVerdict (infer ⟨before, after⟩)

/-! 1Ma.14.5 | simon-thasi joppa | What does the port of Joppe make accessible?
The account credits Simon with opening access to the islands. If access to Joppe and the route onward are composable, each island served by that route is reachable. -/
theorem port {Place : Type} (reach : Place → Place → Prop) (home port : Place)
    (via : ∀ a b c, reach a b → reach b c → reach a c)
    (access : reach home port) : ∀ island, reach port island → reach home island :=
  fun island route => via home port island access route

/-! 2Ma.5.21 | antiochus-illustrious | What separates the king’s boast from an actual crossing?
The narrator reports a proud belief that land could be sailed and sea crossed on foot. An interpretation in which the belief is mistaken defeats an inference from confidence alone. -/
theorem pride (believes possible : Prop) (boast : believes) (mistaken : ¬ possible) :
    ¬ (believes → possible) :=
  fun trust => mistaken (trust boast)

/-! 2Ma.12.5 2Ma.12.6 2Ma.12.7 | machabeus joppa | Does the description of Judas’s departure assert that he returned?
The report says he left as if he would return. A possible departure with that appearance and no subsequent return shows the limits of that expression. -/
theorem appearance {Outcome : Type} (appears returns : Outcome → Prop)
    (alternative : ∃ o, appears o ∧ ¬ returns o) : ¬ ∀ o, appears o → returns o := by
  obtain ⟨o, impression, absent⟩ := alternative
  exact fun certain => absent (certain o impression)

/-! Gen.7.6 Gen.9.28 Gen.9.29 | noah | How does the reported age at the flood fit Noah’s total lifetime?
The account gives 600 years at the flood, another 350 afterward and 950 in all. Fixing the total and the age at the flood uniquely determines the remaining interval. -/
theorem lifetime (age later total : Nat) (start : age = 600) (finish : total = 950) :
    age + later = total ↔ later = 350 := by
  omega

end Bible.ArkAndShore
