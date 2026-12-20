import Bible.Catalog

namespace Bible.EzekielEagles

/-! Ezk.17.1 Ezk.17.2 Ezk.17.3 Ezk.17.4 Ezk.17.5 Ezk.17.6 Ezk.17.11 Ezk.17.12 Ezk.17.13 Ezk.17.14 | israel lebanon jerusalem canaan babylon | What structure survives the change from the eagle’s riddle to its explanation?
The riddle to Israel takes the top twig from Libanus to Chanaan and plants native seed to grow low. The interpretation takes a king and princes from Jerusalem to Babylon and binds royal seed to a low kingdom. A correspondence between endpoints maps the two-step itinerary without identifying the places literally. -/
theorem riddle (told : Talmud.Person → Prop)
    (audience : told Catalog.israel)
    (interpret : Catalog.Entry → Catalog.Entry)
    (start : interpret Catalog.lebanon = Catalog.jerusalem)
    (finish : interpret Catalog.canaan = Catalog.babylon) :
    told Catalog.israel ∧ [Catalog.lebanon,Catalog.canaan].map interpret = [Catalog.jerusalem,Catalog.babylon] ∧ Catalog.lebanon.slug ≠ Catalog.jerusalem.slug := by
  refine ⟨audience,?_,by decide⟩
  simp [start,finish]

/-! Ezk.17.5 Ezk.17.6 Ezk.17.7 Ezk.17.8 Ezk.17.9 Ezk.17.10 |  | Does the vine turn to a second eagle because the ground lacked water?
The first planting has good ground and many waters. The vine nevertheless directs roots and branches toward another eagle for water. Uprooting and scorching wind then threaten it. A well-watered planting can thus be the subject of both a new appeal and a prediction of drying. -/
theorem manyWaters (watered appeal uprooted wind dry : Prop)
    (plant : watered ∧ appeal)
    (threat : uprooted ∨ wind)
    (wither : uprooted → dry)
    (scorch : wind → dry) : ¬ (appeal → ¬ watered) ∧ ¬ (watered → ¬ dry) := by
  grind

/-! Ezk.17.13 Ezk.17.14 Ezk.17.15 Ezk.17.16 Ezk.17.17 Ezk.17.18 | egypt hophra | Does sending for horses amount to securing the promised relief?
The king under oath seeks horses and troops from Egypt. Pharaoh, indexed here with Hophra, does not supply the great intervention envisaged in the siege. Request and effective relief are different events, and covenant breaking still carries its sentence. -/
theorem ambassadors (asks : Catalog.Entry → Prop)
    (relief : Talmud.Person → Prop)
    (broken escapes : Prop)
    (mission : asks Catalog.egypt ∧ broken)
    (pharaoh : ¬ relief Catalog.hophra)
    (oath : broken → ¬ escapes) :
    ¬ (asks Catalog.egypt → relief Catalog.hophra) ∧ ¬ escapes := by
  grind

/-! Ezk.17.16 Ezk.17.19 Ezk.17.20 Ezk.17.21 | babylon | Can capture in the net place the king among his scattered bands at every destination?
The broken covenant brings the king into the net, then to judgement and death at Babylon. The troops fall or scatter. With a single place of judgement fixed for the king, a band in a different place cannot locate that judgement there too. -/
theorem destination (judged : Catalog.Entry → Prop)
    (court : judged Catalog.babylon)
    (unique : ∀ a b, judged a → judged b → a = b) :
    ∀ place, place ≠ Catalog.babylon → ¬ judged place := by
  grind

/-! Ezk.17.22 Ezk.17.23 Ezk.17.24 | israel | What changes if the low tree is raised above the high one?
A tender twig is planted on the high mountains of Israel to bear fruit and shelter birds. The trees witness a reversal of height and of dryness. Under the stated reversal of relative heights, preserving the order of both trees is impossible even without absolute measurements. -/
theorem highTree (planted : Talmud.Person → Prop)
    (hill : planted Catalog.israel)
    (old new : Nat → Nat)
    (high low : Nat)
    (first : old low < old high)
    (reversed : new high < new low) :
    planted Catalog.israel ∧ ¬ ∀ a b, old a ≤ old b → new a ≤ new b := by
  refine ⟨hill,?_⟩
  intro h
  have := h low high (by omega)
  omega

/-! Ezk.18.1 Ezk.18.2 Ezk.18.3 Ezk.18.4 Ezk.18.19 Ezk.18.20 | israel | How can the rule about the soul that sins displace the proverb of sour grapes?
The proverb in Israel transfers the effect of a father’s eating to the child’s teeth. The explicit rule assigns guilt to the actor. If a father sins and his child does not, the parent’s guilt supplies no guilt for that child under this rule. -/
theorem grapes (sins bears : Talmud.Person → Nat → Prop)
    (own : ∀ p, bears Catalog.israel p ↔ sins Catalog.israel p)
    (father child : Nat)
    (contrast : sins Catalog.israel father ∧ ¬ sins Catalog.israel child) :
    bears Catalog.israel father ∧ ¬ bears Catalog.israel child ∧ father ≠ child := by
  grind

/-! Ezk.18.5 Ezk.18.6 Ezk.18.7 Ezk.18.8 Ezk.18.9 Ezk.18.14 Ezk.18.15 Ezk.18.16 Ezk.18.17 | israel | What acts of justice are common to the first and third generations?
The first just man and the grandson who rejects his father’s conduct both avoid Israel’s idols, aid the hungry and naked, and refuse usury. The summary keeps these shared requirements while allowing the wording concerning a pledge to differ. -/
theorem twoLists (idols : Talmud.Person → Nat → Prop)
    (feeds clothes lendsAtInterest : Nat → Prop)
    (first third : Nat)
    (traits : ∀ p ∈ [first,third], ¬ idols Catalog.israel p ∧ feeds p ∧ clothes p ∧ ¬ lendsAtInterest p) :
    ∀ p, p = first ∨ p = third → (feeds p ∧ clothes p) ∧ ¬ (idols Catalog.israel p ∨ lendsAtInterest p) := by
  intro p h
  have := traits p (by simpa using h)
  grind

/-! Ezk.18.9 Ezk.18.10 Ezk.18.11 Ezk.18.12 Ezk.18.13 Ezk.18.14 Ezk.18.15 Ezk.18.16 Ezk.18.17 Ezk.18.18 Ezk.18.19 Ezk.18.20 |  | Can one transfer the verdict from any generation to the next in this family?
The first man lives, his violent and oppressive son dies, the observing grandson turns from the pattern and lives. Two successive changes give counterexamples to transfer of both a favourable and an adverse verdict. -/
theorem generations (lives : Nat → Prop)
    (family : lives 0 ∧ ¬ lives 1 ∧ lives 2) :
    ¬ (∀ n, lives n → lives (n+1)) ∧ ¬ (∀ n, ¬ lives n → ¬ lives (n+1)) := by
  exact ⟨fun h => family.2.1 (h 0 family.1),fun h => h 1 family.2.1 family.2.2⟩

/-! Ezk.18.21 Ezk.18.22 Ezk.18.23 Ezk.18.24 |  | Can the original way of life alone settle the result after a change of conduct?
A wicked person who turns and keeps the ordinances lives. One who abandons justice for wrongdoing dies. On the cases in which a change has taken place, the outcome agrees with the later conduct and is opposite to the initial state. -/
theorem reversal (wasJust nowJust lives : Prop)
    (change : wasJust ↔ ¬ nowJust)
    (turn : ¬ wasJust → nowJust → lives)
    (leave : wasJust → ¬ nowJust → ¬ lives) : (lives ↔ nowJust) ∧ (lives ↔ ¬ wasJust) := by
  grind

/-! Ezk.18.25 Ezk.18.26 Ezk.18.27 Ezk.18.28 Ezk.18.29 | israel | What invariant answers the repeated charge of unequal treatment?
Israel voices the same objection before and after the cases of turning. Applying a single outcome rule to all who change course means two such people ending in the same conduct cannot receive opposite outcomes merely from different identities. -/
theorem complaint (turns just lives : Talmud.Person → Nat → Prop)
    (rule : ∀ p, turns Catalog.israel p → (lives Catalog.israel p ↔ just Catalog.israel p)) :
    ∀ a b, turns Catalog.israel a → turns Catalog.israel b → (just Catalog.israel a ↔ just Catalog.israel b) → (lives Catalog.israel a ↔ lives Catalog.israel b) := by
  grind

/-! Ezk.18.30 Ezk.18.31 Ezk.18.32 | israel | Does judgement according to one’s ways make the call to return futile?
Each member of Israel is called to cast off transgressions and make a new heart and spirit. The stated desire is life. For any person who turns, the promise of life is incompatible with a universal verdict of death regardless of turning. -/
theorem invitation (turns lives : Talmud.Person → Nat → Prop)
    (promise : ∀ p, turns Catalog.israel p → lives Catalog.israel p) :
    (∃ p, turns Catalog.israel p) → ¬ ∀ p, ¬ lives Catalog.israel p := by
  grind

/-! Ezk.19.1 Ezk.19.2 Ezk.19.3 Ezk.19.4 Ezk.19.5 Ezk.19.6 Ezk.19.7 Ezk.19.8 Ezk.19.9 | egypt babylon israel | What do the two captured lions share and where do their routes diverge?
The lament for Israel’s princes gives the lioness two successive cubs. Both learn predation and are captured. One is taken to Egypt, the other to the king of Babylon, removing its roar from the mountains of Israel. Counting the shared stages gives equal lengths with separate destinations. -/
theorem cubs :
    let first := (["learn","hunt","capture"],Catalog.egypt.slug)
  let second := (["learn","hunt","capture"],Catalog.babylon.slug)
  first.1 = second.1 ∧ first.2 ≠ second.2 ∧ Catalog.israel.slug ∉ [first.2,second.2] := by
  decide

/-! Ezk.19.10 Ezk.19.11 Ezk.19.12 Ezk.19.13 Ezk.19.14 |  | How does the second image in the lament explain the loss of a sceptre?
The vine by many waters produces strong rods for rulers. Uprooting, a drying wind, desert transplantation and fire leave none strong enough. With any sceptre requiring one such rod, the earlier abundance gives no guarantee at the end. -/
theorem dryLand (strong : Nat → Nat → Prop)
    (sceptre : Nat → Prop)
    (early : ∃ rod, strong 0 rod)
    (desert : ¬ ∃ rod, strong 1 rod)
    (requiresRod : ∀ t, sceptre t → ∃ rod, strong t rod) :
    (∃ rod, strong 0 rod ∧ ¬ strong 1 rod) ∧ ¬ sceptre 1 := by
  obtain ⟨rod,h⟩ := early
  exact ⟨⟨rod,h,fun k => desert ⟨rod,k⟩⟩,fun k => desert (requiresRod 1 k)⟩

/-! Ezk.20.1 Ezk.20.2 Ezk.20.3 Ezk.20.4 Ezk.20.30 Ezk.20.31 | israel | How does the dated inquiry connect with the reply after the account of earlier generations?
The elders of Israel sit in year seven, month five, day ten. An initial refusal to answer is repeated after a review of the fathers’ practices, now charged against the inquirers themselves. A refusal to grant the inquiry can coexist with a word exposing its grounds. -/
theorem refusal (inquiry : Talmud.Person → Nat → Nat → Nat → Prop)
    (grant rebuke : Talmud.Person → Prop)
    (date : inquiry Catalog.israel 7 5 10)
    (denial : ¬ grant Catalog.israel)
    (word : rebuke Catalog.israel) :
    ¬ (∀ p, inquiry p 7 5 10 → grant p) ∧ ∃ p, rebuke p ∧ ¬ grant p := by
  exact ⟨fun answer => denial (answer _ date),_,word,denial⟩

/-! Ezk.20.5 Ezk.20.6 Ezk.20.7 Ezk.20.8 Ezk.20.9 Ezk.20.10 | israel egypt | Was abandonment of every Egyptian idol a satisfied condition of the departure?
Israel is chosen in Egypt and promised a land flowing with milk and honey. The people are ordered to put away the idols, yet some refuse. The subsequent departure for the desert, attributed to regard for the divine name, shows that compliance by all did not precede departure. -/
theorem exodus (left : Talmud.Person → Catalog.Entry → Prop)
    (obeyed : Talmud.Person → Catalog.Entry → Nat → Prop)
    (resistance : ∃ p, ¬ obeyed Catalog.israel Catalog.egypt p)
    (journey : left Catalog.israel Catalog.egypt) :
    ¬ (left Catalog.israel Catalog.egypt → ∀ p, obeyed Catalog.israel Catalog.egypt p) := by
  grind

/-! Ezk.20.11 Ezk.20.12 Ezk.20.13 Ezk.20.14 Ezk.20.15 Ezk.20.16 Ezk.20.17 | israel | What is the difference between survival in the wilderness and entry into the land?
Statutes and sabbaths are given to Israel. Rebellion brings an oath against entry into the land, while the people are spared immediate destruction. Surviving a desert judgement is thus insufficient for receiving the promised territory. -/
theorem spared (destroyed enters : Talmud.Person → Prop)
    (oath : ¬ enters Catalog.israel)
    (mercy : ¬ destroyed Catalog.israel) : ¬ ∀ p, ¬ destroyed p → enters p := by
  grind

/-! Ezk.20.18 Ezk.20.19 Ezk.20.20 Ezk.20.21 Ezk.20.22 Ezk.20.23 Ezk.20.24 |  | Does the renewed instruction to the children ensure a break with parental practice?
The children receive the warning against their fathers’ customs and the renewed sign of the sabbaths. They repeat the rebellion. The stayed hand coexists with an oath concerning dispersal. The case separates hearing an instruction from keeping it and present restraint from cancellation of a later consequence. -/
theorem children (warned kept spared dispersed : Prop)
    (renewal : warned ∧ ¬ kept)
    (outcome : spared ∧ dispersed) : ¬ (warned → kept) ∧ ¬ (spared → ¬ dispersed) := by
  grind

/-! Ezk.20.11 Ezk.20.25 Ezk.20.26 |  | Why should the earlier and later descriptions of statutes be kept distinct?
The first description links doing the judgements with life. The later one speaks of ordinances in which there is no life, with defilement in the gifts of the firstborn. Under one reading of the predicate conferring life, the two descriptions cannot apply to an identical set in an identical respect. -/
theorem statutes (lifeGiving : Nat → Prop)
    (first later : Nat)
    (initial : lifeGiving first)
    (laterWord : ¬ lifeGiving later) : first ≠ later := by
  grind

/-! Ezk.20.27 Ezk.20.28 Ezk.20.29 | israel bamah-ezekiel | What explains the recorded name of the high place?
The fathers of Israel offer sacrifices and libations on hills and under trees. The question about where they go is followed by the name High-place, Bamah, which is said to persist. The passage itself supplies both the practice and the name. Neither requires assigning it the coordinates of a particular town. -/
theorem bamah (visits : Talmud.Person → Catalog.Entry → Prop)
    (old current : Catalog.Entry → String)
    (practice : visits Catalog.israel Catalog.«bamah-ezekiel»)
    (naming : old Catalog.«bamah-ezekiel» = "High-place")
    (still : current Catalog.«bamah-ezekiel» = old Catalog.«bamah-ezekiel») :
    ∃ p, visits Catalog.israel p ∧ old p = "High-place" ∧ current p = "High-place" := by
  exact ⟨_,practice,naming,still.trans naming⟩

/-! Ezk.20.32 Ezk.20.33 Ezk.20.34 Ezk.20.35 Ezk.20.36 Ezk.20.37 Ezk.20.38 | egypt gentile israel | Does gathering from the nations amount to entry into Israel for everyone gathered?
The wish to live like the Gentiles is denied. Gathering leads to a wilderness judgement compared with the desert of Egypt, then to the covenant and sifting of transgressors. The text explicitly distinguishes bringing them out from letting them enter. -/
theorem sifting (outOf : Catalog.Entry → Nat → Prop)
    (enters : Talmud.Person → Nat → Prop)
    (pattern : Catalog.Entry → Prop)
    (desert : pattern Catalog.egypt)
    (rebel : ∃ p, outOf Catalog.gentile p ∧ ¬ enters Catalog.israel p) :
    pattern Catalog.egypt ∧ ¬ ∀ p, outOf Catalog.gentile p → enters Catalog.israel p := by
  grind

/-! Ezk.20.39 Ezk.20.40 Ezk.20.41 Ezk.20.42 Ezk.20.43 Ezk.20.44 | israel | Can acceptance on the mountain exclude later remembrance of wrong?
Idols and profanation give way to the gathering of Israel and the acceptance of gifts. In the land the people remember their ways with shame. Doing well by them for the sake of the name is thus compatible with recollection of the very acts condemned. -/
theorem memory (gathered accepted remembers : Talmud.Person → Prop)
    (returning : gathered Catalog.israel)
    (mountain : gathered Catalog.israel → accepted Catalog.israel)
    (land : gathered Catalog.israel → remembers Catalog.israel) :
    ¬ ∀ p, accepted p → ¬ remembers p := by
  grind

/-! Ezk.20.45 Ezk.20.46 Ezk.20.47 Ezk.20.48 Ezk.20.49 Ezk.21.1 Ezk.21.2 Ezk.21.3 Ezk.21.4 Ezk.21.5 | negeb jerusalem israel | Which feature links the accusation of speaking in parables to the following oracle?
Fire in the southern forest reaches green and dry trees from south to north. Following the question about parables, the sword directed at Jerusalem in Israel reaches just and wicked over the same span. The parallel concerns the two exhaustive contrasts and the direction. It need not assign green to a particular moral class. -/
theorem forest :
    let forest := (Catalog.negeb.slug,["green","dry"],("south","north"))
  let sword := ((Catalog.jerusalem.slug,Catalog.israel.slug),["just","wicked"],("south","north"))
  forest.2.2 = sword.2.2 ∧ forest.2.1.length = sword.2.1.length ∧ forest.1 ≠ sword.1.1 := by
  decide

/-! Ezk.21.6 Ezk.21.7 Ezk.7.17 |  | Which signs of fear recur when the prophet is asked to explain his sighing?
The answer adds melting hearts and failing spirits to the two earlier images of weak hands and water running down the knees. Selecting the earlier pair in their earlier order recovers it from the longer list. -/
theorem knees :
    let early := ["hands weak","knees run with water"]
  let later := ["heart melts","hands weak","spirit faints","knees run with water"]
  later.filter early.contains = early ∧ later.length - early.length = 2 := by
  decide

/-! Ezk.21.8 Ezk.21.9 Ezk.21.10 Ezk.21.11 Ezk.21.12 Ezk.21.13 | israel | Is the sceptre an exemption from the sharpened sword?
The sword is prepared to strike and polished to glitter. The lament extends to the princes of Israel, and the trial concerns the overthrow of the sceptre. If a prince stands under the threat, possessing office cannot by itself provide immunity. -/
theorem sceptre (prince threatened : Talmud.Person → Nat → Prop)
    (lament : ∃ p, prince Catalog.israel p ∧ threatened Catalog.israel p) :
    ¬ ∀ p, prince Catalog.israel p → ¬ threatened Catalog.israel p := by
  grind

/-! Ezk.21.14 Ezk.21.15 Ezk.21.16 Ezk.21.17 |  | Does choosing the other direction provide safety at a gate?
The repeated sword, clapping of hands and ruin at every gate culminate in a choice of right or left. If readiness applies on both sides of a gate, changing direction alone gives no unguarded way through it. -/
theorem gates (ready : Nat → Bool → Prop)
    (both : ∀ g, ready g true ∧ ready g false) : ∀ g side, ready g side ∧ ready g (!side) := by
  intro g side
  cases side <;> simp [(both g).1,(both g).2]

/-! Ezk.21.18 Ezk.21.19 Ezk.21.20 Ezk.21.21 Ezk.21.22 Ezk.21.23 Ezk.21.24 | ammon rabbah babylon jerusalem judah | Which city is selected at the fork in the king of Babylon’s route?
Both roads leave the same land. One leads to Rabbath of Ammon and the other to Jerusalem in Juda. The right-hand lot points to Jerusalem and its siege. The reaction of those who doubt the omen changes neither endpoint nor the direction recorded. -/
theorem fork (capital : Catalog.Entry → Catalog.Entry)
    (ammon : capital Catalog.ammon = Catalog.rabbah)
    (roads : List (Catalog.Entry × Catalog.Entry))
    (split : roads = [(Catalog.babylon,capital Catalog.ammon),(Catalog.babylon,Catalog.jerusalem)])
    (chosen : Talmud.Person → Catalog.Entry)
    (right : chosen Catalog.judah = Catalog.jerusalem) :
    (roads.map Prod.fst).eraseDups = [Catalog.babylon] ∧
  roads.filter (fun r => r.2 == chosen Catalog.judah) = [(Catalog.babylon,Catalog.jerusalem)] ∧ chosen Catalog.judah ≠ Catalog.rabbah := by
  rw [split,ammon,right]
  decide

/-! Ezk.21.25 Ezk.21.26 Ezk.21.27 | israel | Does removal of the crown identify the next holder immediately?
The prince of Israel loses the diadem. The low is raised and the high brought down, with the gift reserved for the one to whom judgement belongs. If transfer waits for his arrival, an interval before arrival can already lack the old holder without yet containing the new one. -/
theorem crown (removal : Talmud.Person → Nat)
    (arrival gift : Nat)
    (waitFor : arrival ≤ gift) :
    ∀ t, removal Catalog.israel ≤ t → t < arrival → removal Catalog.israel ≤ t ∧ t < gift := by
  omega

/-! Ezk.21.20 Ezk.21.22 Ezk.21.28 Ezk.21.29 Ezk.21.30 Ezk.21.31 Ezk.21.32 | jerusalem ammon | Is Ammon exempt because the right-hand lot indicated Jerusalem?
The earlier lot selects Jerusalem. A separate word addresses the children of Ammon with a drawn sword, deceptive divination, judgement at home and fire. Selection on the first occasion and inclusion in the later judgement therefore have different extensions. -/
theorem otherRoad (lot judged : Catalog.Entry → Prop)
    (chosen : lot Catalog.jerusalem)
    (one : ∀ a b, lot a → lot b → a = b)
    (other : judged Catalog.ammon) : ∃ p, judged p ∧ ¬ lot p := by
  refine ⟨_,other,?_⟩
  intro h
  have diff : Catalog.ammon.slug ≠ Catalog.jerusalem.slug := by decide
  exact diff (congrArg Catalog.Entry.slug (one _ _ h chosen))

end Bible.EzekielEagles
