import Bible.Catalog

namespace Bible.PsalmsMemory

/-! Psa.74.1 Psa.74.2 Psa.74.3 Psa.74.4 Psa.74.5 Psa.74.6 | asaph | What separates the warning against lifting the horn from a denial of all elevation?
The psalm for Asaph opens with praise and a declaration of judgment at a chosen time. The warning is against the sinner’s own boast. If the judge sets the time, a boast before that time cannot be the verdict itself. -/
theorem time (warns : Talmud.Person → Nat → Prop)
    (boast verdict : Nat)
    (appeal : warns Catalog.asaph boast)
    (early : boast < verdict) : ∃ t, warns Catalog.asaph t ∧ t ≠ verdict := by
  exact ⟨_,appeal,Nat.ne_of_lt early⟩

/-! Psa.74.5 Psa.74.6 Psa.74.7 Psa.74.8 Psa.74.9 Psa.74.10 Psa.74.11 | israel | Whose elevation follows the warning against self-exaltation?
The source of judgment is sought beyond east, west and desert. One is lowered, another raised and the cup goes to the wicked. The singer praises the God of Jacob as the horns of sinners fall and those of the just rise. Opposite changes in rank identify different parties. -/
theorem horns (praisesGodOf : Talmud.Person → Prop)
    (before afterRank : Nat → Nat)
    (just sinner : Nat)
    (vow : praisesGodOf Catalog.israel)
    (rise : before just < afterRank just)
    (fall : afterRank sinner < before sinner) : praisesGodOf Catalog.israel ∧ just ≠ sinner := by
  grind

/-! Psa.75.1 Psa.75.2 Psa.75.3 Psa.75.4 | asaph assyria judea judah israel jerusalem | How does the addressee of the canticle differ from the place of disarmament?
The Douay heading associates Asaph with a canticle to the Assyrians. God is known in Judea, with Judah in the Hebrew parallel, and great in Israel. The breaking of the weapons is placed at the dwelling in Sion. Address and location have different geographic headings. -/
theorem knownIn (canticleTo : Talmud.Person → Catalog.Entry → Prop)
    (knownIn disarmedAt : Catalog.Entry → Prop)
    (knownToHouse : Talmud.Person → Prop)
    (heading : canticleTo Catalog.asaph Catalog.assyria)
    (land : knownIn Catalog.judea)
    (houses : knownToHouse Catalog.judah ∧ knownToHouse Catalog.israel)
    (place : disarmedAt Catalog.jerusalem) :
    ∃ a b, canticleTo Catalog.asaph a ∧ disarmedAt b ∧ a ≠ b ∧ knownIn Catalog.judea ∧ (knownToHouse Catalog.judah ∧ knownToHouse Catalog.israel) := by
  exact ⟨_,_,heading,place,by decide,land,houses⟩

/-! Psa.75.4 Psa.75.5 Psa.75.6 Psa.75.7 Psa.75.8 Psa.75.9 Psa.75.10 | israel | Do mounted riders supply an exception to the stillness following the rebuke?
Bows and battle fail. The rebuke of the God of Jacob reaches all who rode. The earth becomes still as judgment rises to save the meek. Universal sleep among the riders excludes a mounted resister still awake. -/
theorem horsemen (mounted awake : Nat → Prop)
    (rebukeByGodOf : Talmud.Person → Prop)
    (voice : rebukeByGodOf Catalog.israel)
    (slumber : rebukeByGodOf Catalog.israel → ∀ p, mounted p → ¬ awake p) :
    ¬ ∃ p, mounted p ∧ awake p := by
  grind

/-! Psa.75.9 Psa.75.10 Psa.75.11 Psa.75.12 Psa.75.13 |  | What is still expected of those who have made vows?
Judgment and stillness are followed by praise. Those around are instructed to vow and pay, while even princes and kings are subject to the one addressed. The command to pay applies to a prince who makes a vow in that circle. -/
theorem vows (around vows pays prince : Nat → Prop)
    (command : ∀ p, around p → vows p → pays p)
    (royal : ∃ p, around p ∧ prince p ∧ vows p) : ∃ p, prince p ∧ pays p := by
  grind

/-! Psa.76.1 Psa.76.2 Psa.76.3 Psa.76.4 Psa.76.5 Psa.76.6 Psa.76.7 | asaph jeduthun | Does the report of being heard imply that the watches of the night were restful?
The psalm of Asaph for Idithun records an answer to the voice. Hands remain raised, the soul refuses comfort and the eyes anticipate the watches. An answer and a sleepless vigil belong to the same testimony. -/
theorem watches (addressed : Talmud.Person → Talmud.Person → Prop)
    (heard rests : Talmud.Person → Prop)
    (heading : addressed Catalog.asaph Catalog.jeduthun)
    (cry : heard Catalog.asaph)
    (watch : ¬ rests Catalog.asaph) :
    ∃ p, addressed p Catalog.jeduthun ∧ heard p ∧ ¬ rests p := by
  exact ⟨_,heading,cry,watch⟩

/-! Psa.76.6 Psa.76.7 Psa.76.8 Psa.76.9 Psa.76.10 Psa.76.11 Psa.76.12 Psa.76.13 |  | What would answer the question about rejection forever?
Meditation on former years leads to questions about the end of mercy. The speaker turns back to remembered wonders. A past wonder bears witness to earlier mercy. To refute the narrower claim of no future mercy one needs a case from the disputed period. -/
theorem permanent (mercy : Nat → Prop)
    (now : Nat) : (¬ ∀ t, now ≤ t → ¬ mercy t) ↔ ∃ t, now ≤ t ∧ mercy t := by
  grind

/-! Psa.76.12 Psa.76.13 Psa.76.14 Psa.76.15 Psa.76.16 Psa.76.17 | israel joseph | How many acts of redemption are required by the two ancestral designations?
The singer recalls the power made known among the nations. One act is described as the redemption of the children of Jacob and Joseph before the waters tremble. The two headings can be attached to one remembered work without identifying the ancestors. -/
theorem redemption (redeemsHouse : Nat → Talmud.Person → Prop)
    (work : Nat)
    (people : redeemsHouse work Catalog.israel ∧ redeemsHouse work Catalog.joseph) :
    ∃ w a b, (redeemsHouse w a ∧ redeemsHouse w b) ∧ a ≠ b := by
  exact ⟨_,_,_,people,by decide⟩

/-! Psa.76.16 Psa.76.17 Psa.76.18 Psa.76.19 Psa.76.20 Psa.76.21 | moses aaron | What can be known about a sea route whose footprints are unknown?
Waters stir, clouds sound and lightning illuminates the world. The way through the sea leaves no known footprints. The shepherding by Moses and Aaron nevertheless identifies two guides. Unknown tracks do not imply unknown guides. -/
theorem footprints (guides : Talmud.Person → Prop)
    (tracksKnown : Prop)
    (sea : ¬ tracksKnown)
    (flock : guides Catalog.moses ∧ guides Catalog.aaron) :
    ¬ tracksKnown ∧ ∃ a b, (guides a ∧ guides b) ∧ a ≠ b := by
  exact ⟨sea,_,_,flock,by decide⟩

/-! Psa.77.1 Psa.77.2 Psa.77.3 Psa.77.4 Psa.77.5 Psa.77.6 Psa.77.7 Psa.77.8 | asaph israel | How does the law about telling reach the children still to be born?
Asaph’s instruction begins with what the fathers told. The testimony in Jacob and the law in Israel require transmission to each new generation to sustain hope and memory. When each generation keeps this charge, induction carries the account beyond the immediate children. -/
theorem transmit (teachesHouse : Talmud.Person → Talmud.Person → Prop)
    (knows : Nat → Prop)
    (title : teachesHouse Catalog.asaph Catalog.israel)
    (received : knows 0)
    (passes : ∀ n, knows n → knows (n+1)) :
    teachesHouse Catalog.asaph Catalog.israel ∧ ∀ generation, knows generation := by
  constructor
  · exact title
  · intro generation
    induction generation with
    | zero => exact received
    | succ n ih => exact passes n ih

/-! Psa.77.8 Psa.77.9 Psa.77.10 Psa.77.11 Psa.77.12 | ephraim egypt zoan | Does ability to shoot a bow settle the question of fidelity?
Ephraim’s sons are armed yet turn back. Failure to keep the covenant is linked to forgetting wonders performed before the fathers in Egypt, in the field of Tanis. The group’s equipment supplies no guarantee of remembrance of those places. -/
theorem archers (armed remembers : Talmud.Person → Prop)
    (wondersAt : Catalog.Entry → Prop)
    (company : armed Catalog.ephraim ∧ ¬ remembers Catalog.ephraim)
    (field : wondersAt Catalog.egypt ∧ wondersAt Catalog.zoan) :
    (wondersAt Catalog.egypt ∧ wondersAt Catalog.zoan) ∧ ¬ ∀ p, armed p → remembers p := by
  grind

/-! Psa.77.12 Psa.77.13 Psa.77.14 Psa.77.15 Psa.77.16 Psa.77.17 |  | How does the action on water change between sea and wilderness?
The sea is divided and its waters held so that the people pass. Cloud and fire guide them. Water brought from a rock then runs like rivers so that they may drink. A report restricted to water held back omits the later flowing water. -/
theorem twoWaters (held flows : Nat → Prop)
    (sea rock : Nat)
    (crossing : held sea ∧ ¬ flows sea)
    (drink : flows rock) : sea ≠ rock ∧ ∃ t, flows t := by
  grind

/-! Psa.77.17 Psa.77.18 Psa.77.19 Psa.77.20 Psa.77.21 Psa.77.22 Psa.77.23 Psa.77.24 Psa.77.25 | israel | Which premise is already conceded when the question about bread is asked?
The challengers acknowledge the streams from the rock yet doubt that a table can be spread. Anger at Israel’s lack of trust is followed by manna. Granting the earlier wonder did not ensure trust in further provision. -/
theorem table (admitsWater trusts receivesBread : Talmud.Person → Prop)
    (rock : admitsWater Catalog.israel)
    (doubt : ¬ trusts Catalog.israel)
    (manna : receivesBread Catalog.israel) :
    receivesBread Catalog.israel ∧ ¬ ∀ p, admitsWater p → trusts p := by
  grind

/-! Psa.77.23 Psa.77.24 Psa.77.25 Psa.77.26 Psa.77.27 Psa.77.28 Psa.77.29 Psa.77.30 Psa.77.31 Psa.77.32 | israel | Can the arrival of the requested food be treated as approval of the demand?
After bread comes the wind and flesh in abundance like the sand of the sea. The people eat their fill, yet judgment overtakes the chosen men of Israel with food still in mouth. Receipt and judgment overlap. -/
theorem mouthful (eating judged : Talmud.Person → Nat → Prop)
    (meal : Nat)
    (filled : eating Catalog.israel meal)
    (wrath : judged Catalog.israel meal) :
    ¬ ∀ t, eating Catalog.israel t → ¬ judged Catalog.israel t := by
  grind

/-! Psa.77.31 Psa.77.32 Psa.77.33 Psa.77.34 Psa.77.35 Psa.77.36 Psa.77.37 Psa.77.38 Psa.77.39 |  | Why does the renewed search fail to establish constancy?
Suffering prompts the people to return and remember their helper. Words of love accompany a heart that is unsteady. Mercy is ascribed to remembrance of human frailty. Neither the words nor the mercy proves a steadfast heart. -/
theorem mouthAndHeart (saysLove steadfast spared : Prop)
    (mouth : saysLove)
    (heart : ¬ steadfast)
    (mercy : spared) : ¬ ((saysLove ∧ spared) → steadfast) := by
  grind

/-! Psa.77.39 Psa.77.40 Psa.77.41 Psa.77.42 Psa.77.43 Psa.77.44 | israel egypt zoan | Whose remembering is contrasted with the forgetting of the redeemer’s hand?
The preceding line speaks of God remembering human frailty. Israel again provokes in the dry place and forgets the work of redemption. The poem returns to signs in Egypt and Tanis, beginning with undrinkable rivers. The two directions of remembrance are logically independent. -/
theorem forgotten (frailtyRecalled worksRecalled : Talmud.Person → Prop)
    (signAt : Catalog.Entry → Prop)
    (mercy : frailtyRecalled Catalog.israel)
    (failure : ¬ worksRecalled Catalog.israel)
    (setting : signAt Catalog.egypt ∧ signAt Catalog.zoan) :
    (signAt Catalog.egypt ∧ signAt Catalog.zoan) ∧ ¬ (frailtyRecalled Catalog.israel → worksRecalled Catalog.israel) := by
  grind

/-! Psa.77.43 Psa.77.44 Psa.77.45 Psa.77.46 Psa.77.47 Psa.77.48 Psa.77.49 Psa.77.50 Psa.77.51 | egypt ham | What range of losses accompanies the hail before the last blow in Egypt?
After the river, insects and locust come hail on vineyards and cattle. The final blow reaches the firstborn in Egypt, described in parallel as the tents of Cham. The pair names a land and its ancestral association within the account. -/
theorem hail (namedFor : Catalog.Entry → Talmud.Person → Prop)
    (vineyards cattle firstborn : Catalog.Entry → Nat)
    (land : namedFor Catalog.egypt Catalog.ham)
    (fields : vineyards Catalog.egypt < firstborn Catalog.egypt)
    (herds : cattle Catalog.egypt < firstborn Catalog.egypt) :
    namedFor Catalog.egypt Catalog.ham ∧ max (vineyards Catalog.egypt) (cattle Catalog.egypt) < firstborn Catalog.egypt := by
  exact ⟨land,by omega⟩

/-! Psa.77.51 Psa.77.52 Psa.77.53 Psa.77.54 Psa.77.55 | israel | Which group reaches the mountain after the sea overwhelms the enemy?
The shepherd leads his people through the wilderness. The sea overwhelms the pursuers, but the tribes of Israel arrive and dwell in assigned tents. The two outcomes distinguish those led from those swallowed. -/
theorem flock (settledHouse : Talmud.Person → Prop)
    (overwhelmed : Nat → Prop)
    (flock enemy : Nat)
    (led : ¬ overwhelmed flock)
    (sea : overwhelmed enemy)
    (tribes : settledHouse Catalog.israel) : flock ≠ enemy ∧ settledHouse Catalog.israel := by
  grind

/-! Psa.77.55 Psa.77.56 Psa.77.57 Psa.77.58 Psa.77.59 Psa.77.60 Psa.77.61 Psa.77.62 Psa.77.63 Psa.77.64 | israel shiloh | Does possession of settled dwellings guarantee the permanence of the sanctuary?
The tribes settle and again break the covenant, compared to a crooked bow. Israel’s humiliation includes abandonment of the tabernacle of Silo and loss of people and priests. Settlement therefore gives no guarantee of retention of that shrine. -/
theorem shiloh (settled : Talmud.Person → Prop)
    (retained : Catalog.Entry → Prop)
    (land : settled Catalog.israel)
    (loss : ¬ retained Catalog.shiloh) :
    ¬ (settled Catalog.israel → retained Catalog.shiloh) := by
  grind

/-! Psa.77.64 Psa.77.65 Psa.77.66 Psa.77.67 Psa.77.68 Psa.77.69 | joseph tribe-ephraim ephraim tribe-judah judah jerusalem | How does the poem mark a change of tribal sanctuary?
After the reversal of defeat the tent of Joseph is rejected and the tribe of Ephraim is passed over. The chosen tribe is Juda and the mountain Sion. Ancestral names, tribal entries and the site are kept in their own roles. -/
theorem choice (tent : Talmud.Person → Prop)
    (tribeOf : Catalog.Entry → Talmud.Person → Prop)
    (chosen builtAt : Catalog.Entry → Prop)
    (former : ¬ tent Catalog.joseph)
    (line : tribeOf Catalog.«tribe-ephraim» Catalog.ephraim ∧ tribeOf Catalog.«tribe-judah» Catalog.judah)
    (choice : ¬ chosen Catalog.«tribe-ephraim» ∧ chosen Catalog.«tribe-judah»)
    (mount : builtAt Catalog.jerusalem) :
    ¬ tent Catalog.joseph ∧ builtAt Catalog.jerusalem ∧ ∃ a b, (tribeOf a Catalog.ephraim ∧ tribeOf b Catalog.judah) ∧ (¬ chosen a ∧ chosen b) ∧ a ≠ b := by
  exact ⟨former,mount,_,_,line,choice,by decide⟩

/-! Psa.77.52 Psa.77.70 Psa.77.71 Psa.77.72 | david israel | How does the closing choice of David return to the earlier image of a flock?
The people have been led like sheep. David is chosen from following ewes to shepherd the house called Jacob and Israel. Former care for sheep and later leadership of the people are joined by the same shepherd but belong to ordered stages. -/
theorem shepherd (ewes : Talmud.Person → Nat)
    (leads : Talmud.Person → Talmud.Person → Nat)
    (upright skilled : Talmud.Person → Prop)
    (call : ewes Catalog.david < leads Catalog.david Catalog.israel)
    (care : upright Catalog.david ∧ skilled Catalog.david) :
    ∃ p, ewes p < leads p Catalog.israel ∧ (upright p ∧ skilled p) := by
  exact ⟨_,call,care⟩

/-! Psa.78.1 Psa.78.2 Psa.78.3 Psa.78.4 Psa.78.5 Psa.78.6 Psa.78.7 | asaph jerusalem israel | Whose place lies waste when blood is poured out like water?
In Asaph’s psalm the invaders enter Jerusalem and defile the temple. Bodies lie unburied and blood covers the city’s surroundings. The plea about devouring Jacob identifies the people suffering the loss and distinguishes them from the city itself. -/
theorem city (laments : Talmud.Person → Catalog.Entry → Prop)
    (unburiedAt : Catalog.Entry → Prop)
    (houseLoses : Talmud.Person → Catalog.Entry → Prop)
    (opening : laments Catalog.asaph Catalog.jerusalem)
    (water : unburiedAt Catalog.jerusalem)
    (loss : houseLoses Catalog.israel Catalog.jerusalem) :
    ∃ city, laments Catalog.asaph city ∧ houseLoses Catalog.israel city ∧ unburiedAt city := by
  exact ⟨_,opening,loss,water⟩

/-! Psa.78.6 Psa.78.7 Psa.78.8 Psa.78.9 Psa.78.10 Psa.78.11 |  | Is the plea to be spared a denial of former wrong?
The nations’ devastation grounds the appeal for judgment. The petitioners ask that their own former faults be left out of account and appeal for the prisoners. An acknowledged history of fault can accompany a request for present help and for redress. -/
theorem twoRequests (pastWrong asksHelp asksRedress : Prop)
    (confession : pastWrong)
    (pleas : asksHelp ∧ asksRedress) : ¬ ((asksHelp ∧ asksRedress) → ¬ pastWrong) := by
  grind

/-! Psa.78.10 Psa.78.11 Psa.78.12 Psa.78.13 |  | Does the sevenfold return count the generations of thanksgiving?
The reproach of neighbours is to be returned sevenfold. Thanksgiving by the flock is pledged generation after generation. With seven as multiplier in the first line and no terminal generation in the second, a later generation can still give thanks. -/
theorem sevenfold (reproach repayment : Nat)
    (thanks : Nat → Prop)
    (measure : repayment = 7 * reproach)
    (flock : ∀ g, thanks g) : repayment = 7 * reproach ∧ ∃ g, 7 < g ∧ thanks g := by
  exact ⟨measure,8,by decide,flock _⟩

/-! Psa.79.1 Psa.79.2 Psa.79.3 Psa.79.4 | asaph israel joseph ephraim benjamin manasseh | How are the names distributed in the petition to the shepherd?
Asaph’s testimony addresses the ruler of Israel who leads Joseph. He is asked to shine before Ephraim, Benjamin and Manasses. The three named groups in that appeal can be counted separately from the two descriptions of the flock. -/
theorem beforeThree (singsForHouse : Talmud.Person → Talmud.Person → Prop)
    (led shineBefore : Talmud.Person → Prop)
    (appeal : singsForHouse Catalog.asaph Catalog.israel)
    (flock : led Catalog.joseph)
    (tribes : shineBefore Catalog.ephraim ∧ shineBefore Catalog.benjamin ∧ shineBefore Catalog.manasseh) :
    singsForHouse Catalog.asaph Catalog.israel ∧ led Catalog.joseph ∧ ∃ a b c, (shineBefore a ∧ shineBefore b ∧ shineBefore c) ∧ [a,b,c].Nodup := by
  exact ⟨appeal,flock,_,_,_,tribes,by decide⟩

/-! Psa.79.4 Psa.79.5 Psa.79.6 Psa.79.7 Psa.79.8 Psa.79.20 |  | How often does the plea to show the face frame the complaint about tears?
The first appeal precedes bread and drink of tears. It returns after the neighbours’ mockery and at the end of the psalm, each time linking the shining face to salvation. These are three distinct positions in the song. -/
theorem threeAppeals (appeal : Nat → Prop)
    (first : appeal 4)
    (again : appeal 8)
    (last : appeal 20) : ∃ a b c, a < 6 ∧ 6 < b ∧ b < c ∧ appeal a ∧ appeal b ∧ appeal c := by
  exact ⟨4,8,20,by decide,by decide,by decide,first,again,last⟩

/-! Psa.79.8 Psa.79.9 Psa.79.10 Psa.79.11 Psa.79.12 Psa.79.13 Psa.79.14 | egypt euphrates | Is the river the point of departure of the spreading vine?
The vine comes from Egypt and is planted after a journey. It spreads over the hills, out to the sea and the river indexed as Euphrates. The broken hedge later exposes its fruit. The departure precedes both the far reach and the loss of protection. -/
theorem vine (leaves reaches : Catalog.Entry → Nat)
    (planted hedgeBroken : Nat)
    (journey : leaves Catalog.egypt < planted)
    (growth : planted < reaches Catalog.euphrates)
    (loss : reaches Catalog.euphrates < hedgeBroken) :
    leaves Catalog.egypt < reaches Catalog.euphrates ∧ planted < hedgeBroken := by
  omega

/-! Psa.79.12 Psa.79.13 Psa.79.14 Psa.79.15 Psa.79.16 Psa.79.17 Psa.79.18 Psa.79.19 Psa.79.20 |  | What does the plea to visit the vine ask beyond its original planting?
The vine reached the river before the hedge was broken. Boar, fire and digging threaten what the right hand planted. A plea for renewal and renewed invocation follows. Earlier growth therefore gives no guarantee of present safety. -/
theorem visit (grew safe needsRenewal : Prop)
    (spread : grew)
    (damage : ¬ safe)
    (appeal : ¬ safe → needsRenewal) : needsRenewal ∧ ¬ (grew → safe) := by
  grind

/-! Psa.80.1 Psa.80.2 Psa.80.3 Psa.80.4 Psa.80.5 Psa.80.6 | asaph israel joseph egypt | Which rule accompanies the festival instruments?
The psalm for Asaph invites song to the God of Jacob. The trumpet at the new moon is a command in Israel, described as testimony in Joseph at the departure from Egypt. Two ancestral headings attach to the same ordinance. -/
theorem trumpet (singsOf statute testimony : Talmud.Person → Nat → Prop)
    (departure : Talmud.Person → Catalog.Entry → Prop)
    (trumpet : Nat)
    (call : singsOf Catalog.asaph trumpet)
    (law : statute Catalog.israel trumpet)
    (sign : testimony Catalog.joseph trumpet)
    (event : departure Catalog.joseph Catalog.egypt) :
    ∃ rite, singsOf Catalog.asaph rite ∧ statute Catalog.israel rite ∧ testimony Catalog.joseph rite ∧ departure Catalog.joseph Catalog.egypt := by
  exact ⟨_,call,law,sign,event⟩

/-! Psa.80.6 Psa.80.7 Psa.80.8 Psa.80.9 Psa.80.10 Psa.80.11 Psa.80.12 | israel egypt meribah | Can rescue from Egypt and testing at the water be followed by a failure to listen?
The account moves from baskets and release to an answer in trouble and a test at the water indexed as Meribah. A command against strange gods recalls Egypt. Israel’s refusal shows that receiving an answer is different from listening to it. -/
theorem contradiction (rescuedFrom testedAt : Talmud.Person → Catalog.Entry → Prop)
    (listens : Talmud.Person → Prop)
    (release : rescuedFrom Catalog.israel Catalog.egypt)
    (water : testedAt Catalog.israel Catalog.meribah)
    (refusal : ¬ listens Catalog.israel) :
    ¬ ∀ p, rescuedFrom p Catalog.egypt → testedAt p Catalog.meribah → listens p := by
  grind

/-! Psa.80.11 Psa.80.12 Psa.80.13 Psa.80.14 Psa.80.15 Psa.80.16 Psa.80.17 | israel | What follows from the unfulfilled condition about Israel’s obedience?
The people choose their own counsel. The voice then describes the subduing of enemies if Israel had listened and closes with wheat and honey. The promise of victory under obedience and a report of refusal alone decide neither victory nor defeat. -/
theorem unheeded (obeys : Talmud.Person → Prop)
    (refusal : ¬ obeys Catalog.israel) : ∀ victory : Prop, obeys Catalog.israel → victory := by
  exact fun _ h => False.elim (refusal h)

/-! Psa.81.1 Psa.81.2 Psa.81.3 Psa.81.4 Psa.81.5 | asaph | Who must receive justice in the assembly where judges are challenged?
Asaph’s psalm asks how long judges will favour the wicked. The instruction extends justice to the needy and fatherless and rescue to the poor. A case from either protected class left without justice falsifies full compliance. -/
theorem partiality (addresses : Talmud.Person → Nat → Prop)
    (needy orphan judged : Nat → Prop)
    (charge : ∀ p, needy p ∨ orphan p → addresses Catalog.asaph p)
    (duty : ∀ p, addresses Catalog.asaph p → judged p) :
    ¬ ∃ p, (needy p ∨ orphan p) ∧ ¬ judged p := by
  grind

/-! Psa.81.5 Psa.81.6 Psa.81.7 Psa.81.8 |  | Does the exalted form of address exempt the judges from death?
The warning about shaken foundations leads to an elevated address. Those addressed are still told they will die like men. The final plea looks for judgment over the nations. An instance under both descriptions disproves exemption by title. -/
theorem mortality (addressed mortal : Nat → Prop)
    (assembly : ∃ p, addressed p)
    (sentence : ∀ p, addressed p → mortal p) : ¬ ∀ p, addressed p → ¬ mortal p := by
  grind

/-! Psa.82.1 Psa.82.2 Psa.82.3 Psa.82.4 Psa.82.5 Psa.82.6 | asaph israel | What is the stated aim of the noisy alliance?
Asaph’s canticle appeals against a joint plot. The speakers want the name of Israel no longer remembered. A proposal to extinguish memory still names its subject, so the making of the proposal supplies no proof that its goal has been attained. -/
theorem conspiracy (reportsAimAgainst : Talmud.Person → Talmud.Person → Prop)
    (named forgotten : Talmud.Person → Prop)
    (plot : reportsAimAgainst Catalog.asaph Catalog.israel)
    (mention : named Catalog.israel)
    (memory : ∀ p, named p → ¬ forgotten p) :
    ¬ ∀ p, reportsAimAgainst Catalog.asaph p → forgotten p := by
  grind

/-! Psa.82.5 Psa.82.6 Psa.82.7 Psa.82.8 | edom israel ishmael moab hagrites gebal ammon amalek philistia tyre | Why are the Agarens a people in the first list of allies?
Tents of Edom and the Ismahelites precede Moab and the Agarens. The next company includes Gebal, Ammon, Amalec, the Philistines and Tyre. The catalogue of allies against Israel uses the Hagrites as a people, keeping the family name of Mibhar’s father separate. -/
theorem tents (allied : Catalog.Entry → Talmud.Person → Prop)
    (alliedHouse : Talmud.Person → Talmud.Person → Prop)
    (first : allied Catalog.edom Catalog.israel ∧ alliedHouse Catalog.ishmael Catalog.israel ∧ allied Catalog.moab Catalog.israel ∧ allied Catalog.hagrites Catalog.israel)
    (second : allied Catalog.gebal Catalog.israel ∧ allied Catalog.ammon Catalog.israel ∧ allied Catalog.amalek Catalog.israel ∧ allied Catalog.philistia Catalog.israel ∧ allied Catalog.tyre Catalog.israel) :
    alliedHouse Catalog.ishmael Catalog.israel ∧ ∀ g ∈ [Catalog.edom,Catalog.moab,Catalog.hagrites,Catalog.gebal,Catalog.ammon,Catalog.amalek,Catalog.philistia,Catalog.tyre], allied g Catalog.israel := by
  constructor
  · exact first.2.1
  · intro g member
    simp at member
    grind

/-! Psa.82.6 Psa.82.7 Psa.82.8 Psa.82.9 Psa.82.10 | assyria lot midian | Whom does the Assyrian contingent support?
The song mentions an Assyrian addition to the alliance as help for the sons of Lot. A change to past examples follows with the appeal about Madian. The role of helper in the present list belongs to a different heading from the first comparison. -/
theorem helpForLot (assistsHouse : Catalog.Entry → Talmud.Person → Prop)
    (precedent : Catalog.Entry → Prop)
    (aid : assistsHouse Catalog.assyria Catalog.lot)
    (past : precedent Catalog.midian) :
    ∃ a b, assistsHouse a Catalog.lot ∧ precedent b ∧ a ≠ b := by
  exact ⟨_,_,aid,past,by decide⟩

/-! Psa.82.9 Psa.82.10 Psa.82.11 Psa.82.12 Psa.82.13 | sisera kishon jabin en-dor | Which names are paired at the brook and which name belongs to the following line?
After Madian the appeal recalls Sisara and Jabin at the brook of Cisson and then mentions Endor. The next line names four princes. The brook and Endor are distinct location headings, and none of the four princes is needed to fill the two roles at the brook. -/
theorem brook (recallsAt : Talmud.Person → Catalog.Entry → Prop)
    (mentions : Catalog.Entry → Prop)
    (brook : recallsAt Catalog.sisera Catalog.kishon ∧ recallsAt Catalog.jabin Catalog.kishon)
    (next : mentions Catalog.«en-dor») :
    ∃ a b r, (recallsAt a r ∧ recallsAt b r) ∧ a ≠ b ∧ mentions Catalog.«en-dor» ∧ r ≠ Catalog.«en-dor» := by
  exact ⟨_,_,_,brook,by decide,next,by decide⟩

/-! Psa.82.10 Psa.82.11 Psa.82.12 Psa.82.13 Psa.82.14 Jdg.7.24 Jdg.7.25 | gideon ephraim-mount midian ephraim jordan beth-barah oreb zeeb zebah zalmunna | Which of the four precedents are named after the call to secure the waters?
The psalm lists Oreb, Zeb, Zebee and Salmana. In Judges Gedeon sends through mount Ephraim to intercept Madian. Ephraim takes the waters of the Jordan as far as Bethbera. The next verse names Oreb and Zeb. The two named there form a proper part of the four in the appeal. -/
theorem fourPrinces (sends : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (takes : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (order : sends Catalog.gideon Catalog.«ephraim-mount» Catalog.midian)
    (action : takes Catalog.ephraim Catalog.jordan Catalog.«beth-barah») :
    sends Catalog.gideon Catalog.«ephraim-mount» Catalog.midian ∧ takes Catalog.ephraim Catalog.jordan Catalog.«beth-barah» ∧ (∀ p ∈ [Catalog.oreb,Catalog.zeeb], p ∈ [Catalog.oreb,Catalog.zeeb,Catalog.zebah,Catalog.zalmunna]) ∧ Catalog.zebah ∉ [Catalog.oreb,Catalog.zeeb] ∧ Catalog.zalmunna ∉ [Catalog.oreb,Catalog.zeeb] := by
  refine ⟨order,action,?_,by decide,by decide⟩
  intro p h
  simp at h ⊢
  grind

/-! Psa.82.13 Psa.82.14 Psa.82.15 Psa.82.16 Psa.82.17 Psa.82.18 Psa.82.19 |  | Which purpose is joined to the images of wind and consuming fire?
After the claim on the sanctuary come the wheel, stubble, flame and storm. The prayer asks that shame lead to seeking the name, then to recognition of the Most High. Treating shame as the endpoint would omit the stated purpose. -/
theorem tempest (shamed seeks knows : Prop)
    (request : shamed → seeks)
    (endGoal : seeks → knows) : ¬ knows → ¬ shamed := by
  grind

/-! Psa.83.1 Psa.83.2 Psa.83.3 Psa.83.4 Psa.83.5 | korah | What does the bird find while the speaker still longs for the courts?
In the song of the sons of Core the sparrow finds a house and the dove a nest. Those already dwelling in the house are called blessed. Finding a home is illustrated by a bird even while a worshipper longs to enter. -/
theorem nest (songOf : Talmud.Person → Nat → Prop)
    (longs nested : Nat → Prop)
    (voice bird : Nat)
    (singer : songOf Catalog.korah voice ∧ longs voice)
    (home : nested bird)
    (waiting : ¬ nested voice) : ∃ a b, songOf Catalog.korah a ∧ longs a ∧ nested b ∧ a ≠ b := by
  exact ⟨_,_,singer.1,singer.2,home,fun h => waiting (h.symm ▸ home)⟩

/-! Psa.83.5 Psa.83.6 Psa.83.7 Psa.83.8 Psa.83.9 Psa.83.10 | baca-valley jerusalem israel | How does the vale of tears enter the approach to Sion?
The ascent passes through the valley named Baca in the parallel. The pilgrims go from strength to strength until the appearance in Sion and the prayer to the God of Jacob. The valley and the destination have different positions on this route. -/
theorem ascent (passes : Catalog.Entry → Nat)
    (appealToGodOf : Talmud.Person → Nat)
    (ascent : passes Catalog.«baca-valley» < passes Catalog.jerusalem)
    (prayer : passes Catalog.jerusalem ≤ appealToGodOf Catalog.israel) :
    passes Catalog.«baca-valley» < appealToGodOf Catalog.israel ∧ Catalog.«baca-valley» ≠ Catalog.jerusalem := by
  exact ⟨Nat.lt_of_lt_of_le ascent prayer,by decide⟩

/-! Psa.83.9 Psa.83.10 Psa.83.11 Psa.83.12 Psa.83.13 |  | What comparison of days is implied by preferring the lowest place in the courts?
One day in the courts is preferred to thousands elsewhere. If greater length always made a stay preferable, that choice would be impossible. The closing blessing concerns trust and walking in innocence. -/
theorem oneDay (court outside days : Nat)
    (longer : 1000 ≤ days)
    (preference : outside < court) : ¬ (1 < days → court ≤ outside) := by
  omega

/-! Psa.84.1 Psa.84.2 Psa.84.3 Psa.84.4 Psa.84.5 Psa.84.6 Psa.84.7 Psa.84.8 | korah israel | Why ask for conversion after the return from captivity?
The song of the sons of Core recalls restoration of Jacob, forgiveness and mitigated anger. The community still asks to be turned and revived. The earlier deliverance is evidence against equating a fresh request with no previous mercy. -/
theorem again (recallsReturn : Talmud.Person → Talmud.Person → Prop)
    (asksAgain : Talmud.Person → Prop)
    (past : recallsReturn Catalog.korah Catalog.israel)
    (now : asksAgain Catalog.israel) : ¬ ∀ p, asksAgain p → ¬ recallsReturn Catalog.korah p := by
  grind

/-! Psa.84.8 Psa.84.9 Psa.84.10 Psa.84.11 Psa.84.12 Psa.84.13 Psa.84.14 |  | Where do truth and justice appear after the two meetings?
The speaker listens for peace. Mercy meets truth and justice meets peace. Truth is then pictured springing from earth and justice looking down from heaven, before the land yields fruit. Distinct origins in the image are compatible with a meeting. -/
theorem meeting (starts : Nat → Nat)
    (meets : Nat → Nat → Prop)
    (mercy truth justice peace earth heaven : Nat)
    (places : earth ≠ heaven)
    (first : meets mercy truth)
    (second : meets justice peace)
    (directions : starts truth = earth ∧ starts justice = heaven) :
    meets mercy truth ∧ meets justice peace ∧ truth ≠ justice := by
  grind

/-! Psa.67.15 Jdg.9.48 2Sa.23.28 | abimelech zalmon-mount zalmon | Does every occurrence of Selmon refer to the mountain in the snow image?
Judges puts Abimelech on mount Selmon, and the psalm uses Selmon in the line about snow. The warriors’ list names Selmon the Ahohite. A single spelling thus has both a place use and a personal use. The mountain heading does not settle its modern location. -/
theorem selmon (climbs : Talmud.Person → Catalog.Entry → Prop)
    (snow : Catalog.Entry → Prop)
    (warrior : Talmud.Person → Prop)
    (axe : climbs Catalog.abimelech Catalog.«zalmon-mount»)
    (image : snow Catalog.«zalmon-mount»)
    (list : warrior Catalog.zalmon) :
    ∃ p m, climbs Catalog.abimelech m ∧ snow m ∧ warrior p ∧ p.slug ≠ m.slug := by
  exact ⟨_,_,axe,image,list,by decide⟩

end Bible.PsalmsMemory
