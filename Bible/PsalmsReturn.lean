import Bible.Catalog

namespace Bible.PsalmsReturn

/-! Psa.46.1 Psa.46.2 Psa.46.3 Psa.46.4 Psa.46.5 | korah israel | Does the choice of Jacob’s inheritance restrict the summons to clap hands?
The song for the sons of Core addresses all nations and then speaks of the inheritance chosen for Jacob. The two clauses have different scopes. Even a nation outside that house falls within the invitation. -/
theorem nations (invitedBy : Talmud.Person → Nat → Prop)
    (ofHouse : Nat → Talmud.Person → Prop)
    (chosen : Talmud.Person → Prop)
    (call : ∀ n, invitedBy Catalog.korah n)
    (inheritance : chosen Catalog.israel)
    (outside : ∃ n, ¬ ofHouse n Catalog.israel) :
    chosen Catalog.israel ∧ ∃ n, invitedBy Catalog.korah n ∧ ¬ ofHouse n Catalog.israel := by
  grind

/-! Psa.46.5 Psa.46.6 Psa.46.7 Psa.46.8 Psa.46.9 Psa.46.10 | abraham | How does the assembly at the end answer the opening summons?
Trumpet and jubilee accompany the ascent. The king of the whole earth is praised. Princes gathered with the God of Abraham belong to the nations under that reign. Gathering supplies a particular instance of the wider claim. -/
theorem assembly (gathersWithGodOf : Nat → Talmud.Person → Prop)
    (prince subject : Nat → Prop)
    (throne : ∀ p, prince p → subject p)
    (meeting : ∃ p, prince p ∧ gathersWithGodOf p Catalog.abraham) :
    ∃ p, subject p ∧ gathersWithGodOf p Catalog.abraham := by
  grind

/-! Psa.47.1 Psa.47.2 Psa.47.3 Psa.47.4 | korah jerusalem zaphon | How is the city identified in the opening song about the mountain?
The song for the sons of Core names Sion as the city of the great king. The northern description carries the Zaphon heading in the index. The city and the directional heading have different roles in that description. -/
theorem north (singsOf : Talmud.Person → Catalog.Entry → Prop)
    (description : Catalog.Entry → Catalog.Entry → Prop)
    (mount : singsOf Catalog.korah Catalog.jerusalem)
    (north : description Catalog.jerusalem Catalog.zaphon) :
    ∃ x, singsOf Catalog.korah x ∧ description x Catalog.zaphon ∧ x ≠ Catalog.zaphon := by
  exact ⟨_,mount,north,by decide⟩

/-! Psa.47.4 Psa.47.5 Psa.47.6 Psa.47.7 Psa.47.8 Psa.47.9 | tarshish | Does the comparison to ships of Tharsis imply a voyage by the assembled kings?
The kings gather, see and tremble. The next line addresses the one who breaks ships of Tharsis by wind. A reading can include both the kings’ fear and the ships’ destruction without identifying the kings as passengers. -/
theorem ships (shattered : Catalog.Entry → Prop)
    (tremble : Prop)
    (wind : shattered Catalog.tarshish)
    (fear : tremble) :
    ∃ aboard : Catalog.Entry → Prop, tremble ∧ shattered Catalog.tarshish ∧ ¬ aboard Catalog.tarshish := by
  exact ⟨fun _ => False,fear,wind,id⟩

/-! Psa.47.9 Psa.47.10 Psa.47.11 Psa.47.12 Psa.47.13 Psa.47.14 Psa.47.15 | jerusalem judah | What turns hearing about the city into testimony for a later generation?
The visitors see what they have heard, receive mercy in the temple and call Sion and the daughters of Juda to rejoice. They are told to walk around the city, consider the towers and tell the next generation. Inspection mediates between hearing and telling. -/
theorem towers (hears sees tells : Catalog.Entry → Nat)
    (callsDaughters : Talmud.Person → Prop)
    (report : hears Catalog.jerusalem ≤ sees Catalog.jerusalem)
    (walk : sees Catalog.jerusalem < tells Catalog.jerusalem)
    (joy : callsDaughters Catalog.judah) :
    callsDaughters Catalog.judah ∧ hears Catalog.jerusalem < tells Catalog.jerusalem := by
  exact ⟨joy,Nat.lt_of_le_of_lt report walk⟩

/-! Psa.48.1 Psa.48.2 Psa.48.3 Psa.48.4 Psa.48.5 Psa.48.6 | korah | Do the rich hear a separate parable from the poor?
The song of the sons of Core calls the whole inhabited earth to hear a single teaching of wisdom. The speaker inclines his own ear to a parable and presents it on the psaltery. Each of two listeners of opposite means receives the same summons. -/
theorem audience (addresses : Talmud.Person → Nat → Prop)
    (wealth : Nat → Nat)
    (poor rich : Nat)
    (difference : wealth poor < wealth rich)
    (allHear : ∀ p, addresses Catalog.korah p) :
    poor ≠ rich ∧ addresses Catalog.korah poor ∧ addresses Catalog.korah rich := by
  grind

/-! Psa.48.6 Psa.48.7 Psa.48.8 Psa.48.9 Psa.48.10 Psa.48.11 Psa.48.12 |  | Can the named estate secure its owner against death?
Trust in wealth meets the inability to furnish a ransom. Wise and foolish die, possessions pass to others and lands retain names. Retention of a name on land is compatible with the loss of the estate by its owner. -/
theorem ransom (keepsName leavesWealth paysRansom : Nat → Prop)
    (owner : Nat)
    (land : keepsName owner)
    (strangers : leavesWealth owner)
    (price : ∀ p, ¬ paysRansom p) : ∃ p, keepsName p ∧ leavesWealth p ∧ ¬ paysRansom p := by
  exact ⟨_,land,strangers,price _⟩

/-! Psa.48.8 Psa.48.9 Psa.48.13 Psa.48.14 Psa.48.15 Psa.48.16 |  | How is the later hope of redemption consistent with the limit on a brother?
Human honour without understanding lapses into the image of sheep under death. The speaker looks to God for redemption. If a brother cannot furnish the ransom, the promised redeemer falls outside that class of potential payers. -/
theorem redeemer (brother redeems : Nat → Prop)
    (limit : ∀ p, brother p → ¬ redeems p)
    (hope : ∃ p, redeems p) : ∃ p, redeems p ∧ ¬ brother p := by
  grind

/-! Psa.48.13 Psa.48.17 Psa.48.18 Psa.48.19 Psa.48.20 Psa.48.21 |  | Does the increase of a house carry any wealth through death?
The listener need not fear an increase in another’s riches. The owner takes nothing away. When two estates have unequal sizes in life, the amount taken from each at death is still equal. The refrain returns to honour without understanding. -/
theorem carried (taken : Nat → Nat)
    (low high : Nat)
    (growth : low < high)
    (death : ∀ estate, taken estate = 0) : low ≠ high ∧ taken low = taken high := by
  grind

/-! Psa.49.1 Psa.49.2 Psa.49.3 Psa.49.4 Psa.49.5 Psa.49.6 Psa.49.7 | asaph jerusalem israel | Who is addressed in the hearing called from Sion?
Asaph’s psalm summons the earth from sunrise to sunset. The heavens declare justice and the voice addresses Israel. A universal summons of witnesses can accompany testimony directed to a particular people. -/
theorem summons (reportsFrom : Talmud.Person → Catalog.Entry → Prop)
    (heardBy : Catalog.Entry → Talmud.Person → Prop)
    (witness : Nat → Prop)
    (origin : reportsFrom Catalog.asaph Catalog.jerusalem)
    (addressed : heardBy Catalog.jerusalem Catalog.israel)
    (earth : ∀ n, witness n) :
    ∃ city, reportsFrom Catalog.asaph city ∧ heardBy city Catalog.israel ∧ ∀ n, witness n := by
  exact ⟨_,origin,addressed,earth⟩

/-! Psa.49.7 Psa.49.8 Psa.49.9 Psa.49.10 Psa.49.11 Psa.49.12 Psa.49.13 | israel | Why is a shortage of animals ruled out as the point of the rebuke?
Israel’s offerings are already in view. The cattle on the hills and the beasts of the woods belong to the speaker. Asking for a calf to supply an animal he does not own would contradict the claim of ownership over the whole world. -/
theorem cattle (fromHouse : Nat → Talmud.Person → Prop)
    (animal owned : Nat → Prop)
    (flock : ∀ x, fromHouse x Catalog.israel → animal x)
    (world : ∀ x, animal x → owned x) : ¬ ∃ x, fromHouse x Catalog.israel ∧ ¬ owned x := by
  grind

/-! Psa.49.13 Psa.49.14 Psa.49.15 Psa.49.16 Psa.49.17 |  | How is the requested sacrifice related to deliverance in trouble?
The appeal turns from flesh and blood to praise, payment of vows and calling in trouble. Deliverance leads to glory. Mere recital of a covenant by one who hates discipline cannot be substituted for those responses. -/
theorem praise (calls delivered glorifies recites rejects : Prop)
    (answer : calls → delivered)
    (response : delivered → glorifies)
    (rebuke : recites ∧ rejects) : ¬ glorifies → ¬ calls ∧ recites ∧ rejects := by
  grind

/-! Psa.49.16 Psa.49.17 Psa.49.18 Psa.49.19 Psa.49.20 Psa.49.21 Psa.49.22 Psa.49.23 |  | What mistaken inference does the later rebuke expose?
Complicity with theft, deceit and slander of a brother took place during silence. The wrongdoer inferred likeness to himself. A later public correction overturns a reading of that silence as a guarantee of continuing immunity. -/
theorem silence (silent rebukes : Nat → Prop)
    (thenTime now : Nat)
    (delay : silent thenTime)
    (later : thenTime < now)
    (charge : rebukes now) : ¬ ∀ a b, silent a → a < b → ¬ rebukes b := by
  exact fun h => h _ _ delay later charge

/-! Psa.50.1 Psa.50.2 Psa.50.3 Psa.50.4 Psa.50.5 Psa.50.6 | david bathsheba nathan | What orders the three named participants in the penitential heading?
The heading identifies David, the prior wrong involving Bethsabee and the visit of Nathan to David. The petition for washing follows the heading. Keeping the roles separate rules out treating the prophet’s arrival as the earlier event. -/
theorem visit (wrong visit : Talmud.Person → Talmud.Person → Nat)
    (plea : Talmud.Person → Nat)
    (afterWrong : wrong Catalog.david Catalog.bathsheba < visit Catalog.nathan Catalog.david)
    (request : visit Catalog.nathan Catalog.david ≤ plea Catalog.david) :
    wrong Catalog.david Catalog.bathsheba < plea Catalog.david ∧ Catalog.nathan ≠ Catalog.bathsheba := by
  exact ⟨Nat.lt_of_lt_of_le afterWrong request,by decide⟩

/-! Psa.50.5 Psa.50.6 Psa.50.7 Psa.50.8 Psa.50.9 Psa.50.10 Psa.50.11 |  | What does the request to turn away from sins ask the observer to do?
The fault is always before the speaker. Truth is disclosed, washing is asked for and the divine face is asked to turn from his sins. Keeping a fault before oneself and asking for it to be blotted out address different observers. -/
theorem twoSights (seesFault : Nat → Prop)
    (self judge : Nat)
    (knowledge : seesFault self)
    (request : ¬ seesFault judge) : self ≠ judge := by
  grind

/-! Psa.50.11 Psa.50.12 Psa.50.13 Psa.50.14 Psa.50.15 |  | Why does the request for a clean heart precede the promise to teach?
A renewed spirit and restored joy are sought together with continuing presence. The speaker then promises instruction of the unjust and anticipates their conversion. On those terms the hoped-for return of others depends on a prior change in the teacher. -/
theorem renewal (renewed restored teaches returnOfOthers : Prop)
    (vow : renewed ∧ restored → teaches)
    (hope : teaches → returnOfOthers) : ¬ returnOfOthers → ¬ renewed ∨ ¬ restored := by
  grind

/-! Psa.50.15 Psa.50.16 Psa.50.17 Psa.50.18 Psa.50.19 |  | What sort of offering can be made when the mouth is opened?
Deliverance from blood leads to praise by tongue and lips. An afflicted spirit and contrite heart are received even as a burnt offering is said to give no delight. The two objects therefore need distinct entries in any account of acceptance. -/
theorem lips (accepted : Nat → Prop)
    (heart burnt : Nat)
    (contrite : accepted heart)
    (offering : ¬ accepted burnt) : heart ≠ burnt ∧ ∃ x, accepted x := by
  grind

/-! Psa.50.18 Psa.50.19 Psa.50.20 Psa.50.21 | jerusalem | Does the later acceptance of offerings contradict the preceding refusal?
The closing lines ask favour for Sion and rebuilding of Jerusalem’s walls, then describe an acceptable offering of justice. A refusal at the earlier point and acceptance after rebuilding fit a time-dependent account. This does not identify every offering with that later one. -/
theorem walls (rebuilt : Catalog.Entry → Nat)
    (beforeTime : Nat)
    (later : beforeTime < rebuilt Catalog.jerusalem) :
    ∃ accepted : Nat → Prop, ¬ accepted beforeTime ∧ accepted (rebuilt Catalog.jerusalem) := by
  exact ⟨fun t => rebuilt Catalog.jerusalem ≤ t,Nat.not_le_of_lt later,Nat.le_refl _⟩

/-! Psa.51.1 Psa.51.2 Psa.51.3 Psa.51.4 Psa.51.5 Psa.51.6 | doeg edom saul david ahimelech | What does the heading supply for the later accusation about the tongue?
The informant is Doeg the Edomite. The hearer is Saul, the visitor David and the house that of Achimelech. The report gives four different roles before the poem compares destructive speech to a razor. Identifying the report alone does not decide whether every statement in it was false. -/
theorem razor (origin : Talmud.Person → Catalog.Entry → Prop)
    (reportsVisit : Talmud.Person → Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (title : origin Catalog.doeg Catalog.edom)
    (message : reportsVisit Catalog.doeg Catalog.saul Catalog.david Catalog.ahimelech) :
    ∃ a b c d, origin a Catalog.edom ∧ reportsVisit a b c d ∧ [a,b,c,d].Nodup := by
  exact ⟨_,_,_,_,title,message,by decide⟩

/-! Psa.51.6 Psa.51.7 Psa.51.8 Psa.51.9 Psa.51.10 Psa.51.11 |  | How does the olive tree answer the fate of the boastful man?
The deceiver who trusts riches is uprooted, to the astonishment of the just. The singer hopes in mercy and pictures a fruitful olive in the house. If fruit there requires continued rootedness, the two outcomes cannot describe one tree at that time. -/
theorem olive (rooted fruitful : Nat → Prop)
    (boaster singer : Nat)
    (plucked : ¬ rooted boaster)
    (olive : fruitful singer)
    (growth : ∀ t, fruitful t → rooted t) : singer ≠ boaster := by
  grind

/-! Psa.13.1 Psa.13.2 Psa.13.3 Psa.13.4 Psa.52.1 Psa.52.2 Psa.52.3 Psa.52.4 Psa.52.5 | david | Do the two surveys in the psalms for David leave room for a single good exception?
Each poem opens with the fool’s thought and turns to a search among human beings. One may express the result by denying a witness or by excluding goodness for each member in turn. The two forms are equivalent for the same surveyed company. -/
theorem twoSurveys (surveyedBy : Talmud.Person → Nat → Prop)
    (good : Nat → Prop) :
    (¬ ∃ p, surveyedBy Catalog.david p ∧ good p) ↔ ∀ p, surveyedBy Catalog.david p → ¬ good p := by
  grind

/-! Psa.13.7 Psa.52.5 Psa.52.6 Psa.52.7 | jerusalem israel | Which beneficiaries recur in the two endings about captivity?
After the image of the devourers, fear falls on the attackers. Both endings ask for salvation from Sion and link the turning of captivity to rejoicing under the names Jacob and Israel. The common condition is enough for the two responses together. -/
theorem outOfSion (savesFrom : Catalog.Entry → Talmud.Person → Prop)
    (rejoices glad : Talmud.Person → Prop)
    (one : ∀ p, savesFrom Catalog.jerusalem p → rejoices p)
    (two : ∀ p, savesFrom Catalog.jerusalem p → glad p) :
    ¬ (rejoices Catalog.israel ∧ glad Catalog.israel) → ¬ savesFrom Catalog.jerusalem Catalog.israel := by
  grind

/-! Psa.53.1 Psa.53.2 Psa.53.3 Psa.53.4 Psa.53.5 | ziph saul david | Which two listeners are distinguished by the report and the prayer?
Men of Ziph address Saul about the hiding of David. The one reported then appeals to God to hear and judge. The petitioner is the subject of the report, distinct from its recipient. -/
theorem ziph (question : Catalog.Entry → Talmud.Person → Talmud.Person → Prop)
    (prays : Talmud.Person → Prop)
    (report : question Catalog.ziph Catalog.saul Catalog.david)
    (call : prays Catalog.david) :
    ∃ recipient subject, question Catalog.ziph recipient subject ∧ prays subject ∧ subject ≠ recipient := by
  exact ⟨_,_,report,call,by decide⟩

/-! Psa.53.5 Psa.53.6 Psa.53.7 Psa.53.8 Psa.53.9 |  | What grounds the pledge to sacrifice freely?
The mighty are seeking the speaker’s life. The prayer appeals to a protector, seeks reversal of the threats and closes with deliverance from all trouble. The free offering responds to that deliverance. An outstanding trouble would disprove the stated completeness of the rescue. -/
theorem freeOffering (trouble ended : Nat → Prop)
    (offers : Prop)
    (rescue : ∀ t, trouble t → ended t)
    (pledge : (∀ t, trouble t → ended t) → offers) : offers ∧ ¬ ∃ t, trouble t ∧ ¬ ended t := by
  grind

/-! Psa.54.1 Psa.54.2 Psa.54.3 Psa.54.4 Psa.54.5 Psa.54.6 Psa.54.7 Psa.54.8 Psa.54.9 | david | What is the destination of the imagined flight in the prayer for David?
A threatening voice leads to fear and trembling. The speaker wishes for a dove’s wings, describes retreat to the wilderness and waits there for rescue from the storm. Reaching the refuge and completing the wait are separate points in the sequence. -/
theorem wings (fear flight refuge rescue : Talmud.Person → Nat)
    (alarm : fear Catalog.david < flight Catalog.david)
    (journey : flight Catalog.david ≤ refuge Catalog.david)
    (wait : refuge Catalog.david < rescue Catalog.david) :
    fear Catalog.david < refuge Catalog.david ∧ flight Catalog.david < rescue Catalog.david := by
  omega

/-! Psa.54.9 Psa.54.10 Psa.54.11 Psa.54.12 |  | Would a watch on the walls alone cover the trouble described in the city?
The petition asks for divided tongues. Iniquity circles the walls by day and night, but injustice and deceit also occupy streets within. An interior instance outside the perimeter suffices to defeat a wall-only account. -/
theorem watchmen (evil onWall inStreet : Nat → Prop)
    (streets : ∃ x, inStreet x ∧ evil x)
    (inside : ∀ x, inStreet x → ¬ onWall x) : ¬ ∀ x, evil x → onWall x := by
  grind

/-! Psa.54.13 Psa.54.14 Psa.54.15 Psa.54.16 Psa.54.17 |  | Why does the speaker distinguish the guide from an ordinary foe?
He says he could have borne reproach from an enemy or hidden himself. The familiar guide shared meals and worship with him. A grievance against that companion can therefore arise inside the circle of those who walked together. -/
theorem companion (shared reproaches : Nat → Prop)
    (guide : Nat)
    (meals : shared guide)
    (wound : reproaches guide) : ¬ ∀ p, reproaches p → ¬ shared p := by
  grind

/-! Psa.54.17 Psa.54.18 Psa.54.19 Psa.54.20 |  | How many distinct occasions for prayer are expressly named?
The singer calls for deliverance among many opponents. Evening, morning and noon mark the renewed speech. In a cycle ordered from evening through noon these give three separate occasions without excluding additional prayer. -/
theorem hours (evening morning noon : Nat)
    (speaks : Nat → Prop)
    (times : evening < morning ∧ morning < noon)
    (prayers : speaks evening ∧ speaks morning ∧ speaks noon) :
    ∃ a b c, [a,b,c].Nodup ∧ speaks a ∧ speaks b ∧ speaks c := by
  exact ⟨evening,morning,noon,by simp <;> omega,prayers⟩

/-! Psa.54.20 Psa.54.21 Psa.54.22 Psa.54.23 Psa.54.24 |  | Why does the description of smooth words lead to a different ground of trust?
A violated covenant and hostile heart accompany words smooth as oil and sharp as darts. The appeal to cast care on the Lord and the singer’s own trust follow. The description supplies speech that cannot safely serve as proof of peace. -/
theorem darts (smooth harmful safe : Nat → Prop)
    (darts : ∃ w, smooth w ∧ harmful w)
    (danger : ∀ w, harmful w → ¬ safe w) : ∃ w, smooth w ∧ ¬ safe w := by
  grind

/-! Psa.55.1 Psa.55.2 Psa.55.3 Psa.55.4 Psa.55.5 | david philistia gath | Does trust wait for fear to end in the song about Geth?
The title locates David in the hands of the Philistines at Geth. Enemies press him all day. He resolves to trust at the very time of fear. The timing excludes a rule that fear and trust never overlap. -/
theorem gath (held : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (fears trusts : Talmud.Person → Nat → Prop)
    (title : held Catalog.david Catalog.philistia Catalog.gath)
    (danger : ∃ t, fears Catalog.david t)
    (response : ∀ t, fears Catalog.david t → trusts Catalog.david t) :
    ∃ p t, held p Catalog.philistia Catalog.gath ∧ fears p t ∧ trusts p t := by
  obtain ⟨t,h⟩ := danger
  exact ⟨_,_,title,h,response _ h⟩

/-! Psa.55.5 Psa.55.6 Psa.55.7 Psa.55.8 Psa.55.9 Psa.55.10 |  | Which two forms of attention attend the sufferer’s steps?
Those who twist his words watch his heels and lie in wait. The singer declares his life to God and places tears in divine sight. Observation by enemies and the attention invoked by the prayer have different objects and aims. -/
theorem watchers (watched tearsSeen calls turnedBack : Prop)
    (threat : watched)
    (regard : tearsSeen)
    (promise : calls → turnedBack) : ¬ turnedBack → watched ∧ tearsSeen ∧ ¬ calls := by
  grind

/-! Psa.55.10 Psa.55.11 Psa.55.12 Psa.55.13 |  | Which pair of dangers has been averted when the vows fall due?
The singer renews trust, promises praise and recalls his soul spared from death and feet from falling. Both conditions support walking in the light of the living. One rescue alone would leave the other danger unresolved. -/
theorem feet (alive upright walks pays : Prop)
    (rescues : alive ∧ upright)
    (path : alive → upright → walks)
    (vows : walks → pays) : walks ∧ pays := by
  grind

/-! Psa.56.1 Psa.56.2 Psa.56.3 Psa.56.4 Psa.56.5 Psa.56.6 | david saul | Does the cave put a time limit on the appeal for shelter?
The title has David fleeing Saul into the cave. The plea seeks the cover of wings until danger passes. An interval of danger extending beyond the cave would still fall within the plea for protection. -/
theorem twoRefuges (flees : Talmud.Person → Talmud.Person → Prop)
    (sheltered : Talmud.Person → Nat → Prop)
    (exit safe : Nat)
    (title : flees Catalog.david Catalog.saul)
    (wings : ∀ t, t < safe → sheltered Catalog.david t) :
    exit < safe → flees Catalog.david Catalog.saul ∧ sheltered Catalog.david exit := by
  grind

/-! Psa.56.6 Psa.56.7 Psa.56.8 Psa.56.9 Psa.56.10 Psa.56.11 Psa.56.12 |  | Which event lies between the two petitions for glory above the earth?
The first appeal follows danger among lions. The trap-makers fall into their own pit, the heart becomes ready and the singer awakens instruments for praise. The return of the petition encloses both reversal and song. -/
theorem exaltation (first fall song last : Nat)
    (pit : first < fall)
    (harp : fall < song)
    (refrain : song < last) : first < song ∧ fall < last := by
  omega

/-! Psa.57.1 Psa.57.2 Psa.57.3 Psa.57.4 Psa.57.5 Psa.57.6 | david | What defeats a profession of justice even before the serpent comparison?
The psalm for David asks those speaking justice to judge rightly. Hearts and hands are charged with wrongdoing, and the deaf serpent depicts refusal to listen. The test of right judgment cannot be passed by the claim alone. -/
theorem judges (challenges : Talmud.Person → Nat → Prop)
    (claims actsJustly : Nat → Prop)
    (caseOf : ∃ p, challenges Catalog.david p ∧ claims p ∧ ¬ actsJustly p) :
    ¬ ∀ p, challenges Catalog.david p → claims p → actsJustly p := by
  grind

/-! Psa.57.5 Psa.57.6 Psa.57.7 Psa.57.8 Psa.57.9 Psa.57.10 Psa.57.11 Psa.57.12 |  | Which inference is drawn from water running away and wax melting?
The images follow a request to break destructive teeth. The just see the reversal and observers speak of fruit for the just and a judge on earth. If the images represent the loss of power, either image can enter the same reasoning about visible judgment. -/
theorem dissolution (runs melts powerLost fruit judge : Prop)
    (water : runs → powerLost)
    (wax : melts → powerLost)
    (witness : powerLost → fruit)
    (verdict : fruit → judge) : runs ∨ melts → fruit ∧ judge := by
  grind

/-! Psa.58.1 Psa.58.2 Psa.58.3 Psa.58.4 Psa.58.5 Psa.58.6 | saul david israel | Who gives the order to watch the house and to whom does the threatened man turn?
Saul sends watchers to kill David. The speaker denies a wrong that could justify the pursuit. He asks the God of Israel to rise and attend to the nations. The man under watch is also the one asking for an examination. -/
theorem watch (ordersWatch appealsToGodOf : Talmud.Person → Talmud.Person → Prop)
    (guilty : Talmud.Person → Prop)
    (house : ordersWatch Catalog.saul Catalog.david)
    (denial : ¬ guilty Catalog.david)
    (prayer : appealsToGodOf Catalog.david Catalog.israel) :
    ∃ p, ordersWatch Catalog.saul p ∧ ¬ guilty p ∧ appealsToGodOf p Catalog.israel := by
  exact ⟨_,house,denial,prayer⟩

/-! Psa.58.6 Psa.58.7 Psa.58.8 Psa.58.9 Psa.58.10 Psa.58.11 |  | Why does the question about being overheard sound different to the singer?
Hungry figures circle the city in the evening and speak as if nobody heard. The answering laughter and the singer’s confidence in his protector give a hearer to the boast. The speakers’ question cannot be read as proof of secrecy. -/
theorem dogs (hears laughs : Nat → Prop)
    (answer : ∃ p, laughs p)
    (response : ∀ p, laughs p → hears p) : ¬ (∀ p, ¬ hears p) := by
  grind

/-! Psa.58.11 Psa.58.12 Psa.58.13 Psa.58.14 | israel | How can an appeal against immediate killing stand beside a later reference to destruction?
The speaker asks that the people not forget. He first requests scattering and humiliation. A later end is linked to knowledge of the rule over Jacob and the earth. An interval of public witness can separate the two stages. -/
theorem memory (scatter witness endTime : Nat)
    (knowsRuleOver : Talmud.Person → Nat → Prop)
    (delay : scatter ≤ witness ∧ witness < endTime)
    (knowledge : knowsRuleOver Catalog.israel endTime) :
    scatter < endTime ∧ ∃ t, witness < t ∧ knowsRuleOver Catalog.israel t := by
  exact ⟨Nat.lt_of_le_of_lt delay.1 delay.2,_,delay.2,knowledge⟩

/-! Psa.58.7 Psa.58.15 Psa.58.16 Psa.58.17 Psa.58.18 |  | Whose voice is heard in the morning after the repeated evening scene?
The hungry watchers return and disperse in search of food. The singer promises to extol mercy in the morning. If their murmuring continues until the singer takes up the song, the order of the two scenes still leaves room for both voices. -/
theorem eveningAndMorning (evening morning lastMurmur : Nat)
    (later : evening < morning)
    (continuesTo : morning ≤ lastMurmur) : evening < lastMurmur ∧ ¬ lastMurmur < morning := by
  omega

/-! Psa.59.1 Psa.59.2 Psa.59.3 Psa.59.4 Psa.59.5 | david aram-naharaim aram-zobah mesopotamia syria joab edom salt-valley | What does the figure of twelve thousand in the heading count?
The heading gives Mesopotamia of Syria and Sobal as the two campaign regions. Joab’s return and the loss of twelve thousand of Edom belong to the report from the vale of saltpits. Expanding the first region into its two name components changes neither the region count nor the valley figure. -/
theorem salt (expands : Catalog.Entry → List Catalog.Entry)
    (campaign : Talmud.Person → List Catalog.Entry)
    (losses : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (regions : campaign Catalog.david = [Catalog.«aram-naharaim»,Catalog.«aram-zobah»])
    (first : expands Catalog.«aram-naharaim» = [Catalog.mesopotamia,Catalog.syria])
    (valley : losses Catalog.joab Catalog.edom Catalog.«salt-valley» = 12000) :
    (campaign Catalog.david).length = 2 ∧ (campaign Catalog.david).head?.map expands = some [Catalog.mesopotamia,Catalog.syria] ∧ losses Catalog.joab Catalog.edom Catalog.«salt-valley» = 12 * 1000 := by
  rw [regions,valley]
  simp [first]

/-! Psa.59.5 Psa.59.6 Psa.59.7 Psa.59.8 Psa.59.9 | shechem succoth gilead manasseh ephraim judah | How do the territorial verbs change after the plea for help?
After the wine of sorrow and the signal of deliverance, the oracle divides Sichem and measures the valley indexed as Succoth. Galaad and Manasses are claimed, Ephraim is strength and Juda is king. The paired regions and the ancestral headings occupy separate roles. -/
theorem measuring (divides measures holds : Catalog.Entry → Prop)
    (claims strength king : Talmud.Person → Prop)
    (survey : divides Catalog.shechem ∧ measures Catalog.succoth)
    (land : holds Catalog.gilead ∧ claims Catalog.manasseh)
    (roles : strength Catalog.ephraim ∧ king Catalog.judah) :
    ∃ a b c, (divides Catalog.shechem ∧ measures Catalog.succoth) ∧ (holds Catalog.gilead ∧ claims a) ∧ strength b ∧ king c ∧ [a,b,c].Nodup := by
  exact ⟨_,_,_,survey,land,roles.1,roles.2,by decide⟩

/-! Psa.59.9 Psa.59.10 Psa.59.11 Psa.59.12 Psa.59.13 Psa.59.14 | moab edom philistia | Does the declaration about Edom answer who will lead the army there?
Moab is a vessel, Edom receives the stretched shoe and the foreigners carry the Philistia heading. The next line still asks for a guide into Edom. A declared destination leaves open the question of adequate help, which the speaker seeks from God. -/
theorem shoe (pot shoe subject needsGuide : Catalog.Entry → Prop)
    (oracle : pot Catalog.moab ∧ shoe Catalog.edom ∧ subject Catalog.philistia)
    (question : needsGuide Catalog.edom) :
    pot Catalog.moab ∧ subject Catalog.philistia ∧ ¬ (∀ p, shoe p → ¬ needsGuide p) := by
  grind

end Bible.PsalmsReturn
