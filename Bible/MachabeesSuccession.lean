import Bible.Catalog
import Bible.RomanLetters

namespace Bible.MachabeesSuccession

/-! 1Ma.12.1 1Ma.12.2 1Ma.12.3 1Ma.12.4 1Ma.12.5 1Ma.12.6 | jonathan-apphus judah rome spartans | What distinguishes the mission to Rome from the letter to the Spartans?
Jonathan’s representatives speak for him and the Jewish nation in the senate and receive letters for a safe return to Juda. The parallel letter addresses the Spartans as brethren. A shared sender and nation therefore connect two distinct destinations. -/
theorem addresses (represents : Talmud.Person → Talmud.Person → Prop)
    (delegation writes : Talmud.Person → Catalog.Entry → Prop)
    (returnToHouse : Catalog.Entry → Talmud.Person → Prop)
    (people : represents Catalog.«jonathan-apphus» Catalog.judah)
    (mission : delegation Catalog.«jonathan-apphus» Catalog.rome)
    (letter : writes Catalog.«jonathan-apphus» Catalog.spartans)
    (conduct : returnToHouse Catalog.rome Catalog.judah) :
    ∃ p a b, represents p Catalog.judah ∧ delegation p a ∧ writes p b ∧ a ≠ b ∧ returnToHouse a Catalog.judah := by
  exact ⟨_,_,_,people,mission,letter,by decide,conduct⟩

/-! 1Ma.12.7 1Ma.12.8 1Ma.12.9 1Ma.12.10 1Ma.12.11 1Ma.12.12 1Ma.12.13 1Ma.12.14 1Ma.12.15 | arius onias-arius | Does the decision to renew friendship imply a request for military assistance?
The writers recall the exchange between Arius and Onias, cite comfort in their books and describe remembrance in worship. They wish to prevent estrangement yet say they avoided burdening allies in the wars because they had help from heaven. Renewal is compatible with refraining from a call for troops. -/
theorem renewal (addresses : Talmud.Person → Talmud.Person → Prop)
    (renew askTroops : Prop)
    (precedent : addresses Catalog.arius Catalog.«onias-arius»)
    (choice : renew)
    (restraint : ¬ askTroops) : ∃ a b, addresses a b ∧ ¬ (renew → askTroops) := by
  exact ⟨_,_,precedent,fun h => restraint (h choice)⟩

/-! 1Ma.12.16 1Ma.12.17 1Ma.12.18 | numenius-envoy antiochus-numenius romans antipater-envoy jason-antipater spartans | How many named delegates are needed for the second destination?
Numenius son of Antiochus and Antipater son of Jason are sent to the Romans. The same two are told to bring the letter to the Spartans and seek an answer. The second order adds a destination without requiring a second pair of delegates. -/
theorem envoys (son : Talmud.Person → Talmud.Person → Prop)
    (sent : Talmud.Person → Catalog.Entry → Prop)
    (first : son Catalog.«numenius-envoy» Catalog.«antiochus-numenius» ∧ sent Catalog.«numenius-envoy» Catalog.romans)
    (second : son Catalog.«antipater-envoy» Catalog.«jason-antipater» ∧ sent Catalog.«antipater-envoy» Catalog.romans)
    (additional : sent Catalog.«numenius-envoy» Catalog.spartans ∧ sent Catalog.«antipater-envoy» Catalog.spartans) :
    ∃ a b, a ≠ b ∧ (son a Catalog.«antiochus-numenius» ∧ sent a Catalog.romans) ∧ (son b Catalog.«jason-antipater» ∧ sent b Catalog.romans) ∧ sent a Catalog.spartans ∧ sent b Catalog.spartans := by
  exact ⟨_,_,by decide,first,second,additional⟩

/-! 1Ma.12.19 1Ma.12.20 1Ma.12.21 1Ma.12.22 1Ma.12.23 | arius onias-arius spartans abraham judah | Whose letter attributes a shared ancestry to the two peoples?
The enclosed greeting names Arius of the Spartans and Onias. Its author appeals to a writing about descent from Abraham and proposes reciprocal sharing. The conclusion locates both claims of ancestry inside that letter. It does not independently certify a genealogy. -/
theorem quotedAncestry (writes : Talmud.Person → Talmud.Person → Prop)
    (king : Talmud.Person → Catalog.Entry → Prop)
    (claimsDescent : Talmud.Person → String → Talmud.Person → Prop)
    (letter : writes Catalog.arius Catalog.«onias-arius»)
    (title : king Catalog.arius Catalog.spartans)
    (report : claimsDescent Catalog.arius Catalog.spartans.slug Catalog.abraham ∧ claimsDescent Catalog.arius Catalog.judah.slug Catalog.abraham) :
    ∃ p a, writes p Catalog.«onias-arius» ∧ king p Catalog.spartans ∧ claimsDescent p Catalog.spartans.slug a ∧ claimsDescent p Catalog.judah.slug a := by
  exact ⟨_,_,letter,title,report⟩

/-! 1Ma.12.24 1Ma.12.25 1Ma.12.26 1Ma.12.27 1Ma.12.28 1Ma.12.29 1Ma.12.30 | jonathan-apphus demetrius-crete jerusalem hamath eleutherus | Why do burning campfires fail as evidence that the enemy can still be overtaken?
Jonathan goes from Jerusalem to Amath against Demetrius’s officers. Scouts prompt an armed watch. The enemy leave fires burning, and by the time the pursuit starts they have crossed the Eleutherus. The observed lights coexist with an unsuccessful pursuit. -/
theorem lights (meetsForces : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (seesLights : Talmud.Person → Prop)
    (passedByForces : Talmud.Person → Catalog.Entry → Prop)
    (catches : Talmud.Person → Talmud.Person → Prop)
    (route : meetsForces Catalog.«jonathan-apphus» Catalog.«demetrius-crete» Catalog.jerusalem Catalog.hamath)
    (night : seesLights Catalog.«jonathan-apphus»)
    (river : passedByForces Catalog.«demetrius-crete» Catalog.eleutherus)
    (miss : ¬ catches Catalog.«jonathan-apphus» Catalog.«demetrius-crete») :
    ∃ a b, meetsForces a b Catalog.jerusalem Catalog.hamath ∧ passedByForces b Catalog.eleutherus ∧ ¬ (seesLights a → catches a b) := by
  exact ⟨_,_,route,river,fun h => miss (h night)⟩

/-! 1Ma.12.31 1Ma.12.32 1Ma.12.33 1Ma.12.34 | jonathan-apphus zabadeans damascus arabia simon-thasi ashkelon joppa demetrius-crete | Which brother secures the port after hearing of a plan for its surrender?
Jonathan defeats the Arabian group called Zabadeans and reaches Damascus. Simon goes through Ascalon to Joppe and posts a garrison against the reported plan to deliver it to supporters of Demetrius. The second itinerary identifies the brother responsible for the port. -/
theorem separateRoutes (defeats reaches : Talmud.Person → Catalog.Entry → Prop)
    (associated : Catalog.Entry → Catalog.Entry → Prop)
    (securesAgainst : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (inland : defeats Catalog.«jonathan-apphus» Catalog.zabadeans ∧ reaches Catalog.«jonathan-apphus» Catalog.damascus)
    (group : associated Catalog.zabadeans Catalog.arabia)
    (coast : reaches Catalog.«simon-thasi» Catalog.ashkelon ∧ securesAgainst Catalog.«simon-thasi» Catalog.joppa Catalog.«demetrius-crete») :
    ∃ a b, a ≠ b ∧ (defeats a Catalog.zabadeans ∧ reaches a Catalog.damascus) ∧ associated Catalog.zabadeans Catalog.arabia ∧ reaches b Catalog.ashkelon ∧ securesAgainst b Catalog.joppa Catalog.«demetrius-crete» := by
  exact ⟨_,_,by decide,inland,group,coast⟩

/-! 1Ma.12.35 1Ma.12.36 1Ma.12.37 1Ma.12.38 | jonathan-apphus judea jerusalem caphetetha simon-thasi adiada shephelah | What sort of access is the projected barrier at Jerusalem intended to cut off?
The council plans forts in Judea and a barrier between castle and city to prevent buying and selling. The eastern wall by the brook and Caphetetha are mentioned before Simon’s work at Adiada in the lowland. If either trade requires communication, successful isolation would block both. -/
theorem barrier (plans : Talmud.Person → Catalog.Entry → Prop)
    (repairs : Catalog.Entry → Catalog.Entry → Prop)
    (builds : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (buy sell access : Prop)
    (decision : plans Catalog.«jonathan-apphus» Catalog.judea)
    (east : repairs Catalog.jerusalem Catalog.caphetetha)
    (lowland : builds Catalog.«simon-thasi» Catalog.adiada Catalog.shephelah)
    (needs : buy ∨ sell → access) :
    ∃ p q, plans p Catalog.judea ∧ repairs Catalog.jerusalem Catalog.caphetetha ∧ builds q Catalog.adiada Catalog.shephelah ∧ (¬ access → ¬ buy ∧ ¬ sell) := by
  exact ⟨_,_,decision,east,lowland,by grind⟩

/-! 1Ma.12.39 1Ma.12.40 1Ma.12.41 1Ma.12.42 1Ma.12.43 1Ma.12.44 1Ma.12.45 | tryphon antiochus-alexander asia-kings jonathan-apphus beth-shean acco | What restrains Tryphon at Bethsan even though he wants to seize Jonathan?
Tryphon seeks the crown of Asia at the expense of Antiochus. The forty thousand with Jonathan at Bethsan deter immediate seizure. The honours and offer of Ptolemais accompany a request to dismiss the force. On the stated motive, the initial restraint cannot establish absence of hostile intent. -/
theorem honour (targets plotsAgainst honours : Talmud.Person → Talmud.Person → Prop)
    (seeks offers : Talmud.Person → Catalog.Entry → Prop)
    (army : Talmud.Person → Catalog.Entry → Nat)
    (design : targets Catalog.tryphon Catalog.«antiochus-alexander» ∧ seeks Catalog.tryphon Catalog.«asia-kings»)
    (danger : plotsAgainst Catalog.tryphon Catalog.«jonathan-apphus»)
    (strength : army Catalog.«jonathan-apphus» Catalog.«beth-shean» = 40000)
    (welcome : honours Catalog.tryphon Catalog.«jonathan-apphus» ∧ offers Catalog.tryphon Catalog.acco) :
    ∃ p q, (targets p Catalog.«antiochus-alexander» ∧ seeks p Catalog.«asia-kings») ∧ army q Catalog.«beth-shean» = 40000 ∧ offers p Catalog.acco ∧ ¬ (honours p q → ¬ plotsAgainst p q) := by
  exact ⟨_,_,design,strength,welcome.2,fun h => h welcome.1 danger⟩

/-! 1Ma.12.41 1Ma.12.46 1Ma.12.47 1Ma.12.48 1Ma.12.49 | jonathan-apphus beth-shean judah galilee acco tryphon | What fraction of the original force accompanies Jonathan into Ptolemais?
Of forty thousand, Jonathan initially retains three thousand when the rest return to Juda. Two thousand go to Galilee, where Tryphon sends a force against them. One thousand accompany Jonathan into the city where he is captured. This last group is one fortieth of the original. -/
theorem reduction (camp accompanies : Talmud.Person → Catalog.Entry → Nat)
    (sent : Catalog.Entry → Nat)
    (home : Talmud.Person → Nat)
    (attacks : Talmud.Person → Catalog.Entry → Prop)
    (first : camp Catalog.«jonathan-apphus» Catalog.«beth-shean» = 40000)
    (retained : home Catalog.judah + 3000 = camp Catalog.«jonathan-apphus» Catalog.«beth-shean»)
    (split : sent Catalog.galilee + accompanies Catalog.«jonathan-apphus» Catalog.acco = 3000)
    (away : sent Catalog.galilee = 2000)
    (order : attacks Catalog.tryphon Catalog.galilee) :
    ∃ p, attacks p Catalog.galilee ∧ home Catalog.judah = 37000 ∧ camp Catalog.«jonathan-apphus» Catalog.«beth-shean» = 40 * accompanies Catalog.«jonathan-apphus» Catalog.acco := by
  exact ⟨_,order,by omega,by omega⟩

/-! 1Ma.12.48 1Ma.12.49 1Ma.12.50 1Ma.12.51 1Ma.12.52 1Ma.12.53 1Ma.12.54 1Ma.13.12 1Ma.13.23 | jonathan-apphus judah israel tryphon acco bascama | Does mourning for Jonathan establish that he died when the gates closed?
The account distinguishes the capture of Jonathan from the killing of his escort. The detached men hear a report of death, resist pursuit and return to Juda. Israel mourns and neighbours take the absence of a leader for an opportunity. The later march from Ptolemais still has Jonathan in custody. His death at Bascama comes after that march. -/
theorem rumour (reportsDeath mourns returnsTo : Talmud.Person → Nat)
    (inCustody : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (dies : Talmud.Person → Catalog.Entry → Nat)
    (news : reportsDeath Catalog.«jonathan-apphus» ≤ returnsTo Catalog.judah)
    (home : returnsTo Catalog.judah ≤ mourns Catalog.israel)
    (later : mourns Catalog.israel < inCustody Catalog.«jonathan-apphus» Catalog.tryphon Catalog.acco)
    (account : inCustody Catalog.«jonathan-apphus» Catalog.tryphon Catalog.acco < dies Catalog.«jonathan-apphus» Catalog.bascama) :
    reportsDeath Catalog.«jonathan-apphus» < dies Catalog.«jonathan-apphus» Catalog.bascama ∧ mourns Catalog.israel < dies Catalog.«jonathan-apphus» Catalog.bascama := by
  omega

/-! 1Ma.13.1 1Ma.13.2 1Ma.13.3 1Ma.13.4 1Ma.13.5 1Ma.13.6 1Ma.13.7 1Ma.13.8 1Ma.13.9 1Ma.13.10 | tryphon judah simon-thasi jerusalem israel machabeus jonathan-apphus | In whose place does the assembly acknowledge Simon?
Tryphon’s move against Juda brings the frightened people together at Jerusalem. Simon speaks of his family’s sacrifices for Israel and offers his own service. The answer names Judas and Jonathan together and promises obedience. One leader is acknowledged in the place of two named brothers before work on the walls. -/
theorem answer (threatensDistrict serves succeeds : Talmud.Person → Talmud.Person → Prop)
    (assembles : Talmud.Person → Catalog.Entry → Prop)
    (danger : threatensDistrict Catalog.tryphon Catalog.judah)
    (appeal : assembles Catalog.«simon-thasi» Catalog.jerusalem ∧ serves Catalog.«simon-thasi» Catalog.israel)
    (voice : succeeds Catalog.«simon-thasi» Catalog.machabeus ∧ succeeds Catalog.«simon-thasi» Catalog.«jonathan-apphus») :
    ∃ p a b, threatensDistrict Catalog.tryphon Catalog.judah ∧ (assembles p Catalog.jerusalem ∧ serves p Catalog.israel) ∧ [p,a,b].Nodup ∧ succeeds p a ∧ succeeds p b := by
  exact ⟨_,_,_,danger,appeal,by decide,voice⟩

/-! 1Ma.13.11 1Ma.13.12 1Ma.13.13 1Ma.13.14 | jonathan-absalom father-of-jonathan-absalom joppa tryphon jonathan-apphus acco judah simon-thasi addus | Which Jonathan is sent to Joppe while the other is in custody?
Jonathan son of Absalom is sent to Joppe. Tryphon marches from Ptolemais toward Juda holding Jonathan the brother of Simon. Simon camps at Addus. The two people called Jonathan have different directory keys and separate connections to the coast. -/
theorem jonathans (son brother : Talmud.Person → Talmud.Person → Prop)
    (sent camps : Talmud.Person → Catalog.Entry → Prop)
    (carries : Talmud.Person → Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (envoy : son Catalog.«jonathan-absalom» Catalog.«father-of-jonathan-absalom» ∧ sent Catalog.«jonathan-absalom» Catalog.joppa)
    (prisoner : carries Catalog.tryphon Catalog.«jonathan-apphus» Catalog.acco Catalog.judah)
    (family : brother Catalog.«jonathan-apphus» Catalog.«simon-thasi»)
    (camp : camps Catalog.«simon-thasi» Catalog.addus) :
    ∃ a b, a ≠ b ∧ (son a Catalog.«father-of-jonathan-absalom» ∧ sent a Catalog.joppa) ∧ carries Catalog.tryphon b Catalog.acco Catalog.judah ∧ brother b Catalog.«simon-thasi» ∧ camps Catalog.«simon-thasi» Catalog.addus := by
  exact ⟨_,_,by decide,envoy,prisoner,family,camp⟩

/-! 1Ma.13.14 1Ma.13.15 1Ma.13.16 1Ma.13.17 1Ma.13.18 1Ma.13.19 | simon-thasi israel tryphon jonathan-apphus | Which possible explanation of Jonathan’s detention does Simon’s action exclude?
Tryphon asks for a hundred talents and two sons. Simon suspects deceit but fears blame from Israel if he withholds them. He sends both and Jonathan remains detained. The case refutes sufficiency of the two conditions under the claimed bargain. -/
theorem conditionsMet (talents sons : Talmud.Person → Nat)
    (fearsBlameOf releases : Talmud.Person → Talmud.Person → Prop)
    (motive : fearsBlameOf Catalog.«simon-thasi» Catalog.israel)
    (payment : talents Catalog.«simon-thasi» = 100 ∧ sons Catalog.«simon-thasi» = 2)
    (failure : ¬ releases Catalog.tryphon Catalog.«jonathan-apphus») :
    ∃ p, fearsBlameOf p Catalog.israel ∧ ¬ (talents p = 100 → sons p = 2 → releases Catalog.tryphon Catalog.«jonathan-apphus») := by
  exact ⟨_,motive,fun h => failure (h payment.1 payment.2)⟩

/-! 1Ma.13.20 1Ma.13.21 1Ma.13.22 1Ma.13.23 1Ma.13.24 1Ma.13.25 1Ma.13.26 | simon-thasi tryphon ador gilead jonathan-apphus bascama modin-ma israel | Which journey does the snow prevent before the killing at Bascama?
Simon follows Tryphon on the road toward Ador. The castle asks for food. Snow blocks the night approach into Galaad. Tryphon later kills Jonathan and his sons at Bascama. Simon buries his brother at Modin and Israel mourns. The failed movement and the later killing occur at separately named places. -/
theorem snow (follows killsAt buries : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (enteredByNight : Talmud.Person → Catalog.Entry → Prop)
    (mourns : Talmud.Person → Talmud.Person → Prop)
    (road : follows Catalog.«simon-thasi» Catalog.tryphon Catalog.ador)
    (snow : ¬ enteredByNight Catalog.tryphon Catalog.gilead)
    (death : killsAt Catalog.tryphon Catalog.«jonathan-apphus» Catalog.bascama)
    (tomb : buries Catalog.«simon-thasi» Catalog.«jonathan-apphus» Catalog.«modin-ma»)
    (grief : mourns Catalog.israel Catalog.«jonathan-apphus») :
    ∃ a b p, follows a b Catalog.ador ∧ ¬ enteredByNight b Catalog.gilead ∧ killsAt b p Catalog.bascama ∧ buries a p Catalog.«modin-ma» ∧ mourns Catalog.israel p := by
  exact ⟨_,_,_,road,snow,death,tomb,grief⟩

/-! 1Ma.13.27 1Ma.13.28 1Ma.13.29 1Ma.13.30 | simon-thasi modin-ma | What is counted at the monument visible from the sea?
Simon’s monument at Modin has pillars with arms and carved ships visible to sailors. The seven pyramids outnumber the two parents and four brothers explicitly listed by one. This count alone neither identifies an additional dedicatee nor supplies a number for the ships. -/
theorem ships (carvedShips : Talmud.Person → Catalog.Entry → Prop)
    (pyramids : Catalog.Entry → Nat)
    (visible : carvedShips Catalog.«simon-thasi» Catalog.«modin-ma»)
    (count : pyramids Catalog.«modin-ma» = 7) :
    ∃ c, carvedShips Catalog.«simon-thasi» c ∧ pyramids c - (2 + 4) = 1 ∧ ¬ pyramids c = 2 + 4 := by
  exact ⟨_,visible,by omega,by omega⟩

/-! 1Ma.13.31 1Ma.13.32 1Ma.13.33 1Ma.13.34 1Ma.13.35 1Ma.13.36 1Ma.13.37 1Ma.13.38 | tryphon antiochus-alexander asia-kings simon-thasi judea demetrius-crete judah | Which king answers the appeal after the seizure of the crown of Asia?
Tryphon kills the young Antiochus and takes the crown. Simon fortifies Judea and seeks relief from Demetrius. The letter to Simon and the Jews acknowledges their gifts and confirms their forts. The king approached for immunity differs from the one whose depredations prompted the request. -/
theorem immunity (kills petitions answers : Talmud.Person → Talmud.Person → Prop)
    (crowned fortifies : Talmud.Person → Catalog.Entry → Prop)
    (takeover : kills Catalog.tryphon Catalog.«antiochus-alexander» ∧ crowned Catalog.tryphon Catalog.«asia-kings»)
    (action : fortifies Catalog.«simon-thasi» Catalog.judea ∧ petitions Catalog.«simon-thasi» Catalog.«demetrius-crete»)
    (reply : answers Catalog.«demetrius-crete» Catalog.«simon-thasi» ∧ answers Catalog.«demetrius-crete» Catalog.judah) :
    ∃ a b p, a ≠ b ∧ (kills a Catalog.«antiochus-alexander» ∧ crowned a Catalog.«asia-kings») ∧ (fortifies p Catalog.judea ∧ petitions p b) ∧ answers b p ∧ answers b Catalog.judah := by
  exact ⟨_,_,_,by decide,takeover,action,reply⟩

/-! 1Ma.13.39 1Ma.13.40 1Ma.13.41 1Ma.13.42 | jerusalem israel simon-thasi judah | How are the two year numbers related at the removal of the yoke?
Forgiveness of liabilities, relief at Jerusalem and the invitation to enrol precede the new dating of public records. Year 170 is the occasion of Israel’s release and year one under Simon as prince of the Jews. At this stated correspondence the two numbers differ by 169. -/
theorem records (remitted : Catalog.Entry → Prop)
    (era : Talmud.Person → Nat)
    (record : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (tax : remitted Catalog.jerusalem)
    (year : era Catalog.israel = 170)
    (deeds : record Catalog.israel Catalog.«simon-thasi» Catalog.judah = 1) :
    ∃ c, remitted c ∧ era Catalog.israel = record Catalog.israel Catalog.«simon-thasi» Catalog.judah + 169 := by
  exact ⟨_,tax,by omega⟩

/-! 1Ma.13.43 1Ma.13.44 1Ma.13.45 1Ma.13.46 1Ma.13.47 1Ma.13.48 | simon-thasi gaza | Does the granting of mercy at Gaza allow the residents to stay?
After the breach the families on the wall plead with Simon. He spares them but removes them, cleanses the houses and settles observers of the law there. A grant of life is therefore compatible with loss of residence. -/
theorem mercy (spares expels : Talmud.Person → Catalog.Entry → Prop)
    (plea : spares Catalog.«simon-thasi» Catalog.gaza)
    (removal : expels Catalog.«simon-thasi» Catalog.gaza) :
    ¬ ∀ p c, spares p c → ¬ expels p c := by
  exact fun h => h _ _ plea removal

/-! 1Ma.13.49 1Ma.13.50 1Ma.13.51 1Ma.13.52 1Ma.13.53 1Ma.13.54 | jerusalem israel simon-thasi john-simon gezer | Which dated entry is followed by an annual commemoration and a new command?
Cut off from trade and suffering famine, the castle asks Simon for peace. Entry in Jerusalem comes on day 23 of month two in year 171. Israel celebrates, the temple mount is fortified and Simon appoints his son John, who lives in Gazara. The residence and the commemorated site have distinct keys. -/
theorem castle (entry : Catalog.Entry → Nat → Nat → Nat → Prop)
    (celebrates : Talmud.Person → Catalog.Entry → Prop)
    (appointsSon : Talmud.Person → Talmud.Person → Prop)
    (lives : Talmud.Person → Catalog.Entry → Prop)
    (day : entry Catalog.jerusalem 171 2 23)
    (feast : celebrates Catalog.israel Catalog.jerusalem)
    (office : appointsSon Catalog.«simon-thasi» Catalog.«john-simon»)
    (home : lives Catalog.«john-simon» Catalog.gezer) :
    ∃ c p d, entry c 171 2 23 ∧ celebrates Catalog.israel c ∧ appointsSon Catalog.«simon-thasi» p ∧ lives p d ∧ c ≠ d := by
  exact ⟨_,_,_,day,feast,office,home,by decide⟩

/-! 1Ma.14.1 1Ma.14.2 1Ma.14.3 | demetrius-crete tryphon media arsaces persia | Whom does Demetrius set out to fight and who actually captures him?
Demetrius enters Media seeking help against Tryphon. Arsaces of Persia and Media sends a prince and receives Demetrius as prisoner. The intended adversary and the king who detains him are different people. -/
theorem captivity (seeksHelpAgainst detains : Talmud.Person → Talmud.Person → Prop)
    (enters reigns : Talmud.Person → Catalog.Entry → Prop)
    (purpose : seeksHelpAgainst Catalog.«demetrius-crete» Catalog.tryphon)
    (entry : enters Catalog.«demetrius-crete» Catalog.media)
    (rule : reigns Catalog.arsaces Catalog.persia ∧ reigns Catalog.arsaces Catalog.media)
    (result : detains Catalog.arsaces Catalog.«demetrius-crete») :
    ∃ p a b, seeksHelpAgainst p a ∧ enters p Catalog.media ∧ (reigns b Catalog.persia ∧ reigns b Catalog.media) ∧ detains b p ∧ a ≠ b := by
  exact ⟨_,_,_,purpose,entry,rule,result,by decide⟩

/-! 1Ma.14.4 1Ma.14.5 1Ma.14.6 1Ma.14.7 1Ma.14.8 1Ma.14.9 1Ma.14.10 | simon-thasi judah joppa gezer beth-zur | How does Simon’s haven serve a purpose beyond holding inland positions?
The description of peace in Juda joins tillage and provisioning to security. Among the places under Simon’s control, Joppe explicitly serves as a haven giving access to islands. This gives one controlled port distinct from Gazara and Bethsura without classifying every fortified site as a harbour. -/
theorem haven (peaceFor : Talmud.Person → Talmud.Person → Prop)
    (controls : Talmud.Person → Catalog.Entry → Prop)
    (haven islandAccess : Catalog.Entry → Prop)
    (rule : peaceFor Catalog.«simon-thasi» Catalog.judah)
    (holdings : controls Catalog.«simon-thasi» Catalog.joppa ∧ controls Catalog.«simon-thasi» Catalog.gezer ∧ controls Catalog.«simon-thasi» Catalog.«beth-zur»)
    (port : haven Catalog.joppa ∧ islandAccess Catalog.joppa) :
    ∃ p c, peaceFor p Catalog.judah ∧ (controls p c ∧ controls p Catalog.gezer ∧ controls p Catalog.«beth-zur») ∧ (haven c ∧ islandAccess c) ∧ c ∉ [Catalog.gezer,Catalog.«beth-zur»] := by
  exact ⟨_,_,rule,holdings,port,by decide⟩

/-! 1Ma.14.10 1Ma.14.11 1Ma.14.12 1Ma.14.13 1Ma.14.14 1Ma.14.15 | israel | Does the picture of peace require dismantling the cities’ defences?
The same description speaks of stocked cities and equipment, then of joy in Israel, safety under vine and fig tree, help to the vulnerable and honour to the sanctuary. A portrayal containing both safety and provision refutes a rule excluding one whenever the other is present. -/
theorem quiet (safe supplied sanctuaryHonoured : Talmud.Person → Prop)
    (portrayal : safe Catalog.israel ∧ supplied Catalog.israel ∧ sanctuaryHonoured Catalog.israel) :
    ¬ ∀ h, safe h → sanctuaryHonoured h → ¬ supplied h := by
  exact fun h => h _ portrayal.1 portrayal.2.2 portrayal.2.1

/-! 1Ma.14.16 1Ma.14.17 1Ma.14.18 1Ma.14.19 1Ma.14.20 | rome jonathan-apphus sparta simon-thasi spartans judah jerusalem machabeus | To whom is the alliance renewed after news of Jonathan’s death?
Rome and Sparta hear of Jonathan’s death and Simon’s succession. The earlier alliance involved Judas and Jonathan. The Spartan letter read at Jerusalem now greets Simon and the Jewish community. The successor differs from both earlier brothers. -/
theorem renewed (hears : Catalog.Entry → Talmud.Person → Prop)
    (succeeds : Talmud.Person → Talmud.Person → Prop)
    (greets : Catalog.Entry → Talmud.Person → Prop)
    (readAt : Catalog.Entry → Catalog.Entry → Prop)
    (report : hears Catalog.rome Catalog.«jonathan-apphus» ∧ hears Catalog.sparta Catalog.«jonathan-apphus»)
    (change : succeeds Catalog.«simon-thasi» Catalog.«jonathan-apphus»)
    (letter : greets Catalog.spartans Catalog.«simon-thasi» ∧ greets Catalog.spartans Catalog.judah)
    (reading : readAt Catalog.spartans Catalog.jerusalem) :
    ∃ a b, (hears Catalog.rome b ∧ hears Catalog.sparta b) ∧ succeeds a b ∧ [a,b,Catalog.machabeus].Nodup ∧ (greets Catalog.spartans a ∧ greets Catalog.spartans Catalog.judah) ∧ readAt Catalog.spartans Catalog.jerusalem := by
  exact ⟨_,_,report,change,by decide,letter,reading⟩

/-! 1Ma.14.20 1Ma.14.21 1Ma.14.22 1Ma.14.23 1Ma.14.24 | numenius-envoy antiochus-numenius antipater-envoy jason-antipater judah spartans simon-thasi rome | Which of the recorded envoys later carries the shield to Rome?
The Spartans record the mission of Numenius son of Antiochus and Antipater son of Jason on behalf of the Jews. A copy goes to Simon. The following mission names Numenius with a golden shield weighing a thousand pounds. He belongs to the recorded pair. -/
theorem twoRecords (son represents : Talmud.Person → Talmud.Person → Prop)
    (records : Catalog.Entry → Talmud.Person → Prop)
    (gift : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (fathers : son Catalog.«numenius-envoy» Catalog.«antiochus-numenius» ∧ son Catalog.«antipater-envoy» Catalog.«jason-antipater»)
    (mission : represents Catalog.«numenius-envoy» Catalog.judah ∧ represents Catalog.«antipater-envoy» Catalog.judah)
    (ledger : records Catalog.spartans Catalog.«numenius-envoy» ∧ records Catalog.spartans Catalog.«antipater-envoy»)
    (shield : gift Catalog.«simon-thasi» Catalog.«numenius-envoy» Catalog.rome = 1000) :
    ∃ a b, (son a Catalog.«antiochus-numenius» ∧ son b Catalog.«jason-antipater») ∧ (represents a Catalog.judah ∧ represents b Catalog.judah) ∧ (records Catalog.spartans a ∧ records Catalog.spartans b) ∧ ∃ p, p ∈ [a,b] ∧ gift Catalog.«simon-thasi» p Catalog.rome = 1000 := by
  exact ⟨_,_,fathers,mission,ledger,_,List.Mem.head _,shield⟩

/-! 1Ma.14.24 1Ma.14.25 1Ma.14.26 1Ma.14.27 1Ma.14.28 1Ma.14.29 1Ma.13.41 1Ma.13.42 | simon-thasi israel jerusalem asaramel elul | Does the date of the bronze decree agree with the earlier start of Simon’s era?
The public thanks for service to Israel are recorded on Sion. The date with Asaramel is the eighteenth of Elul in year 172, called the third year of Simon. The notice of release places year one in 170. The two pairs give the same difference without assigning a meaning to Asaramel. -/
theorem twoEras (credit : Talmud.Person → Talmud.Person → Prop)
    (display : Catalog.Entry → Prop)
    (heading : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (early late first third : Nat)
    (service : credit Catalog.«simon-thasi» Catalog.israel)
    (site : display Catalog.jerusalem)
    (date : heading Catalog.asaramel Catalog.elul 18)
    (years : early = 170 ∧ late = 172 ∧ first = 1 ∧ third = 3) :
    ∃ p, credit p Catalog.israel ∧ display Catalog.jerusalem ∧ heading Catalog.asaramel Catalog.elul 18 ∧ late - early = third - first ∧ late - third = 169 := by
  exact ⟨_,service,site,date,by omega,by omega⟩

/-! 1Ma.14.27 1Ma.14.28 1Ma.14.29 1Ma.14.30 1Ma.14.31 1Ma.14.32 1Ma.14.33 1Ma.14.34 | simon-thasi mathathias-modin joarib-ma jonathan-apphus judah beth-zur gezer judea joppa ashdod | What defence works does the decree attribute to Simon after Jonathan’s death?
The recital places Simon in the line of Mathathias and Jarib and recalls Jonathan’s high priesthood. It credits Simon with paying troops and strengthening Bethsura on Judea’s border, Joppe on the sea and Gazara by Azotus, with Jewish defenders. The three distinct places receive different locators. -/
theorem inscription (son : Talmud.Person → Talmud.Person → Prop)
    (line : Talmud.Person → Catalog.Entry → Prop)
    (succeeds : Talmud.Person → Talmud.Person → Prop)
    (guards : Talmud.Person → Catalog.Entry → Prop)
    (border : Catalog.Entry → Catalog.Entry → Prop)
    (coastal : Catalog.Entry → Prop)
    (family : son Catalog.«simon-thasi» Catalog.«mathathias-modin» ∧ line Catalog.«mathathias-modin» Catalog.«joarib-ma»)
    (change : succeeds Catalog.«simon-thasi» Catalog.«jonathan-apphus»)
    (posts : guards Catalog.judah Catalog.«beth-zur» ∧ guards Catalog.judah Catalog.gezer)
    (sites : border Catalog.«beth-zur» Catalog.judea ∧ coastal Catalog.joppa ∧ border Catalog.gezer Catalog.ashdod) :
    ∃ p a b c, (son p Catalog.«mathathias-modin» ∧ line Catalog.«mathathias-modin» Catalog.«joarib-ma») ∧ succeeds p Catalog.«jonathan-apphus» ∧ [a,b,c].Nodup ∧ (guards Catalog.judah a ∧ guards Catalog.judah c) ∧ border a Catalog.judea ∧ coastal b ∧ border c Catalog.ashdod := by
  exact ⟨_,_,_,_,family,change,by decide,posts,sites⟩

/-! 1Ma.14.35 1Ma.14.36 1Ma.14.37 1Ma.14.38 1Ma.14.39 1Ma.14.40 | judah simon-thasi jerusalem david demetrius-crete romans | Who confirms the choice of high priest after the change at the castle?
The account joins the people’s elevation of Simon to the removal of the old garrison from Jerusalem’s city of David and its replacement by Jews. Demetrius confirms the office and hears of Roman friendship. The popular choice and royal confirmation share one beneficiary. -/
theorem recognition (chooses confirms : Talmud.Person → Talmud.Person → Prop)
    (defendsQuarter : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (friends : Catalog.Entry → Talmud.Person → Prop)
    (localChoice : chooses Catalog.judah Catalog.«simon-thasi»)
    (guard : defendsQuarter Catalog.judah Catalog.jerusalem Catalog.david)
    (king : confirms Catalog.«demetrius-crete» Catalog.«simon-thasi»)
    (report : friends Catalog.romans Catalog.judah) :
    ∃ h p, chooses h p ∧ defendsQuarter h Catalog.jerusalem Catalog.david ∧ confirms Catalog.«demetrius-crete» p ∧ friends Catalog.romans h := by
  exact ⟨_,_,localChoice,guard,king,report⟩

/-! 1Ma.14.41 1Ma.14.42 1Ma.14.43 1Ma.14.44 1Ma.14.45 1Ma.14.46 1Ma.14.47 | judah simon-thasi | Does the consent about Simon settle what happens after the rise of a faithful prophet?
The grant covers priesthood, administration, appointments and public documents, with restrictions on countermanding them and on the insignia of office. Simon accepts. Read as securing tenure until a faithful prophet arises, the clause admits extensions that differ at that boundary. -/
theorem term (consents : Talmud.Person → Talmud.Person → Prop)
    (choice : consents Catalog.judah Catalog.«simon-thasi»)
    (boundary : Nat) :
    ∃ p, consents Catalog.judah p ∧ ∃ a b : Nat → Prop, (∀ t, t < boundary → a t ∧ b t) ∧ a boundary ∧ ¬ b boundary := by
  exact ⟨_,choice,fun _ => True,fun t => t < boundary,fun _ h => ⟨trivial,h⟩,trivial,Nat.lt_irrefl _⟩

/-! 1Ma.14.47 1Ma.14.48 1Ma.14.49 | simon-thasi | What two uses of the written act are distinguished at the close?
A conspicuous bronze display is ordered at the sanctuary and a copy for Simon and his sons in the treasury. If the public display and treasury storage are disjoint locations at that time, the instructions require two physical witnesses to one act. -/
theorem copies (display stored : Nat → Prop)
    (forFamily : Nat → Talmud.Person → Prop)
    (publicAct : ∃ x, display x)
    (copy : ∃ x, stored x ∧ forFamily x Catalog.«simon-thasi»)
    (separate : ∀ x, display x → ¬ stored x) :
    ∃ a b, a ≠ b ∧ display a ∧ stored b ∧ forFamily b Catalog.«simon-thasi» := by
  grind

/-! 1Ma.15.1 1Ma.15.2 1Ma.15.3 1Ma.15.4 1Ma.15.5 1Ma.15.6 1Ma.15.7 1Ma.15.8 1Ma.15.9 | antiochus-demetrius demetrius-seleucus simon-thasi judah jerusalem | Which promises in the island letter depend explicitly on recovery of the kingdom?
Antiochus son of Demetrius writes from the islands to Simon and the Jewish people. He describes warships, confirms remissions, permits coinage and declares Jerusalem free. His further promise of glory is tied to recovery of the kingdom. The grant clauses can hold before that condition is met. -/
theorem islandLetter (son writes : Talmud.Person → Talmud.Person → Prop)
    (coins : Talmud.Person → Prop)
    (free : Catalog.Entry → Prop)
    (header : son Catalog.«antiochus-demetrius» Catalog.«demetrius-seleucus» ∧ writes Catalog.«antiochus-demetrius» Catalog.«simon-thasi» ∧ writes Catalog.«antiochus-demetrius» Catalog.judah)
    (grant : coins Catalog.«simon-thasi» ∧ free Catalog.jerusalem) :
    ∃ k, (son k Catalog.«demetrius-seleucus» ∧ writes k Catalog.«simon-thasi» ∧ writes k Catalog.judah) ∧ (coins Catalog.«simon-thasi» ∧ free Catalog.jerusalem) ∧ ∃ recovered glory : Prop, (recovered → glory) ∧ ¬ recovered ∧ ¬ glory := by
  exact ⟨_,header,grant,False,False,id,id,id⟩

/-! 1Ma.15.10 1Ma.15.11 1Ma.15.12 1Ma.15.13 1Ma.15.14 1Ma.15.25 1Ma.15.37 | antiochus-demetrius tryphon dor orthosias | Does the land and sea blockade at Dora preclude the later flight by ship?
In year 174 Antiochus pursues Tryphon down the coast. The besieging force and ships close the city, and the renewed assault still holds Tryphon inside. A later departure for Orthosias by ship must belong to a different stage if departure is impossible during the closure. -/
theorem blockade (besieges : Talmud.Person → Talmud.Person → Catalog.Entry → Nat → Prop)
    (sails : Talmud.Person → Catalog.Entry → Nat → Prop)
    (early late : Nat)
    (siege : besieges Catalog.«antiochus-demetrius» Catalog.tryphon Catalog.dor early)
    (closed : ∀ t, besieges Catalog.«antiochus-demetrius» Catalog.tryphon Catalog.dor t → ¬ sails Catalog.tryphon Catalog.orthosias t)
    (escape : sails Catalog.tryphon Catalog.orthosias late)
    (order : early ≤ late) :
    early < late ∧ ¬ besieges Catalog.«antiochus-demetrius» Catalog.tryphon Catalog.dor late := by
  constructor
  · apply Nat.lt_of_le_of_ne order
    intro e
    exact closed _ siege (e.symm ▸ escape)
  · exact fun h => closed _ h escape

/-! 1Ma.15.15 1Ma.15.16 1Ma.15.17 1Ma.15.18 1Ma.15.19 1Ma.15.20 1Ma.15.21 1Ma.15.24 | numenius-envoy rome simon-thasi lucius-consul romans ptolemee-letter judah | Whose authority does the circular invoke and to whom are fugitives to be delivered?
Numenius comes from Rome. Lucius the Roman consul addresses Ptolemee, recalls the shield, asks for nonaggression and refusal of aid to opponents, and directs the return of fugitives to Simon. The sender of the Jewish mission can thus also be the recipient of a surrender without being the king addressed. -/
theorem circular (returns consulOf : Talmud.Person → Catalog.Entry → Prop)
    (addresses sentBy : Talmud.Person → Talmud.Person → Prop)
    (mandate : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (mission : returns Catalog.«numenius-envoy» Catalog.rome ∧ sentBy Catalog.«numenius-envoy» Catalog.«simon-thasi»)
    (title : consulOf Catalog.«lucius-consul» Catalog.romans)
    (letter : addresses Catalog.«lucius-consul» Catalog.«ptolemee-letter»)
    (order : mandate Catalog.«ptolemee-letter» Catalog.judah Catalog.«simon-thasi») :
    ∃ a b p, (returns Catalog.«numenius-envoy» Catalog.rome ∧ sentBy Catalog.«numenius-envoy» p) ∧ consulOf a Catalog.romans ∧ addresses a b ∧ mandate b Catalog.judah p ∧ b ≠ p := by
  exact ⟨_,_,_,mission,title,letter,order,by decide⟩

set_option maxRecDepth 4096

set_option maxHeartbeats 1600000

/-! 1Ma.15.22 1Ma.15.23 1Ma.15.24 | lampsacus spartans delus myndus sicyon caria samos pamphylia lycia alicarnassus cos side arvad rhodes phaselis gortyna cnidus cyprus cyrene | Do the typed names of all nineteen destinations reproduce the order of the western lists?
Between the four kings and the copy to Simon and the Jews, the recipients include the Spartans among place names. Map each typed entry to its own directory key. This identifies the full sequence in the Douay, Italian and Latin records. The Russian list has a different order and its first reading remains unresolved. -/
theorem nineteen :
    let recipients := [Catalog.lampsacus,Catalog.spartans,Catalog.delus,Catalog.myndus,Catalog.sicyon,Catalog.caria,Catalog.samos,Catalog.pamphylia,Catalog.lycia,Catalog.alicarnassus,Catalog.cos,Catalog.side,Catalog.arvad,Catalog.rhodes,Catalog.phaselis,Catalog.gortyna,Catalog.cnidus,Catalog.cyprus,Catalog.cyrene].map Catalog.Entry.slug; recipients.Nodup ∧ recipients = RomanLetters.keys RomanLetters.en ∧ recipients = RomanLetters.keys RomanLetters.it ∧ recipients = RomanLetters.keys RomanLetters.la ∧ recipients ≠ RomanLetters.keys RomanLetters.ru := by
  decide +kernel

/-! 1Ma.15.25 1Ma.15.26 1Ma.15.27 1Ma.15.28 1Ma.15.29 1Ma.15.30 1Ma.15.31 1Ma.15.35 | antiochus-demetrius tryphon dor simon-thasi athenobius-envoy joppa gezer jerusalem judea | Which towns does the king claim after rejecting the assistance sent by Simon?
At Dora Antiochus confines Tryphon yet rejects the two thousand men and supplies from Simon. Through Athenobius he claims Joppe, Gazara and the castle in Jerusalem and demands tribute beyond Judea. Three sites belong to the claim even though the next reply prices only two. -/
theorem refusal (confines : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (refusesAid : Talmud.Person → Talmud.Person → Nat → Prop)
    (claims : Talmud.Person → Catalog.Entry → Prop)
    (beyond : Talmud.Person → Catalog.Entry → Prop)
    (siege : confines Catalog.«antiochus-demetrius» Catalog.tryphon Catalog.dor)
    (offer : refusesAid Catalog.«antiochus-demetrius» Catalog.«simon-thasi» 2000)
    (message : claims Catalog.«athenobius-envoy» Catalog.joppa ∧ claims Catalog.«athenobius-envoy» Catalog.gezer ∧ claims Catalog.«athenobius-envoy» Catalog.jerusalem)
    (tribute : beyond Catalog.«athenobius-envoy» Catalog.judea) :
    ∃ k p, confines k Catalog.tryphon Catalog.dor ∧ refusesAid k Catalog.«simon-thasi» 2000 ∧ (claims p Catalog.joppa ∧ claims p Catalog.gezer ∧ claims p Catalog.jerusalem) ∧ beyond p Catalog.judea ∧ [Catalog.joppa,Catalog.gezer,Catalog.jerusalem].Nodup := by
  exact ⟨_,_,siege,offer,message,tribute,by decide⟩

/-! 1Ma.15.28 1Ma.15.29 1Ma.15.30 1Ma.15.31 1Ma.15.32 1Ma.15.33 1Ma.15.34 1Ma.15.35 1Ma.15.36 | athenobius-envoy simon-thasi jerusalem joppa gezer | How far apart are the sums in the demand and Simon’s reply?
Athenobius comes to Jerusalem with an alternative of five hundred talents plus another five hundred for damages and tribute. Simon claims an inheritance and offers a hundred for Joppe and Gazara. Comparing the quoted totals gives a difference of nine hundred. The reply does not concede the full scope of the demand. -/
theorem reply (visits : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (offer : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (first second : Nat)
    (audience : visits Catalog.«athenobius-envoy» Catalog.«simon-thasi» Catalog.jerusalem)
    (terms : first = 500 ∧ second = 500)
    (answer : offer Catalog.«simon-thasi» Catalog.joppa Catalog.gezer = 100) :
    ∃ p, visits Catalog.«athenobius-envoy» p Catalog.jerusalem ∧ first + second = offer p Catalog.joppa Catalog.gezer + 900 ∧ first + second = 10 * offer p Catalog.joppa Catalog.gezer := by
  exact ⟨_,audience,by omega,by omega⟩

/-! 1Ma.15.37 1Ma.15.38 1Ma.15.39 1Ma.15.40 1Ma.15.41 | tryphon orthosias cendebeus jabneel gedor-coast judea | Who takes responsibility for the coast while the king pursues Tryphon?
Tryphon flees by ship to Orthosias. The king delegates command on the coast to Cendebeus. He reaches Jamnia and builds at Gedor for incursions into Judea. The destination of the ship is distinct from the point used to launch those incursions. -/
theorem coastalCommand (sails arrives : Talmud.Person → Catalog.Entry → Prop)
    (base : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (escape : sails Catalog.tryphon Catalog.orthosias)
    (arrival : arrives Catalog.cendebeus Catalog.jabneel)
    (post : base Catalog.cendebeus Catalog.«gedor-coast» Catalog.judea) :
    ∃ a b p, sails Catalog.tryphon a ∧ arrives p Catalog.jabneel ∧ base p b Catalog.judea ∧ a ≠ b := by
  exact ⟨_,_,_,escape,arrival,post,by decide⟩

/-! 1Ma.16.1 1Ma.16.2 1Ma.16.3 1Ma.16.4 | john-simon simon-thasi cendebeus gezer israel judas-simon modin-ma | Which of the two sons is also the messenger from Gazara?
John reports the action of Cendebeus to his father Simon. Recalling the family’s service to Israel, Simon commissions his two eldest sons, Judas and John. The force rests at Modin. The reporter is one of those sent to meet the reported threat. -/
theorem newGeneration (reports : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (sendsSon serves : Talmud.Person → Talmud.Person → Prop)
    (rests : Talmud.Person → Catalog.Entry → Prop)
    (message : reports Catalog.«john-simon» Catalog.«simon-thasi» Catalog.cendebeus Catalog.gezer)
    (past : serves Catalog.«simon-thasi» Catalog.israel)
    (call : sendsSon Catalog.«simon-thasi» Catalog.«judas-simon» ∧ sendsSon Catalog.«simon-thasi» Catalog.«john-simon»)
    (camp : rests Catalog.«john-simon» Catalog.«modin-ma») :
    ∃ p a b, reports a p Catalog.cendebeus Catalog.gezer ∧ serves p Catalog.israel ∧ a ≠ b ∧ (sendsSon p b ∧ sendsSon p a) ∧ rests a Catalog.«modin-ma» := by
  exact ⟨_,_,_,message,past,by decide,call,camp⟩

/-! 1Ma.16.4 1Ma.16.5 1Ma.16.6 1Ma.16.7 1Ma.16.8 1Ma.16.9 1Ma.16.10 | john-simon cendebeus cedron-town judas-simon ashdod judea | How does the unnamed river crossing relate to the named town of Cedron?
The leader crosses first and the fearful troops follow. Cavalry are placed among the footmen and Cendebeus flees. Judas is wounded and John pursues to Cedron, then to the towers near Azotus before returning to Judea. The earlier water barrier need not be identified with the later town. -/
theorem firstAcross (firstCross flees wounded : Talmud.Person → Nat)
    (companyCross : Nat)
    (reaches : Talmud.Person → Catalog.Entry → Nat)
    (first : firstCross Catalog.«john-simon» < companyCross)
    (battle : companyCross < flees Catalog.cendebeus)
    (later : flees Catalog.cendebeus ≤ reaches Catalog.«john-simon» Catalog.«cedron-town»)
    (brother : wounded Catalog.«judas-simon» ≤ reaches Catalog.«john-simon» Catalog.«cedron-town»)
    (towers : reaches Catalog.«john-simon» Catalog.«cedron-town» ≤ reaches Catalog.«john-simon» Catalog.ashdod)
    (back : reaches Catalog.«john-simon» Catalog.ashdod < reaches Catalog.«john-simon» Catalog.judea) :
    firstCross Catalog.«john-simon» < reaches Catalog.«john-simon» Catalog.«cedron-town» ∧ wounded Catalog.«judas-simon» < reaches Catalog.«john-simon» Catalog.judea := by
  omega

/-! 1Ma.16.11 1Ma.16.12 1Ma.16.13 1Ma.16.14 1Ma.16.15 1Ma.16.16 1Ma.16.17 | ptolemee-abobus abobus-ma jericho simon-thasi judea mathathias-simon judas-simon doch israel | Which members of the high priest’s household die at the feast in Doch?
Ptolemee son of Abobus commands the plain of Jericho and plots against his father-in-law. Simon comes through Judea with Mathathias and Judas in the eleventh month of year 177. The host’s betrayal in Israel kills the three named guests along with servants. The named count is a lower bound. -/
theorem feast (son betraysHouse : Talmud.Person → Talmud.Person → Prop)
    (commands travels : Talmud.Person → Catalog.Entry → Prop)
    (killsAt : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (host : son Catalog.«ptolemee-abobus» Catalog.«abobus-ma» ∧ commands Catalog.«ptolemee-abobus» Catalog.jericho)
    (journey : travels Catalog.«simon-thasi» Catalog.judea)
    (kin : son Catalog.«mathathias-simon» Catalog.«simon-thasi» ∧ son Catalog.«judas-simon» Catalog.«simon-thasi»)
    (deaths : killsAt Catalog.«ptolemee-abobus» Catalog.«simon-thasi» Catalog.doch ∧ killsAt Catalog.«ptolemee-abobus» Catalog.«mathathias-simon» Catalog.doch ∧ killsAt Catalog.«ptolemee-abobus» Catalog.«judas-simon» Catalog.doch)
    (treachery : betraysHouse Catalog.«ptolemee-abobus» Catalog.israel) :
    ∃ k p a b, (son k Catalog.«abobus-ma» ∧ commands k Catalog.jericho) ∧ travels p Catalog.judea ∧ (son a p ∧ son b p) ∧ [p,a,b].Nodup ∧ (killsAt k p Catalog.doch ∧ killsAt k a Catalog.doch ∧ killsAt k b Catalog.doch) ∧ betraysHouse k Catalog.israel := by
  exact ⟨_,_,_,_,host,journey,kin,by decide,deaths,treachery⟩

/-! 1Ma.16.18 1Ma.16.19 1Ma.16.20 1Ma.16.21 1Ma.16.22 | ptolemee-abobus jerusalem john-simon gezer | Why does the order sent to Gazara fail to dispose of John?
Ptolemee requests an army, sends for the tribunes, dispatches men toward Jerusalem and sends others to kill John at Gazara. A runner reaches John first and he seizes his intended killers. The order and the warning concern one target who survives it. -/
theorem forewarned (dispatches : Talmud.Person → Catalog.Entry → Prop)
    (targets : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (warning arrival : Talmud.Person → Catalog.Entry → Nat)
    (survives : Talmud.Person → Prop)
    (city : dispatches Catalog.«ptolemee-abobus» Catalog.jerusalem)
    (plot : targets Catalog.«ptolemee-abobus» Catalog.«john-simon» Catalog.gezer)
    (runner : warning Catalog.«john-simon» Catalog.gezer < arrival Catalog.«john-simon» Catalog.gezer)
    (answer : survives Catalog.«john-simon») :
    ∃ p q, dispatches p Catalog.jerusalem ∧ targets p q Catalog.gezer ∧ warning q Catalog.gezer < arrival q Catalog.gezer ∧ survives q := by
  exact ⟨_,_,city,plot,runner,answer⟩

/-! 1Ma.16.23 1Ma.16.24 1Ma.9.22 | machabeus john-simon | How do the closing notices about Judas and John differ?
The earlier notice says many deeds of Judas remain unwritten. The ending points to a book of the days of John’s priesthood for his other deeds, wars and building. Being omitted from the present account is compatible with being recorded elsewhere. -/
theorem otherRecords (here elsewhere : Talmud.Person → Nat → Prop)
    (omitted : ∃ d, ¬ here Catalog.machabeus d)
    (otherBook : ∃ d, ¬ here Catalog.«john-simon» d ∧ elsewhere Catalog.«john-simon» d) :
    ∃ a b, ¬ here Catalog.machabeus a ∧ ¬ here Catalog.«john-simon» b ∧ elsewhere Catalog.«john-simon» b := by
  grind

end Bible.MachabeesSuccession
