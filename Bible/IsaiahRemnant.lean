import Bible.Catalog

namespace Bible.IsaiahRemnant

/-! Isa.8.1 Isa.8.2 Isa.8.3 Isa.8.4 | uriah-h0223g maher-shalal-hash-baz zechariah-h2148z jeberechiah | Which witnesses stand between the written order and the naming of the child?
Urias the priest and Zacharias son of Barachias witness the inscription. The naming of the child repeats its message about speed and spoil. The two witness roles remain distinct from the child’s role even when both signs are indexed by the same name. -/
theorem witnesses (attests : Talmud.Person → Talmud.Person → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (priest : attests Catalog.«uriah-h0223g» Catalog.«maher-shalal-hash-baz»)
    (other : attests Catalog.«zechariah-h2148z» Catalog.«maher-shalal-hash-baz»)
    (line : son Catalog.«zechariah-h2148z» Catalog.jeberechiah) :
    ∃ a b, a ≠ b ∧ attests a Catalog.«maher-shalal-hash-baz» ∧ attests b Catalog.«maher-shalal-hash-baz» ∧ son b Catalog.jeberechiah := by
  exact ⟨_,_,by decide,priest,other,line⟩

/-! Isa.8.3 Isa.8.4 | damascus assyria maher-shalal-hash-baz samaria | How many deadlines are given for the plunder of the two cities?
The strength of Damascus and the spoils of Samaria go before the king of Assyria before the child calls his parents. The same upper bound on both events also bounds the later of them. It leaves their order undetermined. -/
theorem speech (taken : Catalog.Entry → Catalog.Entry → Nat)
    (calls : Talmud.Person → Nat)
    (first : taken Catalog.damascus Catalog.assyria < calls Catalog.«maher-shalal-hash-baz»)
    (second : taken Catalog.samaria Catalog.assyria < calls Catalog.«maher-shalal-hash-baz») :
    max (taken Catalog.damascus Catalog.assyria) (taken Catalog.samaria Catalog.assyria) < calls Catalog.«maher-shalal-hash-baz» := by
  omega

/-! Isa.8.5 Isa.8.6 Isa.8.7 Isa.8.8 | rezin remaliah shelah-h7975a euphrates assyria judah jesus | Which waters are refused and which cross the banks into Juda?
Siloe is quiet. Rasin and the son of Romelia are preferred. The river figured as the power of Assyria rises over its banks and reaches Juda. The address to Emmanuel uses the identification also read in Matthew. The contrast needs two water sources and two different actions. -/
theorem waters (preferred : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (figures : Catalog.Entry → Catalog.Entry → Prop)
    (enters : Catalog.Entry → Talmud.Person → Prop)
    (addressed : Talmud.Person → Prop)
    (choice : preferred Catalog.rezin Catalog.remaliah Catalog.«shelah-h7975a»)
    (river : figures Catalog.euphrates Catalog.assyria)
    (flood : enters Catalog.euphrates Catalog.judah)
    (cry : addressed Catalog.jesus) :
    addressed Catalog.jesus ∧ ∃ a b, a ≠ b ∧ preferred Catalog.rezin Catalog.remaliah a ∧ figures b Catalog.assyria ∧ enters b Catalog.judah := by
  exact ⟨cry,_,_,by decide,choice,river,flood⟩

/-! Isa.8.9 Isa.8.10 Isa.8.11 Isa.8.12 Isa.8.13 |  | Does the command against fear exclude the reverence required in the next line?
The plans of the assembled peoples fail. The speaker is warned against following their alarm and told to fear the Lord. Giving both instructions a single object would turn them into contradictory demands. -/
theorem fear (fears : Nat → Prop)
    (alarm holy : Nat)
    (warning : ¬ fears alarm)
    (reverence : fears holy) : alarm ≠ holy := by
  grind

/-! Isa.8.13 Isa.8.14 Isa.8.15 | israel jerusalem | How can the same figure sanctify and be a stumbling stone?
The address gives sanctification to one audience. Both houses of Israel and the inhabitants of Jerusalem appear in the warning about stumbling, breaking and capture. The two predicates can be opposite for different recipients of the same sign. -/
theorem stone (sacred trips : Nat → Prop)
    (ofHouse : Nat → Talmud.Person → Prop)
    (lives : Nat → Catalog.Entry → Prop)
    (you them : Nat)
    (near : sacred you ∧ ¬ trips you)
    (fall : ofHouse them Catalog.israel ∧ lives them Catalog.jerusalem ∧ trips them) :
    you ≠ them ∧ ∃ p, ofHouse p Catalog.israel ∧ lives p Catalog.jerusalem ∧ trips p := by
  grind

/-! Isa.8.16 Isa.8.17 Isa.8.18 | israel jerusalem | Does the hiding of the face leave the house of Jacob without a sign?
The testimony is sealed and the speaker waits while the face is hidden. He and his children are given as signs in Israel from the Lord dwelling in Sion. This supplies a case in which a sign and the hidden face coincide. -/
theorem hidden (hidden : Talmud.Person → Prop)
    (signFrom : Talmud.Person → Catalog.Entry → Prop)
    (waits : Prop)
    (delay : hidden Catalog.israel ∧ waits)
    (family : signFrom Catalog.israel Catalog.jerusalem) :
    waits ∧ ¬ (∀ h, hidden h → ∀ c, ¬ signFrom h c) := by
  grind

/-! Isa.8.19 Isa.8.20 Isa.8.21 Isa.8.22 |  | What test must a voice pass before the hearer can ascribe morning light to it?
A proposal to consult the dead is answered by an appeal to the law and testimony. The consequence of speaking otherwise is darkness. This makes agreement necessary for light. It does not give a guarantee for every speaker who agrees. -/
theorem testimony (agrees light : Nat → Prop)
    (warning : ∀ s, ¬ agrees s → ¬ light s) : ∀ s, light s → agrees s := by
  grind

/-! Isa.9.1 Isa.9.2 | zebulun naphtali jordan galilee gentile | Which two parts of the territorial description belong to the earlier time?
The lands of Zabulon and Nephtali occur together first. The latter description gives the way of the sea, beyond Jordan, and Galilee of the Gentiles. The move from darkness to light follows this contrast. The model orders the descriptions without calculating a date. -/
theorem galilee (early : Talmud.Person → Nat)
    (later : Catalog.Entry → Catalog.Entry → Catalog.Entry → Nat)
    (first : early Catalog.zebulun = early Catalog.naphtali)
    (last : early Catalog.zebulun < later Catalog.jordan Catalog.galilee Catalog.gentile) :
    max (early Catalog.zebulun) (early Catalog.naphtali) < later Catalog.jordan Catalog.galilee Catalog.gentile := by
  omega

/-! Isa.9.2 Isa.9.3 Isa.9.4 Isa.9.5 | midian | Does the English denial of increased joy preclude rejoicing at deliverance?
The Douay wording denies an increase and then speaks of harvest joy and shared spoil. The yoke is overcome as in Madian. Even on one numerical scale, a positive level of joy can be unchanged while the number of people grows. -/
theorem increase (comparedWith : Catalog.Entry → Prop)
    (day : comparedWith Catalog.midian) :
    comparedWith Catalog.midian ∧ ∃ before after earlier now : Nat, before < after ∧ now ≤ earlier ∧ 0 < now := by
  exact ⟨day,1,2,3,3,by decide⟩

/-! Isa.9.6 Isa.9.7 | david | What does an unending peace on David’s throne imply about a proposed last year?
The titles given to the child culminate in Prince of Peace. The throne is to be established in justice from now on. For every proposed last year at or after the beginning, the next year is still covered by the promise. -/
theorem peace (peace : Talmud.Person → Nat → Prop)
    (start : Nat)
    (promise : ∀ t, start ≤ t → peace Catalog.david t) :
    ∀ t, start ≤ t → ∃ u, t < u ∧ peace Catalog.david u := by
  exact fun t h => ⟨t+1,Nat.lt_succ_self t,promise _ (Nat.le.step h)⟩

/-! Isa.9.8 Isa.9.9 Isa.9.10 Isa.9.11 Isa.9.12 | israel ephraim samaria rezin syria philistia | What prediction about a new assault is missing from the boast about rebuilding?
The word reaches Jacob. Ephraim and Samaria plan to replace bricks with stone and trees with cedars. The opponents of Rasin rise and the account names attacks on Israel from Syria and Philistia. A plan for better materials supplies no assurance against either approach. -/
theorem bricks (heard : Talmud.Person → Prop)
    (boast : Talmud.Person → Catalog.Entry → Prop)
    (enemies : Talmud.Person → Prop)
    (attacks : Catalog.Entry → Talmud.Person → Prop)
    (word : heard Catalog.israel)
    (plan : boast Catalog.ephraim Catalog.samaria)
    (rising : enemies Catalog.rezin)
    (fronts : attacks Catalog.syria Catalog.israel ∧ attacks Catalog.philistia Catalog.israel) :
    heard Catalog.israel ∧ enemies Catalog.rezin ∧ ¬ (boast Catalog.ephraim Catalog.samaria → ∀ c, ¬ attacks c Catalog.israel) := by
  grind

/-! Isa.9.13 Isa.9.14 Isa.9.15 Isa.9.16 Isa.9.17 | israel | Can the head and tail be separated by the day on which they are removed?
Israel does not turn back. The honoured elder and the prophet teaching lies are identified as head and tail. Leaders misdirect and those led fall. The loss of both offices within one day leaves no intervening full day. -/
theorem headTail (head tail : Talmud.Person → Nat)
    (day : Nat)
    (together : head Catalog.israel = day ∧ tail Catalog.israel = day) :
    head Catalog.israel = tail Catalog.israel ∧ ¬ ∃ d, head Catalog.israel < d ∧ d < tail Catalog.israel := by
  omega

/-! Isa.9.18 Isa.9.19 Isa.9.20 Isa.9.21 | manasseh ephraim judah | Does a common opponent rule out conflict between the allies?
Wickedness burns through the thicket. Brothers no longer spare one another. The two houses of Manasses and Ephraim turn on one another and both oppose Juda. The Douay places both clauses in verse 20 before the repeated outstretched hand. -/
theorem brothers (against : Talmud.Person → Talmud.Person → Prop)
    (conflict : against Catalog.manasseh Catalog.ephraim ∧ against Catalog.ephraim Catalog.manasseh)
    (together : against Catalog.manasseh Catalog.judah ∧ against Catalog.ephraim Catalog.judah) :
    ¬ (∀ a b c, against a c → against b c → ¬ against a b) := by
  grind

/-! Isa.10.1 Isa.10.2 Isa.10.3 Isa.10.4 |  | Can enforcing an enacted rule alone protect the widow and orphan?
The writers themselves are accused of enacting injustice. If the rule’s effect is to deprive the poor of judgment, an instance of carrying it out while denying a remedy disproves a guarantee based on enactment. The question of aid at visitation remains. -/
theorem laws (enacted enforced deprives protects : Nat → Prop)
    (caseLaw : ∃ r, enacted r ∧ enforced r ∧ deprives r)
    (loss : ∀ r, deprives r → ¬ protects r) : ¬ (∀ r, enacted r → enforced r → protects r) := by
  grind

/-! Isa.10.5 Isa.10.6 Isa.10.7 | assyria | Which inference fails when the Assyrian is called a rod?
The charge against one people and the agent’s plan against many nations differ in scope. If one nation in Assyria’s plan lies outside the charge, being sent does not extend the commission to the whole plan. -/
theorem rod (sent plans : Catalog.Entry → Nat → Prop)
    (one : ∃ p, sent Catalog.assyria p)
    (more : ∃ q, plans Catalog.assyria q ∧ ¬ sent Catalog.assyria q) :
    ¬ (∀ a p, sent a p → ∀ q, plans a q → sent a q) := by
  grind

/-! Isa.10.8 Isa.10.9 Isa.10.10 Isa.10.11 Isa.10.12 | calneh carchemish hamath arpad samaria damascus jerusalem assyria | Does the series of comparisons already include the proposed result for Jerusalem?
Calano and Charcamis, Emath and Arphad, Samaria and Damascus are the three pairs. The speaker then proposes an extension from Samaria to Jerusalem. The closing judgment turns against Assyria itself. The fourth target is absent from the six earlier names. -/
theorem pairs :
    let pairs := [(Catalog.calneh,Catalog.carchemish),(Catalog.hamath,Catalog.arpad),(Catalog.samaria,Catalog.damascus)]
  let names := pairs.flatMap (fun p => [p.1,p.2])
  Catalog.samaria ∈ names ∧ Catalog.jerusalem ∉ names ∧ (Catalog.assyria,Catalog.jerusalem) ∉ pairs := by
  decide

/-! Isa.10.12 Isa.10.13 Isa.10.14 Isa.10.15 | assyria jerusalem | Where does the boast about strength overstep the role of the axe?
The king of Assyria claims the whole work of removing boundaries and gathering wealth. His reckoning follows the work on Sion. An instrument can take part in an act while depending on a wielder. That dependence is enough to refute a claim of unaided action. -/
theorem axe (worksOn : Catalog.Entry → Catalog.Entry → Prop)
    (depends unaided : Catalog.Entry → Prop)
    (act : worksOn Catalog.assyria Catalog.jerusalem)
    (axe : depends Catalog.assyria)
    (alone : ∀ a, unaided a → ¬ depends a) : ∃ a, worksOn a Catalog.jerusalem ∧ ¬ unaided a := by
  grind

/-! Isa.10.16 Isa.10.17 Isa.10.18 Isa.10.19 | israel | Does the child’s ability to record the remaining trees determine their original number?
The light of Israel burns like fire among thorns and trees. Even a fixed count that a child can write down is compatible with different earlier forests once some trees have burned. -/
theorem forest (fireOf : Talmud.Person → Prop)
    (flame : fireOf Catalog.israel)
    (left : Nat) : fireOf Catalog.israel ∧ ∃ a b : Nat, a ≠ b ∧ a - 1 = left ∧ b - 2 = left := by
  exact ⟨flame,left+1,left+2,by omega⟩

/-! Isa.10.20 Isa.10.21 Isa.10.22 Isa.10.23 | israel | Can a vast population fix the size of the returning remnant?
Those left of Israel cease leaning on the one who struck them. The sand of the sea supplies a comparison for the whole people. For any population of at least three the description of a nonempty proper remnant admits at least two different counts. -/
theorem sand (population : Talmud.Person → Nat)
    (many : 3 ≤ population Catalog.israel) :
    ∃ a b : Nat, 0 < a ∧ a < b ∧ b < population Catalog.israel := by
  exact ⟨1,2,by omega⟩

/-! Isa.10.24 Isa.10.25 Isa.10.26 Isa.10.27 | assyria jerusalem midian oreb egypt | Which two earlier deliverances inform the assurance to Sion about Assyria?
The burden on Sion is compared with Egypt. The answer recalls Madian at the rock of Oreb and a rod over the sea on the way of Egypt. Both precedents bear on removal of the same burden without locating the rock at the sea. -/
theorem precedents (burdens : Catalog.Entry → Catalog.Entry → Prop)
    (rockOf : Catalog.Entry → Talmud.Person → Prop)
    (seaWay : Catalog.Entry → Prop)
    (analogies : Catalog.Entry → Catalog.Entry → Prop)
    (load : burdens Catalog.assyria Catalog.jerusalem)
    (scourge : rockOf Catalog.midian Catalog.oreb ∧ analogies Catalog.midian Catalog.assyria)
    (rod : seaWay Catalog.egypt ∧ analogies Catalog.egypt Catalog.assyria) :
    ∃ a b, a ≠ b ∧ rockOf a Catalog.oreb ∧ seaWay b ∧ analogies a Catalog.assyria ∧ analogies b Catalog.assyria ∧ burdens Catalog.assyria Catalog.jerusalem := by
  exact ⟨_,_,by decide,scourge.1,rod.1,scourge.2,rod.2,load⟩

/-! Isa.10.28 Isa.10.29 | ai migron michmash geba ramah gibeah saul | Where is the equipment left in relation to the lodging?
The sequence runs from Aiath through Magron to Machmas, where the baggage is deposited. Gaba is the lodging. The alarm of Rama and flight of Saul’s Gabaath give reactions in other towns. The stop for baggage and the lodging occupy successive positions in the list. -/
theorem baggage :
    let approach := [Catalog.ai,Catalog.migron,Catalog.michmash,Catalog.geba]
  let reactions := [Catalog.ramah,Catalog.gibeah]
  approach[2]? = some Catalog.michmash ∧ approach[3]? = some Catalog.geba ∧ (Catalog.saul,Catalog.gibeah).2 ∈ reactions ∧ Catalog.geba ∉ reactions := by
  decide

/-! Isa.10.30 Isa.10.31 Isa.10.32 | gallim laishah anathoth madmenah gebim nob jerusalem | How does the signal from Nobe differ from the calls to the five preceding towns?
Gallim, Laisa and Anathoth hear the cry. Medemena and Gabim follow. The threat at Nobe faces Jerusalem. Neither endpoint is among those five names, so treating every name as the next lodging would erase a change of role. -/
theorem warnings :
    let calls := [Catalog.gallim,Catalog.laishah,Catalog.anathoth,Catalog.madmenah,Catalog.gebim]
  let gesture := (Catalog.nob,Catalog.jerusalem)
  calls.length = 5 ∧ gesture.1 ∉ calls ∧ gesture.2 ∉ calls ∧ gesture.1 ≠ gesture.2 := by
  decide

/-! Isa.10.32 Isa.10.33 Isa.10.34 | jerusalem lebanon | Does the gesture toward Jerusalem establish the city’s fall?
After the gesture comes the humbling of the lofty and the cutting of the thickets. The text names Libanus in the closing fall. The two named places allow a model where only the one named in the fall has fallen. -/
theorem lofty (threat : Catalog.Entry → Prop)
    (hand : threat Catalog.jerusalem) :
    ∃ falls : Catalog.Entry → Prop, threat Catalog.jerusalem ∧ falls Catalog.lebanon ∧ ¬ falls Catalog.jerusalem := by
  exact ⟨fun p => p = Catalog.lebanon,hand,rfl,by decide⟩

/-! Isa.11.1 Isa.11.2 Isa.11.3 Isa.11.4 Isa.11.5 | jesse | Which evidence is inadequate for the judgment promised to the shoot of Jesse?
Wisdom, counsel, understanding and fear precede the distinction between appearances and justice for the poor. If one ruling is delivered justly without depending on sight or hearsay alone, the two surface tests cannot exhaust the available grounds. -/
theorem judgment (shootOf : Talmud.Person → Nat → Prop)
    (just eyesOnly earsOnly : Nat → Prop)
    (judge : ∃ p, shootOf Catalog.jesse p ∧ just p ∧ ¬ eyesOnly p ∧ ¬ earsOnly p) :
    ¬ (∀ p, shootOf Catalog.jesse p → just p → eyesOnly p ∨ earsOnly p) := by
  grind

/-! Isa.11.6 Isa.11.7 Isa.11.8 Isa.11.9 |  | What links the wolf and the lamb to the child at the serpent’s den?
The pairs share a place without harm. The final comparison uses waters covering the sea to describe the reach of knowledge. A universal ban on hurt on the mountain includes both children and animals, whatever their customary relation. -/
theorem mountain (there hurts : Nat → Prop)
    (wolf child : Nat)
    (present : there wolf ∧ there child)
    (peace : ∀ a, there a → ¬ hurts a) : ¬ (hurts wolf ∨ hurts child) := by
  grind

/-! Isa.11.10 Isa.11.11 Isa.11.12 | gentile jesse israel judah assyria egypt pathros cush elam babylon hamath | Does the list of places of return exhaust the gathering under the standard?
The Gentiles seek the root of Jesse. The remnant comes from seven named regions and also the islands. The gathering of Israel and Juda extends to four quarters. An island origin outside the named seven rules out a restriction to the list. -/
theorem standard (seek : Catalog.Entry → Talmud.Person → Prop)
    (gathers : Talmud.Person → Prop)
    (island : Catalog.Entry)
    (origins : Catalog.Entry → Prop)
    (standard : seek Catalog.gentile Catalog.jesse ∧ gathers Catalog.israel ∧ gathers Catalog.judah)
    (sea : origins island) :
    let listed := [Catalog.assyria,Catalog.egypt,Catalog.pathros,Catalog.cush,Catalog.elam,Catalog.babylon,Catalog.hamath]
  island ∉ listed → listed.length = 7 ∧ seek Catalog.gentile Catalog.jesse ∧ gathers Catalog.israel ∧ gathers Catalog.judah ∧ ¬ (∀ c, origins c → c ∈ listed) := by
  exact fun outside => ⟨rfl,standard.1,standard.2.1,standard.2.2,fun all => outside (all _ sea)⟩

/-! Isa.11.13 Isa.11.14 | judah ephraim philistia edom moab ammon | What is the scope of the cessation of hostility?
The grievance between Ephraim and Juda ends. The coast of the Philistines, Edom, Moab and the children of Ammon then appear in a joint outward action. Distinguishing the internal pair from the external list prevents an inference of universal political peace. -/
theorem envy (fight : Talmud.Person → Talmud.Person → Prop)
    (actOn : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (settled : ¬ fight Catalog.judah Catalog.ephraim)
    (outward : ∀ c ∈ [Catalog.philistia,Catalog.edom,Catalog.moab,Catalog.ammon], actOn Catalog.judah Catalog.ephraim c) :
    ¬ fight Catalog.judah Catalog.ephraim ∧ actOn Catalog.judah Catalog.ephraim Catalog.philistia ∧ actOn Catalog.judah Catalog.ephraim Catalog.ammon := by
  exact ⟨settled,outward _ (by simp),outward _ (by simp)⟩

/-! Isa.11.15 Isa.11.16 | egypt-sea euphrates israel assyria egypt | Which obstacle is divided into seven channels for the crossing on foot?
The tongue of the sea of Egypt is laid waste. The river, indexed as the Euphrates, is struck into seven streams. The highway from Assyria is compared to Israel’s departure from Egypt. An equal count of crossings is unnecessary for that comparison. -/
theorem streams (waste : Catalog.Entry → Prop)
    (channels : Catalog.Entry → Nat)
    (route : Talmud.Person → Catalog.Entry → Prop)
    (sea : waste Catalog.«egypt-sea»)
    (river : channels Catalog.euphrates = 7)
    (paths : route Catalog.israel Catalog.assyria ∧ route Catalog.israel Catalog.egypt) :
    waste Catalog.«egypt-sea» ∧ (∃ r, r ≠ Catalog.«egypt-sea» ∧ channels r = 7) ∧ ∃ p, route p Catalog.assyria ∧ route p Catalog.egypt := by
  exact ⟨sea,⟨_,by decide,river⟩,_,paths⟩

/-! Isa.12.1 Isa.12.2 Isa.12.3 |  | When does the singer speak of drawing water with joy?
The song remembers anger that has turned to comfort. The speaker now expresses confidence and the hearers are promised joyful drawing. The confidence belongs to the speaker already, even if drawing still lies ahead. -/
theorem fountains (anger comfort trust drawing : Nat)
    (change : anger < comfort)
    (now : comfort ≤ trust)
    (prospect : trust < drawing) : anger < trust ∧ comfort < drawing := by
  omega

/-! Isa.12.4 Isa.12.5 Isa.12.6 | israel jerusalem | Why is a call to the inhabitant of Sion compatible with the whole earth hearing?
The deeds are to be announced among the peoples. The concluding call is addressed locally because the Holy One of Israel is in their midst. A proclamation reaching every place includes the place that receives the local appeal. -/
theorem proclamation (inMidst : Talmud.Person → Catalog.Entry → Prop)
    (announce : Catalog.Entry → Prop)
    (presence : inMidst Catalog.israel Catalog.jerusalem)
    (scope : ∀ c, announce c) : ∃ c, inMidst Catalog.israel c ∧ announce c := by
  exact ⟨_,presence,scope _⟩

/-! Isa.13.1 Isa.13.2 Isa.13.3 Isa.13.4 Isa.13.5 | isaiah amoz babylon | What distinguishes Babylon from the distant land in which the force is mustered?
The heading identifies a vision of Isaias son of Amos concerning Babylon. A signal and shouted orders assemble a host from afar. Recording the target of the vision separately from the origin of the force allows the same army to act against a different place. -/
theorem summons (son : Talmud.Person → Talmud.Person → Prop)
    (sees : Talmud.Person → Catalog.Entry → Prop)
    (fromLand against : Catalog.Entry → Prop)
    (title : son Catalog.isaiah Catalog.amoz ∧ sees Catalog.isaiah Catalog.babylon)
    (target : against Catalog.babylon)
    (far : ∃ c, fromLand c ∧ c ≠ Catalog.babylon) :
    ∃ p c t, son p Catalog.amoz ∧ sees p t ∧ fromLand c ∧ against t ∧ c ≠ t := by
  obtain ⟨c,hc,ne⟩ := far
  exact ⟨_,c,_,title.1,title.2,hc,target,ne⟩

/-! Isa.13.6 Isa.13.7 Isa.13.8 Isa.13.9 Isa.13.10 |  | Which light remains for the distressed if only the setting of the sun is considered?
Terror at the approaching day gives way to a description of the sky. Stars, sun and moon each lose their light. A proof of darkness based only on the sun would leave two of the named alternatives open. -/
theorem light (stars sun moon light : Prop)
    (sources : light → stars ∨ sun ∨ moon)
    (day : ¬ sun)
    (night : ¬ stars ∧ ¬ moon) : ¬ light := by
  grind

/-! Isa.13.11 Isa.13.12 Isa.13.13 | ophir | What is compared with the value of the finest gold?
The visitation lowers the proud while making a person more precious than fine gold. Ophir is named in the Hebrew comparison. The English gives the grade. Even a smaller valuation for common gold cannot reverse the comparison with it. -/
theorem gold (fine : Catalog.Entry → Nat)
    (person ordinary : Nat)
    (scale : ordinary ≤ fine Catalog.ophir)
    (rare : fine Catalog.ophir < person) : ordinary < person := by
  omega

/-! Isa.13.14 Isa.13.15 Isa.13.16 Isa.13.17 Isa.13.18 | media | Why would offering the invaders gold be an uncertain means of escape?
Flight toward one’s own land and the danger to those overtaken precede the description of the Medes. Neither silver nor gold attracts them. Where purchase of safety depends on desire for one of the two, that strategy fails. -/
theorem medes (silver gold boughtOff : Catalog.Entry → Prop)
    (condition : ∀ a, boughtOff a → silver a ∨ gold a)
    (medes : ¬ silver Catalog.media ∧ ¬ gold Catalog.media) : ¬ boughtOff Catalog.media := by
  grind

/-! Isa.13.19 Isa.13.20 Isa.13.21 Isa.13.22 | babylon chaldea sodom gomorrah arabia | Does the end of human settlement imply empty houses in the account of Babylon?
The pride of the Chaldeans is compared with the overthrow of Sodom and Gomorrha. The Arabian does not pitch a tent there. Beasts and birds occupy the ruins. The presence of creatures therefore cannot certify human habitation. -/
theorem occupants (prideOf tent likeFate : Catalog.Entry → Catalog.Entry → Prop)
    (creatures : Catalog.Entry → Prop)
    (fame : prideOf Catalog.babylon Catalog.chaldea)
    (ruin : likeFate Catalog.babylon Catalog.sodom ∧ likeFate Catalog.babylon Catalog.gomorrah)
    (abandoned : ¬ tent Catalog.arabia Catalog.babylon)
    (wild : creatures Catalog.babylon) :
    ∃ city, prideOf city Catalog.chaldea ∧ likeFate city Catalog.sodom ∧ likeFate city Catalog.gomorrah ∧ creatures city ∧ ¬ tent Catalog.arabia city := by
  exact ⟨_,fame,ruin.1,ruin.2,wild,abandoned⟩

/-! Isa.14.1 Isa.14.2 Isa.14.3 Isa.14.4 | israel babylon | What reversal precedes the saying against the king of Babylon?
The house of Jacob returns, strangers join it and the former oppressors are subdued. The saying about tribute ceasing is placed when the people have rest from servitude. Ordering the end of service before the saying distinguishes its setting from captivity. -/
theorem taunt (captivity rest : Talmud.Person → Nat)
    (taunt : Catalog.Entry → Nat)
    (release : captivity Catalog.israel < rest Catalog.israel)
    (occasion : rest Catalog.israel ≤ taunt Catalog.babylon) :
    captivity Catalog.israel < taunt Catalog.babylon := by
  omega

/-! Isa.14.4 Isa.14.5 Isa.14.6 Isa.14.7 Isa.14.8 | babylon lebanon | How is relief for the trees tied to the breaking of the rod?
The oppressive rule associated with Babylon is broken. The earth rests and the cedars of Libanus say that no one comes up to cut them down. In their speech, a new ascent by the cutter would disprove the announced cessation. -/
theorem cedars (falls : Catalog.Entry → Nat)
    (cuts : Catalog.Entry → Nat → Prop)
    (trees : ∀ t, falls Catalog.babylon ≤ t → ¬ cuts Catalog.lebanon t) :
    ∀ t, cuts Catalog.lebanon t → t < falls Catalog.babylon := by
  intro t h
  exact Nat.lt_of_not_ge (fun ge => trees t ge h)

/-! Isa.14.9 Isa.14.10 Isa.14.11 Isa.14.12 Isa.14.13 Isa.14.14 Isa.14.15 | lucifer zaphon | How does the announced destination differ from the speaker’s ambition?
The rulers below greet a fallen equal. The address to Lucifer quotes the desire to rise above the stars and sit on the northern mountain, indexed as Zaphon. In the poem’s vertical order, the pit lies below the starting point and the intended seat above it. -/
theorem descent (aim : Catalog.Entry → Catalog.Entry → Nat)
    (pit start : Nat)
    (boast : start < aim Catalog.lucifer Catalog.zaphon)
    (fall : pit < start) :
    pit < aim Catalog.lucifer Catalog.zaphon ∧ pit ≠ aim Catalog.lucifer Catalog.zaphon := by
  omega

/-! Isa.14.16 Isa.14.17 Isa.14.18 Isa.14.19 Isa.14.20 |  | Does power over other kings assure a burial like theirs?
The onlookers recall the destruction of cities and the refusal to release prisoners. The ruler who shook kingdoms is then excluded from the honour his peers receive in their graves. The two descriptions give one counterexample to a proposed reward for power. -/
theorem burial (shakes honoured : Nat → Prop)
    (tyrant : Nat)
    (past : shakes tyrant)
    (grave : ¬ honoured tyrant) : ¬ (∀ k, shakes k → honoured k) := by
  grind

/-! Isa.14.20 Isa.14.21 Isa.14.22 Isa.14.23 | babylon | How does the judgment reach beyond the ruler’s own burial?
The warning concerns children rising again to possess the earth. The name and offspring of Babylon are cut off, and its site becomes pools. If restoration of this dynasty requires a surviving heir, the remaining waters provide no such succession. -/
theorem succession (heir restored pools : Catalog.Entry → Prop)
    (need : ∀ c, restored c → heir c)
    (judgment : ¬ heir Catalog.babylon ∧ pools Catalog.babylon) :
    pools Catalog.babylon ∧ ¬ restored Catalog.babylon := by
  grind

/-! Isa.14.24 Isa.14.25 Isa.14.26 Isa.14.27 | assyria | Which burden is removed under the oath that no one can annul?
The stated purpose concerns the Assyrian and the yoke on the people’s shoulders. A later question denies the power to overturn the decree. If the only way to retain that yoke were to annul the purpose, its retention is excluded. -/
theorem oath (retained removed : Catalog.Entry → Prop)
    (annulled : Prop)
    (purpose : ¬ annulled → removed Catalog.assyria)
    (stands : ¬ annulled)
    (incompatible : ∀ y, removed y → ¬ retained y) :
    removed Catalog.assyria ∧ ¬ retained Catalog.assyria := by
  grind

/-! Isa.14.28 Isa.14.29 Isa.14.30 Isa.14.31 Isa.14.32 | philistia ahaz jerusalem | Why is the breaking of a rod insufficient ground for Philistia to rejoice?
The burden is dated to the death of Achaz. It warns of a further threat and the smoke from the north. The answer to the messengers rests on the founding of Sion. Distinguish the addressee of the warning from the location of hope. -/
theorem rodBroken (death : Talmud.Person → Nat)
    (warned : Catalog.Entry → Nat → Prop)
    (broken danger refuge : Catalog.Entry → Prop)
    (date : warned Catalog.philistia (death Catalog.ahaz))
    (warning : broken Catalog.philistia ∧ danger Catalog.philistia)
    (answer : refuge Catalog.jerusalem) :
    warned Catalog.philistia (death Catalog.ahaz) ∧ refuge Catalog.jerusalem ∧ ¬ (∀ c, broken c → ¬ danger c) := by
  grind

/-! Isa.15.1 Isa.15.2 Isa.15.3 | ar moab kir bajith nebo dibon medeba | Does the silence after the two destructions amount to silence throughout Moab?
Ar and the place indexed as Kir are silenced in the night. The house and Dibon are associated with mourning for Nabo and Medaba. Public weeping in Moab prevents extending the silence of the first pair to the entire region. -/
theorem night (silent inRegion : Catalog.Entry → Catalog.Entry → Prop)
    (mourns : Catalog.Entry → Catalog.Entry → Prop)
    (fall : silent Catalog.ar Catalog.moab ∧ silent Catalog.kir Catalog.moab)
    (voices : mourns Catalog.bajith Catalog.nebo ∧ mourns Catalog.dibon Catalog.medeba)
    (there : inRegion Catalog.dibon Catalog.moab)
    (cry : ∀ a b, mourns a b → ¬ silent a Catalog.moab) :
    silent Catalog.ar Catalog.moab ∧ silent Catalog.kir Catalog.moab ∧ mourns Catalog.bajith Catalog.nebo ∧ ¬ (∀ c, inRegion c Catalog.moab → silent c Catalog.moab) := by
  grind

/-! Isa.15.4 Isa.15.5 | heshbon jahaz elealeh moab zoar eglath-shelishiyah luhith horonaim | Which place hears the combined cry, and which place marks the flight?
The voice from Hesebon and Eleale reaches Jasa. The flight toward Segor follows. The Hebrew entry Eglath-shelishiyah corresponds to the Douay phrase about the heifer. It need not count as an additional stage of the route through Luith and Oronaim. -/
theorem cry (heard flight paired : Catalog.Entry → Catalog.Entry → Prop)
    (shout : heard Catalog.heshbon Catalog.jahaz ∧ heard Catalog.elealeh Catalog.jahaz)
    (refuge : flight Catalog.moab Catalog.zoar)
    (reading : paired Catalog.zoar Catalog.«eglath-shelishiyah») :
    ∃ h d, heard Catalog.heshbon h ∧ heard Catalog.elealeh h ∧ flight Catalog.moab d ∧ paired d Catalog.«eglath-shelishiyah» ∧ h ≠ d ∧ h ∉ [Catalog.luhith,Catalog.horonaim] := by
  exact ⟨_,_,shout.1,shout.2,refuge,reading,by decide,by decide⟩

/-! Isa.15.6 Isa.15.7 Isa.15.8 Isa.15.9 | nimrim brook-of-the-willows dibon eglaim beer-elim bajith nebo medeba moab | Are the withered grass, the removal and the blood located at one watercourse?
The waters of Nemrim accompany the loss of green growth. The torrent of the willows is a destination. Gallim and the well of Elim mark the cry around Moab, and the waters of Dibon are filled with blood. Only the latter name is repeated from the mourning in verse 2. -/
theorem waterways :
    let water := [Catalog.nimrim,Catalog.«brook-of-the-willows»,Catalog.dibon]
  let cries := [Catalog.eglaim,Catalog.«beer-elim»]
  let mourn := [Catalog.bajith,Catalog.dibon,Catalog.nebo,Catalog.medeba]
  water.Nodup ∧ water.filter (fun c => c ∈ mourn) = [Catalog.dibon] ∧ (Catalog.moab :: cries).filter (fun c => c ∈ water) = [] := by
  decide

end Bible.IsaiahRemnant
