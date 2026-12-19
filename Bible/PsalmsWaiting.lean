import Bible.Catalog

namespace Bible.PsalmsWaiting

/-! Psa.33.1 Psa.33.2 Psa.33.3 Psa.33.4 Psa.33.5 Psa.33.6 Psa.33.7 | achish david | How does the title’s dismissal relate to the singer’s invitation to others?
David changed his countenance before the ruler called Achimelech here and indexed with Achish in the Gath episode. Once dismissed, the singer invites the meek to join in praise. His testimony to rescue gives the invitation a speaker who has himself been in danger. -/
theorem dismissal (dismisses : Talmud.Person → Talmud.Person → Prop)
    (heard invites : Talmud.Person → Prop)
    (title : dismisses Catalog.achish Catalog.david)
    (answer : heard Catalog.david)
    (company : invites Catalog.david) :
    ∃ p, p ≠ Catalog.achish ∧ dismisses Catalog.achish p ∧ heard p ∧ invites p := by
  exact ⟨Catalog.david,by decide,title,answer,company⟩

/-! Psa.33.7 Psa.33.8 Psa.33.9 Psa.33.10 Psa.33.11 Psa.33.12 |  | How does the hunger of the rich test a proposed substitute for seeking?
The angel encamps around those who fear. Seekers are promised that no good will be withheld. If food counts among those goods, a rich person going hungry is a counterexample to treating riches alone as the promised condition. -/
theorem hunger (rich seeks hungry : Nat → Prop)
    (want : ∃ p, rich p ∧ hungry p)
    (promise : ∀ p, seeks p → ¬ hungry p) : ∃ p, rich p ∧ ¬ seeks p := by
  grind

/-! Psa.33.12 Psa.33.13 Psa.33.14 Psa.33.15 Psa.33.16 Psa.33.17 Psa.33.18 |  | Is refraining from guile the whole answer to the child who desires life?
The instructions govern tongue and lips, then require doing good and pursuing peace. The just are heard in their troubles. Even faultless speech cannot supply the missing pursuit if peace is neglected. -/
theorem pursuit (follows truthful doesGood seeksPeace : Prop)
    (teaching : follows ↔ truthful ∧ doesGood ∧ seeksPeace) :
    truthful → doesGood → (follows ↔ seeksPeace) := by
  grind

/-! Psa.33.18 Psa.33.19 Psa.33.20 Psa.33.21 Psa.33.22 Psa.33.23 |  | How can the just be frequently afflicted and rescued from every affliction?
Nearness to the contrite precedes the pairing of many troubles with deliverance from them all. Rescue quantifies over the troubles that occur. If at least two occur, the promise applies to two distinct instances. -/
theorem many (trouble rescued : Nat → Prop)
    (many : ∃ a b, a ≠ b ∧ trouble a ∧ trouble b)
    (allCases : ∀ t, trouble t → rescued t) : ∃ a b, a ≠ b ∧ rescued a ∧ rescued b := by
  obtain ⟨a,b,h,u,v⟩ := many
  exact ⟨a,b,h,allCases _ u,allCases _ v⟩

/-! Psa.34.1 Psa.34.2 Psa.34.3 Psa.34.4 Psa.34.5 Psa.34.6 Psa.34.7 Psa.34.8 | david | What reverses when the net hidden without cause catches its maker?
In the appeal for David the defender blocks the pursuers’ path. The trap hidden for the intended victim is asked to catch the pursuer. Its owner and its intended target can then be distinguished from the actual victim by two comparisons. -/
theorem net (sets catches : Talmud.Person → Talmud.Person → Prop)
    (pursuer : Talmud.Person)
    (other : pursuer ≠ Catalog.david)
    (plot : sets pursuer Catalog.david)
    (turn : catches pursuer pursuer) : ∃ p q, sets p q ∧ catches p p ∧ p ≠ q := by
  exact ⟨_,_,plot,turn,other⟩

/-! Psa.34.9 Psa.34.10 Psa.34.11 Psa.34.12 Psa.34.13 Psa.34.14 Psa.34.15 Psa.34.16 |  | Why does rejoicing at the singer’s distress count as a reversal of the earlier treatment?
The speaker praises the deliverer of the poor. Accusing witnesses repay good with evil. Where he fasted and mourned like a brother, they celebrate his misfortune. Reciprocal sympathy fails for this pair. -/
theorem repaid (mourns rejoicesAt : Nat → Nat → Prop)
    (me them : Nat)
    (sackcloth : mourns me them)
    (crowd : rejoicesAt them me)
    (opposite : ∀ p q, rejoicesAt p q → ¬ mourns p q) : ¬ (∀ p q, mourns p q → mourns q p) := by
  grind

/-! Psa.34.17 Psa.34.18 Psa.34.19 Psa.34.20 Psa.34.21 Psa.34.22 Psa.34.23 Psa.34.24 |  | Why appeal to a second witness after the enemies claim to have seen?
The speaker asks for rescue from lions and promises thanks in the assembly. His opponents speak peace with guile and claim eyewitness knowledge. The appeal to the Lord as one who has seen adds the demand for just judgment. The assertion of sight alone cannot establish truthfulness. -/
theorem witness (claimsSight guile impartial : Prop)
    (boast : claimsSight)
    (deceit : guile)
    (test : impartial → ¬ guile) : ¬ (claimsSight → impartial) := by
  grind

/-! Psa.34.24 Psa.34.25 Psa.34.26 Psa.34.27 Psa.34.28 |  | Whose joy is opposed and whose is welcomed at the close?
The petition asks that those celebrating harm be ashamed and that those pleased by justice rejoice. Applying both petitions to a single outcome requires keeping the two occasions of joy distinct. -/
theorem rejoicing (joy : Nat → Prop)
    (harm justice : Nat)
    (against : ¬ joy harm)
    (forRight : joy justice) : harm ≠ justice := by
  grind

/-! Psa.35.1 Psa.35.2 Psa.35.3 Psa.35.4 Psa.35.5 | david | What does planning on the bed add to the account of deceitful words?
David’s psalm moves from the unjust man’s inward decision and lack of fear to speech and a settled course. Planning harm in private supplies a counterexample to any account that confines the wrongdoing to speech. -/
theorem bed (describes : Talmud.Person → Nat → Prop)
    (deceives plans : Nat → Prop)
    (portrait : ∃ p, describes Catalog.david p ∧ deceives p ∧ plans p) :
    ¬ ∀ p, describes Catalog.david p → deceives p → ¬ plans p := by
  grind

/-! Psa.35.6 Psa.35.7 Psa.35.8 Psa.35.9 Psa.35.10 |  | How do the water images distinguish shelter from the source of life?
Mercy reaches heaven and judgment is like the deep. People take shelter under wings, drink of a torrent and see light by light. Given the offered abundance, someone who has reached shelter has both refuge and access to drink. -/
theorem fountain (sheltered drinks seesLight : Nat → Prop)
    (house : ∀ p, sheltered p → drinks p)
    (fountain : ∀ p, drinks p → seesLight p) : ∀ p, sheltered p → drinks p ∧ seesLight p := by
  exact fun p h => ⟨house _ h,fountain _ (house _ h)⟩

/-! Psa.35.10 Psa.35.11 Psa.35.12 Psa.35.13 |  | Who fails to stand in the prayer about being moved?
The speaker asks that pride’s foot and the sinner’s hand not displace him. Those who work iniquity themselves fall and cannot stand. If the request for stability is met, he cannot be among those unable to stand. -/
theorem foot (worker stands : Nat → Prop)
    (me : Nat)
    (fall : ∀ p, worker p → ¬ stands p) : stands me → ¬ worker me := by
  grind

/-! Psa.36.1 Psa.36.2 Psa.36.3 Psa.36.4 Psa.36.5 Psa.36.6 Psa.36.7 | david | Does an evildoer’s prosperity supply the reason for envy that David’s psalm rejects?
The opening warning compares their prosperity to grass about to wither. The alternative is to commit the way to God and wait for justice to appear. If envy requires a lasting advantage, a benefit known to wither fails that test. -/
theorem grass (envies : Talmud.Person → Nat → Prop)
    (withers lasts : Nat → Prop)
    (grass : ∀ g, withers g → ¬ lasts g)
    (test : ∀ p g, envies p g → lasts g) : ∀ g, withers g → ¬ envies Catalog.david g := by
  grind

/-! Psa.36.7 Psa.36.8 Psa.36.9 Psa.36.10 Psa.36.11 Psa.36.12 Psa.36.13 Psa.36.14 Psa.36.15 |  | What threat makes waiting difficult for the meek?
Wrath and envy are to cease. The meek will inherit while the wicked disappear, but meanwhile the sword and bow are aimed at the upright. A threat now and an eventual inheritance concern the same people. -/
theorem anger (meek threatened inherit : Nat → Prop)
    (assault : ∃ p, meek p ∧ threatened p)
    (promise : ∀ p, meek p → inherit p) : ¬ ∀ p, threatened p → ¬ inherit p := by
  grind

/-! Psa.36.16 Psa.36.17 Psa.36.18 Psa.36.19 Psa.36.20 Psa.36.21 Psa.36.22 |  | Which comparison fails when a small holding is judged better than great riches?
A little belonging to the just is preferred to abundant wealth of the wicked. Their arms fail and the just are fed in famine. A valuation rising with quantity alone cannot reproduce this ranking. -/
theorem little (small large : Nat)
    (value : Nat → Nat)
    (amount : small < large)
    (preference : value large < value small) : ¬ ∀ a b, a ≤ b → value a ≤ value b := by
  intro h
  have hv := h _ _ (Nat.le_of_lt amount)
  omega

/-! Psa.36.21 Psa.36.22 Psa.36.23 Psa.36.24 Psa.36.25 Psa.36.26 Psa.36.27 Psa.36.28 Psa.36.29 |  | Is the promise of support a promise against falling at all?
Borrowing without repayment is contrasted with giving and lending. The directed walker can fall, yet a supporting hand prevents injury. The aging witness adds a report about the just and their children. A fall without injury satisfies the conditional promise. -/
theorem support (fall help bruised : Prop)
    (hand : fall → help)
    (safety : help → ¬ bruised) : fall → help ∧ ¬ bruised := by
  grind

/-! Psa.36.29 Psa.36.30 Psa.36.31 Psa.36.32 Psa.36.33 Psa.36.34 |  | Does being watched by an accuser entail being condemned?
The just man’s speech and heart are governed by the law. His enemy watches to kill him, yet he is promised that he will neither be left in the enemy’s hands nor condemned in judgment. Observation and acquittal are compatible. -/
theorem judgment (watched abandoned condemned : Prop)
    (enemy : watched)
    (defence : ¬ abandoned ∧ ¬ condemned) : ¬ (watched → abandoned ∨ condemned) := by
  grind

/-! Psa.36.34 Psa.36.35 Psa.36.36 Psa.36.37 Psa.36.38 Psa.36.39 Psa.36.40 | lebanon | What does passing the same place a second time establish?
The observer saw the wicked high as the cedars of Libanus. On passing again he could find neither man nor place. A single successful sighting therefore fails to establish permanence. The closing assurance of help has a different ground in hope. -/
theorem cedar (seen : Nat → Prop)
    (likeTreesOf : Catalog.Entry → Nat → Prop)
    (firstVisit secondVisit : Nat)
    (tall : likeTreesOf Catalog.lebanon firstVisit ∧ seen firstVisit)
    (later : firstVisit < secondVisit)
    (gone : ¬ seen secondVisit) :
    ∃ t, likeTreesOf Catalog.lebanon t ∧ seen t ∧ ¬ (∀ u, t ≤ u → seen u) := by
  exact ⟨_,tall.1,tall.2,fun h => gone (h _ (Nat.le_of_lt later))⟩

/-! Psa.37.1 Psa.37.2 Psa.37.3 Psa.37.4 Psa.37.5 Psa.37.6 Psa.37.7 Psa.37.8 Psa.37.9 Psa.37.10 | david | What remains known when the sufferer can only groan?
In the prayer for David the arrows, burden, sores and failing strength end in a groan. All desire is said to be open to God. A desire expressed only in that groan therefore lies within the scope of what is known. -/
theorem groaning (desires utters : Talmud.Person → Nat → Prop)
    (known : Nat → Prop)
    (voice : ∃ d, desires Catalog.david d ∧ ¬ utters Catalog.david d)
    (sight : ∀ d, desires Catalog.david d → known d) :
    ∃ d, known d ∧ ¬ utters Catalog.david d := by
  grind

/-! Psa.37.10 Psa.37.11 Psa.37.12 Psa.37.13 Psa.37.14 Psa.37.15 Psa.37.16 |  | Which hearing is still expected when the speaker behaves like a deaf man?
The failing heart and distant neighbours leave the sufferer among accusers who use violence. He gives them no answer. His confidence concerns God hearing his prayer, so his silence to the accusers need not block the hoped-for hearing. -/
theorem noReply (answersAccusers hopes heard : Prop)
    (silence : ¬ answersAccusers)
    (trust : hopes)
    (promise : hopes → heard) : heard ∧ ¬ (heard → answersAccusers) := by
  grind

/-! Psa.37.17 Psa.37.18 Psa.37.19 Psa.37.20 Psa.37.21 Psa.37.22 Psa.37.23 |  | Does confession vindicate the conduct of the enemies?
The speaker admits iniquity and fears a fall that would please his enemies. Yet he calls their hatred wrongful and says they repay good with evil. His own confession supplies no acquittal for them. -/
theorem twoWrongs (confesses unjustHatred asksHelp : Prop)
    (admission : confesses)
    (attack : unjustHatred)
    (appeal : asksHelp) : asksHelp ∧ ¬ (confesses → ¬ unjustHatred) := by
  grind

/-! Psa.38.1 Psa.38.2 Psa.38.3 Psa.38.4 Psa.38.5 | david jeduthun | Does the guard at the mouth impose permanent silence?
The canticle of David for Idithun begins with the decision to restrain the tongue before a sinner. Sorrow grows, meditation burns and the tongue finally asks about the measure of life. The resolution thus precedes a recorded utterance by the same singer. -/
theorem guard (addressed : Talmud.Person → Talmud.Person → Prop)
    (guards speaks : Talmud.Person → Nat)
    (title : addressed Catalog.david Catalog.jeduthun)
    (fire : Nat)
    (quiet : guards Catalog.david < fire)
    (words : fire < speaks Catalog.david) :
    ∃ p, addressed p Catalog.jeduthun ∧ guards p < speaks p := by
  exact ⟨_,title,Nat.lt_trans quiet words⟩

/-! Psa.38.5 Psa.38.6 Psa.38.7 Psa.38.8 Psa.38.9 |  | Which unknown accompanies the accumulation of goods?
A life has a measure. The passer-by gathers goods without knowing who will collect them. The question about hope turns elsewhere. The existence of a successor can be granted without any knowledge of that person’s identity. -/
theorem gatherer (collects identified : Nat → Prop)
    (estate : ∃ p, collects p)
    (ignorance : ¬ ∃ p, collects p ∧ identified p) : ∃ p, collects p ∧ ¬ identified p := by
  grind

/-! Psa.38.9 Psa.38.10 Psa.38.11 Psa.38.12 Psa.38.13 Psa.38.14 |  | What limit is placed on the request for refreshment?
The silence under correction gives way to a plea that tears be heard. Like his fathers the speaker is a sojourner. He asks to be refreshed before departure. A response that first came at departure would miss that requested interval. -/
theorem departure (appeal rest departure : Nat)
    (answer : appeal ≤ rest)
    (limit : rest < departure) : appeal < departure ∧ rest ≠ departure := by
  omega

/-! Psa.39.1 Psa.39.2 Psa.39.3 Psa.39.4 Psa.39.5 Psa.39.6 | david | What links the singer’s change of footing to the hope of others?
In David’s psalm waiting and a hearing precede rescue from the pit. Feet on a rock and a new song become visible evidence for others. The singer cannot enumerate all the wonders, yet even one observed work can lead a witness to hope. -/
theorem steps (observes : Nat → Talmud.Person → Prop)
    (hopes : Nat → Prop)
    (many : ∃ w, observes w Catalog.david)
    (effect : ∀ w, observes w Catalog.david → hopes w) :
    ∃ w, observes w Catalog.david ∧ hopes w := by
  grind

/-! Psa.39.7 Psa.39.8 Psa.39.9 Psa.39.10 Psa.39.11 |  | Is keeping the law in the heart equivalent to keeping it secret?
The answer about sacrifice turns to the written charge to do the divine will. The speaker delights in the law within and declares justice to a great assembly. The internal and public locations are both affirmed. -/
theorem heart (within declared concealed : Prop)
    (law : within)
    (assembly : declared)
    (publicWord : declared → ¬ concealed) : ¬ (within → concealed) := by
  grind

/-! Psa.39.11 Psa.39.12 Psa.39.13 Psa.39.14 Psa.39.15 Psa.39.16 Psa.39.17 Psa.39.18 |  | How can the one who reports care still ask for speed?
After public proclamation the singer finds himself surrounded by innumerable evils. He distinguishes those seeking his hurt from those seeking God. The poor man’s closing plea for immediate help coexists with present care. The request need not imply that care has ceased. -/
theorem care (poor caredFor urgent : Prop)
    (need : poor)
    (confidence : caredFor)
    (appeal : urgent) : poor ∧ ¬ (urgent → ¬ caredFor) := by
  grind

/-! Psa.40.1 Psa.40.2 Psa.40.3 Psa.40.4 Psa.40.5 | david | Does the blessing of the considerate exclude a sickbed?
The psalm for David blesses the one attentive to the poor and asks for help on the bed of suffering. The speaker then asks for healing. A sufferer who is helped meets the conditional assurance even while still ill. -/
theorem sickbed (attends ill aided : Talmud.Person → Prop)
    (promise : ∀ p, attends p → ill p → aided p) :
    attends Catalog.david → ¬ aided Catalog.david → ¬ ill Catalog.david := by
  grind

/-! Psa.40.5 Psa.40.6 Psa.40.7 Psa.40.8 Psa.40.9 Psa.40.10 |  | Who turns the whispered hostility into a breach of trust?
Enemies speculate about death and a visitor carries talk outside. The singer singles out the trusted guest at his bread. Since that guest turns on him, neither a shared meal nor trust guaranteed loyalty. -/
theorem guest (eats trusted betrays : Nat → Prop)
    (guest : ∃ g, eats g ∧ trusted g ∧ betrays g) :
    ¬ (∀ p, eats p → ¬ betrays p) ∧ ¬ (∀ p, trusted p → ¬ betrays p) := by
  grind

/-! Psa.40.10 Psa.40.11 Psa.40.12 Psa.40.13 Psa.40.14 | david israel | What separates the betrayer’s action from the closing blessing?
A plea to be raised follows the blow from the trusted guest. The enemy’s loss of triumph is taken as evidence of favour. The closing blessing names the God of Israel, widening the horizon from David’s own case. -/
theorem upheld (triumphOver favour : Talmud.Person → Prop)
    (blessesGodOf : Talmud.Person → Talmud.Person → Prop)
    (sign : ¬ triumphOver Catalog.david)
    (inference : ∀ p, ¬ triumphOver p → favour p)
    (ending : blessesGodOf Catalog.david Catalog.israel) :
    ∃ p, favour p ∧ blessesGodOf p Catalog.israel ∧ p ≠ Catalog.israel := by
  exact ⟨_,inference _ sign,ending,by decide⟩

/-! Psa.41.1 Psa.41.2 Psa.41.3 Psa.41.4 Psa.41.5 Psa.41.6 | korah | Which thirst is described by the hart at the fountains?
The song of the sons of Core moves from the panting animal to a soul asking when it may appear before God. Tears serve for bread both day and night. Recalling the procession leads to an injunction to hope that can still address a sorrowful soul. -/
theorem hart (songOfHouse : Talmud.Person → Nat → Prop)
    (thirsts sad urgedToHope : Nat → Prop)
    (voice : ∃ s, songOfHouse Catalog.korah s ∧ thirsts s ∧ sad s)
    (refrain : ∀ s, songOfHouse Catalog.korah s → sad s → urgedToHope s) :
    ∃ s, thirsts s ∧ sad s ∧ urgedToHope s := by
  grind

/-! Psa.41.6 Psa.41.7 Psa.41.8 Psa.41.9 | jordan hermon-mount mizar-mount | What places accompany the prayer between the two images of water?
The speaker remembers from Jordan, Hermoniim and the little hill, indexed as Mizar. Deep calls to deep as the waves pass over him. The region of remembrance has three distinct headings, even though the prayer turns to one addressee by day and night. -/
theorem deep (remembersFrom : Catalog.Entry → Prop)
    (land : remembersFrom Catalog.jordan ∧ remembersFrom Catalog.«hermon-mount» ∧ remembersFrom Catalog.«mizar-mount») :
    ∃ a b c, [a,b,c].Nodup ∧ remembersFrom a ∧ remembersFrom b ∧ remembersFrom c := by
  exact ⟨Catalog.jordan,Catalog.«hermon-mount»,Catalog.«mizar-mount»,by decide,land⟩

/-! Psa.41.4 Psa.41.6 Psa.41.9 Psa.41.10 Psa.41.11 Psa.41.12 |  | What recurs after the account of mercy by day and song by night?
Enemies repeat their question about the whereabouts of God. The speaker again addresses his downcast soul with a call to hope. The first call to hope therefore cannot be used to date the end of the taunts. -/
theorem repeatedQuestion (firstTaunt firstReply mercy secondTaunt lastReply : Nat)
    (start : firstTaunt < firstReply)
    (song : firstReply < mercy)
    (again : mercy < secondTaunt)
    (ending : secondTaunt < lastReply) : firstReply < secondTaunt ∧ firstTaunt < lastReply := by
  omega

/-! Psa.41.12 Psa.42.1 Psa.42.2 Psa.42.3 Psa.42.4 Psa.42.5 Psa.42.6 | david | How does the next psalm give a destination to the hope in the refrain?
A prayer for vindication in David’s psalm asks for light and truth to bring the speaker to the holy hill. From there he would go to the altar and praise on the harp. The earlier call to hope returns after this route has been named. -/
theorem altar (led hill altar praise : Talmud.Person → Prop)
    (light : led Catalog.david → hill Catalog.david)
    (route : ∀ p, hill p → altar p)
    (harp : ∀ p, altar p → praise p) :
    led Catalog.david → altar Catalog.david ∧ praise Catalog.david := by
  grind

/-! Psa.43.1 Psa.43.2 Psa.43.3 Psa.43.4 Psa.43.5 | korah israel | What part of the inherited account explains the refusal to trust the sword?
The sons of Core hear what their fathers told of the planting in the land. The saving of Jacob is ascribed to the king they address. Possession of the land and the denial of acquisition by their own sword belong to the same report. -/
theorem fathers (tellOf : Talmud.Person → Talmud.Person → Prop)
    (settled bySword : Talmud.Person → Prop)
    (tradition : tellOf Catalog.korah Catalog.israel)
    (gift : settled Catalog.israel)
    (denial : ¬ bySword Catalog.israel) :
    ∃ house, tellOf Catalog.korah house ∧ settled house ∧ ¬ bySword house := by
  exact ⟨_,tradition,gift,denial⟩

/-! Psa.43.4 Psa.43.5 Psa.43.6 Psa.43.7 Psa.43.8 Psa.43.9 Psa.43.10 |  | How far does the earlier victory warrant confidence about the next campaign?
The ancient account supports refusal to rely on bow or sword. Former rescue is celebrated, yet the army now goes out without the help it hoped for. A report of victory on one occasion cannot stand for success on every campaign. -/
theorem bow (helped : Nat → Prop)
    (earlier now : Nat)
    (victory : helped earlier)
    (withdrawal : ¬ helped now) : earlier ≠ now ∧ ¬ ∀ t, helped t := by
  grind

/-! Psa.43.10 Psa.43.11 Psa.43.12 Psa.43.13 Psa.43.14 Psa.43.15 Psa.43.16 Psa.43.17 |  | What does the sale add to the account of retreat and dispersal?
Turning back is followed by plunder, scattering and the image of a sale without return. A transaction reckoned at zero cannot furnish a positive payment. The following lines measure public disgrace instead. -/
theorem exchange (price expected : Nat)
    (noPrice : price = 0)
    (positive : expected > 0) : price < expected ∧ price ≠ expected := by
  omega

/-! Psa.43.17 Psa.43.18 Psa.43.19 Psa.43.20 Psa.43.21 Psa.43.22 |  | Could secret worship of another god go undetected under the stated test?
The community denies forgetting the covenant even in humiliation. It raises the hypothetical case of hands stretched to another god and appeals to a searcher of hidden things. With that premise, an undiscovered lapse cannot be the proposed explanation. -/
theorem secrets (forgot servedOther found : Prop)
    (search : forgot ∨ servedOther → found) : ¬ found → ¬ forgot ∧ ¬ servedOther := by
  grind

/-! Psa.43.12 Psa.43.21 Psa.43.22 Psa.43.23 Psa.43.24 Psa.43.25 Psa.43.26 |  | What changes in the second use of the sheep image?
The earlier comparison describes dispersal like sheep for food. The later one attributes exposure to death to fidelity and leads to a call for help from the dust. If exposure follows faithfulness in this instance, exposure is no sufficient test of desertion. -/
theorem sheep (faithful exposed scattered : Prop)
    (flock : scattered)
    (plea : faithful)
    (danger : faithful → exposed) : scattered ∧ ¬ (exposed → ¬ faithful) := by
  grind

/-! Psa.44.1 Psa.44.2 Psa.44.3 Psa.44.4 Psa.44.5 Psa.44.6 | korah | Whose speech is compared to a pen and who is told to gird a sword?
The song associated with the sons of Core presents the tongue of the singer as a swift pen. The king is addressed as the one advancing with sword and arrows. A relation of address lets the two actions be assigned without identifying singer and king. -/
theorem pen (singsFor : Talmud.Person → Talmud.Person → Prop)
    (pen sword : Talmud.Person → Prop)
    (addresses : Talmud.Person → Talmud.Person → Prop)
    (singer king : Talmud.Person)
    (voice : singsFor singer Catalog.korah ∧ pen singer)
    (poem : addresses singer king)
    (charge : sword king) :
    ∃ a b, singsFor a Catalog.korah ∧ pen a ∧ addresses a b ∧ sword b := by
  exact ⟨_,_,voice.1,voice.2,poem,charge⟩

/-! Psa.44.6 Psa.44.7 Psa.44.8 Psa.44.9 Psa.44.10 |  | What reason is given for the king’s elevation above his companions?
The king’s enduring throne has a sceptre of uprightness. The stated grounds of anointing are love of justice and hatred of iniquity. Fragrant garments and the queen’s finery follow. Neither of the two grounds may be dropped from the stated conjunction. -/
theorem anointing (lovesJustice hatesEvil grounds : Prop)
    (reason : grounds ↔ lovesJustice ∧ hatesEvil) : lovesJustice → (grounds ↔ hatesEvil) := by
  grind

/-! Psa.44.9 Psa.44.10 Psa.44.11 Psa.44.12 Psa.44.13 Psa.44.14 Psa.44.15 Psa.44.16 | ophir tyre | Do the two geographic names have the same function in the wedding scene?
The queen stands in gilded clothing, with Ophir named for the gold in the Hebrew parallel. Tyre supplies daughters bearing gifts. The king’s daughter and her companions are led in rejoicing. The source heading for the gold is distinct from the home of the gift bearers. -/
theorem gold (gold gifts : Catalog.Entry → Prop)
    (robe : gold Catalog.ophir)
    (visitors : gifts Catalog.tyre) : ∃ x y, gold x ∧ gifts y ∧ x ≠ y := by
  exact ⟨_,_,robe,visitors,by decide⟩

/-! Psa.44.15 Psa.44.16 Psa.44.17 Psa.44.18 |  | How does remembrance outlast the wedding company?
Companions enter with the daughter. Sons replace fathers as princes and the name is remembered through generations. If remembrance holds in every generation, no generation can be the last one remembering. -/
theorem generations (remembers : Nat → Prop)
    (promise : ∀ n, remembers n) : ¬ ∃ last, ∀ n, last < n → ¬ remembers n := by
  rintro ⟨n,h⟩
  exact h _ (Nat.lt_succ_self n) (promise _)

/-! Psa.45.1 Psa.45.2 Psa.45.3 Psa.45.4 Psa.45.5 Psa.45.6 | korah | Must every water in the song of the sons of Core threaten the city?
The sea roars and mountains move, while a river gladdens the city. The city remains firm because of the presence within it. The two scenes give movement and stability to different subjects. -/
theorem twoWaters (songOf : Talmud.Person → Prop)
    (moves glad : Nat → Prop)
    (mountain city : Nat)
    (title : songOf Catalog.korah)
    (sea : moves mountain)
    (river : glad city)
    (presence : ¬ moves city) :
    songOf Catalog.korah ∧ mountain ≠ city ∧ ∃ p, glad p ∧ ¬ moves p := by
  grind

/-! Psa.45.6 Psa.45.7 Psa.45.8 Psa.45.9 Psa.45.10 Psa.45.11 Psa.45.12 | israel | What remains the same on both sides of the invitation to behold the end of war?
Nations tremble before the first refrain. A summons to behold broken weapons and stillness leads to the second. Both call the God of Jacob protector. The change in the state of war does not require a change of protector. -/
theorem protector (protectedByGodOf : Talmud.Person → Nat → Prop)
    (war stillness : Nat)
    (order : war < stillness)
    (first : protectedByGodOf Catalog.israel war)
    (second : protectedByGodOf Catalog.israel stillness) :
    ∃ a b, a ≠ b ∧ protectedByGodOf Catalog.israel a ∧ protectedByGodOf Catalog.israel b := by
  exact ⟨_,_,Nat.ne_of_lt order,first,second⟩

end Bible.PsalmsWaiting
