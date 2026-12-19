import Bible.Catalog

namespace Bible.PsalmsPaths

/-! Psa.1.1 Psa.1.2 Psa.1.3 |  | Does the tree image put fruit on every day of meditation?
Meditation spans day and night. The tree by running water bears fruit in season. A schedule with unbroken attention and fruit in only one of two seasons meets both descriptions. The different time expressions matter. -/
theorem season :
    ∃ attends inSeason fruit : Bool → Prop, (∀ d, attends d) ∧ (∀ d, fruit d ↔ inSeason d) ∧ fruit true ∧ ¬ fruit false := by
  exact ⟨fun _ => True, fun d => d = true, fun d => d = true, fun _ => trivial, fun _ => Iff.rfl, rfl, by decide⟩

/-! Psa.1.3 Psa.1.4 Psa.1.5 Psa.1.6 |  | How does the wind image prepare for the two ways at judgment?
The rooted tree keeps its leaf. Dust is driven away and the way of the wicked perishes. A way that endures cannot be the vanishing one. If the two ways exhaust the choice, the enduring way must be the one known by the Lord. -/
theorem wind (just wicked lasts known : Prop)
    (ways : just ∨ wicked)
    (dust : wicked → ¬ lasts)
    (regard : just → known) : lasts → just ∧ known ∧ ¬ wicked := by
  grind

/-! Psa.2.1 Psa.2.2 Psa.2.3 Psa.2.4 Psa.2.5 Psa.2.6 | jerusalem | Does the rulers’ common plan control the appointment on Sion?
The gathered rulers propose to break the bonds. The heavenly reply includes the installation of a king on Sion. A successful veto would preclude that installation even if everyone in the council favoured it. -/
theorem council (installed : Catalog.Entry → Prop)
    (plan veto : Prop)
    (assembly : plan)
    (king : installed Catalog.jerusalem)
    (blocks : veto → ¬ installed Catalog.jerusalem) : plan ∧ ¬ veto := by
  grind

/-! Psa.2.6 Psa.2.7 Psa.2.8 Psa.2.9 | jerusalem | What expands beyond the mountain in the decree to the son?
The speaker is already appointed at Sion. Asking brings a promise extending to the nations and the ends of the earth, followed by the image of the iron rod. The location of the proclamation places no local limit on the promised possession. -/
theorem inheritance (appointed : Catalog.Entry → Prop)
    (asks nations ends iron : Prop)
    (seat : appointed Catalog.jerusalem)
    (promise : asks → nations ∧ ends)
    (rule : nations → iron) : asks → appointed Catalog.jerusalem ∧ ends ∧ iron := by
  grind

/-! Psa.2.10 Psa.2.11 Psa.2.12 Psa.2.13 |  | Can the instruction to kings be met by joy alone?
Rulers are told to accept instruction and serve with fear, rejoicing with trembling. Trust is called blessed as wrath approaches. Removing reverence from the response loses an explicit part of the instruction even if joy and trust remain. -/
theorem trembling (serves fears rejoices trusts blessed : Prop)
    (warning : serves → fears ∧ rejoices)
    (promise : trusts → blessed) : rejoices ∧ trusts ∧ ¬ fears → blessed ∧ ¬ serves := by
  grind

/-! Psa.3.1 Psa.3.2 Psa.3.3 Psa.3.4 Psa.3.5 | david absalom | Which assertion is challenged by the prayer heard during flight?
David flees his son Absalom. Many deny that help is available to the fugitive, yet the speaker reports an answer from the holy hill. Counting the denials cannot establish the absence of an answer. -/
theorem flight (flees : Talmud.Person → Talmud.Person → Prop)
    (denied heard : Talmud.Person → Prop)
    (escape : flees Catalog.david Catalog.absalom)
    (crowd : denied Catalog.david)
    (answer : heard Catalog.david) :
    ∃ p, flees p Catalog.absalom ∧ denied p ∧ heard p ∧ ¬ (∀ q, denied q → ¬ heard q) := by
  exact ⟨_,escape,crowd,answer,fun h => h _ crowd answer⟩

/-! Psa.3.5 Psa.3.6 Psa.3.7 Psa.3.8 Psa.3.9 |  | What is already true when the surrounded sleeper calls for rescue?
Between a cry heard and the next appeal come sleep and waking under protection. The speaker still sees a multitude. The testimony to an earlier answer precedes the appeal made in continuing danger. -/
theorem waking (cry answer sleep wake appeal : Nat)
    (hearing : cry ≤ answer)
    (rest : answer < sleep ∧ sleep < wake)
    (again : wake ≤ appeal) : cry < wake ∧ answer < appeal := by
  omega

/-! Psa.4.1 Psa.4.2 Psa.4.3 Psa.4.4 Psa.4.5 | david | What would the command concerning anger lose if anger entailed sin?
In the psalm for David a past answer grounds confidence about the next cry. The hearers are told to examine their hearts on their beds. Treating anger as sufficient for sin would make the paired directions to be angry and refrain from sinning impossible to follow together. -/
theorem bed (canObey : Talmud.Person → Prop)
    (angry sins : Prop)
    (directions : canObey Catalog.david → angry ∧ ¬ sins) :
    canObey Catalog.david → ¬ (angry → sins) := by
  grind

/-! Psa.4.6 Psa.4.7 Psa.4.8 Psa.4.9 Psa.4.10 |  | Does the reason given for peaceful sleep require a larger harvest?
Many ask to see good things. Gladness and the plenty of corn, wine and oil appear before the closing lines. The speaker attributes rest to hope. A path from the Lord’s care through hope to rest can be followed even with the amount of produce unspecified. -/
theorem rest (care hope rests : Nat → Prop)
    (gift : ∀ n, care n → hope n)
    (peace : ∀ n, hope n → rests n) : ∀ harvest, care harvest → rests harvest := by
  exact fun n h => peace n (gift n h)

/-! Psa.5.1 Psa.5.2 Psa.5.3 Psa.5.4 Psa.5.5 | david | How closely are voice and watch placed in the morning prayer?
The psalm for David asks to be understood and heard. Both the voice and the standing watch are assigned to the morning. A common interval does not determine which began first. -/
theorem morning (voice watch : Talmud.Person → Nat)
    (start finish : Nat)
    (prayer : start ≤ voice Catalog.david ∧ voice Catalog.david < finish)
    (stand : start ≤ watch Catalog.david ∧ watch Catalog.david < finish) :
    start ≤ min (voice Catalog.david) (watch Catalog.david) ∧ max (voice Catalog.david) (watch Catalog.david) < finish := by
  omega

/-! Psa.5.5 Psa.5.6 Psa.5.7 Psa.5.8 Psa.5.9 |  | Why does the approach to the house mention mercy?
The unjust cannot abide before God. Liars and violent deceivers face judgment. The worshipper approaches through mercy and still requests guidance in justice. Desiring guidance is compatible with having already been admitted. -/
theorem entrance (abides unjust admitted asks : Prop)
    (exclusion : unjust → ¬ abides)
    (prayer : admitted ∧ asks)
    (house : admitted → abides) : ¬ unjust ∧ ¬ (admitted → ¬ asks) := by
  grind

/-! Psa.5.9 Psa.5.10 Psa.5.11 Psa.5.12 Psa.5.13 |  | Which opposite outcomes are requested for schemers and those who hope?
Deceitful speech motivates a plea for the speakers to fall by their own devices. Those who hope are asked to rejoice under protection. If one outcome excludes protection and the other entails it, they cannot be granted in the same respect to the same party. -/
theorem tongue (castOut sheltered glad : Prop)
    (devices : castOut → ¬ sheltered)
    (shield : glad → sheltered) : ¬ (castOut ∧ glad) := by
  grind

/-! Psa.6.1 Psa.6.2 Psa.6.3 Psa.6.4 Psa.6.5 Psa.6.6 | david | Why is the plea to turn urgent in the prayer for the octave?
David’s psalm names weakness of bones and soul. It asks for rescue while remembrance and confession are possible. On the speaker’s stated premise about death, continued remembrance requires preservation of life. -/
theorem life (dies remembers : Talmud.Person → Prop)
    (silence : ∀ p, dies p → ¬ remembers p) :
    remembers Catalog.david → ¬ dies Catalog.david := by
  grind

/-! Psa.6.7 Psa.6.8 Psa.6.9 Psa.6.10 Psa.6.11 |  | What changes between the soaked couch and the dismissal of evildoers?
Nightly tears and a failing eye precede the report that prayer has been received. The enemies’ retreat is still requested. One can mark the answer as received while leaving the retreat pending. -/
theorem weeping (tears heard retreat now : Nat)
    (voice : tears < heard)
    (received : heard ≤ now)
    (pending : now < retreat) : tears < now ∧ heard < retreat := by
  omega

/-! Psa.7.1 Psa.7.2 Psa.7.3 Psa.7.4 Psa.7.5 Psa.7.6 | david cush-h3568b benjamin | Does the appeal about Chusi amount to a confession of retaliation?
The title names David and Chusi, with the Benjamin heading behind Jemini. After asking for rescue the speaker consents to pursuit if guilty. The consent can stand while guilt and capture are both denied. -/
theorem conditionalOath (answers : Talmud.Person → Talmud.Person → Prop)
    (ofHouse : Talmud.Person → Talmud.Person → Prop)
    (title : answers Catalog.david Catalog.«cush-h3568b» ∧ ofHouse Catalog.«cush-h3568b» Catalog.benjamin) :
    ∃ p q, answers p q ∧ ofHouse q Catalog.benjamin ∧ ∃ guilty captured : Prop, (guilty → captured) ∧ ¬ guilty ∧ ¬ captured := by
  exact ⟨_,_,title.1,title.2,False,False,id,id,id⟩

/-! Psa.7.7 Psa.7.8 Psa.7.9 Psa.7.10 Psa.7.11 Psa.7.12 |  | Does the speaker exempt himself from the assembly’s judgment?
The appeal to rise for the peoples leads to a request to judge the speaker by his own justice. Hearts are searched and the upright receive help. Inclusion under the general judge gives a verdict for the petitioner under the same criterion. -/
theorem court (among judged upright helped : Nat → Prop)
    (me : Nat)
    (crowd : among me)
    (court : ∀ p, among p → judged p)
    (aid : ∀ p, judged p → upright p → helped p) : judged me ∧ (upright me → helped me) := by
  exact ⟨court me crowd,aid me (court me crowd)⟩

/-! Psa.7.12 Psa.7.13 Psa.7.14 Psa.7.15 Psa.7.16 Psa.7.17 Psa.7.18 |  | Where does the image of a prepared weapon give way to reversal?
The sword is threatened unless there is conversion and the bow is ready. In the pit image the maker himself falls, so his own labour supplies the instance of harm returning on its author. The final praise appeals to justice. -/
theorem pit (digs falls : Nat → Nat → Prop)
    (builder pit : Nat)
    (device : digs builder pit)
    (returning : falls builder pit) : ¬ (∀ p d, digs p d → ¬ falls p d) := by
  grind

/-! Psa.8.1 Psa.8.2 Psa.8.3 Psa.8.4 Psa.8.5 | david | Which voices answer the question raised by the scale of the heavens?
David’s psalm places the praise of infants before the moon, stars and question about human beings. Even a single infant whose praise silences an adversary rules out a restriction of effective praise to adults. -/
theorem smallVoices (singsOf : Talmud.Person → Nat → Prop)
    (infant effective : Nat → Prop)
    (witness : ∃ v, singsOf Catalog.david v ∧ infant v ∧ effective v) :
    ¬ (∀ v, singsOf Catalog.david v → effective v → ¬ infant v) := by
  grind

/-! Psa.8.4 Psa.8.5 Psa.8.6 Psa.8.7 Psa.8.8 Psa.8.9 Psa.8.10 |  | Does human rule over the creatures imply the highest rank in the poem?
Human beings are below the angels and yet set above the works enumerated, including fish on the paths of the sea. Both comparisons can hold in one order. The chain gives a further comparison between the angels and the fish. -/
theorem seaPaths (fish human angels : Nat)
    (care : fish < human)
    (littleLess : human < angels) : fish < angels ∧ ¬ angels ≤ human := by
  omega

/-! Psa.9.1 Psa.9.2 Psa.9.3 Psa.9.4 Psa.9.5 Psa.9.6 Psa.9.7 | david | What gives the singer a cause for whole-hearted praise?
The psalm for David promises to recount wonders. Enemies turn back, names are erased and weapons fail. The enthroned judge has maintained the speaker’s cause. Loss of the adversary’s power and vindication of the petitioner are recorded separately. -/
theorem cause (vindicated praises : Talmud.Person → Prop)
    (retreat broken : Prop)
    (caseWon : vindicated Catalog.david)
    (defeat : retreat ∧ broken)
    (vow : ∀ p, vindicated p → retreat → praises p) :
    ∃ p, vindicated p ∧ praises p ∧ broken := by
  exact ⟨_,caseWon,vow _ caseWon defeat.1,defeat.2⟩

/-! Psa.9.7 Psa.9.8 Psa.9.9 Psa.9.10 Psa.9.11 Psa.9.12 Psa.9.13 | jerusalem | Whose memory endures when cities and swords disappear?
The throne remains, the judge is a refuge and the Lord in Sion remembers the cry of the poor. The passing of the enemies’ memory therefore cannot be generalized into an erasure of every memory. -/
theorem memory (hearsAt : Catalog.Entry → Nat → Prop)
    (poor foe : Nat)
    (remembered : Nat → Prop)
    (cry : hearsAt Catalog.jerusalem poor)
    (regard : ∀ p, hearsAt Catalog.jerusalem p → remembered p)
    (gone : ¬ remembered foe) : poor ≠ foe ∧ ∃ p, remembered p := by
  exact ⟨fun h => gone (h ▸ regard poor cry),_,regard poor cry⟩

/-! Psa.9.13 Psa.9.14 Psa.9.15 Psa.9.16 Psa.9.17 | jerusalem | What change of position makes the proposed public thanksgiving possible?
The humiliated speaker asks to be raised from death’s gates to declare praise in the gates of Sion. The nations meanwhile are caught in their own works. Release opens the way to proclamation at a different gate. -/
theorem gates (raised detained caught : Prop)
    (praiseAt : Catalog.Entry → Prop)
    (release : raised → ¬ detained)
    (vow : raised → praiseAt Catalog.jerusalem)
    (net : caught) : raised → praiseAt Catalog.jerusalem ∧ ¬ detained ∧ caught := by
  grind

/-! Psa.9.18 Psa.9.19 Psa.9.20 Psa.9.21 Psa.9.22 Psa.9.23 |  | Does the second lament cancel the earlier assurance about the poor?
After the appeal for a lawgiver and judgment comes a question about apparent distance in trouble. The poor are promised that abandonment will not last forever. Delay at the present moment and later relief can coexist. -/
theorem delay : ∃ relief : Nat → Prop, ¬ relief 0 ∧ ∀ t, ∃ u, t < u ∧ relief u := by
  exact ⟨fun n => 0 < n, by decide, fun t => ⟨t+1,Nat.lt_succ_self t,Nat.zero_lt_succ t⟩⟩

/-! Psa.9.23 Psa.9.24 Psa.9.25 Psa.9.26 Psa.9.27 Psa.9.28 |  | How strong is the claim of security made by the praised oppressor?
The unjust receives praise, loses sight of judgment and says no generation will bring him harm. His bitter speech is a reported boast. One adverse generation suffices to refute its content, irrespective of the praise. -/
theorem boast (secure : Nat → Prop)
    (praised boasts : Prop)
    (approval : praised)
    (claim : boasts)
    (reverse : ∃ g, ¬ secure g) : praised ∧ boasts ∧ ¬ (∀ g, secure g) := by
  grind

/-! Psa.9.28 Psa.9.29 Psa.9.30 Psa.9.31 Psa.9.32 Psa.9.33 Psa.9.34 Psa.9.35 |  | Who sees what the hunter believes unseen?
The ambush is private, the intended victim poor. The hunter’s thought that God has turned away is answered by the speaker’s insistence that labour and sorrow are seen. Concealment from the victim does not settle the second question. -/
theorem hidden (hiddenFromVictim thinksUnseen seen : Prop)
    (screen : hiddenFromVictim)
    (thought : thinksUnseen)
    (reply : seen) : hiddenFromVictim ∧ ¬ (thinksUnseen → ¬ seen) := by
  grind

/-! Psa.9.35 Psa.9.36 Psa.9.37 Psa.9.38 Psa.9.39 |  | How does the closing judgment limit the aggressor’s presumption?
The helpless entrust their case to God. Breaking the aggressor’s power and hearing the desire of the poor lead to judgment for the fatherless and humble, with the stated purpose of ending human self-exaltation. -/
theorem fatherless (heard judged powerRemoved presumes : Prop)
    (ear : heard)
    (trial : heard → judged)
    (purpose : judged → powerRemoved → ¬ presumes) : presumes → judged ∧ ¬ powerRemoved := by
  grind

/-! Psa.10.1 Psa.10.2 Psa.10.3 Psa.10.4 Psa.10.5 Psa.10.6 | david | Does the darkness chosen by the archers hide them from examination?
In David’s psalm the suggestion to flee like a sparrow follows a profession of trust. Archers choose darkness to shoot at the upright. The heavenly examiner tries both the righteous and the wicked, so the threat and its target remain within view. -/
theorem arrows (wicked just examined : Talmud.Person → Prop)
    (archer : Talmud.Person)
    (threat : wicked archer)
    (target : just Catalog.david)
    (trial : ∀ p, just p ∨ wicked p → examined p) :
    examined archer ∧ examined Catalog.david := by
  exact ⟨trial _ (.inr threat),trial _ (.inl target)⟩

/-! Psa.10.5 Psa.10.6 Psa.10.7 Psa.10.8 |  | Does examination of both groups imply an identical portion for both?
The testing of the just and wicked is common. The cup of snares and storm is assigned to sinners, while the closing line speaks of love for justice. A shared examination permits distinct outcomes. -/
theorem portion : ∃ tried drinks : Bool → Prop, (∀ p, tried p) ∧ drinks true ∧ ¬ drinks false := by
  exact ⟨fun _ => True,fun p => p = true,fun _ => trivial,rfl,by decide⟩

/-! Psa.11.1 Psa.11.2 Psa.11.3 Psa.11.4 Psa.11.5 Psa.11.6 | david | What answer follows the boast of the double tongue?
The appeal in David’s psalm concerns neighbours deceived by one another. The proud claim their lips as their own. The answer to the groans of the poor gives a reason to intervene independent of the speakers’ consent. -/
theorem ownership (prayer : Talmud.Person → Prop)
    (consent groans rises : Prop)
    (appeal : prayer Catalog.david)
    (misery : groans)
    (reply : groans → rises) : prayer Catalog.david ∧ (¬ consent → ¬ (rises → consent)) := by
  grind

/-! Psa.11.6 Psa.11.7 Psa.11.8 Psa.11.9 |  | What does the sevenfold refining qualify?
The figure of silver tried seven times describes the words promising protection. Wicked people are still walking about. Their presence rules out reading the promise as requiring their immediate disappearance. -/
theorem silver (refinings : Nat)
    (preserved surrounding : Prop)
    (silver : refinings = 7)
    (promise : preserved)
    (around : surrounding) : refinings > 1 ∧ ¬ (preserved → ¬ surrounding) := by
  grind

/-! Psa.12.1 Psa.12.2 Psa.12.3 Psa.12.4 Psa.12.5 Psa.12.6 | david | Who would rejoice under each of the two prospects?
David asks how long the enemy will be exalted and prays for light against the sleep of death. His tormentors anticipate joy at his fall. His own heart looks to salvation. Each conditional names its own occasion. -/
theorem twoJoys (falls saved : Prop)
    (glad : Talmud.Person → Prop)
    (enemy : Talmud.Person)
    (threat : falls → glad enemy)
    (trust : saved → glad Catalog.david) :
    ¬ glad enemy ∧ ¬ glad Catalog.david → ¬ (falls ∨ saved) := by
  grind

/-! Psa.13.1 Psa.13.2 Psa.13.3 Psa.13.4 | david | How does the survey answer the search for even one person doing good?
The psalm for David reports a denial in the heart. The search from heaven finds universal straying, illustrated in throat, tongue, feet and violence against the people. The negative answer excludes even one exception within the surveyed group. -/
theorem survey (surveyed good turnsAside : Talmud.Person → Prop)
    (scope : surveyed Catalog.david)
    (finding : ∀ x, surveyed x → turnsAside x)
    (failure : ∀ x, turnsAside x → ¬ good x) :
    turnsAside Catalog.david ∧ ¬ ∃ p, surveyed p ∧ good p := by
  grind

/-! Psa.13.4 Psa.13.5 Psa.13.6 Psa.13.7 | jerusalem israel | How many communities must be restored for Jacob and Israel to rejoice?
The poor man’s counsel is mocked but his hope remains. The closing appeal names Sion and asks for the release of Israel. The two names in the parallel rejoicing lines point to one ancestral house, so one restoration meets both lines. -/
theorem captivity (release : Catalog.Entry → Talmud.Person → Prop)
    (joy glad : Talmud.Person → Prop)
    (first : ∀ p, release Catalog.jerusalem p → joy p)
    (second : ∀ p, release Catalog.jerusalem p → glad p) :
    release Catalog.jerusalem Catalog.israel → ∃ p, joy p ∧ glad p := by
  exact fun h => ⟨_,first _ h,second _ h⟩

/-! Psa.14.1 Psa.14.2 Psa.14.3 Psa.14.4 Psa.14.5 | david | Can honest speech alone settle David’s question about the holy hill?
The answer ranges from truthfulness to the treatment of a neighbour, the keeping of an oath and refusal of a bribe against the innocent. Taking such a bribe defeats the full description even if speech is truthful. -/
theorem hill (qualifies honest takesBribe : Talmud.Person → Prop)
    (conditions : ∀ p, qualifies p → honest p ∧ ¬ takesBribe p) :
    honest Catalog.david ∧ takesBribe Catalog.david → ¬ qualifies Catalog.david := by
  grind

/-! Psa.15.1 Psa.15.2 Psa.15.3 Psa.15.4 Psa.15.5 Psa.15.6 | david | In which direction does the gift of the inheritance run?
David asks to be preserved and says God has no need of his goods. The lines of his own portion fall in good places. A rule making the recipient’s gift depend on the giver’s need fails in this case. -/
theorem inheritanceLines (giverNeeds receives : Talmud.Person → Prop)
    (goods : ¬ giverNeeds Catalog.david)
    (portion : receives Catalog.david) : ¬ (∀ p, receives p → giverNeeds p) := by
  grind

/-! Psa.15.7 Psa.15.8 Psa.15.9 Psa.15.10 Psa.15.11 |  | What carries the joy of the heart to the hope of bodily rest?
Counsel continues at night. With the Lord at his right hand the speaker is steady, and both tongue and heart rejoice. Rest is grounded in the promise against abandonment and corruption. The closing image places pleasure at the Lord’s own right hand. -/
theorem rightHand (near steady glad abandoned decays rests : Prop)
    (help : near → steady)
    (joy : steady → glad)
    (hope : ¬ abandoned ∧ ¬ decays → rests)
    (promise : ¬ abandoned ∧ ¬ decays) : near → glad ∧ rests := by
  grind

/-! Psa.16.1 Psa.16.2 Psa.16.3 Psa.16.4 Psa.16.5 | david | Does passing the night’s examination end the request for help?
David asks for an equitable judgment and reports that the test by fire found no iniquity. After describing the hard ways kept, he still asks for his footsteps to be made firm. A successful past test can be followed by a request about future steps. -/
theorem steps (tested faultFound asks : Talmud.Person → Prop)
    (night : tested Catalog.david ∧ ¬ faultFound Catalog.david)
    (path : asks Catalog.david) : ∃ p, tested p ∧ ¬ faultFound p ∧ asks p := by
  exact ⟨_,night.1,night.2,path⟩

/-! Psa.16.6 Psa.16.7 Psa.16.8 Psa.16.9 Psa.16.10 Psa.16.11 Psa.16.12 |  | Why does the request for shelter extend to the hidden lion?
The prayer appeals to a rescuer of those who trust. The plea to be guarded like the eye and covered by wings is directed against a surrounding company, including an attacker in hiding. Universal protection from those attackers includes the concealed one. -/
theorem shelter (enemy hidden guardedFrom : Nat → Prop)
    (ambush : ∃ p, enemy p ∧ hidden p)
    (wings : ∀ p, enemy p → guardedFrom p) : ∃ p, hidden p ∧ guardedFrom p := by
  grind

/-! Psa.16.13 Psa.16.14 Psa.16.15 |  | Are both kinds of satisfaction measured at the same moment?
Enemies already have full bellies and leave goods to children. The speaker looks ahead to satisfaction when glory appears. If that appearance is still future, present plenty precedes the satisfaction sought in the last line. -/
theorem satisfaction (plenty now glory content : Nat)
    (goods : plenty ≤ now)
    (wait : now < glory)
    (vision : content = glory) : plenty < content := by
  omega

/-! Psa.17.1 Psa.17.2 Psa.17.3 Psa.17.4 Psa.17.5 Psa.17.6 Psa.17.7 | david saul | Which particular rescue belongs to the wider claim at the start of the song?
The title names Saul within the enemies from whom David was delivered. The singer calls on his refuge amid torrents and snares, and reports that the cry reached the temple. Instantiating the general rescue with Saul identifies the petitioner and his named adversary. -/
theorem heard (enemy freedFrom : Talmud.Person → Talmud.Person → Prop)
    (heard : Talmud.Person → Prop)
    (named : enemy Catalog.david Catalog.saul)
    (allFoes : ∀ p, enemy Catalog.david p → freedFrom Catalog.david p)
    (temple : heard Catalog.david) : ∃ p, heard p ∧ freedFrom p Catalog.saul := by
  exact ⟨_,temple,allFoes _ named⟩

/-! Psa.17.7 Psa.17.8 Psa.17.9 Psa.17.10 Psa.17.11 Psa.17.12 Psa.17.13 Psa.17.14 Psa.17.15 Psa.17.16 |  | What comes between a cry in the temple and the uncovered fountains?
The response passes from shaking ground and smoke through descent, dark waters, brightness, thunder and lightning to the exposed foundations. Keeping the order of these images places the uncovering after the dark covering. -/
theorem uncovered (cry quake cloud thunder springs : Nat)
    (answer : cry < quake)
    (descent : quake ≤ cloud)
    (voice : cloud < thunder)
    (rebuke : thunder ≤ springs) : cry < cloud ∧ cloud < springs := by
  omega

/-! Psa.17.16 Psa.17.17 Psa.17.18 Psa.17.19 Psa.17.20 |  | Why does the rescue from many waters require no superiority over the pursuers?
The speaker is drawn out from above. His enemies are expressly too strong for him, yet he is brought to a large place. Success in this rescue cannot be used to infer a greater personal strength. -/
theorem drawnOut (own theirs : Nat)
    (rescued : Prop)
    (danger : own < theirs)
    (help : rescued) : ¬ (rescued → own ≥ theirs) := by
  grind

/-! Psa.17.21 Psa.17.22 Psa.17.23 Psa.17.24 Psa.17.25 Psa.17.26 Psa.17.27 Psa.17.28 |  | Can the promise of rescue for the humble be reversed into a rule for the proud?
Clean hands and remembered judgments frame the account of recompense. The next contrasts pair conduct with response and distinguish the saving of a humble people from the lowering of proud eyes. Under the latter rule anyone whose eyes are not brought down cannot be counted proud. -/
theorem recompense (humble proud saved lowered : Prop)
    (care : humble → saved)
    (rebuke : proud → lowered) : humble ∧ ¬ lowered → saved ∧ ¬ proud := by
  grind

/-! Psa.17.29 Psa.17.30 Psa.17.31 Psa.17.32 Psa.17.33 Psa.17.34 Psa.17.35 Psa.17.36 Psa.17.37 |  | Which two sorts of preparation underlie the pursuit?
After the lit lamp, wall and tested word come strength, the sure feet of a hart, hands taught for battle and the supporting shield. A pursuit requiring both steady footing and training cannot be justified from one of those gifts alone. -/
theorem equipment (steady trained ready : Prop)
    (equipment : ready ↔ steady ∧ trained) : (steady → ready) ↔ (steady → trained) := by
  grind

/-! Psa.17.7 Psa.17.38 Psa.17.39 Psa.17.40 Psa.17.41 Psa.17.42 Psa.17.43 |  | Do both cries in the battle receive the same response?
The singer’s earlier cry is heard. In the pursuit, the defeated enemies also cry, but find no rescuer. The two reports give a counterexample to the proposal that a cry alone guarantees a hearing. -/
theorem cries (calls heard : Nat → Prop)
    (singer enemy : Nat)
    (temple : calls singer ∧ heard singer)
    (defeat : calls enemy ∧ ¬ heard enemy) : singer ≠ enemy ∧ ¬ (∀ p, calls p → heard p) := by
  grind

/-! Psa.17.44 Psa.17.45 Psa.17.46 Psa.17.47 Psa.17.48 Psa.17.49 Psa.17.50 Psa.17.51 | david | How far does the final promise reach beyond the present king?
An unfamiliar people serves the speaker. He praises his deliverer among the nations. The closing mercy includes David and extends to his seed. Given the promised scope, descendants need no separate identification as members of the serving nation. -/
theorem seed (seed : Talmud.Person → Talmud.Person → Prop)
    (mercy : Talmud.Person → Prop)
    (promise : ∀ p, p = Catalog.david ∨ seed p Catalog.david → mercy p) :
    mercy Catalog.david ∧ ∀ p, seed p Catalog.david → mercy p := by
  exact ⟨promise _ (.inl rfl),fun _ h => promise _ (.inr h)⟩

end Bible.PsalmsPaths
