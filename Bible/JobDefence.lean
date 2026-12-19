import Bible.Catalog

namespace Bible.JobDefence

/-! Job.29.1 Job.29.2 Job.29.3 Job.29.4 Job.29.5 Job.29.6 Job.30.15 | job | What change in fortune motivates the wish to return to earlier months?
Job remembers light in darkness, servants nearby and oil flowing like a river from the rock. He later says prosperity vanished like a cloud. If the first description means prosperity and the second its loss, the two descriptions cannot belong to the same month. -/
theorem earlierMonths (prosperous : Talmud.Person → Nat → Prop)
    (former current : Nat)
    (past : prosperous Catalog.job former)
    (now : ¬ prosperous Catalog.job current) :
    former ≠ current ∧ ¬ (∀ m, prosperous Catalog.job m) := by
  exact ⟨fun e => now (e ▸ past),fun h => now (h _)⟩

/-! Job.29.7 Job.29.8 Job.29.9 Job.29.10 Job.29.11 Job.29.12 Job.29.13 Job.29.21 Job.29.22 Job.29.23 Job.29.24 Job.29.25 |  | Why do the young and the rulers fall silent when Job appears?
Their positions differ, but both make room for Job. He links their respect to hearing the poor, comforting a widow and saving a person ready to perish. The comparison with waiting for rain connects silence with attention. If a listener waits for his sentence, silence need not imply indifference. -/
theorem listeningAtTheGate (quiet attentive indifferent : Nat → Prop)
    (audience : ∃ p, quiet p ∧ attentive p)
    (contrast : ∀ p, attentive p → ¬ indifferent p) : ¬ ∀ p, quiet p → indifferent p := by
  obtain ⟨p,q,a⟩ := audience
  exact fun h => contrast p a (h _ q)

/-! Job.29.12 Job.29.13 Job.29.14 Job.29.15 Job.29.16 Job.29.17 Job.22.6 Job.22.7 Job.22.8 Job.22.9 |  | Why does the account of the gate bear directly on the charges in chapter 22?
Eliphaz accuses Job of neglecting vulnerable people. Job describes investigating unknown causes, aiding those without help and recovering prey. A single instance of help defeats an assertion of universal neglect. It leaves open accusations about a different case. -/
theorem conflictingEvidence (needy helped : Nat → Prop)
    (exampleCase : ∃ x, needy x ∧ helped x) : ¬ ∀ x, needy x → ¬ helped x := by
  obtain ⟨x,n,h⟩ := exampleCase
  exact fun all => all x n h

/-! Job.29.18 Job.29.19 Job.29.20 Job.30.1 Job.30.15 |  | Does the rooted palm describe a permanent condition or a former expectation?
Job recalls saying he would grow old in safety, renewed like a tree by water. The report of present scorn and vanished prosperity follows. A former expectation about a later time can be recorded without accepting that it came true. -/
theorem roots (expected : Nat → Nat → Prop)
    (secure : Nat → Prop)
    (thenTime now : Nat)
    (prediction : expected thenTime now)
    (loss : ¬ secure now) : ¬ ∀ t u, expected t u → secure u := by
  exact fun h => loss (h _ _ prediction)

/-! Job.30.1 Job.30.2 Job.30.3 Job.30.4 Job.30.5 Job.30.6 Job.30.7 Job.30.8 Job.30.9 Job.30.10 Job.29.8 |  | How does the comparison with the younger generation reverse the scene at the gate?
Before, the young withdrew respectfully. Now younger people whose families Job describes as destitute turn him into a byword. Taking the groups as comparable, the two times show that youth alone cannot determine the response. The comparison does not require the same individuals at both times. -/
theorem reversedHonour (young mocks : Nat → Prop)
    (former : ∃ a, young a ∧ ¬ mocks a)
    (current : ∃ b, young b ∧ mocks b) : ¬ ∀ a b, young a → young b → (mocks a ↔ mocks b) := by
  obtain ⟨a,y,n⟩ := former
  obtain ⟨b,z,m⟩ := current
  exact fun h => n ((h a b y z).mpr m)

/-! Job.30.11 Job.30.12 Job.30.13 Job.30.14 Job.30.15 |  | Why does the image of waves lead into a broken wall and an open gate?
The speaker’s feet and paths fail before the attackers rush through a breach. If a safe exit needs an intact road or a defender, the report that roads are destroyed and help is absent excludes both routes to safety in the image. -/
theorem brokenGate (path helper exitSafe : Prop)
    (need : exitSafe → path ∨ helper)
    (breach : ¬ path ∧ ¬ helper) : ¬ exitSafe := by
  grind

/-! Job.30.16 Job.30.17 Job.30.18 Job.30.19 Job.30.20 Job.30.21 Job.30.22 Job.30.23 |  | What respite remains if both daylight and night are occupied by affliction?
Job’s days are taken by suffering and his bones ache at night. He cries without an answer and looks towards the house appointed to all. In a model with day and night exhausting the period, neither provides the missing interval of relief. -/
theorem nightAndDay (pain respite : Bool → Prop)
    (day : pain true)
    (night : pain false)
    (incompatible : ∀ t, pain t → ¬ respite t) : ¬ ∃ t, respite t := by
  rintro ⟨t,h⟩
  cases t
  · exact incompatible _ night h
  · exact incompatible _ day h

/-! Job.30.23 Job.30.24 Job.30.25 Job.30.26 |  | What inference is challenged by the appeal to Job’s former compassion?
He remembers weeping with the afflicted and waiting for good in return. Darkness came instead of the expected light. This account defeats an unconditional inference from giving comfort to immediate receipt of comfort. -/
theorem expectationOfMercy (wept expected received : Nat → Prop)
    (testimony : ∃ p, wept p ∧ expected p ∧ ¬ received p) :
    ¬ ∀ p, wept p → expected p → received p := by
  obtain ⟨p,w,e,n⟩ := testimony
  exact fun h => n (h p w e)

/-! Job.30.27 Job.30.28 Job.30.29 Job.30.30 Job.30.31 |  | What becomes of Job’s instruments when he rises to cry in public?
The body is exhausted, the cry is compared with animal company, and the harp and organ are now associated with mourning. If both sounds convey lament, an instrument alone cannot guarantee a joyful occasion. -/
theorem musicOfMourning (sounds mourns : String → Prop)
    (harp : sounds "harp" ∧ mourns "harp")
    (organ : sounds "organ" ∧ mourns "organ") :
    ¬ (∀ x, sounds x → ¬ mourns x) ∧ ∃ x y, x ≠ y ∧ mourns x ∧ mourns y := by
  exact ⟨fun h => h _ harp.1 harp.2,"harp","organ",by decide,harp.2,organ.2⟩

/-! Job.31.1 Job.31.2 Job.31.3 Job.31.4 Job.31.5 Job.31.6 Job.31.7 Job.31.8 |  | Why does the proposed weighing include feet, eyes, heart and hands?
The covenant with the eyes is followed by a demand for a just balance. The oath joins departure from the way, a heart following the eyes and a stain on the hands with loss of the crop. Refusing that consequence under the stated condition rules out the conjunction, while leaving individual issues to be examined. -/
theorem scrutiny (wanders follows stained loses : Prop)
    (condition : wanders → follows → stained → loses) :
    ¬ loses → ¬ wanders ∨ ¬ follows ∨ ¬ stained := by
  grind

/-! Job.31.9 Job.31.10 Job.31.11 Job.31.12 |  | Is an oath naming an offence evidence that the offence took place?
The clauses about desire, waiting at a door and destructive consequences are conditional. A person who did neither can utter the conditional truly. The proposed sanction does not establish an admission of guilt. -/
theorem oathOrReport : ∃ enticed waited loss : Prop, (enticed → waited → loss) ∧ ¬ enticed ∧ ¬ waited ∧ ¬ loss := by
  exact ⟨False,False,False,fun h => h.elim,id,id,id⟩

/-! Job.31.13 Job.31.14 Job.31.15 |  | Why must a servant have standing to bring a claim?
Job connects his own accountability at judgment with one maker forming both parties in the womb. If those with the same maker have standing against one another, the servant’s standing follows in the direction needed for a complaint against the master. -/
theorem sharedMaker (maker : Nat → Nat)
    (standing : Nat → Nat → Prop)
    (master servant : Nat)
    (same : maker master = maker servant)
    (rule : ∀ a b, maker a = maker b → standing a b) :
    standing servant master ∧ standing master servant := by
  exact ⟨rule _ _ same.symm,rule _ _ same⟩

/-! Job.31.16 Job.31.17 Job.31.18 Job.31.19 Job.31.20 Job.31.21 Job.31.22 Job.31.23 |  | How does the threatened loss of an arm answer the danger of advantage at the gate?
Job recalls sharing bread and wool and invokes a penalty for raising a hand against the fatherless when he could prevail in court. Under the oath, avoiding the penalty while holding that advantage requires restraint precisely where the power exists. -/
theorem raisedHand (advantage raised penalty : Prop)
    (arm : advantage → raised → penalty) : advantage ∧ ¬ penalty → ¬ raised := by
  grind

/-! Job.31.24 Job.31.25 Job.31.26 Job.31.27 Job.31.28 |  | Why is seeing the sun or moon insufficient to establish the denial under discussion?
The passage distinguishes reliance on wealth and a response of the heart expressed in a hand gesture towards the lights. A model can satisfy the warning about the combined act while containing a viewer who performs no gesture. -/
theorem secretGesture :
    ∃ looks rejoices kisses denies : Prop, (looks → rejoices → kisses → denies) ∧ looks ∧ ¬ kisses ∧ ¬ denies := by
  exact ⟨True,False,False,False,fun _ h => h.elim,trivial,id,id⟩

/-! Job.31.29 Job.31.30 Job.31.31 Job.31.32 |  | What two different obligations appear in the account of hospitality?
The speaker denies cursing an enemy and says the traveller did not spend the night outside. Someone who belongs to both classes retains both protections. The combined result does not require either class to contain the other. -/
theorem enemyAndGuest (enemy traveller cursed admitted : Nat → Prop)
    (mouth : ∀ x, enemy x → ¬ cursed x)
    (door : ∀ x, traveller x → admitted x) :
    ∀ x, enemy x ∧ traveller x → ¬ cursed x ∧ admitted x := by
  exact fun x h => ⟨mouth x h.1,door x h.2⟩

/-! Job.31.33 Job.31.34 Job.31.35 Job.31.36 Job.31.37 Gen.3.8 Gen.3.9 Gen.3.10 | adam job | What survives the two readings of the comparison about hiding sin?
Douay gives a general comparison with a man. The directory also records a possible allusion to Adam, who hides in Genesis. If Job denies concealment while Adam hides, the two cannot be interchanged in this account. The conditional preserves the broader reading too. -/
theorem nameOrComparison (hides : Talmud.Person → Prop)
    (eden : hides Catalog.adam)
    (defence : ¬ hides Catalog.job) : ∃ x, hides x ∧ x ≠ Catalog.job := by
  exact ⟨_,eden,fun e => defence (e ▸ eden)⟩

/-! Job.31.35 Job.31.36 Job.31.37 Job.31.38 Job.31.39 Job.31.40 | job | How does the invitation to write a charge fit the final oath about the land?
Job offers to carry the written case publicly. He finishes by naming the land and labourers as potential witnesses and calling down thistles in place of wheat for unpaid use. The ending formula in the Hebrew and Latin identifies Job as the speaker. The sanction remains conditional. -/
theorem writtenCharge (asksRecord takesUnpaid afflicts thistles : Talmud.Person → Prop)
    (petition : asksRecord Catalog.job)
    (oath : takesUnpaid Catalog.job → afflicts Catalog.job → thistles Catalog.job) :
    ∃ p, asksRecord p ∧ (¬ thistles p → ¬ (takesUnpaid p ∧ afflicts p)) := by
  exact ⟨_,petition,fun n h => n (oath h.1 h.2)⟩

/-! Job.32.1 Job.32.2 Job.32.3 Job.32.4 Job.32.5 Job.32.6 | elihu barachel ram-h7410i buzites job | Who begins speaking once the three stop, and why is he angry at both sides?
Eliu, son of Barachel, is introduced as a Buzite of Ram’s kindred. His complaint against Job concerns self-justification, while the three friends are blamed for condemning without an answer. One speaker can object to both positions for different reasons. -/
theorem doubleAnger (son kin angryAt : Talmud.Person → Talmud.Person → Prop)
    (belongs : Talmud.Person → Catalog.Entry → Prop)
    (angryAtFriends : Talmud.Person → Prop)
    (family : son Catalog.elihu Catalog.barachel ∧ kin Catalog.elihu Catalog.«ram-h7410i»)
    (origin : belongs Catalog.elihu Catalog.buzites)
    (twoSides : angryAt Catalog.elihu Catalog.job ∧ angryAtFriends Catalog.elihu) :
    ∃ p, son p Catalog.barachel ∧ kin p Catalog.«ram-h7410i» ∧ belongs p Catalog.buzites ∧ angryAt p Catalog.job ∧ angryAtFriends p ∧ p ≠ Catalog.job := by
  exact ⟨_,family.1,family.2,origin,twoSides.1,twoSides.2,by decide⟩

/-! Job.32.4 Job.32.5 Job.32.6 Job.32.7 Job.32.8 Job.32.9 Job.32.10 Job.32.11 Job.32.12 | bildad eliphaz-h0464h zophar job | Why does the younger speaker abandon his initial deference to age?
Eliu waited because the others were older. He distinguishes the source of understanding from the number of years lived and reports that none answered Job. One elder among these unsuccessful respondents defeats the rule that every elder can answer Job. -/
theorem ageAndAnswers (elder : Talmud.Person → Prop)
    (answers : Talmud.Person → Talmud.Person → Prop)
    (age : elder Catalog.bildad)
    (failed : ∀ p ∈ [Catalog.«eliphaz-h0464h»,Catalog.bildad,Catalog.zophar], ¬ answers p Catalog.job) :
    ¬ ∀ p, elder p → answers p Catalog.job := by
  exact fun h => failed Catalog.bildad (by simp) (h _ age)

/-! Job.32.11 Job.32.12 Job.32.13 Job.32.14 Job.32.15 Job.32.16 Job.32.17 |  | Why does Eliu’s decision to speak leave room for a different answer?
He denies that Job directed the earlier words to him and refuses to repeat the friends’ words. Their silence after his wait supplies the occasion. Being a later respondent is compatible with having no earlier turn as the person addressed. -/
theorem differentAnswer (addressed speaks repeats : Nat → Prop)
    (newVoice : ∃ x, ¬ addressed x ∧ speaks x ∧ ¬ repeats x) :
    ¬ ∀ x, speaks x → addressed x ∨ repeats x := by
  obtain ⟨x,a,s,n⟩ := newVoice
  exact fun h => (h x s).elim a n

/-! Job.32.17 Job.32.18 Job.32.19 Job.32.20 Job.32.21 Job.32.22 |  | What does the image of new wine needing a vent explain?
The speaker describes a gathering pressure that makes silence impossible, while insisting that he will show no partiality. If either speaking or bursting is necessary and bursting is avoided, speech follows without suspending the commitment to impartiality. -/
theorem newWine (speaks bursts favours : Prop)
    (vessel : ¬ speaks → bursts)
    (relief : ¬ bursts)
    (pledge : speaks → ¬ favours) : speaks ∧ ¬ favours := by
  grind

/-! Job.33.1 Job.33.2 Job.33.3 Job.33.4 Job.33.5 Job.33.6 Job.33.7 Job.9.32 Job.9.33 Job.9.34 Job.9.35 | elihu job | Why does Eliu stress common clay when asking Job to answer?
Job earlier feared an unequal hearing. Eliu points out that both are made of clay and invites a face-to-face answer. On the assumption that common origin removes this particular reason for fear, Job can reply without treating the speaker as his maker. -/
theorem fellowCreature (material : Talmud.Person → Nat)
    (invites inspiresCreatorFear : Talmud.Person → Talmud.Person → Prop)
    (clay : material Catalog.elihu = material Catalog.job)
    (call : invites Catalog.elihu Catalog.job)
    (fellow : ∀ a b, material a = material b → ¬ inspiresCreatorFear a b) :
    ∃ p, invites p Catalog.job ∧ ¬ inspiresCreatorFear p Catalog.job := by
  exact ⟨_,call,fellow _ _ clay⟩

/-! Job.33.8 Job.33.9 Job.33.10 Job.33.11 Job.33.12 Job.33.13 Job.33.14 Job.13.24 Job.13.25 Job.13.26 Job.13.27 |  | Which part of the complaint can be traced to Job’s own speech?
Eliu reports a claim of purity, the treatment of Job as an enemy and the restraint of his feet. The earlier speech supplies the enemy and stocks images. Agreement on those two details does not by itself establish that Eliu has answered every question Job asked. -/
theorem quotedComplaint (reported earlier : String → Prop)
    (enemy : reported "enemy" ∧ earlier "enemy")
    (feet : reported "stocks" ∧ earlier "stocks") :
    ∃ x y, x ≠ y ∧ reported x ∧ earlier x ∧ reported y ∧ earlier y := by
  exact ⟨"enemy","stocks",by decide,enemy.1,enemy.2,feet.1,feet.2⟩

/-! Job.33.13 Job.33.14 Job.33.15 Job.33.16 Job.33.17 Job.33.18 Job.33.19 Job.33.20 Job.33.21 Job.33.22 |  | Does the absence of a verbal reply exclude instruction in Eliu’s account?
A dream can open the ear and turn a person from pride. Pain, loss of appetite and approaching danger form a second route to correction. A listener receiving neither warning has experienced neither route under these premises. -/
theorem twoModes (dream pain warned prideChecked : Prop)
    (vision : dream → warned ∧ prideChecked)
    (bed : pain → warned) : ¬ warned → ¬ (dream ∨ pain) := by
  grind

/-! Job.33.19 Job.33.20 Job.33.21 Job.33.22 Job.33.23 Job.33.24 Job.33.25 Job.33.26 Job.33.27 Job.33.28 |  | How can the person near destruction later speak of seeing light?
The description of failing strength is followed by an advocate, a declaration of mercy, recovery and confession. Treating the advocate’s intervention as successful joins the earlier danger to a later escape. The confession of receiving less than deserved remains consistent with escape. -/
theorem intercessor (near advocate mercy rescued prays sees : Prop)
    (plea : near → advocate → mercy)
    (answer : mercy → rescued)
    (renewal : rescued → prays ∧ sees) : near ∧ advocate → rescued ∧ prays ∧ sees := by
  grind

/-! Job.33.14 Job.33.29 Job.33.30 |  | Does acting three times require repeating the same utterance?
One verse speaks of a word that is not repeated. The conclusion counts three acts to draw someone back from destruction. Three distinct interventions can be counted without a single repeated item, as this illustrative list shows. -/
theorem threeInterventions : ∃ acts : List String, acts.length = 3 ∧ acts.Nodup ∧ "dream" ∈ acts ∧ "sorrow" ∈ acts := by
  exact ⟨["dream","sorrow","intercession"],by decide⟩

/-! Job.33.31 Job.33.32 Job.33.33 | job | How can Eliu both tell Job to be silent and invite him to answer?
The invitation applies when Job has something to say. The direction to listen in silence applies when he has no reply. These instructions cannot conflict in a case governed by those two conditions. -/
theorem permissionToReply (hasAnswer mayReply mustListen : Talmud.Person → Prop)
    (voice : mayReply Catalog.job ↔ hasAnswer Catalog.job)
    (silence : mustListen Catalog.job ↔ ¬ hasAnswer Catalog.job) :
    mayReply Catalog.job ↔ ¬ mustListen Catalog.job := by
  grind

/-! Job.34.1 Job.34.2 Job.34.3 Job.34.4 Job.34.5 Job.34.6 Job.12.11 | job elihu | Which test do both Eliu and Job invite the audience to use?
Job compares testing words by ear with tasting food. Eliu uses the same comparison as he quotes Job’s claim of justice. Agreement on a test and disagreement on a verdict can coexist even between two speakers using the same test. -/
theorem testingWords (usesTest endorses : Talmud.Person → Prop)
    (one : usesTest Catalog.job ∧ endorses Catalog.job)
    (two : usesTest Catalog.elihu ∧ ¬ endorses Catalog.elihu) :
    ¬ ∀ a b, usesTest a → usesTest b → (endorses a ↔ endorses b) := by
  exact fun h => two.2 ((h _ _ one.1 two.1).mp one.2)

/-! Job.34.5 Job.34.6 Job.34.7 Job.34.8 Job.34.9 Job.34.10 Job.34.11 Job.34.12 | job | Why does Eliu reject the account of a judgment overturned without cause?
He first reports Job’s position, likens scorn to drinking water and states his own premise that God never condemns without cause. If the reported judgment is both divine and causeless, the premise rules out treating it as a condemnation. The conditional does not decide whose report is correct. -/
theorem attributedClaim (condemns hasCause : Talmud.Person → Prop)
    (justice : ∀ p, condemns p → hasCause p)
    (report : ¬ hasCause Catalog.job) : ¬ condemns Catalog.job := by
  exact fun h => report (justice _ h)

/-! Job.34.13 Job.34.14 Job.34.15 Job.34.16 |  | What would follow if breath were withdrawn from every creature at once?
The speaker imagines universal withdrawal and the return of all flesh to dust. A single living person remaining after such an event would contradict the claim. The argument distinguishes withdrawing all breath from the death of one individual. -/
theorem allBreath (breath lives : Nat → Prop)
    (need : ∀ x, lives x → breath x)
    (survivor : ∃ x, lives x) : ¬ ∀ x, ¬ breath x := by
  obtain ⟨x,h⟩ := survivor
  exact fun rule => rule x (need x h)

/-! Job.34.17 Job.34.18 Job.34.19 Job.34.20 |  | Why is the tyrant denied precedence over the poor person?
Both are works of the same hands. Eliu treats common origin as grounds for withholding favour on account of rank. If common creation excludes such preference, the rule applies to the prince and also in the reverse comparison. -/
theorem noPreference (made : Nat → Nat)
    (preferredByBirth : Nat → Nat → Prop)
    (prince poor : Nat)
    (common : made prince = made poor)
    (rule : ∀ x y, made x = made y → ¬ preferredByBirth x y) :
    ¬ preferredByBirth prince poor ∧ ¬ preferredByBirth poor prince := by
  exact ⟨rule _ _ common,rule _ _ common.symm⟩

/-! Job.34.21 Job.34.22 Job.34.23 Job.34.24 Job.34.25 Job.34.26 Job.34.27 Job.34.28 |  | How can wrongdoing committed in darkness lead to public exposure?
Every step is said to be visible. No darkness hides a wrongdoer, and the account of striking offenders in public follows the cry of the needy. Under this sequence a dark setting cannot block the route from a heard complaint to exposure. -/
theorem nightAndExposure (dark wrong seen heard exposed : Prop)
    (watch : wrong → seen)
    (action : seen → heard → exposed) : dark ∧ wrong ∧ heard → seen ∧ exposed := by
  grind

/-! Job.34.29 Job.34.30 Job.34.31 Job.34.32 Job.34.33 Job.34.34 |  | What can Eliu’s listeners still do after his account of sovereign judgment?
He says no one can reverse a grant of peace and no one can see a face hidden from them. He nevertheless invites human correction of his own speech. Correcting a human speaker is compatible with the denial of power to reverse divine judgment. -/
theorem turnGranted :
    ∃ correctSpeaker reversePeace seeHidden : Prop, correctSpeaker ∧ ¬ reversePeace ∧ ¬ seeHidden := by
  exact ⟨True,False,False,trivial,id,id⟩

/-! Job.34.34 Job.34.35 Job.34.36 Job.34.37 | elihu job | How can a speaker call for further trial after stating his own adverse opinion?
Eliu criticises Job’s words and asks that Job be tried to the end. His criticism is therefore already expressed while further testing is still requested. An adverse opinion alone cannot be equated with the completion of the process. -/
theorem accusationAndTrial (criticises wantsMore : Talmud.Person → Talmud.Person → Prop)
    (opinion : criticises Catalog.elihu Catalog.job)
    (request : wantsMore Catalog.elihu Catalog.job) :
    ¬ ∀ p q, criticises p q → ¬ wantsMore p q := by
  exact fun h => h _ _ opinion request

/-! Job.35.1 Job.35.2 Job.35.3 Job.35.4 Job.35.5 Job.35.6 Job.35.7 Job.35.8 | elihu | How does Eliu change the question about what virtue profits?
He asks what a human act can give to God and then points to the neighbour helped or harmed. Even if no gain accrues to God, a gain to a neighbour suffices to disprove the claim that the act benefits no one. The proof attributes the distinction to Eliu. -/
theorem recipientOfBenefit (argues : Talmud.Person → Prop)
    (helps : Bool → Prop)
    (speaker : argues Catalog.elihu)
    (distinction : helps false ∧ ¬ helps true) :
    ∃ p, argues p ∧ ¬ (¬ helps true → ∀ x, ¬ helps x) := by
  exact ⟨_,speaker,fun h => h distinction.2 false distinction.1⟩

/-! Job.35.9 Job.35.10 Job.35.11 Job.35.12 Job.35.13 Job.35.14 Job.35.15 Job.35.16 | job | What does Eliu distinguish from a refusal to hear a cry?
The suffering cry out under violence. Eliu distinguishes pride, the examination of causes and a delay before judgment. He then criticises Job’s inference. On the stated reading, investigating a case while withholding immediate action gives a counterexample to equating delay with neglect. -/
theorem unansweredCry (considers actsNow criticised : Talmud.Person → Prop)
    (review : considers Catalog.job)
    (delay : ¬ actsNow Catalog.job)
    (closeOfSpeech : criticised Catalog.job) :
    criticised Catalog.job ∧ ¬ (∀ p, ¬ actsNow p → ¬ considers p) := by
  exact ⟨closeOfSpeech,fun h => h _ delay review⟩

/-! Job.36.1 Job.36.2 Job.36.3 Job.36.4 Job.36.5 Job.36.6 Job.36.7 | elihu | Whom does Eliu include in the proposed account of divine justice?
He claims to speak truthfully in defence of his maker. His account includes the mighty, a judgment for the poor and watchfulness over the just. If the poor have a hearing in that account, it cannot reserve every hearing for the mighty. -/
theorem greatAndPoor (says : Talmud.Person → Prop)
    (poor mighty heard : Nat → Prop)
    (voice : says Catalog.elihu)
    (caseOne : ∃ x, poor x ∧ ¬ mighty x)
    (rule : ∀ x, poor x → heard x) : ∃ p, says p ∧ ¬ (∀ x, heard x → mighty x) := by
  obtain ⟨x,w,n⟩ := caseOne
  exact ⟨_,voice,fun h => n (h _ (rule x w))⟩

/-! Job.36.8 Job.36.9 Job.36.10 Job.36.11 Job.36.12 Job.36.13 Job.36.14 Job.36.15 |  | Does hearing alone meet the positive condition of Eliu’s two outcomes?
Chains and affliction are said to open the ear. The prosperous branch requires hearing and observance. The sword is attached to failure to hear. A hearer who has yet to obey is left between the two stated conditions. -/
theorem hearingAndDoing :
    ∃ hears observes prospers sword : Prop, (hears ∧ observes → prospers) ∧ (¬ hears → sword) ∧ hears ∧ ¬ observes ∧ ¬ prospers ∧ ¬ sword := by
  exact ⟨True,False,False,False,fun h => h.2,fun h => h trivial,trivial,id,id,id⟩

/-! Job.36.15 Job.36.16 Job.36.17 Job.36.18 Job.36.19 Job.36.20 Job.36.21 |  | Which dangers can remain after the promised release from distress?
A spacious place and full table are held out to Job, then he is warned against anger, gifts and a turn to wrongdoing. If fidelity requires resisting anger and improper gifts, material relief cannot excuse yielding to either one. -/
theorem release (released anger gifts faithful : Prop)
    (care : faithful → ¬ anger ∧ ¬ gifts) : released ∧ (anger ∨ gifts) → ¬ faithful := by
  grind

/-! Job.36.22 Job.36.23 Job.36.24 Job.36.25 Job.36.26 |  | Can the claim that everyone sees from afar establish full knowledge?
Eliu invites attention to a work celebrated in song, yet says its maker exceeds human knowledge and his years cannot be counted. Seeing at a distance while lacking complete understanding defeats a rule that vision alone suffices. -/
theorem farSight (sees understands : Nat → Prop)
    (distance : ∀ x, sees x)
    (limitKnowledge : ∃ x, ¬ understands x) : ¬ ∀ x, sees x → understands x := by
  obtain ⟨x,n⟩ := limitKnowledge
  exact fun rule => n (rule _ (distance _))

/-! Job.36.27 Job.36.28 Job.36.29 Job.36.30 Job.36.31 Job.36.32 Job.36.33 Job.37.1 Job.37.2 Job.37.3 Job.37.4 Job.37.5 |  | How do the last lines about light prepare for the sound that follows?
Clouds cover the sea, rain gives food and light is withheld and then released. The speaker’s heart trembles as he calls attention to the roar after the light. The ordered description allows a moment when the flash has been seen but the later sound has yet to arrive. -/
theorem beforeThunder (flash roar : Nat)
    (afterLight : flash < roar) : ∃ t, flash ≤ t ∧ t < roar ∧ ¬ (roar ≤ t) := by
  exact ⟨flash,Nat.le_refl _,afterLight,Nat.not_le.mpr afterLight⟩

/-! Job.37.6 Job.37.7 Job.37.8 Job.37.9 Job.37.10 Job.37.11 Job.37.12 Job.37.13 |  | What changes on the ground when the commanded winter weather arrives?
Human hands cease their ordinary work and animals retreat into dens. The account then follows clouds moving wherever they are sent. A stoppage on the ground can therefore coincide with motion above it. -/
theorem changedActivity (winter work den cloudsMove : Prop)
    (hands : winter → ¬ work)
    (beasts : winter → den)
    (sky : winter → cloudsMove) : winter → den ∧ cloudsMove ∧ ¬ work := by
  grind

/-! Job.37.14 Job.37.15 Job.37.16 Job.37.17 Job.37.18 Job.37.19 Job.37.20 | job | Why does Eliu ask Job both about a hot garment and about the making of heaven?
The questions move from the felt effect of the south wind to the paths of clouds and the making of the sky. Knowing the local effect need not mean knowing the route of the clouds. A hearer who notices one but lacks the other illustrates the gap. -/
theorem garment (feelsHeat knowsPaths : Talmud.Person → Prop)
    (wind : feelsHeat Catalog.job)
    (limitKnowledge : ¬ knowsPaths Catalog.job) : ¬ ∀ p, feelsHeat p → knowsPaths p := by
  exact fun h => limitKnowledge (h _ wind)

/-! Job.37.19 Job.37.20 Job.37.21 Job.37.22 Job.37.23 Job.37.24 |  | Does the departure of the clouds remove the limit on human understanding?
Wind can clear an obscured sky. The speech still ends with the incomprehensibility of strength and justice and with fear. If the light returns while full knowledge remains absent, the two kinds of darkness have different conditions. -/
theorem clearing (wind seesLight comprehends fears : Prop)
    (clears : wind → seesLight)
    (conclusion : ¬ comprehends ∧ fears) : wind → fears ∧ ¬ (seesLight → comprehends) := by
  grind

end Bible.JobDefence
