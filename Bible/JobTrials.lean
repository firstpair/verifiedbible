import Bible.Catalog

namespace Bible.JobTrials

/-! Job.1.1 Job.1.8 Job.2.3 | job uz | What stays the same when the narrator’s introduction is repeated after the losses?
The opening places Job in Hus and calls him upright. The first question repeats the description. The second adds that he still holds fast after injury without cause. On these premises the change in his circumstances cannot by itself mark a change in integrity. -/
theorem unchangedAssessment (lives : Talmud.Person → Catalog.Entry → Prop)
    (upright suffered : Talmud.Person → Nat → Prop)
    (home : lives Catalog.job Catalog.uz)
    (first : upright Catalog.job 0)
    (second : upright Catalog.job 1 ∧ suffered Catalog.job 1) :
    ∃ p, lives p Catalog.uz ∧ upright p 0 ∧ ¬ (∀ t, suffered p t → ¬ upright p t) := by
  exact ⟨_,home,first,fun h => h 1 second.2 second.1⟩

/-! Job.1.2 Job.1.3 Job.1.4 Job.1.5 |  | How many invitations reach the sisters over a complete round of feasts?
Seven sons each have a day to host and invite all three sisters. A complete round has twenty-one invitations to the sisters, though the sisters themselves are still three. The following parental concern arises after the cycle ends. -/
theorem feasts : 7 * 3 = 21 ∧ 7 + 3 = 10 ∧ 7 * 3 ≠ 7 + 3 := by
  decide

/-! Job.1.4 Job.1.5 | job | Does the offering establish that Job knew his children had sinned?
He acts because they may have sinned inwardly. His practice can be represented by an offering in every case in which he sees a risk. A single case of risk without known wrongdoing refutes the stronger inference. -/
theorem precaution (fears knows offers : Talmud.Person → Nat → Prop)
    (custom : ∀ d, fears Catalog.job d → offers Catalog.job d)
    (possible : ∃ d, fears Catalog.job d ∧ ¬ knows Catalog.job d) :
    ¬ ∀ d, offers Catalog.job d → knows Catalog.job d := by
  obtain ⟨d,r,n⟩ := possible
  exact fun h => n (h d (custom d r))

/-! Job.1.6 Job.1.7 Job.1.8 Job.1.9 Job.1.10 Job.1.11 Job.1.12 Job.2.1 Job.2.2 Job.2.3 Job.2.4 Job.2.5 Job.2.6 | satan job | What exactly changes between the two permissions granted to the adversary?
Satan’s repeated report of travelling the earth introduces two trials. At first the permission concerns possessions and excludes Job’s person. In the second his body is exposed while his life must be spared. Neither grant includes taking his life. -/
theorem limits (may : Catalog.Entry → Talmud.Person → Nat → Nat → Prop)
    (first : may Catalog.satan Catalog.job 1 0 ∧ ¬ may Catalog.satan Catalog.job 1 1)
    (second : may Catalog.satan Catalog.job 2 1 ∧ ¬ may Catalog.satan Catalog.job 2 2)
    (scope : may Catalog.satan Catalog.job 1 2 → may Catalog.satan Catalog.job 1 1) :
    may Catalog.satan Catalog.job 1 ≠ may Catalog.satan Catalog.job 2 ∧ ∀ t ∈ [1,2], ¬ may Catalog.satan Catalog.job t 2 := by
  constructor
  · intro h
    exact first.2 (h.symm ▸ second.1)
  · intro t ht
    simp at ht
    grind

/-! Job.1.13 Job.1.14 Job.1.15 Job.1.16 Job.1.17 Job.1.18 Job.1.19 | job | Which losses are already reported when the news of the house arrives?
Job hears of the oxen and asses first, the sheep second and the camels third. The fourth messenger returns to the eldest brother’s house. Each interrupts the preceding speaker. Ordering arrival times places all three reports before the last without requiring any of them to have finished. -/
theorem reports (arrives : Talmud.Person → Nat → Nat)
    (one : arrives Catalog.job 1 < arrives Catalog.job 2)
    (two : arrives Catalog.job 2 < arrives Catalog.job 3)
    (three : arrives Catalog.job 3 < arrives Catalog.job 4) :
    arrives Catalog.job 1 + 3 ≤ arrives Catalog.job 4 ∧ ∀ n ∈ [1,2,3], arrives Catalog.job n < arrives Catalog.job 4 := by
  constructor
  · omega
  · intro n h
    simp at h
    rcases h with rfl | rfl | rfl <;> omega

/-! Job.1.20 Job.1.21 Job.1.22 Job.2.7 Job.2.8 Job.2.9 Job.2.10 | job | How does the account separate grief from wrongdoing in speech?
Job tears his garments and later sits with an ulcer. On each occasion the narrator explicitly clears his lips. The second answer to his wife recalls receiving good as well as evil. Suffering and visible mourning are therefore poor tests of verbal guilt. -/
theorem twoResponses (grieves ill sins : Talmud.Person → Nat → Prop)
    (loss : grieves Catalog.job 1 ∧ ¬ sins Catalog.job 1)
    (body : ill Catalog.job 2 ∧ ¬ sins Catalog.job 2) :
    ¬ (∀ p t, grieves p t → sins p t) ∧ ¬ (∀ p t, ill p t → sins p t) := by
  exact ⟨fun h => loss.2 (h _ _ loss.1),fun h => body.2 (h _ _ body.1)⟩

/-! Job.2.7 Job.2.8 Job.2.9 Job.2.10 Job.1.9 Job.1.10 Job.1.11 | job | Does the adversary’s revised test fare better once suffering touches the body?
The earlier challenge makes devotion depend on protection of possessions. The second proposes that bodily injury will produce a failing of speech. The narrator records injury and a reply without sin. That pairing rules out the revised prediction in this case. -/
theorem secondTest (struck sinsBySpeech : Talmud.Person → Prop)
    (wound : struck Catalog.job)
    (verdict : ¬ sinsBySpeech Catalog.job) :
    ¬ (struck Catalog.job → sinsBySpeech Catalog.job) := by
  exact fun h => verdict (h wound)

/-! Job.2.11 Job.4.1 Job.8.1 Job.11.1 | eliphaz-h0464h teman bildad shuhites zophar naamathites | How do the three descriptions of origin help identify the first round of replies?
Eliphaz is called a Themanite, Baldad a Suhite and Sophar a Naamathite. The directory uses the name behind the first clan and people entries for the other two. Matching the three speakers to their headings preserves the order of the original visit. -/
theorem firstSpeakers (clanOf : Talmud.Person → Talmud.Person → Prop)
    (belongs : Talmud.Person → Catalog.Entry → Prop)
    (speaks : Nat → Talmud.Person → Prop)
    (one : clanOf Catalog.«eliphaz-h0464h» Catalog.teman ∧ speaks 1 Catalog.«eliphaz-h0464h»)
    (two : belongs Catalog.bildad Catalog.shuhites ∧ speaks 2 Catalog.bildad)
    (three : belongs Catalog.zophar Catalog.naamathites ∧ speaks 3 Catalog.zophar) :
    ∃ a b c, speaks 1 a ∧ speaks 2 b ∧ speaks 3 c ∧ clanOf a Catalog.teman ∧ belongs b Catalog.shuhites ∧ belongs c Catalog.naamathites ∧ [a,b,c].Nodup := by
  exact ⟨_,_,_,one.2,two.2,three.2,one.1,two.1,three.1,by decide⟩

/-! Job.2.11 Job.2.12 Job.2.13 Job.3.1 Job.3.2 | bildad job | Who ends the week of silence?
The three come together to comfort Job, struggle to recognise him and sit beside him for seven days and nights. Job then speaks. If the seven days are numbered one through seven, any speaking day after their arrival lies outside that interval. -/
theorem endsSilence (visits : Talmud.Person → Talmud.Person → Prop)
    (speaks : Talmud.Person → Nat → Prop)
    (time : Nat)
    (company : visits Catalog.bildad Catalog.job)
    (silence : ∀ d, 1 ≤ d → d ≤ 7 → ¬ speaks Catalog.job d)
    (later : 1 ≤ time)
    (voice : speaks Catalog.job time) : visits Catalog.bildad Catalog.job ∧ 7 < time := by
  refine ⟨company,Nat.lt_of_not_ge ?_⟩
  exact fun early => silence _ later early voice

/-! Job.3.1 Job.3.2 Job.3.3 Job.3.4 Job.3.5 Job.3.6 Job.3.7 Job.3.8 Job.3.9 Job.3.10 Job.2.9 Job.2.10 | job | Does the curse of chapter 3 fulfil the speech urged by Job’s wife?
The narrator names the object as the day of Job’s birth. The following wishes for darkness, a solitary night, a whirlwind and no dawn specify that object. Treating every curse as one against God erases a distinction made by the text. A countermodel preserves it. -/
theorem objectOfCurse :
    ∃ curses : Talmud.Person → String → Prop, curses Catalog.job "birth day" ∧ ¬ curses Catalog.job "God" := by
  exact ⟨fun p object => p = Catalog.job ∧ object = "birth day",⟨rfl,rfl⟩,by decide⟩

/-! Job.3.10 Job.3.11 Job.3.12 Job.3.13 Job.3.14 Job.3.15 Job.3.16 |  | What alternative histories does Job imagine leading to rest?
He asks why the womb was open, why he survived delivery and why he was nursed. For the first two alternatives he imagines rest alongside rulers and princes. Treating the alternatives separately shows that each is sufficient in his lament without requiring both to occur. -/
theorem restDenied (diesBefore diesAtBirth rests : Prop)
    (womb : diesBefore → rests)
    (delivery : diesAtBirth → rests) : ¬ rests → ¬ (diesBefore ∨ diesAtBirth) := by
  grind

/-! Job.3.13 Job.3.14 Job.3.15 Job.3.16 Job.3.17 Job.3.18 Job.3.19 |  | How do kings, prisoners and servants fit into the same description of rest?
The comparisons give a resting place to the great and to people formerly under compulsion. A servant is free there. The presence of both ranks prevents rest from being used to infer that the person had formerly been free. -/
theorem equalRest (rests servant king freeNow : Nat → Prop)
    (one : ∃ k, king k ∧ rests k)
    (other : ∃ s, servant s ∧ rests s ∧ freeNow s)
    (distinct : ∀ x, king x → ¬ servant x) :
    ∃ k s, k ≠ s ∧ rests k ∧ rests s ∧ servant s ∧ freeNow s := by
  obtain ⟨k,r,a⟩ := one
  obtain ⟨s,b,c,d⟩ := other
  exact ⟨k,s,fun e => distinct k r (e.symm ▸ b),a,c,b,d⟩

/-! Job.3.20 Job.3.21 Job.3.22 Job.3.23 |  | What is missing between searching for death and rejoicing at the grave?
The lament presents people searching as intensely as treasure diggers but unable to find what they seek. Joy at the discovery is conditional. A seeker still waiting is evidence against an inference from intense desire to discovery. -/
theorem buriedTreasure (seeks finds rejoices : Nat → Prop)
    (waiting : ∃ x, seeks x ∧ ¬ finds x)
    (grave : ∀ x, finds x → rejoices x) :
    ¬ (∀ x, seeks x → finds x) ∧ ∀ x, ¬ rejoices x → ¬ finds x := by
  obtain ⟨x,s,f⟩ := waiting
  exact ⟨fun h => f (h x s),fun y n g => n (grave y g)⟩

/-! Job.3.23 Job.3.24 Job.3.25 Job.3.26 |  | What does Job’s final question challenge about the usefulness of quiet conduct?
His sighs precede food and his groaning resembles overflowing water. The feared event has arrived despite earlier quiet. If those questions assert that he did keep quiet, his own case rules out quiet as an unconditional protection against distress. -/
theorem overflow (quiet afraid befell groans : Prop)
    (question : quiet)
    (fulfilment : afraid ∧ befell)
    (result : befell → groans) : groans ∧ ¬ (quiet → ¬ befell) := by
  grind

/-! Job.4.1 Job.4.2 Job.4.3 Job.4.4 Job.4.5 Job.4.6 | job | What reversal does Eliphaz point out when he begins to speak?
Job’s words once strengthened people who were staggering. Now Job himself falters. Eliphaz’s example shows that the capacity to strengthen another need not make a speaker immune to distress. -/
theorem falteringTeacher (strengthens : Talmud.Person → Nat → Prop)
    (falters : Talmud.Person → Prop)
    (past : ∃ x, strengthens Catalog.job x)
    (present : falters Catalog.job) : ¬ ∀ p, (∃ x, strengthens p x) → ¬ falters p := by
  exact fun h => h _ past present

/-! Job.4.7 Job.4.8 Job.4.9 Job.4.10 Job.4.11 |  | Does Eliphaz’s observation about sowing sorrow answer his question about the innocent?
He reports seeing wrongdoers reap misery and gives images of strong beasts brought low. Seeing guilty people perish cannot by itself prove that everyone who perishes was guilty. A two-person model makes the extra premise visible. -/
theorem innocentLoss :
    ∃ guilty perishes : Bool → Prop, (∀ x, guilty x → perishes x) ∧ (∃ x, guilty x) ∧ ¬ (∀ x, perishes x → guilty x) := by
  exact ⟨fun x => x = true,fun _ => True,fun _ _ => trivial,⟨true,rfl⟩,fun h => Bool.false_ne_true (h false trivial)⟩

/-! Job.4.12 Job.4.13 Job.4.14 Job.4.15 Job.4.16 Job.4.17 | eliphaz-h0464h | Does Eliphaz claim to recognise the figure whose words he reports?
Fear, an indistinct shape and a quiet voice precede the question about purity. Hearing the words while failing to recognise the face rules out treating an audible report as proof of visual identification. -/
theorem whisper (heard recognised frightened : Talmud.Person → Prop)
    (experience : heard Catalog.«eliphaz-h0464h» ∧ frightened Catalog.«eliphaz-h0464h» ∧ ¬ recognised Catalog.«eliphaz-h0464h») :
    ∃ p, frightened p ∧ heard p ∧ ¬ recognised p := by
  exact ⟨_,experience.2.1,experience.1,experience.2.2⟩

/-! Job.4.17 Job.4.18 Job.4.19 Job.4.20 Job.4.21 |  | What comparison lets the voice move from unsteadiness in angels to the vulnerability of mortals?
The voice moves from heavenly servants to the inhabitants of houses of clay. The argument needs a comparison of resistance as well as a report of failure. If the stronger cannot withstand a trial, a weaker subject cannot reach the same threshold. -/
theorem housesOfClay (angel human trial : Nat)
    (comparison : human ≤ angel)
    (failure : angel < trial) : human < trial ∧ ¬ (trial ≤ human) := by
  omega

/-! Job.5.1 Job.5.2 Job.5.3 Job.5.4 Job.5.5 |  | How does the example of a well-rooted fool limit confidence in present prosperity?
Eliphaz first invites an appeal for help and then describes a fool who looks established. The children lack a rescuer at the gate and others consume the harvest. A strong root in this picture guarantees neither protection nor possession of the crop. -/
theorem rootWithoutHarvest (rooted rescued keepsHarvest : Nat → Prop)
    (witness : ∃ x, rooted x ∧ ¬ rescued x ∧ ¬ keepsHarvest x) :
    ¬ ∀ x, rooted x → rescued x ∨ keepsHarvest x := by
  obtain ⟨x,r,n,m⟩ := witness
  exact fun h => (h x r).elim n m

/-! Job.5.6 Job.5.7 Job.5.8 Job.5.9 Job.5.10 Job.5.11 |  | Does a cause for every trouble entail a personal offence for every sufferer?
Eliphaz denies that sorrow springs unaided from the ground and also treats labour as part of human life. He turns in prayer to the one who gives rain and lifts mourners. A universal assertion of causation leaves the kind of cause open. -/
theorem causes :
    ∃ suffers offends : Nat → Prop, ∃ cause : Nat → Nat → Prop, (∀ x, suffers x → ∃ y, cause y x) ∧ ∃ x, suffers x ∧ ¬ offends x := by
  exact ⟨fun _ => True,fun _ => False,fun a b => a = b,fun x _ => ⟨x,rfl⟩,0,trivial,id⟩

/-! Job.5.12 Job.5.13 Job.5.14 Job.5.15 Job.5.16 |  | Why is the failure of the crafty a source of hope for the needy?
The plans of the violent are frustrated and the poor are saved from their grasp. On the assumption that these are the plans threatening the poor, removing the threat explains how the needy can gain hope while the planners grope at noon. -/
theorem foiledPlans (foiled attack saved hope silent : Prop)
    (design : foiled → ¬ attack)
    (rescue : ¬ attack → saved)
    (result : saved → hope ∧ silent) : foiled → saved ∧ hope ∧ silent := by
  grind

/-! Job.5.17 Job.5.18 Job.5.19 |  | Does the seventh assurance describe precisely the same experience as the first six?
The first six promise deliverance. The seventh says evil will not touch the person. If immunity counts as a safe outcome, all seven qualify even without equating rescue after injury with prior immunity. -/
theorem seventhTrouble (rescued touched : Nat → Prop)
    (six : ∀ n, 1 ≤ n → n ≤ 6 → rescued n)
    (last : ¬ touched 7) : ∀ n, 1 ≤ n → n ≤ 7 → rescued n ∨ ¬ touched n := by
  intro n lo hi
  by_cases h : n = 7
  · exact Or.inr (h.symm ▸ last)
  · exact Or.inl (six n lo (by omega))

/-! Job.5.19 Job.5.20 Job.5.21 Job.5.22 Job.5.23 Job.5.24 |  | What does the assurance about the tent add to survival in battle?
Eliphaz speaks of survival in famine and battle, protection from slander and peace with wild beasts. Visiting an undisturbed home is an additional result. Counting only survival would fail to record the other protections. -/
theorem peaceAtHome (safe : Nat → Prop)
    (famine : safe 0)
    (sword : safe 1)
    (slander : safe 2)
    (beasts : safe 3)
    (tent : safe 4) : ∀ n, n ≤ 4 → safe n := by
  intro n h
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  grind

/-! Job.5.25 Job.5.26 Job.5.27 Job.1.18 Job.1.19 |  | How should the promise about descendants be placed relative to the report about Job’s children?
The messenger speaks of a loss already suffered. Eliphaz’s closing counsel predicts abundant descendants and a timely burial. Even if his prediction is fulfilled, a later increase cannot establish that the earlier loss never occurred. -/
theorem promisedFuture (children : Nat → Nat)
    (loss later : Nat)
    (before : loss < later)
    (empty : children loss = 0)
    (growth : 0 < children later) :
    children loss < children later ∧ ¬ (∀ t, t ≤ later → 0 < children t) := by
  constructor
  · omega
  · intro h
    have := h loss (by omega)
    omega

/-! Job.6.1 Job.6.2 Job.6.3 Job.6.4 | job | How does Job explain the weight of his words?
His reply proposes weighing offence against calamity, compares the burden to the sand of the sea and describes arrows consuming his strength. Given a burden greater than the sand and a smaller estimate of the offence, the two sides of the proposed balance cannot agree. -/
theorem balance (burden fault : Talmud.Person → Nat)
    (sand : Nat)
    (weight : sand < burden Catalog.job)
    (estimate : fault Catalog.job ≤ sand) :
    fault Catalog.job < burden Catalog.job ∧ burden Catalog.job - fault Catalog.job > 0 := by
  omega

/-! Job.6.5 Job.6.6 Job.6.7 |  | How do the ox and the wild ass support the speaker’s defence of lament?
The two rhetorical questions assume that a fed animal does not make this cry of want. Taken that way, hearing such a cry gives reason to doubt that the manger is full. The following food comparison applies the same test of need to a changed appetite. -/
theorem lowing (full cries : Bool → Prop)
    (manger : full true → ¬ cries true)
    (grass : full false → ¬ cries false) : ∀ animal, cries animal → ¬ full animal := by
  intro a
  cases a <;> grind

/-! Job.6.8 Job.6.9 Job.6.10 Job.6.11 Job.6.12 Job.6.13 |  | Why does the appeal to patience run into a question about materials?
Job asks for an end and hopes to remain faithful to the holy words. He denies possessing the strength of stone or brass and says help is absent. A demand exceeding ordinary strength fails if neither extra strength nor external aid is available. -/
theorem limitsOfPatience (endures stone brass aid : Prop)
    (need : endures → stone ∨ brass ∨ aid)
    (flesh : ¬ stone ∧ ¬ brass)
    (alone : ¬ aid) : ¬ endures := by
  grind

/-! Job.6.13 Job.6.14 Job.6.15 Job.6.16 Job.6.17 Job.6.18 Job.6.19 Job.6.20 Job.6.21 | tema sheba | Why does the travellers’ disappointment matter more than the earlier flow of the torrent?
Job compares friends who fail him to streams that disappear in heat. The routes of Thema and Saba supply two distinct approaches. If both arrive after the same stream dries, changing the point of origin alone cannot recover the missing water. -/
theorem twoCaravans (arrival : Catalog.Entry → Nat)
    (dry : Nat)
    (flow : Nat → Prop)
    (season : ∀ t, dry ≤ t → ¬ flow t)
    (one : dry ≤ arrival Catalog.tema)
    (two : dry ≤ arrival Catalog.sheba) :
    Catalog.tema ≠ Catalog.sheba ∧ ¬ flow (arrival Catalog.tema) ∧ ¬ flow (arrival Catalog.sheba) := by
  exact ⟨by decide,season _ one,season _ two⟩

/-! Job.6.22 Job.6.23 Job.6.24 Job.6.25 Job.6.26 |  | Which service does Job ask of the friends who fear his plight?
Job denies having demanded money or rescue by force. He asks to be shown his error and offers silence in return. Rebuke that gives no instruction cannot invoke the promise of silence on the strength of this condition alone. -/
theorem whatHeAsked :
    ∃ instruct rebuke silent askedMoney askedRescue : Prop, ¬ askedMoney ∧ ¬ askedRescue ∧ (instruct → silent) ∧ rebuke ∧ ¬ silent := by
  exact ⟨False,True,False,False,False,id,id,id,trivial,id⟩

/-! Job.6.27 Job.6.28 Job.6.29 Job.6.30 |  | What procedure does Job propose in place of contention?
He asks the friends to look at him, hear his words and judge truthfully. His challenge is that such an inquiry will find no iniquity in his speech. A contrary finding under that claim would require either a hearing defect or an unjust judgment. -/
theorem hearBeforeVerdict (hear judgeFairly findWrong : Prop)
    (challenge : hear → judgeFairly → ¬ findWrong) : findWrong → ¬ hear ∨ ¬ judgeFairly := by
  grind

/-! Job.7.1 Job.7.2 Job.7.3 Job.7.4 Job.7.5 Job.7.6 |  | How can the nights seem endless when the days pass so quickly?
The hireling waits for work to end. Job counts weary nights yet compares his days with a weaver’s thread cut short. Time spent waiting can exceed a desired limit even while the whole span is shorter than the life hoped for. -/
theorem hireling :
    ∃ desiredWait actualWait span hopedSpan : Nat, desiredWait < actualWait ∧ actualWait ≤ span ∧ span < hopedSpan := by
  exact ⟨1,3,5,10,by decide⟩

/-! Job.7.6 Job.7.7 Job.7.8 Job.7.9 Job.7.10 Job.7.11 |  | What connects the passing cloud with the decision to speak?
Job expects to vanish from sight and pictures a house to which he will never return. If speaking to those present requires an opportunity before departure, postponing all speech would forfeit that opportunity. This premise explains the urgency of addressing them now. -/
theorem noReturn (canSpeak home : Nat → Prop)
    (departure : Nat)
    (absent : ∀ t, departure ≤ t → ¬ home t)
    (opportunity : ∀ t, canSpeak t → home t) : ∀ t, canSpeak t → t < departure := by
  intro t h
  exact Nat.lt_of_not_ge (fun later => absent t later (opportunity t h))

/-! Job.7.12 Job.7.13 Job.7.14 Job.7.15 Job.7.16 |  | What common failure links the image of a guarded sea with the account of the bed?
Job asks why he is confined like a sea or a whale. He then seeks relief on his bed, only to be frightened by dreams. Reaching his intended resting place while still afraid defeats the expectation that the place alone brings relief. -/
theorem confined (guarded inBed dreams afraid relieved : Prop)
    (night : inBed → dreams)
    (visions : dreams → afraid)
    (unrest : afraid → ¬ relieved)
    (caseOne : guarded ∧ inBed) : guarded ∧ ¬ (inBed → relieved) := by
  grind

/-! Job.7.17 Job.7.18 Job.7.19 Job.7.20 Job.7.21 |  | What tension does the last appeal create with the earlier description of daily scrutiny?
The morning visit is described as a test. Job asks for forgiveness before he lies in the dust, where he says a later search will fail. If disappearance precedes the next visit, the visitor cannot find him there as before. -/
theorem morningVisit (departure morning : Nat)
    (present : Nat → Prop)
    (soon : departure < morning)
    (dust : ∀ t, departure ≤ t → ¬ present t) :
    ¬ present morning ∧ ¬ (∀ t, t ≤ morning → present t) := by
  have n := dust morning (Nat.le_of_lt soon)
  exact ⟨n,fun h => n (h morning (Nat.le_refl _))⟩

/-! Job.8.1 Job.8.2 Job.8.3 Job.8.4 Job.8.5 Job.8.6 Job.8.7 |  | What is missing from Baldad’s promise if the household remains troubled?
Baldad the Suhite challenges Job’s words and insists on justice. His promise of a peaceful dwelling requires both seeking God and walking uprightly. Failure of peace under the promise does not on its own identify which condition failed. -/
theorem conditionalRestoration (seeks upright peace : Prop)
    (promise : seeks → upright → peace) :
    ¬ peace → (seeks → ¬ upright) ∧ (upright → ¬ seeks) := by
  grind

/-! Job.8.8 Job.8.9 Job.8.10 |  | Why does Baldad appeal to the memory of earlier generations?
He calls the present generation short-lived and ignorant. If an event predates every present observer but is recorded by an earlier witness, consulting that witness adds evidence unavailable from the current observers alone. -/
theorem formerGeneration (event earliest : Nat)
    (saw : Nat → Prop)
    (old : event < earliest)
    (record : saw event) : ∃ t, saw t ∧ ¬ (earliest ≤ t) := by
  exact ⟨_,record,Nat.not_le.mpr old⟩

/-! Job.8.11 Job.8.12 Job.8.13 Job.8.14 Job.8.15 |  | What exactly does the withering rush establish about dependence on water?
The plant requires moisture, yet a flowering plant can wither untouched. The analogy shifts to trust as fragile as a spider’s web. The condition of being left alone cannot replace the missing source of support. -/
theorem hypocrite (green wet plucked stands supported : Prop)
    (water : green → wet)
    (web : stands → supported) : ¬ wet ∧ ¬ supported ∧ ¬ plucked → ¬ (green ∨ stands) := by
  grind

/-! Job.8.16 Job.8.17 Job.8.18 Job.8.19 |  | Does fresh growth mean that the uprooted plant has returned?
A plant spreads over stones, is removed and loses recognition in its place. Other growth follows. If a former occupant no longer grows there, the later plant at that place must be a different one. -/
theorem replacement (grows : Nat → Nat → Prop)
    (previous next : Nat)
    (loss : ¬ grows previous 1)
    (renewal : grows next 1) : previous ≠ next := by
  exact fun e => loss (e.symm ▸ renewal)

/-! Job.8.20 Job.8.21 Job.8.22 Job.9.1 Job.9.2 Job.9.3 Job.9.4 | job | What can Job concede to Baldad without claiming to win a case against God?
Baldad ends by asserting justice and predicting a reversal. Job’s reply grants the point about God while denying human ability to answer the questions. Assenting to a judge’s justice and lacking an adequate answer are compatible. -/
theorem agreement (assents canAnswer canPrevail : Talmud.Person → Prop)
    (reply : assents Catalog.job ∧ ¬ canAnswer Catalog.job)
    (condition : ∀ p, canPrevail p → canAnswer p) :
    assents Catalog.job ∧ ¬ canPrevail Catalog.job := by
  exact ⟨reply.1,fun h => reply.2 (condition _ h)⟩

/-! Job.9.3 Job.9.4 Job.9.5 Job.9.6 Job.9.7 Job.9.8 Job.9.9 Job.9.10 |  | What force does Job give to the comparison with a thousand questions?
The catalogue ranges from mountains and earth to sun, stars, waves and the constellations. The speech treats even one adequate answer in a thousand as beyond reach. On a literal count of full answers, falling below one forces the count to zero. -/
theorem oneInAThousand (answers : Nat)
    (below : 1000 * answers < 1000) : answers = 0 ∧ 1000 - answers = 1000 := by
  omega

/-! Job.9.10 Job.9.11 Job.9.12 Job.9.13 Job.9.14 Job.9.15 Job.9.16 |  | Does the listener’s doubt establish that his petition went unheard?
Job describes an unseen arrival and a departure he cannot grasp. He then allows that he might be heard without believing it. This possible gap between the hearing and his belief also blocks a negative inference from doubt. -/
theorem hearing : ∃ heard believes : Prop, (heard → ¬ believes) ∧ heard ∧ ¬ (¬ believes → ¬ heard) := by
  exact ⟨True,False,fun _ => id,trivial,fun h => h id trivial⟩

/-! Job.9.15 Job.9.16 Job.9.17 Job.9.18 Job.9.19 Job.9.20 Job.9.21 |  | Why choose supplication instead of pleading innocence?
Job imagines having a just case while lacking a witness and fearing that his own words would condemn him. If pleading requires an available witness and an answer free of self-condemnation, either obstacle suffices to explain his reluctance. -/
theorem mouthAgainstHim (justCase witness condemns canPlead : Prop)
    (requirements : canPlead → witness ∧ ¬ condemns) :
    justCase ∧ (¬ witness ∨ condemns) → ¬ canPlead := by
  grind

/-! Job.9.22 Job.9.23 Job.9.24 Job.4.7 Job.4.8 Job.4.9 |  | Which part of Eliphaz’s argument does Job directly challenge?
Eliphaz asks whether an innocent person ever perished. Job answers with the claim that the innocent and the wicked are both consumed. One innocent casualty suffices to contradict the universal protection presupposed in the earlier question. -/
theorem bothConsumed (innocent consumed : Nat → Prop)
    (reply : ∃ a b, innocent a ∧ ¬ innocent b ∧ consumed a ∧ consumed b) :
    ¬ (∀ x, consumed x → ¬ innocent x) ∧ ¬ (∀ x, consumed x → innocent x) := by
  obtain ⟨a,b,i,n,c,d⟩ := reply
  exact ⟨fun h => h _ c i,fun h => n (h _ d)⟩

/-! Job.9.25 Job.9.26 Job.9.27 Job.9.28 Job.9.29 |  | What do the courier, fruit ships and eagle contribute to the complaint about lost time?
All three comparisons express speed. Job adds that the days have brought no good and his effort to change expression has not ended his grief. If the useful interval has already passed, changing expression now cannot move an action back inside it. -/
theorem swiftCargo (lastDay now change : Nat)
    (passed : lastDay < now)
    (attempt : now ≤ change) : lastDay < change ∧ change - lastDay ≥ 1 := by
  omega

/-! Job.9.27 Job.9.28 Job.9.29 Job.9.30 Job.9.31 |  | What does the imagined plunge into filth undo?
Job first imagines changing his outward expression and then washing his hands until they shine. The subsequent plunge spoils the result. Earlier cleanness and later uncleanness can both hold, but a guarantee of permanent cleanness fails. -/
theorem snowWater (clean : Nat → Prop)
    (wash plunge : Nat)
    (later : wash < plunge)
    (water : clean wash)
    (mud : ¬ clean plunge) : ¬ ∀ t, clean t → ∀ u, t ≤ u → clean u := by
  exact fun h => mud (h wash water plunge (Nat.le_of_lt later))

/-! Job.9.32 Job.9.33 Job.9.34 Job.9.35 |  | What prevents the equal hearing Job imagines?
He lacks a mediator who can lay a hand on both parties and says fear prevents him from answering. Removing the rod could relieve fear. It would still leave a distinct requirement for an equal hearing if such a hearing needs an arbiter. -/
theorem arbiter (fear answers arbiter equalHearing : Prop)
    (silence : fear → ¬ answers)
    (court : equalHearing → answers ∧ arbiter)
    (absence : ¬ arbiter) : ¬ equalHearing ∧ (answers → ¬ fear) := by
  grind

end Bible.JobTrials
