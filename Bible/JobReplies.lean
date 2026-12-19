import Bible.Catalog

namespace Bible.JobReplies

/-! Job.19.1 Job.19.2 Job.19.3 Job.19.4 Job.19.5 Job.19.6 Job.19.7 | job | Does the number of rebukes supply an answer to Job’s demand for a hearing?
Job counts ten humiliations and complains that no judge hears him. On a literal count of the rebukes, a speaker can have ten rebukes and no hearing. The number of accusations alone cannot measure the number of hearings. -/
theorem tenTimes (rebukes hearings : Talmud.Person → Nat)
    (ten : rebukes Catalog.job = 10)
    (unheard : hearings Catalog.job = 0) :
    hearings Catalog.job < rebukes Catalog.job ∧ ¬ (∀ p, rebukes p ≤ hearings p) := by
  constructor
  · omega
  · intro h
    have := h Catalog.job
    omega

/-! Job.19.8 Job.19.9 Job.19.10 Job.19.11 Job.19.12 Job.1.10 |  | What has changed since the adversary spoke of a hedge around Job?
The first hedge was cited as protection of Job’s household. Here a hedge closes the road, with troops surrounding the tent. The shared image of enclosure is consistent with opposite effects on the occupant. -/
theorem hedge :
    ∃ enclosed protectedFromAttack canPass : Bool → Prop, (∀ t, enclosed t) ∧ protectedFromAttack false ∧ ¬ canPass true ∧ ¬ (∀ t, enclosed t → canPass t) := by
  exact ⟨fun _ => True,fun t => t = false,fun t => t = false,fun _ => trivial,rfl,by decide,fun h => Bool.false_ne_true (h true trivial).symm⟩

/-! Job.19.13 Job.19.14 Job.19.15 Job.19.16 Job.19.17 Job.19.18 Job.19.19 |  | Why is the household servant’s silence an especially direct example of abandonment?
The list moves from absent kin and acquaintances to people still in the house, a servant addressed directly and a former confidant. A hearer can be close enough for a personal request and still give no answer. Distance alone cannot account for every failure of support. -/
theorem strangers (near asked replied : Nat → Prop)
    (servant : ∃ x, near x ∧ asked x ∧ ¬ replied x) :
    ¬ ∀ x, asked x → ¬ replied x → ¬ near x := by
  obtain ⟨x,p,a,n⟩ := servant
  exact fun h => h x a n p

/-! Job.19.20 Job.19.21 Job.19.22 Job.19.23 Job.19.24 |  | What alternatives does Job give for keeping his words after his body fails?
After asking his friends for pity, Job asks for his words to survive in writing. A book and engraving in durable material are proposed means. If either preserves the words, loss of one medium alone cannot establish loss of the record. -/
theorem record (book lead stone survives : Prop)
    (writing : book → survives)
    (engraving : lead ∨ stone → survives) : ¬ survives → ¬ book ∧ ¬ lead ∧ ¬ stone := by
  grind

/-! Job.19.25 Job.19.26 Job.19.27 Job.14.13 Job.14.14 Job.14.15 | job | Who is to see the Redeemer according to Job’s confession?
The earlier question asks about living again and answering a call. The later speech insists on Job himself seeing, with his own eyes. Taking the repeated first person seriously rules out replacing him with a different witness in this claim. -/
theorem sameWitness (rises sees : Talmud.Person → Prop)
    (claim : rises Catalog.job ∧ sees Catalog.job) :
    ¬ (∀ p, rises p → sees p → p ≠ Catalog.job) := by
  exact fun h => h _ claim.1 claim.2 rfl

/-! Job.19.28 Job.19.29 |  | How does the warning about the sword turn the inquiry back on the friends?
The friends are pictured looking for a charge. Job reminds them that wrongful pursuit would itself be answerable to judgment. If pursuit here is wrongful, judging only the person pursued is an incomplete reckoning. -/
theorem pursuers (pursue wrong answerable : Prop)
    (charge : pursue → wrong)
    (judgment : wrong → answerable) : ¬ answerable → ¬ pursue := by
  grind

/-! Job.20.1 Job.20.2 Job.20.3 Job.20.4 Job.20.5 Job.20.6 Job.20.7 Job.20.8 Job.20.9 | zophar naamathites | How does Sophar distinguish height of pride from duration of fame?
The Naamathite grants for the sake of argument a height reaching the clouds, yet describes praise as brief and disappearance as complete. An illustrative profile can reach any proposed height at its first instant and fall to zero at every later instant. -/
theorem shortPraise (fromPeople : Talmud.Person → Catalog.Entry → Prop)
    (voice : fromPeople Catalog.zophar Catalog.naamathites) :
    (∃ p, fromPeople p Catalog.naamathites) ∧ ∀ height : Nat, ∃ praise : Nat → Nat, height < praise 0 ∧ ∀ t, 0 < t → praise t = 0 := by
  refine ⟨⟨_,voice⟩,?_⟩
  intro h
  refine ⟨fun t => if t = 0 then h + 1 else 0,by simp,?_⟩
  intro t ht
  simp [Nat.ne_of_gt ht]

/-! Job.20.10 Job.20.11 Job.20.12 Job.20.13 Job.20.14 Job.20.15 Job.20.16 Job.20.17 Job.20.18 |  | Why can the accumulation of riches leave the children in want?
The speaker pictures wealth as something swallowed and forced back out. The original sweetness becomes poison and the streams of plenty remain inaccessible. If everything swallowed is disgorged, nothing from that sum remains for heirs, whatever its initial size. -/
theorem swallowedRiches (taken returned heirs : Nat)
    (loss : returned = taken)
    (budget : heirs ≤ taken - returned) : heirs = 0 := by
  omega

/-! Job.20.18 Job.20.19 Job.20.20 Job.20.21 Job.20.22 Job.20.23 |  | What is the difference between seizing the house and keeping it?
The offender takes a house built by someone else. Sophar says desire survives the seizure and possession fails. The act of taking guarantees neither satisfaction nor lasting possession. -/
theorem seizedHouse (takes satisfied retains : Nat → Prop)
    (house : ∃ x, takes x ∧ ¬ satisfied x ∧ ¬ retains x) :
    ¬ ∀ x, takes x → satisfied x ∨ retains x := by
  obtain ⟨x,t,s,r⟩ := house
  exact fun h => (h x t).elim s r

/-! Job.20.24 Job.20.25 Job.20.26 Job.20.27 Job.20.28 Job.20.29 |  | Why does escape from the iron weapon give no assurance of safety?
Flight from one weapon exposes the fugitive to a bow of brass. Hidden fire threatens the tent, and heaven and earth expose the offence. A safe refuge would have to avoid the second threat as well as the first. -/
theorem secondWeapon (escapesIron facesBow hides safe exposed : Prop)
    (flight : escapesIron → facesBow)
    (second : facesBow → ¬ safe)
    (revelation : hides → exposed) : escapesIron ∧ hides → ¬ safe ∧ exposed := by
  grind

/-! Job.21.1 Job.21.2 Job.21.3 Job.21.4 Job.21.5 Job.21.6 | job | Which response does Job allow only after he has spoken?
Job asks to be heard, invites a pause of astonishment and allows laughter afterwards. His own memory brings trembling. If mockery precedes completion, it violates the requested order even though laughter has been allowed at a later time. -/
theorem orderOfHearing (finish mock : Talmud.Person → Nat)
    (followsRequest : Prop)
    (request : followsRequest → finish Catalog.job < mock Catalog.job)
    (early : mock Catalog.job ≤ finish Catalog.job) : ¬ followsRequest := by
  exact fun h => Nat.not_lt.mpr early (request h)

/-! Job.21.7 Job.21.8 Job.21.9 Job.21.10 Job.21.11 Job.21.12 Job.21.13 Job.21.14 Job.21.15 Job.21.16 Job.20.4 Job.20.5 Job.20.6 Job.20.7 Job.20.8 Job.20.9 Job.20.10 |  | What evidence does Job set against the picture of a wicked person’s children in want?
Job points to the wicked living long enough to see descendants and grandchildren, with houses secure and herds increasing. He distances himself from their counsel. One such family defeats a universal claim of present destitution without endorsing the family’s choices. -/
theorem families (wicked secure descendants lacks approves : Nat → Prop)
    (caseOne : ∃ p, wicked p ∧ secure p ∧ descendants p ∧ ¬ lacks p ∧ ¬ approves p) :
    ¬ (∀ p, wicked p → lacks p) ∧ ¬ (∀ p, secure p → descendants p → approves p) := by
  obtain ⟨p,w,s,d,n,a⟩ := caseOne
  exact ⟨fun h => n (h _ w),fun h => a (h _ s d)⟩

/-! Job.21.17 Job.21.18 Job.21.19 Job.21.20 Job.21.21 Job.21.22 |  | What difference does it make whether a penalty comes in the parent’s lifetime?
The lamp and flood prompt a question about the frequency of judgment. Job then distinguishes a parent seeing the result from a later penalty on the household. If observation requires being alive, a penalty after death cannot meet the demand that the parent see it. -/
theorem whoseEyes (death reckoning : Nat)
    (sees : Prop)
    (condition : sees → reckoning ≤ death)
    (deferred : death < reckoning) : ¬ sees ∧ 0 < reckoning - death := by
  exact ⟨fun h => Nat.not_le.mpr deferred (condition h),Nat.sub_pos_of_lt deferred⟩

/-! Job.21.23 Job.21.24 Job.21.25 Job.21.26 |  | Can the common grave be used to reconstruct a person’s final circumstances?
One dies prosperous and strong, another bitter and without wealth. They share the same dust. A function of burial alone cannot recover the differing circumstances of the two deaths. -/
theorem sharedDust (grave wealth : Bool → Nat)
    (same : grave true = grave false)
    (different : wealth false < wealth true) :
    ¬ ∃ recover : Nat → Nat, ∀ p, recover (grave p) = wealth p := by
  rintro ⟨f,h⟩
  have e := h true
  rw [same,h false] at e
  exact (Nat.ne_of_lt different) e

/-! Job.21.27 Job.21.28 Job.21.29 Job.21.30 Job.21.31 Job.21.32 Job.21.33 Job.21.34 | cocytus | Why does the appeal to travellers complicate the friends’ question about a vanished house?
Job asks passers-by about a wrongdoer kept for judgment yet taken to a grave. The gravel of Cocytus belongs to the burial image. With countless people before and others following, arrival there is shared. The fate of a house alone cannot establish that the occupant was confronted during life. -/
theorem roadAndGrave (buriedAt : Talmud.Person → Catalog.Entry → Prop)
    (rebuked : Talmud.Person → Prop)
    (account : ∃ p, buriedAt p Catalog.cocytus ∧ ¬ rebuked p) :
    ¬ ∀ p, buriedAt p Catalog.cocytus → rebuked p := by
  obtain ⟨p,b,n⟩ := account
  exact fun h => n (h _ b)

/-! Job.22.1 Job.22.2 Job.22.3 Job.22.4 Job.22.5 Job.22.6 | eliphaz-h0464h teman job | What alternatives must Eliphaz exclude to infer wrongdoing from a reproof?
The Themanite dismisses gain and fear as reasons for divine judgment, then accuses Job of taking pledges and clothing. His inference to guilt requires the added assumption that fear, gain and guilt exhaust the alternatives. It cannot by itself identify the precise offence. -/
theorem thirdIndictment (clan : Talmud.Person → Talmud.Person → Prop)
    (accuses : Talmud.Person → Talmud.Person → Prop)
    (gain fear guilt : Prop)
    (origin : clan Catalog.«eliphaz-h0464h» Catalog.teman)
    (charge : accuses Catalog.«eliphaz-h0464h» Catalog.job)
    (alternatives : accuses Catalog.«eliphaz-h0464h» Catalog.job → gain ∨ fear ∨ guilt)
    (questions : ¬ gain ∧ ¬ fear) :
    guilt ∧ ∃ p, clan p Catalog.teman ∧ accuses p Catalog.job := by
  exact ⟨by grind,_,origin,charge⟩

/-! Job.22.6 Job.22.7 Job.22.8 Job.22.9 Job.22.10 Job.22.11 Job.31.16 Job.31.17 Job.31.18 Job.31.19 Job.31.20 Job.31.21 Job.31.22 |  | Which part of the accusation about neglect can Job’s later account answer directly?
Eliphaz accuses Job of sending widows away and mistreating orphans. Job later denies neglecting the same people. If both reports concern the same acts in the same period, they cannot both be accurate even if both agree that neglect is wrong. -/
theorem disputedPremise (neglect chargeTrue defenceTrue : Prop)
    (claim : chargeTrue → neglect)
    (reply : defenceTrue → ¬ neglect) : ¬ (chargeTrue ∧ defenceTrue) := by
  grind

/-! Job.22.12 Job.22.13 Job.22.14 Job.23.8 Job.23.9 Job.23.10 | job | Does the difficulty of seeing through clouds work in both directions?
Eliphaz attributes to Job the thought that a distant God cannot see human affairs. Job later says that he cannot see God but God knows his path. That pairing directly defeats symmetry of knowledge. -/
theorem mist (seesGod pathKnown : Talmud.Person → Prop)
    (search : ¬ seesGod Catalog.job)
    (reply : pathKnown Catalog.job) : ¬ ∀ x, ¬ seesGod x → ¬ pathKnown x := by
  exact fun rule => rule _ search reply

/-! Job.22.15 Job.22.16 Job.22.17 Job.22.18 Job.22.19 Job.22.20 Job.21.14 Job.21.15 Job.21.16 |  | How can the opponents repeat the same words of refusal and draw different conclusions?
Both speeches describe people who tell God to depart while enjoying goods. Eliphaz adds a flood and the destruction of what remains. Prosperity observed at one time and a later ruin are compatible. Neither observation fixes the length of the interval. -/
theorem sameRefusal (prosper ruined : Nat → Prop)
    (now later : Nat)
    (goods : prosper now)
    (flood : ruined later)
    (order : now < later) : ∃ t u, prosper t ∧ ruined u ∧ t ≠ u := by
  exact ⟨_,_,goods,flood,Nat.ne_of_lt order⟩

/-! Job.22.21 Job.22.22 Job.22.23 Job.22.24 Job.22.25 Job.28.16 | ophir india | What happens to the name Ophir in the two English gold comparisons?
The Hebrew directory associates Ophir with both passages. Douay speaks of torrents of gold in the first and names India in the second. The index can retain the shorter list of explicit English place names without merging the two place keys. The two numbers below are chapter numbers. -/
theorem twoGoldReadings (hebrew douay : Nat → Catalog.Entry → Prop)
    (stream : hebrew 22 Catalog.ophir)
    (comparison : hebrew 28 Catalog.ophir)
    (colour : douay 28 Catalog.india)
    (unnamed : ¬ douay 22 Catalog.ophir) :
    (Catalog.ophir ≠ Catalog.india) ∧ (∃ p, hebrew 22 p ∧ hebrew 28 p ∧ ¬ douay 22 p) ∧ (∃ q, douay 28 q) := by
  exact ⟨by decide,⟨_,stream,comparison,unnamed⟩,_,colour⟩

/-! Job.22.21 Job.22.22 Job.22.23 Job.22.24 Job.22.25 Job.22.26 Job.22.27 Job.22.28 Job.22.29 Job.22.30 |  | What leads from accepting instruction to the promised hearing of prayer?
The counsel begins with submission and receiving the law. Return is followed by restoration, confidence before God and confidence in prayer. Under the proposed sequence, a return that produced no hearing would be a counterexample to at least one link. -/
theorem conditionalPeace (submits receives returns restored confident heard : Prop)
    (first : submits → receives → returns)
    (second : returns → restored)
    (third : restored → confident)
    (last : confident → heard) : submits ∧ receives → restored ∧ heard := by
  grind

/-! Job.22.28 Job.22.29 Job.22.30 |  | How can a person be both humbled and raised to glory?
The speaker describes humiliation before elevation and also connects bowed eyes with rescue. With the two stages ordered, being low at the earlier time cannot rule out honour at the later one. -/
theorem bowedEyes (low honoured : Nat → Prop)
    (early late : Nat)
    (humble : low early)
    (elevated : honoured late)
    (order : early < late) : ¬ ∀ t, low t → ∀ u, t < u → ¬ honoured u := by
  exact fun h => h _ humble _ order elevated

/-! Job.23.1 Job.23.2 Job.23.3 Job.23.4 Job.23.5 Job.23.6 Job.23.7 | job | Why does Job ask for an equitable hearing instead of a contest of strength?
He wants to present his case and understand the answer. An overwhelming display of strength would prevent the exchange. If his petition is granted as requested, both a reply and an opportunity to understand it are required. -/
theorem petitionAtTheThrone (petition hears understands overwhelmed : Talmud.Person → Prop)
    (request : petition Catalog.job → hears Catalog.job ∧ understands Catalog.job)
    (force : overwhelmed Catalog.job → ¬ understands Catalog.job) :
    petition Catalog.job → hears Catalog.job ∧ ¬ overwhelmed Catalog.job := by
  grind

/-! Job.23.8 Job.23.9 Job.23.10 Job.23.11 Job.23.12 |  | What does Job rule out by looking east, west, left and right?
Each direction in the stated search fails to disclose the one he seeks. He goes on to claim that his own way is known and tested like gold. Exhausting these four searches settles only the result for that list. -/
theorem fourDirections (finds : String → Prop)
    (e : ¬ finds "east")
    (w : ¬ finds "west")
    (l : ¬ finds "left")
    (r : ¬ finds "right") : ¬ ∃ d ∈ ["east","west","left","right"], finds d := by
  simp
  grind

/-! Job.23.11 Job.23.12 Job.23.13 Job.23.14 Job.23.15 Job.23.16 Job.23.17 |  | Can Job’s terror be explained simply as an admission that he left the way?
He claims to have kept the commandments yet says the unalterable purpose of God troubles him. If both claims are accepted, fear alone is insufficient evidence of departure. The model concerns the consistency of his testimony. -/
theorem fidelityAndFear (kept afraid left : Prop)
    (conduct : kept)
    (troubled : afraid)
    (path : kept → ¬ left) : ¬ (afraid → left) := by
  grind

/-! Job.24.1 Job.24.2 Job.24.3 Job.24.4 Job.24.5 Job.24.6 |  | Which transfers of property can occur without a corresponding right to it?
Job lists moved boundaries, stolen flocks, an orphan’s ass and a widow’s ox held in pledge. Reaping another’s field gives a concrete example in which control of produce is insufficient to show ownership. -/
theorem landmarks (harvests owns : Nat → Nat → Prop)
    (field : ∃ p f, harvests p f ∧ ¬ owns p f) : ¬ ∀ p f, harvests p f → owns p f := by
  obtain ⟨p,f,h,n⟩ := field
  exact fun rule => n (rule _ _ h)

/-! Job.24.7 Job.24.8 Job.24.9 Job.24.10 Job.24.11 Job.24.12 |  | What do the wet worker and the thirsty worker have in common?
One person is exposed to mountain showers without covering. Another treads a press yet goes thirsty. The two cases distinguish contact with a liquid from access to shelter or drink. Neither person needs to be identified with the other. -/
theorem thirstAtThePress (wet sheltered treads drinks : Nat → Prop)
    (rain : ∃ p, wet p ∧ ¬ sheltered p)
    (press : ∃ q, treads q ∧ ¬ drinks q) :
    ¬ (∀ p, wet p → sheltered p) ∧ ¬ (∀ p, treads p → drinks p) := by
  obtain ⟨p,w,n⟩ := rain
  obtain ⟨q,t,m⟩ := press
  exact ⟨fun h => n (h _ w),fun h => m (h _ t)⟩

/-! Job.24.13 Job.24.14 Job.24.15 Job.24.16 Job.24.17 |  | Why does the arrival of morning have the effect of darkness for the intruder?
Darkness is used to avoid witnesses, and the thief prepares by day to enter by night. If concealment is needed and daylight defeats concealment, an unexpected dawn removes a necessary condition for the plan. -/
theorem coverOfDarkness (dawn concealed succeeds : Prop)
    (need : succeeds → concealed)
    (light : dawn → ¬ concealed) : succeeds → ¬ dawn := by
  grind

/-! Job.24.18 Job.24.19 Job.24.20 Job.24.21 Job.24.22 Job.24.23 Job.24.24 |  | Does a delay in judgment show that the wrongdoer has escaped notice?
The speech moves from water and violent heat to the unfruitful tree and a short-lived rise. It describes an interval available for repentance while the person remains under observation. The interval can be misused, so its existence proves neither amendment nor invisibility. -/
theorem timeForRepentance (delay seen proud repents : Prop)
    (opportunity : delay ∧ seen)
    (response : proud)
    (misuse : proud → ¬ repents) : ¬ (delay → ¬ seen) ∧ ¬ (delay → repents) := by
  grind

/-! Job.24.23 Job.24.24 Job.24.25 Job.21.7 Job.21.8 Job.21.9 Job.21.10 Job.21.11 Job.21.12 Job.21.13 |  | How could the friends challenge Job’s account of temporary success?
Job expressly invites them to show a false statement. A prediction of eventual decline can stand beside earlier prosperity. Refuting the earlier claim would require showing that the alleged prosperity never occurred during the period in question. -/
theorem howLong (wealthy : Nat → Prop)
    (now finish : Nat)
    (earlier : now < finish)
    (report : wealthy now)
    (later : ¬ wealthy finish) : ¬ (∀ t, t < finish → ¬ wealthy t) ∧ ¬ (∀ t, wealthy t) := by
  exact ⟨fun h => h _ earlier report,fun h => later (h _)⟩

/-! Job.25.1 Job.25.2 Job.25.3 Job.25.4 Job.25.5 Job.25.6 Job.15.14 Job.15.15 Job.15.16 | eliphaz-h0464h bildad shuhites | Which two friends argue from the heavens to the standing of mortals?
Eliphaz invokes the heavens and Baldad the moon and stars. Each uses a comparison with human purity. Their use of the same form of argument cannot identify them as the same speaker. The Suhite designation accompanies Baldad’s reply. -/
theorem twoSpeakers (appeals : Talmud.Person → Prop)
    (belongs : Talmud.Person → Catalog.Entry → Prop)
    (one : appeals Catalog.«eliphaz-h0464h»)
    (two : appeals Catalog.bildad)
    (origin : belongs Catalog.bildad Catalog.shuhites) :
    ∃ p q, p ≠ q ∧ appeals p ∧ appeals q ∧ belongs q Catalog.shuhites := by
  exact ⟨Catalog.«eliphaz-h0464h»,Catalog.bildad,by decide,one,two,origin⟩

/-! Job.25.2 Job.25.3 Job.25.4 Job.25.5 Job.25.6 |  | How can the stars receive light yet fail the comparison with purity?
Baldad extends divine light to everyone and still denies that the stars are pure in God’s sight. On this contrast, receiving light and being judged pure must be kept distinct in the argument. -/
theorem underTheLight (lit pure : Nat → Prop)
    (reach : ∀ x, lit x)
    (stars : ∃ x, ¬ pure x) : ¬ ∀ x, lit x → pure x := by
  obtain ⟨x,n⟩ := stars
  exact fun h => n (h x (reach x))

/-! Job.26.1 Job.26.2 Job.26.3 Job.26.4 | job | How does Job ask that the value of the counsel be tested?
He asks whom it helped, whether a weak arm was raised and who actually needed instruction. If useful advice must meet a need or supply help, an answer that does neither fails his test even if it sounds wise. -/
theorem usefulAid (helps addressesNeed useful : Talmud.Person → Prop)
    (test : useful Catalog.job → helps Catalog.job ∨ addressesNeed Catalog.job) :
    ¬ helps Catalog.job ∧ ¬ addressesNeed Catalog.job → ¬ useful Catalog.job := by
  grind

/-! Job.26.5 Job.26.6 Job.26.7 Job.26.8 Job.26.9 Job.26.10 |  | How does a covered throne coexist with the claim that the depths lie open?
Job describes the waters held in clouds, darkness exposed to God and a throne clouded from view. What is hidden from a human observer may be visible to another, and the two objects need not even coincide. The observations do not imply a contradiction. -/
theorem hiddenAndExposed (visible : Bool → String → Prop)
    (deep : visible true "depths")
    (cloud : ¬ visible false "throne") : ¬ (∀ a b x y, visible a x → visible b y) := by
  exact fun all => cloud (all _ _ _ _ deep)

/-! Job.26.8 Job.26.9 Job.26.10 Job.26.11 Job.26.12 Job.26.13 Job.26.14 |  | Does the account of the waters and heavens claim to exhaust the subject?
The bound waters, trembling pillars, gathered seas and winding serpent form a partial account. The final contrast is between a small drop of speech and thunder. Knowing that list cannot amount to knowing every work if even one further work remains unheard. -/
theorem dropAndThunder (known work : String → Prop)
    (sea : known "seas" ∧ work "seas")
    (part : ∃ x, work x ∧ ¬ known x) : ∃ x, x ≠ "seas" ∧ work x ∧ ¬ known x := by
  obtain ⟨x,w,n⟩ := part
  exact ⟨x,fun e => n (e.symm ▸ sea.1),w,n⟩

/-! Job.27.1 Job.27.2 Job.27.3 Job.27.4 Job.27.5 Job.27.6 | job | How long does Job bind himself to refuse false speech?
The oath extends over every moment in which he has breath. Its setting is continuing bitterness. A proposed lie while still living would break the temporal scope of his promise regardless of how long the dispute has gone on. -/
theorem remainingBreath (breath lies : Talmud.Person → Nat → Prop)
    (oath : ∀ t, breath Catalog.job t → ¬ lies Catalog.job t) :
    ¬ ∃ t, breath Catalog.job t ∧ lies Catalog.job t := by
  exact fun ⟨t,b,l⟩ => oath t b l

/-! Job.27.7 Job.27.8 Job.27.9 Job.27.10 Job.27.11 Job.27.12 |  | Why does a cry in distress not answer the question about calling at all times?
The speech asks whether the hypocrite’s appeal will be heard and whether he delights in God continually. One cry, however urgent, cannot supply the universal claim about his practice. A history with one cry and one silence is sufficient. -/
theorem constantPrayer : ∃ calls : Nat → Prop, calls 1 ∧ ¬ calls 0 ∧ ¬ (∀ t, calls t) := by
  exact ⟨fun t => t = 1,rfl,by decide,fun h => (by decide : (0 : Nat) ≠ 1) (h 0)⟩

/-! Job.27.13 Job.27.14 Job.27.15 Job.27.16 Job.27.17 |  | Who actually uses the stores amassed by the violent person?
The speech pictures many descendants who go hungry, garments worn by the just and silver divided by the innocent. If two recipients divide all the silver, the collector’s remaining amount from that store is zero even if it was large. -/
theorem inheritance (store first second : Nat)
    (division : store = first + second)
    (large : 0 < store) : store - first - second = 0 ∧ (0 < first ∨ 0 < second) := by
  omega

/-! Job.27.18 Job.27.19 Job.27.20 Job.27.21 Job.27.22 Job.27.23 |  | Why does the comparison with a temporary booth precede the night storm?
The house has the fragility of a watchman’s shelter. The rich person opens his eyes to nothing, and water, tempest and wind mark the loss of place. If the storm takes the whole remaining store, whatever was present before sleep cannot be counted as retained. -/
theorem booth (before lost after : Nat)
    (whole : lost = before)
    (account : after = before - lost) : after = 0 ∧ (0 < before → after < before) := by
  omega

/-! Job.28.1 Job.28.2 Job.28.3 Job.28.4 Job.28.5 Job.28.6 Job.28.9 Job.28.10 Job.28.11 |  | How can the same ground give bread and reveal stones and gold?
The poem moves from ordinary use of the surface to a search below, through darkness, streambeds and rock. A plot that bears a crop and contains ore at a greater depth refutes a rule assigning it a single use. The two resources occupy different levels. -/
theorem ore (bread gold : Nat → Prop)
    (surface depth : Nat)
    (crop : bread surface)
    (mine : gold depth)
    (lower : surface < depth) : ∃ a b, a ≠ b ∧ bread a ∧ gold b := by
  exact ⟨_,_,Nat.ne_of_lt lower,crop,mine⟩

/-! Job.28.7 Job.28.8 Job.28.9 Job.28.10 Job.28.11 Job.28.12 Job.28.13 Job.28.14 Job.28.20 Job.28.21 Job.28.22 |  | Does superior skill at finding hidden things locate wisdom?
The bird and lioness miss the path, while the miner brings secrets to light. The depth and the sea disclaim wisdom, and even death reports only hearing of it. One successful search for ore therefore cannot justify a rule of success for every hidden object. -/
theorem unseenPath (hidden found : String → Prop)
    (ore : hidden "ore" ∧ found "ore")
    (wisdom : hidden "wisdom" ∧ ¬ found "wisdom") :
    ¬ ∀ x y, hidden x → hidden y → found x → found y := by
  exact fun h => wisdom.2 (h _ _ ore.1 wisdom.1 ore.2)

/-! Job.28.15 Job.28.16 Job.28.17 Job.28.18 Job.28.19 | india cush | Which goods remain inadequate as a price even when the place names change across witnesses?
Douay places the colours of India beside precious stones and later gives the topaz of Ethiopia. The directory records Cush for Ethiopia. Neither high valuation suffices for the proposed exchange. This rules out an equal exchange even when a buyer can choose either regional luxury. -/
theorem priceList (equalsWisdom : Catalog.Entry → Prop)
    (dyes : ¬ equalsWisdom Catalog.india)
    (topaz : ¬ equalsWisdom Catalog.cush) :
    ¬ ∃ place ∈ [Catalog.india,Catalog.cush], equalsWisdom place := by
  simp
  exact ⟨dyes,topaz⟩

/-! Job.28.20 Job.28.21 Job.28.22 Job.28.23 Job.28.24 Job.28.25 Job.28.26 Job.28.27 Job.28.28 |  | What distinct answers are given to the question about wisdom’s location?
The inventor of the measures of wind and water knows wisdom’s way. The instruction to people identifies wisdom with fear of the Lord and understanding with turning from evil. Practising both yields the two human descriptions without requiring possession of the cosmic measurements. -/
theorem twoAnswers (reverence departs wise understands : Prop)
    (word : wise ↔ reverence)
    (conduct : understands ↔ departs) : wise ∧ understands ↔ reverence ∧ departs := by
  exact and_congr word conduct

end Bible.JobReplies
