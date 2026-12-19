import Bible.Catalog
import Bible.Galatians
import Bible.GalatiansReadings

namespace Bible.GalatianWitnesses

/-! Gal.1.1 Gal.1.2 Gal.1.3 Gal.1.4 Gal.1.5 Gal.1.10 Gal.1.11 Gal.1.12 | paul jesus galatia | Which source of authority connects the opening greeting with Paul’s account of the message?
Paul names Jesus as the source of his commission and addresses the churches of Galatia. The later denial of human transmission parallels the denial of appointment by men. The service test also excludes treating pleasing men as the governing aim. -/
theorem commission (sentBy serves : Talmud.Person → Talmud.Person → Prop)
    (writes : Talmud.Person → Catalog.Entry → Prop)
    (human pleasing : Prop)
    (greeting : sentBy Catalog.paul Catalog.jesus ∧ writes Catalog.paul Catalog.galatia)
    (denial : ¬human)
    (service : serves Catalog.paul Catalog.jesus)
    (test : pleasing → ¬serves Catalog.paul Catalog.jesus) :
    writes Catalog.paul Catalog.galatia ∧ ¬(sentBy Catalog.paul Catalog.jesus → human) ∧ ¬pleasing := by
  exact ⟨greeting.2,GalatiansReadings.commission _ _ denial greeting.1,Galatians.service _ _ test service⟩

/-! Gal.1.1 Gal.1.6 Gal.1.7 Gal.1.8 Gal.1.9 | jesus paul | Can a message different from the gospel of Jesus acquire authenticity through the standing of its messenger?
The first test concerns identity of the message, while the repeated warning covers even the writers themselves. Applying both to Paul shows that his own standing could supply no exemption under the hypothetical. -/
theorem secondGospel (gospel : Talmud.Person → Nat)
    (claim : Talmud.Person → Nat)
    (genuine : Nat → Prop)
    (warning : Talmud.Person → Prop)
    (unique : ∀ m, genuine m → m = gospel Catalog.jesus)
    (rule : ∀ p, claim p ≠ gospel Catalog.jesus → warning p) :
    claim Catalog.paul ≠ gospel Catalog.jesus → ¬genuine (claim Catalog.paul) ∧ warning Catalog.paul := by
  intro d
  exact ⟨GalatiansReadings.rival Nat _ _ genuine unique d,rule _ d⟩

/-! Gal.1.1 Gal.1.11 Gal.1.12 Gal.1.13 Gal.1.14 Gal.1.15 Gal.1.16 | paul judaism jesus gentile | Who is both the former persecutor and a preacher among Gentiles?
Paul recalls his conduct in Judaism and says that the disclosure of the Son led him to preach among the Gentiles. Applying the reversal argument to this named speaker refutes an exclusion using a person’s earlier conduct alone. -/
theorem change (formerReligion : Talmud.Person → Catalog.Entry → Prop)
    (revelation : Talmud.Person → Talmud.Person → Prop)
    (persecuted : Talmud.Person → Prop)
    (preaches : Talmud.Person → Catalog.Entry → Prop)
    (past : formerReligion Catalog.paul Catalog.judaism ∧ persecuted Catalog.paul)
    (called : revelation Catalog.paul Catalog.jesus)
    (mission : revelation Catalog.paul Catalog.jesus → preaches Catalog.paul Catalog.gentile) :
    formerReligion Catalog.paul Catalog.judaism ∧ ¬∀ p, persecuted p → ¬preaches p Catalog.gentile := by
  exact ⟨past.1,GalatiansReadings.reversal Talmud.Person persecuted (fun p => preaches p Catalog.gentile) Catalog.paul past.2 (mission called)⟩

/-! Gal.1.1 Gal.1.17 Gal.1.18 Gal.1.19 Gal.1.20 | paul arabia damascus jerusalem peter james-g2385i | What limits does Paul put on the itinerary and the apostles seen in Jerusalem?
The reported sequence is Arabia, a return to Damascus, then Jerusalem after three years. Paul stays fifteen days with Peter. Under his exception for James, any apostle distinct from both is excluded from the reported encounters on this visit. -/
theorem firstVisit (travel : Talmud.Person → List Catalog.Entry)
    (route : travel Catalog.paul = [Catalog.arabia,Catalog.damascus,Catalog.jerusalem])
    (days : Talmud.Person → Talmud.Person → Nat)
    (stay : days Catalog.paul Catalog.peter = 15)
    (seen : Talmud.Person → Prop)
    (report : ∀ p, seen p → p = Catalog.peter ∨ p = Catalog.«james-g2385i») :
    (travel Catalog.paul).getLast? = some Catalog.jerusalem ∧ days Catalog.paul Catalog.peter > 14 ∧
    ∀ p, p ≠ Catalog.peter → p ≠ Catalog.«james-g2385i» → ¬seen p := by
  rw [route,stay]
  exact ⟨rfl,by decide,fun p => GalatiansReadings.visit Talmud.Person _ _ p seen report⟩

/-! Gal.1.1 Gal.1.21 Gal.1.22 Gal.1.23 Gal.1.24 | paul syria cilicia judea jesus | Which churches heard the news without recognizing Paul by sight?
Paul reports going to Syria and Cilicia. The churches of Judea in Jesus heard about him and glorified God, though he remained personally unknown to them. This is a counterexample to treating face recognition as necessary to respond to news. -/
theorem heardWithoutSeeing (route : Talmud.Person → List Catalog.Entry)
    (travel : route Catalog.paul = [Catalog.syria,Catalog.cilicia])
    (churches : Catalog.Entry → Talmud.Person → Prop)
    (setting : churches Catalog.judea Catalog.jesus)
    (seen heard : Catalog.Entry → Talmud.Person → Prop)
    (praised : Catalog.Entry → Prop)
    (unknown : ¬seen Catalog.judea Catalog.paul)
    (news : heard Catalog.judea Catalog.paul)
    (response : heard Catalog.judea Catalog.paul → praised Catalog.judea) :
    (route Catalog.paul).Nodup ∧ churches Catalog.judea Catalog.jesus ∧ praised Catalog.judea ∧ ¬seen Catalog.judea Catalog.paul := by
  exact ⟨by rw [travel]; decide,setting,GalatiansReadings.report _ _ _ unknown news response⟩

/-! Gal.2.1 Gal.2.2 Gal.2.3 Gal.2.4 Gal.2.5 | barnabas titus jerusalem gentile jesus | What does the return to Jerusalem show about consulting and yielding?
Barnabas and Titus are named together on the return. The private presentation concerns the message preached among the Gentiles. Titus remained free of the compulsion in question. The consultation and the liberty described in Jesus are therefore compatible in the report. -/
theorem returnParty (travel : Talmud.Person → Catalog.Entry → Prop)
    (company : ∀ p ∈ [Catalog.barnabas,Catalog.titus], travel p Catalog.jerusalem)
    (presentedFor : Catalog.Entry → Prop)
    (consult : presentedFor Catalog.gentile)
    (compelled libertyIn : Talmud.Person → Prop)
    (free : ¬compelled Catalog.titus)
    (ground : libertyIn Catalog.jesus) :
    (∃ p q, travel p Catalog.jerusalem ∧ travel q Catalog.jerusalem ∧ p ≠ q) ∧
    libertyIn Catalog.jesus ∧ ¬(presentedFor Catalog.gentile → compelled Catalog.titus) := by
  exact ⟨GalatiansReadings.companions Talmud.Person (fun p => travel p Catalog.jerusalem) Catalog.barnabas Catalog.titus
    (company _ (by decide)) (company _ (by decide)) (by decide),ground,Galatians.conference _ _ consult free⟩

/-! Gal.1.1 Gal.2.6 Gal.2.7 Gal.2.8 Gal.2.9 Gal.2.10 | paul peter gentile james-g2385i john-g2491h barnabas | How are the two missions and the five named participants distinguished?
Peter and Paul are credited with different missions from a common source. James, Cephas and John extend fellowship to Paul and Barnabas. The two lists make five distinct names. The common source does not erase the different audiences. -/
theorem rightHands (sourceOf : Talmud.Person → Nat)
    (common : Nat)
    (missions : sourceOf Catalog.paul = common ∧ sourceOf Catalog.peter = common)
    (sentTo : Talmud.Person → Catalog.Entry → Prop)
    (audience : sentTo Catalog.paul Catalog.gentile)
    (offered received : List Talmud.Person)
    (pillars : offered = [Catalog.«james-g2385i»,Catalog.peter,Catalog.«john-g2491h»])
    (delegates : received = [Catalog.paul,Catalog.barnabas]) :
    sourceOf Catalog.paul = sourceOf Catalog.peter ∧ sentTo Catalog.paul Catalog.gentile ∧
    (offered ++ received).Nodup ∧ (offered ++ received).length = 5 := by
  rw [pillars,delegates]
  exact ⟨GalatiansReadings.missions Nat _ _ _ missions.1 missions.2,audience,by decide,rfl⟩

/-! Gal.2.11 Gal.2.12 Gal.2.13 Gal.2.14 Gal.2.15 | james-g2385i peter antioch judah barnabas gentile | Whose change of practice at Antioch affects Barnabas?
Paul names Peter as withdrawing after the arrival of people associated with James. The preceding meals were with Gentiles, and the group following the change includes other Jews. Under Paul’s consistency test, the reported practice conflicts with compelling Gentiles to adopt Jewish practice. -/
theorem withdrawal (withdraws : Talmud.Person → Catalog.Entry → Prop)
    (fromJames follows : Talmud.Person → Prop)
    (meals demands : Talmud.Person → Catalog.Entry → Prop)
    (group : Talmud.Person → Prop)
    (arrival : fromJames Catalog.«james-g2385i»)
    (change : fromJames Catalog.«james-g2385i» → withdraws Catalog.peter Catalog.antioch)
    (effect : withdraws Catalog.peter Catalog.antioch → group Catalog.judah ∧ follows Catalog.barnabas)
    (prior : meals Catalog.peter Catalog.gentile)
    (test : meals Catalog.peter Catalog.gentile → ¬demands Catalog.peter Catalog.gentile) :
    group Catalog.judah ∧ follows Catalog.barnabas ∧ ¬demands Catalog.peter Catalog.gentile := by
  have w := change arrival
  exact ⟨(effect w).1,Galatians.antioch _ _ _ _ (fun h => (effect h).2) test w prior⟩

/-! Gal.2.16 Gal.2.17 Gal.2.18 Gal.2.19 Gal.2.20 Gal.2.21 | jesus | Can being dead to the law mean the writer no longer lives in the flesh?
Paul holds both that he has died to the law and that he lives in the flesh by faith in Jesus. He also rejects the implication that Jesus died in vain. Applying the alternatives of his justification argument leaves faith and rules out a merely bodily reading of the first death. -/
theorem lawAndLife (law deadToLaw lives : Prop)
    (faithIn diedInVain : Talmud.Person → Prop)
    (choice : law ∨ faithIn Catalog.jesus)
    (cost : law → diedInVain Catalog.jesus)
    (exclusion : ¬diedInVain Catalog.jesus)
    (past : deadToLaw)
    (present : lives) : faithIn Catalog.jesus ∧ ¬law ∧ ¬(deadToLaw → ¬lives) := by
  have f := Galatians.justification _ _ _ choice cost exclusion
  exact ⟨f,fun l => exclusion (cost l),GalatiansReadings.life _ _ _ past ⟨present,f⟩⟩

/-! Gal.3.1 Gal.3.2 Gal.3.3 Gal.3.4 Gal.3.5 Gal.3.6 Gal.3.7 Gal.3.8 Gal.3.9 Gal.3.13 Gal.3.14 Gen.12.3 Gen.15.6 | jesus galatia abraham gentile | How do the Galatians’ hearing and Abraham’s blessing meet in the Gentile mission?
Jesus is proclaimed crucified to the Galatians. Given the letter’s alternatives for reception of the Spirit, their answer about hearing gives faith. Applying the two predicates used of Abraham’s children then gives a blessing in the same example. The mission to the Gentiles supplies its setting. -/
theorem reportedBlessing (proclaimed : Talmud.Person → Catalog.Entry → Prop)
    (message : proclaimed Catalog.jesus Catalog.galatia)
    (works : Prop)
    (faith : Catalog.Entry → Prop)
    (choice : works ∨ faith Catalog.galatia)
    (excluded : ¬works)
    (children blessed : Catalog.Entry → Talmud.Person → Prop)
    (kin : ∀ g, faith g → children g Catalog.abraham)
    (promise : ∀ g, faith g → blessed g Catalog.abraham)
    (reaches : Talmud.Person → Catalog.Entry → Prop)
    (mission : reaches Catalog.jesus Catalog.gentile) :
    proclaimed Catalog.jesus Catalog.galatia ∧ reaches Catalog.jesus Catalog.gentile ∧ children Catalog.galatia Catalog.abraham ∧ blessed Catalog.galatia Catalog.abraham := by
  have f := GalatiansReadings.hearing _ _ choice excluded
  exact ⟨message,mission,Galatians.blessing faith (fun g => children g Catalog.abraham) (fun g => blessed g Catalog.abraham) kin promise _ f⟩

/-! Gal.3.15 Gal.3.16 Gal.3.17 Gal.3.18 Gal.3.21 Gal.3.22 Gal.3.23 Gal.3.24 | abraham jesus | What does the 430-year argument exclude for the promise to Abraham?
The letter interprets the seed as Christ. Its stated interval puts the law after the promise. Given the legal analogy for an already confirmed disposition, the later provision cannot annul it. This applies the interval lemma to the particular promise and supplies no absolute calendar date. -/
theorem priorPromise (promise : Talmud.Person → Nat)
    (law : Nat)
    (seed : Talmud.Person → Talmud.Person)
    (interpretation : seed Catalog.abraham = Catalog.jesus)
    (confirmed cancelled : Talmud.Person → Prop)
    (gap : law = promise Catalog.abraham + 430)
    (sealed : confirmed Catalog.abraham)
    (principle : ∀ p, confirmed p → promise p < law → ¬cancelled p) :
    seed Catalog.abraham = Catalog.jesus ∧ promise Catalog.abraham < law ∧ ¬cancelled Catalog.abraham := by
  exact ⟨interpretation,Galatians.interval _ _ _ _ gap sealed (principle _)⟩

/-! Gal.3.24 Gal.3.25 Gal.3.26 Gal.3.27 Gal.3.28 Gal.3.29 Gal.4.1 Gal.4.2 Gal.4.3 Gal.4.4 Gal.4.5 Gal.4.6 Gal.4.7 | jesus abraham judah greeks-nt | What application does the letter’s argument make to the Jew and the Greek?
The text links baptism into Jesus with putting him on and belonging to him with Abraham’s seed and inheritance. Applying the same conditions to both sides of the contrast gives both inheritances. The collective name Jew is indexed by Judah and Greek by the group called Greeks. -/
theorem baptizedHeirs (baptized belongs heirs : (Sum Talmud.Person Catalog.Entry) → Talmud.Person → Prop)
    (union : ∀ g, baptized g Catalog.jesus → belongs g Catalog.jesus)
    (inheritance : ∀ g, belongs g Catalog.jesus → heirs g Catalog.abraham) :
    baptized (.inl Catalog.judah) Catalog.jesus → baptized (.inr Catalog.«greeks-nt») Catalog.jesus →
    heirs (.inl Catalog.judah) Catalog.abraham ∧ heirs (.inr Catalog.«greeks-nt») Catalog.abraham := by
  exact fun j g => ⟨inheritance _ (union _ j),inheritance _ (union _ g)⟩

/-! Gal.4.12 Gal.4.13 Gal.4.14 Gal.4.15 Gal.4.16 Gal.4.17 Gal.4.18 Gal.4.19 Gal.4.20 | jesus | Did the bodily weakness of the preacher prevent the welcome compared to receiving Jesus?
The account emphasizes weakness and a welcome nevertheless. Paul contrasts the earlier response with his present concern until Christ is formed in the hearers. The earlier response alone suffices to disprove inevitable rejection on account of illness. -/
theorem receivedDespiteIllness (ill rejected : Prop)
    (receivedAs wantsFormed : Talmud.Person → Prop)
    (weakness : ill)
    (welcome : receivedAs Catalog.jesus)
    (meaning : receivedAs Catalog.jesus → ¬rejected)
    (wish : wantsFormed Catalog.jesus) : wantsFormed Catalog.jesus ∧ ¬(ill → rejected) := by
  exact ⟨wish,GalatiansReadings.welcome _ _ weakness (meaning welcome)⟩

/-! Gal.4.21 Gal.4.22 Gal.4.23 Gal.4.24 Gal.4.25 Gal.4.26 Gal.4.27 Gal.4.28 Gal.4.29 Gal.4.30 Gal.4.31 Gal.5.1 Gen.16.15 Gen.21.2 Gen.21.3 | abraham isaac hagar sinai arabia jerusalem jesus | Can the present and the upper Jerusalem be merged within the allegory?
The argument speaks of Abraham, Hagar and the child of promise, Isaac. It associates Hagar with Sinai in Arabia. It then opposes bondage in the present Jerusalem to freedom in the one above. Distinguishing those two uses of one city name gives a difference of roles without proposing a second earthly location. -/
theorem twoCities (parent : Talmud.Person → Talmud.Person → Prop)
    (son : parent Catalog.abraham Catalog.isaac)
    (figure : Talmud.Person → Catalog.Entry → Prop)
    (place : Catalog.Entry → Catalog.Entry → Prop)
    (reading : figure Catalog.hagar Catalog.sinai ∧ place Catalog.sinai Catalog.arabia)
    (present upper : Nat)
    (named : Nat → Catalog.Entry → Prop)
    (cities : named present Catalog.jerusalem ∧ named upper Catalog.jerusalem)
    (bound : Nat → Prop)
    (contrast : bound present ∧ ¬bound upper)
    (freedBy : Talmud.Person → Prop)
    (freedom : freedBy Catalog.jesus) :
    parent Catalog.abraham Catalog.isaac ∧ (∃ m, figure Catalog.hagar m ∧ place m Catalog.arabia) ∧ freedBy Catalog.jesus ∧
    (∃ x y, x ≠ y ∧ named x Catalog.jerusalem ∧ named y Catalog.jerusalem) := by
  exact ⟨son,⟨Catalog.sinai,reading⟩,freedom,present,upper,
    GalatiansReadings.cities Nat _ _ bound contrast.1 contrast.2,cities⟩

/-! Gal.5.2 Gal.5.3 Gal.5.4 Gal.5.5 Gal.5.6 Gal.5.24 | paul jesus | How can Paul’s warning about obligation be kept distinct from the criterion of active faith?
Paul warns about undertaking circumcision on the terms under discussion and incurring responsibility for the entire law. He separately names faith working through love as what counts in Jesus. Under the latter test the two physical statuses yield the same criterion. This does not turn either status alone into a sufficient condition. -/
theorem criterion (speaks : Talmud.Person → Prop)
    (writer : speaks Catalog.paul)
    (accept bound : Prop)
    (benefit : Talmud.Person → Prop)
    (warning : accept → ¬benefit Catalog.jesus)
    (debt : accept → bound)
    (counts : Talmud.Person → Bool → Prop)
    (activeFaith : Prop)
    (rule : ∀ s, counts Catalog.jesus s ↔ activeFaith) :
    speaks Catalog.paul ∧ (accept → bound ∧ ¬benefit Catalog.jesus) ∧ (counts Catalog.jesus true ↔ counts Catalog.jesus false) := by
  exact ⟨writer,Galatians.obligation _ _ _ warning debt,GalatiansReadings.criterion _ _ rule⟩

/-! Gal.6.1 Gal.6.2 Gal.6.3 Gal.6.4 Gal.6.5 | jesus | Does bearing another’s burden remove one’s own responsibility?
The paragraph calls for mutual help under the law of Christ and says each will bear a personal burden. An instance of support accompanied by personal responsibility defeats a rule that taking on the first releases the helper from the second. -/
theorem burdens (helps : Nat → Nat → Prop)
    (responsible : Nat → Prop)
    (fulfils : Nat → Talmud.Person → Prop)
    (service : ∀ p q, helps p q → fulfils p Catalog.jesus)
    (own : ∀ p, responsible p) :
    ∀ a b, helps a b → fulfils a Catalog.jesus ∧ responsible a ∧ ¬(helps a b → ¬responsible a) := by
  exact fun a b h => ⟨service a b h,own a,fun release => release h (own a)⟩

/-! Gal.6.11 Gal.6.12 Gal.6.13 Gal.6.14 Gal.6.15 Gal.6.16 Gal.6.17 Gal.6.18 | israel jesus | How does the close apply the new creation criterion to the blessing and the marks?
The writer contrasts avoiding persecution for the cross with boasting in the cross of Jesus. He wishes peace and mercy upon those who follow the rule and names the Israel of God. His reference to bearing the marks of Jesus grounds a separate appeal to be spared trouble. -/
theorem closingRule (follows peace mercy : Talmud.Person → Prop)
    (wish : ∀ p, follows p → peace p ∧ mercy p)
    (israelNamed : peace Catalog.israel ∧ mercy Catalog.israel)
    (marks : Talmud.Person → Prop)
    (trouble : Prop)
    (appeal : marks Catalog.jesus → ¬trouble)
    (evidence : marks Catalog.jesus) :
    (∀ p, follows p → mercy p ∧ peace p) ∧ mercy Catalog.israel ∧ peace Catalog.israel ∧ ¬trouble := by
  exact ⟨GalatiansReadings.peace Talmud.Person _ _ _ wish,israelNamed.2,israelNamed.1,GalatiansReadings.marks _ _ appeal evidence⟩

end Bible.GalatianWitnesses
