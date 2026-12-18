namespace Bible.GalatiansReadings

/-! Gal.1.1 Gal.1.2 Gal.1.3 Gal.1.4 Gal.1.5 | paul galatia jesus | Who commissions the writer to the churches of Galatia?
Paul distinguishes the divine commission from human appointment. His greeting invokes the Father and the Son who gave himself for deliverance. -/
theorem commission (human divine : Prop) (denial : ¬human) (call : divine) : ¬(divine → human) := by exact fun claim => denial (claim call)

/-! Gal.1.6 Gal.1.7 | jesus | Does calling the message another gospel concede its authenticity?
Paul describes the rival teaching as a distortion. Given a unique gospel, a different message cannot be a second genuine one. -/
theorem rival (Message : Type) (gospel rivalMessage : Message) (genuine : Message → Prop) (unique : ∀ m, genuine m → m = gospel) (different : rivalMessage ≠ gospel) : ¬genuine rivalMessage := by exact fun h => different (unique rivalMessage h)

/-! Gal.1.11 Gal.1.12 Gal.1.13 Gal.1.14 Gal.1.15 Gal.1.16 | paul jesus gentile judaism | What changed for the former persecutor?
Paul attributes his preaching to revelation. His former zeal and persecution supply a counterexample to excluding every former persecutor from preaching. -/
theorem reversal (Person : Type) (persecuted preaches : Person → Prop) (paul : Person) (past : persecuted paul) (present : preaches paul) : ¬(∀ p, persecuted p → ¬preaches p) := by exact fun ban => ban paul past present

/-! Gal.1.17 Gal.1.18 Gal.1.19 Gal.1.20 | paul arabia damascus jerusalem peter james-g2385i | Which apostles could Paul have seen on his first visit?
After Arabia and Damascus, Paul reports fifteen days with Peter after three years. His exception for James leaves no third apostle in the account. -/
theorem visit (Person : Type) (peter james visitor : Person) (seen : Person → Prop) (report : ∀ p, seen p → p = peter ∨ p = james) (other : visitor ≠ peter) (alsoOther : visitor ≠ james) : ¬seen visitor := by exact fun h => (report visitor h).elim other alsoOther

/-! Gal.1.21 Gal.1.22 Gal.1.23 Gal.1.24 | paul syria cilicia judea | Did the churches need to recognize Paul by sight?
During his journey to Syria and Cilicia the churches of Judea heard of his reversal and glorified God without knowing his face. -/
theorem report (recognized heard praised : Prop) (unknown : ¬recognized) (news : heard) (response : heard → praised) : praised ∧ ¬recognized := by exact ⟨response news, unknown⟩

/-! Gal.2.1 | paul jerusalem barnabas titus | Who accompanied Paul on his return after fourteen years?
Barnabas and Titus are named. Their presence gives a lower bound without making the travelling party exhaustive. -/
theorem companions (Person : Type) (travels : Person → Prop) (barnabas titus : Person) (b : travels barnabas) (t : travels titus) (distinct : barnabas ≠ titus) : ∃ x y, travels x ∧ travels y ∧ x ≠ y := by exact ⟨barnabas, titus, b, t, distinct⟩

/-! Gal.2.6 Gal.2.7 Gal.2.8 Gal.2.9 Gal.2.10 | paul peter james-g2385i john-g2491h barnabas gentile | Does the division of work require two sources of authority?
James, Cephas and John extend fellowship to Paul and Barnabas and ask them to remember the poor. The one who works in Peter also works in Paul despite their different audiences. -/
theorem missions (Source : Type) (toGentiles toCircumcision common : Source) (paul : toGentiles = common) (peter : toCircumcision = common) : toGentiles = toCircumcision := by exact paul.trans peter.symm

/-! Gal.2.15 Gal.2.16 | jesus gentile | Does Paul exempt those born Jews from his conclusion?
The denial of justification by works applies to all flesh. Restricting the domain to those born Jews cannot produce an exception. -/
theorem noException (Person : Type) (jew byWorks : Person → Prop) (none : ∀ p, ¬byWorks p) : ¬(∃ p, jew p ∧ byWorks p) := by rintro ⟨p, _, h⟩; exact none p h

/-! Gal.2.19 Gal.2.20 | paul jesus | Does death to the law end Paul’s bodily life?
Paul says he has died to the law and still lives in the flesh by faith. Those descriptions can apply to one person. -/
theorem life (deadToLaw livesInFlesh byFaith : Prop) (death : deadToLaw) (present : livesInFlesh ∧ byFaith) : ¬(deadToLaw → ¬livesInFlesh) := by exact fun claim => claim death present.1

/-! Gal.3.1 Gal.3.2 | galatia jesus | What alternatives does Paul put to the Galatians?
After recalling the public portrayal of Christ crucified, Paul asks how they received the Spirit. With only works or hearing by faith in view, excluding works leaves hearing. -/
theorem hearing (works faith : Prop) (options : works ∨ faith) (excluded : ¬works) : faith := by exact options.resolve_left excluded

/-! Gal.3.10 |  | How many breaches suffice to fail the requirement to keep everything?
One missed command refutes universal observance and brings the stated curse into the argument. -/
theorem breach (Command : Type) (kept : Command → Prop) (curse : Prop) (rule : (¬∀ c, kept c) → curse) (c : Command) (missed : ¬kept c) : curse := by exact rule (fun allKept => missed (allKept c))

/-! Gal.3.13 Gal.3.14 | jesus abraham gentile | Whom is redemption meant to reach?
Paul connects the curse borne on the tree with redemption, the blessing of Abraham reaching the Gentiles and the promised Spirit received through faith. The implications model his stated purpose. -/
theorem blessing (redeemed blessingReachesGentiles faith promisedSpirit : Prop) (purpose : redeemed → blessingReachesGentiles) (promise : blessingReachesGentiles → faith → promisedSpirit) (r : redeemed) (f : faith) : promisedSpirit := by exact promise (purpose r) f

/-! Gal.3.20 |  | Can mediation between parties be reduced to one party?
Paul contrasts a mediator’s plurality of parties with the oneness of God. The count here concerns parties to mediation. -/
theorem mediator (parties : Nat) (plural : 2 ≤ parties) : parties ≠ 1 := by omega

/-! Gal.4.1 Gal.4.2 Gal.4.3 |  | Can an heir own the estate and still be under tutors?
Before the father’s date the heir remains under tutors. Ownership alone therefore fails to establish present independence. -/
theorem tutors (now appointed : Nat) (owner supervised : Prop) (estate : owner) (rule : now < appointed → supervised) (early : now < appointed) : owner ∧ supervised := by exact ⟨estate, rule early⟩

/-! Gal.4.4 Gal.4.5 | jesus | Why is the Son sent under the law?
At the fulness of time the sending leads to redemption of those under the law so that they may receive adoption. -/
theorem adoption (sent redeemed adopted : Prop) (mission : sent → redeemed) (purpose : redeemed → adopted) (arrival : sent) : adopted := by exact purpose (mission arrival)

/-! Gal.4.8 Gal.4.9 |  | Why does Paul call renewed service a return?
Former bondage and a proposal to serve the same powers again bracket the change from ignorance to being known by God. -/
theorem returnToService (Power : Type) (formerly proposed : Power → Prop) (elements : Power) (past : formerly elements) (againServing : proposed elements) : ∃ x, formerly x ∧ proposed x := by exact ⟨elements, past, againServing⟩

/-! Gal.4.13 Gal.4.14 | paul jesus | Did the illness force rejection of the messenger?
The Galatians welcomed Paul during his infirmity. That reception contradicts the proposed necessity of rejection. -/
theorem welcome (ill rejected : Prop) (weakness : ill) (welcomed : ¬rejected) : ¬(ill → rejected) := by exact fun necessity => welcomed (necessity weakness)

/-! Gal.4.17 Gal.4.18 | paul | When should zeal for good continue?
Paul rejects the attempt to win exclusive allegiance and commends zeal for good even in his absence. -/
theorem zeal (Time : Type) (present zealous : Time → Prop) (always : ∀ t, zealous t) (t : Time) (absent : ¬present t) : ¬(∀ s, zealous s → present s) := by exact fun onlyPresent => absent (onlyPresent t (always t))

/-! Gal.4.21 Gal.4.22 Gal.4.23 Gal.4.24 Gal.4.25 Gal.4.26 | abraham hagar sinai arabia jerusalem | Can the two Jerusalems occupy the same place in the allegory?
The bondwoman is associated with Sinai in Arabia and with the present Jerusalem. The Jerusalem above is free. Opposite conditions distinguish their roles in Paul’s reading. -/
theorem cities (City : Type) (present above : City) (bound : City → Prop) (bondage : bound present) (freedom : ¬bound above) : present ≠ above := by intro same; rw [same] at bondage; exact freedom bondage

/-! Gal.4.27 Gal.4.28 Gal.4.29 | isaac | What does the comparison of children establish?
The quotation gives more children to the desolate woman. Paul likens his readers to Isaac, a child of promise, and compares the persecution then and now. The inequality alone guarantees at least one child. -/
theorem children (desolate married : Nat) (more : married < desolate) : 0 < desolate := by omega

/-! Gal.4.31 Gal.5.1 | jesus | What would taking up the yoke again undo?
Paul moves from the freedom of the children to the command to stand fast. On his terms a return to bondage violates that command. -/
theorem stand (steadfast underYoke : Prop) (command : steadfast → ¬underYoke) (returning : underYoke) : ¬steadfast := by exact fun h => command h returning

/-! Gal.5.5 Gal.5.6 | jesus | Does circumcision change the test of faith working through charity?
In waiting for justice the operative criterion is the same on either side of the distinction. -/
theorem criterion (counts : Bool → Prop) (activeFaith : Prop) (rule : ∀ status, counts status ↔ activeFaith) : counts true ↔ counts false := by exact (rule true).trans (rule false).symm

/-! Gal.5.7 Gal.5.8 Gal.5.9 |  | What does the image of leaven add to the interrupted race?
A small beginning can affect the whole lump. If every part is affected, no untouched portion can be set aside. -/
theorem leaven (Part : Type) (affected : Part → Prop) (whole : ∀ p, affected p) : ¬(∃ p, ¬affected p) := by rintro ⟨p, n⟩; exact n (whole p)

/-! Gal.5.10 Gal.5.11 Gal.5.12 | paul | Does judgment depend on identifying the troubler first?
Paul expresses confidence in the readers while assigning judgment to whoever troubles them. Even an unnamed troubler falls under that statement. -/
theorem troubler (Person : Type) (troubles judged : Person → Prop) (rule : ∀ p, troubles p → judged p) (someone : ∃ p, troubles p) : ∃ p, judged p := by obtain ⟨p, h⟩ := someone; exact ⟨p, rule p h⟩

def works : List String := ["fornication", "uncleanness", "immodesty", "luxury", "idolatry", "witchcrafts", "enmities", "contentions", "emulations", "wraths", "quarrels", "dissensions", "sects", "envies", "murders", "drunkenness", "revellings"]

def fruit : List String := ["charity", "joy", "peace", "patience", "benignity", "goodness", "longanimity", "mildness", "faith", "modesty", "continency", "chastity"]

/-! Gal.5.19 Gal.5.20 Gal.5.21 |  | Is the warning limited to a closed list of offences?
The Douay text names seventeen works before adding similar conduct. The count checks the named examples only. -/
theorem examples : works.length = 17 ∧ works.Nodup := by decide

/-! Gal.5.22 Gal.5.23 |  | Which fruits appear in the Douay list?
Twelve distinct terms run from charity to chastity. None repeats a term from the preceding list of works. -/
theorem fruits : fruit.length = 12 ∧ fruit.Nodup ∧ (fruit.filter (fun x => works.contains x)) = [] := by decide

/-! Gal.5.24 Gal.5.25 Gal.5.26 | jesus | What follows from walking in the Spirit?
Those belonging to Christ have crucified the flesh. The closing injunction excludes both provocation and envy, so either defeats compliance. -/
theorem conduct (provokes envies : Prop) (failure : provokes ∨ envies) : ¬(¬provokes ∧ ¬envies) := by exact fun h => failure.elim h.1 h.2

/-! Gal.6.6 Gal.6.7 Gal.6.8 |  | What harvest belongs to each sowing?
After urging support for the teacher, Paul contrasts corruption and everlasting life. The two sowings cannot give the same harvest if those outcomes differ. -/
theorem harvest (Outcome : Type) (reap : Bool → Outcome) (corruption life : Outcome) (flesh : reap false = corruption) (spirit : reap true = life) (distinct : corruption ≠ life) : reap false ≠ reap true := by rw [flesh, spirit]; exact distinct

/-! Gal.6.11 Gal.6.12 Gal.6.13 Gal.6.14 | paul jesus | Does demanding circumcision establish observance of the law?
In his handwritten appeal Paul describes advocates who press the demand while failing to keep the law. He contrasts their boast with his own in the cross. -/
theorem boast (Person : Type) (demands keeps : Person → Prop) (exampleGiven : ∃ p, demands p ∧ ¬keeps p) : ¬(∀ p, demands p → keeps p) := by obtain ⟨p, h, n⟩ := exampleGiven; exact fun rule => n (rule p h)

/-! Gal.6.15 Gal.6.16 | jesus israel | Who receives the paired wish of peace and mercy?
The rule turns on the new creation. Paul invokes both peace and mercy on those who follow it and on the Israel of God. -/
theorem peace (Person : Type) (follows peaceGiven mercy : Person → Prop) (wish : ∀ p, follows p → peaceGiven p ∧ mercy p) (p : Person) (h : follows p) : mercy p ∧ peaceGiven p := by exact And.symm (wish p h)

/-! Gal.6.17 Gal.6.18 | paul jesus | What reason accompanies the appeal to end the trouble?
Paul points to the marks he bears before asking grace for the brethren. Treating his appeal as a duty leaves no permission to trouble him further. -/
theorem marks (marked troublePermitted : Prop) (appeal : marked → ¬troublePermitted) (evidence : marked) : ¬troublePermitted := by exact appeal evidence

end Bible.GalatiansReadings
