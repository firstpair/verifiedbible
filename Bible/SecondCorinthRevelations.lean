import Bible.Catalog

namespace Bible.SecondCorinthRevelations

/-! 2Co.12.1 2Co.12.2 2Co.12.3 2Co.12.4 | man-third-heaven jesus | Which two quantities belong to different parts of the account?
The writer introduces revelations, describes a man in Christ, and locates the experience more than fourteen years before the report. The third heaven supplies a position in the description. The elapsed years and the ordinal have different functions. On a scale of whole numbered years with strict inequality the least possible elapsed value is fifteen. -/
theorem third (inChrist : Talmud.Person → Talmud.Person → Prop)
    (years level : Talmud.Person → Nat)
    (subject : inChrist Catalog.«man-third-heaven» Catalog.jesus)
    (time : 14 < years Catalog.«man-third-heaven»)
    (destination : level Catalog.«man-third-heaven» = 3) :
    inChrist Catalog.«man-third-heaven» Catalog.jesus ∧ 15 ≤ years Catalog.«man-third-heaven» ∧ level Catalog.«man-third-heaven» = 3 := by
  exact ⟨subject,by omega,destination⟩

/-! 2Co.12.2 2Co.12.3 2Co.12.4 | man-third-heaven paradise-nt | What remains undecided when the experience is affirmed?
The two formulations repeat the speaker's lack of knowledge about being in or out of the body. The report of being caught up to paradise stays fixed. Giving both possible modes the same destination tests precisely what the destination alone can tell us, leaving the speaker's disclaimer intact. -/
theorem unknown (caughtUp : Talmud.Person → Catalog.Entry → Prop)
    (report : caughtUp Catalog.«man-third-heaven» Catalog.«paradise-nt») :
    ∃ possible : Bool → Prop, possible true ∧ possible false ∧ (∀ m, possible m → caughtUp Catalog.«man-third-heaven» Catalog.«paradise-nt») ∧ ¬ (∃ b, ∀ m, possible m → m = b) := by
  refine ⟨fun _ => True,trivial,trivial,fun _ _ => report,?_⟩
  rintro ⟨b,h⟩
  exact Bool.noConfusion ((h true trivial).trans (h false trivial).symm)

/-! 2Co.12.4 2Co.12.5 Luk.23.43 Rev.2.7 | jesus robber-paradise paradise-nt man-third-heaven | Which place entry is common to three very different descriptions?
Luke reports Jesus promising the condemned man that he will be with him. Paul describes someone caught up and hearing words he may not utter. Revelation locates the tree of life in paradise. The same place key joins the three passages without equating the condemned man with the person described in this letter. -/
theorem paradise (promise : Talmud.Person → Talmud.Person → Catalog.Entry)
    (destination : Talmud.Person → Catalog.Entry)
    (tree : Catalog.Entry → Prop)
    (first : promise Catalog.jesus Catalog.«robber-paradise» = Catalog.«paradise-nt»)
    (second : destination Catalog.«man-third-heaven» = Catalog.«paradise-nt»)
    (third : tree Catalog.«paradise-nt») :
    promise Catalog.jesus Catalog.«robber-paradise» = destination Catalog.«man-third-heaven» ∧ tree (destination Catalog.«man-third-heaven») := by
  rw [first,second]
  exact ⟨rfl,third⟩

/-! 2Co.12.5 2Co.12.6 2Co.12.7 | satan | Why can truthful reporting still be limited?
The writer says that if he boasted he would tell the truth, yet he refrains to avoid an estimate beyond what people see and hear. He also mentions a messenger of Satan in connection with avoiding exaltation. A report may be true and yet be withheld under this stated restraint. No diagnosis of the affliction is inferred. -/
theorem restraint (truthful beyondObserved withheld : Prop)
    (messengerOf : Catalog.Entry → Prop)
    (possible : truthful ∧ beyondObserved)
    (limit : beyondObserved → withheld)
    (affliction : messengerOf Catalog.satan) :
    messengerOf Catalog.satan ∧ ¬ (truthful → ¬ withheld) := by
  grind

/-! 2Co.12.7 2Co.12.8 2Co.12.9 2Co.12.10 | jesus | Is the content of the answer the same as the content of the three requests?
The prayer asks for departure of the affliction. The answer concerns sufficiency of grace and power in weakness. A report of three requests and the promised power of Christ is consistent, on its own, with either outcome concerning removal. The proof separates what is said in the answer from what was asked. -/
theorem threeRequests (requests : Nat)
    (powerOf : Talmud.Person → Prop)
    (count : requests = 3)
    (answer : powerOf Catalog.jesus) :
    ∃ compatible : Bool → Prop, (∀ removed, compatible removed ↔ requests = 3 ∧ powerOf Catalog.jesus) ∧ compatible false ∧ compatible true := by
  exact ⟨fun _ => requests = 3 ∧ powerOf Catalog.jesus,fun _ => Iff.rfl,⟨count,answer⟩,count,answer⟩

/-! 2Co.12.11 2Co.12.12 2Co.12.13 |  | Does refusing support show that the readers lacked apostolic signs?
Paul reports patience, signs, wonders and mighty deeds among the readers. He ironically asks pardon for the difference that he did not burden them. The reported signs therefore occur together with the absence of such a charge, contradicting a supposed necessary connection. -/
theorem signs (signs wonders powers charged : Prop)
    (report : signs ∧ wonders ∧ powers)
    (exceptional : ¬ charged) : ¬ (signs ∧ wonders ∧ powers → charged) := by
  exact fun h => exceptional (h report)

/-! 2Co.12.13 2Co.12.14 2Co.12.15 |  | What does being ready a third time count?
Paul again promises not to burden the readers, distinguishing his concern for them from their possessions. The text gives a third occasion of readiness. If only readiness is counted, the first two preparations could have led to different numbers of completed visits. This example does not choose between histories. -/
theorem thirdPlan (ready : Nat)
    (third : ready = 3) : ∃ a b : Nat, a < b ∧ a < ready ∧ b < ready ∧ b = 2 := by
  exact ⟨1,2,by decide,by omega,by omega,rfl⟩

/-! 2Co.12.16 2Co.12.17 2Co.12.18 | titus brother-with-titus | How does the question about Titus test the suspicion of indirect gain?
Having denied being a burden, Paul voices the charge of guile and asks whether anyone sent by him took advantage. He names Titus and mentions one brother. Under the negative answer for the whole mission, neither can have done so. The brother need not be identified with either description in chapter 8. -/
theorem messengers (sent exploited : Talmud.Person → Prop)
    (mission : sent Catalog.titus ∧ sent Catalog.«brother-with-titus»)
    (answer : ¬ ∃ p, sent p ∧ exploited p) :
    ¬ exploited Catalog.titus ∧ ¬ exploited Catalog.«brother-with-titus» := by
  exact ⟨fun h => answer ⟨_,mission.1,h⟩,fun h => answer ⟨_,mission.2,h⟩⟩

/-! 2Co.12.19 2Co.12.20 2Co.12.21 | jesus | Does the list of feared disorders certify that the visit has already disclosed them?
Paul describes his purpose as building up the readers in Christ and anticipates a visit at which he might find contention and other disorders or have to mourn. Counting the eight named fears gives no report of their occurrence at the visit. A possible arrival with none found tests that distinction. -/
theorem arrival (speaksIn : Talmud.Person → Prop)
    (setting : speaksIn Catalog.jesus) :
    let feared := ["contentions","envyings","animosities","dissensions","detractions","whisperings","swellings","seditions"]
  speaksIn Catalog.jesus ∧ feared.length = 8 ∧ ∃ found : List String, ∀ x ∈ feared, x ∉ found := by
  exact ⟨setting,by decide,[],fun _ _ => List.not_mem_nil⟩

end Bible.SecondCorinthRevelations
