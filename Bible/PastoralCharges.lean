import Bible.Catalog

namespace Bible.PastoralCharges

-- What a bishop must be, and must not be (Titus 1:7–8).
def mustNot : List String := ["proud", "subject to anger", "given to wine", "a striker", "greedy of filthy lucre"]
def must : List String := ["given to hospitality", "gentle", "sober", "just", "holy", "continent"]

/-! Tit.1.1 Tit.1.2 Tit.1.3 Tit.1.4 | paul jesus titus | How does Paul distinguish the time of the promise from its proclamation to Titus?
The promise concerning eternal life precedes the times of the world. Its public manifestation in the preaching entrusted to Paul comes later. Paul addresses Titus as a son in their common faith and calls himself an apostle of Jesus. -/
theorem lieth (promise beginning preaching : Nat)
    (before : promise < beginning)
    (inTime : beginning ≤ preaching)
    (apostle : Talmud.Person → Talmud.Person → Prop)
    (called : apostle Catalog.paul Catalog.jesus)
    (addresses : Talmud.Person → Talmud.Person → Nat → Prop)
    (letter : addresses Catalog.paul Catalog.titus preaching) :
    apostle Catalog.paul Catalog.jesus ∧ ∃ t, promise < t ∧ addresses Catalog.paul Catalog.titus t := by
  exact ⟨called,preaching,Nat.lt_of_lt_of_le before inTime,letter⟩

/-! Tit.1.4 Tit.1.5 Tit.1.6 Tit.1.7 Tit.1.8 Tit.1.9 | titus caphtor | Would a candidate’s hospitality by itself meet the charge given to Titus in Crete?
The lists distinguish five prohibitions and six required traits. An otherwise hospitable candidate who is a striker fails the first list. That conclusion uses one disqualifying item and makes no claim that the lists exhaust the duties of an overseer. -/
theorem bishop (appointed : Talmud.Person → Catalog.Entry → Nat → Prop)
    (has : Nat → String → Prop)
    (rule : ∀ n, appointed Catalog.titus Catalog.caphtor n → (∀ x ∈ mustNot, ¬has n x) ∧ (∀ x ∈ must, has n x)) :
    mustNot.length = 5 ∧ must.length = 6 ∧
    (∀ n, appointed Catalog.titus Catalog.caphtor n → has n "given to hospitality") ∧
    (∀ n, has n "a striker" → ¬appointed Catalog.titus Catalog.caphtor n) := by
  exact ⟨rfl,rfl,fun n a => (rule n a).2 _ (by decide),
    fun n strike a => (rule n a).1 _ (by decide) strike⟩

/-! Tit.1.10 Tit.1.11 Tit.1.12 Tit.1.13 Tit.1.14 Tit.1.15 Tit.1.16 | caphtor judah | Does the profession of knowing God rule out denial in one’s actions?
The passage quotes a Cretan voice and warns against Jewish fables. These are references in the argument, without a premise about the character of everyone in a group. The example of a profession contradicted by conduct defeats an inference from the words alone. -/
theorem clean (quoted : Catalog.Entry → Prop)
    (warnedAbout : Talmud.Person → Prop)
    (setting : quoted Catalog.caphtor ∧ warnedAbout Catalog.judah)
    (says deniesByWorks : Nat → Prop)
    (conflict : ∃ n, says n ∧ deniesByWorks n) :
    quoted Catalog.caphtor ∧ warnedAbout Catalog.judah ∧ ¬∀ n, says n → ¬deniesByWorks n := by
  obtain ⟨n,words,deeds⟩ := conflict
  exact ⟨setting.1,setting.2,fun rule => rule n words deeds⟩

/-! Tit.1.4 Tit.2.1 Tit.2.2 Tit.2.3 Tit.2.4 Tit.2.5 Tit.2.6 Tit.2.7 Tit.2.8 | titus | How does Titus’s example answer the objection of an opponent?
The instruction brings conduct, integrity in teaching and sound speech together. Treat their combination as sufficient to leave the opponent with no ground for blame. A valid objection therefore shows that at least one of the three conditions failed. -/
theorem example_ (works integrity sound blame : Talmud.Person → Prop)
    (aim : ∀ p, works p → integrity p → sound p → ¬blame p) :
    blame Catalog.titus → ¬(works Catalog.titus ∧ integrity Catalog.titus ∧ sound Catalog.titus) := by
  exact fun b h => aim _ h.1 h.2.1 h.2.2 b

/-! Tit.2.9 Tit.2.10 Tit.2.11 Tit.2.12 Tit.2.13 Tit.2.14 Tit.2.15 | jesus | How do the three descriptions of life in the present relate to the hope of Christ’s coming?
The instructions about grace give three positive descriptions after the two renunciations. The expectation of Jesus accompanies those descriptions. Under this reading, dropping justice prevents fulfillment of the whole instruction even while the hope remains. -/
theorem threeWays (hope : Talmud.Person → Prop)
    (practices : String → Prop)
    (life : Prop)
    (rule : life ↔ hope Catalog.jesus ∧ ∀ w ∈ ["soberly","justly","godly"], practices w) :
    (life → hope Catalog.jesus ∧ practices "justly" ∧ practices "godly") ∧
    (¬practices "justly" → ¬life) := by
  have both : life → hope Catalog.jesus ∧ practices "justly" ∧ practices "godly" := by
    intro h
    obtain ⟨expect,all⟩ := rule.mp h
    exact ⟨expect,all _ (by decide),all _ (by decide)⟩
  exact ⟨both,fun gap h => gap (both h).2.1⟩

/-! Tit.3.1 Tit.3.2 Tit.3.3 Tit.3.4 Tit.3.5 Tit.3.6 Tit.3.7 Tit.3.8 | jesus | What connects the laver of regeneration with the hope of an inheritance?
The writer attributes salvation to mercy and speaks of renewal poured out through Jesus. The argument distinguishes a basis in prior works from the call to good works later in the chapter. Justification by grace leads to the hope of being heirs. -/
theorem mercy (savedByWorks mercy washed renewed justified heirs : Prop)
    (through : Talmud.Person → Prop)
    (ground : mercy ∧ ¬savedByWorks)
    (gift : mercy → washed ∧ renewed ∧ through Catalog.jesus)
    (grace : washed → renewed → justified)
    (hope : justified → heirs) :
    ¬savedByWorks ∧ washed ∧ through Catalog.jesus ∧ heirs := by
  obtain ⟨w,r,j⟩ := gift ground.1
  exact ⟨ground.2,w,j,hope (grace w r)⟩

/-! Tit.3.8 Tit.3.9 Tit.3.10 Tit.3.11 |  | At which point is the instruction to avoid the person triggered?
Two ordered admonitions precede the action. At a time after only the first one, the specified sequence is incomplete. The statement does not prescribe the interval between the warnings. -/
theorem twoAdmonitions (first second action : Nat)
    (order : first < second)
    (timing : second < action) :
    first + 2 ≤ action ∧ ∀ t, first ≤ t → t < second → t ≠ action := by
  constructor
  · omega
  · intro t _ _; omega

/-! Tit.3.12 Tit.3.13 Tit.3.14 Tit.3.15 | artemas nicopolis tychicus zenas apollos | Does Paul require both replacements before the journey to Nicopolis?
Either Artemas or Tychicus can be sent before the request to come to Nicopolis takes effect. Zenas and Apollo are both to be helped on their way. The choice in the first instruction does not carry over to the second. -/
theorem nicopolis (sent forward : Talmud.Person → Prop)
    (go : Catalog.Entry → Prop)
    (first : sent Catalog.artemas → go Catalog.nicopolis)
    (second : sent Catalog.tychicus → go Catalog.nicopolis)
    (care : forward Catalog.zenas ∧ forward Catalog.apollos) :
    sent Catalog.artemas ∨ sent Catalog.tychicus → go Catalog.nicopolis ∧ forward Catalog.zenas ∧ forward Catalog.apollos := by
  exact fun h => ⟨h.elim first second,care⟩

/-! 2Th.1.1 2Th.1.2 2Th.1.3 2Th.1.4 | paul silas timothy thessalonica jesus | Which three senders give thanks for the growing faith at Thessalonica?
Paul, Sylvanus and Timothy address the church in the Lord Jesus. The reported growth of faith and abundance of love give the grounds for thanksgiving. The same grounds apply to each of the three senders. -/
theorem growing (senders : List Talmud.Person)
    (letter : senders = [Catalog.paul,Catalog.silas,Catalog.timothy])
    (faith : Catalog.Entry → Nat → Nat)
    (thenTime now : Nat)
    (grew : faith Catalog.thessalonica thenTime < faith Catalog.thessalonica now)
    (love : Catalog.Entry → Prop)
    (abounds : love Catalog.thessalonica)
    (thanks : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (reason : ∀ p ∈ senders, faith Catalog.thessalonica thenTime < faith Catalog.thessalonica now → love Catalog.thessalonica → thanks p Catalog.jesus Catalog.thessalonica) :
    senders.length = 3 ∧ thanks Catalog.paul Catalog.jesus Catalog.thessalonica ∧
    thanks Catalog.silas Catalog.jesus Catalog.thessalonica ∧ thanks Catalog.timothy Catalog.jesus Catalog.thessalonica := by
  rw [letter] at reason ⊢
  exact ⟨rfl,reason _ (by decide) grew abounds,reason _ (by decide) grew abounds,reason _ (by decide) grew abounds⟩

/-! 2Th.1.5 2Th.1.6 2Th.1.7 2Th.1.8 2Th.1.9 2Th.1.10 | jesus | How do the two outcomes at the revelation of Jesus differ?
The passage promises relief to those under pressure and tribulation to those inflicting it. With these outcomes distinguished at the same event, the roles described cannot be interchanged in this pair. -/
theorem repay (result : Talmud.Person → Nat → String)
    (oppressor sufferer : Nat)
    (reversal : result Catalog.jesus oppressor = "tribulation")
    (relief : result Catalog.jesus sufferer = "rest") :
    oppressor ≠ sufferer ∧ result Catalog.jesus oppressor ≠ result Catalog.jesus sufferer := by
  have different : result Catalog.jesus oppressor ≠ result Catalog.jesus sufferer := by rw [reversal,relief]; decide
  exact ⟨fun h => different (congrArg _ h),different⟩

/-! 2Th.1.11 2Th.1.12 | jesus | What is the twofold aim of the prayer about vocation?
The prayer asks for worthiness and fulfillment of the work of faith, with glorification in both directions as its purpose. The implication concerns the aims of the prayer. It does not assert that the things requested have already happened. -/
theorem worthy (asks : String → Prop)
    (asksForGloryInPeople asksForGloryInChrist : Talmud.Person → Prop)
    (requests : ∀ x ∈ ["worthy of calling","work of faith"], asks x)
    (purpose : asks "worthy of calling" → asks "work of faith" → asksForGloryInPeople Catalog.jesus ∧ asksForGloryInChrist Catalog.jesus) :
    asksForGloryInPeople Catalog.jesus ∧ asksForGloryInChrist Catalog.jesus := by
  exact purpose (requests _ (by decide)) (requests _ (by decide))

/-! 2Th.2.1 2Th.2.2 2Th.2.3 2Th.2.4 2Th.2.5 | jesus | Can the report of the day already being at hand stand if either sign is missing?
The appeal invokes the coming of Jesus and the gathering to him. The revolt and the revelation of the man of sin are both necessary preliminaries in this reading. The pair gives no date for the coming. -/
theorem revoltFirst (dayOf : Talmud.Person → Nat → Prop)
    (revolt disclosure : Nat)
    (signs : ∀ t, dayOf Catalog.jesus t → revolt < t ∧ disclosure < t) :
    ∀ t, t ≤ revolt ∨ t ≤ disclosure → ¬dayOf Catalog.jesus t := by
  intro t early h
  obtain ⟨a,b⟩ := signs t h
  omega

/-! 2Th.2.6 2Th.2.7 2Th.2.8 2Th.2.9 2Th.2.10 2Th.2.11 | satan jesus | Does the activity of iniquity place the revelation of the wicked one in the present?
The mystery already works while the restrainer still holds. Removal precedes disclosure. The lying wonders are attributed to Satan and the destruction to Jesus. The sequence leaves the restrainer unnamed. -/
theorem withheld (now removed revealed : Nat)
    (active : Nat → Prop)
    (already : active now)
    (holds : now < removed)
    (order : removed < revealed)
    (wonders : Catalog.Entry → Nat → Prop)
    (destroys : Talmud.Person → Nat → Prop)
    (coming : wonders Catalog.satan revealed)
    (endOfWicked : destroys Catalog.jesus revealed) :
    active now ∧ ∃ t, now < t ∧ wonders Catalog.satan t ∧ destroys Catalog.jesus t := by
  exact ⟨already,revealed,Nat.lt_trans holds order,coming,endOfWicked⟩

/-! 2Th.2.12 2Th.2.13 2Th.2.14 2Th.2.15 2Th.2.16 | jesus | Can a rule to retain the traditions learned by either means be divided into two duties?
The exhortation follows the call to share the glory of Jesus. A single instruction covering oral teaching and the letter entails each duty separately. Conversely the two duties cover any teaching received through either channel, including teaching received through both. -/
theorem traditions (called : Talmud.Person → Prop)
    (word epistle hold : Nat → Prop) :
    (called Catalog.jesus → ∀ n, word n ∨ epistle n → hold n) ↔
    (called Catalog.jesus → ∀ n, word n → hold n) ∧ (called Catalog.jesus → ∀ n, epistle n → hold n) := by
  exact ⟨fun f => ⟨fun c n w => f c n (.inl w),fun c n e => f c n (.inr e)⟩,
    fun h c n a => a.elim (h.1 c n) (h.2 c n)⟩

/-! 2Th.3.1 2Th.3.2 2Th.3.3 2Th.3.4 2Th.3.5 | jesus | Does human unbelief cancel the promise of protection or the request for patience?
The writers report that faith is not universal. They ground their confidence in God’s faithfulness and ask that hearts be directed into the patience of Christ. In this argument those two claims coexist with human unbelief. -/
theorem faithful (believes : Nat → Prop)
    (someLack : ¬∀ n, believes n)
    (faithfulGod strength protection : Prop)
    (ground : faithfulGod)
    (promise : faithfulGod → strength ∧ protection)
    (prayForPatience : Talmud.Person → Prop)
    (petition : prayForPatience Catalog.jesus) :
    (∃ n, ¬believes n) ∧ strength ∧ protection ∧ prayForPatience Catalog.jesus := by
  exact ⟨Classical.byContradiction (fun no => someLack (fun n => Classical.byContradiction (fun h => no ⟨n,h⟩))),
    (promise ground).1,(promise ground).2,petition⟩

/-! 2Th.3.6 2Th.3.7 2Th.3.8 2Th.3.9 2Th.3.10 2Th.3.11 2Th.3.12 | jesus | What can be inferred from permission to eat under the instruction about work?
The charge made in Jesus’ name concerns a refusal to work. Under that rule permission excludes refusal. The implication leaves open the case of a person who is willing but unable to work, and says nothing about the sufficiency of willingness alone. -/
theorem noWorkNoBread (charge : Talmud.Person → Prop)
    (refuses mayEat : Nat → Prop)
    (rule : charge Catalog.jesus → ∀ n, refuses n → ¬mayEat n)
    (given : charge Catalog.jesus) :
    ∀ n, mayEat n → ¬refuses n := by
  exact fun n allowed refusal => rule given n refusal allowed

/-! 2Th.3.13 2Th.3.14 2Th.3.15 |  | Does avoiding the company of a disobedient person authorize treating that person as an enemy?
The instruction to mark and avoid the disobedient is qualified by a further instruction to admonish the same person as a brother. An enemy policy conflicts with the latter whenever there is a case to which both instructions apply. -/
theorem brother (disobeys noted keepCompany enemy admonishAsBrother : Nat → Prop)
    (caseOf : ∃ n, disobeys n)
    (discipline : ∀ n, disobeys n → noted n ∧ ¬keepCompany n)
    (limit : ∀ n, disobeys n → ¬enemy n ∧ admonishAsBrother n) :
    ∃ n, noted n ∧ ¬keepCompany n ∧ ¬enemy n ∧ admonishAsBrother n := by
  obtain ⟨n,h⟩ := caseOf
  exact ⟨n,(discipline n h).1,(discipline n h).2,limit n h⟩

/-! 2Th.3.16 2Th.3.17 2Th.3.18 | paul jesus | What follows for a letter lacking the promised sign even if it includes a benediction?
Paul identifies his handwritten salutation as a sign in every letter. The closing prayer asks for the grace of Jesus. A benediction cannot make up for a missing sign under the stated condition. A similar greeting alone would still require evidence of authorship. -/
theorem ownHand (letterBy signOf graceOf : Nat → Talmud.Person → Prop)
    (mark : ∀ n, letterBy n Catalog.paul → signOf n Catalog.paul)
    (closing : ∃ n, letterBy n Catalog.paul ∧ graceOf n Catalog.jesus) :
    (∃ n, signOf n Catalog.paul ∧ graceOf n Catalog.jesus) ∧
    (∀ n, ¬signOf n Catalog.paul → ¬letterBy n Catalog.paul) := by
  obtain ⟨n,h,g⟩ := closing
  exact ⟨⟨n,mark n h,g⟩,fun i no a => no (mark i a)⟩

end Bible.PastoralCharges
