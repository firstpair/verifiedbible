namespace Bible.FirstJohn

/-! 1Jn.1.6 1Jn.1.7 | jesus | Can a profession of fellowship settle the question of conduct?
The first conditional tests a profession against walking in darkness. The second connects walking in light to fellowship and cleansing. Apply each conditional to its own case. -/
theorem light (claims dark light lies fellowship cleansed : Prop)
    (test : claims ∧ dark → lies) (promise : light → fellowship ∧ cleansed)
    (said : claims) : (dark → lies) ∧ (light → cleansed) := by
  exact ⟨fun d => test ⟨said,d⟩,fun l => (promise l).2⟩

/-! 1Jn.1.8 1Jn.1.9 1Jn.1.10 |  | Are denial and confession interchangeable?
Denial of present sin and denial of past wrongdoing receive different rebukes. Confession is separately linked to forgiveness. Either denial supplies a reason for rebuke without making denial a condition for forgiveness. -/
theorem denial (present past confess rebuke pardon : Prop) (a : present → rebuke)
    (b : past → rebuke) (c : confess → pardon) :
    (present ∨ past → rebuke) ∧ (confess → pardon) := by
  exact ⟨fun h => h.elim a b,c⟩

/-! 1Jn.2.1 | jesus | Does the aim of preventing sin make an advocate unnecessary?
The author names a purpose and gives a conditional assurance in case someone sins. If the case occurs, the assurance applies even while the purpose remains the same. -/
theorem advocate (aim sin help : Prop) (purpose : aim) (assurance : sin → help)
    (caseGiven : sin) : aim ∧ help := by exact ⟨purpose,assurance caseGiven⟩

/-! 1Jn.2.3 1Jn.2.4 1Jn.2.5 |  | When can a claim to know be credited?
The positive test concerns keeping the commands. The warning calls a claimant who fails that test untruthful. Under the warning, a truthful claimant must meet the test. -/
theorem commands (claim keeps truthful : Prop) (warning : claim ∧ ¬ keeps → ¬ truthful)
    (said : claim) (honest : truthful) : keeps := by
  exact Classical.byContradiction fun h => warning ⟨said,h⟩ honest

/-! 1Jn.2.8 1Jn.2.9 1Jn.2.11 |  | Why is the claim to walk in light tested against hatred?
Hatred places someone in darkness. Darkness is then given as the reason for losing direction. The chain also rules out hatred wherever darkness is excluded. -/
theorem direction (hate dark lost : Prop) (a : hate → dark) (b : dark → lost) :
    (hate → lost) ∧ (¬ dark → ¬ hate) := by
  exact ⟨fun h => b (a h),fun clear h => clear (a h)⟩

/-! 1Jn.2.12 1Jn.2.13 1Jn.2.14 |  | Does one reason for writing have to apply to every audience?
The writer addresses children, fathers and young people with different grounds. If each ground supports its own address, all three addresses can be justified together without attributing the same experience to everyone. -/
theorem audiences (forgiven know overcome children fathers young : Prop)
    (a : forgiven → children) (b : know → fathers) (c : overcome → young)
    (grounds : forgiven ∧ know ∧ overcome) : children ∧ fathers ∧ young := by
  exact ⟨a grounds.1,b grounds.2.1,c grounds.2.2⟩

/-! 1Jn.2.15 |  | What follows from the presence of the Father’s love?
The verse excludes the Father’s love where love of the world governs. Its contrapositive excludes love of the world where the Father’s love is present. Neither direction asserts that one must always be present. -/
theorem world (world father : Prop) :
    (world → ¬ father) ↔ (father → ¬ world) := by
  exact ⟨fun h f w => h w f,fun h w f => h f w⟩

/-! 1Jn.2.19 |  | What premise carries the inference from departure?
The letter says those who belonged would have remained. With that premise the observed departure rules out belonging. Without it, departure by itself would leave the question open. -/
theorem departure (belonged remained : Prop) (premise : belonged → remained)
    (left : ¬ remained) : ¬ belonged := by exact fun h => left (premise h)

/-! 1Jn.2.24 | jesus | Does the promise concern the Son or the Father?
The conclusion includes both. The conditional with a joint conclusion is equivalent to two promises under the same condition of retaining the original teaching. -/
theorem abide (retain son father : Prop) :
    (retain → son ∧ father) ↔ (retain → son) ∧ (retain → father) := by
  exact ⟨fun f => ⟨fun r => (f r).1,fun r => (f r).2⟩,fun h r => ⟨h.1 r,h.2 r⟩⟩

/-! 1Jn.2.29 1Jn.3.9 1Jn.5.18 |  | How do the two descriptions of birth from God connect?
Use a single sense of practicing justice, birth from God and sinning throughout this argument. Combining the two implications excludes sinning under the stated description of practicing justice. The proof leaves the scope of each description to interpretation. -/
theorem birth (justice born sins : Prop) (a : justice → born) (b : born → ¬ sins) :
    justice → ¬ sins := by exact fun j => b (a j)

/-! 1Jn.3.1 1Jn.3.2 |  | Can present identity be known while future likeness remains undisclosed?
The letter affirms present status and distinguishes what has yet to appear. A model with present knowledge but no present disclosure of the future rules out an inference from one to the other. -/
theorem likeness : ∃ known revealed : Prop, known ∧ ¬ revealed ∧ ¬ (known → revealed) := by
  exact ⟨True,False,trivial,id,fun f => f trivial⟩

/-! 1Jn.3.12 1Jn.3.13 Gen.4.4 Gen.4.5 | cain abel | Does hostility establish wrongdoing by its target?
The letter contrasts Cain’s conduct with the justice of his brother. The example gives a just target of hostility and supports the warning against surprise when others face hatred. -/
theorem hostility (Person : Type) (hated just : Person → Prop) (brother : Person)
    (target : hated brother) (upright : just brother) : ¬ ∀ p, hated p → ¬ just p := by
  exact fun rule => rule brother target upright

/-! 1Jn.3.14 1Jn.3.16 1Jn.3.17 | jesus | Can the sign of life coexist with refusing help in the case described?
The letter associates love with passage to life, gives self-giving as its example and asks about withholding help. If withholding in the stated circumstances excludes love, and lack of love leaves one in death, the consequence follows in two steps. -/
theorem aid (withhold love death : Prop) (test : withhold → ¬ love)
    (warning : ¬ love → death) : withhold → death := by
  exact fun h => warning (test h)

/-! 1Jn.3.20 1Jn.3.21 |  | Do the two cases concerning the heart supply converse rules?
A clear heart leads to confidence. The alternative appeals to divine knowledge. These statements together do not say that a troubled heart rules out confidence. A counterexample satisfies both conditionals. -/
theorem heart : ∃ troubled known confident : Prop,
    (troubled → known) ∧ (¬ troubled → confident) ∧ troubled ∧ confident := by
  exact ⟨True,True,True,id,fun _ => trivial,trivial,trivial⟩

/-! 1Jn.3.22 1Jn.5.14 1Jn.5.15 |  | Which requests are covered by the assurance?
The later passage specifies asking according to the divine will and connects hearing to receiving. For each request satisfying that qualification the two steps compose. No premise grants every possible request the qualification. -/
theorem petitions (Request : Type) (accord heard granted : Request → Prop)
    (a : ∀ x, accord x → heard x) (b : ∀ x, heard x → granted x) :
    ∀ x, accord x → granted x := by exact fun x h => b x (a x h)

/-! 1Jn.4.1 1Jn.4.2 | jesus | Why test the claims of the speakers?
A single false claimant defeats a rule of universal acceptance. The counterexample does not license the opposite conclusion that every speaker is false. -/
theorem test (Speaker : Type) (reliable : Speaker → Prop) (falseOne : ∃ p, ¬ reliable p) :
    ¬ ∀ p, reliable p := by
  obtain ⟨p,h⟩ := falseOne
  exact fun all => h (all p)

/-! 1Jn.4.4 1Jn.4.5 |  | Does being heard by the world settle the comparison of power?
The comparison concerns the one within and the one in the world. The next verse explains an audience by a shared origin. A larger audience does not contradict the stated ranking of power because the two measures are distinct. -/
theorem audience : ∃ inner outer listenersInside listenersOutside : Nat,
    inner > outer ∧ listenersInside < listenersOutside := by
  exact ⟨2,1,1,2,by decide⟩

/-! 1Jn.4.9 1Jn.4.10 1Jn.4.11 1Jn.4.19 | jesus | Which love comes first in the appeal?
The sending of the Son is the sign of love already given. That prior love grounds two duties, love of one another and love of God. The conclusion concerns the duties even before their fulfillment. -/
theorem prior (sent prior loveOthers returnLove : Prop) (sign : sent → prior)
    (a : prior → loveOthers) (b : prior → returnLove) (gift : sent) : loveOthers ∧ returnLove := by
  exact ⟨a (sign gift),b (sign gift)⟩

/-! 1Jn.4.12 1Jn.4.13 1Jn.4.17 |  | What connects mutual love to confidence?
The passage names abiding and perfected love together. The later verse connects perfected love to confidence in judgment. The gift of the Spirit supplies a further ground for recognizing abiding. -/
theorem confidence (loveOthers spirit abides perfect confident : Prop)
    (love : loveOthers → abides ∧ perfect) (gift : spirit → abides)
    (trust : perfect → confident) :
    (loveOthers → confident) ∧ (loveOthers ∨ spirit → abides) := by
  exact ⟨fun h => trust (love h).2,fun h => h.elim (fun m => (love m).1) gift⟩

/-! 1Jn.4.18 |  | Is the statement about fear a new premise?
Take the same sense of fear in both clauses. If perfect love excludes fear, the presence of fear excludes perfected love. This is the same incompatibility stated in the opposite order. -/
theorem fear (perfect afraid : Prop) :
    (perfect → ¬ afraid) ↔ (afraid → ¬ perfect) := by
  exact ⟨fun h a p => h p a,fun h p a => h a p⟩

/-! 1Jn.5.1 1Jn.5.4 1Jn.5.5 | jesus | How does the opening claim lead to the language of overcoming?
The opening associates belief with birth from God. The later claim attributes victory to what is born of God. Under those descriptions the first condition is sufficient for the third. -/
theorem overcome (believes born overcomes : Prop) (a : believes → born)
    (b : born → overcomes) : believes → overcomes := by exact fun h => b (a h)

/-! 1Jn.5.11 1Jn.5.12 1Jn.5.13 | jesus | Do the two clauses about life give both directions?
One clause gives life to whoever has the Son. The other denies life in the absence of the Son. Together they yield an equivalence, using classical reasoning to recover the reverse direction. -/
theorem life (son life : Prop) (yes : son → life) (no : ¬ son → ¬ life) :
    son ↔ life := by
  exact ⟨yes,fun l => Classical.byContradiction fun h => no h l⟩

/-! 1Jn.5.16 1Jn.5.17 |  | Is withholding a direction to ask equivalent to forbidding a request?
The second clause withholds the direction given in the first. Model obligation and permission separately. A permitted but optional request shows that absence of a command alone cannot establish a prohibition. -/
theorem optional : ∃ required permitted : Prop, ¬ required ∧ permitted := by
  exact ⟨False,True,id,trivial⟩

end Bible.FirstJohn
