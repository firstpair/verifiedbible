namespace Bible.ShortLetters

/-! Tit.1.5 Tit.1.6 Tit.1.7 | titus paul | Does finding one qualified candidate complete the commission?
The charge extends to every city. A suitable candidate in one place leaves a gap wherever nobody meets the requirements. A gap in even one city prevents the whole assignment from being complete. -/
theorem cities (City Person : Type) (eligible : City → Person → Prop) (city : City)
    (gap : ∀ p, ¬ eligible city p) : ¬ ∀ c, ∃ p, eligible c p := by
  intro all
  obtain ⟨p,h⟩ := all city
  exact gap p h

/-! Tit.1.12 Tit.1.13 Tit.1.14 | titus | Why is the aim of correction important to the argument?
Acceptance of the testimony is followed by a directive and a purpose. Even if a correction is made as directed, a stated purpose alone cannot establish that the hearers have changed. -/
theorem correction : ∃ testimony rebuke aim recovered : Prop,
    testimony ∧ (testimony → rebuke) ∧ aim ∧ ¬ recovered := by
  exact ⟨True,True,True,False,trivial,id,trivial,id⟩

/-! Tit.2.11 Tit.2.12 Tit.2.14 | titus | Is renunciation alone the whole instruction?
The account joins turning away from certain desires to a positive pattern of life. Granting the first part still leaves all three positive demands. -/
theorem instruction (renounce sober just devout : Prop) (h : renounce) :
    (renounce ∧ sober ∧ just ∧ devout) ↔ sober ∧ just ∧ devout := by
  exact ⟨And.right,fun a => ⟨h,a⟩⟩

/-! Phm.1.7 Phm.1.8 Phm.1.9 Phm.1.14 | paul philemon | Does the authority to command imply its exercise?
Paul recalls the relief Philemon has given others. He claims authority, chooses an appeal and asks for a voluntary response. Treat that choice as ruling out compulsion in this request. -/
theorem appeal (authority appeal compulsion : Prop) (right : authority) (asks : appeal)
    (choice : appeal → ¬ compulsion) : ¬ (authority → compulsion) := by
  exact fun h => choice asks (h right)

/-! Phm.1.10 Phm.1.16 Phm.1.17 | paul philemon onesimus | What does partnership change for Onesimus?
The appeal asks Philemon to give Onesimus the welcome he would give Paul. Given partnership and acceptance of that requested equivalence, an intended welcome for Paul extends to Onesimus. -/
theorem welcome (partner paul guest : Prop) (request : partner → (guest ↔ paul))
    (accepted : partner) (host : paul) : guest := by
  exact (request accepted).mpr host

/-! 3Jn.1.5 3Jn.1.8 3Jn.1.9 3Jn.1.10 | gaius-g1050j diotrephes | Why distinguish refusing guests from excluding their hosts?
The elder describes both acts. A host who welcomes the travelers yet is expelled gives a counterexample to the claim that everyone offering hospitality keeps a place in the community. -/
theorem hosts (Person : Type) (welcomes remains : Person → Prop)
    (host : Person) (receives : welcomes host) (expelled : ¬ remains host) :
    ¬ ∀ p, welcomes p → remains p := by
  exact fun all => expelled (all host receives)

/-! 3Jn.1.10 | diotrephes | Does the promise to report the conduct announce a definite visit?
The elder makes the report conditional on coming. The promise can stand even if the visit and report never occur. -/
theorem visit : ∃ comes reports : Prop, (comes → reports) ∧ ¬ comes ∧ ¬ reports := by
  exact ⟨False,False,id,id,id⟩

/-! Jud.1.5 | jude egypt | Does an earlier rescue guarantee a later outcome?
The reminder places deliverance from Egypt before the loss of those who did not believe. A single person included in both descriptions suffices to refute a guarantee based only on the first rescue. -/
theorem egypt (Person : Type) (rescued lost : Person → Prop)
    (exampleCase : ∃ p, rescued p ∧ lost p) : ¬ ∀ p, rescued p → ¬ lost p := by
  obtain ⟨p,r,l⟩ := exampleCase
  exact fun h => h p r l

/-! 2Pe.1.5 2Pe.1.8 2Pe.1.10 | peter | Which claims about fruitfulness and perseverance can be combined?
The first promise concerns qualities present in abundance. The second concerns putting them into practice. With both conditions granted, the two conclusions follow without assuming the conditions interchangeable. -/
theorem fruits (abound practice fruitful stumble : Prop)
    (first : abound → fruitful) (second : practice → ¬ stumble)
    (both : abound ∧ practice) : fruitful ∧ ¬ stumble := by
  exact ⟨first both.1,second both.2⟩

/-! 2Pe.2.4 2Pe.2.5 2Pe.2.6 2Pe.2.7 2Pe.2.9 | peter noah lot | How can the same sequence show judgment and rescue?
The list moves from the angels to the flood and then to the cities. The general conclusion distinguishes two capacities. Separate witnesses establish both existential claims. The examples alone do not quantify over every future case. -/
theorem witnesses (Case : Type) (judged rescued : Case → Prop) (angels flood cities : Case)
    (a : judged angels) (n : rescued flood) (l : rescued cities) :
    (∃ c, judged c) ∧ (∃ c, rescued c) ∧ (rescued flood ∧ rescued cities) := by
  exact ⟨⟨angels,a⟩,⟨flood,n⟩,n,l⟩

/-! 2Pe.2.5 Gen.7.7 Gen.7.13 1Pe.3.20 | noah | Does Noah as the eighth person mean eight companions?
Genesis lists Noah, his wife, three sons and their wives. The total in the first letter and the ordinal in the second agree. Removing Noah leaves seven companions. -/
theorem eighth (sons wives aboard : Nat) (s : sons = 3) (pairs : wives = sons)
    (list : aboard = 2 + sons + wives) : aboard = 8 ∧ aboard - 1 = 7 := by omega

/-! 2Pe.2.20 2Pe.2.21 2Pe.2.22 | peter | Does relapse simply return someone to the original state?
The comparison calls the latter condition worse. On a scale where a larger value means greater harm, this excludes equality with the starting point, even though the proverb describes a return. -/
theorem relapse (before later : Nat) (worse : before < later) :
    later ≠ before ∧ 0 < later - before := by omega

/-! 2Pe.3.13 2Pe.3.14 2Pe.3.17 | peter | Does advance knowledge remove the need for care?
The expected future grounds diligence and advance warning grounds vigilance. Both directives apply when the audience both waits and knows. The conclusion concerns duties rather than a prediction of compliance. -/
theorem vigilance (wait know diligent watch : Prop) (a : wait → diligent)
    (b : know → watch) (h : wait ∧ know) : diligent ∧ watch := by
  exact ⟨a h.1,b h.2⟩

/-! 2Ti.1.8 2Ti.1.16 2Ti.1.17 | timothy paul onesiphorus | How does Onesiphorus illustrate the opening request?
Timothy is asked to resist shame about a prisoner. The later account names a supporter who provided relief without shame. His example shows those responses can coexist. -/
theorem supporter (Person : Type) (helps ashamed : Person → Prop) (friend : Person)
    (aid : helps friend) (free : ¬ ashamed friend) : ¬ ∀ p, helps p → ashamed p := by
  exact fun all => free (all friend aid)

/-! 2Ti.2.1 2Ti.2.2 | timothy paul | Why require teachers who can teach others in turn?
The instruction concerns two stages of transmission. Entrusting a teaching to a reliable person who can teach others supplies an intermediate link. Ability by itself leaves actual transmission open. -/
theorem teachers (Person : Type) (entrusted capable : Person → Prop)
    (h : ∃ p, entrusted p ∧ capable p) : ¬ ∀ p, entrusted p → ¬ capable p := by
  obtain ⟨p,e,c⟩ := h
  exact fun f => f p e c

/-! 2Ti.2.10 2Ti.2.11 2Ti.2.12 | timothy paul | Can the two promises of the saying be applied together?
Paul first explains why he endures. The saying pairs dying with living and enduring with reigning. Keep the two conditions distinct while applying both promises. -/
theorem saying (died endure live reign : Prop) (a : died → live) (b : endure → reign)
    (h : died ∧ endure) : live ∧ reign := by exact ⟨a h.1,b h.2⟩

/-! 2Ti.2.12 2Ti.2.13 | timothy | Whose faithfulness is in question?
The warning about denying someone and the statement about never denying oneself concern different objects. With both premises granted and human denial assumed, identifying those objects leads to a contradiction. -/
theorem denial (Person : Type) (us himself : Person) (denies : Person → Prop)
    (warning : denies us) (faithful : ¬ denies himself) : us ≠ himself := by
  exact fun h => faithful (h ▸ warning)

/-! 2Ti.2.20 2Ti.2.21 | timothy | What does the image of the household vessel promise?
Cleansing is presented as sufficient for honorable use and readiness. Under that premise a vessel still unready cannot meet the stated condition. -/
theorem vessel (clean honorable ready : Prop) (rule : clean → honorable ∧ ready)
    (unready : ¬ ready) : ¬ clean := by exact fun h => unready (rule h).2

/-! 2Ti.2.24 2Ti.2.25 | timothy | Does gentle correction guarantee repentance?
The instruction requires gentleness while treating repentance as a possible gift. A model in which correction is gentle and the response still absent shows why the instruction alone cannot guarantee the result. -/
theorem gentle : ∃ gentle repent : Prop, gentle ∧ ¬ repent := by
  exact ⟨True,False,trivial,id⟩

/-! 2Ti.3.15 2Ti.3.16 2Ti.3.17 | timothy | Is teaching the only stated use of scripture?
The passage also names reproof, correction and formation in justice. Once teaching is granted, the conjunction still requires the other three uses. -/
theorem scripture (teach reprove correct form : Prop) (first : teach) :
    (teach ∧ reprove ∧ correct ∧ form) ↔ reprove ∧ correct ∧ form := by
  exact ⟨And.right,fun h => ⟨first,h⟩⟩

end Bible.ShortLetters
