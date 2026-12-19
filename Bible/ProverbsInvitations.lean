import Bible.Catalog

namespace Bible.ProverbsInvitations

/-! Pro.7.1 Pro.7.2 Pro.7.3 Pro.7.4 Pro.7.5 |  | Why does the father ask his son to call wisdom a sister?
Wisdom and prudence are treated as close companions. The passage gives the purpose of this intimacy as protection against a stranger’s flattery. If that purpose succeeds, yielding to the flattery and retaining this protection are incompatible. -/
theorem kinswoman (welcomes guarded yields : Prop)
    (charge : welcomes → guarded)
    (effect : guarded → ¬ yields) : yields → ¬ welcomes := by
  grind

/-! Pro.7.6 Pro.7.7 Pro.7.8 Pro.7.9 Pro.7.10 Pro.7.11 Pro.7.12 |  | What places the young man within reach of the invitation?
The observer sees a youth passing near the corner after dark and a woman waiting at such places. The location and hour establish opportunity in this episode. No general inference from being out at night to consent is needed. -/
theorem corner (near waits : Nat → Prop)
    (corner : Nat)
    (path : near corner)
    (watch : waits corner) : ¬ (∀ x, near x → ¬ waits x) := by
  exact fun h => h corner path watch

/-! Pro.7.13 Pro.7.14 Pro.7.15 Pro.7.16 Pro.7.17 Pro.7.18 | egypt | What does the woman claim to have prepared before the invitation?
The speech moves from vows said to be paid that day to Egyptian fabric and three perfumes. These particulars can be recorded as her claims while leaving open whether the account is reliable. -/
theorem tapestry (claimsOrigin : Catalog.Entry → Prop)
    (claimsPerfume : String → Prop)
    (fabric : claimsOrigin Catalog.egypt)
    (spices : claimsPerfume "myrrh" ∧ claimsPerfume "aloes" ∧ claimsPerfume "cinnamon") :
    ∃ place, claimsOrigin place ∧ ∀ s ∈ ["myrrh","aloes","cinnamon"], claimsPerfume s := by
  refine ⟨_,fabric,?_⟩
  simp only [List.mem_cons,List.not_mem_nil, or_false]
  grind

/-! Pro.7.18 Pro.7.19 Pro.7.20 Pro.7.21 |  | Does a long journey guarantee absence for the proposed night?
The speaker invites him to stay until daybreak and promises that her husband will return at the full moon. Her argument needs the return to lie beyond dawn. Departing before the invitation by itself supplies no such ordering. -/
theorem returnDate (departure invitation dawn fullMoon : Nat)
    (away : departure < invitation)
    (night : invitation < dawn)
    (later : dawn < fullMoon) : departure < dawn ∧ ¬ (fullMoon ≤ invitation) := by
  omega

/-! Pro.7.21 Pro.7.22 Pro.7.23 Pro.7.24 Pro.7.25 Pro.7.26 Pro.7.27 |  | Can following immediately serve as evidence that the young man sees the danger?
The ox, lamb and bird illustrate movement without awareness of injury. The warning that even the strong have fallen adds a reason to reject confidence based on the ease of the first step. -/
theorem unseenDanger (follows knows threatened : Nat → Prop)
    (exampleCase : ∃ p, follows p ∧ threatened p ∧ ¬ knows p) :
    ¬ ∀ p, follows p → threatened p → knows p := by
  obtain ⟨p,f,t,n⟩ := exampleCase
  exact fun h => n (h p f t)

/-! Pro.8.1 Pro.8.2 Pro.8.3 Pro.8.4 Pro.8.5 |  | Is wisdom’s address limited to those who are already prudent?
The cry on the heights, at the roads and at the gates reaches the little ones and the unwise. Any unwise addressee refutes an audience restricted to people already possessing prudence. -/
theorem publicVoice (addressed prudent : Nat → Prop)
    (appeal : ∃ p, addressed p ∧ ¬ prudent p) : ¬ ∀ p, addressed p → prudent p := by
  obtain ⟨p,a,n⟩ := appeal
  exact fun h => n (h p a)

/-! Pro.8.6 Pro.8.7 Pro.8.8 Pro.8.9 |  | What does a single perverse saying do to the proposed attribution?
Wisdom claims truth and justice for all her words. Taking the claim as the criterion, a single wicked or perverse utterance is enough to rule out its attribution to her. -/
theorem speech (spoken just perverse : Nat → Prop)
    (claim : ∀ n, spoken n → just n ∧ ¬ perverse n)
    (line : Nat)
    (finding : perverse line ∨ ¬ just line) : ¬ spoken line := by
  intro h
  have bounds := claim line h
  grind

/-! Pro.8.10 Pro.8.11 Pro.8.12 Pro.8.13 Pro.8.14 |  | Does a high price put gold beyond the comparison with wisdom?
Gold is included among the desired things that wisdom outranks. A strict preference for wisdom over every desired possession excludes both a tie and a preference for gold, whatever price is assigned to it. -/
theorem preference (gold wisdom : Nat)
    (desired : Nat → Prop)
    (precious : desired gold)
    (ranking : ∀ n, desired n → n < wisdom) : ¬ wisdom ≤ gold := by
  have h := ranking gold precious
  omega

/-! Pro.8.13 Pro.8.14 Pro.8.15 Pro.8.16 |  | When does a decree fail the ruler’s claim to wisdom?
The speech associates wisdom with counsel, equity and the rejection of double speech. For a ruler claiming both a just decree and wise counsel, a finding of deceit conflicts with the second claim even if the first is granted. -/
theorem counsel (wise decree deceit : Prop)
    (exclusion : wise → ¬ deceit)
    (finding : deceit) : ¬ (decree ∧ wise) := by
  grind

/-! Pro.8.17 Pro.8.18 Pro.8.19 Pro.8.20 Pro.8.21 |  | How can the promise of riches coexist with preferring wisdom to silver?
The speech treats wealth as a benefit on wisdom’s path and her fruit as worth more than gold or silver. Possessing an inferior good is compatible with preferring the greater one. An explicit ranking witnesses both claims. -/
theorem earlySearch : ∃ fruit silver gold : Nat, silver > 0 ∧ gold > 0 ∧ fruit > silver ∧ fruit > gold := by
  exact ⟨3,1,2,by decide⟩

/-! Pro.8.17 Pro.8.32 Pro.8.33 Pro.8.34 Pro.8.35 |  | What follows when the seeker in the morning also hears the invitation at the gates?
The first assurance promises discovery to the early seeker. The conclusion associates finding wisdom with life and salvation and daily listening with blessing. These assurances can be applied to the same hearer. -/
theorem gates (early listens finds alive saved blessed : Prop)
    (search : early → finds)
    (gift : finds → alive ∧ saved)
    (watch : listens → blessed) : early ∧ listens → blessed ∧ alive ∧ saved := by
  grind

/-! Pro.8.22 Pro.8.23 Pro.8.24 Pro.8.25 Pro.8.26 |  | Is wisdom placed before both the fountains and the hills?
The speech uses several independent points of comparison before describing the forming of the world. An order model gives precedence over the earlier of the two landmarks without choosing which landmark came first. The numbers encode order alone. -/
theorem beforeHills (wisdom fountains hills : Nat)
    (first : wisdom < fountains)
    (second : wisdom < hills) : wisdom < min fountains hills := by
  omega

/-! Pro.8.27 Pro.8.28 Pro.8.29 Pro.8.30 Pro.8.31 |  | Does setting the sea a boundary mean that every part of it must touch the boundary?
The speaker recalls the heavens, the depths and the line imposed on the sea while present at creation. Treating that line as an upper limit allows a location strictly inside it. A fixed limit and a varying reach are compatible. -/
theorem bounds (limit : Nat)
    (positive : 0 < limit) : ∃ a b, a ≤ limit ∧ b ≤ limit ∧ a < b := by
  exact ⟨0,limit,Nat.zero_le _,Nat.le_refl _,positive⟩

/-! Pro.8.32 Pro.8.33 Pro.8.34 Pro.8.35 Pro.8.36 |  | What prevents treating rejection as a harmless refusal?
The final appeal contrasts finding life with injuring one’s own soul. Under its warning, a refusal that counts as sin against wisdom cannot be combined with an absence of self-injury. -/
theorem harm (rejects sins harmed : Prop)
    (reading : rejects → sins)
    (warning : sins → harmed) : ¬ (rejects ∧ ¬ harmed) := by
  grind

/-! Pro.9.1 Pro.9.2 Pro.9.3 Pro.9.4 Pro.9.5 Pro.9.6 Pro.9.13 Pro.9.14 Pro.9.15 Pro.9.16 Pro.9.17 Pro.9.18 |  | Do the words of invitation identify which house is speaking?
Both speakers call to the inexperienced from a high place. Wisdom offers a prepared table and asks for a changed way of life. The rival praises stolen water while concealing the destination. The same audience can hear both invitations and encounter opposite ends. -/
theorem twoHouses (invites leadsToLife : Bool → Prop)
    (first : invites true ∧ leadsToLife true)
    (second : invites false ∧ ¬ leadsToLife false) :
    ¬ ∀ a b, invites a → invites b → (leadsToLife a ↔ leadsToLife b) := by
  exact fun h => second.2 ((h true false first.1 second.1).mp first.2)

/-! Pro.9.7 Pro.9.8 Pro.9.9 |  | Why is the hearer relevant to the decision to rebuke?
The scorner turns correction against the teacher while the wise hearer loves the teacher and learns. A correction received with increased wisdom therefore cannot be a counterexample to the instruction to teach the wise. -/
theorem reproof (wise rebuked learns loves : Prop)
    (teaching : wise → rebuked → learns ∧ loves) : rebuked ∧ (¬ learns ∨ ¬ loves) → ¬ wise := by
  grind

/-! Pro.9.10 Pro.9.11 Pro.9.12 |  | Whose time does the promise to add years extend?
The promise addresses the person taught and returns the benefit of wisdom to its recipient. Under a positive addition to that person’s years, the new total is strictly greater and the increment is recoverable. -/
theorem increase (years added total : Nat)
    (increase : 0 < added)
    (promise : total = years + added) : years < total ∧ total - years = added := by
  omega

end Bible.ProverbsInvitations
