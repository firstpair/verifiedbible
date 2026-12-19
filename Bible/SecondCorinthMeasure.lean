import Bible.Catalog

namespace Bible.SecondCorinthMeasure

/-! 2Co.10.1 2Co.10.2 2Co.10.3 | paul jesus | Why are the descriptions of Paul as lowly and bold not contradictory?
Paul appeals by the gentleness of Christ and sets what is said about him when present beside what is said about him when absent. His request concerns how he will have to act at a later visit. Index each description by the situation. Boldness at a distance alone need not imply boldness in person. -/
theorem presence (appealsBy : Talmud.Person → Talmud.Person → Prop)
    (lowly bold : Talmud.Person → Bool → Prop)
    (request : appealsBy Catalog.paul Catalog.jesus)
    (here : lowly Catalog.paul true)
    (away : bold Catalog.paul false)
    (limit : lowly Catalog.paul true → ¬ bold Catalog.paul true) :
    appealsBy Catalog.paul Catalog.jesus ∧ ¬ (∀ p, bold p false → bold p true) := by
  grind

/-! 2Co.10.3 2Co.10.4 2Co.10.5 | jesus | What is brought into captivity in the warfare comparison?
The writers affirm walking in the flesh and reject fighting by its standards. They describe weapons acting against counsels and every pretension opposed to divine knowledge, and bring understanding to obedience to Christ. The two uses of flesh must therefore be separated before applying the image. -/
theorem arms (walkInFlesh fightByFlesh : Prop)
    (understanding : Nat → Prop)
    (directedTo : Nat → Talmud.Person → Prop)
    (first : walkInFlesh)
    (second : ¬ fightByFlesh)
    (purpose : ∀ n, understanding n → directedTo n Catalog.jesus) :
    ¬ (walkInFlesh → fightByFlesh) ∧ ∀ n, understanding n → directedTo n Catalog.jesus := by
  exact ⟨fun h => second (h first),purpose⟩

/-! 2Co.10.5 2Co.10.6 |  | Does readiness to deal with disobedience establish that action has begun?
Paul gives a condition concerning the completion of the readers' obedience. If action is reserved until completion and completion is later than the present, readiness can be present while action is still future. The inference depends on that timing premise. -/
theorem readiness (ready : Prop)
    (now completion action : Nat)
    (prepared : ready)
    (condition : completion ≤ action)
    (later : now < completion) : ready ∧ now < action := by
  exact ⟨prepared,Nat.lt_of_lt_of_le later condition⟩

/-! 2Co.10.7 2Co.10.8 | paul jesus | Does the challenger's claim of belonging to Christ exclude the writers?
Paul asks the claimant to recognize that the same relation applies to the writers. He also distinguishes building up from destruction as the purpose of his authority. Two distinct people can therefore have the same relation to Christ without making that relation the exclusive title of either. -/
theorem authority (belongsTo : Talmud.Person → Talmud.Person → Prop)
    (claimant : Talmud.Person)
    (apart : claimant ≠ Catalog.paul)
    (claim : belongsTo claimant Catalog.jesus)
    (reply : belongsTo claimant Catalog.jesus → belongsTo Catalog.paul Catalog.jesus) :
    ¬ (∀ p, belongsTo p Catalog.jesus → p = claimant) := by
  exact fun h => apart (h _ (reply claim)).symm

/-! 2Co.10.8 2Co.10.9 2Co.10.10 2Co.10.11 |  | What correspondence does the answer to the critics actually promise?
The criticism opposes forceful letters to weak bodily presence and speech. Paul's answer pairs his absent word with his future conduct in person. Equal content of a promise and performance does not force equality in the two estimates of rhetorical force. -/
theorem letters (words deed letterForce speechForce : Nat)
    (answer : words = deed)
    (criticism : speechForce < letterForce) :
    words = deed ∧ ¬ (words = deed → letterForce = speechForce) := by
  omega

/-! 2Co.10.12 2Co.10.13 2Co.10.14 | corinth jesus | What prevents the mission to Corinth from exceeding the stated measure?
After rejecting comparison with the self-commending, the writers appeal to a measure that extends to the readers. They say that they have already reached them with Christ's gospel. Taking the allotted range to include Corinth gives an actual stop within that range. No numerical distance is asserted. -/
theorem reach (reachedWith : Catalog.Entry → Talmud.Person → Prop)
    (distance : Catalog.Entry → Nat)
    (measure : Nat)
    (allocation : distance Catalog.corinth ≤ measure)
    (work : reachedWith Catalog.corinth Catalog.jesus) :
    ∃ p, reachedWith p Catalog.jesus ∧ ¬ (measure < distance p) := by
  exact ⟨Catalog.corinth,work,Nat.not_lt_of_ge allocation⟩

/-! 2Co.10.14 2Co.10.15 2Co.10.16 |  | Does the hope of reaching further regions require claiming another worker’s achievement?
Paul distinguishes a hoped-for extension of the work as the readers grow in faith from claiming labor already done in another's sphere. A region beyond the present range can be within an extended range without having any work already credited to the writer. The example concerns a possible plan. -/
theorem beyond (present : Nat) :
    ∃ region extended credited : Nat, present < region ∧ region ≤ extended ∧ credited = 0 := by
  exact ⟨present+1,present+1,0,Nat.lt_succ_self _,Nat.le_refl _,rfl⟩

/-! 2Co.10.17 2Co.10.18 Jer.9.23 Jer.9.24 1Co.1.31 |  | What test is added after the appeal to glory in the Lord?
Both Corinthian letters direct boasting toward the Lord in language related to Jeremiah. Here the concluding contrast concerns who commends a person. If divine commendation is required, an instance of self-commendation alone cannot suffice. The judgment leaves open a person commended by both. -/
theorem approval (selfCommended commended approved : Nat → Prop)
    (criterion : ∀ n, approved n → commended n) :
    ∀ n, selfCommended n ∧ ¬ commended n → ¬ approved n := by
  exact fun n h a => h.2 (criterion n a)

end Bible.SecondCorinthMeasure
