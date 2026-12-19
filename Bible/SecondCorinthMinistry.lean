import Bible.Catalog

namespace Bible.SecondCorinthMinistry

/-! 2Co.6.1 2Co.6.2 Isa.49.8 |  | Which step makes Isaiah's words an appeal about the present?
The quotation pairs a time of hearing with a day of help. Paul twice identifies the present with that opportunity in urging the readers to receive grace fruitfully. The assignment of both descriptions to now gives a single time at which the two claims can be applied. -/
theorem nowTime (accepted dayOfSalvation heard helped : Nat → Prop)
    (now : Nat)
    (first : ∀ t, accepted t → heard t)
    (second : ∀ t, dayOfSalvation t → helped t)
    (application : accepted now ∧ dayOfSalvation now) : ∃ t, t = now ∧ heard t ∧ helped t := by
  exact ⟨now,rfl,first _ application.1,second _ application.2⟩

/-! 2Co.6.3 2Co.6.4 2Co.6.5 2Co.6.6 2Co.6.7 |  | Is the absence of offence enough to describe the ministry in the list?
Paul gives avoidance of offence as a safeguard for the ministry and then lists hardships, dispositions and means, including patience, sincere charity and truth. A test retaining all three dispositions can reject a case with no recorded offence. The model tests the scope of that abbreviated list. -/
theorem conduct :
    ∃ offense patient sincere truthful : Prop, ¬ offense ∧ patient ∧ truthful ∧ ¬ (¬ offense ∧ patient ∧ sincere ∧ truthful) := by
  exact ⟨False,True,False,True,id,trivial,trivial,fun h => h.2.2.1⟩

/-! 2Co.6.8 2Co.6.9 2Co.6.10 |  | Why need the pairs of descriptions not be contradictions?
The passage sets a bad report beside a good one and being regarded as deceivers beside being true. Distinguishing a judgment about someone from that person's actual conduct makes the two compatible. A single case of truth under an adverse report defeats treating the report as conclusive. -/
theorem report (reportedDeceiver truthful : Nat → Prop)
    (writer : Nat)
    (publicView : reportedDeceiver writer)
    (claim : truthful writer) : ¬ ∀ n, reportedDeceiver n → ¬ truthful n := by
  exact fun h => h _ publicView claim

/-! 2Co.6.9 2Co.6.10 |  | Can a needy person also enrich others?
Among the apparent opposites Paul names being needy and enriching many. Take two distinct beneficiaries as a minimal example of plurality. This instance refutes the requirement that anyone enriching even one other person must first cease being needy. -/
theorem enrich (needy : Nat → Prop)
    (enriches : Nat → Nat → Prop)
    (p a b : Nat)
    (condition : needy p)
    (many : a ≠ b ∧ enriches p a ∧ enriches p b) :
    a ≠ b ∧ ¬ (∀ x y, enriches x y → ¬ needy x) := by
  exact ⟨many.1,fun h => h _ _ many.2.1 condition⟩

/-! 2Co.6.11 2Co.6.12 2Co.6.13 Act.18.8 | corinthians-nt corinth | How do the location and the people called Corinthians relate across the two accounts?
Acts mentions many Corinthians who believed and were baptized after hearing. Paul addresses the Corinthians directly, speaks of his heart being enlarged and asks for reciprocity. The people and their city have distinct directory entries. Sharing a designation does not make every addressee an individual named in Acts. -/
theorem corinthians (city : Catalog.Entry → Catalog.Entry)
    (heardAmong : Nat → Catalog.Entry → Prop)
    (addressed : Catalog.Entry → Prop)
    (place : city Catalog.«corinthians-nt» = Catalog.corinth)
    (report : ∃ n, heardAmong n Catalog.«corinthians-nt»)
    (appeal : addressed Catalog.«corinthians-nt») :
    ∃ group, addressed group ∧ city group = Catalog.corinth ∧ group ≠ Catalog.corinth ∧ ∃ n, heardAmong n group := by
  exact ⟨Catalog.«corinthians-nt»,appeal,place,by decide,report⟩

/-! 2Co.6.14 2Co.6.15 2Co.6.16 | satan jesus | How many different pairs frame the question about the yoke?
Justice and injustice, light and darkness, Christ and Belial, believer and unbeliever, temple and idols make five comparisons. The directory lists Belial as a form under Satan. The single pair of personal designations occupies the middle place. The model records the order of the comparisons. -/
theorem yoke (belial : Catalog.Entry)
    (name : belial = Catalog.satan) :
    let pairs := [("justice","injustice"),("light","darkness"),(Catalog.jesus.slug,belial.slug),("believer","unbeliever"),("temple","idols")]
  pairs.length = 5 ∧ pairs[2]? = some (Catalog.jesus.slug,Catalog.satan.slug) ∧ pairs.Nodup := by
  rw [name]
  decide

/-! 2Co.6.16 2Co.6.17 Lev.26.12 Isa.52.11 |  | How does the image of a temple connect two earlier passages?
Leviticus speaks of God walking among his people. Isaiah calls for departure and avoidance of uncleanness. Paul describes the readers as a temple and brings the two lines together. If the temple designation carries the dwelling promise and that promise grounds the appeal, then the designation supplies both the assurance and the requested separation. -/
theorem dwelling (temple dwelling avoidUnclean : Prop)
    (community : temple)
    (promise : temple → dwelling)
    (appeal : dwelling → avoidUnclean) : dwelling ∧ avoidUnclean := by
  exact ⟨promise community,appeal (promise community)⟩

/-! 2Co.6.17 2Co.6.18 2Co.7.1 2Sa.7.14 Isa.43.6 |  | What expands when the promise of fatherhood is applied to this community?
Second Samuel describes a father and a son. Isaiah's gathering names sons and daughters. The closing promise to the Corinthians includes both and is taken up in the next chapter as a reason for cleansing. With both groups in scope, neither alone exhausts the appeal. -/
theorem children (son daughter urged : Nat → Prop)
    (rule : ∀ n, son n ∨ daughter n → urged n)
    (a b : Nat)
    (first : son a ∧ ¬ daughter a)
    (second : daughter b ∧ ¬ son b) :
    ¬ (∀ n, urged n → son n) ∧ ¬ (∀ n, urged n → daughter n) := by
  exact ⟨fun h => second.2 (h b (rule _ (.inr second.1))),fun h => first.2 (h a (rule _ (.inl first.1)))⟩

end Bible.SecondCorinthMinistry
