import Bible.Catalog

namespace Bible.RomansPromise

/-! Rom.9.1 Rom.9.2 Rom.9.3 Rom.9.4 Rom.9.5 | jesus israel | How does the speaker’s grief coexist with his list of Israel’s privileges?
Attesting his words in Jesus, the speaker expresses sorrow for his kin and names adoption, covenants and promises among their privileges. He also places the human descent of Jesus with them. This makes the group for whom he grieves a counterexample to treating possession of the promises as sufficient to remove all concern. -/
theorem kinsmen (testifiesIn griefFor promisesTo : Talmud.Person → Prop)
    (descendsFrom : Talmud.Person → Talmud.Person → Prop)
    (oath : testifiesIn Catalog.jesus)
    (concern : griefFor Catalog.israel)
    (gifts : promisesTo Catalog.israel ∧ descendsFrom Catalog.jesus Catalog.israel) :
    testifiesIn Catalog.jesus ∧ descendsFrom Catalog.jesus Catalog.israel ∧ ¬ (∀ p, promisesTo p → ¬ griefFor p) := by
  exact ⟨oath,gifts.2,fun h => h _ gifts.1 concern⟩

/-! Rom.9.6 Rom.9.7 Rom.9.8 Gen.21.12 | israel abraham isaac | Why does the first distinction about Israel matter for the inference about Abraham’s seed?
Paul denies that all who descend from Israel qualify simply by descent. He recalls the naming of the seed through Isaac. Taking the counted children to be those of promise, the excluded case witnesses the gap between descent and that criterion. The word of promise can retain its stated scope. -/
theorem descent (ofLine counted promised : Nat → Talmud.Person → Prop)
    (namedThrough : Talmud.Person → Talmud.Person → Prop)
    (limit : ∃ n, ofLine n Catalog.israel ∧ ¬ counted n Catalog.israel)
    (citation : namedThrough Catalog.abraham Catalog.isaac)
    (scope : ∀ n, counted n Catalog.israel ↔ promised n Catalog.israel) :
    namedThrough Catalog.abraham Catalog.isaac ∧ ∃ n, ofLine n Catalog.israel ∧ ¬ promised n Catalog.israel := by
  obtain ⟨n,line,excluded⟩ := limit
  exact ⟨citation,n,line,fun h => excluded ((scope n).2 h)⟩

/-! Rom.9.7 Rom.9.8 Rom.9.9 Rom.9.10 Gen.18.10 Gen.18.14 Gen.21.2 Gen.21.3 | sarah abraham isaac rebekah | Which son connects the promise to Sarah with the next family in the argument?
The quoted promise names Sarah and an appointed time. Genesis identifies the son born to Sarah and Abraham as Isaac. The next example describes Rebecca’s conception by Isaac. Following that identity links the two generations without identifying the two promises. -/
theorem son (sonOf parents : Talmud.Person → Talmud.Person → Prop)
    (promisedChild : Talmud.Person)
    (word : sonOf promisedChild Catalog.sarah ∧ sonOf promisedChild Catalog.abraham)
    (name : promisedChild = Catalog.isaac)
    (next : parents Catalog.rebekah Catalog.isaac) :
    ∃ p, sonOf p Catalog.sarah ∧ sonOf p Catalog.abraham ∧ parents Catalog.rebekah p := by
  exact ⟨_,word.1,word.2,name.symm ▸ next⟩

/-! Rom.9.10 Rom.9.11 Rom.9.12 Rom.9.13 Gen.25.23 Gen.25.24 Gen.25.25 Gen.25.26 Mal.1.2 Mal.1.3 | isaac esau israel rebekah | How does the timing of the oracle exclude a choice based on prior deeds by the twins?
Rebecca receives the saying about the elder and younger before the children are born. Genesis identifies Esau as first and Jacob as second. Paul juxtaposes Malachi’s words about the two. If their deeds begin no earlier than birth, neither child has a prior deed to offer at the time of the saying. -/
theorem twins (oracle birth deeds : Talmud.Person → Nat)
    (father : Talmud.Person → Talmud.Person → Prop)
    (parents : father Catalog.isaac Catalog.esau ∧ father Catalog.isaac Catalog.israel)
    (before : oracle Catalog.rebekah < birth Catalog.esau)
    (order : birth Catalog.esau ≤ birth Catalog.israel)
    (actions : ∀ p, birth p ≤ deeds p) :
    father Catalog.isaac Catalog.esau ∧ father Catalog.isaac Catalog.israel ∧ oracle Catalog.rebekah < deeds Catalog.esau ∧ oracle Catalog.rebekah < deeds Catalog.israel := by
  refine ⟨parents.1,parents.2,?_,?_⟩
  · exact Nat.lt_of_lt_of_le before (actions _)
  · exact Nat.lt_of_lt_of_le before (Nat.le_trans order (actions _))

/-! Rom.9.14 Rom.9.15 Rom.9.16 Exo.33.19 | moses | Does the saying to Moses let a runner claim mercy as a debt?
Paul responds to the question of injustice with the saying about mercy to Moses. He excludes human willing and running as sufficient grounds of entitlement. The proof isolates this inference by distinguishing effort from an independent choice to show mercy. It makes no judgment about any runner’s actual fate. -/
theorem mercy (addressed : Talmud.Person → Prop)
    (effort choice : Nat → Prop)
    (claim : addressed Catalog.moses)
    (independent : ¬ (∀ n, effort n → choice n)) :
    addressed Catalog.moses ∧ ¬ (∀ n, effort n ↔ choice n) := by
  exact ⟨claim,fun h => independent (fun n => (h n).1)⟩

/-! Rom.9.17 Rom.9.18 Rom.9.19 Exo.9.16 | pharaoh | Which purposes are given for raising Pharaoh up?
Both the address in Exodus and the quotation speak of displaying power and spreading the name throughout the earth. Paul then considers hardening and gives voice to an objection about fault. Recording both purposes makes it possible to distinguish the claim in the citation from the objection that follows. -/
theorem pharaoh (raised display proclaim : Talmud.Person → Prop)
    (address : raised Catalog.pharaoh)
    (first : ∀ p, raised p → display p)
    (second : ∀ p, raised p → proclaim p) : ∃ p, raised p ∧ display p ∧ proclaim p := by
  exact ⟨_,address,first _ address,second _ address⟩

/-! Rom.9.19 Rom.9.20 Rom.9.21 |  | Does origin in the same lump force a common use for the vessels?
The reply to the objection moves from what is formed to the potter’s power over clay. He can take two vessels from a single lump and assign them different uses. Representing the proposed example suffices to disprove determination of use by material alone. These are clay vessels. -/
theorem clay (lump useOf : Nat → Nat)
    (a b : Nat)
    (same : lump a = lump b)
    (different : useOf a ≠ useOf b) :
    a ≠ b ∧ ¬ (∃ f : Nat → Nat, ∀ n, useOf n = f (lump n)) := by
  constructor
  · exact fun h => different (congrArg useOf h)
  · rintro ⟨f,h⟩
    exact different ((h a).trans ((congrArg f same).trans (h b).symm))

/-! Rom.9.22 Rom.9.23 Rom.9.24 | judah gentile | How does the application widen the picture of vessels of mercy?
After the question about patience and the two sorts of vessel, Paul speaks of those called from both Jews and Gentiles. An instance from each group suffices for the two claims of inclusion. Neither claim asserts that everyone in either group was called. -/
theorem called (called : Nat → Prop)
    (line : Nat → Talmud.Person → Prop)
    (among : Nat → Catalog.Entry → Prop)
    (j g : Nat)
    (first : called j ∧ line j Catalog.judah)
    (also : called g ∧ among g Catalog.gentile) :
    (∃ n, called n ∧ line n Catalog.judah) ∧ ¬ (∀ n, among n Catalog.gentile → ¬ called n) := by
  exact ⟨⟨_,first⟩,fun h => h g also.2 also.1⟩

end Bible.RomansPromise
