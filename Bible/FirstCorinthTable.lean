import Bible.Catalog

namespace Bible.FirstCorinthTable

/-! 1Co.10.14 1Co.10.15 1Co.10.16 1Co.10.17 | jesus | How can the participants be many and the body one?
Paul invites judgment about the cup of blessing and the bread that is broken. Participation in Christ is common to the many who partake of one bread. Assigning them to one body on that ground does not make them a single participant. -/
theorem bread (eats : Nat → Prop)
    (shares : Nat → Talmud.Person → Prop)
    (body : Nat → Nat)
    (a b one : Nat)
    (many : a ≠ b ∧ eats a ∧ eats b)
    (communion : ∀ p, eats p → shares p Catalog.jesus)
    (unity : ∀ p, shares p Catalog.jesus → body p = one) :
    ∃ x y, x ≠ y ∧ shares x Catalog.jesus ∧ shares y Catalog.jesus ∧ body x = body y := by
  have ha := communion _ many.2.1
  have hb := communion _ many.2.2
  exact ⟨a,b,many.1,ha,hb,(unity _ ha).trans (unity _ hb).symm⟩

/-! 1Co.10.18 1Co.10.19 1Co.10.20 | israel gentile | Which premise carries the argument from Israel’s altar to sacrifices among the nations?
Paul points to Israel according to the flesh as a case of eaters participating in an altar. He then identifies the recipients of the sacrifices he opposes. Applying the rule of participation to a second table requires a transfer of the relation. The conclusion can hold alongside the denial of status to the idol itself. -/
theorem altar (altarRule : Talmud.Person → Prop)
    (offer share : Catalog.Entry → Prop)
    (idolHasStanding : Prop)
    (model : altarRule Catalog.israel)
    (extension : altarRule Catalog.israel → ∀ g, offer g → share g)
    (caseGiven : offer Catalog.gentile)
    (denial : ¬ idolHasStanding) :
    share Catalog.gentile ∧ ¬ (share Catalog.gentile → idolHasStanding) := by
  grind

/-! 1Co.10.20 1Co.10.21 1Co.10.22 |  | What do the two prohibitions exclude together?
One comparison concerns drinking two cups, the other participation at two tables. For a participant at both the Lord's cup and the Lord's table, either corresponding form of rival participation conflicts with a stated restriction. The question about provoking jealousy follows the pair. -/
theorem twoTables (cup table rivalCup rivalTable : Prop)
    (given : cup ∧ table)
    (drink : ¬ (cup ∧ rivalCup))
    (eat : ¬ (table ∧ rivalTable)) : ¬ (rivalCup ∨ rivalTable) := by
  grind

/-! 1Co.10.22 1Co.10.23 1Co.10.24 |  | Does the pair of qualifications require a single unprofitable act to fail both tests?
Paul answers claims of permission first by benefit, then by edification, and directs attention toward others. There may be a failure under each test without the failures being the same act. A two-choice example separates the two existential statements. -/
theorem benefit :
    ∃ useful builds : Bool → Prop, (∃ a, ¬ useful a) ∧ (∃ b, ¬ builds b) ∧ ¬ ∃ x, ¬ useful x ∧ ¬ builds x := by
  refine ⟨fun b => b = true,fun b => b = false,⟨false,by decide⟩,⟨true,by decide⟩,?_⟩
  rintro ⟨x,h,k⟩
  cases x with
  | false => exact k rfl
  | true => exact h rfl

/-! 1Co.10.25 1Co.10.26 1Co.10.27 1Co.10.28 Psa.23.1 |  | What changes between shopping, accepting an invitation and being told of an offering?
Paul allows eating without investigation in the market and at an accepted invitation, citing the Lord's ownership of the earth. A specific disclosure at the meal triggers abstention for the informant's sake. Restricting the ordinary meal rule to the absence of that information prevents it from giving the opposite answer on disclosure. -/
theorem information (invited notified eat : Prop)
    (guest : invited)
    (ordinary : invited → ¬ notified → eat)
    (exceptional : notified → ¬ eat) : eat ↔ ¬ notified := by
  exact ⟨fun e n => exceptional n e,ordinary guest⟩

/-! 1Co.10.28 1Co.10.29 1Co.10.30 |  | Whose conscience supplies the reason to decline?
Paul distinguishes the person informed from the one who spoke. He clarifies that the conscience in view is the other's and asks about liberty and thanksgiving. Identifying the relevant conscience with the speaker's selects someone distinct from the invited guest, without declaring the guest's own thanksgiving defective. -/
theorem other (guest speaker relevant : Nat)
    (different : speaker ≠ guest)
    (clarification : relevant = speaker) : relevant ≠ guest := by
  exact fun h => different (clarification.symm.trans h)

/-! 1Co.10.31 1Co.10.32 1Co.10.33 | judah gentile | Can a rule aimed only at avoiding offense within the church meet the closing list?
The direction about doing all to God's glory includes eating and drinking. The following appeal names Jews, Gentiles and the church. On an action that would offend either named group, consideration for the church alone cannot suffice under the three-part restriction. -/
theorem offense (offendsPeopleOf : Talmud.Person → Prop)
    (offendsGroup : Catalog.Entry → Prop)
    (offendsChurch permitted : Prop)
    (rule : permitted → ¬ offendsPeopleOf Catalog.judah ∧ ¬ offendsGroup Catalog.gentile ∧ ¬ offendsChurch)
    (within : ¬ offendsChurch)
    (outside : offendsPeopleOf Catalog.judah ∨ offendsGroup Catalog.gentile) :
    ¬ (¬ offendsChurch → permitted) := by
  grind

end Bible.FirstCorinthTable
