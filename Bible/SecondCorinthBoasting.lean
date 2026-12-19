import Bible.Catalog

namespace Bible.SecondCorinthBoasting

/-! 2Co.11.1 2Co.11.2 2Co.11.3 2Co.11.4 Gen.3.13 | eve jesus | What makes an alternative proclamation a threat under the image of betrothal?
Paul presents the readers as promised to one husband, Christ, and recalls the deception of Eve. The danger he fears is departure from that single allegiance. A second proclaimed figure distinct from Jesus cannot also be the one specified in the betrothal. The account of Eve is a warning and does not assert that the departure has occurred. -/
theorem betrothal (deceived pledged : Talmud.Person → Prop)
    (another : Talmud.Person)
    (warning : deceived Catalog.eve)
    (only : ∀ p, pledged p ↔ p = Catalog.jesus)
    (other : another ≠ Catalog.jesus) :
    deceived Catalog.eve ∧ pledged Catalog.jesus ∧ ¬ pledged another := by
  exact ⟨warning,(only _).mpr rfl,fun h => other ((only _).mp h)⟩

/-! 2Co.11.4 2Co.11.5 2Co.11.6 | jesus | What distinction supports the reply to comparisons with other preachers?
After the alternatives of another Christ, spirit or gospel, Paul compares his standing with that of the great apostles. He allows a concession about speech while denying a deficiency in knowledge. Even granting the concession cannot justify inference from the quality of his delivery to deficient knowledge. -/
theorem speech (proclaims : Talmud.Person → Prop)
    (untrained deficient : Prop)
    (subject : proclaims Catalog.jesus)
    (concession : untrained)
    (denial : ¬ deficient) : proclaims Catalog.jesus ∧ ¬ (untrained → deficient) := by
  grind

/-! 2Co.11.7 2Co.11.8 2Co.11.9 2Co.11.10 | macedonia corinth jesus achaia | Can free preaching at Corinth coexist with support from churches elsewhere?
Paul says he received support elsewhere and that people coming from Macedonia supplied his want. He invokes Christ in maintaining this boast in Achaia. A contribution from Macedonia and a zero charge to Corinth suffice to separate the two sources without concluding that no one provided help. -/
theorem charge (support : Catalog.Entry → Nat)
    (maintainsIn : Talmud.Person → Catalog.Entry → Prop)
    (aid : 0 < support Catalog.macedonia)
    (free : support Catalog.corinth = 0)
    (commitment : maintainsIn Catalog.jesus Catalog.achaia) :
    maintainsIn Catalog.jesus Catalog.achaia ∧ support Catalog.corinth < support Catalog.macedonia ∧ ¬ (∀ p, support p = 0) := by
  exact ⟨commitment,by omega,fun h => Nat.ne_of_gt aid (h _)⟩

/-! 2Co.11.10 2Co.11.11 2Co.11.12 |  | What reason is offered for continuing the same conduct?
Paul asks whether his refusal to charge means a lack of love and appeals to God's knowledge. He then gives the aim of denying an occasion to those seeking one. On his negative reply, a policy may continue for that reason while love is present. It cannot be used as proof of indifference. -/
theorem occasion (continues loves cutsOffOpportunity : Prop)
    (resolve : continues)
    (answer : loves)
    (purpose : continues → cutsOffOpportunity) :
    cutsOffOpportunity ∧ ¬ (continues → ¬ loves) := by
  grind

/-! 2Co.11.13 2Co.11.14 2Co.11.15 | jesus satan | Why does apparent office fail as the final test in the comparison?
Paul describes false apostles appearing to be apostles of Christ and compares them to the appearance of Satan as an angel of light. Even one person presenting the claimed office falsely defeats a rule that would authorize every apparent officeholder. The passage instead looks to works. -/
theorem appearance (appears genuine : Nat → Talmud.Person → Prop)
    (disguised : Catalog.Entry → Prop)
    (caseGiven : ∃ x, appears x Catalog.jesus ∧ ¬ genuine x Catalog.jesus)
    (parallelCase : disguised Catalog.satan) :
    disguised Catalog.satan ∧ ¬ (∀ x, appears x Catalog.jesus → genuine x Catalog.jesus) := by
  obtain ⟨x,a,n⟩ := caseGiven
  exact ⟨parallelCase,fun h => n (h _ a)⟩

/-! 2Co.11.16 2Co.11.17 2Co.11.18 2Co.11.19 2Co.11.20 |  | What is the force of the comparison with those already being tolerated?
Paul asks to be heard even as a fool. His ironic description of the readers' tolerance names bondage, devouring, taking, self-exaltation and striking. If any request no more onerous than what they already tolerate is to be granted, a lesser request to listen follows. The comparison does not approve the abuses. -/
theorem tolerance (tolerate : Nat → Prop)
    (listen bondage : Nat)
    (comparison : listen ≤ bondage)
    (given : tolerate bondage)
    (appeal : ∀ a b, a ≤ b → tolerate b → tolerate a) : tolerate listen := by
  exact appeal listen bondage comparison given

/-! 2Co.11.21 2Co.11.22 2Co.11.23 | paul hebrews israel abraham jesus | Which claims of the rivals are matched before Paul turns to labor?
Paul answers three claims in succession. He too is a Hebrew, an Israelite and a descendant of Abraham. The next comparison is of ministry to Christ, argued through hardships. Equal answers on the three earlier points cannot by themselves yield a strict difference on any of them. -/
theorem ancestry (among : Talmud.Person → Catalog.Entry → Prop)
    (fromPeopleOf serves : Talmud.Person → Talmud.Person → Prop)
    (rival : Talmud.Person)
    (both : ∀ p ∈ [Catalog.paul,rival], among p Catalog.hebrews ∧ fromPeopleOf p Catalog.israel ∧ fromPeopleOf p Catalog.abraham)
    (work : serves Catalog.paul Catalog.jesus) :
    serves Catalog.paul Catalog.jesus ∧ (among Catalog.paul Catalog.hebrews ↔ among rival Catalog.hebrews) ∧ (fromPeopleOf Catalog.paul Catalog.israel ↔ fromPeopleOf rival Catalog.israel) ∧ (fromPeopleOf Catalog.paul Catalog.abraham ↔ fromPeopleOf rival Catalog.abraham) := by
  have a := both Catalog.paul (by simp)
  have b := both rival (by simp)
  exact ⟨work,iff_of_true a.1 b.1,iff_of_true a.2.1 b.2.1,iff_of_true a.2.2 b.2.2⟩

/-! 2Co.11.23 2Co.11.24 2Co.11.25 Deu.25.2 Deu.25.3 | judah | How many stripes result from the five occasions of forty less one?
The letter distinguishes five occasions of receiving forty less one from three beatings with rods and one stoning. Keeping the units separate gives 195 stripes in the first series. The upper bound of forty in Deuteronomy would permit five more over five occasions. The rods are not added to a count of individual stripes. -/
theorem stripes (occasionsFromPeopleOf : Talmud.Person → Nat)
    (recorded : occasionsFromPeopleOf Catalog.judah = 5) :
    let n := occasionsFromPeopleOf Catalog.judah
  n * (40 - 1) = 195 ∧ n * 40 - n * (40 - 1) = 5 := by
  rw [recorded]
  decide

end Bible.SecondCorinthBoasting
