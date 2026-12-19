import Bible.Catalog

namespace Bible.FirstCorinthStewards

/-! 1Co.4.1 1Co.4.2 1Co.4.3 | jesus | Who bears the duty of fidelity when the audience's judgment carries little weight?
The ministers of Christ dispense mysteries entrusted to them. Fidelity is required of a dispenser. Since Paul treats the audience’s verdict as a small matter, making the requirement depend on the weight of that verdict would suspend it in the very case he presents. -/
theorem steward (ministersTo : Talmud.Person → Prop)
    (steward fidelityRequired verdictDecisive : Prop)
    (service : ministersTo Catalog.jesus)
    (role : ministersTo Catalog.jesus → steward)
    (rule : steward → fidelityRequired)
    (weight : ¬ verdictDecisive) :
    fidelityRequired ∧ ¬ (fidelityRequired → verdictDecisive) := by
  grind

/-! 1Co.4.3 1Co.4.4 1Co.4.5 |  | Is a clear conscience a verdict of acquittal?
Paul refuses to treat even his own assessment as decisive. The coming judgment is to disclose things now hidden, including motives. Withhold a verdict until the disclosure and a person may have a clear conscience before having a conclusive judgment. This does not infer guilt. -/
theorem verdict (clear finalVerdict : Prop)
    (now disclosure : Nat)
    (honest : clear)
    (reserve : finalVerdict → disclosure ≤ now)
    (future : now < disclosure) : clear ∧ ¬ finalVerdict := by
  grind

/-! 1Co.4.6 1Co.4.7 | paul apollos | How do Paul and Apollo serve the argument against boasting?
Paul makes an example of himself and Apollo. The question about what was received tests the basis for exalting one person over another as if that person supplied his own gifts. A gift assigned to either falls under the same restriction. -/
theorem gifts (has received mayBoastAsOrigin : Talmud.Person → Nat → Prop)
    (question : ∀ p g, has p g → received p g)
    (limit : ∀ p g, received p g → ¬ mayBoastAsOrigin p g) :
    ∀ p ∈ [Catalog.paul,Catalog.apollos], ∀ g, has p g → ¬ mayBoastAsOrigin p g := by
  intro p _ g h
  exact limit _ _ (question _ _ h)

/-! 1Co.4.8 1Co.4.9 1Co.4.10 | jesus | How does the wish to reign with the readers test their claims of arrival?
Paul pictures the readers as reigning without the apostles while the apostles appear last, weak, and foolish for Christ. Take the wish to reign together as a test of shared rule. The picture of the readers reigning alone does not pass it. No literal date for a reign follows. -/
theorem irony (foolsFor : Talmud.Person → Prop)
    (readers apostles together : Prop)
    (portrait : readers ∧ ¬ apostles)
    (shared : together ↔ readers ∧ apostles)
    (spectacle : foolsFor Catalog.jesus) : foolsFor Catalog.jesus ∧ readers ∧ ¬ together := by
  grind

/-! 1Co.4.11 1Co.4.12 1Co.4.13 |  | Do the hardships fix the form of the apostles’ reply?
Hunger, thirst, homelessness and manual work are described beside paired provocations and responses. Reviling meets blessing, persecution endurance, and slander entreaty. Even one such pair defeats a rule that every insult is returned in kind if blessing excludes retaliation. -/
theorem responses (thirst reviled persecuted slandered bless endure entreat retaliate : Prop)
    (report : thirst ∧ reviled ∧ persecuted ∧ slandered)
    (ways : (reviled → bless) ∧ (persecuted → endure) ∧ (slandered → entreat))
    (contrast : bless → ¬ retaliate) : thirst ∧ endure ∧ entreat ∧ ¬ (reviled → retaliate) := by
  grind

/-! 1Co.4.14 1Co.4.15 1Co.4.16 | jesus | What does the hypothetical ten thousand establish about teachers and fathers?
The admonition is addressed to beloved children. Paul places many instructors in Christ beside the particular role of begetting through the gospel and asks for imitation. Even granting ten thousand instructors, a smaller number of fathers rules out an identification of the two counts. -/
theorem fathers (inChrist : Talmud.Person → Prop)
    (instructors fathers : Nat)
    (context : inChrist Catalog.jesus)
    (many : instructors = 10000)
    (few : fathers < 10000) :
    inChrist Catalog.jesus ∧ 0 < instructors - fathers ∧ instructors ≠ fathers := by
  exact ⟨context,by omega,by omega⟩

/-! 1Co.4.15 1Co.4.16 1Co.4.17 | timothy jesus | What can Timothy recall without setting a new pattern?
Paul appeals to his own pattern in Christ, then says he has sent Timothy to remind the readers of ways taught everywhere. If the reminder matches the practice taught in each church, two churches receiving it cannot derive conflicting patterns from it. -/
theorem timothy (sent : Talmud.Person → Prop)
    (reminds : Talmud.Person → Nat)
    (teaching : Nat → Talmud.Person → Nat)
    (mission : sent Catalog.timothy)
    (common : sent Catalog.timothy → ∀ c, reminds Catalog.timothy = teaching c Catalog.jesus) :
    ∀ a b, teaching a Catalog.jesus = teaching b Catalog.jesus := by
  exact fun a b => (common mission a).symm.trans (common mission b)

/-! 1Co.4.18 1Co.4.19 1Co.4.20 1Co.4.21 |  | Which questions about the visit remain distinct?
Some presume that Paul will stay away. He conditions the visit on the Lord’s will and proposes to test power beyond speaking. His final question gives different modes of arrival. Neither mode alone follows from the conditional intention, even if the visit occurs. -/
theorem visit (wills visit rod meek : Prop)
    (plan : wills → visit)
    (modes : visit → rod ∨ meek) :
     (wills → rod ∨ meek) ∧ ¬ (∀ a b : Prop, (a ∨ b) → a) ∧ ¬ (∀ a b : Prop, (a ∨ b) → b) := by
  exact ⟨fun h => modes (plan h),fun h => h False True (.inr trivial),fun h => h True False (.inl trivial)⟩

end Bible.FirstCorinthStewards
