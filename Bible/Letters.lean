namespace Bible.Letters

/-! Mrk.3.24 Mrk.3.25 | jesus | Can a standing kingdom be divided against itself?
Apply the condition to each of the two images in the argument. -/
theorem division (kingdom house dividedK dividedH : Prop)
    (k : dividedK → ¬kingdom) (h : dividedH → ¬house) (stand : kingdom ∧ house) :
    ¬(dividedK ∨ dividedH) := fun d => d.elim (fun a => k a stand.1) (fun b => h b stand.2)

/-! Rom.5.9 Rom.5.10 | paul jesus | What carries the argument from enemies to friends?
The step from reconciliation to salvation is an explicit comparative premise in Paul’s argument. -/
theorem reconciliation (enemies reconciled saved : Prop) (earlier : enemies)
    (gift : enemies → reconciled) (greater : reconciled → saved) :
    reconciled ∧ saved := ⟨gift earlier,greater (gift earlier)⟩

/-! 1Co.15.13 1Co.15.14 1Co.15.17 | paul jesus | What follows if there is no resurrection of the dead?
Paul reasons from a general denial through a particular denial to two consequences. -/
theorem resurrection (general christ preachingVain faithVain : Prop)
    (particular : ¬general → ¬christ)
    (consequence : ¬christ → preachingVain ∧ faithVain) :
    ¬general → preachingVain ∧ faithVain := fun denial => consequence (particular denial)

/-! 2Co.5.14 2Co.5.15 | paul jesus | How does one act for all change the purpose of living?
Treat the call to a new purpose as a normative premise about each living person. -/
theorem purpose {Person : Type} (forAll : Prop) (alive newPurpose : Person → Prop)
    (one : forAll) (rule : forAll → ∀ x, alive x → newPurpose x) :
    ¬∃ x, alive x ∧ ¬newPurpose x := by
  rintro ⟨x,lives,old⟩
  exact old (rule one x lives)

/-! Gal.3.18 | paul abraham | Can the law be the ground of the inheritance under Paul’s contrast?
Take the exclusion between grounds and the gift by promise as the two premises. -/
theorem inheritance (law promise : Prop) (exclusive : law → ¬promise)
    (given : promise) : ¬law := fun h => exclusive h given

/-! Eph.2.8 Eph.2.9 | paul | Why does a gift exclude boasting on the basis of works?
Model the source of salvation and the ground for boasting separately. -/
theorem gift (gift works boast : Prop) (given : gift) (unearned : gift → ¬works)
    (ground : boast → works) : ¬boast := fun h => unearned given (ground h)

/-! Php.1.23 Php.1.24 | paul jesus | Can personal preference and another’s need point in different directions?
Give the two comparisons independent numerical rankings to exhibit consistency. -/
theorem preference_and_need :
    ∃ depart stay needDeparture needPresence : Nat,
      depart > stay ∧ needPresence > needDeparture := ⟨2,1,1,2,by decide⟩

/-! Col.3.1 Col.3.2 | paul jesus | What does the exhortation require of those raised with Christ?
Apply the instruction to the audience under the stated condition. Model the two directives as obligations. -/
theorem seek (raised aim mind : Prop) (r : raised)
    (seekAbove : raised → aim) (setMind : raised → mind) :
    ¬(¬aim ∨ ¬mind) := fun h => h.elim (fun n => n (seekAbove r)) (fun n => n (setMind r))

/-! 1Th.4.14 1Th.4.15 1Th.4.16 | paul jesus | Can those who remain precede those who rise first?
Use Douay numbering and a common time order. The proof only uses precedence. -/
theorem first_to_rise (deadRise gathered : Nat) (first : deadRise < gathered) :
    ¬gathered ≤ deadRise := by omega

/-! 2Th.3.10 | paul | Does inability entail unwillingness under the stated rule?
Separate inability from refusal. An unable yet willing person is a counterexample to that inference. -/
theorem unwilling :
    ∃ able willing eat : Prop, ¬able ∧ willing ∧ eat ∧ (¬willing → ¬eat) :=
  ⟨False,True,True,id,True.intro,True.intro,fun n => False.elim (n True.intro)⟩

/-! 1Ti.3.4 1Ti.3.5 | paul timothy | What is the role of the household example?
Treat household management as necessary for the care of a congregation. Its presence alone need not settle suitability. -/
theorem care (manages cares : Prop) (condition : cares → manages)
    (failure : ¬manages) : ¬cares := fun h => failure (condition h)

/-! 2Ti.2.5 | paul timothy | Is competing enough to be crowned?
The necessary rule excludes a contestant who competes outside the rules. -/
theorem crown (competes lawful crowned : Prop) (rule : crowned → lawful)
    (entered : competes) (breach : ¬lawful) : ¬(competes → crowned) :=
  fun claim => breach (rule (claim entered))

/-! Tit.3.5 | paul titus | Is rescue by mercy compatible with concluding that merit earned it?
Use the letter’s exclusion of merit in this case. The negation applies to the proposed ground of rescue. -/
theorem ground (mercy earned : Prop) (byMercy : mercy)
    (exclusion : mercy → ¬earned) : ¬(mercy ∧ earned) :=
  fun h => exclusion byMercy h.2

/-! Phm.1.18 Phm.1.19 | philemon paul | How many separate conditions trigger the offer of repayment?
Either wrong or debt suffices. Both together invoke the same offer. -/
theorem account (wrong debt charge : Prop) :
    (wrong ∨ debt → charge) ↔ (wrong → charge) ∧ (debt → charge) :=
  ⟨fun h => ⟨fun a => h (.inl a),fun b => h (.inr b)⟩,
   fun h d => d.elim h.1 h.2⟩

/-! Heb.3.4 |  | Can a single house lack a builder under the analogy?
Keep the existential builder for each house distinct from the theological assertion about the maker of all things. -/
theorem houses {House Builder : Type} (built : Builder → House → Prop)
    (premise : ∀ h, ∃ b, built b h) : ¬∃ h, ∀ b, ¬built b h := by
  rintro ⟨h,none⟩
  obtain ⟨b,work⟩ := premise h
  exact none b work

/-! Jas.2.17 Jas.2.26 |  | Can living faith be without works?
Read death in the analogy as incompatible with life. -/
theorem works (works dead alive : Prop) (rule : ¬works → dead)
    (opposed : alive → ¬dead) (living : alive) : works := by
  by_cases h : works
  · exact h
  · exact False.elim (opposed living (rule h))

/-! 1Pe.3.20 Gen.7.13 | noah shem ham japheth | Is the count of eight consistent with the named household?
Count Noah, his wife, three sons and a wife for each son. Assume all eight are distinct. -/
theorem household (sons wives : Nat) (s : sons = 3) (w : wives = sons) :
    1 + 1 + sons + wives = 8 := by omega

/-! 2Pe.2.5 2Pe.2.7 2Pe.2.9 | noah lot | Can either example refute the claim that rescue is impossible?
A single instance suffices for the existential conclusion. This does not infer a universal guarantee of rescue. -/
theorem possible {Person : Type} (rescued : Person → Prop) (noah lot : Person)
    (casesGiven : rescued noah ∨ rescued lot) : ¬∀ x, ¬rescued x :=
  fun none => casesGiven.elim (none noah) (none lot)

/-! 1Jn.4.20 |  | What makes the claim to love inconsistent with hatred of a brother?
Use the stated connection between love of God and love of a brother. -/
theorem love (god brother hate : Prop) (implies : god → brother)
    (opposed : hate → ¬brother) : ¬(god ∧ hate) := fun h => opposed h.2 (implies h.1)

/-! 2Jn.1.10 2Jn.1.11 |  | Why avoid the greeting in this case?
Assume the particular greeting amounts to sharing in the acts and that participation must be avoided. -/
theorem greeting (greet share : Prop) (participation : greet → share)
    (avoid : ¬share) : ¬greet := fun h => avoid (participation h)

/-! 3Jn.1.7 3Jn.1.8 |  | How can hosts be partners in the work of travellers?
Represent partnership as the consequence of supporting someone engaged in that work. -/
theorem hosts {Person : Type} (supports : Person → Person → Prop)
    (travels partner : Person → Prop)
    (rule : ∀ a b, supports a b → travels b → partner a) (a : Person)
    (welcomes : ∃ b, supports a b ∧ travels b) : partner a := by
  obtain ⟨b,h,t⟩ := welcomes
  exact rule a b h t

/-! Jud.1.24 | jesus | What follows if preservation and presentation are jointly possible?
Use one common witness for both capacities in the doxology. Separate possibilities need not have the same witness. -/
theorem capable {World : Type} (kept presented : World → Prop)
    (together : ∃ w, kept w ∧ presented w) :
    (∃ w, kept w) ∧ (∃ w, presented w) := by
  obtain ⟨w,h,k⟩ := together
  exact ⟨⟨w,h⟩,⟨w,k⟩⟩

/-! Rev.21.16 | jerusalem | What does the equal dimension reading imply for the perimeter?
Interpret twelve thousand furlongs as the side length of the square base. -/
theorem city (length breadth height : Nat) (measured : length = 12000)
    (equal : length = breadth ∧ breadth = height) :
    height = 12000 ∧ 2 * (length + breadth) = 48000 := by omega

end Bible.Letters
