
namespace Bible.Readings

/-! Exo.18.18 Exo.18.21 Exo.18.22 Exo.18.23 | moses jethro | What work remains for Moses after delegation?
Under Jethro’s division of labor every great case goes up to Moses. Removing a positive number of small cases strictly reduces his load. -/
theorem judges (great small : Nat) (localCases : 0 < small) : great < great + small := by
  omega

/-! Lev.19.9 Lev.19.10 |  | Can a farmer take every last grape and still leave the fallen fruit?
Assume at least one grape fell. A universal harvest would include that protected grape. -/
theorem gleanings {Grape : Type} (fallen taken : Grape → Prop)
    (existsFruit : ∃ g, fallen g) (leave : ∀ g, fallen g → ¬ taken g) : ¬ ∀ g, taken g := by
  obtain ⟨g, f⟩ := existsFruit
  exact fun all => leave g f (all g)

/-! Num.27.3 Num.27.4 Num.27.6 |  | Does absence of a son end the family’s claim?
The daughters describe a father without sons and receive a share. This family is a counterexample to a general exclusion. -/
theorem inheritance {Family : Type} (son share : Family → Prop) (f : Family)
    (daughtersOnly : ¬ son f) (award : share f) : ¬ ∀ x, ¬ son x → ¬ share x :=
  fun rule => rule f daughtersOnly award

/-! Deu.24.19 Deu.24.20 Deu.24.21 Deu.24.22 |  | May the harvester return for a forgotten sheaf?
The rule leaves that sheaf for the stranger, orphan and widow. If retrieval were permitted for every sheaf, a single forgotten sheaf would contradict the rule. -/
theorem sheaf {Sheaf : Type} (forgotten retrieve : Sheaf → Prop)
    (leave : ∀ x, forgotten x → ¬ retrieve x) (missed : ∃ x, forgotten x) :
    ¬ ∀ x, retrieve x := by
  obtain ⟨x, overlooked⟩ := missed
  exact fun all => leave x overlooked (all x)

/-! Jos.2.18 Jos.2.19 Jos.2.20 Jos.2.21 | rahab | Does the scarlet cord alone settle liability for someone outside?
The oath distinguishes location from the sign. Even with the cord displayed, leaving the house releases the spies for that person. -/
theorem cord (sign inside liable : Prop) (hung : sign) (left : ¬ inside)
    (boundary : liable → inside) : sign ∧ ¬ liable :=
  ⟨hung, fun debt => left (boundary debt)⟩

/-! Jdg.6.37 Jdg.6.38 Jdg.6.39 Jdg.6.40 | gideon | Could both signs have occurred with the same moisture on the fleece?
The two reports place wet and dry fleece on different occasions. Identifying those occasions contradicts the reports. -/
theorem fleece {Night : Type} (wet : Night → Prop) (first second : Night)
    (dew : wet first) (dry : ¬ wet second) : first ≠ second :=
  fun same => dry (same ▸ dew)

/-! Rut.2.14 Rut.2.18 | ruth naomi | How can Ruth eat her fill and still give food to Naomi?
Treat the portion as what she ate plus what she saved. A positive remainder makes the portion larger than her meal. -/
theorem leftovers (portion eaten saved : Nat) (split : portion = eaten + saved)
    (gift : saved > 0) : eaten < portion := by
  omega

/-! 1Sa.3.4 1Sa.3.5 1Sa.3.8 1Sa.3.9 1Sa.3.10 | samuel eli | What rules out Eli as the caller?
Eli denies calling. If the only candidates are Eli and the Lord, elimination gives Eli’s interpretation. The restriction to two candidates is a premise. -/
theorem call (eli lord : Prop) (choices : eli ∨ lord) (denial : ¬ eli) : lord :=
  choices.resolve_left denial

/-! 2Sa.9.7 2Sa.9.11 2Sa.9.13 | david | Does receiving the land replace a place at the royal table?
David promises both. A rule excluding the guest once the land is restored conflicts with that promise. -/
theorem table (land meal : Prop) (pledge : land ∧ meal) : ¬ (land → ¬ meal) :=
  fun exclude => exclude pledge.1 pledge.2

/-! 1Ki.17.12 1Ki.17.14 1Ki.17.15 1Ki.17.16 | elijah | How does a promise of daily provision extend through a dry interval?
Given a first supply and renewal at every step before the limit, induction gives provision on each day through that limit. -/
theorem flour (stock : Nat → Prop) (limit : Nat) (start : stock 0)
    (renew : ∀ n, n < limit → stock n → stock (n+1)) : ∀ d, d ≤ limit → stock d := by
  intro d
  induction d with
  | zero => exact fun _ => start
  | succ n ih => exact fun h => renew n (by omega) (ih (by omega))

/-! 2Ki.4.6 2Ki.4.7 | elisha | When can the widow live on the proceeds after repayment?
In a model with no further costs a positive balance is equivalent to proceeds exceeding the debt. -/
theorem oil (sale debt : Nat) : 0 < sale - debt ↔ debt < sale := by
  omega

/-! 1Ch.29.4 1Ch.29.7 | david | How much gold in talents do the two gifts account for?
David’s three thousand talents and the leaders’ five thousand are added in the same unit. Coins and silver are excluded. -/
theorem offerings (king leaders : Nat) (k : king = 3000) (l : leaders = 5000) : king + leaders = 8000 := by
  omega

/-! 2Ch.34.19 2Ch.34.20 2Ch.34.21 | josiah | What explains the king’s urgency after hearing the book?
The king takes the ancestors’ failure to observe the book as grounds for anger and orders inquiry in response. Both steps are represented as his judgments. -/
theorem book (failure anger inquire : Prop) (past : failure)
    (assessment : failure → anger) (response : anger → inquire) : anger ∧ inquire :=
  ⟨assessment past, response (assessment past)⟩

/-! Ezr.3.12 Ezr.3.13 |  | Does a great shout mean everyone rejoiced?
An older witness who wept is enough to exclude the claim that nobody wept, even when the sound cannot be sorted out. -/
theorem voices {Person : Type} (weeps : Person → Prop) (elders : ∃ x, weeps x) : ¬ ∀ x, ¬ weeps x := by
  obtain ⟨x, tears⟩ := elders
  exact fun none => none x tears

/-! Neh.2.13 Neh.2.17 Neh.2.18 | nehemiah | What joins the night inspection to the public decision?
The breach supplies the reason to rebuild. The model also requires the people’s acceptance of the proposal. -/
theorem walls (breach appeal consent work : Prop) (seen : breach)
    (proposal : breach → appeal) (agreed : consent) (start : appeal → consent → work) : work :=
  start (proposal seen) agreed

/-! Tob.11.10 Tob.11.13 Tob.11.14 Tob.11.15 | tobias-younger | Does the father’s recovery imply he could already see before treatment?
The narrative supplies blindness before and sight afterward. Any rule projecting sight backward fails for this pair of moments. -/
theorem sight (before after : Prop) (blind : ¬ before) (recovered : after) : ¬ (after → before) :=
  fun back => blind (back recovered)

/-! Job.2.11 Job.2.12 Job.2.13 | job | Can the friends be present without speaking?
Their visit and silence together refute a requirement that every visit involve words. -/
theorem silence (present speak : Prop) (visit : present) (quiet : ¬ speak) : ¬ (present → speak) :=
  fun rule => quiet (rule visit)

/-! Psa.130.1 Psa.130.2 |  | Does the conditional appeal by itself admit pride?
The psalm begins by denying exaltation. With that denial, the conditional appeal is compatible even with an absent penalty. -/
theorem humility (pride penalty : Prop) (lowly : ¬ pride) (spared : ¬ penalty) :
    (pride → penalty) ∧ ¬ penalty :=
  ⟨fun h => False.elim (lowly h), spared⟩

/-! Pro.6.6 Pro.6.7 Pro.6.8 Pro.6.9 |  | Is a supervisor necessary for laying up food?
The ant prepares in season without a ruler. This is the example behind the question to the sleeper. -/
theorem ant {Worker : Type} (stores supervised : Worker → Prop) (ant : Worker)
    (summer : stores ant) (alone : ¬ supervised ant) : ¬ ∀ x, stores x → supervised x :=
  fun rule => alone (rule ant summer)

/-! Sng.2.10 Sng.2.11 Sng.2.12 Sng.2.13 |  | How do the signs of spring support the invitation?
The speaker joins the end of rain to returning blossoms and treats the season as a reason to come away. The invitation leaves the answer open. -/
theorem spring (dry flowers season invite : Prop) (rainOver : dry) (buds : flowers)
    (signs : dry ∧ flowers → season) (call : season → invite) : invite :=
  call (signs ⟨rainOver, buds⟩)

/-! Wis.7.8 Wis.7.9 Wis.7.10 Wis.7.11 |  | Does preferring wisdom require losing every other good?
The speaker reports receiving goods with wisdom. That conjunction defeats an exclusive choice between them. -/
theorem wisdom (wisdom goods : Prop) (received : wisdom ∧ goods) : ¬ (wisdom → ¬ goods) :=
  fun exclusive => exclusive received.1 received.2

/-! Sir.6.7 Sir.6.8 Sir.6.9 Sir.6.10 Sir.6.11 Sir.6.12 |  | Why test a friend beyond the shared table?
A companion at meals who leaves in trouble disproves a test of loyalty based solely on dining together. -/
theorem friend {Person : Type} (dines stays : Person → Prop) (p : Person)
    (table : dines p) (deserts : ¬ stays p) : ¬ ∀ f, dines f → stays f :=
  fun test => deserts (test p table)

/-! Bar.5.5 Bar.5.6 Bar.5.7 Bar.5.8 Bar.5.9 |  | Does departure on foot determine the manner of return?
The children led away on foot are brought back in honor. The promise defeats a prediction of permanent exile from the departure alone. -/
theorem homecoming (exile home : Prop) (went : exile) (promise : home) : ¬ (exile → ¬ home) :=
  fun permanent => permanent went promise

/-! Ezk.37.7 Ezk.37.8 Ezk.37.9 Ezk.37.10 |  | Is assembling the bodies sufficient for breath?
At the intermediate stage the bodies have flesh but lack breath. The second command marks a further change. -/
theorem breath {Stage : Type} (formed breathing : Stage → Prop) (mid last : Stage)
    (body : formed mid) (still : ¬ breathing mid) (alive : breathing last) :
    mid ≠ last ∧ ¬ ∀ s, formed s → breathing s :=
  ⟨fun e => still (e.symm ▸ alive), fun rule => still (rule mid body)⟩

/-! Dan.1.12 Dan.1.13 Dan.1.14 Dan.1.15 Dan.1.16 | daniel | How does the ten-day comparison bear on the steward’s decision?
If the steward accepts a diet whenever the youths fare at least as well, a strictly better observed result qualifies. No general nutritional claim follows. -/
theorem trial (youths others : Nat) (allow : Prop) (better : others < youths)
    (criterion : others ≤ youths → allow) : allow :=
  criterion (Nat.le_of_lt better)

/-! Hos.11.1 Hos.11.3 Hos.11.4 |  | Can healing occur without recognition?
The speaker claims care for Israel alongside failure to recognize its source. The care therefore cannot guarantee recognition. -/
theorem care (healed known : Prop) (care : healed) (missed : ¬ known) : ¬ (healed → known) :=
  fun rule => missed (rule care)

/-! Amo.7.14 Amo.7.15 | amos | Must a commission depend on a prophetic family?
Amos denies prophetic parentage and reports a call from tending the flock. His account defeats ancestry as a necessary condition. -/
theorem herdsman (lineage sent : Prop) (ordinary : ¬ lineage) (call : sent) : ¬ (sent → lineage) :=
  fun required => ordinary (required call)

/-! Oba.1.10 Oba.1.11 Oba.1.12 Oba.1.13 Oba.1.14 |  | What makes standing aside count as complicity here?
The accusation joins a brother’s distress to standing apart during the invasion. Both facts enter the judgment. -/
theorem bystander (distress apart complicit : Prop) (attack : distress) (stood : apart)
    (charge : distress ∧ apart → complicit) : complicit :=
  charge ⟨attack, stood⟩

/-! Nam.1.15 |  | What does the announcement of safety call Judah to do?
The call links the end of the invader’s passage to two duties. Keeping the feast alone leaves the vow outstanding. -/
theorem festivals (safe feast vow : Prop) (news : safe) (call : safe → feast ∧ vow) :
    feast ∧ (¬ vow → ¬ (feast ∧ vow)) :=
  ⟨(call news).1, fun unpaid both => unpaid both.2⟩

/-! Zep.3.14 Zep.3.15 Zep.3.16 Zep.3.17 |  | Why is the city told to take courage?
The oracle grounds courage in the departure of the enemy and the presence of the king. It states grounds for encouragement without predicting an emotional reaction. -/
theorem rejoice (gone present courage : Prop) (enemy : gone) (king : present)
    (appeal : gone → present → courage) : courage :=
  appeal enemy king

/-! Zec.4.9 Zec.4.10 |  | What will completion signify to the hearers?
The builder who laid the foundation is promised completion. The prophecy makes that completion a sign of the messenger’s commission. -/
theorem foundation (finish recognize : Prop) (promise : finish)
    (sign : finish → recognize) : finish ∧ recognize :=
  ⟨promise, sign promise⟩

/-! 1Ma.4.52 1Ma.4.56 1Ma.4.59 |  | Which date closes the eight days beginning on the twenty-fifth?
Inclusive counting puts the eighth day seven days after the first. The offset is measured from the start of the month without assuming a month length. -/
theorem dedication (offset : Nat) (eighth : offset + 1 = 8) : 25 + offset = 32 := by
  omega

/-! 2Ma.2.24 2Ma.2.25 2Ma.2.26 2Ma.2.32 |  | What reduction does the editor propose?
Five source books become one. This counts volumes only and says nothing about the fraction of words preserved. -/
theorem abridgment (source digest : Nat) (jason : source = 5) (plan : digest = 1) :
    source - digest = 4 ∧ digest < source := by
  omega

end Bible.Readings
