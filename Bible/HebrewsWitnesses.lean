import Bible.Catalog

namespace Bible.HebrewsWitnesses

/-! Heb.1.1 Heb.1.2 Heb.1.3 Heb.1.4 Heb.1.5 Heb.1.6 Heb.1.7 Heb.1.13 Heb.1.14 |  | What rules out identifying the Son with one of the ministering angels?
The contrast between earlier speech through prophets and the address to the Son leads to two questions about angels. If none receives the filial address and the Son does, he cannot be one of those angels. -/
theorem address (angel sonAddress : Nat → Prop)
    (son : Nat)
    (spoken : sonAddress son)
    (question : ∀ n, angel n → ¬sonAddress n) : ¬angel son := by
  exact fun a => question son a spoken

/-! Heb.1.10 Heb.1.11 Heb.1.12 |  | Why distinguish the maker from the heavens?
The heavens can wear out like a garment while their founder continues. A difference in duration precludes identity. -/
theorem garment (lasts : Nat → Prop) (maker heavens : Nat)
    (remain : lasts maker)
    (perish : ¬lasts heavens) : maker ≠ heavens := by
  intro h; subst maker; exact perish remain

/-! Heb.2.5 Heb.2.6 Heb.2.7 Heb.2.8 Heb.2.9 | jesus | Does universal subjection imply that all of it is already visible?
The writer distinguishes the scope of the promise from what is now seen before turning to Jesus. One unseen case is compatible with subjection under a universal premise. -/
theorem visibility (subject visible : Nat → Prop)
    (all : ∀ n, subject n)
    (yet : ¬∀ n, visible n) : ∃ n, subject n ∧ ¬visible n := by
  exact Classical.byContradiction fun h => yet fun n => Classical.byContradiction fun v => h ⟨n,all n,v⟩

/-! Heb.2.10 Heb.2.11 Heb.2.12 Heb.2.13 | jesus | What connection supports the language of brethren?
The one who sanctifies and those sanctified share one source. The subsequent declarations of praise and trust use the language of family. Sharing a source relates any two members of this group. -/
theorem family (source : Nat → Nat)
    (sanctified : Nat → Prop)
    (one : ∀ n, sanctified n → source n = source 0) : ∀ a b, sanctified a → sanctified b → source a = source b := by
  exact fun a b x y => (one a x).trans (one b y).symm

/-! Heb.3.1 Heb.3.2 Heb.3.3 Heb.3.4 | jesus moses | Can two faithful servants differ in honour?
The comparison grants faithfulness to both while using the greater honour of a builder to explain the difference in glory. Equality of honour is excluded even when both are faithful. -/
theorem house (honour : Talmud.Person → Nat)
    (faithful : Talmud.Person → Prop)
    (a : faithful Catalog.jesus)
    (b : faithful Catalog.moses)
    (more : honour Catalog.moses < honour Catalog.jesus) : ∃ x y, faithful x ∧ faithful y ∧ honour x ≠ honour y := by
  exact ⟨_,_,b,a,Nat.ne_of_lt more⟩

/-! Heb.3.9 Heb.3.10 Heb.3.11 Heb.4.4 Heb.4.5 |  | Does an existing rest ensure that the generation enters it?
The forty years of testing culminate in exclusion. The reference to the seventh day establishes a rest even while entry is denied. -/
theorem rest (existsRest enter : Prop)
    (seventh : existsRest)
    (oath : ¬enter) : ¬(existsRest → enter) := by
  exact fun h => oath (h seventh)

/-! Heb.4.12 Heb.4.13 |  | Can a creature hide an intention from the examiner?
The account joins discernment of thoughts with the exposure of every creature. If a hidden thought required escaping that scrutiny, universal exposure rules it out. -/
theorem word (seen hidden : Nat → Prop)
    (openly : ∀ n, seen n)
    (escape : ∀ n, hidden n → ¬seen n) : ¬∃ n, hidden n := by
  exact fun ⟨n,h⟩ => escape n h (openly n)

/-! Heb.5.4 Heb.5.5 Heb.5.6 Heb.5.7 Heb.5.8 Heb.5.9 Heb.5.10 | aaron jesus melchizedek | How can the comparison with Aaron coexist with a different priestly order?
The point shared with Aaron is divine calling. The subsequent citation names the order of Melchisedech, and the account of obedience returns to that appointment. The rule against self-appointment applies to both called priests. -/
theorem call (called self : Talmud.Person → Prop)
    (rule : ∀ p, called p → ¬self p)
    (first : called Catalog.aaron)
    (second : called Catalog.jesus) : ¬self Catalog.aaron ∧ ¬self Catalog.jesus := by
  exact ⟨rule _ first,rule _ second⟩

/-! Heb.6.4 Heb.6.5 Heb.6.6 Heb.6.9 Heb.6.10 Heb.6.11 |  | Does the warning place every reader among those who fell away?
Illumination and tasting precede the condition of falling away. Confidence about the readers’ service and the appeal for perseverance leave that condition to be established separately. -/
theorem warning : ¬(∀ (tasted fell renewed : Prop), (tasted ∧ fell → ¬renewed) → tasted → ¬renewed) := by
  exact fun h => h True False True (fun a => a.2.elim) trivial trivial

/-! Heb.7.1 Heb.7.2 Heb.7.3 Heb.7.4 Heb.7.5 Heb.7.6 Heb.7.7 | abraham melchizedek jerusalem levi | How does the blessing establish the direction of the comparison?
The king of Salem receives Abraham’s tithe and blesses the holder of the promises. The stated rule places the one blessed below the one blessing. Reversing the blessing under the same rule would contradict the ranking. -/
theorem blessing (blesses : Talmud.Person → Talmud.Person → Prop)
    (rank : Talmud.Person → Nat)
    (order : ∀ x y, blesses x y → rank y < rank x)
    (given : blesses Catalog.melchizedek Catalog.abraham) : ¬blesses Catalog.abraham Catalog.melchizedek := by
  intro reverse; exact Nat.lt_asymm (order _ _ given) (order _ _ reverse)

/-! Heb.7.8 Heb.7.9 Heb.7.10 | levi abraham melchizedek | In what sense can a receiver of tithes also pay one?
The writer qualifies Levi’s payment through his ancestor. The model passes the payment to Levi through representation, keeping that predicate distinct from a personal transfer. -/
theorem tithe (pays represented : Talmud.Person → Talmud.Person → Prop)
    (via : ∀ x, pays Catalog.abraham x → represented Catalog.levi x)
    (transfer : pays Catalog.abraham Catalog.melchizedek) : ∃ x, pays Catalog.abraham x ∧ represented Catalog.levi x := by
  exact ⟨_,transfer,via _ transfer⟩

/-! Heb.7.12 Heb.7.13 Heb.7.14 | judah levi | What follows for the law if the priesthood moves to a different tribe?
The text identifies Juda as the tribe of origin and links a change of priesthood to a change of law. Under that rule, retaining the law unchanged would rule out the transfer. -/
theorem tribe (changed : Prop)
    (transfer : Catalog.levi ≠ Catalog.judah → changed) : changed := by
  exact transfer (by decide)

/-! Heb.7.26 Heb.7.27 Heb.7.28 Heb.10.11 Heb.10.12 Heb.10.13 Heb.10.14 | jesus | Can the single offering be counted as a fresh offering on each day?
The contrast is between repeated priestly service and a single offering followed by waiting. A schedule of one fresh offering daily already exceeds one after the first day. -/
theorem daily (days offerings : Nat)
    (period : 2 ≤ days)
    (schedule : offerings = days) : offerings ≠ 1 := by
  omega

/-! Heb.8.1 Heb.8.2 Heb.8.5 Heb.8.6 | holy-place moses | Which way does the comparison of sanctuary and pattern run?
Moses is told to follow the pattern shown to him. The heavenly ministry and the earthly copy have different roles. If a copy depends strictly on an earlier pattern, the dependency cannot run both ways. -/
theorem pattern (time : Nat → Nat)
    (copy : Nat → Nat → Prop)
    (earlier : ∀ x y, copy x y → time y < time x) : ∀ x y, copy x y → ¬copy y x := by
  exact fun x y a b => Nat.lt_asymm (earlier x y a) (earlier y x b)

/-! Heb.8.10 Heb.8.11 Heb.10.15 Heb.10.16 Heb.10.17 Heb.10.18 | israel | How does the repeated covenant promise support the end of offerings for sin?
Writing the laws within and knowledge of God introduce the promise. The later citation adds remembrance of sins no more. Reading that as remission allows the final rule about offerings to apply. -/
theorem covenant (forgotten remitted offering : Prop)
    (promise : forgotten)
    (reading : forgotten → remitted)
    (rule : remitted → ¬offering) : ¬offering := by
  exact rule (reading promise)

/-! Heb.9.1 Heb.9.2 Heb.9.3 Heb.9.4 Heb.9.5 Heb.9.6 | holy-place most-holy-place aaron cherub | How many kinds of contents does the account place in the ark?
After distinguishing the two rooms the description places the pot of manna, Aaron’s rod and the tables inside the ark. The cherubim are above it. The count treats the tables as one category. -/
theorem ark : ["pot","rod","tables"].eraseDups.length = 3 ∧ "cherubim" ∉ ["pot","rod","tables"] := by
  decide

/-! Heb.9.6 Heb.9.7 Heb.9.8 Heb.9.11 | holy-place | Does ordinary access to the first room establish access to the inner room?
Regular service in the first room and restricted entry to the second precede the comparison with the greater tabernacle. A priest serving only in the first suffices to defeat a general access rule. -/
theorem veil (outer inner : Nat → Prop)
    (ordinary : ∃ p, outer p ∧ ¬inner p) : ¬(∀ p, outer p → inner p) := by
  obtain ⟨p,o,i⟩ := ordinary; exact fun h => i (h p o)

/-! Heb.9.22 |  | Does the qualification about purification weaken the separate claim about remission?
The phrase almost all qualifies purification. The claim about remission requires shedding of blood. Its contrapositive excludes remission when shedding is absent, without requiring a universal claim about purification. -/
theorem blood (remission shedding : Prop)
    (necessary : ¬shedding → ¬remission) : remission → shedding := by
  exact fun h => Classical.byContradiction fun n => necessary n h

/-! Heb.9.27 Heb.9.28 | jesus | Does the second appearance require a second offering?
The comparison with death once and judgment afterward distinguishes the count of offerings from the count of appearances. A second appearance can follow one offering. -/
theorem appearance (offered appeared : Nat)
    (once : offered = 1)
    (again : appeared = 2) : appeared = offered + 1 ∧ offered < appeared := by
  omega

/-! Heb.10.24 Heb.10.25 Heb.10.30 Heb.10.31 Heb.10.32 Heb.10.33 Heb.10.34 Heb.10.37 |  | Does public suffering preclude solidarity with others?
The call to assemble and encourage one another is followed by a warning about judgment and a reminder of earlier endurance. The readers bore public reproach and shared the burdens of prisoners while awaiting the coming one. -/
theorem solidarity (suffer help : Prop)
    (trial : suffer)
    (care : help) : ¬(suffer → ¬help) := by
  exact fun h => h trial care

/-! Heb.11.1 Heb.11.2 Heb.11.3 Heb.11.4 | abel cain | How does Abel’s example relate to the opening claim about testimony?
Faith is associated with testimony before the examples of creation and Abel’s offering. The account singles out Abel in the comparison with Cain. That supplies a named witness without a claim about every offering. -/
theorem abel (faith witness : Talmud.Person → Prop)
    (instanceOf : faith Catalog.abel)
    (testimony : witness Catalog.abel) : ∃ p, p ≠ Catalog.cain ∧ faith p ∧ witness p := by
  exact ⟨Catalog.abel,by decide,instanceOf,testimony⟩

/-! Heb.11.8 Heb.11.9 Heb.11.10 | abraham isaac israel | Does obedience to the call require knowing the destination?
Abraham departs without knowing where he is going. The later dwelling with Isaac and Jacob and the expectation of a city distinguish a promised future from knowledge at departure. -/
theorem journey (obeys knows : Talmud.Person → Prop)
    (went : obeys Catalog.abraham)
    (unknown : ¬knows Catalog.abraham) : ¬(∀ p, obeys p → knows p) := by
  exact fun h => unknown (h _ went)

/-! Heb.11.17 Heb.11.18 Heb.11.19 | abraham isaac | Why does the possibility of raising Isaac matter to the promise?
The promise is traced through Isaac. Abraham reasons that God can raise the dead. If irreversible loss requires that restoration be impossible, this reasoning blocks that conclusion. -/
theorem trial (canRaise irreversible : Talmud.Person → Prop)
    (hope : canRaise Catalog.isaac)
    (finality : irreversible Catalog.isaac → ¬canRaise Catalog.isaac) : ¬irreversible Catalog.isaac := by
  exact fun h => finality h hope

/-! Heb.11.20 Heb.11.21 Heb.11.22 | isaac israel esau joseph | Which recipient of Isaac’s blessing becomes the next giver?
Isaac blesses Jacob and Esau. Jacob then blesses Joseph’s sons before the account turns to Joseph’s own dying instructions. Jacob is indexed under Israel. -/
theorem blessings (blesses : Talmud.Person → Talmud.Person → Prop)
    (sons : Talmud.Person → Prop)
    (father : blesses Catalog.isaac Catalog.israel)
    (grandsons : sons Catalog.israel) : ∃ p, blesses Catalog.isaac p ∧ sons p ∧ p ≠ Catalog.esau := by
  exact ⟨_,father,grandsons,by decide⟩

/-! Heb.11.24 Heb.11.25 Heb.11.26 Heb.11.27 Heb.11.28 | moses egypt passover | Which preference explains the refusal of royal status?
Moses chooses affliction with the people over temporary pleasure and values reproach above Egypt’s wealth. The departure and paschal observance follow. A strict preference cannot also run in reverse. -/
theorem choice (reproach treasure : Nat)
    (preferred : treasure < reproach) : ¬reproach ≤ treasure := by
  omega

/-! Heb.11.29 Heb.11.30 Heb.11.31 | red-sea egypt jericho rahab | Does attempting the same crossing guarantee the same outcome?
The account places the sea crossing before Jericho and Rahab. The Egyptians’ attempt ends in drowning. That counterexample defeats an inference from attempting the passage to arriving safely. -/
theorem crossing (attempt safe : String → Prop)
    (tried : attempt Catalog.egypt.slug)
    (drowned : ¬safe Catalog.egypt.slug) : ¬(∀ p, attempt p → safe p) := by
  exact fun h => drowned (h _ tried)

/-! Heb.11.32 | gideon barak samson jephthah david samuel | How many individuals precede the collective mention of the prophets?
Gedeon, Barac, Samson, Jephthe, David and Samuel each have an individual entry. The final collective phrase supplies no additional individual name. -/
theorem witnesses : [Catalog.gideon,Catalog.barak,Catalog.samson,Catalog.jephthah,Catalog.david,Catalog.samuel].eraseDups.length = 6 := by
  decide

/-! Heb.11.33 Heb.11.34 Heb.11.35 Heb.11.36 Heb.11.37 Heb.11.38 Heb.11.39 Heb.11.40 |  | Does the testimony of faith guarantee escape from the sword?
The catalogue includes both escape from the sword and death by it. The closing commendation embraces both groups while distinguishing approval from receipt of the promise. -/
theorem sword (praised escaped : Nat → Prop)
    (saved : ∃ p, praised p ∧ escaped p)
    (lost : ∃ p, praised p ∧ ¬escaped p) : ∃ x y, praised x ∧ praised y ∧ x ≠ y := by
  obtain ⟨x,h,e⟩ := saved; obtain ⟨y,k,n⟩ := lost; exact ⟨x,y,h,k,fun eq => n (eq ▸ e)⟩

/-! Heb.12.3 Heb.12.4 Heb.12.5 Heb.12.6 Heb.12.7 Heb.12.9 Heb.12.10 Heb.12.11 |  | Why need painful discipline and later fruit be consistent?
The appeal to endurance recalls resistance and the discipline of children. The comparison with earthly fathers places grief in the present and fruit afterward. A later change of condition requires two times. -/
theorem discipline (pain : Nat → Prop) (now later : Nat)
    (grief : pain now)
    (relief : ¬pain later) : now ≠ later := by
  intro h; subst now; exact relief grief

/-! Heb.12.14 |  | Does the exhortation make holiness a necessary condition for seeing God?
The call to peace and holiness adds that without holiness no one sees God. Its contrapositive supplies a necessity without promising sight to every holy person. -/
theorem holiness (holy sees : Nat → Prop)
    (without : ∀ p, ¬holy p → ¬sees p) : ∀ p, sees p → holy p := by
  exact fun p h => Classical.byContradiction fun n => without p n h

/-! Heb.12.23 Heb.12.24 Heb.12.29 | jesus abel | Can the two voices in the comparison be ranked equally?
The assembly before the judge hears the comparison between the mediator’s blood and Abel’s. The chapter closes with the image of consuming fire. Reading better as strict rules out an equal ranking. -/
theorem voices (rank : Talmud.Person → Nat)
    (better : rank Catalog.abel < rank Catalog.jesus) : rank Catalog.abel ≠ rank Catalog.jesus := by
  exact Nat.ne_of_lt better

/-! Heb.13.1 Heb.13.2 Heb.13.3 Heb.13.4 |  | Does a call to brotherly love exhaust the opening instructions?
Hospitality and remembrance of prisoners follow brotherly love, before the charge about marriage. Treating each duty separately shows why the first alone cannot establish observance of all four. -/
theorem duties : ¬(∀ (love welcome remember honour : Prop), love → love ∧ welcome ∧ remember ∧ honour) := by
  exact fun h => (h True False True True trivial).2.1

/-! Heb.13.7 Heb.13.8 Heb.13.9 Heb.13.10 Heb.13.14 | jesus | Does the lasting identity of Jesus imply a lasting city here?
The appeal to remember leaders and resist strange teachings places an affirmation of constancy alongside the account of the altar. The later search for a city explicitly denies a permanent city here. -/
theorem city (unchanged localCity : Prop)
    (same : unchanged)
    (seek : ¬localCity) : ¬(unchanged → localCity) := by
  exact fun h => seek (h same)

/-! Heb.13.17 Heb.13.18 Heb.13.19 Heb.13.20 Heb.13.21 Heb.13.22 |  | What is the requested equipment for doing the divine will?
The calls for obedience and prayer lead to a blessing asking for fitness in every good work before the appeal to bear the exhortation. Under that petition every particular good work falls within its scope. -/
theorem prayer (good equipped : Nat → Prop)
    (petition : ∀ work, good work → equipped work)
    (instanceOf : ∃ work, good work) : ∃ work, good work ∧ equipped work := by
  obtain ⟨w,h⟩ := instanceOf; exact ⟨w,h,petition w h⟩

/-! Heb.13.23 Heb.13.24 Heb.13.25 | timothy italy | Does the greeting from Italy make the visit with Timothy unconditional?
The visit is tied to Timothy’s prompt arrival. The greeting from Italy and the final blessing supply no arrival premise. A greeting alone therefore cannot force the visit by that conditional. -/
theorem greeting : ¬(∀ (arrival visit greeting : Prop), (arrival → visit) → greeting → visit) := by
  exact fun h => h False False True id trivial

end Bible.HebrewsWitnesses
