import Bible.Catalog

namespace Bible.RomansFaith

/-! Rom.3.1 Rom.3.2 Rom.3.3 Rom.3.4 Psa.50.6 | judah | What remains of the advantage claimed for the Jew if some have not believed?
The reference to judgment in Psalm 50 follows the question about divine truth. The first advantage Paul names is custody of the divine words. He considers the unbelief of some and denies that it cancels divine fidelity. A group may hold a trust even when one member fails to believe. The argument needs no premise of unanimous response. -/
theorem trust (entrusted : Talmud.Person → Prop)
    (memberOf : Nat → Talmud.Person → Prop)
    (believes : Nat → Prop)
    (faithful : Prop)
    (gift : entrusted Catalog.judah)
    (someFail : ∃ n, memberOf n Catalog.judah ∧ ¬ believes n)
    (trueWord : faithful) :
    entrusted Catalog.judah ∧ faithful ∧ ¬ (∀ n, memberOf n Catalog.judah → believes n) := by
  obtain ⟨n,member,miss⟩ := someFail
  exact ⟨gift,trueWord,fun h => miss (h n member)⟩

/-! Rom.3.5 Rom.3.6 |  | What assumption drives the reply to the charge of injustice?
An objection asks whether wrath is unjust when human injustice displays divine justice. Paul tests the consequence for judging the world. On the premise that injustice would disqualify the judge, retaining judgment excludes the charge. -/
theorem world (unjust canJudge displays : Prop)
    (bar : unjust → ¬ canJudge)
    (world : canJudge)
    (concession : displays) : ¬ unjust ∧ ¬ (displays → unjust) := by
  grind

/-! Rom.3.7 Rom.3.8 |  | Does a good result give permission to lie?
Paul moves from a lie that occasions a display of truth to a maxim attributed to him by others. He repudiates permission to do evil for a good result. Granting the proposed result in this instance still leaves the act open to judgment. It supplies a counterexample to the proposed maxim. -/
theorem ends (goodResult permitted judged : Nat → Prop)
    (lie : Nat)
    (gain : goodResult lie)
    (liable : judged lie)
    (incompatible : judged lie → ¬ permitted lie) :
    ¬ (∀ act, goodResult act → permitted act) := by
  exact fun h => incompatible liable (h lie gain)

/-! Rom.3.1 Rom.3.2 Rom.3.9 Rom.3.10 Rom.3.11 Rom.3.12 Psa.13.1 Psa.13.2 Psa.13.3 | judah greeks-nt | How can custody of the words coexist with a common charge against Jews and Greeks?
The earlier answer names an advantage in what was entrusted. The later answer applies the charge of sin to both peoples. The claim that none is just removes the possibility of inferring exemption from custody. The two questions concern different predicates. -/
theorem advantage (entrusted : Talmud.Person → Prop)
    (line : Nat → Talmud.Person → Prop)
    (among : Nat → Catalog.Entry → Prop)
    (underSin : Nat → Prop)
    (j g : Nat)
    (gift : entrusted Catalog.judah)
    (pair : line j Catalog.judah ∧ among g Catalog.«greeks-nt»)
    (charge : ∀ n, underSin n) :
    underSin g ∧ among g Catalog.«greeks-nt» ∧ ¬ (entrusted Catalog.judah → ∀ n, line n Catalog.judah → ¬ underSin n) := by
  exact ⟨charge _,pair.2,fun h => h gift j pair.1 (charge _)⟩

/-! Rom.3.10 Rom.3.11 Rom.3.12 Rom.3.13 Rom.3.14 Rom.3.15 Rom.3.16 Rom.3.17 Rom.3.18 Psa.13.3 |  | How does the chain of citations extend beyond speech?
The English Psalm 13:3 gathers these lines in one verse. In Romans, throat, tongue, lips and mouth are followed by feet and paths of violence. The final image concerns the eyes. Reading the clauses in order shows that even the last charge about speech precedes two further kinds of evidence. The argument about conduct extends beyond the words a person utters. -/
theorem catalogue (mouth feet eyes : Nat)
    (locations : mouth = 14 ∧ feet = 15 ∧ eyes = 18) :
    mouth < feet ∧ feet < eyes ∧ eyes - mouth = 4 := by
  omega

/-! Rom.3.19 Rom.3.20 Rom.3.21 |  | Can the law expose sin and also bear witness to justice?
Paul places speech to those under the law alongside universal accountability. He distinguishes knowledge of sin through the law, a denied route to justification by works, and the testimony of law and prophets to justice now disclosed. A witness to a result need not be a sufficient means of attaining it. -/
theorem witness (speaks accountable knowsSin justifiedByWorks testifies : Prop)
    (word : speaks)
    (scope : speaks → accountable ∧ knowsSin)
    (limit : ¬ justifiedByWorks)
    (witness : testifies) : accountable ∧ knowsSin ∧ ¬ (testifies → justifiedByWorks) := by
  grind

/-! Rom.3.21 Rom.3.22 Rom.3.23 Rom.3.24 | jesus | How does the lack of distinction bear on two believers?
Paul says all have sinned and locates redemption in Jesus. He extends the manifested justice to all who believe. Under that description two believers share both the need and the offered remedy, whatever distinguishes them on other grounds. -/
theorem distinction (believes sinned : Nat → Prop)
    (redeemedThrough : Nat → Talmud.Person → Prop)
    (need : ∀ n, sinned n)
    (gift : ∀ n, believes n → redeemedThrough n Catalog.jesus) :
    ∀ a b, believes a → believes b → sinned a ∧ sinned b ∧ redeemedThrough a Catalog.jesus ∧ redeemedThrough b Catalog.jesus := by
  exact fun a b first second => ⟨need a,need b,gift a first,gift b second⟩

/-! Rom.3.24 Rom.3.25 Rom.3.26 | jesus | What two roles does the account of forbearance bring together?
The passage joins remission of former sins with a present showing of justice. The stated aim combines being just and justifying the one of the faith of Jesus. On those premises a justified believer is a witness against treating the two roles as incompatible. -/
theorem forbearance (just : Prop)
    (ofFaith : Nat → Talmud.Person → Prop)
    (justified : Nat → Prop)
    (n : Nat)
    (present : just)
    (person : ofFaith n Catalog.jesus)
    (rule : ∀ x, ofFaith x Catalog.jesus → justified x) :
    just ∧ ¬ (just → ∀ x, ¬ justified x) := by
  exact ⟨present,fun h => h present n (rule n person)⟩

/-! Rom.3.27 Rom.3.28 Rom.3.29 Rom.3.30 Rom.3.31 | judah gentile | How does Paul exclude boasting while retaining the law?
The law of faith excludes boasting. One God justifies circumcised and uncircumcised through faith, so the answer to the question about Gentiles rules out an exclusive claim. Paul concludes that faith establishes the law. Distinguishing the exclusion of boasting from the destruction of the law preserves both conclusions. -/
theorem oneGod (faith boasting established : Prop)
    (godOfLine : Talmud.Person → Nat)
    (godOfPeople : Catalog.Entry → Nat)
    (one : godOfLine Catalog.judah = godOfPeople Catalog.gentile)
    (exclude : faith → ¬ boasting)
    (uphold : faith → established) :
    faith → established ∧ ¬ boasting ∧ ∃ n, godOfLine Catalog.judah = n ∧ godOfPeople Catalog.gentile = n := by
  exact fun h => ⟨uphold h,exclude h,_,one,rfl⟩

end Bible.RomansFaith
