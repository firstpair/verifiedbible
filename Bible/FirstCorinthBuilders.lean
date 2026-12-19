import Bible.Catalog

namespace Bible.FirstCorinthBuilders

/-! 1Co.3.1 1Co.3.2 1Co.3.3 1Co.3.4 | jesus paul apollos | What evidence does Paul give for continuing the earlier diagnosis?
Milk was given because they were unable to take solid food. Paul cites present envy and the rival claims to Paul and Apollo to explain why he still addresses the Corinthians as little ones in Christ. The same diagnosis at two times leaves membership in Christ intact. -/
theorem milk (inChrist alignedWith : Talmud.Person → Prop)
    (ableThen ableNow envy : Prop)
    (members : inChrist Catalog.jesus)
    (old : ¬ ableThen)
    (parties : alignedWith Catalog.paul ∧ alignedWith Catalog.apollos)
    (sign : alignedWith Catalog.paul → alignedWith Catalog.apollos → envy)
    (test : envy → ¬ ableNow) : inChrist Catalog.jesus ∧ ¬ ableThen ∧ ¬ ableNow := by
  grind

/-! 1Co.3.4 1Co.3.5 1Co.3.6 1Co.3.7 | paul apollos | Does the source of growth change when the worker changes?
Paul and Apollo are described as ministers. One plants and the other waters. Treat the planting and watering as two contributions to one crop. The two workers are distinct even though the increase is attributed to the same source for both contributions. -/
theorem planters (minister plants waters : Talmud.Person → Prop)
    (source : Talmud.Person → Nat)
    (god : Nat)
    (first : minister Catalog.paul ∧ plants Catalog.paul)
    (other : minister Catalog.apollos ∧ waters Catalog.apollos)
    (seed : ∀ p, plants p → source p = god)
    (water : ∀ p, waters p → source p = god) :
    ∃ a b, a ≠ b ∧ minister a ∧ minister b ∧ source a = source b := by
  exact ⟨Catalog.paul,Catalog.apollos,by decide,first.1,other.1,(seed _ first.2).trans (water _ other.2).symm⟩

/-! 1Co.3.6 1Co.3.7 1Co.3.8 1Co.3.9 | paul apollos | Does unity in the field imply equal amounts of labor?
The planter and the one watering are one in their work on God's field. Reward is stated in relation to each worker’s own labor. Even if reward is modeled by the same function for both, common work by itself cannot force equal rewards. An example with unequal labor tests that inference without assigning actual rewards. -/
theorem watering (field : Talmud.Person → Nat)
    (together : field Catalog.paul = field Catalog.apollos) :
    ∃ labor reward : Talmud.Person → Nat, (∀ p, reward p = labor p) ∧ field Catalog.paul = field Catalog.apollos ∧ reward Catalog.paul ≠ reward Catalog.apollos := by
  refine ⟨fun p => if p.slug = Catalog.paul.slug then 1 else 2,fun p => if p.slug = Catalog.paul.slug then 1 else 2,fun _ => rfl,together,?_⟩
  decide

/-! 1Co.3.9 1Co.3.10 1Co.3.11 1Co.3.12 | jesus | How does one foundation constrain a succession of builders?
The image shifts from a field to a building. One lays the foundation and another builds upon it. Paul names Jesus as the one allowable foundation. Even if the workers use different materials, this restriction forces agreement on the base. -/
theorem foundation (base : Nat → Talmud.Person)
    (material : Nat → Nat)
    (lays : Nat → Prop)
    (a b : Nat)
    (sole : ∀ n, lays n → base n = Catalog.jesus)
    (workers : lays a ∧ lays b)
    (different : material a ≠ material b) : base a = base b ∧ a ≠ b := by
  exact ⟨(sole _ workers.1).trans (sole _ workers.2).symm,fun h => different (congrArg material h)⟩

/-! 1Co.3.12 1Co.3.13 1Co.3.14 1Co.3.15 |  | Can the work be lost while the builder is saved?
Six materials introduce the test of a builder's work. What survives brings a reward. For work that burns Paul speaks separately of the loss and the builder’s deliverance. Thus even on an exhaustive division between survival and burning, failure of the work need not imply the loss of its maker. -/
theorem test (stands burned reward loss saved : Prop)
    (test : stands ∨ burned)
    (good : stands → reward)
    (fire : burned → loss ∧ saved) : reward ∨ (loss ∧ saved) := by
  grind

/-! 1Co.3.15 1Co.3.16 1Co.3.17 |  | Why can the warning about violating the temple still have force?
Paul identifies the community as God's holy temple and warns anyone who violates it of destruction. Under the reading in which the builder is saved from destruction, the builder with burned work cannot simply be assigned to the class of violators. The warning has a separate condition. -/
theorem temple (community temple : Nat)
    (violates : Nat → Nat → Prop)
    (burned destroyed : Nat → Prop)
    (builder : Nat)
    (identity : community = temple)
    (warning : ∀ p, violates p temple → destroyed p)
    (fire : burned builder)
    (escape : burned builder → ¬ destroyed builder) : ¬ violates builder community := by
  grind

/-! 1Co.3.18 1Co.3.19 1Co.3.20 1Co.3.21 Job.5.13 Psa.93.11 |  | What do the two citations do to confidence in cleverness?
Job speaks of being caught by one's own craft, the Psalm of the vanity of human thoughts. Paul applies both to worldly wisdom. On the rule that a sufficient ground for boasting must withstand both objections, either citation can defeat the proposed ground. -/
theorem craft (caught vain sufficient : Prop)
    (job : caught)
    (psalm : vain)
    (standard : sufficient → ¬ caught ∧ ¬ vain) : caught ∧ vain ∧ ¬ sufficient := by
  exact ⟨job,psalm,fun h => (standard h).1 job⟩

/-! 1Co.3.21 1Co.3.22 1Co.3.23 | paul apollos peter jesus | Which direction does belonging take at the end of the chapter?
The party slogans had the Corinthians belonging to individual leaders. The closing list places Paul, Apollo and Cephas together among the things belonging to the readers. It then places the readers in relation to Christ and Christ in relation to God. On this reading the list cannot specify just one of the three as theirs. -/
theorem direction (theirs belongTo ofGod : Talmud.Person → Prop)
    (leaders : theirs Catalog.paul ∧ theirs Catalog.apollos ∧ theirs Catalog.peter)
    (closing : belongTo Catalog.jesus ∧ ofGod Catalog.jesus) :
    belongTo Catalog.jesus ∧ ofGod Catalog.jesus ∧ ¬ (∃ p, ∀ q, theirs q → q = p) := by
  refine ⟨closing.1,closing.2,?_⟩
  rintro ⟨p,h⟩
  exact (by decide : Catalog.paul ≠ Catalog.peter) ((h _ leaders.1).trans (h _ leaders.2.2).symm)

end Bible.FirstCorinthBuilders
