import Bible.Catalog

namespace Bible.BreadAndBasin

/-! Jhn.6.25 Jhn.6.26 Jhn.6.27 | jesus | Does seeking Jesus after the crossing establish why the crowd came?
The reply distinguishes looking for another meal from understanding a sign. A case motivated by the meal defeats a universal inference from seeking to understanding. -/
theorem motive (seek fed understood : Prop) (pursuit : seek ∧ fed) (reply : ¬ understood) :
    ¬ (seek → understood) := by
  exact fun claim => reply (claim pursuit.1)

/-! Jhn.6.27 Jhn.6.28 Jhn.6.29 Jhn.6.30 | jesus | What happens to the question about many works?
Represent the reply as requiring belief in the one sent. If that is the stipulated work, asking for further signs is insufficient while belief remains absent. -/
theorem work (work believe ask : Prop) (reply : work → believe) (request : ask)
    (waiting : ¬ believe) : ¬ (ask → work) := by
  exact fun h => waiting (reply (h request))

/-! Jhn.6.30 Jhn.6.31 Jhn.6.32 Jhn.6.33 Jhn.6.34 Exo.16.4 Psa.77.24 | jesus moses | Does citing bread in the wilderness identify Moses as its giver?
The reply distinguishes the person through whom the account was given from the giver. With the source identified as the Father, attribution to Moses requires an identification the discourse excludes. -/
theorem manna {Giver : Type} (source father moses : Giver) (reply : source = father)
    (distinct : father ≠ moses) : source ≠ moses := by
  exact fun eq => distinct (reply.symm.trans eq)

/-! Jhn.6.35 Jhn.6.36 Jhn.6.40 | jesus | Does seeing alone secure the promised result?
An instance of seeing without believing shows that the two premises in the promise cannot be reduced to seeing alone. -/
theorem seeing (see trust : Prop) (seen : see) (doubt : ¬ trust) : ¬ (see → see ∧ trust) := by
  exact fun h => doubt (h seen).2

/-! Jhn.6.37 Jhn.6.38 Jhn.6.39 Jhn.6.40 | jesus | Can a person given to the Son fall outside both promises?
The passage joins coming without rejection to being raised. Trace both conclusions for an arbitrary member of the group. -/
theorem given {Person : Type} (given come rejected raised : Person → Prop)
    (draw : ∀ p, given p → come p) (keep : ∀ p, come p → ¬ rejected p)
    (last : ∀ p, given p → raised p) : ∀ p, given p → ¬ rejected p ∧ raised p := by
  exact fun p h => ⟨keep p (draw p h),last p h⟩

/-! Jhn.6.41 Jhn.6.42 Jhn.6.43 Jhn.6.44 Jhn.6.45 Jhn.6.46 Isa.54.13 | jesus isaiah | How are hearing, learning and being drawn related?
The citation about being taught introduces the claim that whoever hears and learns comes. The preceding condition on coming gives a further inference about being drawn. -/
theorem taught (hear learn come drawn : Prop) (lesson : hear ∧ learn → come)
    (necessary : come → drawn) : ¬ drawn → hear → ¬ learn := by
  exact fun n h l => n (necessary (lesson ⟨h,l⟩))

/-! Jhn.6.47 Jhn.6.48 Jhn.6.49 Jhn.6.50 Jhn.6.51 Jhn.6.52 Jhn.6.59 Jhn.6.60 | jesus capernaum | What contrast does the fate of the ancestors establish?
The account of those who ate manna and died supplies a counterexample to a general promise about any bread. A particular bread is the subject of the later promise. -/
theorem mortal {Person : Type} (ate died : Person → Prop) (fathers : ∃ p, ate p ∧ died p) :
    ¬ ∀ p, ate p → ¬ died p := by
  obtain ⟨p,h,d⟩ := fathers
  exact fun rule => rule p h d

/-! Jhn.6.52 Jhn.6.53 Jhn.6.54 Jhn.6.55 Jhn.6.56 Jhn.6.57 Jhn.6.58 | jesus | How do the negative and positive conditions on eating and drinking fit together?
For this comparison identify having life and the promised life as one predicate. The negative formulation rules out life without both acts, and the next verse supplies the other direction. -/
theorem both (eat drink life : Prop) (warning : ¬ (eat ∧ drink) → ¬ life)
    (promise : eat ∧ drink → life) : life ↔ eat ∧ drink := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro missing
    exact warning missing h
  · exact promise

/-! Jhn.6.61 Jhn.6.62 Jhn.6.63 Jhn.6.64 Jhn.6.65 Jhn.6.66 Jhn.6.67 Jhn.6.68 | jesus peter | Does the departure of many settle the answer of the twelve?
The narrative singles out the twelve for a question. A departure by one disciple cannot imply a departure by all when another remains. -/
theorem depart {Person : Type} (leaves : Person → Prop) (someLeft : ∃ p, leaves p)
    (oneRemains : ∃ p, ¬ leaves p) : ∃ a b, a ≠ b ∧ leaves a ∧ ¬ leaves b := by
  obtain ⟨a,h⟩ := someLeft
  obtain ⟨b,n⟩ := oneRemains
  exact ⟨a,b,fun eq => n (eq ▸ h),h,n⟩

/-! Jhn.6.68 Jhn.6.69 Jhn.6.70 Jhn.6.71 Jhn.6.72 Jhn.13.2 | jesus peter judas | Does inclusion among the twelve exclude betrayal?
The narrator identifies Judas as a member of the chosen group who would betray Jesus. Peter’s answer cannot establish that every member will remain loyal. -/
theorem twelve (chosen betrays : Talmud.Person → Prop) (one : chosen Catalog.judas)
    (future : betrays Catalog.judas) : ¬ ∀ p, chosen p → ¬ betrays p := by
  exact fun rule => rule _ one future

/-! Jhn.7.37 Jhn.7.38 Jhn.7.39 | jesus | What does the narrator identify with the rivers of living water?
Read the water promise through the narrator’s explanation about the Spirit. This interpretation connects a condition on belief with a prospective gift. -/
theorem rivers (believes streams gift : Prop) (promise : believes → streams)
    (gloss : streams ↔ gift) : (believes → gift) ∧ (¬ gift → ¬ believes) := by
  exact ⟨fun b => gloss.mp (promise b),fun n b => n (gloss.mp (promise b))⟩

/-! Jhn.7.40 Jhn.7.41 Jhn.7.42 Jhn.7.43 Jhn.7.44 | jesus galilee bethlehem david | What premise would make the objection about Galilee conclusive?
The argument would need residence in Galilee to exclude birth in Bethlehem. Merely reporting one location and requiring the other does not supply that premise. -/
theorem origins (galilee bethlehem : Prop) (known : galilee) :
    (galilee → ¬ bethlehem) ↔ ¬ bethlehem := by
  exact ⟨fun h => h known,fun n _ => n⟩

/-! Jhn.13.1 Jhn.13.2 Jhn.13.3 Jhn.13.4 Jhn.13.5 Jhn.13.6 Jhn.13.7 Jhn.13.12 | jesus peter | When is the meaning of the basin explained?
The action precedes the explanation after the return to the table. The interval splits at the end of the washing. -/
theorem basin (beginWash finished explained : Nat) (a : beginWash < finished) (b : finished ≤ explained) :
    beginWash < explained ∧ explained - beginWash = finished - beginWash + (explained - finished) := by
  omega

/-! Jhn.13.6 Jhn.13.7 Jhn.13.8 Jhn.13.9 Jhn.13.10 | peter jesus | Why does Peter abandon the refusal?
The condition that refusing the washing excludes a share conflicts with both refusing and having a share. It does not require the additional washing Peter requests. -/
theorem peter (refuse share : Prop) (condition : refuse → ¬ share) : share → ¬ refuse := by
  exact fun h r => condition r h

/-! Jhn.13.10 Jhn.13.11 Jhn.13.18 Psa.40.10 | judas jesus | How does the qualification about the group affect the claim about cleanness?
One exception among those at table prevents a universal conclusion. This is compatible with a positive claim about other members. -/
theorem exception (present clean : Talmud.Person → Prop) (atTable : present Catalog.judas)
    (exceptional : ¬ clean Catalog.judas) : ¬ ∀ p, present p → clean p := by
  exact fun rule => exceptional (rule _ atTable)

/-! Jhn.13.12 Jhn.13.13 Jhn.13.14 Jhn.13.15 Jhn.13.16 Jhn.13.17 | jesus | Does knowing the example by itself discharge the instruction?
The blessing is conditional on doing what is known. If knowledge is present while the blessing is absent, acting as instructed would contradict the conditional. -/
theorem exampleGiven (know doIt blessed : Prop) (promise : know → doIt → blessed) :
    know → ¬ blessed → ¬ doIt := by
  exact fun k n d => n (promise k d)

/-! Jhn.13.18 Jhn.13.19 Jhn.13.20 | jesus | How far does receiving the messenger extend?
Compose the two statements about receiving an envoy. The result applies to those actually sent. -/
theorem envoy (receiveEnvoy receiveSon receiveSender : Prop)
    (first : receiveEnvoy → receiveSon) (next : receiveSon → receiveSender) :
    ¬ receiveSender → ¬ receiveEnvoy := by
  exact fun n e => n (next (first e))

/-! Jhn.19.28 Jhn.19.29 Jhn.19.30 Psa.68.22 | jesus | What feature of the psalm is recalled in the account of thirst?
The psalm pairs thirst with vinegar. The narrative puts the expression of thirst before receiving the vinegar and the declaration of completion after it. -/
theorem thirst (thirst vinegar finished : Nat) (a : thirst < vinegar) (b : vinegar < finished) :
    thirst < finished ∧ finished - thirst ≥ 2 := by
  omega

/-! Jhn.19.31 Jhn.19.32 Jhn.19.33 Jhn.19.34 Jhn.19.35 | jesus | Does the witness claim to have seen only water?
The narrator reports blood and water together and distinguishes what was seen from the response sought from readers. The report alone rules out a water-only description. -/
theorem witness (blood water : Prop) (seen : blood ∧ water) : ¬ (water ∧ ¬ blood) := by
  exact fun h => h.2 seen.1

/-! Jhn.19.33 Jhn.19.34 Jhn.19.35 Jhn.19.36 Jhn.19.37 Exo.12.46 Num.9.12 Psa.33.21 Zec.12.10 | jesus | How does the narrator distinguish the two scriptural correspondences?
One correspondence concerns an unbroken bone, the other the object of the gaze. List both under the narrator’s reading, with no claim that the first observation alone proves the second. -/
theorem scriptures (intact seen first second : Prop) (a : intact → first) (b : seen → second)
    (events : intact ∧ seen) : first ∧ second := by
  exact ⟨a events.1,b events.2⟩

end Bible.BreadAndBasin
