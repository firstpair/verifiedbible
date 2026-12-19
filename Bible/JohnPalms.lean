import Bible.Catalog

namespace Bible.JohnPalms

/-! Jhn.12.1 Jhn.12.2 Jhn.12.3 Jhn.12.4 Jhn.12.5 Jhn.12.6 | jesus bethany martha lazarus mary-g3137j judas | Is the value Judas names an amount paid at the supper?
Jesus returns to Bethany six days before Passover. Lazarus is at table and Martha serves. Mary uses a pound of ointment on Jesus. Judas proposes a sale for three hundred pence. A proposed price and a completed transaction have separate roles. Given use of the ointment instead of sale, no such receipts follow. -/
theorem price (visits : Talmud.Person → Catalog.Entry → Prop)
    (serves seated : Talmud.Person → Prop)
    (anoints : Talmud.Person → Talmud.Person → Prop)
    (proposes receives : Talmud.Person → Nat)
    (scene : visits Catalog.jesus Catalog.bethany ∧ serves Catalog.martha ∧ seated Catalog.lazarus)
    (use : anoints Catalog.«mary-g3137j» Catalog.jesus)
    (question : proposes Catalog.judas = 300)
    (unsold : receives Catalog.judas = 0) :
    visits Catalog.jesus Catalog.bethany ∧ serves Catalog.martha ∧ seated Catalog.lazarus ∧ anoints Catalog.«mary-g3137j» Catalog.jesus ∧ proposes Catalog.judas ≠ receives Catalog.judas := by
  exact ⟨scene.1,scene.2.1,scene.2.2,use,by omega⟩

/-! Jhn.12.4 Jhn.12.5 Jhn.12.6 Jhn.12.7 Jhn.12.8 Deu.15.11 | judas jesus | How does the continued presence of poor people affect the objection about Mary’s gift?
The narrator questions the stated motive of Judas. Jesus speaks of burial and contrasts his limited presence with the continuing presence of the poor. In Deuteronomy that continuing need is itself given as a reason for the open hand. A special use of this gift can coexist with a continuing duty. -/
theorem care (objects permits : Talmud.Person → Prop)
    (poorPresent give : Prop)
    (scene : objects Catalog.judas ∧ permits Catalog.jesus)
    (word : poorPresent)
    (law : poorPresent → give) :
    objects Catalog.judas ∧ permits Catalog.jesus ∧ ¬ (permits Catalog.jesus → ¬ give) := by
  grind

/-! Jhn.12.9 Jhn.12.10 Jhn.12.11 Jhn.12.17 Jhn.12.18 Jhn.12.19 | judah jesus lazarus pharisee | What connects the plan against Lazarus with the reception on the road?
The Jews come to see Jesus and also Lazarus. The chief priests consider killing Lazarus because people believe on his account. Witnesses to his coming out of the tomb testify and others come because they have heard. The Pharisees’ remark about the world follows. Witnessing a sign and hearing the report form two links in the account. -/
theorem twoCrowds (visits : Talmud.Person → Talmud.Person → Prop)
    (witness report meets : Talmud.Person → Prop)
    (remarks : Catalog.Entry → Prop)
    (visit : visits Catalog.judah Catalog.jesus ∧ visits Catalog.judah Catalog.lazarus)
    (event : witness Catalog.lazarus)
    (testimony : witness Catalog.lazarus → report Catalog.lazarus)
    (hearing : report Catalog.lazarus → meets Catalog.jesus)
    (reply : remarks Catalog.pharisee) :
    visits Catalog.judah Catalog.jesus ∧ visits Catalog.judah Catalog.lazarus ∧ remarks Catalog.pharisee ∧ meets Catalog.jesus := by
  grind

/-! Jhn.12.12 Jhn.12.13 Jhn.12.14 Jhn.12.15 Jhn.12.16 Zec.9.9 | jesus jerusalem israel | What is understood only after the entry into Jerusalem?
The crowd greets Jesus with palms and calls him king of Israel. The account relates the colt to the words addressed to the daughter of Sion. The disciples remember later that the things written about him had been done to him. Participation at the entry precedes that recognition. -/
theorem colt (comes : Talmud.Person → Catalog.Entry → Prop)
    (kingOf : Talmud.Person → Talmud.Person → Prop)
    (entry glory recallTime : Talmud.Person → Nat)
    (greeting : comes Catalog.jesus Catalog.jerusalem ∧ kingOf Catalog.jesus Catalog.israel)
    (thenLater : entry Catalog.jesus < glory Catalog.jesus ∧ glory Catalog.jesus ≤ recallTime Catalog.jesus) :
    ∃ p, comes p Catalog.jerusalem ∧ kingOf p Catalog.israel ∧ entry p < recallTime p := by
  exact ⟨_,greeting.1,greeting.2,by omega⟩

/-! Jhn.12.20 Jhn.12.21 Jhn.12.22 Jhn.12.23 Jhn.1.44 | gentile philip-g5376g bethsaida galilee andrew jesus | How does the request to see Jesus travel through two disciples?
Visitors among the Gentiles approach Philip of Bethsaida in Galilee. Philip tells Andrew and both tell Jesus. The answer speaks of the hour of glory. The chain identifies two messengers, while leaving unstated whether the visitors obtained a private audience. -/
theorem request (ask : Catalog.Entry → Talmud.Person → Prop)
    (town : Talmud.Person → Catalog.Entry)
    (within : Catalog.Entry → Catalog.Entry → Prop)
    (tells : Talmud.Person → Talmud.Person → Prop)
    (first : ask Catalog.gentile Catalog.«philip-g5376g»)
    (home : town Catalog.«philip-g5376g» = Catalog.bethsaida ∧ within Catalog.bethsaida Catalog.galilee)
    (route : tells Catalog.«philip-g5376g» Catalog.andrew ∧ tells Catalog.andrew Catalog.jesus ∧ tells Catalog.«philip-g5376g» Catalog.jesus) :
    ∃ a b, ask Catalog.gentile a ∧ within (town a) Catalog.galilee ∧ tells a b ∧ tells b Catalog.jesus ∧ tells a Catalog.jesus ∧ a ≠ b := by
  exact ⟨_,_,first,by rw [home.1]; exact home.2,route.1,route.2.1,route.2.2,by decide⟩

/-! Jhn.12.23 Jhn.12.24 Jhn.12.25 Jhn.12.26 |  | What makes death necessary as well as sufficient for fruit in the figure of the grain?
The grain remains alone unless it dies and bears much fruit if it dies. To infer a converse one must exclude being alone and bearing much fruit at once. The application to losing or keeping life and to serving follows the image. The extra premise is stated for the grain alone. -/
theorem grain (dies alone fruit : Prop)
    (first : ¬ dies → alone)
    (second : dies → fruit)
    (opposed : ¬ (alone ∧ fruit)) : fruit ↔ dies := by
  grind

/-! Jhn.12.27 Jhn.12.28 Jhn.12.29 Jhn.12.30 | jesus | Does hearing the voice settle agreement about its source?
After the request for glorification a voice answers. Some hear thunder and others speak of an angel. Jesus says that the voice was for their sake. Classifying the sound differently does not require two different sounds. If the judgments differ, they cannot both be a unanimous classification. -/
theorem voice (explains : Talmud.Person → Prop)
    (hears thunder : Nat → Prop)
    (answer : explains Catalog.jesus)
    (one : ∃ i, hears i ∧ thunder i)
    (other : ∃ j, hears j ∧ ¬ thunder j) :
    explains Catalog.jesus ∧ ¬ (∀ i, hears i → thunder i) ∧ ¬ (∀ i, hears i → ¬ thunder i) := by
  grind

/-! Jhn.12.31 Jhn.12.32 Jhn.12.33 Jhn.12.34 Jhn.12.35 Jhn.12.36 | jesus | What time limit accompanies the answer to the question about being lifted up?
The narrator explains lifting up in terms of death. The crowd asks how this fits the permanence it expects. Jesus answers about a little more time with the light and urges belief while it is present. His withdrawal marks a change in availability. An instruction to act within an interval is not a promise of indefinite access. -/
theorem littleWhile (speaks hides : Talmud.Person → Nat)
    (walk : Nat)
    (interval : speaks Catalog.jesus < hides Catalog.jesus)
    (act : walk < hides Catalog.jesus) :
    ∃ t, speaks Catalog.jesus < t ∧ walk < t ∧ t ≠ walk := by
  exact ⟨_,interval,act,by omega⟩

/-! Jhn.12.37 Jhn.12.38 Jhn.12.39 Jhn.12.40 Jhn.12.41 Isa.53.1 Isa.6.10 | isaiah | How do the two quotations from Isaiah play different parts in the account of unbelief?
The first asks who believed the report. The second concerns sight, understanding, turning and healing. Many signs have been done, yet belief is lacking. The two citations share a prophet without making the occurrence of a sign sufficient for belief. -/
theorem twoSayings (report hardening : Talmud.Person → Prop)
    (signs believe : Prop)
    (first : report Catalog.isaiah)
    (second : hardening Catalog.isaiah)
    (narrative : signs ∧ ¬ believe) : (∃ p, report p ∧ hardening p) ∧ ¬ (signs → believe) := by
  exact ⟨⟨_,first,second⟩,by grind⟩

/-! Jhn.12.42 Jhn.12.43 Jhn.9.22 | pharisee | What does fear of exclusion conceal among the chief men?
Many believe but refrain from confessing because of the Pharisees. The narrator adds a preference for human glory. The threat recalls the parents at the earlier inquiry. The example rules out using silence as a sufficient test of unbelief. -/
theorem confession (fear : Catalog.Entry → Prop)
    (believe confess : Nat → Prop)
    (reason : fear Catalog.pharisee)
    (leaders : ∃ p, believe p ∧ ¬ confess p) :
    fear Catalog.pharisee ∧ ¬ ∀ p, ¬ confess p → ¬ believe p := by
  grind

/-! Jhn.12.44 Jhn.12.45 Jhn.12.46 | jesus | Which links are made to the sender and which to darkness?
Jesus connects belief in him and seeing him with belief in and sight of the sender. He speaks of light so that believers may cease to remain in darkness. Either refusal to believe the sender or continuing darkness contradicts the joint consequences attributed to belief. -/
theorem sender (believes : Talmud.Person → Prop)
    (sender dark : Prop)
    (first : believes Catalog.jesus → sender)
    (light : believes Catalog.jesus → ¬ dark) : ¬ sender ∨ dark → ¬ believes Catalog.jesus := by
  grind

/-! Jhn.12.47 Jhn.12.48 Jhn.12.49 Jhn.12.50 |  | Does declining to judge the hearer immediately remove every later judgment?
The stated purpose of coming is to save. The word rejected by the hearer is said to judge on the last day. The closing explanation traces what is spoken to the sender’s command and to life. With rejection given, absence of present judgment can coexist with judgment by the word at the later time. -/
theorem lastWord (rejects now later : Prop)
    (hearing : rejects ∧ ¬ now)
    (word : rejects → later) : ¬ (¬ now → ¬ later) := by
  grind

end Bible.JohnPalms
