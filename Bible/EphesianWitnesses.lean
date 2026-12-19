import Bible.Catalog
import Bible.Ephesians
import Bible.EphesiansReadings

namespace Bible.EphesianWitnesses

/-! Eph.1.1 Eph.1.2 Eph.1.3 Eph.1.4 Eph.1.5 Eph.1.6 | paul jesus ephesus | When is the choice placed in relation to the blessing addressed to Ephesus?
Paul writes as an apostle of Jesus to the faithful at Ephesus. Choice is placed before the foundation of the world and the present address after it. Under this order the choice precedes the address, even without an absolute date. -/
theorem opening (apostle : Talmud.Person → Talmud.Person → Prop)
    (writesTo : Talmud.Person → Catalog.Entry → Nat → Prop)
    (choice foundation greeting : Nat)
    (office : apostle Catalog.paul Catalog.jesus)
    (address : writesTo Catalog.paul Catalog.ephesus greeting)
    (past : choice < foundation)
    (now : foundation ≤ greeting) :
    apostle Catalog.paul Catalog.jesus ∧ ∃ t, choice < t ∧ writesTo Catalog.paul Catalog.ephesus t := by
  exact ⟨office,greeting,EphesiansReadings.beforeCreation _ _ _ past now,address⟩

/-! Eph.1.7 Eph.1.8 Eph.1.9 Eph.1.10 Eph.1.11 Eph.1.12 Eph.1.13 Eph.1.14 | jesus | What is the scope of gathering all things in Jesus?
The two descriptions are things in heaven and things on earth. A premise for each yields a common result for their union. No further division into separate places of gathering is needed. -/
theorem sum (heaven earth : Nat → Prop)
    (gatherIn : Nat → Talmud.Person → Prop)
    (above : ∀ x, heaven x → gatherIn x Catalog.jesus)
    (below : ∀ x, earth x → gatherIn x Catalog.jesus) :
    ¬∃ x, (heaven x ∨ earth x) ∧ ¬gatherIn x Catalog.jesus := by
  rintro ⟨x,whereOf,no⟩
  exact no (EphesiansReadings.gather Nat heaven earth (fun y => gatherIn y Catalog.jesus) above below x whereOf)

/-! Eph.1.15 Eph.1.16 Eph.1.17 Eph.1.18 Eph.1.19 Eph.1.20 Eph.1.21 Eph.1.22 Eph.1.23 | jesus | What joins the report of faith to the request for understanding of power?
Hearing of the readers’ faith in Jesus prompts both thanks and prayer. The writer then identifies the power directed toward believers with that at the raising of Jesus. That identification transfers the description of the latter to the former. -/
theorem prayerAndPower (heard : Talmud.Person → Prop)
    (thanks asks : Prop)
    (news : heard Catalog.jesus)
    (response : heard Catalog.jesus → thanks ∧ asks)
    (believers resurrection : Nat)
    (effect : Nat → Talmud.Person → Prop)
    (same : believers = resurrection)
    (event : effect resurrection Catalog.jesus) :
    thanks ∧ asks ∧ effect believers Catalog.jesus := by
  exact ⟨(Ephesians.thanksgiving _ _ _ news response).1,(response news).2,
    EphesiansReadings.power Nat _ _ (fun n => effect n Catalog.jesus) same event⟩

/-! Eph.2.4 Eph.2.5 Eph.2.6 Eph.2.7 Eph.2.8 Eph.2.9 Eph.2.10 | jesus | What role is assigned to good works relative to the gift of life?
Those formerly dead are described as raised with Jesus. Good works are prepared as the purpose for which they are created in him. Distinguishing that purpose from the ground of the gift supplies a case in which one holds while the other fails. -/
theorem preparedWorks (formerlyDead : Nat → Prop)
    (raisedWith madeIn : Nat → Talmud.Person → Prop)
    (reader : Nat)
    (past : formerlyDead reader)
    (gift : raisedWith reader Catalog.jesus ∧ madeIn reader Catalog.jesus)
    (source purpose : Prop)
    (grace : ¬source)
    (prepared : madeIn reader Catalog.jesus → purpose) :
    (∃ p, formerlyDead p ∧ raisedWith p Catalog.jesus) ∧ purpose ∧ ¬(purpose → source) := by
  exact ⟨⟨reader,past,gift.1⟩,prepared gift.2,EphesiansReadings.works _ _ grace (prepared gift.2)⟩

/-! Eph.2.11 Eph.2.12 Eph.2.13 Eph.2.14 Eph.2.15 Eph.2.16 Eph.2.17 Eph.2.18 Eph.2.19 Eph.2.20 Eph.2.21 Eph.2.22 | gentile israel jesus | How can those formerly outside the commonwealth be called fellow citizens?
The passage addresses Gentiles formerly distant from the commonwealth of Israel. Nearness through Jesus opens access. Applied to that audience the household argument yields citizenship now even with the earlier exclusion. Israel here denotes the commonwealth. -/
theorem oneHouse (far : Catalog.Entry → Talmud.Person → Prop)
    (near : Catalog.Entry → Talmud.Person → Prop)
    (access citizen outsider : Catalog.Entry → Prop)
    (past : far Catalog.gentile Catalog.israel)
    (brought : far Catalog.gentile Catalog.israel → near Catalog.gentile Catalog.jesus)
    (entry : near Catalog.gentile Catalog.jesus → access Catalog.gentile)
    (recognition : access Catalog.gentile → citizen Catalog.gentile)
    (status : citizen Catalog.gentile → ¬outsider Catalog.gentile) :
    far Catalog.gentile Catalog.israel ∧ near Catalog.gentile Catalog.jesus ∧ citizen Catalog.gentile ∧ ¬outsider Catalog.gentile := by
  exact ⟨past,brought past,(Ephesians.household _ _ _ _ _ past brought entry recognition status).2⟩

/-! Eph.3.1 Eph.3.2 Eph.3.3 Eph.3.4 Eph.3.5 Eph.3.6 Eph.3.7 Eph.3.8 Eph.3.9 Eph.3.10 Eph.3.11 Eph.3.12 | paul gentile jesus | What does Paul expect a reader of his account to understand about Gentiles?
Paul identifies himself as a prisoner for the Gentiles. His account combines joint inheritance, membership in one body and participation in the promise in Jesus. Taking the written account as understood gives all three for the same group. -/
theorem fellowHeirs (prisonerFor : Talmud.Person → Catalog.Entry → Prop)
    (service : prisonerFor Catalog.paul Catalog.gentile)
    (heard readIt understands : Prop)
    (heirs members : Catalog.Entry → Prop)
    (partnersIn : Catalog.Entry → Talmud.Person → Prop)
    (news : heard)
    (account : heard ∧ readIt → understands)
    (content : understands → heirs Catalog.gentile ∧ members Catalog.gentile ∧ partnersIn Catalog.gentile Catalog.jesus) :
    prisonerFor Catalog.paul Catalog.gentile ∧ (readIt → members Catalog.gentile ∧ heirs Catalog.gentile ∧ partnersIn Catalog.gentile Catalog.jesus) := by
  exact ⟨service,fun r => ⟨(content (account ⟨news,r⟩)).2.1,Ephesians.readers _ _ _ _ _ _ account content news r⟩⟩

/-! Eph.3.14 Eph.3.15 Eph.3.16 Eph.3.17 Eph.3.18 Eph.3.19 Eph.3.20 Eph.3.21 | jesus | How can the prayer seek knowledge of a love described as surpassing knowledge?
The request concerns knowing the love of Jesus, while the description denies that knowledge exhausts it. Receiving the requested knowledge would therefore refute a general claim that knowing something always means exhausting it. The prayer closes with glory across successive generations. -/
theorem breadth (know exhaust : Talmud.Person → Prop)
    (surpasses : ¬exhaust Catalog.jesus)
    (glory : Nat → Talmud.Person → Prop)
    (ages : ∀ n, glory n Catalog.jesus) :
    (know Catalog.jesus → ¬∀ p, know p → exhaust p) ∧ ∀ n, glory n Catalog.jesus ∧ glory (n+1) Catalog.jesus := by
  exact ⟨fun h all => EphesiansReadings.love _ _ h surpasses (all _),
    EphesiansReadings.generations (fun n => glory n Catalog.jesus) ages⟩

/-! Eph.4.7 Eph.4.8 Eph.4.9 Eph.4.10 Eph.4.11 Eph.4.12 Eph.4.13 Eph.4.14 Eph.4.15 Eph.4.16 | jesus | What connects the descent, the gifts and the image of people carried by every wind?
The argument about ascent requires a prior descent of the same person, Jesus. The gifts aim at maturity in him. The nautical image of drifting rules out that maturity when the drifting persists. Resisting one wind alone does not prove maturity. -/
theorem giftsAndWinds (up down : Talmud.Person → Nat → Prop)
    (whenUp : Nat)
    (before : ∀ p t, up p t → ∃ s, s < t ∧ down p s)
    (rise : up Catalog.jesus whenUp)
    (matureIn : Talmud.Person → Prop)
    (tossed : Prop)
    (aim : matureIn Catalog.jesus → ¬tossed) :
    (∃ s, down Catalog.jesus s ∧ up Catalog.jesus whenUp ∧ s < whenUp) ∧ (tossed → ¬matureIn Catalog.jesus) ∧
    (∃ grown drifting : Prop, (grown → ¬drifting) ∧ ¬drifting ∧ ¬grown) := by
  exact ⟨(Ephesians.ascent up down before _ _ rise).2,Ephesians.winds _ _ aim⟩

/-! Eph.4.17 Eph.4.18 Eph.4.19 Eph.4.20 Eph.4.21 Eph.4.22 Eph.4.23 Eph.4.24 | gentile jesus | How does the appeal to the readers move from a former way of life to renewal?
The description of conduct among Gentiles is contrasted with what these readers learned in Jesus. The warning connects hardness to ignorance and alienation, and the positive appeal connects hearing and instruction to discarding the old and putting on the new. The two arguments do not assign a trait to every Gentile. -/
theorem learning (compared : Catalog.Entry → Prop)
    (setting : compared Catalog.gentile)
    (hard ignorant alienated : Prop)
    (cause : hard → ignorant)
    (effect : ignorant → alienated)
    (heard taught : Talmud.Person → Prop)
    (remove renew putOn : Prop)
    (learned : heard Catalog.jesus)
    (lesson : heard Catalog.jesus ∧ taught Catalog.jesus → remove ∧ renew ∧ putOn) :
    compared Catalog.gentile ∧ (hard → alienated) ∧ (taught Catalog.jesus → remove ∧ putOn) := by
  exact ⟨setting,(Ephesians.estrangement _ _ _ cause effect).1,Ephesians.renewal _ _ _ _ _ lesson learned⟩

/-! Eph.4.31 Eph.4.32 Eph.5.1 Eph.5.2 Eph.5.3 Eph.5.4 Eph.5.5 | jesus | How are forgiveness and love joined across the chapter break?
The appeal to forgive as God forgave in Christ precedes the command to imitate God and walk in love as Christ loved. Using a single act of imitation as the premise yields both duties. The warning in verse 5 concerns inheritance in the kingdom of Christ. -/
theorem imitation (imitate forgive : Prop)
    (loveLike kingdomOf : Talmud.Person → Prop)
    (earlier : imitate → forgive)
    (later : imitate → loveLike Catalog.jesus)
    (excluded : Prop)
    (warning : excluded → ¬kingdomOf Catalog.jesus) :
    (imitate → forgive ∧ loveLike Catalog.jesus) ∧ (kingdomOf Catalog.jesus → ¬excluded) := by
  exact ⟨Ephesians.imitation _ _ _ earlier later,fun k e => warning e k⟩

/-! Eph.5.13 Eph.5.14 Eph.5.15 Eph.5.16 Eph.5.17 Eph.5.18 Eph.5.19 Eph.5.20 Eph.5.21 | jesus | What time or occasion may be excluded by the instruction about thanksgiving?
The appeal to wake and rise promises the light of Jesus. Later the instruction calls for thanks always for all things in his name. A single time and gift outside that practice contradicts its scope. -/
theorem awakeAndGiveThanks (wake rise : Prop)
    (lightFrom : Talmud.Person → Prop)
    (promise : wake ∧ rise → lightFrom Catalog.jesus)
    (thanks : Nat → Nat → Talmud.Person → Prop)
    (charge : ∀ t g, thanks t g Catalog.jesus) :
    (¬lightFrom Catalog.jesus → wake → ¬rise) ∧ ¬∃ t g, ¬thanks t g Catalog.jesus := by
  exact ⟨Ephesians.awake _ _ _ promise,fun ⟨t,g,no⟩ => no (charge t g)⟩

/-! Eph.5.21 Eph.5.22 Eph.5.23 Eph.5.24 Eph.5.25 Eph.5.26 Eph.5.27 Eph.5.28 Eph.5.29 Eph.5.30 Eph.5.31 Eph.5.32 Eph.5.33 Gen.2.24 | jesus | How does the argument from one flesh connect the household example with care for the church?
The writer applies the Genesis saying about union to care for one’s own body. He then gives the further reading concerning Christ and the church, recalling Christ’s self-gift. Keeping these applications separate avoids deriving the second interpretation from bodily unity alone. -/
theorem oneFlesh (joined oneBody care members : Prop)
    (gaveFor readingOf : Talmud.Person → Prop)
    (citation : joined → oneBody)
    (application : oneBody → care)
    (spiritual : members → readingOf Catalog.jesus)
    (exampleOf : gaveFor Catalog.jesus) :
    gaveFor Catalog.jesus ∧ (joined → care) ∧ (members → readingOf Catalog.jesus) := by
  exact ⟨exampleOf,Ephesians.oneFlesh _ _ _ _ _ citation application spiritual⟩

/-! Eph.6.5 Eph.6.6 Eph.6.7 Eph.6.8 Eph.6.9 | jesus | Does the promise of recompense exclude someone on account of status alone?
The appeal to service as to Christ is followed by the same promise concerning good done by a servant or a free person. Applying the two cases to one worker rules out a counterexample within either class. -/
theorem recompense (servant free good : Nat → Prop)
    (receivesFrom : Nat → Talmud.Person → Prop)
    (first : ∀ p, servant p → good p → receivesFrom p Catalog.jesus)
    (second : ∀ p, free p → good p → receivesFrom p Catalog.jesus) :
    ¬∃ p, (servant p ∨ free p) ∧ good p ∧ ¬receivesFrom p Catalog.jesus := by
  rintro ⟨p,role,g,no⟩
  exact no (Ephesians.recompense servant free good (fun n => receivesFrom n Catalog.jesus) first second p role g)

/-! Eph.1.1 Eph.6.21 Eph.6.22 Eph.6.23 Eph.6.24 Col.1.2 Col.4.7 Col.4.8 Col.4.9 | tychicus ephesus colossae jesus | Which two commissions of Tychicus can be read together without equating their destinations?
In the two letters Tychicus is to give news and offer comfort. One audience is indexed under Ephesus and one under Colossa. The Ephesians blessing concerns those who love Jesus. The common messenger and purpose do not establish that these were the same journey. -/
theorem messenger (informs comforts : Talmud.Person → Catalog.Entry → Prop)
    (first : informs Catalog.tychicus Catalog.ephesus ∧ comforts Catalog.tychicus Catalog.ephesus)
    (second : informs Catalog.tychicus Catalog.colossae ∧ comforts Catalog.tychicus Catalog.colossae)
    (loves : Nat → Talmud.Person → Prop)
    (blessed : Nat → Prop)
    (wish : ∀ p, loves p Catalog.jesus → blessed p) :
    (∃ p, ∃ a b, a ≠ b ∧ (informs p a ∧ comforts p a) ∧ informs p b ∧ comforts p b) ∧
    ∀ n, ¬blessed n → ¬loves n Catalog.jesus := by
  exact ⟨⟨Catalog.tychicus,Catalog.ephesus,Catalog.colossae,by decide,first,second⟩,
    EphesiansReadings.blessing Nat (fun p => loves p Catalog.jesus) blessed wish⟩

end Bible.EphesianWitnesses
