import Bible.Catalog

namespace Bible.RomansBaptism

/-! Rom.5.20 Rom.5.21 Rom.6.1 Rom.6.2 Rom.6.3 Rom.6.4 Rom.6.5 | jesus | Does a claim about abundant grace authorize continuing in sin?
Paul puts the question after speaking of abundant grace. He answers by invoking baptism into Jesus’ death and burial with him. Using the stated break with sin, one can retain the claim about abundance while ruling out its use as permission to continue. The new walk is a purpose of burial in the argument. -/
theorem inference (sinIncreased graceAbounded permitted called : Prop)
    (baptized buriedWith : Talmud.Person → Prop)
    (claim : sinIncreased → graceAbounded)
    (people : baptized Catalog.jesus)
    (participation : baptized Catalog.jesus → buriedWith Catalog.jesus ∧ ¬ permitted)
    (purpose : buriedWith Catalog.jesus → called) :
    called ∧ ¬ ((sinIncreased → graceAbounded) → permitted) := by
  obtain ⟨burial,limit⟩ := participation people
  exact ⟨purpose burial,fun h => limit (h claim)⟩

/-! Rom.6.3 Rom.6.4 Rom.6.5 Rom.6.8 | jesus | Can the likeness of death be accepted while its paired promise is denied?
The baptismal passage associates union in the likeness of death with union in the likeness of resurrection. Verse 8 expresses confidence in life with Jesus. Under the connecting premises an instance of union in death without either expectation would contradict the two conditionals. -/
theorem likeness (deathWith raisedWith lifeWith : Nat → Talmud.Person → Prop)
    (union : ∀ n, deathWith n Catalog.jesus → raisedWith n Catalog.jesus)
    (hope : ∀ n, deathWith n Catalog.jesus → lifeWith n Catalog.jesus) :
    ¬ ∃ n, deathWith n Catalog.jesus ∧ ¬ (raisedWith n Catalog.jesus ∧ lifeWith n Catalog.jesus) := by
  rintro ⟨n,h,no⟩
  exact no ⟨union n h,hope n h⟩

/-! Rom.6.6 Rom.6.7 Rom.6.8 | jesus | How does Paul draw both release and hope from the same death?
The account of the old self being crucified gives the end of servitude as its aim. Paul joins a general statement about release by death with a particular statement about life with Jesus. Applying both to the death in view preserves release and hope together. -/
theorem release (crucified dead released : Prop)
    (expectsLifeWith : Talmud.Person → Prop)
    (event : crucified)
    (result : crucified → dead)
    (rule : dead → released)
    (hope : dead → expectsLifeWith Catalog.jesus) :
    released ∧ expectsLifeWith Catalog.jesus := by
  exact ⟨rule (result event),hope (result event)⟩

/-! Rom.6.9 Rom.6.10 Rom.6.11 | jesus | How does once constrain the comparison with the readers?
Paul speaks of Jesus having died once, having risen and now living to God. He then asks his readers to reckon themselves dead to sin and alive to God in Jesus. The present reckoning calls for no second death of Jesus. -/
theorem once (deaths : Talmud.Person → Nat)
    (risen lives : Talmud.Person → Prop)
    (reckon : Prop)
    (once : deaths Catalog.jesus = 1)
    (event : risen Catalog.jesus)
    (abiding : risen Catalog.jesus → lives Catalog.jesus)
    (appeal : lives Catalog.jesus → reckon) : reckon ∧ deaths Catalog.jesus ≠ 2 := by
  exact ⟨appeal (abiding event),by omega⟩

/-! Rom.6.12 Rom.6.13 Rom.6.14 Rom.6.15 |  | Does being under grace turn the warning about yielding into permission?
The exhortation concerns the use of bodily members as instruments. Paul associates grace with freedom from the dominion of sin and then rejects permission to sin on that basis. The two conclusions can be applied to the same hearer, blocking the proposed inference from freedom to permission. -/
theorem dominion (underGrace dominated licensed giveToJustice : Prop)
    (status : underGrace)
    (promise : underGrace → ¬ dominated)
    (refusal : underGrace → ¬ licensed)
    (appeal : underGrace → giveToJustice) : giveToJustice ∧ ¬ (¬ dominated → licensed) := by
  grind

/-! Rom.6.16 Rom.6.17 Rom.6.18 Rom.6.19 |  | Does service after the change have the same object as before?
The illustration takes obedience as a sign of service. Paul describes prior service of sin, obedience from the heart to the teaching received, and release into service of justice. Using different times prevents a change of master from appearing as a simultaneous allegiance. -/
theorem service (servesSin obeys servesJustice : Nat → Prop)
    (past now : Nat)
    (before : servesSin past)
    (change : obeys now)
    (transfer : ∀ t, obeys t → ¬ servesSin t ∧ servesJustice t) :
    past ≠ now ∧ servesJustice now := by
  have fresh := transfer now change
  exact ⟨fun eq => fresh.1 (eq ▸ before),fresh.2⟩

/-! Rom.6.19 Rom.6.20 Rom.6.21 Rom.6.22 Rom.6.23 | jesus | How does the last sentence distinguish the two ends of service?
The earlier service yields things of which the readers are ashamed and ends in death. The new fruit is sanctification with eternal life as its end. In the closing formulation death is wages and life in Jesus is a gift. The two labels and outcomes travel together in the comparison. -/
theorem ends (former present sanctified deathWage : Prop)
    (giftIn : Talmud.Person → Prop)
    (oldPath : former → deathWage)
    (newPath : present → sanctified)
    (fruit : sanctified → giftIn Catalog.jesus) :
    former ∧ present → deathWage ∧ giftIn Catalog.jesus := by
  exact fun h => ⟨oldPath h.1,fruit (newPath h.2)⟩

end Bible.RomansBaptism
