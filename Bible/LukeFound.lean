import Bible.Catalog

namespace Bible.LukeFound

/-! Luk.15.1 Luk.15.2 Luk.15.3 Luk.15.4 Luk.15.5 Luk.15.6 Luk.15.7 | pharisee | Where does the contrast between one and ninety-nine enter the answer to the complaint?
The Pharisees and scribes object to welcoming sinners at table. The shepherd leaves ninety-nine to find one of a hundred and calls his neighbours to rejoice over that one. The comparison gives greater joy over one doing penance than over ninety-nine needing none. Equal value per head would fail to reproduce that ordering. -/
theorem sheep (objects : Catalog.Entry → Prop)
    (complaint : objects Catalog.pharisee)
    (flock remaining rescued joyOne joyRest : Nat)
    (counts : flock = 100 ∧ remaining = 99 ∧ rescued = 1)
    (joy : joyRest < joyOne) :
    objects Catalog.pharisee ∧ remaining + rescued = flock ∧ ¬ ∃ unit : Nat, joyOne = unit ∧ joyRest = 99 * unit := by
  exact ⟨complaint,by omega,by rintro ⟨u,h,j⟩; omega⟩

/-! Luk.15.4 Luk.15.5 Luk.15.6 Luk.15.7 Luk.15.8 Luk.15.9 Luk.15.10 |  | How do the fractions lost compare across the two searches?
One sheep in a hundred leads to a search outside. One groat in ten leads to a lamp and sweeping indoors. Each finding brings neighbours together. Expressing both fractions in hundredths gives a tenfold difference without comparing the value of a coin to that of a sheep. -/
theorem groat (sheep coins : Nat)
    (oneSheep : sheep * 100 = 100)
    (oneCoin : coins * 10 = 100) : sheep = 1 ∧ coins = 10 * sheep := by
  omega

/-! Luk.15.11 Luk.15.12 Luk.15.13 Luk.15.14 Luk.15.15 Luk.15.16 | father-two-sons younger-son | Does the famine explain why the younger son exhausted his share?
The father divides his property. The younger son gathers his share, departs and spends it before the famine comes. Need and work among the swine follow. Putting the famine before the exhaustion of the share would reverse the stated sequence. -/
theorem famine (divides leaves spends tends : Talmud.Person → Nat)
    (famine : Nat)
    (gift : divides Catalog.«father-two-sons» < leaves Catalog.«younger-son»)
    (travel : leaves Catalog.«younger-son» < spends Catalog.«younger-son»)
    (order : spends Catalog.«younger-son» < famine ∧ famine ≤ tends Catalog.«younger-son») :
    divides Catalog.«father-two-sons» + 3 ≤ tends Catalog.«younger-son» ∧ ¬ famine ≤ spends Catalog.«younger-son» := by
  omega

/-! Luk.15.17 Luk.15.18 Luk.15.19 Luk.15.20 Luk.15.21 | younger-son father-two-sons | What part of the intended speech is missing from the recorded address?
The younger son plans a confession, a statement of unworthiness and a request for hired status. The father sees and embraces him before the recorded speech. The first two elements are repeated there. The request for employment is absent from the recorded words. This comparison concerns the two reports only. -/
theorem speech (plan spoken : Talmud.Person → List Nat)
    (embraces : Talmud.Person → Talmud.Person → Prop)
    (intent : plan Catalog.«younger-son» = [1,2,3])
    (welcome : embraces Catalog.«father-two-sons» Catalog.«younger-son»)
    (words : spoken Catalog.«younger-son» = [1,2]) :
    embraces Catalog.«father-two-sons» Catalog.«younger-son» ∧ spoken Catalog.«younger-son» = (plan Catalog.«younger-son»).take 2 ∧ 3 ∉ spoken Catalog.«younger-son» := by
  rw [intent,words]
  exact ⟨welcome,rfl,by decide⟩

/-! Luk.15.19 Luk.15.20 Luk.15.21 Luk.15.22 Luk.15.23 Luk.15.24 | younger-son father-two-sons | Does the younger son’s confession prevent his father from calling him a son?
The returning speaker disclaims worthiness to be called a son. The father orders robe, ring, shoes and a feast and expressly calls him his son. The son’s estimate of his worth does not determine the father’s form of address. The proof leaves the question of later employment open. -/
theorem son (countsWorthy : Talmud.Person → Prop)
    (callsSon : Talmud.Person → Talmud.Person → Prop)
    (confession : ¬ countsWorthy Catalog.«younger-son»)
    (address : callsSon Catalog.«father-two-sons» Catalog.«younger-son») :
    ¬ (∀ p, callsSon Catalog.«father-two-sons» p → countsWorthy p) := by
  grind

/-! Luk.15.24 Luk.15.25 Luk.15.26 Luk.15.27 Luk.15.28 | younger-son elder-son father-two-sons | At the start of the feast which son is outside the house?
The celebration begins because the younger son has returned safely. The elder hears music on coming from the field. On learning the reason he refuses to go in. The father comes out to entreat him. A return to the household by one son coincides with the other remaining outside. -/
theorem outside (inside : Talmud.Person → Prop)
    (entreats : Talmud.Person → Talmud.Person → Prop)
    (feast : inside Catalog.«younger-son»)
    (refusal : ¬ inside Catalog.«elder-son»)
    (appeal : entreats Catalog.«father-two-sons» Catalog.«elder-son») :
    ∃ p q, inside p ∧ ¬ inside q ∧ p ≠ q ∧ entreats Catalog.«father-two-sons» q := by
  exact ⟨_,_,feast,refusal,by decide,appeal⟩

/-! Luk.15.27 Luk.15.28 Luk.15.29 Luk.15.30 Luk.15.31 Luk.15.32 | elder-son father-two-sons younger-son | How does the father’s last answer restore a relationship omitted in the complaint?
The servant calls the returned man the elder’s brother. The elder addresses the father about this son of his. The father affirms the elder’s place and calls the other his brother. Under the shared father and distinct identity test the descriptions point to the same younger son. -/
theorem brother (father : Talmud.Person → Talmud.Person)
    (elder : father Catalog.«elder-son» = Catalog.«father-two-sons»)
    (younger : father Catalog.«younger-son» = Catalog.«father-two-sons») :
    ∃ p, p ≠ Catalog.«elder-son» ∧ father p = Catalog.«father-two-sons» ∧ father p = father Catalog.«elder-son» := by
  exact ⟨Catalog.«younger-son»,by decide,younger,younger.trans elder.symm⟩

/-! Luk.16.1 Luk.16.2 Luk.16.3 Luk.16.4 Luk.16.5 | unjust-steward | When does the steward call the debtors relative to his expected loss of office?
The master asks for an account and announces that the stewardship is ending. The steward rules out digging and begging and wants to be received into other houses. His summons to the debtors belongs between notice and the removal he anticipates. -/
theorem dismissal (notice summons removal : Talmud.Person → Nat)
    (order : notice Catalog.«unjust-steward» < summons Catalog.«unjust-steward» ∧ summons Catalog.«unjust-steward» < removal Catalog.«unjust-steward») :
    notice Catalog.«unjust-steward» + 2 ≤ removal Catalog.«unjust-steward» := by
  omega

/-! Luk.16.5 Luk.16.6 Luk.16.7 Luk.16.8 | unjust-steward | Which debt receives the larger proportional reduction?
The steward replaces a hundred barrels of oil by fifty and a hundred quarters of wheat by eighty. The discounts are one half and one fifth respectively. At common original counts they differ by thirty percentage points. The calculation adds no barrels to quarters and assumes no market prices. -/
theorem bills (oil wheat : Talmud.Person → Nat)
    (bills : oil Catalog.«unjust-steward» = 50 ∧ wheat Catalog.«unjust-steward» = 80) :
    2 * (100 - oil Catalog.«unjust-steward») = 100 ∧ 5 * (100 - wheat Catalog.«unjust-steward») = 100 ∧ (100 - oil Catalog.«unjust-steward») = (100 - wheat Catalog.«unjust-steward») + 30 := by
  omega

/-! Luk.16.8 Luk.16.9 Luk.16.10 Luk.16.11 Luk.16.12 Luk.16.13 | unjust-steward | Does the commendation of foresight establish fidelity in handling another’s property?
The unjust steward is commended for acting prudently. The following tests concern faithfulness with small things and with another’s property. A steward can exhibit foresight and fail the latter test, leaving him without the inference to a greater trust. The two masters saying makes the choice of allegiance explicit. -/
theorem prudence (prudent faithful entrusted : Talmud.Person → Prop)
    (verdict : prudent Catalog.«unjust-steward» ∧ ¬ faithful Catalog.«unjust-steward»)
    (standard : ∀ p, entrusted p → faithful p) : ¬ ∀ p, prudent p → entrusted p := by
  grind

/-! Luk.16.14 Luk.16.15 Luk.16.16 Luk.16.17 Luk.16.18 | pharisee john | Does the mention of John as a boundary imply that the law can be discarded?
The Pharisees deride the teaching and hear a contrast between public self-justification and knowledge of the heart. John marks a transition in proclamation. The following saying preserves the law down to a tittle and applies a prohibition concerning remarriage. A boundary in proclamation alone gives no licence for erasure. -/
theorem law (deride : Catalog.Entry → Prop)
    (boundary : Talmud.Person → Prop)
    (erased : Nat → Prop)
    (reaction : deride Catalog.pharisee)
    (time : boundary Catalog.john)
    (force : ∀ i, ¬ erased i) :
    deride Catalog.pharisee ∧ ¬ (boundary Catalog.john → ∃ i, erased i) := by
  grind

/-! Luk.16.19 Luk.16.20 Luk.16.21 Luk.16.22 Luk.16.23 Jhn.11.1 | lazarus-g2976g rich-man-lazarus abraham lazarus bethany | Which Lazarus lies at a rich man’s gate?
Luke names the poor man beside a rich man’s gate. The positions reverse when Lazarus is carried to Abraham and the rich man sees him from afar. John names a sick Lazarus of Bethany. Two different directory keys allow the comparison without identifying the beggar with the brother of Mary and Martha. -/
theorem lazarus (liesAt sees withAbraham : Talmud.Person → Talmud.Person → Prop)
    (gate : liesAt Catalog.«lazarus-g2976g» Catalog.«rich-man-lazarus»)
    (after : withAbraham Catalog.«lazarus-g2976g» Catalog.abraham)
    (looks : sees Catalog.«rich-man-lazarus» Catalog.«lazarus-g2976g»)
    (town : Talmud.Person → Catalog.Entry)
    (other : town Catalog.lazarus = Catalog.bethany) :
    town Catalog.lazarus = Catalog.bethany ∧ ∃ p, p ≠ Catalog.lazarus ∧ liesAt p Catalog.«rich-man-lazarus» ∧ withAbraham p Catalog.abraham ∧ sees Catalog.«rich-man-lazarus» p := by
  exact ⟨other,Catalog.«lazarus-g2976g»,by decide,gate,after,looks⟩

/-! Luk.16.23 Luk.16.24 Luk.16.25 Luk.16.26 | rich-man-lazarus abraham lazarus-g2976g | Which movement would the request for water require?
The rich man asks Abraham to send Lazarus with water on his fingertip. Abraham first recalls the reversal of comfort and then gives a barrier in both directions. On the stipulated means of delivery even this small amount requires passage from Lazarus to the petitioner. -/
theorem water (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (crosses delivers : Talmud.Person → Talmud.Person → Prop)
    (request : asks Catalog.«rich-man-lazarus» Catalog.abraham Catalog.«lazarus-g2976g»)
    (need : ∀ p q, delivers p q → crosses p q)
    (gap : ¬ crosses Catalog.«lazarus-g2976g» Catalog.«rich-man-lazarus» ∧ ¬ crosses Catalog.«rich-man-lazarus» Catalog.«lazarus-g2976g») :
    ∃ p q, asks p Catalog.abraham q ∧ ¬ delivers q p ∧ ¬ delivers p q := by
  exact ⟨_,_,request,fun h => gap.1 (need _ _ h),fun h => gap.2 (need _ _ h)⟩

/-! Luk.16.27 Luk.16.28 Luk.16.29 Luk.16.30 Luk.16.31 | rich-man-lazarus abraham moses | What is the difference between the second request and Abraham’s reply?
The rich man now seeks testimony for his five brothers. He expects repentance if a visitor comes from the dead. Abraham points to Moses and the prophets. Under the final conditional, belief even with a risen witness would require hearing them. It does not assert that all five have already refused. -/
theorem brothers (brothers : Talmud.Person → Nat)
    (pointsTo : Talmud.Person → Talmud.Person → Prop)
    (hear : Fin 5 → Talmud.Person → Prop)
    (believe : Fin 5 → Prop)
    (family : brothers Catalog.«rich-man-lazarus» = 5)
    (answer : pointsTo Catalog.abraham Catalog.moses)
    (rule : ∀ i, ¬ hear i Catalog.moses → ¬ believe i) :
    brothers Catalog.«rich-man-lazarus» = 5 ∧ pointsTo Catalog.abraham Catalog.moses ∧ ∀ i, believe i → hear i Catalog.moses := by
  exact ⟨family,answer,by grind⟩

end Bible.LukeFound
