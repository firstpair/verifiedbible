import Bible.Catalog

namespace Bible.RomansDebts

/-! Rom.13.1 Rom.13.2 |  | Which premise connects the powers with the charge of resisting an ordinance?
Paul describes the powers in view as ordained and treats resistance to them as resistance to the ordinance. Taking those statements as premises yields the stated consequence for resistance to a power in that class. The model does not decide which modern institutions satisfy them. -/
theorem resistance (power ordained resists : Nat → Prop)
    (opposesOrdinance liable : Prop)
    (basis : ∀ p, power p → ordained p)
    (transfer : ∀ p, ordained p → resists p → opposesOrdinance)
    (cost : opposesOrdinance → liable) : (∃ p, power p ∧ resists p) → liable := by
  rintro ⟨p,h,r⟩
  exact cost (transfer p (basis p h) r)

/-! Rom.13.3 Rom.13.4 Rom.13.5 |  | Can the argument about conscience survive removal of fear of punishment?
The ruler is described as praising good and bearing the sword against evil. Paul adds conscience as another reason for submission. If conscience supplies a reason in its own right, the absence of fear cannot by itself exclude every reason. -/
theorem conscience (fear conscience reason : Prop)
    (wrath : fear → reason)
    (inward : conscience → reason) :
    (fear ∨ conscience → reason) ∧ (conscience ∧ ¬ fear → ¬ (reason → fear)) := by
  grind

/-! Rom.13.6 Rom.13.7 Rom.13.8 |  | Does paying every specified levy end all obligations to another person?
Paul names tribute, custom, fear and honour according to what is due to each recipient. The following appeal leaves mutual love as an ongoing obligation. Even after every fiscal payment is settled the duty of love remains for each neighbour. -/
theorem dues (levyPaid owesLove : Nat → Prop)
    (tax : ∀ n, levyPaid n)
    (continuing : ∀ n, owesLove n) : ∀ n, levyPaid n ∧ ¬ (levyPaid n → ¬ owesLove n) := by
  exact fun n => ⟨tax n,fun h => h (tax n) (continuing n)⟩

def prohibitions : List Nat := [14,13,15,16,17]

/-! Rom.13.8 Rom.13.9 Rom.13.10 Exo.20.13 Exo.20.14 Exo.20.15 Exo.20.16 Exo.20.17 Lev.19.18 |  | Which two prohibitions exchange places in the list?
Read the five prohibitions as references to Exodus 20. Paul puts adultery before killing. Theft, false witness and coveting then follow in the Exodus order. Swapping the first pair preserves the list up to permutation. The summary about love comes after the five. -/
theorem sequence :
    prohibitions.Perm [13,14,15,16,17] ∧ prohibitions ≠ [13,14,15,16,17] ∧ prohibitions.drop 2 = [15,16,17] ∧ prohibitions.length = 5 := by
  exact ⟨List.Perm.swap _ _ _,by decide,rfl,rfl⟩

/-! Rom.13.8 Rom.13.9 Rom.13.10 Lev.19.18 |  | What connecting premise takes love from doing no harm to fulfilling the law?
Paul connects neighbour love to doing no evil and treats the commandments as summed up in love. Reading each violation in this group as harm supplies the link. The result includes any further commandment satisfying the same premise. -/
theorem neighbour (love harm : Prop)
    (violates : Nat → Prop)
    (care : love → ¬ harm)
    (scope : ∀ n, violates n → harm) : love → ¬ ∃ n, violates n := by
  rintro h ⟨n,v⟩
  exact care h (scope n v)

/-! Rom.13.11 Rom.13.12 |  | Does nearer supply a date for the approaching day?
Paul compares the present to the time of initial belief and urges his readers to wake. A fixed later event is closer after time has elapsed. Two distinct future dates can satisfy that same comparison. The appeal gives urgency without calculating the date. -/
theorem time (belief now : Nat)
    (elapsed : belief < now) :
    ∃ a b : Nat, now < a ∧ a < b ∧ a - now < a - belief ∧ b - now < b - belief := by
  refine ⟨now + 1,now + 2,?_⟩
  omega

/-! Rom.13.12 Rom.13.13 Rom.13.14 | jesus | How do the two clothing images govern conduct in the closing appeal?
Putting off works of darkness and taking up the armour of light introduce the call to walk honestly. The final verse names Jesus and excludes provision for the desires just listed. Meeting both instructions leaves no place for treating one of those provisions as an exception. -/
theorem clothing (putOn : Talmud.Person → Prop)
    (armour walkHonourably : Prop)
    (provides : Nat → Prop)
    (light : armour → walkHonourably)
    (limit : putOn Catalog.jesus → ∀ n, ¬ provides n) :
    armour ∧ putOn Catalog.jesus → walkHonourably ∧ ¬ ∃ n, provides n := by
  intro h
  exact ⟨light h.1,fun ⟨n,p⟩ => limit h.2 n p⟩

end Bible.RomansDebts
