import Bible.Catalog

namespace Bible.SecondCorinthGiving

/-! 2Co.9.1 2Co.9.2 2Co.9.3 | macedonians-corinth achaia | If Paul knows their willingness, why send the brothers ahead?
Paul has spoken to the Macedonians about the readiness of Achaia since the preceding year. The advance mission concerns having the promised gift ready in fact. A model in which willingness precedes completion shows why confidence in the former can coexist with a need to arrange the latter. -/
theorem preparation (told : Catalog.Entry → Catalog.Entry → Prop)
    (willingAt readyAt : Catalog.Entry → Nat)
    (report : told Catalog.«macedonians-corinth» Catalog.achaia)
    (progress : willingAt Catalog.achaia < readyAt Catalog.achaia) :
    told Catalog.«macedonians-corinth» Catalog.achaia ∧ ∃ t, willingAt Catalog.achaia ≤ t ∧ t < readyAt Catalog.achaia := by
  exact ⟨report,_,Nat.le_refl _,progress⟩

/-! 2Co.9.2 2Co.9.3 2Co.9.4 2Co.9.5 | macedonians-corinth macedonia | What ordering of events prevents the feared discovery at the visit?
Visitors from Macedonia might find the promised gift unprepared. The request that the brothers go ahead aims at readiness by that visit. If preparation takes time, starting early enough to finish by the visitors' arrival rules out the particular failure described. The visit itself remains a possibility. -/
theorem visit (fromRegion : Catalog.Entry → Catalog.Entry)
    (arrival : Catalog.Entry → Nat)
    (start duration : Nat)
    (origin : fromRegion Catalog.«macedonians-corinth» = Catalog.macedonia)
    (time : 0 < duration)
    (plan : start + duration ≤ arrival Catalog.«macedonians-corinth») :
    fromRegion Catalog.«macedonians-corinth» = Catalog.macedonia ∧ start < arrival Catalog.«macedonians-corinth» ∧ ¬ (arrival Catalog.«macedonians-corinth» < start + duration) := by
  exact ⟨origin,by omega,by omega⟩

/-! 2Co.9.5 2Co.9.6 2Co.9.7 |  | Can size alone distinguish a blessing from an exaction?
Paul contrasts a prepared blessing with a grudging gift. His sowing comparison concerns abundance, while the appeal to a decision of the heart also excludes compulsion. For any positive gift, two people can transfer the same amount under opposite conditions of compulsion. The amount cannot decide that question. -/
theorem willingness (gift : Nat)
    (positive : 0 < gift) :
    ∃ amount : Bool → Nat, ∃ forced : Bool → Prop, amount true = gift ∧ amount false = gift ∧ 0 < amount false ∧ forced true ∧ ¬ forced false := by
  exact ⟨fun _ => gift,fun b => b = true,rfl,rfl,positive,rfl,by decide⟩

/-! 2Co.9.8 2Co.9.9 Psa.111.9 Pro.22.9 |  | Why can giving to the poor be compatible with continuing sufficiency?
Paul speaks of sufficient resources for good work and quotes the Psalm about distributing to the poor and enduring justice. Proverbs gives bread as an example. In an allocation with a positive surplus, giving precisely that surplus preserves what is required. This is an example of compatibility, not a prescribed rate. -/
theorem poor (resources need : Nat)
    (surplus : need < resources) :
    ∃ gift, 0 < gift ∧ gift ≤ resources ∧ resources - gift = need := by
  exact ⟨resources-need,by omega,by omega,by omega⟩

/-! 2Co.9.9 2Co.9.10 2Co.9.11 Isa.55.10 |  | Which two uses of a harvest appear in the promise of supply?
Isaiah describes rain providing seed for the sower and bread for the eater. Paul uses both images before speaking of increased fruit and generosity. With resources reserved separately for eating and sowing, the amount that can also be distributed depends on what remains after both reservations. -/
theorem seed (total bread seed gift : Nat) :
    bread + seed + gift ≤ total ↔ bread + seed ≤ total ∧ gift ≤ total - (bread + seed) := by
  omega

/-! 2Co.9.11 2Co.9.12 2Co.9.13 | jesus | Does the service terminate when the material need is met?
Paul explicitly pairs filling the saints' need with many thanksgivings. The recipients also glorify God for the confession of Christ and the sharing it produces. If those effects accompany the administration, reducing the service to material relief would omit an expressly named result. -/
theorem thanksgiving (gift relief thanks : Prop)
    (confesses : Talmud.Person → Prop)
    (service : gift)
    (effect : gift → relief ∧ thanks)
    (witness : confesses Catalog.jesus) :
    confesses Catalog.jesus ∧ relief ∧ ¬ (gift → ¬ thanks) := by
  grind

/-! 2Co.9.12 2Co.9.13 2Co.9.14 2Co.9.15 |  | In what sense does the response run in the opposite direction?
The ministry goes to those in need. Paul then describes the recipients praying for those who supplied it and closes with thanks for God's gift. With two distinct groups, the ordered pair recording aid and the ordered pair recording intercession differ, even though both involve the same parties. -/
theorem directions (supplies praysFor : Nat → Nat → Prop)
    (donors recipients : Nat)
    (apart : donors ≠ recipients)
    (gift : supplies donors recipients)
    (reply : praysFor recipients donors) :
    ∃ x y, supplies x y ∧ praysFor y x ∧ (x,y) ≠ (y,x) := by
  exact ⟨donors,recipients,gift,reply,fun e => apart (congrArg Prod.fst e)⟩

end Bible.SecondCorinthGiving
