
namespace Bible.GenesisWells

/-! Gen.1.2 Gen.1.3 Gen.1.4 Gen.1.5 |  | Can a name be given before the light appears in this sequence?
Index the narrative acts of calling forth light, dividing, naming and counting the day. At least two steps separate the first act and the naming. -/
theorem morning (light divide name count : Nat) (a : light < divide) (b : divide < name) (c : name < count) :
    2 ≤ name - light ∧ 3 ≤ count - light := by
  omega

/-! Gen.1.6 Gen.1.7 Gen.1.8 Gen.1.9 Gen.1.10 |  | Does gathering the lower waters change the upper division?
Model the separation by two lists. Regrouping the lower waters without adding or losing items preserves both the upper list and the total count. -/
theorem shore (upper lower gathered : List Nat) (h : lower.Perm gathered) :
    (upper ++ lower).length = (upper ++ gathered).length ∧ (upper ++ gathered).take upper.length = upper := by
  simp [h.length_eq]

/-! Gen.1.20 Gen.1.21 Gen.1.22 Gen.1.23 |  | Which creatures receive the charge to multiply?
Represent the creatures of the waters and the birds as two lists. A charge addressed to the combined company applies separately to every member of each list and conversely. -/
theorem creatures (water birds : List String) (charged : String → Prop) :
    (∀ c ∈ water ++ birds, charged c) ↔ (∀ c ∈ water, charged c) ∧ (∀ c ∈ birds, charged c) := by
  simp only [List.mem_append]
  constructor
  · exact fun h => ⟨fun c hc => h c (.inl hc),fun c hc => h c (.inr hc)⟩
  · rintro ⟨w,b⟩ c (hc | hc)
    · exact w c hc
    · exact b c hc

/-! Gen.2.4 Gen.2.5 Gen.2.6 Gen.2.7 |  | Is rainfall necessary for the ground to be wet in this scene?
Allow rain and the rising spring as sources. In the absence of rain the spring alone decides the result, before there is a farmer. -/
theorem spring (rain spring : Bool) (dry : rain = false) : (rain || spring) = true ↔ spring = true := by
  simp [dry]

/-! Gen.16.7 Gen.16.8 Gen.16.9 Gen.16.10 Gen.16.11 | hagar | Does naming the person fled answer both questions?
Record the two answers as optional strings. A response giving an origin alone leaves the destination unspecified, independently of the named origin. -/
theorem questions (origin : String) (destination : Option String) :
    [some origin, destination].filterMap id = [origin] ↔ destination = none := by
  cases destination <;> simp

/-! Gen.24.62 Gen.24.63 Gen.24.64 Gen.24.65 Gen.24.66 Gen.24.67 | rebekah isaac beer-lahai-roi | When can Rebecca identify the approaching man?
Separate what Rebecca can see from the servant’s identification. Substituting his two identifications connects the visible person with Isaac. -/
theorem recognition (approaching master isaac : String) (reply : approaching = master) (identity : master = isaac) : approaching = isaac := by
  exact reply.trans identity

/-! Gen.29.7 Gen.29.8 Gen.29.9 Gen.29.10 Gen.29.11 Gen.29.12 | rachel israel laban | Does moving the stone establish that all flocks had arrived?
The shepherds report a custom. If that custom governed the act, removing the stone would imply a full gathering. Without it, the act alone permits a counterexample. -/
theorem stone (gathered moved : Prop) (act : moved) :
    ((moved → gathered) → gathered) ∧ (∃ g : Prop, moved ∧ ¬ g) := by
  exact ⟨fun rule => rule act, False, act, id⟩

/-! Gen.16.12 Gen.16.13 Gen.16.14 | hagar beer-lahai-roi | Can the well be located by one endpoint alone?
Place Cades before Barad on a road. A point between them has positive distance from both, even with truncated subtraction. -/
theorem landmarks (cades well barad : Nat) : 0 < well - cades ∧ 0 < barad - well ↔ cades < well ∧ well < barad := by
  omega

/-! Gen.18.1 Gen.18.2 Gen.18.3 Gen.18.4 Gen.18.5 | abraham | Does washing precede departure?
Model Abraham’s proposed order, with the rest under the tree between washing and setting out. -/
theorem rest (wash rest depart : Nat) (h : wash ≤ rest) (k : rest < depart) : wash < depart := by
  omega

/-! Gen.21.25 Gen.21.26 Gen.21.27 | abraham abimelech-h0040g | Could this be the first report even if the seizure happened earlier?
Separate the date of the seizure from the date of notice. With first notice today the delay is positive exactly when the event predates today. -/
theorem report (seizure notice today : Nat) (h : notice = today) : 0 < notice - seizure ↔ seizure < today := by
  omega

/-! Gen.21.28 Gen.21.29 Gen.21.30 Gen.21.31 Gen.21.32 | abraham abimelech-h0040g beersheba | What does accepting the seven lambs establish?
Under Abraham’s proposed convention the receipt witnesses who dug the well. It leaves open who now controls it. -/
theorem testimony (accepted dug controls : Prop) (rule : accepted → dug) (receipt : accepted) :
    (dug ∧ controls) ↔ controls := by
  exact ⟨And.right, fun h => ⟨rule receipt,h⟩⟩

structure Offer where
  drink : Bool
  camels : Bool

def sign (o : Offer) := o.drink && o.camels

/-! Gen.24.10 Gen.24.11 Gen.24.12 Gen.24.13 Gen.24.14 | abraham | Is a drink for the traveller enough?
Compare two replies to the same request. They differ only in whether the camels are included. -/
theorem test (camels : Bool) : sign ⟨true,camels⟩ = true ↔ camels = true := by
  cases camels <;> decide

/-! Gen.24.15 Gen.24.16 Gen.24.17 Gen.24.18 Gen.24.19 Gen.24.20 Gen.24.21 | rebekah | When have all ten camels been served?
Count distinct camels already served, bounded by the caravan size. An empty remainder then means the full ten. -/
theorem drawing (served : Nat) (bound : served ≤ 10) : 10 - served = 0 ↔ served = 10 := by
  omega

/-! Gen.24.22 Gen.24.23 Gen.24.24 Gen.24.25 Gen.24.26 Gen.24.27 | rebekah | Which part of the invitation concerns the travellers?
Given the straw and hay in Rebecca’s answer, the full offer still depends on room to stay. -/
theorem lodging (straw hay room : Prop) (hs : straw) (hh : hay) : straw ∧ hay ∧ room ↔ room := by
  exact ⟨fun h => h.2.2, fun h => ⟨hs,hh,h⟩⟩

/-! Gen.24.28 Gen.24.29 Gen.24.30 Gen.24.31 Gen.24.32 Gen.24.33 | laban | Can laying out bread precede the errand while eating follows it?
With bread already served, the servant’s condition places the start of eating strictly after his explanation. -/
theorem meal (served speech eat : Nat) (h : served < speech) (k : speech < eat) : served < eat ∧ eat ≠ served := by
  omega

/-! Gen.24.42 Gen.24.43 Gen.24.44 Gen.24.45 Gen.24.46 | rebekah | Does the retelling preserve the servant’s test?
Two descriptions agree on the offered drink and on watering the camels. The decision is independent of how the offer was recounted. -/
theorem retelling (first later : Offer) (d : first.drink = later.drink) (c : first.camels = later.camels) : sign first = sign later := by
  unfold sign
  rw [d,c]

/-! Gen.25.7 Gen.25.8 Gen.25.9 Gen.25.10 Gen.25.11 | isaac ishmael abraham | Can Isaac’s blessing be placed before the burial?
The account places the burial after Abraham’s death and the blessing after the burial. The combined interval splits at the burial. -/
theorem burial (death burial blessing : Nat) (h : death ≤ burial) (k : burial < blessing) :
    burial < blessing ∧ blessing - death = (burial - death) + (blessing - burial) := by
  omega

/-! Gen.26.15 Gen.26.16 Gen.26.17 Gen.26.18 | isaac abraham | Which names survive the reopening?
If each reopened well receives its former name, any selection of those wells yields the same ordered list of names. -/
theorem restored (former restored : Nat → String) (wells : List Nat)
    (h : ∀ w ∈ wells, restored w = former w) : wells.map restored = wells.map former := by
  exact List.map_congr_left h

def wells : List (String × Bool) :=
  [("Calumny", true), ("Enmity", true), ("Latitude", false)]

/-! Gen.26.19 Gen.26.20 Gen.26.21 Gen.26.22 | isaac esek sitnah rehoboth-h7344g | Which well breaks the sequence of disputes?
Filter Isaac’s three wells by the absence of a quarrel. The Douay names preserve the contrast in the account. -/
theorem room (name : String) : (name,false) ∈ wells ↔ name = "Latitude" := by
  simp [wells]

/-! Gen.26.23 Gen.26.24 Gen.26.25 | isaac beersheba | Does the well belong to the same campsite as the altar?
The tent stands where the altar was built. The servants dig where the tent stands. -/
theorem camp (altar tent well : String) (a : altar = tent) (b : tent = well) : altar = well := by
  exact a.trans b

/-! Gen.26.28 Gen.26.29 Gen.26.30 Gen.26.31 Gen.26.32 Gen.26.33 | isaac abundance-well beersheba | Does the same day determine the hour of the report?
The oath and the report share a day. Both possible orders of their hours are compatible with that constraint alone. -/
theorem sameDay (d : Nat) : ∃ a b : Nat, a / 24 = d ∧ b / 24 = d ∧ a < b := by
  exact ⟨24*d,24*d+1,by omega⟩

/-! Gen.29.1 Gen.29.2 Gen.29.3 Gen.29.4 Gen.29.5 Gen.29.6 | israel rachel | Do the three resting flocks exhaust the gathering?
If the three are present and the gathering is still incomplete, at least one more flock is expected. -/
theorem flocks (total : Nat) (present : 3 ≤ total) (waiting : total ≠ 3) : 1 ≤ total - 3 := by
  omega

end Bible.GenesisWells
