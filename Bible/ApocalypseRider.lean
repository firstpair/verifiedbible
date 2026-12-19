import Bible.Catalog

namespace Bible.ApocalypseRider

/-! Rev.19.1 Rev.19.2 Rev.19.3 Rev.19.4 Rev.19.5 Rev.19.6 | elders-throne | How many times does the response Alleluia occur before the marriage announcement?
The first two cries come from the multitude. The third accompanies the elders and the four living creatures. The last is heard in a voice compared to many waters and thunder. The call from the throne in between is a summons to praise. -/
theorem alleluia :
    let cries : List (Nat × List Catalog.Entry) := [(1,[]),(3,[]),(4,[Catalog.«elders-throne»]),(6,[])]
  (cries.map Prod.fst).Nodup ∧ cries.length = 4 ∧ (cries.filter (fun entry => entry.2.contains Catalog.«elders-throne»)).map Prod.fst = [4] ∧ 5 ∉ cries.map Prod.fst := by
  decide

/-! Rev.19.7 Rev.19.8 Rev.19.9 Rev.19.14 |  | Does the shared description of fine linen identify the bride with the following armies?
The bride receives fine linen and the armies on white horses also wear it. The garment gives a shared description. Two distinct subjects can satisfy it even if linen is the only garment recorded for each. The blessing of guests at supper supplies another role. -/
theorem linen : ¬ ∀ (linen : Bool → Prop) (bride army : Bool), linen bride → linen army → bride = army := by
  intro rule
  have h := rule (fun _ => True) true false trivial trivial
  contradiction

/-! Rev.19.9 Rev.19.10 Rev.22.8 Rev.22.9 | john-patmos jesus | What correction does the messenger give when John falls at his feet?
The messenger calls himself a fellow servant of John and of those who bear the testimony of Jesus. He directs worship to God. Given that direction and the prohibition, a rule requiring worship of every fellow servant would contradict the exchange. -/
theorem servant (testifies fellow : Nat → Talmud.Person → Prop)
    (adore : Nat → Prop)
    (messenger : Nat)
    (shared : fellow messenger Catalog.«john-patmos»)
    (company : ∀ p, testifies p Catalog.jesus → fellow p Catalog.«john-patmos»)
    (refusal : ¬ adore messenger) :
    (¬ ∀ p, fellow p Catalog.«john-patmos» → adore p) ∧ (∀ p, testifies p Catalog.jesus → fellow p Catalog.«john-patmos») := by
  exact ⟨fun h => refusal (h _ shared),company⟩

/-! Rev.19.11 Rev.19.12 Rev.19.13 Rev.19.14 Rev.19.15 Rev.19.16 | word-of-god | Does a title disclosed for the rider reveal the name known to him alone?
The rider is described as faithful and true, called the Word of God and given a royal inscription. The account also distinguishes a name known only to him. If a reader knows the published title and lacks that other name, the two expressions cannot be identical for that reader. -/
theorem names (title : Catalog.Entry → String)
    (hidden : String)
    (known : String → Prop)
    (given : known (title Catalog.«word-of-god»))
    (withheld : ¬ known hidden) : title Catalog.«word-of-god» ≠ hidden := by
  intro same
  exact withheld (same ▸ given)

/-! Rev.19.15 Rev.19.16 Rev.19.17 Rev.19.18 Rev.19.21 |  | Who answers the second invitation in the chapter?
The angel in the sun addresses birds for a supper. Kings, officers, horses and riders appear among the objects of the invitation and the birds are filled at the end. The line about the marriage supper has a different function. The list of objects does not make a king or a rider the bird addressed. -/
theorem suppers :
    let summoned := ["birds"]
  let described := ["kings","tribunes","mighty men","horses","riders","freemen","bondmen","little","great"]
  described.filter summoned.contains = [] ∧ "horses" ∈ described ∧ "riders" ∈ described := by
  decide

/-! Rev.19.19 Rev.19.20 Rev.19.21 Rev.20.9 Rev.20.10 | false-prophet-rev | Who goes into the pool alive before the fate of the remaining army is described?
The beast and the false prophet are taken together. The rest are slain with the sword. The later account places the devil where the earlier pair already are. An earlier and a later report about the false prophet thus concern a single indexed role. -/
theorem pair (takenAlive withBeast : Talmud.Person → Prop)
    (others bySword : Talmud.Person → Prop)
    (seized : takenAlive Catalog.«false-prophet-rev»)
    (later : withBeast Catalog.«false-prophet-rev»)
    (distinction : ∀ p, others p → ¬ takenAlive p ∧ bySword p) :
    withBeast Catalog.«false-prophet-rev» ∧ ¬ others Catalog.«false-prophet-rev» := by
  exact ⟨later,fun h => (distinction _ h).1 seized⟩

end Bible.ApocalypseRider
