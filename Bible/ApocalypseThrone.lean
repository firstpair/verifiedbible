import Bible.Catalog

namespace Bible.ApocalypseThrone

/-! Rev.4.1 Rev.4.2 Rev.4.3 Rev.4.5 Rev.4.6 |  | Which things are before the throne and which surround it?
The opened door introduces a throne and a seated figure. The rainbow encircles the throne, while the lamps burn before it and the sea like glass is in its sight. Recording these three descriptions separately keeps the rainbow's emerald comparison apart from the crystal comparison. -/
theorem view :
    let view := [("rainbow","around","emerald"),("lamps","before","burning"),("sea","in sight","crystal")]
  (view.filter (fun x => x.2.1 == "around")).map Prod.fst = ["rainbow"] ∧ (view.filter (fun x => x.2.2 == "crystal")).map Prod.fst = ["sea"] ∧ (view.map (fun x => x.2.1)).Nodup := by
  decide

/-! Rev.4.4 Rev.4.9 Rev.4.10 | elders-throne | If each of the seated elders has one crown, how many crowns do they lay before the throne?
There are twenty-four seats around the central throne and twenty-four elders. With one seat and one crown apiece and every crown laid down, the crowns account for all the peripheral seats. Counting the central throne as a seat would give one more seat than crowns. -/
theorem seats (size : Catalog.Entry → Nat)
    (seats crowns : Nat)
    (places : seats = 24)
    (occupied : size Catalog.«elders-throne» = seats)
    (each : crowns = size Catalog.«elders-throne») :
    crowns = 24 ∧ seats + 1 = crowns + 1 ∧ crowns ≠ seats + 1 := by
  omega

/-! Rev.4.5 Rev.5.6 | the-lamb elders-throne | Are the two sets of seven images enough to establish fourteen spirits?
The lamps before the throne and the Lamb's eyes are both explained through the seven spirits. Using a common set of seven referents gives a model of those descriptions with fourteen images and seven distinct referents. This calculation does not identify an individual lamp with an eye. -/
theorem seven :
    let lamps := List.range 7
  let eyes := List.range 7
  (lamps ++ eyes).length = 14 ∧ (lamps ++ eyes).eraseDups.length = 7 ∧ (lamps ++ eyes).count 3 = 2 := by
  decide

/-! Rev.4.6 Rev.4.7 Rev.4.8 |  | How can the creatures' six wings each be counted without confusing their number with the elders?
The text gives four appearances in order and six wings to each of the four. The total happens to equal the number of elders. The objects counted in the two totals are different. -/
theorem wings :
    let creatures := ["lion","calf","human face","flying eagle"]
  let wings := creatures.flatMap (fun name => (List.range 6).map (fun i => (name,i)))
  creatures[2]? = some "human face" ∧ wings.length = 24 ∧ wings.Nodup ∧ (wings.filter (fun wing => wing.1 == "lion")).length = 6 := by
  decide

/-! Rev.4.8 Rev.4.9 Rev.4.10 Rev.4.11 | elders-throne | Which response follows when the creatures give glory to the creator?
The creatures' praise marks the occasions on which the elders fall down and lay down their crowns. At any one of those occasions the group therefore performs both acts. Their speech gives creation as the reason for worthiness. -/
theorem response (praise : Nat → Prop)
    (bow layDown : Catalog.Entry → Nat → Prop)
    (response : ∀ time, praise time → bow Catalog.«elders-throne» time ∧ layDown Catalog.«elders-throne» time) :
    ¬ ∃ t, praise t ∧ (¬ bow Catalog.«elders-throne» t ∨ ¬ layDown Catalog.«elders-throne» t) := by
  rintro ⟨t,p,h|h⟩
  · exact h (response t p).1
  · exact h (response t p).2

/-! Rev.5.1 Rev.5.2 Rev.5.3 Rev.5.4 Rev.5.5 |  | Why can the opening search fail without ruling out the subsequent announcement?
No suitable opener has been found when John weeps. An elder then announces a victory. Treating the first result as the result of a search at one stage leaves room for a successful announcement at another. The negative and positive reports force those stages to differ. -/
theorem scroll (found : Nat → Nat → Prop)
    (earlier later x : Nat)
    (search : ¬ ∃ p, found earlier p)
    (report : found later x) : earlier ≠ later := by
  rintro rfl
  exact search ⟨x,report⟩

/-! Rev.5.5 Rev.22.16 | elders-throne judah tribe-judah david jesus | Which family and tribal descriptions stand together in the elder's announcement?
An elder identifies the victorious one by the tribe of Juda and the root of David. The speaker in the last chapter uses the root title of himself. Under the explicit assumption that this description has a unique bearer, the announcement's two descriptions apply to Jesus. The assumption states what the comparison needs. -/
theorem root (speaks : Catalog.Entry → Talmud.Person → Prop)
    (tribe : Talmud.Person → Catalog.Entry)
    (member root : Talmud.Person → Talmud.Person → Prop)
    (x : Talmud.Person)
    (elder : speaks Catalog.«elders-throne» x)
    (tribal : tribe Catalog.judah = Catalog.«tribe-judah»)
    (lion : member x Catalog.judah)
    (ancestry : root x Catalog.david)
    (closing : root Catalog.jesus Catalog.david)
    (unique : ∀ a b, root a Catalog.david → root b Catalog.david → a = b) :
    speaks Catalog.«elders-throne» Catalog.jesus ∧ member Catalog.jesus Catalog.judah ∧ tribe Catalog.judah = Catalog.«tribe-judah» := by
  have e := unique _ _ ancestry closing
  subst x
  exact ⟨elder,lion,tribal⟩

/-! Rev.5.6 Rev.5.7 Rev.5.8 | the-lamb elders-throne | Where does the scroll pass between the vision of the Lamb and the elders' response?
The narrative places the Lamb among the elders, then describes its taking the book from the right hand. The response takes place before the Lamb. With these events in the reported sequence the response is later than the first sight of the Lamb. -/
theorem transfer (among beforeGroup : Catalog.Entry → Catalog.Entry → Nat)
    (take : Catalog.Entry → Nat)
    (seen : among Catalog.«the-lamb» Catalog.«elders-throne» < take Catalog.«the-lamb»)
    (reply : take Catalog.«the-lamb» < beforeGroup Catalog.«the-lamb» Catalog.«elders-throne») :
    among Catalog.«the-lamb» Catalog.«elders-throne» + 2 ≤ beforeGroup Catalog.«the-lamb» Catalog.«elders-throne» := by
  omega

/-! Rev.5.8 Rev.5.9 Rev.5.10 | the-lamb | Does the song's claim about people from every tribe imply redemption of every member of each tribe?
The song ranges over peoples and says that people have been purchased from them. The distinction between a person from every group and every person in every group survives even when each group has a representative. A two-member example in each group separates the quantifiers. -/
theorem song :
    ¬ ∀ chosen : Bool → Bool → Prop, (∀ tribe, ∃ person, chosen tribe person) → ∀ tribe person, chosen tribe person := by
  intro h
  have bad := h (fun _ p => p = true) (fun _ => ⟨true,rfl⟩) false false
  contradiction

/-! Rev.5.11 Rev.5.12 Rev.5.13 Rev.5.14 | the-lamb elders-throne | Do the voices from the sea fall within the wider acclamation after the angels' song?
In addition to the angels around the elders, John reports a voice from every creature. The last list expressly includes the sea. Each sea creature in the domain then addresses the Lamb, and the elders' concluding response remains distinct from the voices that prompted it. -/
theorem sea (sea creature : Nat → Prop)
    (acclaims : Nat → Catalog.Entry → Prop)
    (bows : Catalog.Entry → Prop)
    (included : ∀ x, sea x → creature x)
    (chorus : ∀ x, creature x → acclaims x Catalog.«the-lamb»)
    (response : bows Catalog.«elders-throne») :
    (∀ x, sea x → acclaims x Catalog.«the-lamb») ∧ bows Catalog.«elders-throne» := by
  exact ⟨fun x s => chorus x (included x s),response⟩

end Bible.ApocalypseThrone
