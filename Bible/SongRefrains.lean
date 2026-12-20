import Bible.Catalog

namespace Bible.SongRefrains

/-! Sng.1.4 | jerusalem kedar solomon | Can the two comparisons cancel one another?
The same speaker addresses the daughters of Jerusalem and invokes both the tents of Cedar and the curtains of Solomon. Treating those comparisons as mutually exclusive would make the description impossible. -/
theorem description (voice : Talmud.Person)
    (addresses : Talmud.Person → Catalog.Entry → Prop)
    (tents curtains : Talmud.Person → Talmud.Person → Prop)
    (audience : addresses voice Catalog.jerusalem)
    (dark : tents voice Catalog.kedar)
    (beautiful : curtains voice Catalog.solomon) :
    ¬ ∀ p, addresses p Catalog.jerusalem → tents p Catalog.kedar → ¬ curtains p Catalog.solomon := by
  exact fun rule => rule _ audience dark beautiful

/-! Sng.1.8 Sng.1.9 Sng.1.10 | pharaoh-h6547k | What does the promise add to the comparison with Pharao’s chariots?
The comparison introduces a promise of chains of gold inlaid with silver. A gold chain alone would still leave the promise of an inlay unmet. -/
theorem inlay (image : Talmud.Person → Prop)
    (gold silver : Prop)
    (chariots : image Catalog.«pharaoh-h6547k»)
    (chain : gold) :
    (image Catalog.«pharaoh-h6547k» ∧ gold ∧ silver) ↔ silver := by
  simp [chariots,chain]

def scents : List String := ["spikenard", "myrrh", "cypress"]

/-! Sng.1.11 Sng.1.12 Sng.1.13 | engedi | Where does the sequence of fragrances end?
The spikenard, myrrh and cypress appear in that order. Only the image of the cluster locates the fragrance in the vineyards of Engaddi. Matching scents to places by position isolates the last one. -/
theorem vineyard (places : List (Option Catalog.Entry))
    (sequence : places = [none,none,some Catalog.engedi]) :
    scents.length = places.length ∧ (scents.zip places).filter (fun x => x.2.isSome) = [("cypress",some Catalog.engedi)] ∧ scents.Nodup := by
  rw [sequence]
  decide

/-! Sng.1.14 Sng.1.15 Sng.1.16 |  | How does praise change direction?
One voice praises the other’s eyes and receives praise in turn before the voices speak of their shared lodging. For this pair the relation holds both ways. -/
theorem praise (Person : Type) (praises : Person → Person → Prop) (a b : Person) (first : praises a b) (reply : praises b a) : ∃ p, praises a p ∧ praises p a := by exact ⟨b, first, reply⟩

/-! Sng.2.1 Sng.2.2 Sng.2.3 Sng.2.4 | sharon | Which part of the flower image varies with the edition?
The field in the Western versions corresponds to Sharon in the Russian and Hebrew line. The lily of the valleys stays in both descriptions. Among those five readings the name Sharon occurs twice. The count concerns the first comparison only. -/
theorem comparisons (first : List (Option Catalog.Entry))
    (lines : first = [none,none,none,some Catalog.sharon,some Catalog.sharon]) :
    (first.filterMap id).eraseDups = [Catalog.sharon] ∧ first.count none = 3 ∧ first.count (some Catalog.sharon) = 2 := by
  rw [lines]
  decide

/-! Sng.2.6 Sng.8.3 |  | Which hand supports the head in both embraces?
Each passage places the left hand under the head and assigns the embrace to the right. The two ordered pairs agree and reversing the roles changes the pair. -/
theorem hands (Side : Type) (left right : Side) (distinct : left ≠ right) : (left, right) ≠ (right, left) := by exact fun same => distinct (congrArg Prod.fst same)

/-! Sng.2.7 Sng.3.5 Sng.8.4 | jerusalem | Does omitting the roes and harts from the last appeal remove the limit on waking the beloved?
The three appeals address the daughters of Jerusalem. In the last the animals drop out, while the condition about willingness remains. If all three appeals impose that condition, none permits waking before it is met. -/
theorem refrain (mayWake : Catalog.Entry → Nat → Prop)
    (willing : Nat → Prop)
    (charge : ∀ c ∈ [2,3,8], mayWake Catalog.jerusalem c → willing c)
    (wait : ¬ willing 8) :
    ¬ mayWake Catalog.jerusalem 8 ∧ ∀ c ∈ [2,3,8], ¬ willing c → ¬ mayWake Catalog.jerusalem c := by
  exact ⟨mt (charge 8 (by decide)) wait, fun c hc => mt (charge c hc)⟩

/-! Sng.2.8 Sng.2.9 Sng.2.17 Sng.8.14 | bether-mountain | Does the comparison to a roe specify which way the beloved is moving?
The voice first announces his coming. On the mountains of Bether it calls him back, and the final line tells him to flee. The image occurs with each direction, so extracting the image loses the direction. -/
theorem direction (motions : List (String × String × Option Catalog.Entry))
    (lines : motions = [("come","roe",none),("return","roe",some Catalog.«bether-mountain»),("flee","roe",none)]) :
    (motions.map (fun row => row.2.1)).eraseDups = ["roe"] ∧
    (motions.map Prod.fst).Nodup ∧ (motions.find? (fun x => x.2.2.isSome)).map Prod.fst = some "return" := by
  rw [lines]
  decide

/-! Sng.2.15 |  | Why catch the little foxes in a flourishing vineyard?
The vines can flourish while the foxes threaten them. The request treats flourishing as compatible with danger. -/
theorem foxes (flourishes threatened : Prop) (vines : flourishes) (foxesPresent : threatened) : ¬(flourishes → ¬threatened) := by exact fun safe => safe vines foxesPresent

/-! Sng.2.16 Sng.6.2 Sng.7.10 |  | How do the first two declarations of belonging correspond?
The first gives the beloved’s relation first. The later declaration reverses the order, and the last speaks of his turning toward the speaker. The two full conjunctions carry the same assertions. -/
theorem belonging (mine his : Prop) : (mine ∧ his) ↔ (his ∧ mine) := by exact and_comm

/-! Sng.3.1 Sng.3.2 Sng.3.3 Sng.3.4 |  | Does either failed search end the quest?
The first two searches fail. The watchmen find the speaker before she finds her beloved. Encoding only her own results puts the first success after two failures. -/
theorem search : [false, false, true].findIdx id = 2 := by decide

/-! Sng.3.3 Sng.3.4 Sng.5.6 Sng.5.7 |  | Does being found by watchmen guarantee finding the beloved?
In one scene she finds him after passing the watchmen. In the other she calls unanswered, and the keepers wound her and take her veil. The second encounter defeats a guaranteed successful outcome within the scene. -/
theorem keepers (foundByWatch foundBeloved : Prop) (encounter : foundByWatch) (unanswered : ¬foundBeloved) : ¬(foundByWatch → foundBeloved) := by exact fun rule => unanswered (rule encounter)

def procession : List (String × String) := [("litter", "wood of Libanus"), ("pillars", "silver"), ("seat", "gold"), ("ascent", "purple")]

/-! Sng.3.6 Sng.3.7 Sng.3.8 Sng.3.9 Sng.3.10 | israel solomon lebanon jerusalem | Is there one sword per pair of guards or one per man?
Sixty of Israel’s warriors stand round Solomon’s bed and each has a sword. Counting one sword for each man rules out thirty. The later description makes the litter of wood from Libanus and names the daughters of Jerusalem as beneficiaries. Only the seat is described as gold. -/
theorem litter (guards : Talmud.Person → Talmud.Person → Nat)
    (swords : Talmud.Person → Nat)
    (wood audience : Talmud.Person → Catalog.Entry)
    (escort : guards Catalog.israel Catalog.solomon = 60)
    (armed : guards Catalog.israel Catalog.solomon ≤ swords Catalog.solomon)
    (material : wood Catalog.solomon = Catalog.lebanon)
    (daughters : audience Catalog.solomon = Catalog.jerusalem) :
    30 < swords Catalog.solomon ∧ wood Catalog.solomon ≠ audience Catalog.solomon ∧
    (procession.filter (fun part => part.2 == "gold")).map Prod.fst = ["seat"] := by
  rw [material,daughters]
  exact ⟨by omega,by decide,by decide⟩

/-! Sng.4.1 Sng.4.2 Sng.6.4 Sng.6.5 | gilead | Which two details recur in the paired comparisons of hair and teeth?
Both descriptions name Galaad in the picture of the goats. In both, the washed flock has twins throughout. If each ewe has two young there can be no barren ewe in either flock. -/
theorem twins (Ewe : Type)
    (hill : Nat → Catalog.Entry)
    (young : Nat → Ewe → Nat)
    (first : hill 4 = Catalog.gilead)
    (again : hill 6 = Catalog.gilead)
    (allTwins : ∀ c ∈ [4,6], ∀ e, young c e = 2) :
    hill 4 = hill 6 ∧ ¬ (∃ c ∈ [4,6], ∃ e, young c e = 0) := by
  refine ⟨first.trans again.symm, ?_⟩
  rintro ⟨c,hc,e,h⟩
  rw [allTwins c hc e] at h
  contradiction

/-! Sng.4.5 Sng.4.6 Sng.4.7 Sng.7.3 |  | How far does the claim of beauty extend?
After the twin roes and the mountain of myrrh the speaker declares the beloved wholly fair. A single blemish would conflict with the explicit absence of spots. -/
theorem spotless (Part : Type) (spotted : Part → Prop) (clear : ∀ p, ¬spotted p) : ¬(∃ p, spotted p) := by rintro ⟨p, h⟩; exact clear p h

/-! Deu.3.8 Deu.3.9 Sng.4.8 | lebanon amana hermon-mount | How many summit names remain when two forms for Hermon share a key?
The invitation from Libanus names Amana, Sanir and Hermon. Deuteronomy 3:9 associates Sanir with Hermon. Under that identification the three spellings lead to two summit keys. This count concerns the directory, and leaves the physical extent of the range open. -/
theorem summits (fromLand : Catalog.Entry)
    (origin : fromLand = Catalog.lebanon)
    (tops : List (String × Catalog.Entry))
    (names : tops = [("Amana",Catalog.amana),("Sanir",Catalog.«hermon-mount»),("Hermon",Catalog.«hermon-mount»)]) :
    ([fromLand] ++ tops.map Prod.snd).eraseDups.length = 3 ∧ (tops.map Prod.fst).eraseDups.length = 3 ∧
    (tops.map Prod.snd).eraseDups.length = 2 := by
  rw [origin,names]
  decide

/-! Sng.4.9 Sng.4.10 |  | What does the comparison with all spices entail?
The speaker first speaks of being wounded by one look. The comparison of the ointments with every spice then includes any particular spice in that class. -/
theorem perfume (Scent : Type) (spice surpassed : Scent → Prop) (allSpices : ∀ s, spice s → surpassed s) (s : Scent) (exceptional : ¬surpassed s) : ¬spice s := by exact fun h => exceptional (allSpices s h)

/-! Sng.4.12 Sng.4.13 Sng.4.14 Sng.4.15 Sng.4.16 Sng.5.1 | lebanon | Does enclosure of the garden preclude a strong stream from Libanus?
The poem calls the garden enclosed and the fountain sealed. It also describes a flowing well. Closing access to the garden therefore cannot entail that no water enters it from the named source. -/
theorem garden (enclosed sealed : Prop)
    (stream : Catalog.Entry → Prop)
    (wall : enclosed)
    (closed : sealed)
    (water : stream Catalog.lebanon) :
    ¬ (enclosed ∧ sealed → ∀ source, ¬ stream source) := by
  exact fun barrier => barrier ⟨wall,closed⟩ _ water

/-! Sng.5.2 Sng.5.3 Sng.5.4 Sng.5.5 Sng.5.6 |  | Does rising to open the door ensure a meeting?
The voice at the door speaks of dew. After hesitating over her garment and washed feet, she rises and opens. He has already turned away. The delay separates opening from meeting. -/
theorem door (departure opening : Nat) (gone : departure < opening) : ¬(opening ≤ departure) := by omega

def portrait : List (String × String) := [("head", "gold"), ("locks", "raven"), ("eyes", "doves"), ("cheeks", "spices"), ("lips", "lilies"), ("hands", "gold"), ("belly", "ivory"), ("legs", "marble")]

/-! Sng.5.9 Sng.5.10 Sng.5.11 Sng.5.12 Sng.5.13 Sng.5.14 Sng.5.15 Sng.5.16 | jerusalem lebanon | Which parts of the portrait specifically use the image of gold?
The survey of eight parts puts gold at the head and hands. The legs themselves are marble, with gold mentioned for their bases. The closing comparison to Libanus describes the whole figure presented to the daughters of Jerusalem. -/
theorem gold (audience likeness : Catalog.Entry)
    (hear : audience = Catalog.jerusalem)
    (figure : likeness = Catalog.lebanon) :
    (portrait.filter (fun pair => pair.2 == "gold")).map Prod.fst = ["head","hands"] ∧
    portrait.getLast? = some ("legs","marble") ∧ likeness ≠ audience := by
  rw [hear,figure]
  decide

/-! Sng.5.17 Sng.6.1 |  | Where can the companions join the search?
The question asks where he has turned. The reply places him in his garden among the spices, gathering lilies. A search including that garden includes the stated destination. -/
theorem destination (Place : Type) (gardenPlace destinationPlace : Place) (searched : Place → Prop) (answer : destinationPlace = gardenPlace) (plan : searched gardenPlace) : searched destinationPlace := by rw [answer]; exact plan

/-! Sng.6.3 Sng.6.9 | jerusalem tirzah | Which city comparison occurs in all five readings?
The Douay verse compares the beloved to Jerusalem. The corresponding Hebrew and Russian verse also names Thersa. Read each list as the cities named in the respective line. Their common city survives regardless of the order of the two comparisons. -/
theorem awe (one two : List Catalog.Entry)
    (western : one = [Catalog.jerusalem])
    (eastern : two = [Catalog.tirzah,Catalog.jerusalem])
    (city : Catalog.Entry) :
    city ∈ one ∧ city ∈ two ↔ city = Catalog.jerusalem := by
  rw [western,eastern]
  simp
  grind

/-! Sng.6.7 Sng.6.8 |  | Does the enumeration give the size of the entire company?
Sixty queens and eighty concubines give 140 before the unnumbered maidens. The unique dove is singled out without adding a new class to the count. -/
theorem company (maidens : Nat) : 60 + 80 + maidens = 140 + maidens ∧ 140 ≤ 60 + 80 + maidens := by omega

/-! Sng.6.10 Sng.6.11 Sng.6.12 Sng.7.1 | amminadib shulammites | How are the four calls to return arranged around the Sulamitess?
After the chariots of Aminadab the speaker calls twice on each side of the address. The repetition invites one woman back. The following question repeats that address across the chapter boundary. -/
theorem returns (sequence : List (Option Catalog.Entry))
    (afterChariotsOf : Talmud.Person → List (Option Catalog.Entry))
    (order : afterChariotsOf Catalog.amminadib = sequence)
    (words : sequence = [none,none,some Catalog.shulammites,none,none]) :
    (afterChariotsOf Catalog.amminadib).count none = 4 ∧ sequence.take 2 = sequence.drop 3 ∧
    sequence.filterMap id = [Catalog.shulammites] := by
  rw [order,words]
  decide

/-! Sng.7.2 Sng.7.3 Sng.7.5 Sng.7.6 Sng.7.7 | carmel-mount | Do the comparisons of head and hair give the same image?
The praise moves from a head like Carmel to hair like purple. In the same portrait, the breasts are compared with twin roes and then with clusters. More than one image can belong to one part. -/
theorem images (likeHill : String → Catalog.Entry → Prop)
    (likeThing : String → String → Prop)
    (head : likeHill "head" Catalog.«carmel-mount»)
    (hair : likeThing "hair" "purple")
    (roes : likeThing "breasts" "roes")
    (clusters : likeThing "breasts" "clusters") :
    likeHill "head" Catalog.«carmel-mount» ∧ likeThing "hair" "purple" ∧
    ¬ (∀ part a b, likeThing part a → likeThing part b → a = b) := by
  exact ⟨head,hair,fun unique => (by decide : ("roes" : String) ≠ "clusters") (unique _ _ _ roes clusters)⟩

/-! Sng.7.11 Sng.7.12 |  | Does the invitation to visit the vineyards assume they have flourished?
The proposed trip through the fields and villages is to inspect the vines and pomegranates. A plan by itself cannot establish that the vineyard has flourished. -/
theorem inspection : ¬(∀ planned flourishing : Prop, planned → flourishing) := by
  intro assumed
  exact assumed True False trivial

/-! Sng.8.1 |  | What does the wish for a brother seek to remove?
The speaker imagines a public greeting that no one would despise. One contemptuous onlooker would defeat that part of the wish. -/
theorem greeting (Person : Type) (despises : Person → Prop) (someone : ∃ p, despises p) : ¬(∀ p, ¬despises p) := by obtain ⟨p, h⟩ := someone; exact fun none => none p h

/-! Sng.8.5 Sng.8.6 Sng.8.7 | sheol | How are the two threats to love distinguished?
The desert ascent leads to the request for a seal on heart and arm. The flames of love resist both quenching by waters and drowning by floods. Either proposed defeat contradicts the paired denials. -/
theorem waters (quenched drowned : Prop) (manyWaters : ¬quenched) (floods : ¬drowned) : ¬(quenched ∨ drowned) := by exact fun threat => threat.elim manyWaters floods

end Bible.SongRefrains
