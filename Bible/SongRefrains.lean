namespace Bible.SongRefrains

/-! Sng.1.4 | jerusalem kedar solomon | What does the speaker assert together?
She addresses the daughters of Jerusalem with the images of Cedar’s tents and Solomon’s curtains. Her self-description rules out treating the two qualities as incompatible. -/
theorem description (dark beautiful : Prop) (voice : dark ∧ beautiful) : ¬(dark → ¬beautiful) := by exact fun exclusion => exclusion voice.1 voice.2

/-! Sng.1.8 Sng.1.9 Sng.1.10 | pharaoh-h6547k | Which metals are promised after the comparisons with chariots, doves and jewels?
The chains are to combine gold with silver inlay. A chain of gold alone would leave the promise incomplete. -/
theorem inlay (gold silver : Prop) (plain : ¬silver) : ¬(gold ∧ silver) := by exact fun work => plain work.2

def scents : List String := ["spikenard", "myrrh", "cypress"]

/-! Sng.1.11 Sng.1.12 Sng.1.13 | engedi | Which fragrance closes the sequence at Engaddi?
Spikenard gives off its scent as the king rests, then come the bundle of myrrh and the cluster of cypress in the vineyards. -/
theorem vineyard : scents.length = 3 ∧ scents.getLast? = some "cypress" ∧ scents.Nodup := by decide

/-! Sng.1.14 Sng.1.15 Sng.1.16 |  | How does praise change direction?
One voice praises the other’s eyes and receives praise in turn before the voices speak of their shared lodging. For this pair the relation holds both ways. -/
theorem praise (Person : Type) (praises : Person → Person → Prop) (a b : Person) (first : praises a b) (reply : praises b a) : ∃ p, praises a p ∧ praises p a := by exact ⟨b, first, reply⟩

/-! Sng.2.1 Sng.2.2 Sng.2.3 Sng.2.4 |  | How are the lily and the apple tree paired?
One comparison sets a lily among thorns and the other an apple tree among forest trees. The second adds shade and sweet fruit before the invitation into the wine cellar. The two comparisons reverse the roles of speaker and beloved. -/
theorem comparisons (Person : Type) (singlesOut : Person → Person → Prop) (a b : Person) (distinct : a ≠ b) (lily : singlesOut a b) (tree : singlesOut b a) : ¬(∀ x y, singlesOut x y → singlesOut y x → x = y) := by exact fun rule => distinct (rule a b lily tree)

/-! Sng.2.6 Sng.8.3 |  | Which hand supports the head in both embraces?
Each passage places the left hand under the head and assigns the embrace to the right. The two ordered pairs agree and reversing the roles changes the pair. -/
theorem hands (Side : Type) (left right : Side) (distinct : left ≠ right) : (left, right) ≠ (right, left) := by exact fun same => distinct (congrArg Prod.fst same)

/-! Sng.2.7 Sng.3.5 Sng.8.4 | jerusalem | What is the common limit on waking the beloved?
All three addresses to the daughters of Jerusalem defer waking until the beloved pleases. This supplies a necessary condition for permission, without requiring anyone to wake her as soon as she pleases. -/
theorem refrain (willing permitted : Prop) (limit : permitted → willing) (wait : ¬willing) : ¬permitted := by exact fun h => wait (limit h)

/-! Sng.2.8 Sng.2.9 Sng.2.17 Sng.8.14 | bether-mountain | What carries from the approach to the closing call?
The roe and the young hart appear in the approach, the request to return on Bether and the final call on the mountains of spices. The repeated likeness alone cannot determine the direction of travel. -/
theorem direction : ∃ resemblesRoe : Bool → Prop, resemblesRoe true ∧ resemblesRoe false ∧ true ≠ false := by exact ⟨fun _ => True, trivial, trivial, by decide⟩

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

/-! Sng.3.6 Sng.3.7 Sng.3.8 Sng.3.9 Sng.3.10 | solomon israel lebanon jerusalem | What is made of gold in the procession?
After the scented smoke and the armed escort, the description turns to Solomon’s litter. Filtering the four material descriptions for gold singles out the seat. -/
theorem litter : (procession.filter (fun part => part.2 == "gold")).map Prod.fst = ["seat"] := by decide

/-! Sng.4.1 Sng.4.2 Sng.6.4 Sng.6.5 | gilead | What does the repeated flock comparison exclude?
Twice the hair is compared with goats from Galaad and the teeth with sheep coming from washing. Every ewe in the image has twins, so none has zero young. -/
theorem twins (Ewe : Type) (young : Ewe → Nat) (allTwins : ∀ e, young e = 2) : ¬(∃ e, young e = 0) := by rintro ⟨e, h⟩; rw [allTwins] at h; contradiction

/-! Sng.4.5 Sng.4.6 Sng.4.7 Sng.7.3 |  | How far does the claim of beauty extend?
After the twin roes and the mountain of myrrh the speaker declares the beloved wholly fair. A single blemish would conflict with the explicit absence of spots. -/
theorem spotless (Part : Type) (spotted : Part → Prop) (clear : ∀ p, ¬spotted p) : ¬(∃ p, spotted p) := by rintro ⟨p, h⟩; exact clear p h

/-! Sng.4.8 | lebanon amana hermon-mount | How many summit names follow the call from Libanus?
Amana, Sanir and Hermon are three different written names. Counting names leaves open whether two designate the same mountain. -/
theorem summits : ["Amana", "Sanir", "Hermon"].eraseDups.length = 3 := by decide

/-! Sng.4.9 Sng.4.10 |  | What does the comparison with all spices entail?
The speaker first speaks of being wounded by one look. The comparison of the ointments with every spice then includes any particular spice in that class. -/
theorem perfume (Scent : Type) (spice surpassed : Scent → Prop) (allSpices : ∀ s, spice s → surpassed s) (s : Scent) (exceptional : ¬surpassed s) : ¬spice s := by exact fun h => exceptional (allSpices s h)

/-! Sng.4.12 Sng.4.13 Sng.4.14 Sng.4.15 Sng.4.16 Sng.5.1 | lebanon | Can an enclosed garden have flowing water?
The garden and sealed fountain introduce the inventory of plants. A stream from Libanus and the appeal to the two winds precede the invitation to enter. In this image enclosure coexists with flow. -/
theorem garden (enclosed flowing : Prop) (wall : enclosed) (stream : flowing) : ¬(enclosed → ¬flowing) := by exact fun still => still wall stream

/-! Sng.5.2 Sng.5.3 Sng.5.4 Sng.5.5 Sng.5.6 |  | Does rising to open the door ensure a meeting?
The voice at the door speaks of dew. After hesitating over her garment and washed feet, she rises and opens. He has already turned away. The delay separates opening from meeting. -/
theorem door (departure opening : Nat) (gone : departure < opening) : ¬(opening ≤ departure) := by omega

def portrait : List (String × String) := [("head", "gold"), ("locks", "raven"), ("eyes", "doves"), ("cheeks", "spices"), ("lips", "lilies"), ("hands", "gold"), ("belly", "ivory"), ("legs", "marble")]

/-! Sng.5.9 Sng.5.10 Sng.5.11 Sng.5.12 Sng.5.13 Sng.5.14 Sng.5.15 Sng.5.16 | lebanon jerusalem | Where does gold recur in the answer to the daughters?
The reply moves from the head to the legs and ends by naming the beloved as a friend. In this selection of primary comparisons the head and hands share gold. The bases of the marble pillars are a further detail. -/
theorem gold : (portrait.filter (fun pair => pair.2 == "gold")).map Prod.fst = ["head", "hands"] := by decide

/-! Sng.5.17 Sng.6.1 |  | Where can the companions join the search?
The question asks where he has turned. The reply places him in his garden among the spices, gathering lilies. A search including that garden includes the stated destination. -/
theorem destination (Place : Type) (gardenPlace destinationPlace : Place) (searched : Place → Prop) (answer : destinationPlace = gardenPlace) (plan : searched gardenPlace) : searched destinationPlace := by rw [answer]; exact plan

/-! Sng.6.3 Sng.6.9 | jerusalem | What image joins the praise of Jerusalem to the rising dawn?
The description of beauty as Jerusalem and the question about the morning both compare the figure to an army in array. Being lovely and inspiring awe occur together. -/
theorem awe (lovely formidable : Prop) (beauty : lovely) (army : formidable) : ¬(lovely → ¬formidable) := by exact fun claim => claim beauty army

/-! Sng.6.7 Sng.6.8 |  | Does the enumeration give the size of the entire company?
Sixty queens and eighty concubines give 140 before the unnumbered maidens. The unique dove is singled out without adding a new class to the count. -/
theorem company (maidens : Nat) : 60 + 80 + maidens = 140 + maidens ∧ 140 ≤ 60 + 80 + maidens := by omega

/-! Sng.6.10 Sng.6.11 Sng.6.12 | amminadib shulammites | How insistently is the Sulamitess called back?
After the garden and the chariots of Aminadab the call to return sounds twice before the address and twice after it. -/
theorem returns : (["return", "return", "Sulamitess", "return", "return"] : List String).count "return" = 4 := by decide

/-! Sng.7.2 Sng.7.3 Sng.7.5 Sng.7.6 Sng.7.7 | carmel-mount | Do the comparisons assign only one image to each feature?
The description passes from the bowl and wheat to twin roes, Carmel and the palm. The same feature is compared with twin roes and then with clusters. Those two images defeat uniqueness. -/
theorem images (Image : Type) (roes clusters : Image) (applies : Image → Prop) (first : applies roes) (second : applies clusters) (different : roes ≠ clusters) : ¬(∀ x y, applies x → applies y → x = y) := by exact fun unique => different (unique roes clusters first second)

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
