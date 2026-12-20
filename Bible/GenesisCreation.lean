import Bible.Catalog

namespace Bible.GenesisCreation

-- The works of the six days, numbered by day.
def works : List (Nat × String) :=
  [(1, "light"), (2, "firmament"), (3, "dry land"), (3, "herbs and trees"), (4, "lights"),
   (5, "fishes and fowl"), (6, "beasts"), (6, "man")]

-- Each patriarch before the flood: age at his son's birth, years after, and the total given.
structure Life where
  name : String
  atSon : Nat
  after : Nat
  total : Nat
  deriving DecidableEq

def lives : List Life :=
  [⟨"Adam", 130, 800, 930⟩, ⟨"Seth", 105, 807, 912⟩, ⟨"Enos", 90, 815, 905⟩, ⟨"Cainan", 70, 840, 910⟩,
   ⟨"Malaleel", 65, 830, 895⟩, ⟨"Jared", 162, 800, 962⟩, ⟨"Henoch", 65, 300, 365⟩,
   ⟨"Mathusala", 187, 782, 969⟩, ⟨"Lamech", 182, 595, 777⟩]

/-! Gen.1.1 |  | What comes before the first day?
“In the beginning God created heaven, and earth.” The heaven and earth are made before any work is numbered. Every numbered work falls on a day from one to six. -/
theorem sixDays : works.all (fun w => 1 ≤ w.1 && w.1 ≤ 6) = true := by decide

/-! Gen.1.13 |  | Which day has two works?
“And the evening and the morning were the third day.” The dry land and the herbs are both made on the third day, as beasts and man are on the sixth. -/
theorem thirdDayTwice : (works.filter (·.1 = 3)).length = 2 ∧ (works.filter (·.1 = 6)).length = 2 := by decide

/-! Gen.1.14 Gen.1.15 Gen.1.16 Gen.1.17 Gen.1.18 Gen.1.19 |  | What are the lights for?
“Let them be for signs, and for seasons, and for days and years.” Two great lights and the stars rule day and night, made on the fourth day after the light of the first. -/
theorem lightsAfterLight : (works.find? (·.2 = "lights")).map (·.1) = some 4 ∧ (works.find? (·.2 = "light")).map (·.1) = some 1 := by
  decide

/-! Gen.1.24 Gen.1.25 |  | Are the beasts made before man?
“Let the earth bring forth the living creature in its kind.” Cattle and creeping things come first on the sixth day; man is the last work in the list. -/
theorem manLast : works.getLast? = some (6, "man") ∧ works.idxOf (6, "beasts") < works.idxOf (6, "man") := by decide

/-! Gen.1.30 |  | What is given for food?
“To all beasts of the earth … every green herb to feed upon.” Herbs are given to man and to the beasts; flesh is not yet given. -/
theorem greenHerb (forMan forBeasts : Bool) (h : forMan = true ∧ forBeasts = true) : (forMan && forBeasts) = true := by
  rw [h.1, h.2]; rfl

/-! Gen.2.8 Gen.2.9 | eden | What trees are in the garden?
The river waters the garden, called paradise in Douay. The account singles out the tree of life and the tree of knowledge. Two distinct trees in Eden rule out a garden with only one member. -/
theorem twoTrees (inGarden : Catalog.Entry → String → Prop)
    (life : inGarden Catalog.eden "life")
    (knowledge : inGarden Catalog.eden "knowledge") :
    ¬ ∃ tree, ∀ t, inGarden Catalog.eden t → t = tree := by
  rintro ⟨t,h⟩
  exact (by decide : "life" ≠ "knowledge") ((h _ life).trans (h _ knowledge).symm)

/-! Gen.2.15 Gen.2.16 Gen.2.17 | adam eden | What is man set in paradise to do?
Adam’s task is to dress the garden and keep it. Compare permission to eat with the single exception. Deleting that tree from a list of distinct trees decreases the count by exactly one. -/
theorem saveOne (trees : Catalog.Entry → List Nat)
    (tends : Talmud.Person → Catalog.Entry → Prop)
    (assigned : tends Catalog.adam Catalog.eden)
    (forbidden : Nat)
    (present : forbidden ∈ trees Catalog.eden)
    (distinct : (trees Catalog.eden).Nodup) :
    tends Catalog.adam Catalog.eden ∧ ((trees Catalog.eden).erase forbidden).length + 1 = (trees Catalog.eden).length ∧
    forbidden ∉ (trees Catalog.eden).erase forbidden := by
  refine ⟨assigned,?_,distinct.not_mem_erase⟩
  have pos := List.length_pos_of_mem present
  rw [List.length_erase_of_mem present]
  omega

/-! Gen.2.19 Gen.2.20 | adam | Is a helper found among the beasts?
Assume that every animal or bird brought before Adam receives a name and none is a helper like him. The first task can be complete while the search for a helper remains open. -/
theorem noHelper (animals : List Nat)
    (named helper : Talmud.Person → Nat → Prop)
    (all : ∀ x ∈ animals, named Catalog.adam x)
    (none : ∀ x ∈ animals, ¬ helper Catalog.adam x) :
    (∀ x ∈ animals, named Catalog.adam x) ∧ ¬ ∃ x ∈ animals, named Catalog.adam x ∧ helper Catalog.adam x := by
  exact ⟨all,fun ⟨x,h,_,k⟩ => none x h k⟩

/-! Gen.2.21 Gen.2.22 Gen.2.23 Gen.3.20 | eve adam | Why is she called woman?
The woman is brought to Adam after the taking of the rib. His words reverse the direction of that movement when they describe her origin. Eve is named later in the narrative. -/
theorem boneOfMyBones (fromPerson presentedTo : Talmud.Person → Talmud.Person)
    (origin : fromPerson Catalog.eve = Catalog.adam)
    (brought : presentedTo Catalog.eve = Catalog.adam) :
    fromPerson Catalog.eve = presentedTo Catalog.eve ∧ Catalog.eve ≠ fromPerson Catalog.eve := by
  rw [origin,brought]
  decide

/-! Gen.2.25 Gen.3.7 Gen.3.8 | adam eve | Were they ashamed?
The man and woman are together without shame. Compare this scene with the later hiding of the couple. The two descriptions cannot be used interchangeably to describe their response to being seen. -/
theorem notAshamed (ashamed hides : Talmud.Person → Nat → Prop)
    (earlier later : Nat)
    (pair : ∀ p ∈ [Catalog.adam,Catalog.eve], ¬ ashamed p earlier)
    (openly : ¬ hides Catalog.adam earlier)
    (laterScene : hides Catalog.adam later) :
    ¬ ashamed Catalog.eve earlier ∧ earlier ≠ later ∧ ¬ (∀ t, hides Catalog.adam t) := by
  exact ⟨pair _ (by decide),fun h => openly (h.symm ▸ laterScene),fun all => openly (all _)⟩

/-! Gen.2.16 Gen.2.17 Gen.3.1 Gen.3.2 Gen.3.3 Gen.3.4 Gen.3.5 Gen.3.6 | eve eden | How does the serpent change the command?
The woman answers the question by distinguishing what may be eaten from the one tree in the midst of the garden. One permitted fruit suffices to refute the suggestion that none is permitted. -/
theorem oneNotAll (allowed : Talmud.Person → Catalog.Entry → Nat → Prop)
    (permitted forbidden : Nat)
    (yes : allowed Catalog.eve Catalog.eden permitted)
    (no : ¬ allowed Catalog.eve Catalog.eden forbidden) :
    permitted ≠ forbidden ∧ ¬ (∀ t, ¬ allowed Catalog.eve Catalog.eden t) ∧ ¬ (∀ t, allowed Catalog.eve Catalog.eden t) := by
  exact ⟨fun h => no (h ▸ yes),fun none => none _ yes,fun all => no (all _)⟩

/-! Gen.3.8 Gen.3.9 Gen.3.10 Gen.3.11 Gen.3.12 Gen.3.13 | eve adam | Who is blamed?
Adam says the woman gave him the fruit. The woman says the serpent deceived her. Both acknowledge eating. Neither explanation excludes the speaker from those who ate. -/
theorem chainOfBlame (gave : Talmud.Person → Talmud.Person → Prop)
    (ate deceived : Talmud.Person → Prop)
    (first : gave Catalog.eve Catalog.adam ∧ ate Catalog.adam)
    (second : deceived Catalog.eve ∧ ate Catalog.eve) :
    (∃ a b, a ≠ b ∧ gave a b ∧ ate a ∧ ate b) ∧ ¬ (∀ p, deceived p → ¬ ate p) := by
  exact ⟨⟨Catalog.eve,Catalog.adam,by decide,first.1,second.2,first.2⟩,fun h => h _ second.1 second.2⟩

/-! Gen.3.9 Gen.3.10 Gen.3.11 Gen.3.12 Gen.3.13 Gen.3.14 Gen.3.15 Gen.3.16 Gen.3.17 Gen.3.18 | adam eve | How many are sentenced?
The man answers first and the woman second. The sentences start with the serpent. Among the two human speakers the order is reversed. The final address concerns the labour of Adam. -/
theorem reversed (answers sentenced : List Talmud.Person)
    (before : answers = [Catalog.adam,Catalog.eve])
    (afterOrder : sentenced = [Catalog.eve,Catalog.adam]) :
    answers.reverse = sentenced ∧ answers ≠ sentenced ∧ sentenced.getLast? = answers.head? := by
  rw [before,afterOrder]
  decide

/-! Gen.3.20 Gen.3.21 Gen.3.22 Gen.3.23 Gen.3.24 | adam eve eden | Why is she called Eve?
Adam names Eve and the account then describes their clothing and departure. With the way to the tree guarded, access through that way requires passing the guard. This reading makes no claim about a different path. -/
theorem sentOut (names : Talmud.Person → Talmud.Person → Prop)
    (clothed : Talmud.Person → Prop)
    (enters passes : Talmud.Person → Catalog.Entry → Prop)
    (called : names Catalog.adam Catalog.eve)
    (given : clothed Catalog.adam ∧ clothed Catalog.eve)
    (guard : ∀ p, enters p Catalog.eden → passes p Catalog.eden) :
    names Catalog.adam Catalog.eve ∧ (∀ p ∈ [Catalog.adam,Catalog.eve], clothed p) ∧
    ∀ p, ¬ passes p Catalog.eden → ¬ enters p Catalog.eden := by
  exact ⟨called,by simpa using given,fun p no h => no (guard _ h)⟩

/-! Gen.4.1 Gen.4.2 Gen.4.3 Gen.4.4 Gen.4.5 | adam eve cain abel | Who was born first?
The births are recorded in one order and the occupations in another. The two sons of Adam and Eve can be recovered from either list without confusing which one was born first. -/
theorem firstborn (births : Talmud.Person → Talmud.Person → List Talmud.Person)
    (jobs : List (Talmud.Person × String))
    (family : births Catalog.adam Catalog.eve = [Catalog.cain,Catalog.abel])
    (roles : jobs = [(Catalog.abel,"shepherd"),(Catalog.cain,"tiller")]) :
    (births Catalog.adam Catalog.eve).head? = some Catalog.cain ∧ (jobs.map Prod.fst).reverse = births Catalog.adam Catalog.eve ∧
    jobs.head? = some (Catalog.abel,"shepherd") := by
  rw [family,roles]
  decide

/-! Gen.4.6 Gen.4.7 Gen.4.8 Gen.4.9 Gen.4.10 | cain abel | Is Cain his brother’s keeper?
Cain says he does not know where Abel is. Compare that response with the narrator’s report of the killing and the accusation about blood. A disclaimer cannot establish that the speaker had no part in the event. -/
theorem voiceOfBlood (slew disclaims : Talmud.Person → Talmud.Person → Prop)
    (deed : slew Catalog.cain Catalog.abel)
    (answer : disclaims Catalog.cain Catalog.abel) :
    ¬ ∀ a b, disclaims a b → ¬ slew a b := by
  exact fun rule => rule _ _ answer deed

/-! Gen.4.12 Gen.4.13 Gen.4.14 Gen.4.15 Gen.4.16 | cain nod eden | Why is Cain marked?
Cain fears being killed by anyone who finds him. The mark and the sevenfold response address that fear. The Hebrew place name Nod occurs in the description east of Eden where Douay calls Cain a fugitive. -/
theorem sevenfold (dwells : Talmud.Person → Catalog.Entry)
    (east : Catalog.Entry → Catalog.Entry → Prop)
    (cost : Talmud.Person → Nat → Nat)
    (place : dwells Catalog.cain = Catalog.nod)
    (direction : east Catalog.nod Catalog.eden)
    (rule : ∀ n, cost Catalog.cain n = 7*n) :
    east (dwells Catalog.cain) Catalog.eden ∧ ∀ n, 0 < n → n < cost Catalog.cain n := by
  rw [place]
  refine ⟨direction,?_⟩
  intro n pos
  rw [rule]
  omega

/-! Gen.4.1 Gen.4.17 Gen.4.18 Gen.4.19 Gen.4.20 Gen.4.21 Gen.4.22 | adam cain enoch-h2585g irad mehujael methushael lamech-h3929g adah-h5711g jabal jubal zillah tubal-cain naamah-h5279g | How many generations from Adam to Lamech’s sons?
Count Adam as generation one. The line down to Lamech has seven members. Ada’s sons Jabel and Jubal and Sella’s son Tubalcain and daughter Noema belong to the next generation. None of those children is an additional intervening father. -/
theorem cainsLine :
    let line := [Catalog.adam,Catalog.cain,Catalog.«enoch-h2585g»,Catalog.irad,Catalog.mehujael,Catalog.methushael,Catalog.«lamech-h3929g»]
    let houses := [(Catalog.«adah-h5711g»,[Catalog.jabal,Catalog.jubal]),(Catalog.zillah,[Catalog.«tubal-cain»,Catalog.«naamah-h5279g»])]
    let children := houses.flatMap Prod.snd
    line.length = 7 ∧ children.length = 4 ∧ (line ++ children).Nodup ∧
    (houses.map Prod.fst).Nodup ∧ ∀ x ∈ children, (line ++ [x]).length = 8 := by
  exact ⟨by decide,by decide,by decide,by decide,fun _ _ => rfl⟩

/-! Gen.4.23 Gen.4.24 | lamech-h3929g adah-h5711g zillah cain | How is Lamech avenged?
Lamech addresses Ada and Sella. Douay has seventy times sevenfold. Compare that multiplication with the sevenfold response for Cain without assigning the same reading to every edition. -/
theorem seventySeven (speaks : Talmud.Person → List Talmud.Person)
    (price : Talmud.Person → Nat)
    (audience : speaks Catalog.«lamech-h3929g» = [Catalog.«adah-h5711g»,Catalog.zillah])
    (first : price Catalog.cain = 7)
    (second : price Catalog.«lamech-h3929g» = 70 * price Catalog.cain) :
    (speaks Catalog.«lamech-h3929g»).Nodup ∧ price Catalog.«lamech-h3929g» = 490 ∧ price Catalog.cain < price Catalog.«lamech-h3929g» := by
  rw [audience]
  exact ⟨by decide,by omega,by omega⟩

/-! Gen.4.25 Gen.4.26 | seth adam eve enosh abel cain | Who is given in Abel’s place?
The woman names Seth in connection with Abel’s death at Cain’s hand. Enos belongs to the following generation. Substitution in the account of a birth does not change the identity of Abel. -/
theorem anotherSeed (child : Talmud.Person → Talmud.Person → Prop)
    (replaces kills : Talmud.Person → Talmud.Person → Prop)
    (line : child Catalog.seth Catalog.adam ∧ child Catalog.seth Catalog.eve ∧ child Catalog.enosh Catalog.seth)
    (memory : replaces Catalog.seth Catalog.abel ∧ kills Catalog.cain Catalog.abel) :
    (∃ p, child p Catalog.adam ∧ child p Catalog.eve ∧ child Catalog.enosh p ∧ replaces p Catalog.abel ∧ p ≠ Catalog.abel) ∧ kills Catalog.cain Catalog.abel := by
  exact ⟨⟨Catalog.seth,line.1,line.2.1,line.2.2,memory.1,by decide⟩,memory.2⟩

/-! Gen.5.1 Gen.5.2 Gen.5.3 Gen.5.4 Gen.5.5 | adam seth | How long did Adam live?
“All the time that Adam lived came to nine hundred and thirty years.” One hundred thirty years and eight hundred more. -/
theorem adamTotal (atBirth : Talmud.Person → Talmud.Person → Nat)
    (afterBirth total : Talmud.Person → Nat)
    (son : atBirth Catalog.adam Catalog.seth = 130)
    (afterSon : afterBirth Catalog.adam = 800)
    (sum : total Catalog.adam = atBirth Catalog.adam Catalog.seth + afterBirth Catalog.adam) :
    total Catalog.adam = 930 ∧ afterBirth Catalog.adam > atBirth Catalog.adam Catalog.seth := by
  omega

/-! Gen.5.3 Gen.5.4 Gen.5.5 Gen.5.6 Gen.5.7 Gen.5.8 Gen.5.9 Gen.5.10 Gen.5.11 Gen.5.12 Gen.5.13 Gen.5.14 Gen.5.15 Gen.5.16 Gen.5.17 Gen.5.18 Gen.5.19 Gen.5.20 Gen.5.21 Gen.5.22 Gen.5.23 Gen.5.24 Gen.5.25 Gen.5.26 Gen.5.27 Gen.5.28 Gen.5.29 Gen.5.30 Gen.5.31 | adam seth enosh kenan mahalalel jared enoch methuselah lamech | Do the years add up for each father?
Match the nine entries, in order from Adam to Lamech, with their personal records. Each entry’s two periods add to its reported lifetime. Noe’s age at the birth of his sons is a separate figure. -/
theorem yearsAddUp :
    let keys := [Catalog.adam,Catalog.seth,Catalog.enosh,Catalog.kenan,Catalog.mahalalel,Catalog.jared,Catalog.enoch,Catalog.methuselah,Catalog.lamech]
    keys.Nodup ∧ (keys.zip lives).map Prod.fst = keys ∧ (keys.zip lives).map Prod.snd = lives ∧
    lives.all (fun l => l.atSon + l.after = l.total) = true := by
  decide

/-! Gen.5.21 Gen.5.22 Gen.5.23 Gen.5.24 Gen.5.25 Gen.5.26 Gen.5.27 | adam seth enosh kenan mahalalel jared enoch methuselah lamech | Who lived shortest and who longest?
Compare the whole range of reported totals, then recover the individuals at the two ends. The Henoch in this list belongs to the line of Seth. -/
theorem shortestLongest :
    let people := [Catalog.adam,Catalog.seth,Catalog.enosh,Catalog.kenan,Catalog.mahalalel,Catalog.jared,Catalog.enoch,Catalog.methuselah,Catalog.lamech]
    let records := people.zip lives
    lives.all (fun l => 365 ≤ l.total && l.total ≤ 969) = true ∧
    (records.filter (fun p => p.2.total == 365)).map Prod.fst = [Catalog.enoch] ∧
    (records.filter (fun p => p.2.total == 969)).map Prod.fst = [Catalog.methuselah] := by
  decide

/-! Gen.5.3 Gen.5.4 Gen.5.5 Gen.5.6 Gen.5.7 Gen.5.8 Gen.5.9 Gen.5.10 Gen.5.11 Gen.5.12 Gen.5.13 Gen.5.14 Gen.5.15 Gen.5.16 Gen.5.17 Gen.5.18 Gen.5.19 Gen.5.20 Gen.5.21 Gen.5.22 Gen.5.23 Gen.5.24 Gen.5.25 Gen.5.26 Gen.5.27 Gen.5.28 Gen.5.29 Gen.5.30 Gen.5.31 Gen.5.32 Gen.7.6 Gen.7.11 | noah shem ham japheth adam seth enosh kenan mahalalel jared enoch methuselah lamech | When did Mathusala die?
Sum the ages at fatherhood up to Noe’s birth. On this convention the year of the flood and the last year obtained from Mathusala’s lifetime coincide. Noe’s three sons are in the next generation. No day of death is inferred. -/
theorem methuselahFlood (sons : Talmud.Person → List Talmud.Person)
    (family : sons Catalog.noah = [Catalog.shem,Catalog.ham,Catalog.japheth]) :
    let line := [Catalog.adam,Catalog.seth,Catalog.enosh,Catalog.kenan,Catalog.mahalalel,Catalog.jared,Catalog.enoch,Catalog.methuselah,Catalog.lamech,Catalog.noah]
    line.getLast? = some Catalog.noah ∧ line[7]? = some Catalog.methuselah ∧ (line ++ sons Catalog.noah).Nodup ∧
    (lives.map (·.atSon)).sum = 1056 ∧ 1056 + 600 = 1656 ∧ ((lives.take 7).map (·.atSon)).sum + 969 = 1656 := by
  rw [family]
  decide

end Bible.GenesisCreation
