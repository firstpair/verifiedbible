import Bible.DeuWaters

namespace Bible.PropheticWaters

def matched (a b : List String) (n : Nat) : Prop :=
  a.reverse.take n = b.reverse.take n ∧ a.reverse[n]? ≠ b.reverse[n]?

def enFirst : List String := ["seek","him","that","maketh","arcturus","and","orion","and","that","turneth","darkness","into","morning","and","that","changeth","day","into","night","that","calleth","the","waters","of","the","sea","and","poureth","them","out","upon","the","face","of","the","earth","the","lord","is","his","name"]
def enLast : List String := ["he","that","buildeth","his","ascension","in","heaven","and","hath","founded","his","bundle","upon","the","earth","who","calleth","the","waters","of","the","sea","and","poureth","them","out","upon","the","face","of","the","earth","the","lord","is","his","name"]
def itFirst : List String := ["cercate","lui","che","creò","arturo","ed","orione","che","cangia","le","tenebre","in","mattino","e","muta","il","giorno","in","notte","che","chiama","le","acque","del","mare","e","le","versa","sopra","la","terra","il","suo","nome","egli","è","il","signore"]
def itLast : List String := ["egli","si","è","fabbricato","nel","cielo","il","suo","soglio","e","ha","fondato","sopra","la","terra","l","aggregato","delle","cose","egli","chiama","le","acque","del","mare","e","le","spande","sulla","superficie","della","terra","il","suo","nome","egli","è","il","signore"]
def laFirst : List String := ["facientem","arcturum","et","orionem","et","convertentem","in","mane","tenebras","et","diem","in","noctem","mutantem","qui","vocat","aquas","maris","et","effundit","eas","super","faciem","terræ","dominus","nomen","est","ejus"]
def laLast : List String := ["qui","ædificat","in","cælo","ascensionem","suam","et","fasciculum","suum","super","terram","fundavit","qui","vocat","aquas","maris","et","effundit","eas","super","faciem","terræ","dominus","nomen","ejus"]
def ruFirst : List String := ["кто","сотворил","семизвездие","и","орион","и","претворяет","смертную","тень","в","ясное","утро","а","день","делает","темным","как","ночь","призывает","воды","морские","и","разливает","их","по","лицу","земли","господь","имя","ему"]
def ruLast : List String := ["он","устроил","горние","чертоги","свои","на","небесах","и","свод","свой","утвердил","на","земле","призывает","воды","морские","и","изливает","их","по","лицу","земли","господь","имя","ему"]
def heFirst : List String := ["עשה","כימה","וכסיל","והפך","לבקר","צלמות","ויום","לילה","החשיך","הקורא","למי","הים","וישפכם","על","פני","הארץ","יהוה","שמו"]
def heLast : List String := ["הבונה","בשמים","מעלותו","מעלותיו","ואגדתו","על","ארץ","יסדה","הקרא","למי","הים","וישפכם","על","פני","הארץ","יהוה","שמו"]

/-! Amo.5.8 Amo.9.6 | amos | How far back does the repeated ending of Amos extend?
Read backwards from the final word in each edition. The count stops at the first unequal pair. Punctuation, letter case and Hebrew pointing are set aside, while different consonant spellings still count as differences. -/
theorem refrain : matched enFirst enLast 21 ∧
    matched itFirst itLast 8 ∧
    matched laFirst laLast 1 ∧
    matched ruFirst ruLast 7 ∧
    matched heFirst heLast 8 := by
  unfold matched
  decide

/-! Lam.2.13 | jerusalem | Can a comparison with the sea identify a healer?
The scale of the breach supplies one comparison. Two models with exactly that scale can disagree about whether anyone heals, leaving the second question open. -/
theorem breach (sea : Nat) :
    ∃ a b : Nat × Bool, a.1 = sea ∧ b.1 = sea ∧ a.2 ≠ b.2 :=
  ⟨(sea,true),(sea,false),rfl,rfl,by simp⟩

/-! Lam.2.18 Lam.2.19 Lam.3.48 Lam.3.49 Lam.3.50 | jerusalem | Can the tears pause before the appeal is heard?
The call to keep watch through the night becomes a first-person promise to continue until the Lord looks down. A dry interval under that promise places its beginning at or after the stated limit. -/
theorem watches (tear : Nat → Prop) (heard start length : Nat)
    (untilHeard : ∀ t, t < heard → tear t) (positive : 0 < length)
    (pause : ∀ t, start ≤ t → t < start + length → ¬ tear t) : heard ≤ start := by
  apply Nat.le_of_not_gt
  exact fun h => pause start (by omega) (by omega) (untilHeard start h)

/-! Lam.3.54 Lam.3.55 Lam.3.56 Lam.3.57 | jerusalem | Was the speaker beyond hearing when the waters rose?
Test the fear of being cut off against the rest of the account. A call from the pit that is heard supplies a counterexample to the claim that every call from there fails. -/
theorem pit (Call : Type) (below heard : Call → Prop) (cry : Call)
    (place : below cry) (answer : heard cry) : ¬ (∀ c, below c → ¬ heard c) :=
  fun h => h cry place answer

/-! Lam.5.4 | jerusalem | What happens to the cost when both water and wood have a price?
The lament supplies no rates. With positive prices for both goods, buying one of each leaves strictly less than the original budget even after the cost of water alone is restored. -/
theorem price (budget water wood : Nat) (w : 0 < water) (f : 0 < wood)
    (enough : water + wood ≤ budget) :
    budget - (water + wood) + water < budget ∧ budget - (water + wood) < budget - wood := by omega

/-! Bar.1.3 Bar.1.4 Bar.1.5 | jehoiachin baruch babylon sedi-river | Who is included in the response to Baruch’s reading at Sedi?
The account names Jechonias and also the residents of Babylonia by the river. Apply the response only to those who heard the reading. This includes the named listener and every member of the riverside assembly, with no conclusion about other residents. -/
theorem assembly (byRiver : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (hears : Talmud.Person → Talmud.Person → Prop)
    (wept fasted prayed : Talmud.Person → Prop)
    (king : hears Catalog.jehoiachin Catalog.baruch)
    (audience : ∀ p, byRiver p Catalog.babylon Catalog.«sedi-river» → hears p Catalog.baruch)
    (response : ∀ p, hears p Catalog.baruch → wept p ∧ fasted p ∧ prayed p) :
    (wept Catalog.jehoiachin ∧ fasted Catalog.jehoiachin ∧ prayed Catalog.jehoiachin) ∧
    ∀ p, byRiver p Catalog.babylon Catalog.«sedi-river» → wept p ∧ fasted p ∧ prayed p := by
  exact ⟨response _ king,fun p h => response p (audience _ h)⟩

/-! Bar.3.12 Bar.3.13 | israel | Which direction does the condition about peace run?
Walking in the way of God would have brought enduring peace. Its contrapositive licenses an inference from a lack of peace. Failure to walk alone leaves the outcome open. -/
theorem peace (walk rest : Prop) (promise : walk → rest) :
    (¬ rest → ¬ walk) ∧ ¬ (∀ a b : Prop, (a → b) → ¬ a → ¬ b) :=
  ⟨fun h w => h (promise w), fun h => h False True (fun _ => trivial) id trivial⟩

/-! Bar.3.29 Bar.3.30 Bar.3.31 Bar.3.32 Bar.3.37 Deu.30.12 Deu.30.13 | israel moses | Does receiving wisdom require a journey across the sea?
Baruch asks about ascent and crossing, then describes knowledge given to Jacob. In the case of a gift received and understood at home, the same argument used for the commandment in Deuteronomy rules out a required journey. -/
theorem gift (received understood sea sky : Prop) (given : received)
    (learned : received → understood) (home : ¬ sea ∧ ¬ sky) :
    ¬ (received ∧ understood → sea ∨ sky) :=
  Bible.DeuWaters.crossing received understood sea sky ⟨given,learned given⟩ home

/-! Hos.1.9 Hos.1.10 Hos.2.24 | hosea israel | Can the two addresses to the people be simultaneous?
Keep the addressee fixed. The denial and the later declaration of belonging force different occasions, even without assigning dates. -/
theorem address (belongs : Nat → Prop) (a b : Nat) (first : ¬ belongs a)
    (again : belongs b) : a ≠ b := fun h => first (h.symm ▸ again)

/-! Hos.5.10 Hos.10.7 | hosea samaria | What changes between the pouring water and the floating foam?
The first image concerns the princes of Judah and the second the king of Samaria. Classifying both under water loses the distinction between the two actions. -/
theorem images : ∃ a b : String × String, a = ("water","pour") ∧ b = ("water","pass") ∧
    a.1 = b.1 ∧ a.2 ≠ b.2 := ⟨_,_,rfl,rfl,rfl,by simp⟩

/-! Hos.11.10 Hos.11.11 | hosea egypt | Does the return require both routes for each traveler?
The bird and the dove introduce different origins. If both routes lead home, either origin suffices for inclusion among the returning children. -/
theorem returnHome (P : Type) (egypt assyria home : P → Prop)
    (bird : ∀ p, egypt p → home p) (dove : ∀ p, assyria p → home p) :
    (∀ p, egypt p ∨ assyria p → home p) ↔ (∀ p, ¬ home p → ¬ egypt p ∧ ¬ assyria p) :=
  ⟨fun h p out => ⟨fun e => out (h p (.inl e)),fun a => out (h p (.inr a))⟩,
   fun _ p route => route.elim (bird p) (dove p)⟩

/-! Hos.13.15 Jol.1.19 Jol.1.20 Jol.3.18 | hosea joel-h3100t | Can a dry channel belong to a later landscape full of water?
Joel describes dry streams and later a landscape where all the channels run. Hosea also describes the failure of a spring. For any one channel included in both states, flow has changed. -/
theorem channels (Channel : Type) (before after : Channel → Nat) (c : Channel)
    (dry : before c = 0) (full : ∀ x, after x > 0) : before ≠ after := by
  intro same
  have h := full c
  rw [← same,dry] at h
  omega

/-! Jol.3.4 | joel-h3100t tyre sidon | What does the warning to the coast entail?
A return of recompense is conditional on retaliation. If the promised return is absent, the premise cannot hold. The conditional by itself leaves retaliation undecided. -/
theorem coast (retaliate repay : Prop) (warning : retaliate → repay) :
    (¬ repay → ¬ retaliate) ∧ ¬ (∀ x y : Prop, (x → y) → x) :=
  ⟨fun h r => h (warning r),fun h => h False False id⟩

/-! Amo.4.7 Amo.4.8 | amos | Can a town with rain fail to satisfy its visitors?
Model the journey from dry towns to one watered town. When the visitors need more than its surplus, each extra visitor with a positive demand increases the shortage. -/
theorem rain (need supply : Nat) (deficit : supply < 2 * need) :
    3 * need - supply = (2 * need - supply) + need ∧ 2 * need - supply > 0 := by omega

/-! Amo.5.23 Amo.5.24 | amos | Does the presence of music establish that worship is accepted?
Amos turns away the music and calls for justice like a torrent. The rejected performance defeats any rule that infers acceptance from singing alone. -/
theorem song (music accepted : Prop) (sung : music) (refused : ¬ accepted) :
    ¬ (music → accepted) := fun h => refused (h sung)

/-! Amo.7.4 Amo.7.5 Amo.7.6 | amos israel | Is every event seen in a vision carried out?
The vision of fire reaches the deep. After the plea for Jacob the threatened event is withdrawn. That single case is enough to separate seeing from fulfillment. -/
theorem fire (Event : Type) (seen carried : Event → Prop) (burn : Event)
    (vision : seen burn) (withdrawn : ¬ carried burn) : ¬ (∀ e, seen e → carried e) :=
  fun h => withdrawn (h burn vision)

/-! Amo.9.3 | amos carmel-mount | Does choosing between summit and seabed leave a hiding place?
An exhaustive choice between these two refuges fails if each branch leads to discovery. Conversely the joint rule entails each of the two warnings separately. -/
theorem refuges (top deep found : Prop) :
    ((top → found) ∧ (deep → found)) ↔ (top ∨ deep → found) :=
  ⟨fun h p => p.elim h.1 h.2,fun h => ⟨fun t => h (.inl t),fun d => h (.inr d)⟩⟩

/-! Mic.1.4 | micah-h4318k | Does the water on a slope have the same role as the valley?
Keep the two objects and their comparisons in reading order. Pairing by position puts the valley with running water and the mountain with melting wax. Reversing the comparisons changes both pairs. -/
theorem slope :
    let objects := ["mountains","valleys"]
    let images := ["wax","waters"]
    objects.zip images = [("mountains","wax"),("valleys","waters")] ∧
    ∀ x ∈ objects.zip images, x ∉ objects.zip images.reverse := by decide

/-! Mic.7.18 Mic.7.19 | micah-h4318k israel | What would a single retained fault mean for the promise about the sea?
Read the promise to cast all sins into the depths with its full scope. One sin left outside contradicts that reading, regardless of how many others are covered. -/
theorem pardon (Fault : Type) (ours submerged : Fault → Prop)
    (all : ∀ x, ours x → submerged x) : ¬ ∃ x, ours x ∧ ¬ submerged x := by
  rintro ⟨x,h,out⟩
  exact out (all x h)

/-! Nam.1.4 | nahum-h5151 carmel-mount lebanon | Does the drying of the sea alone establish the fate of every river?
The line adds a universal claim about rivers. Even a single flowing river defeats that stronger conjunction, whatever happens to the sea. -/
theorem rivers (River : Type) (dry : River → Prop) (sea : Prop) :
    (sea ∧ ∀ r, dry r) → ¬ ∃ r, ¬ dry r := by
  rintro ⟨_,all⟩ ⟨r,h⟩
  exact h (all r)

/-! Nam.2.6 Nam.2.8 | nahum-h5151 nineveh | Can the repeated call to stand be counted as a return?
After the river gates open, the people flee the city compared to a pool. The two calls are compatible with no one returning, so counting calls as responses gives a wrong total. -/
theorem calls (people : List Nat) (back : Nat → Bool)
    (noneBack : ∀ p ∈ people, back p = false) :
    (people.filter back).length < ["stand","stand"].length := by
  have empty : people.filter back = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p h
    obtain ⟨hp,hb⟩ := List.mem_filter.mp h
    simp [noneBack p hp] at hb
  rw [empty]
  decide

/-! Nam.3.14 Nam.3.15 | nahum-h5151 nineveh | Can the instructions to draw water guarantee survival?
Grant the strongest case for the preparations by assuming the stores are filled and the walls repaired. The ensuing prediction of destruction rules out a guarantee even in that case. -/
theorem provision (water repairs safe : Prop) (danger : ¬ safe) :
    (water ∧ repairs → safe) ↔ ¬ (water ∧ repairs) :=
  ⟨fun h p => danger (h p),fun h p => (h p).elim⟩

/-! Hab.2.14 | habakkuk | What does the comparison to water covering the sea convey?
Read the comparison as complete coverage. When every place has a corresponding covered point and coverage transfers along the correspondence, no region is excluded. -/
theorem cover (Land Sea : Type) (point : Land → Sea) (water : Sea → Prop)
    (known : Land → Prop) (full : ∀ s, water s)
    (like : ∀ l, water (point l) → known l) : ∀ l, known l :=
  fun l => like l (full (point l))

/-! Hab.3.8 Hab.3.9 Hab.3.10 Hab.3.13 Hab.3.14 Hab.3.15 | habakkuk | Does crossing the sea answer the question about anger at the rivers?
The poem asks about anger and explicitly names salvation as a purpose. Retaining the passage through water and the purpose leaves two possible answers to the earlier question. -/
theorem purpose (cross save : Prop) (through : cross) (aim : save) :
    ∃ anger : Bool → Prop, (cross ∧ save ∧ anger true) ∧ (cross ∧ save ∧ ¬ anger false) :=
  ⟨fun b => b = true,⟨through,aim,rfl⟩,⟨through,aim,by decide⟩⟩

/-! Zep.2.5 Zep.2.6 Zep.2.7 | zephaniah-h6846h judah | Can an empty coast later shelter the remnant?
The warning removes inhabitants and the promise gives the shore to returning families. If a family rests there later, the two descriptions cannot belong to the same moment. -/
theorem shore (occupied : Nat → Prop) (empty evening : Nat)
    (vacant : ¬ occupied empty) (rest : occupied evening) : empty ≠ evening :=
  address occupied empty evening vacant rest

/-! Zep.2.11 Zep.3.9 Zep.3.10 | zephaniah-h6846h | Does a shared act of worship require a single place?
The islands worship from their places and an offering comes from beyond the rivers. The model allows worshipers with distinct origins to share the same recipient. -/
theorem islands (Place : Type) (a b : Place) (apart : a ≠ b) :
    ∃ origin : Bool → Place, ∃ recipient : Bool → Nat,
      origin true ≠ origin false ∧ recipient true = recipient false :=
  ⟨fun p => if p then a else b,fun _ => 1,apart,rfl⟩

/-! Hag.2.7 Hag.2.8 | haggai | What does the line about nations add to the list of things moved?
The four terms of the first line include sea and dry land. Appending any list of nations retains all four terms and adds exactly as many entries as the new list contains. -/
theorem shaking (nations : List String) :
    let world := ["heaven","earth","sea","dry land"]
    (world ++ nations).drop 4 = nations ∧ (world ++ nations).length = 4 + nations.length := by
  simp
  omega

/-! Zec.9.3 Zec.9.4 | zechariah-h2148v tyre | Does either wealth or a fortress guarantee Tyre’s safety?
The text grants both silver and defenses before describing the loss of power at sea. The same city is a counterexample to each proposed guarantee. -/
theorem fortress (wealth walls safe : Prop) (silver : wealth) (fort : walls) (loss : ¬ safe) :
    ¬ (wealth → safe) ∧ ¬ (walls → safe) :=
  ⟨fun h => loss (h silver),fun h => loss (h fort)⟩

/-! Zec.9.11 Zec.9.12 | zechariah-h2148v | What is determined by the promise of double to the prisoners?
The waterless pit gives way to a promise of double restoration. No amount is supplied. If two proposed base amounts yield the promised total, they must agree. -/
theorem doubleGift (first second total : Nat) (a : 2 * first = total) (b : second + second = total) :
    first = second ∧ total % 2 = 0 := by omega

/-! Zec.13.1 | zechariah-h2148v david jerusalem | Must a person belong to both groups named at the fountain?
Separate access for David’s household and Jerusalem’s inhabitants is equivalent to access for their union. The argument also includes people who belong to both. -/
theorem fountain (house city access : Prop) :
    ((house → access) ∧ (city → access)) ↔ (house ∨ city → access) :=
  refuges house city access

/-! Zec.14.8 | zechariah-h2148v jerusalem | How can the two halves of the living waters be checked?
Apply the claim independently in summer and winter. For whole units, an equal division using all the water is equivalent to each share doubling to the seasonal total. No equality between seasons is assumed. -/
theorem halves (east west total : Nat) :
    (east + west = total ∧ east = west) ↔ (2 * east = total ∧ 2 * west = total) := by omega

end Bible.PropheticWaters
