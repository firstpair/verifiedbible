import Bible.Catalog

namespace Bible.SamuelWaters

/-! 1Sa.5.6 1Sa.6.9 1Sa.11.3 1Sa.11.7 1Sa.27.1 2Sa.21.5 1Ki.1.3 2Ki.10.32 1Ch.21.12 | israel | Does the word “coasts” locate a scene at the sea?
In these territorial descriptions a district can be included without touching the sea. Even a claim about every district need not concern only shorelines. An inland district suffices to defeat that restriction. -/
theorem territory (District : Type) (included coastal : District → Prop)
    (inland : ∃ d, included d ∧ ¬ coastal d) : ¬ ∀ d, included d → coastal d := by
  obtain ⟨d,h,n⟩ := inland
  exact fun all => n (all d h)

/-! 1Sa.11.3 1Sa.11.7 1Sa.11.9 | saul samuel | Does a promise of relief tomorrow fall within the requested seven days?
Count from the request at Jabes. The promise fits the interval exactly when the message comes no later than the sixth elapsed day. The conditional calculation leaves the travel time unspecified. -/
theorem tomorrow (elapsed : Nat) : elapsed + 1 ≤ 7 ↔ elapsed ≤ 6 := by omega

/-! 1Sa.27.1 1Sa.27.4 | david saul | Which part of David’s expectation does the report confirm?
Saul stops searching after hearing of David’s departure. A cessation of pursuit at that time leaves open what would have happened had David remained. -/
theorem search (fled stopped : Prop) (left : fled) (report : stopped) :
    (fled ∧ stopped) ∧ ¬ (∀ danger : Prop, fled ∧ stopped → danger) :=
  ⟨⟨left,report⟩,fun h => h False ⟨left,report⟩⟩

/-! 1Sa.7.6 | samuel mizpah | Does fasting at Mizpah exclude pouring water?
The assembly pours water out before the Lord while observing a fast. Treating every use of water as drinking would make this combination impossible under a fast excluding drink. -/
theorem poured (pour drink : Prop) (act : pour) (abstain : ¬ drink) :
    ¬ (pour → drink) := fun rule => abstain (rule act)

/-! 1Sa.9.11 1Sa.9.12 1Sa.19.22 | saul samuel david secu | What extra information does the answer at the cistern give?
The women drawing water confirm the presence of the seer. At the cistern the question includes David as well. Knowing both are present entails Samuel’s presence, while an answer about Samuel alone cannot in general locate David. -/
theorem questions : (∀ a b : Prop, a ∧ b → a) ∧ ¬ (∀ a b : Prop, a → a ∧ b) :=
  ⟨fun _ _ h => h.1,fun h => (h True False trivial).2⟩

/-! 1Sa.13.5 2Sa.17.11 1Ki.4.29 | philistia israel solomon | Can the comparison with sand give a total?
The image accompanies a multitude, a proposed gathering and Solomon’s breadth of understanding. In the first occurrence even two explicit counts leave a third quantity unspecified. Different sizes of the third group yield different sums. -/
theorem sand (a b : Nat) :
    30000 + 6000 + a = 30000 + 6000 + b ↔ a = b := by omega

/-! 1Sa.17.40 | david | What does the count at the brook establish about the place itself?
Five objects are selected from a brook. Under a partition into selected and remaining objects the initial count is at least five. It is exactly five only if none remain. -/
theorem brook (all left : Nat) (partition : all = 5 + left) :
    5 ≤ all ∧ (all = 5 ↔ left = 0) := by omega

/-! 1Sa.25.11 1Sa.30.11 1Sa.30.12 | nabal david egypt | Which two provisions are shared by the refusal and the gift?
Nabal lists bread, water and meat in refusing the request. David’s company gives an Egyptian bread, water and fruit. Compare only the items, keeping the difference between refusal and provision visible. -/
theorem provisions :
    ["bread","water","meat"].filter (fun x => ["bread","water","figs","raisins"].contains x) =
    ["bread","water"] := by decide

/-! 1Sa.26.12 1Sa.26.16 | david saul | Why can David appeal to the missing cup?
A guarantee that every object at the king’s head remained there would include the cup. Its absence refutes the guarantee even though nobody witnessed its removal. -/
theorem cup (Item : Type) (before after : Item → Prop) (vessel : Item)
    (present : before vessel) (gone : ¬ after vessel) : ¬ ∀ x, before x → after x :=
  fun rule => gone (rule vessel present)

/-! 1Sa.29.1 1Sa.30.30 | israel jezreel philistia aphek hormah bor-ashan athach | Is the recipient called Lake Asan one of the two camps named earlier?
The two camp sites are Aphec and Jezrahel. The distribution line names Arama, lake Asan and Athach. The comparison uses the named sites without assuming their modern locations. -/
theorem camps (camp : Talmud.Person → Catalog.Entry)
    (enemy : Catalog.Entry → Catalog.Entry)
    (places : List Catalog.Entry)
    (fountain : camp Catalog.israel = Catalog.jezreel)
    (army : enemy Catalog.philistia = Catalog.aphek)
    (line : places = [Catalog.hormah,Catalog.«bor-ashan»,Catalog.athach]) :
    Catalog.«bor-ashan» ∉ [enemy Catalog.philistia,camp Catalog.israel] ∧ Catalog.«bor-ashan» ∈ places := by
  rw [army,fountain,line]
  decide

/-! 2Sa.2.13 | joab abner gibeon | Can the two parties meet at one pool yet occupy opposite sides?
Represent a position by its pool and bank. Agreement on the first coordinate and disagreement on the second entail distinct positions at a shared landmark. -/
theorem banks (P : Type) (pool : P) (a b : Bool) (opposite : a ≠ b) :
    (pool,a).1 = (pool,b).1 ∧ (pool,a) ≠ (pool,b) :=
  ⟨rfl,fun h => opposite (congrArg Prod.snd h)⟩

/-! 2Sa.3.26 | abner joab david sirah | Can the recall from Sirah be attributed to David’s knowledge?
Joab sends messengers after leaving David. The explicit statement that David knew nothing of it rules out a general inference from the messenger’s action to the king’s awareness. -/
theorem summons (sent knew : Prop) (act : sent) (unaware : ¬ knew) :
    ¬ (sent → knew) := fun h => unaware (h act)

/-! 2Sa.4.12 | ish-bosheth abner hebron | Does identifying Hebron specify which place within the city is meant?
The account distinguishes the pool from Abner’s tomb. Projecting both local descriptions to the city loses information required to distinguish them. -/
theorem hebron :
    let a := ("Hebron","pool")
    let b := ("Hebron","tomb")
    a.1 = b.1 ∧ a ≠ b := by decide

/-! 2Sa.5.20 1Ch.14.11 | david baal-perazim | Does the difference in spelling change the explanation of the name?
The two narratives explain the name by a division like that of waters. Mapping each printed form to the same directory entry preserves the explanation while keeping both forms available. -/
theorem naming (normalize : String → String)
    (samuel : normalize "Baal Pharisim" = "baal-perazim")
    (chronicles : normalize "Baalpharasim" = "baal-perazim") :
    normalize "Baal Pharisim" = normalize "Baalpharasim" ∧ "Baal Pharisim" ≠ "Baalpharasim" :=
  ⟨samuel.trans chronicles.symm,by decide⟩

/-! 2Sa.12.26 2Sa.12.27 2Sa.12.28 2Sa.12.29 | joab david rabbah | Why distinguish the report about the city of waters from the credit for taking it?
Joab’s message to David about Rabbath distinguishes the siege from its completion. If finishing the capture alone would give Joab the credit and he wants to avoid that result, he must leave the last step to someone else. -/
theorem credit (report : Talmud.Person → Talmud.Person → Catalog.Entry)
    (city : report Catalog.joab Catalog.david = Catalog.rabbah)
    (complete credited : Talmud.Person → Catalog.Entry → Prop)
    (reason : complete Catalog.joab Catalog.rabbah → credited Catalog.joab Catalog.rabbah) :
    ¬ credited Catalog.joab (report Catalog.joab Catalog.david) → ¬ complete Catalog.joab Catalog.rabbah := by
  rw [city]
  exact fun avoid finish => avoid (reason finish)

/-! 2Sa.14.14 | david absalom | Can the image of water lost in the ground rule out recalling an exile?
The woman distinguishes mortality from banishment. In a model where the dead cannot return but a living exile can, the exile cannot belong to the first class. -/
theorem recallExile (Person : Type) (dead canReturn : Person → Prop)
    (water : ∀ p, dead p → ¬ canReturn p) (exile : Person) (possible : canReturn exile) :
    ¬ dead exile := fun h => water exile h possible

/-! 2Sa.17.11 2Sa.17.13 | absalom israel | Does the river image assert that the event occurred?
The speaker places the river in a conditional proposal. When the condition fails, the conditional is compatible with either outcome. -/
theorem proposal (condition result : Prop) (absent : ¬ condition) :
    (condition → result) ∧ (condition → ¬ result) :=
  ⟨fun h => (absent h).elim,fun h => (absent h).elim⟩

/-! 2Sa.17.17 2Sa.17.18 2Sa.17.19 2Sa.17.20 2Sa.17.21 2Sa.17.22 | en-rogel bahurim jonathan-h3083i ahimaaz david | What fixes the order of the spring, the well and the crossing?
The message begins at En-rogel. The narrative then places the messengers at the well in Bahurim, records delivery and describes the crossing by morning. Strict order requires at least three transitions between the first and last moments. -/
theorem message (spring well delivery crossing : Nat) (a : spring < well)
    (b : well < delivery) (c : delivery < crossing) :
    spring + 3 ≤ crossing ∧ well < crossing := by omega

/-! 2Sa.21.5 2Sa.21.7 | david saul mephibosheth | Is the proposed exclusion of every descendant carried out?
The oath protects Mephibosheth. One surviving member of the family is enough to refute a claim that none were spared. -/
theorem spared (P : Type) (family survives : P → Prop) (m : P)
    (kin : family m) (oath : survives m) : ¬ ∀ p, family p → ¬ survives p :=
  fun h => h m kin oath

/-! 2Sa.22.16 2Sa.22.17 | david | What changes between the exposed sea and the rescue?
The first image reveals what lies beneath the water. The second reports someone drawn out of it. Drawing a person out changes that person’s relation to the water even without a change in the identity of the sea. -/
theorem rescue (Time : Type) (inWater : Time → Prop) (before after : Time)
    (submerged : inWater before) (drawn : ¬ inWater after) : before ≠ after :=
  fun eq => drawn (eq ▸ submerged)

/-! 2Sa.23.15 2Sa.23.16 2Sa.23.17 1Ch.11.17 1Ch.11.18 1Ch.11.19 | david bethlehem | Why does the wish for water fail to predict whether David drinks?
Both accounts distinguish wanting the water, receiving it and declining to drink because of the danger to the men. This instance defeats even the stronger rule that adds actual delivery to the wish. -/
theorem refusal (wanted received drank : Prop) (wish : wanted) (gift : received)
    (declined : ¬ drank) : ¬ (wanted ∧ received → drank) :=
  fun h => declined (h ⟨wish,gift⟩)

/-! 2Sa.23.30 1Ch.11.32 | hiddai gaash | What agrees in the two descriptions from the torrent of Gaash?
The directory groups Heddai and Hurai under Hiddai. Comparing the two printed descriptions alone establishes a shared torrent and different personal spellings. The decision about identity remains editorial. -/
theorem torrent :
    let samuel := ("Heddai","Gaas")
    let chronicles := ("Hurai","Gaas")
    samuel.1 ≠ chronicles.1 ∧ samuel.2 = chronicles.2 := by decide

end Bible.SamuelWaters
