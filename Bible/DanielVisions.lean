import Bible.Catalog

namespace Bible.DanielVisions

inductive Beast where
  | lion | bear | leopard | fourth
  deriving DecidableEq

def fromSea : List Beast := [.lion,.bear,.leopard,.fourth]

/-! Dan.7.1 Dan.7.2 Dan.7.3 Dan.7.4 Dan.7.5 Dan.7.6 Dan.7.7 Dan.7.8 Dan.7.15 Dan.7.16 Dan.7.17 Dan.7.18 Dan.7.19 Dan.7.23 Dan.8.1 Dan.8.2 | belshazzar babylon daniel susa | Does the interpretation count the horns as additional beasts from the sea?
The four winds stir the sea. Count each beast once in order of appearance. The fourth has horns, but the interpretation gives the beasts and horns different roles. Daniel dates the sea vision to the first year of Baltasar, king of Babylon. The index uses Babylon for his realm and Susa for the setting of the next vision. Counting by regnal year distinguishes it from the later vision in that reign. -/
theorem sea (year : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (throne : Talmud.Person → Catalog.Entry)
    (king : throne Catalog.belshazzar = Catalog.babylon)
    (seaVision : year Catalog.daniel Catalog.belshazzar Catalog.babylon = 1)
    (nextVision : year Catalog.daniel Catalog.belshazzar Catalog.susa = 3) :
    let seen := year Catalog.daniel Catalog.belshazzar
    fromSea.Nodup ∧ fromSea.length = 4 ∧ fromSea[1]? = some .bear ∧ fromSea[3]? = some .fourth ∧
    seen Catalog.susa - seen (throne Catalog.belshazzar) = 2 := by
  rw [king]
  exact ⟨by decide,by decide,by decide,by decide,by omega⟩

/-! Dan.7.7 Dan.7.8 Dan.7.19 Dan.7.20 Dan.7.21 Dan.7.22 Dan.7.23 Dan.7.24 | daniel | How many of the original ten horns remain when the newcomer displaces three?
Count the surviving original horns separately from the newcomer. The resulting eight include the new horn. This arithmetic makes no identification of historical rulers. -/
theorem horns (original remain : Nat) (ten : original = 10) (removed : remain + 3 = original) :
    remain = 7 ∧ remain + 1 = 8 := by
  omega

/-! Dan.7.9 Dan.7.10 Dan.7.11 Dan.7.12 Dan.7.13 Dan.7.14 Dan.7.18 Dan.7.21 Dan.7.22 Dan.7.25 Dan.7.26 Dan.7.27 Dan.7.28 | daniel | Does loss of dominion entail an immediate end to life?
The vision distinguishes the ending of power from the extension of life. If life continues beyond the end of rule, there is a time at which the creature lives without ruling. The final grant of dominion has a different duration. -/
theorem power (reported : Talmud.Person → Beast → Nat × Nat)
    (one : Beast)
    (longer : (reported Catalog.daniel one).1 < (reported Catalog.daniel one).2) :
    ∃ t, (reported Catalog.daniel one).1 ≤ t ∧ t < (reported Catalog.daniel one).2 := by
  exact ⟨_,Nat.le_refl _,longer⟩

/-! Dan.8.1 Dan.8.2 Dan.8.3 Dan.8.4 Dan.8.15 Dan.8.16 Dan.8.17 Dan.8.18 Dan.8.19 Dan.10.1 Dan.10.2 Dan.10.3 Dan.10.4 Dan.10.5 Dan.10.6 Dan.12.5 Dan.12.6 Dan.12.7 | susa elam daniel belshazzar ulai gabriel cyrus persia tigris | Are the two named settings enough to identify every river in the visions?
The dream under Baltasar locates Susa in Elam and names Ulai where the voice calls Gabriel. Under Cyrus of Persia, Daniel stands by the Tigris. Each vision belongs to a third regnal year. Neither a year number nor the mention of banks fixes the name of the river in the final scene. -/
theorem banks (site : Talmud.Person → Talmud.Person → Nat → Catalog.Entry)
    (lies : Catalog.Entry → Catalog.Entry → Prop)
    (king : Talmud.Person → Catalog.Entry → Prop)
    (hears : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (castle : lies Catalog.susa Catalog.elam)
    (old : site Catalog.daniel Catalog.belshazzar 3 = Catalog.ulai)
    (called : hears Catalog.daniel Catalog.ulai Catalog.gabriel)
    (later : king Catalog.cyrus Catalog.persia)
    (nowAt : site Catalog.daniel Catalog.cyrus 3 = Catalog.tigris) :
    lies Catalog.susa Catalog.elam ∧ hears Catalog.daniel (site Catalog.daniel Catalog.belshazzar 3) Catalog.gabriel ∧ king Catalog.cyrus Catalog.persia ∧
    site Catalog.daniel Catalog.belshazzar 3 ≠ site Catalog.daniel Catalog.cyrus 3 ∧
    ¬ ∃ river, ∀ k, site Catalog.daniel k 3 = river := by
  refine ⟨castle,old.symm ▸ called,later,by rw [old,nowAt]; decide,?_⟩
  rintro ⟨r,h⟩
  have eq := (h Catalog.belshazzar).trans (h Catalog.cyrus).symm
  rw [old,nowAt] at eq
  exact (by decide : Catalog.ulai ≠ Catalog.tigris) eq

/-! Dan.8.3 Dan.8.4 Dan.8.5 Dan.8.6 Dan.8.7 Dan.8.8 Dan.8.20 Dan.8.21 Dan.8.22 | media persia greece | What is the net change when four horns replace a single horn?
The two horns of the ram signify the Medes and Persians. The goat is associated with Greece. Replacing the great horn by four adds three, without counting the ram’s horns as further successors. -/
theorem succession (ram : List Catalog.Entry)
    (goat : Catalog.Entry)
    (interpretation : ram = [Catalog.media,Catalog.persia])
    (one : goat = Catalog.greece)
    (others : Nat) :
    ram.length = 2 ∧ goat ∉ ram ∧ (others + 4) - (others + 1) = 3 ∧ others + 4 ≠ others + 1 := by
  rw [interpretation,one]
  exact ⟨by decide,by decide,by omega,by omega⟩

/-! Dan.8.9 Dan.8.10 Dan.8.11 Dan.8.12 Dan.8.13 Dan.8.14 Dan.8.23 Dan.8.24 Dan.8.25 Dan.8.26 | daniel | What endpoint follows from the Douay count of 2,300 days?
The answer concerns a span to the cleansing of the sanctuary. Use elapsed days and an unspecified starting point. An inclusive count would require another convention. No modern date is supplied. -/
theorem interval (start finish : Nat) : finish - start = 2300 ↔ finish = start + 2300 := by
  omega

/-! Dan.8.15 Dan.8.16 Dan.8.17 Dan.8.18 Dan.8.19 Dan.8.26 Dan.8.27 | gabriel ulai daniel | Does receiving an explanation mean every difficulty is resolved?
Gabriel is charged with explaining the vision. Daniel still reports perplexity afterward. Receiving an interpretation and understanding everything are therefore separate claims. -/
theorem understand (charged puzzled : Talmud.Person → Talmud.Person → Prop)
    (place : Talmud.Person → Catalog.Entry)
    (call : place Catalog.gabriel = Catalog.ulai)
    (message : charged Catalog.gabriel Catalog.daniel)
    (later : puzzled Catalog.daniel Catalog.gabriel) :
    place Catalog.gabriel = Catalog.ulai ∧ ¬ (∀ x y, charged x y → ¬ puzzled y x) := by
  exact ⟨call,fun infer => infer _ _ message later⟩

/-! Dan.9.1 Dan.9.2 Dan.9.3 Dan.9.4 Dan.9.21 Dan.9.22 Dan.9.23 Dan.9.24 Dan.9.25 Dan.9.26 Dan.9.27 | daniel jeremiah jerusalem gabriel | Why must seventy years and seventy weeks retain their units?
Daniel begins from Jeremiah’s seventy years. The response counts seventy weeks. Treat a week as seven units without deciding how those units relate to years. Seven weeks plus sixty-two leave one week, and the full count has 490 units. -/
theorem years (yearsIn : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (weeks : Talmud.Person → Catalog.Entry → Nat)
    (remaining : Nat)
    (books : yearsIn Catalog.daniel Catalog.jeremiah Catalog.jerusalem = 70)
    (answer : weeks Catalog.gabriel Catalog.jerusalem = 70) :
    (yearsIn Catalog.daniel Catalog.jeremiah Catalog.jerusalem = weeks Catalog.gabriel Catalog.jerusalem) ∧
    (7 + 62 + remaining = weeks Catalog.gabriel Catalog.jerusalem ↔
    remaining = 1 ∧ (7 + 62 + remaining) * 7 = 490) := by
  omega

/-! Dan.9.4 Dan.9.5 Dan.9.6 Dan.9.7 Dan.9.8 Dan.9.9 Dan.9.10 Dan.9.11 Dan.9.12 Dan.9.13 Dan.9.14 Dan.9.15 Dan.9.16 Dan.9.17 Dan.9.18 Dan.9.19 | israel moses judah jerusalem egypt daniel | Does Daniel offer righteousness as the basis for his petition?
The confession includes men of Juda and Jerusalem and all Israel. Daniel recalls the law of Moses and the departure from Egypt. Once their own merit has been disclaimed, the alternatives in the petition leave mercy as its only stated ground. -/
theorem grounds (failed : Talmud.Person → Talmud.Person → Prop)
    (freed lives : Talmud.Person → Catalog.Entry → Prop)
    (mercy merit : Talmud.Person → Catalog.Entry → Prop)
    (law : failed Catalog.israel Catalog.moses)
    (city : lives Catalog.judah Catalog.jerusalem)
    (exodus : freed Catalog.israel Catalog.egypt)
    (disclaimed : ¬ merit Catalog.daniel Catalog.jerusalem) :
    failed Catalog.israel Catalog.moses ∧ lives Catalog.judah Catalog.jerusalem ∧ freed Catalog.israel Catalog.egypt ∧
    ((merit Catalog.daniel Catalog.jerusalem ∨ mercy Catalog.daniel Catalog.jerusalem) ↔ mercy Catalog.daniel Catalog.jerusalem) := by
  exact ⟨law,city,exodus,fun reasons => reasons.resolve_left disclaimed,Or.inr⟩

/-! Dan.9.20 Dan.9.21 Dan.9.22 Dan.9.23 Dan.10.10 Dan.10.11 Dan.10.12 Dan.10.13 Dan.10.14 Dan.10.20 Dan.10.21 | gabriel daniel israel michael persia greece | Is the time a request was heard necessarily the time a message arrived?
The messenger distinguishes being heard on the first day from a delay of twenty-one days. Given a positive delay the two events cannot be assigned the same time. The earlier account likewise distinguishes the prayer and the arrival of Gabriel. Record Gabriel’s earlier appearance during the prayer for Israel separately from Michael’s help in the account of Persia and Greece. -/
theorem message (during : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (helps : Talmud.Person → Catalog.Entry → Prop)
    (after : Catalog.Entry → Catalog.Entry → Prop)
    (earlier : during Catalog.gabriel Catalog.daniel Catalog.israel)
    (aid : helps Catalog.michael Catalog.persia)
    (next : after Catalog.greece Catalog.persia)
    (heard arrives delay : Nat)
    (timeline : arrives = heard + delay)
    (resistance : delay = 21) :
    during Catalog.gabriel Catalog.daniel Catalog.israel ∧ helps Catalog.michael Catalog.persia ∧ after Catalog.greece Catalog.persia ∧
    arrives ≠ heard ∧ arrives - heard = 3 * 7 := by
  exact ⟨earlier,aid,next,by omega,by omega⟩

/-! Dan.10.4 Dan.10.5 Dan.10.6 Dan.10.7 Dan.10.8 Dan.10.9 Dan.10.10 Dan.10.11 Dan.10.15 Dan.10.16 Dan.10.17 Dan.10.18 Dan.10.19 | daniel tigris uphaz | Does the companions’ fear mean they saw the vision?
Daniel reports fear in the companions while explicitly denying that they saw the vision. Their response provides a case where seeing cannot be inferred from fear. The setting is the Tigris. Douay describes fine gold and the Hebrew line also names Uphaz. -/
theorem companions (atRiver : Talmud.Person → Catalog.Entry → Prop)
    (gold : Catalog.Entry → Prop)
    (fear saw : Talmud.Person → Prop)
    (bank : atRiver Catalog.daniel Catalog.tigris)
    (metal : gold Catalog.uphaz)
    (alone : saw Catalog.daniel)
    (fled : ∃ p, fear p ∧ ¬ saw p) :
    atRiver Catalog.daniel Catalog.tigris ∧ gold Catalog.uphaz ∧ (∃ p, p ≠ Catalog.daniel ∧ fear p) ∧ ¬ ∀ p, fear p → saw p := by
  obtain ⟨p,h,no⟩ := fled
  exact ⟨bank,metal,⟨p,fun e => no (e.symm ▸ alone),h⟩,fun rule => no (rule _ h)⟩

/-! Dan.11.1 Dan.11.2 Dan.11.3 Dan.11.4 Dan.11.5 | darius-h1867i media persia greece | Does division toward four winds imply succession by the ruler’s descendants?
The text distinguishes the number of directions from descent. A partition in which each recipient is outside the family rules out a descendant among those recipients regardless of the number of regions. -/
theorem partition (first : Talmud.Person → Catalog.Entry → Prop)
    (against : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (start : first Catalog.«darius-h1867i» Catalog.media)
    (fourth : against Catalog.persia Catalog.greece 4)
    (heir : Nat → Prop)
    (parts : List Nat)
    (divided : parts.length = 4)
    (others : ∀ p ∈ parts, ¬ heir p) :
    first Catalog.«darius-h1867i» Catalog.media ∧ against Catalog.persia Catalog.greece parts.length ∧ ¬ ∃ p ∈ parts, heir p := by
  rw [divided]
  exact ⟨start,fourth,fun ⟨p,inList,h⟩ => others p inList h⟩

/-! Dan.11.5 Dan.11.6 Dan.11.7 Dan.11.8 Dan.11.9 Dan.11.10 Dan.11.11 Dan.11.12 Dan.11.13 Dan.11.16 Dan.11.17 Dan.11.18 Dan.11.19 | egypt | Does an early success guarantee permanent superiority?
The narrative alternates advantage between rulers and describes returns to their own lands. One later reversal after an earlier success is enough to rule out permanence. -/
theorem outcomes (prevails : Nat → Prop)
    (carriedTo : Nat → Catalog.Entry)
    (early later : Nat)
    (destination : carriedTo early = Catalog.egypt)
    (order : early < later)
    (first : prevails early)
    (loss : ¬ prevails later) :
    (∃ t, prevails t ∧ carriedTo t = Catalog.egypt) ∧ ¬ (∀ t, early ≤ t → prevails t) := by
  exact ⟨⟨early,first,destination⟩,fun h => loss (h later (Nat.le_of_lt order))⟩

/-! Dan.11.14 Dan.11.15 Dan.11.16 Dan.11.17 Dan.11.20 Dan.11.21 Dan.11.22 Dan.11.23 Dan.11.24 | daniel | Is possession of royal power proof that it was formally conferred?
The account separates possession by intrigue from an acknowledged grant of rank. A ruler who acquires power without the described grant refutes that implication. -/
theorem status (possesses conferred : Prop) (p : possesses) (noGrant : ¬ conferred) :
    ¬ (possesses → conferred) := by
  exact fun sufficient => noGrant (sufficient p)

/-! Dan.11.25 Dan.11.26 Dan.11.27 Dan.11.28 | daniel | Do two speakers at one table guarantee even one truthful account?
The two kings speak falsely. Under the reading that neither tells the truth, the number of speakers cannot ensure at least one truthful speaker. -/
theorem table (north south : Prop) : (¬ north ∧ ¬ south) ↔ ¬ (north ∨ south) := by
  exact ⟨fun h v => v.elim h.1 h.2, fun h => ⟨fun n => h (.inl n),fun s => h (.inr s)⟩⟩

/-! Dan.11.29 Dan.11.30 Dan.11.31 Dan.11.32 Dan.11.40 | romans cyprus | What changes between the two visits to the south?
The western editions describe galleys and Romans. The Hebrew and Russian lines refer to ships of Kittim. The directory associates that name with Cyprus. A shared position in the narrative does not settle an identity between the two readings or identify the later fleet. -/
theorem ships (western eastern : Nat → Catalog.Entry)
    (first next fleet : Nat)
    (a : first < next)
    (b : next < fleet)
    (latin : western next = Catalog.romans)
    (hebrew : eastern next = Catalog.cyprus) :
    first ≠ next ∧ next ≠ fleet ∧ first ≠ fleet ∧ western next ≠ eastern next := by
  rw [latin,hebrew]
  exact ⟨by omega,by omega,by omega,by decide⟩

/-! Dan.11.32 Dan.11.33 Dan.11.34 Dan.11.35 Dan.12.3 Dan.12.10 | daniel | Can those who instruct others also stumble?
The report attributes teaching to the wise and says some of them fall. A single such teacher contradicts an unrestricted rule that teaching excludes stumbling. -/
theorem teachers {P : Type} (wise teaches falls : P → Prop) (instruction : ∀ x, wise x → teaches x)
    (someFall : ∃ x, wise x ∧ falls x) : ¬ ∀ x, teaches x → ¬ falls x := by
  obtain ⟨x,w,f⟩ := someFall; exact fun rule => rule x (instruction x w) f

/-! Dan.11.36 Dan.11.37 Dan.11.38 Dan.11.39 Dan.11.40 Dan.11.41 Dan.11.42 Dan.11.43 Dan.11.44 Dan.11.45 | egypt libya cush edom moab ammon | Why can the statement about many lands leave exceptions?
Egypt is singled out for the seizure of its treasures. Libya and Ethiopia are named on the march. Edom, Moab and the children of Ammon escape. Separate passing through a country from controlling its treasures. -/
theorem limit (taken crossed : Catalog.Entry → Prop)
    (treasure : taken Catalog.egypt)
    (route : crossed Catalog.libya ∧ crossed Catalog.cush)
    (saved : ∀ r ∈ [Catalog.edom,Catalog.moab,Catalog.ammon], ¬ taken r) :
    (∃ p q, p ≠ q ∧ crossed p ∧ crossed q) ∧ Catalog.egypt ∉ [Catalog.edom,Catalog.moab,Catalog.ammon] ∧
    (∃ p, taken p) ∧ ¬ ∀ r, taken r := by
  exact ⟨⟨Catalog.libya,Catalog.cush,by decide,route.1,route.2⟩,fun h => saved _ h treasure,⟨_,treasure⟩,fun all => saved Catalog.edom (by decide) (all _)⟩

/-! Dan.12.1 Dan.12.2 Dan.12.3 Dan.12.4 | michael daniel | Does the description of deliverance imply that everyone is recorded?
The promise concerns those found in the book. If someone were not delivered, the universal implication would rule out finding that person in the book. The implication itself does not establish that everyone is listed. -/
theorem record (protectsPeopleOf : Talmud.Person → Talmud.Person → Prop)
    (listed saved : Talmud.Person → Prop)
    (prince : protectsPeopleOf Catalog.michael Catalog.daniel)
    (promise : ∀ p, listed p → saved p) :
    protectsPeopleOf Catalog.michael Catalog.daniel ∧ (∀ p, ¬ saved p → ¬ listed p) := by
  exact ⟨prince,fun p lost entry => lost (promise p entry)⟩

/-! Dan.12.5 Dan.12.6 Dan.12.7 Dan.12.8 Dan.12.9 | daniel | How many positions does the scene at the river distinguish?
Two others stand on opposite banks while the man clothed in linen is over the waters. Under the stated distinction of positions, the three cannot collapse into a pair. -/
theorem banksAndWater (seen : Talmud.Person → List Nat)
    (left right over : Nat)
    (a : left ≠ right)
    (b : left ≠ over)
    (c : right ≠ over)
    (vision : seen Catalog.daniel = [left,right,over]) :
    (seen Catalog.daniel).Nodup ∧ (seen Catalog.daniel).length = 3 ∧ (seen Catalog.daniel).getLast? = some over := by
  rw [vision]
  exact ⟨by simp [a,b,c],rfl,rfl⟩

/-! Dan.12.8 Dan.12.9 Dan.12.10 Dan.12.11 Dan.12.12 Dan.12.13 | daniel | How much longer is the second wait if both counts share a starting day?
The passage gives 1,290 and 1,335 days. Compute their difference under a common origin. The theorem leaves both the origin and its interpretation unspecified. -/
theorem waiting (waits : Talmud.Person → Nat → Nat)
    (origin : Nat)
    (a : waits Catalog.daniel 1 = origin + 1290)
    (b : waits Catalog.daniel 2 = origin + 1335) :
    waits Catalog.daniel 2 - waits Catalog.daniel 1 = 45 ∧ waits Catalog.daniel 1 < waits Catalog.daniel 2 := by
  omega

end Bible.DanielVisions
