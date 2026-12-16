import Bible.Catalog

namespace Bible.JoshuaBorders

-- These are selected shared markers in textual order. Bohan names a stone.
def judah : List (String × Nat) := [
  ("jordan", 5),
  ("beth-hoglah", 6),
  ("bohan", 6),
  ("adummim", 7),
  ("en-shemesh", 7),
  ("en-rogel", 7),
  ("nephtoah", 9),
  ("kiriath-jearim", 9)]

def benjamin : List (String × Nat) := [
  ("kiriath-jearim", 15),
  ("nephtoah", 15),
  ("en-rogel", 16),
  ("en-shemesh", 17),
  ("adummim", 18),
  ("bohan", 18),
  ("beth-hoglah", 19),
  ("jordan", 19)]

def springs (k : String) := ["en-shemesh","en-rogel","nephtoah"].contains k

/-! Jos.15.5 Jos.15.6 Jos.15.7 Jos.15.8 Jos.15.9 Jos.18.14 Jos.18.15 Jos.18.16 Jos.18.17 Jos.18.18 Jos.18.19 Jos.18.20 | tribe-judah tribe-benjamin jordan beth-hoglah bohan adummim en-shemesh en-rogel nephtoah kiriath-jearim | Do the two accounts traverse the same landmarks in opposite directions?
Select eight matching features from Judah’s northern and Benjamin’s southern descriptions. Compare their order within verses as well as between verses. The comparison concerns these markers and makes no claim that every intermediate feature is shared. -/
theorem reversed : (judah.map Prod.fst).reverse = benjamin.map Prod.fst ∧
    judah.length = 8 ∧ (judah.map Prod.fst).Nodup := by decide

/-! Jos.15.7 Jos.15.9 Jos.18.15 Jos.18.16 Jos.18.17 | nephtoah en-rogel en-shemesh | Which spring remains in the middle when the direction changes?
Keep only the three springs from the paired accounts. The fountain of the sun and Nephtoah exchange positions. Rogel remains between them. -/
theorem middle :
    (judah.map Prod.fst).filter springs = ["en-shemesh","en-rogel","nephtoah"] ∧
    (benjamin.map Prod.fst).filter springs = ["nephtoah","en-rogel","en-shemesh"] := by decide

/-! Jos.15.6 Jos.15.7 Jos.15.9 Jos.18.15 Jos.18.16 Jos.18.17 Jos.18.18 Jos.18.19 | bohan adummim en-shemesh en-rogel | Can verse numbers alone establish the order of the markers?
Several features share a verse. In the Douay account Judah has three of these markers in verse seven and Benjamin has two in verse eighteen. A sort by verse without preserving word order can lose their sequence. -/
theorem ties :
    ((judah.filter (·.2 == 7)).map Prod.fst) = ["adummim","en-shemesh","en-rogel"] ∧
    ((benjamin.filter (·.2 == 18)).map Prod.fst) = ["adummim","bohan"] := by decide

inductive Shore where | salt | great deriving DecidableEq
inductive End where | southEast | southWest | west | east deriving DecidableEq
def sea : End → Shore
  | .southEast | .east => .salt
  | .southWest | .west => .great

/-! Jos.15.1 Jos.15.2 Jos.15.4 Jos.15.5 Jos.15.10 Jos.15.11 Jos.15.12 Jos.15.46 | tribe-judah salt-sea great-sea brook-of-egypt jordan ekron ashdod | Which sea marks the western end of Judah’s southern border?
The southern description runs from the Salt Sea to the torrent of Egypt and the Great Sea. The later description names the Great Sea again on the west. The towns around Accaron extend toward the sea. -/
theorem shores (e : End) : sea e = .great ↔ e = .southWest ∨ e = .west := by
  cases e <;> decide

/-! Jos.16.3 Jos.16.6 Jos.16.8 Jos.17.9 Jos.17.10 | tribe-ephraim tribe-manasseh great-sea kanah-h7071g | Can sharing a sea boundary force both territories onto the same side of the brook?
The account puts Ephraim to the south of the torrent and Manasseh to its north while giving both a sea boundary. The side distinction comes from chapter 17. The model does not identify the sea called “most salt” in the Douay wording of 16:8. -/
theorem brook {Land : Type} (e m : Land) (north coastal : Land → Prop)
    (south : ¬ north e) (other : north m) (one : coastal e) (two : coastal m) :
    e ≠ m ∧ ¬ (∀ a b, coastal a → coastal b → (north a ↔ north b)) :=
  ⟨fun same => south (same.symm ▸ other), fun rule => south ((rule e m one two).mpr other)⟩

/-! Jos.17.7 Jos.17.8 Jos.17.9 | tappuah tribe-manasseh tribe-ephraim | How can one description of Taphua refer to two allotments?
Read the land and town as different objects of assignment. If the two assignments differ and each object has only one recipient, the objects cannot be identical. -/
theorem tappuah {Parcel Tribe : Type} (owner : Parcel → Tribe) (land town : Parcel)
    (manasseh ephraim : Tribe) (a : owner land = manasseh) (b : owner town = ephraim)
    (apart : manasseh ≠ ephraim) : land ≠ town :=
  fun same => apart (a.symm.trans ((congrArg owner same).trans b))

/-! Jos.19.10 Jos.19.11 Jos.19.24 Jos.19.26 Jos.19.29 | tribe-zebulun tribe-asher jokneam carmel tyre | Does the word sea tell us which lot is being described?
The third lot includes the torrent opposite Jeconam. The fifth mentions Carmel by the sea and a boundary reaching the sea near Tyre. The English sea references occur under two distinct lot numbers. -/
theorem lots (mentions : Nat → Prop) (third : mentions 3) (fifth : mentions 5) :
    ¬ (∀ a b, mentions a → mentions b → a = b) :=
  fun unique => (by decide : (3 : Nat) ≠ 5) (unique 3 5 third fifth)

def household := [Catalog.caleb,Catalog.achsah,Catalog.othniel]

/-! Jos.15.16 Jos.15.17 Jos.15.18 Jdg.1.12 Jdg.1.13 Jdg.1.14 | caleb achsah othniel kenaz | Who is the daughter in the two accounts of the request?
Both accounts call Caleb’s daughter Axa and give her to Othoniel. Represent the two reports with the same three directory identities. The order here is father, daughter and husband. -/
theorem householdRoles : household.Nodup ∧ household[1]? = some Catalog.achsah ∧
    household[0]? = some Catalog.caleb ∧ household[2]? = some Catalog.othniel := by decide

/-! Jos.15.18 Jos.15.19 Jdg.1.14 Jdg.1.15 | achsah caleb othniel negeb | Does a single request imply a single grant?
Both narratives move from the request for watered land to a gift described as upper and lower. Treat those descriptions as two distinct parts. Any proposed single part accounting for both would identify them. -/
theorem grant {Part : Type} (upper lower : Part) (different : upper ≠ lower)
    (given : Part → Prop) (u : given upper) (l : given lower) :
    ¬ ∃ only, ∀ part, given part → part = only := by
  rintro ⟨only, h⟩
  exact different ((h upper u).trans (h lower l).symm)

/-! Jos.9.17 Jos.9.18 Jos.9.21 Jos.9.23 Jos.9.27 | gibeon chephirah beeroth kiriath-jearim joshua | Are the two descriptions of water service incompatible?
The oath preserves the people of the four towns. One speech mentions service to the community and another to the house of God. The closing verse names both the people and the altar. A reading that makes the two duties mutually exclusive cannot accommodate that conclusion. -/
theorem carriers (people altar : Prop) (both : people ∧ altar) :
    ¬ (people → ¬ altar) := fun exclusive => exclusive both.1 both.2

/-! Jos.11.4 Jos.11.5 Jos.11.7 Jos.11.8 Jos.13.6 | merom misrephoth-maim sidon | Do all the water expressions in the Merom account identify a single site?
The sand on the seashore is a comparison of number. Merom occurs twice as a location. The waters called Maserophot and Maserephoth share another directory identity. Restrict the register to the four named water references. -/
theorem merom :
    let refs := [Catalog.merom,Catalog.merom,Catalog.«misrephoth-maim»,Catalog.«misrephoth-maim»]
    refs.eraseDups.length = 2 ∧ refs[0]? ≠ refs[2]? ∧ refs[2]? = refs[3]? := by decide

/-! Jos.14.7 Jos.14.10 Jos.14.11 | caleb moses kadesh | Do Caleb’s two ages fit the interval he reports?
Caleb says he was forty when sent from Cadesbarne and eighty-five when speaking. Treating the stated interval as elapsed years, the difference fixes its length. The comparison of strength in the next verse is a separate claim. -/
theorem caleb (elapsed : Nat) : 40 + elapsed = 85 ↔ elapsed = 45 := by omega

/-! Jos.24.29 Jos.24.30 Jdg.2.8 Jdg.2.9 | joshua nun gaash timnath-heres | What information remains the same in the two notices of Joshua’s death?
Use the English readings of the name, father, age, town and mountain. The same tuple answers either report. The two accounts use different word orders for the location. -/
theorem notices (who father : Talmud.Person) (age : Nat) (town mountain : Catalog.Entry) :
    (who = Catalog.joshua ∧ father = Catalog.nun ∧ age = 110 ∧
     town = Catalog.«timnath-heres» ∧ mountain = Catalog.gaash) ↔
    (who,father,age,town,mountain) =
      (Catalog.joshua,Catalog.nun,110,Catalog.«timnath-heres»,Catalog.gaash) := by
  simp only [Prod.mk.injEq]

/-! Jos.24.29 Jos.24.30 Jos.24.31 Jdg.2.7 Jdg.2.8 Jdg.2.9 | joshua | Does moving the account of the elders change the period described?
Joshua places the statement of service after the death and burial notices. Judges gives it first. The two orders contain the same three topics, and both statements extend the observation into the elders’ lifetime. -/
theorem noticesOrder :
    let a := ["death","burial","service"]
    let b := ["service","death","burial"]
    a ≠ b ∧ (∀ topic, topic ∈ a ↔ topic ∈ b) := by
  refine ⟨by decide, ?_⟩
  intro topic
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rw [← or_assoc, or_comm]

end Bible.JoshuaBorders
