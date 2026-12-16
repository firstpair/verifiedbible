import Bible.Catalog

namespace Bible.RomanLetters

/-! 1Ma.8.1 1Ma.8.2 1Ma.8.3 1Ma.8.4 1Ma.8.5 | machabeus rome romans | How far does the report about Rome reach?
The narrative presents what Judas heard about Roman power, including reports from Galatia and Spain. A report of several places does not establish that every place was mentioned. -/
theorem reports {Region : Type} (heard : Region → Prop) (galatia spain : Region)
    (a : heard galatia) (b : heard spain) (apart : galatia ≠ spain) :
    ∃ x y, heard x ∧ heard y ∧ x ≠ y := by
  exact ⟨galatia,spain,a,b,apart⟩

/-! 1Ma.8.6 1Ma.8.7 1Ma.8.8 | antiochus-great rome | Does the reported tribute end with the first ruler?
The account extends the duty to successors. With a distinct successor, restricting it to the original king conflicts with that extension. -/
theorem succession {King : Type} (first next : King) (owes : King → Prop)
    (later : owes next) (apart : first ≠ next) : ¬ ∀ k, owes k → k = first := by
  exact fun only => apart (only next later).symm

/-! 1Ma.8.9 1Ma.8.10 1Ma.8.11 1Ma.8.12 1Ma.8.13 | romans | Does the statement about islands include friendly islands?
The report qualifies the kingdoms and islands by their resistance. Even if one accepts the report, the conditional alone says nothing about an island outside that class. -/
theorem islands (resisted : Prop) (outside : ¬ resisted) :
    ∃ subdued : Prop, (resisted → subdued) ∧ ¬ subdued := by
  exact ⟨False,outside,id⟩

/-! 1Ma.8.14 1Ma.8.15 1Ma.8.16 | rome romans | Are the daily consultation and the annual office counted in the same way?
Treat the figures as reported by the narrator. With 320 consulted and one office holder, at least 319 consulted people remain outside that office whether the holder is among them or not. -/
theorem senate (overlap : Nat) (single : overlap ≤ 1) :
    319 ≤ 320 - overlap ∧ 320 - overlap ≤ 320 := by
  omega

/-! 1Ma.8.17 1Ma.8.18 1Ma.8.19 1Ma.8.20 1Ma.8.21 | eupolemus-envoy jason-envoy john-eupolemus eleazar-jason machabeus rome | Can the two envoys be identified with one another?
The mission distinguishes Eupolemus son of John from Jason son of Eleazar. A list containing those two directory identities has no duplicate. -/
theorem envoys  : [Catalog.«eupolemus-envoy»,Catalog.«jason-envoy»].Nodup := by
  decide

/-! 1Ma.8.20 1Ma.8.21 1Ma.8.22 1Ma.8.23 | rome jerusalem | What makes the reply a memorial of the proposal?
Separate the request, acceptance and engraved copy. When each precedes the next, the copy sent to Jerusalem must be later than the request. -/
theorem memorial (request approval copy : Nat) (a : request < approval) (b : approval < copy) :
    request < copy ∧ 2 ≤ copy - request := by
  omega

inductive Party where
  | rome | judea
  deriving DecidableEq

def partner : Party → Party
  | .rome => .judea
  | .judea => .rome

/-! 1Ma.8.23 1Ma.8.24 1Ma.8.25 1Ma.8.26 1Ma.8.27 1Ma.8.28 1Ma.8.29 | rome romans jews | How do the two clauses exchange the parties?
The assistance clauses put the partner of the first party in the responding role. Switching twice restores the initial roles. Neither clause makes a party its own partner. -/
theorem reciprocal (first : Party) : partner (partner first) = first ∧ partner first ≠ first := by
  cases first <;> decide

/-! 1Ma.8.24 1Ma.8.25 1Ma.8.26 1Ma.8.27 1Ma.8.28 1Ma.8.29 | rome jews | Do the two clauses name exactly the same initiating parties?
The first clause explicitly includes Rome’s confederates. Compare it with a reading that mentions Rome alone. The two readings differ exactly when a confederate alone is involved. -/
theorem scope (rome ally : Bool) : (rome || ally) ≠ rome ↔ rome = false ∧ ally = true := by
  cases rome <;> cases ally <;> decide

/-! 1Ma.8.29 1Ma.8.30 | romans jews | Can an addition and a deletion leave the count unchanged?
Model a revision as removing existing articles and adding new ones. Equal counts do not establish identical texts. -/
theorem changes (original removed added : Nat) (bound : removed ≤ original) :
    original - removed + added = original ↔ removed = added := by
  omega

/-! 1Ma.8.31 1Ma.8.32 | demetrius-seleucus rome | Does the warning establish that a new complaint was made?
The closing communication to Demetrius states a response conditional on another complaint. The conditional can hold even without a second complaint. -/
theorem complaint (response : Prop) : ∃ renewed : Prop, (renewed → response) ∧ ¬ renewed := by
  exact ⟨False,False.elim,id⟩

/-! 1Ma.8.17 1Ma.8.18 1Ma.8.19 1Ma.8.20 1Ma.8.21 1Ma.8.22 1Ma.15.15 1Ma.15.16 1Ma.15.17 | numenius-envoy lucius-consul ptolemee-letter simon-thasi | Is the later delegation a new beginning or a renewal?
The later letter uses the language of renewal. If renewal presupposes an existing agreement, the letter cannot describe the first agreement between the parties. -/
theorem renewal (renewal prior first : Prop) (letter : renewal) (requires : renewal → prior)
    (initial : first → ¬ prior) : ¬ first := by
  exact fun h => initial h (requires letter)

/-! 1Ma.15.18 1Ma.15.19 1Ma.15.20 | lucius-consul numenius-envoy | Can the gift and the decision to receive it be distinguished?
The letter records presentation of a gift of a thousand pounds before the decision to accept it. For the whole transfer, what is received and what was brought have equal weight. -/
theorem gift (brought received : Nat) (weight : brought = 1000) (whole : received = brought) :
    received = 1000 ∧ brought - received = 0 := by
  omega

/-! 1Ma.15.19 1Ma.15.20 1Ma.15.21 1Ma.15.22 1Ma.15.23 1Ma.15.24 | lucius-consul ptolemee-letter simon-thasi | Does receiving a copy make Simon the king addressed at the beginning?
A copy is also sent to Simon. The sender, original addressee and recipient of that copy have three distinct directory keys. -/
theorem copies  : [Catalog.«lucius-consul»,Catalog.«ptolemee-letter»,Catalog.«simon-thasi»].Nodup := by
  decide

def en : List (String × String) := [
  ("lampsacus", "Lampsacus"),
  ("spartans", "Spartans"),
  ("delus", "Delus"),
  ("myndus", "Myndus"),
  ("sicyon", "Sicyon"),
  ("caria", "Caria"),
  ("samos", "Samus"),
  ("pamphylia", "Pamphylia"),
  ("lycia", "Lycia"),
  ("alicarnassus", "Alicarnassus"),
  ("cos", "Cos"),
  ("side", "Side"),
  ("arvad", "Aradus"),
  ("rhodes", "Rhodes"),
  ("phaselis", "Phaselis"),
  ("gortyna", "Gortyna"),
  ("cnidus", "Gnidus"),
  ("cyprus", "Cyprus"),
  ("cyrene", "Cyrene")
]

def it : List (String × String) := [
  ("lampsacus", "Lampsaceni"),
  ("spartans", "Sparziati"),
  ("delus", "Delo"),
  ("myndus", "Mindo"),
  ("sicyon", "Sicione"),
  ("caria", "Caria"),
  ("samos", "Samo"),
  ("pamphylia", "Pamfilia"),
  ("lycia", "Licia"),
  ("alicarnassus", "Halicarnasso"),
  ("cos", "Coo"),
  ("side", "Side"),
  ("arvad", "Aradon"),
  ("rhodes", "Rodi"),
  ("phaselis", "Phaselide"),
  ("gortyna", "Gorlina"),
  ("cnidus", "Gnido"),
  ("cyprus", "Cipro"),
  ("cyrene", "Cirene")
]

def la : List (String × String) := [
  ("lampsacus", "Lampsaco"),
  ("spartans", "Spartiatis"),
  ("delus", "Delum"),
  ("myndus", "Myndum"),
  ("sicyon", "Sicyonem"),
  ("caria", "Cariam"),
  ("samos", "Samum"),
  ("pamphylia", "Pamphyliam"),
  ("lycia", "Lyciam"),
  ("alicarnassus", "Alicarnassum"),
  ("cos", "Coo"),
  ("side", "Siden"),
  ("arvad", "Aradon"),
  ("rhodes", "Rhodum"),
  ("phaselis", "Phaselidem"),
  ("gortyna", "Gortynam"),
  ("cnidus", "Gnidum"),
  ("cyprus", "Cyprum"),
  ("cyrene", "Cyrenen")
]

def ru : List (String × String) := [
  ("", "Сампсаме"),
  ("spartans", "Спартанцам"),
  ("delus", "Делос"),
  ("myndus", "Минд"),
  ("sicyon", "Сикион"),
  ("caria", "Карию"),
  ("samos", "Самос"),
  ("pamphylia", "Памфилию"),
  ("lycia", "Ликию"),
  ("alicarnassus", "Галикарнасс"),
  ("rhodes", "Родос"),
  ("phaselis", "Фасилиду"),
  ("cos", "Кос"),
  ("side", "Сиду"),
  ("arvad", "Арад"),
  ("gortyna", "Гортину"),
  ("cnidus", "Книду"),
  ("cyprus", "Кипр"),
  ("cyrene", "Киринию")
]

def keys (rows : List (String × String)) := rows.map Prod.fst
def matched (rows : List (String × String)) := (keys rows).filter (· != "")
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-! 1Ma.15.22 1Ma.15.23 1Ma.15.24 | lucius-consul demetrius-crete attalus ariarathes arsaces | How many entries follow the four rulers?
Count the named destinations in verse 23 separately from the four rulers in verse 22 and the copy in verse 24. Each edition has nineteen entries, including the Spartans as one group. -/
theorem destinations  : [en.length,it.length,la.length,ru.length] = [19,19,19,19] ∧
    [Catalog.«demetrius-crete»,Catalog.attalus,Catalog.ariarathes,Catalog.arsaces].Nodup := by
  decide

/-! 1Ma.15.23 | cos side arvad lucius-consul | Do the English, Italian and Latin lists preserve the same order?
Compare directory keys under the displayed spelling correspondences. The proof checks the full ordered lists, including the city Side between Cos and Aradus. -/
theorem western  : keys en = keys it ∧ keys it = keys la ∧
    ((keys en).drop 10).take 3 = ["cos","side","arvad"] := by
  decide +kernel

/-! 1Ma.15.23 | lampsacus spartans cyrene | How many Russian entries can be paired without deciding the first reading?
The opening Сампсаме is left unpaired. Every remaining Russian key occurs exactly once in the remaining Douay list and conversely. The check uses the editorial correspondences in the table. -/
theorem variant  : ru.head? = some ("","Сампсаме") ∧ (matched ru).length = 18 ∧
    (matched ru).Nodup ∧ (keys en).tail.Nodup ∧
    ((matched ru).all (keys en).tail.contains = true) ∧
    ((keys en).tail.all (matched ru).contains = true) := by
  decide +kernel

/-! 1Ma.15.23 | alicarnassus cos side arvad rhodes phaselis | Which destinations change position around Side?
The five names immediately following Halicarnassus change order. The Russian list places Rhodes and Phaselis before the other three. The following four entries remain in order. -/
theorem movement  : ((keys en).drop 10).take 5 = ["cos","side","arvad","rhodes","phaselis"] ∧
    ((keys ru).drop 10).take 5 = ["rhodes","phaselis","cos","side","arvad"] ∧
    (keys ru).drop 15 = (keys en).drop 15 := by
  decide +kernel

end Bible.RomanLetters
