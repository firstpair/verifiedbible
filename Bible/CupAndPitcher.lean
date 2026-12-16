import Bible.Catalog

namespace Bible.CupAndPitcher

/-! Mat.10.42 Mrk.9.40 | jesus | Does a simple cup of water meet the stated condition for reward?
Each saying adds a reason for the gift. Keep the two descriptions separate while deriving the shared conclusion by cases. -/
theorem cup (given disciple belongs reward : Prop)
    (matthew : given ∧ disciple → reward) (mark : given ∧ belongs → reward) :
    given → disciple ∨ belongs → reward :=
  fun g reason => reason.elim (fun d => matthew ⟨g,d⟩) (fun b => mark ⟨g,b⟩)

/-! Mat.18.6 Mrk.9.41 Luk.17.1 Luk.17.2 | jesus | What does the comparison about the little ones establish?
Read the sea image as a strict ordering of two outcomes. The comparisons in the three accounts cannot also hold in reverse on the same scale. -/
theorem comparison (first second : Nat) (better : first < second) :
    first ≠ second ∧ ¬ second ≤ first := by omega

/-! Mat.21.21 Mrk.11.22 Mrk.11.23 Luk.17.5 Luk.17.6 | jesus | What changes between the mountain and the tree?
Keep the conditions in the two sayings distinct. Faith without doubt accompanies the mountain saying. Luke uses the grain comparison. A prediction from either saying requires the corresponding command. -/
theorem seaImages (faith doubt seed mountain tree moved rooted : Prop)
    (one : faith ∧ ¬ doubt → mountain → moved) (two : seed → tree → rooted)
    (believes : faith) (steady : ¬ doubt) (small : seed) :
    mountain ∨ tree → moved ∨ rooted :=
  fun h => h.elim (fun m => Or.inl (one ⟨believes,steady⟩ m)) (fun t => Or.inr (two small t))

/-! Mrk.14.12 Mrk.14.13 Luk.22.7 Luk.22.8 Luk.22.9 Luk.22.10 | jesus peter john-g2491h pitcher-bearer | Do the people named by Luke account for the pair in Mark?
Use the two named disciples as the proposed pair. Check that the catalog keys are distinct and that the carrier they are to meet is a separate narrative role. -/
theorem pair :
    [Catalog.peter, Catalog.«john-g2491h»].length = 2 ∧
    Catalog.peter ≠ Catalog.«john-g2491h» ∧
    Catalog.«pitcher-bearer» ∉ [Catalog.peter, Catalog.«john-g2491h»] := by decide

/-! Mrk.14.13 Mrk.14.14 Mrk.14.15 Mrk.14.16 Luk.22.10 Luk.22.11 Luk.22.12 Luk.22.13 | pitcher-bearer passover-host peter john-g2491h | How does the pitcher answer the disciples’ question about where to prepare?
Follow the man to the house and ask the host for the room. Substitution shows why the route works without assuming the carrier and the host are the same person. -/
theorem route {House Room : Type} (enters : Talmud.Person → House)
    (host : House → Talmud.Person) (shows : Talmud.Person → Room) (house : House) (room : Room)
    (guide : enters Catalog.«pitcher-bearer» = house)
    (owner : host house = Catalog.«passover-host») (ready : shows Catalog.«passover-host» = room) :
    shows (host (enters Catalog.«pitcher-bearer»)) = room := by
  rw [guide, owner, ready]

/-! Luk.7.36 Luk.7.37 Luk.7.38 Luk.7.39 Luk.7.40 Luk.7.41 Luk.7.42 Luk.7.43 | simon-pharisee woman-at-simons-table jesus | What extra premise makes Simon’s answer about the debtors follow?
Both debts are forgiven. The larger is ten times the smaller. Simon’s inference about love also needs a rule relating the response to the amount forgiven. -/
theorem debts (love : Nat → Nat) (principle : ∀ a b, a < b → love a < love b) :
    500 = 10 * 50 ∧ love 50 < love 500 :=
  ⟨rfl, principle _ _ (by decide)⟩

/-! Luk.7.44 Luk.7.45 Luk.7.46 Luk.7.47 | simon-pharisee woman-at-simons-table jesus | How many contrasts support the answer at Simon’s table?
Pair water with tears, the greeting with kisses and oil with ointment. Count the pairs where the host omits an act and the woman offers its counterpart. -/
theorem hospitality :
    let host := [false, false, false]
    let guest := [true, true, true]
    ((host.zip guest).filter fun pair => !pair.1 && pair.2).length = 3 := by decide

/-! Luk.11.24 Luk.11.25 Luk.11.26 | jesus | Why is the swept house no guarantee of lasting relief?
After the search in waterless places, the returning spirit brings seven others. Counting the first separately gives eight and rules out a return to the original number. -/
theorem returnCount (initial additional : Nat) (one : initial = 1) (others : additional = 7) :
    initial + additional = 8 ∧ initial < initial + additional := by omega

/-! Luk.13.11 Luk.13.12 Luk.13.13 Luk.13.14 Luk.13.15 Luk.13.16 | daughter-of-abraham abraham jesus sabbath | What connects leading an animal to water with the sabbath healing?
Make the comparison explicit. If the lesser case is allowed and a stronger claim to release carries at least that permission, a ban on the greater case is inconsistent. -/
theorem sabbath (allowed : Nat → Prop) (animal woman : Nat)
    (practice : allowed animal) (priority : animal < woman)
    (principle : ∀ a b, a ≤ b → allowed a → allowed b) :
    ¬ (allowed animal ∧ ¬ allowed woman) :=
  fun attempt => attempt.2 (principle _ _ (Nat.le_of_lt priority) practice)

/-! Luk.16.19 Luk.16.20 Luk.16.22 Luk.16.23 Luk.16.24 Luk.16.25 Luk.16.26 | rich-man-lazarus lazarus-g2976g abraham | Why can even a drop of water fail to reach the rich man?
The requested trip requires a crossing. Abraham describes the separation in both directions. The first direction suffices regardless of the size of the gift. -/
theorem gulf (canCross : Talmud.Person → Talmud.Person → Prop) (deliver : Nat → Prop)
    (requires : ∀ amount, deliver amount → canCross Catalog.«lazarus-g2976g» Catalog.«rich-man-lazarus»)
    (gap : ¬ canCross Catalog.«lazarus-g2976g» Catalog.«rich-man-lazarus») :
    ¬ deliver 1 ∧ ¬ ∃ amount, deliver amount := by
  refine ⟨fun d => gap (requires 1 d), ?_⟩
  rintro ⟨n, d⟩
  exact gap (requires n d)

/-! Mat.27.24 | pilate jesus | Does Pilate’s public washing establish his claim?
Distinguish a sign, the statement made with it and the truth of the statement. A rule taking the sign to the statement requires a further premise to establish its truth. -/
theorem washing : ∃ sign claim innocent : Prop,
    sign ∧ (sign → claim) ∧ ¬ (claim → innocent) :=
  ⟨True, True, False, trivial, id, fun h => h trivial⟩

/-! Luk.21.25 Luk.21.26 Luk.21.27 Luk.21.28 | jesus | How can the roaring sea accompany both fear and a call to look up?
Distinguish a response described among the nations from the direction given to listeners. A report of fear can coexist with an instruction grounded in the nearness of redemption. -/
theorem waves (signs fear near lookUp : Prop)
    (response : signs → fear) (reading : signs → near) (call : near → lookUp) :
    signs → fear ∧ lookUp := fun h => ⟨response h, call (reading h)⟩

end Bible.CupAndPitcher
