import Bible.Catalog

namespace Bible.JordanEpisodes

/-! Jos.3.11 Jos.3.12 Jos.3.13 Jos.3.14 Jos.3.15 Jos.3.16 Jos.3.17 | jordan adam-h0121h zarethan salt-sea israel jericho | Where do the two streams go when the priests enter the Jordan?
The waters above stand in a heap seen from Adom toward Sarthan. The lower waters run down to the Dead Sea. Israel crosses opposite Jericho. The location of the crossing and the destination of the lower waters are separate parts of the account. -/
theorem waters (upper : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (lower : Catalog.Entry → Catalog.Entry)
    (crossing : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (heap : upper Catalog.jordan = (Catalog.«adam-h0121h»,Catalog.zarethan))
    (destination : lower Catalog.jordan = Catalog.«salt-sea»)
    (passage : crossing Catalog.israel = (Catalog.jordan,Catalog.jericho))
    (full dry : Catalog.Entry → Nat → Prop)
    (entry exitTime : Nat)
    (harvest : full Catalog.jordan entry)
    (ground : dry Catalog.jordan exitTime)
    (exclusive : ∀ t, full Catalog.jordan t → ¬dry Catalog.jordan t) :
    upper (crossing Catalog.israel).1 = (Catalog.«adam-h0121h»,Catalog.zarethan) ∧
    lower (crossing Catalog.israel).1 ≠ (crossing Catalog.israel).2 ∧ entry ≠ exitTime := by
  rw [passage]
  exact ⟨heap,by change lower Catalog.jordan ≠ Catalog.jericho; rw [destination]; decide,
    fun h => exclusive entry harvest (h.symm ▸ ground)⟩

/-! Jos.4.1 Jos.4.2 Jos.4.3 Jos.4.4 Jos.4.5 Jos.4.6 Jos.4.7 Jos.4.8 Jos.4.9 | joshua israel jordan | Why are there twenty-four memorial stones when only twelve carriers are chosen?
Josue selects one man for each tribe of Israel. Each carries a stone from the Jordan to the camp. Verse nine calls the twelve placed in the river by Josue “other” stones. The two sets have the same count and no common stone. -/
theorem stones (choose : Talmud.Person → Talmud.Person → Nat)
    (men : choose Catalog.joshua Catalog.israel = 12)
    (carried placed : Catalog.Entry → List Nat)
    (oneEach : (carried Catalog.jordan).length = choose Catalog.joshua Catalog.israel)
    (other : (placed Catalog.jordan).length = 12)
    (apart : ∀ s ∈ carried Catalog.jordan, s ∉ placed Catalog.jordan) :
    ((carried Catalog.jordan) ++ placed Catalog.jordan).length = 24 ∧
    (carried Catalog.jordan).length = (placed Catalog.jordan).length ∧
    ¬∃ s, s ∈ carried Catalog.jordan ∧ s ∈ placed Catalog.jordan := by
  rw [List.length_append,oneEach,men,other]
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨s,atCamp,inRiver⟩
  exact apart s atCamp inRiver

/-! 2Ki.5.9 2Ki.5.10 2Ki.5.11 2Ki.5.12 2Ki.5.13 2Ki.5.14 | elisha naaman jordan damascus israel abana pharpar | Can either river proposed by Naaman satisfy the instruction sent by Eliseus?
Naaman compares the Abana and Pharphar of Damascus with the waters of Israel. The messenger specifies a place and a count. The account reports the seven washings in the Jordan. Neither river in his objection is the named river in that instruction. -/
theorem naaman (instruction : Talmud.Person → Talmud.Person → Catalog.Entry × Nat)
    (sent : instruction Catalog.elisha Catalog.naaman = (Catalog.jordan,7))
    (objection : Talmud.Person → Catalog.Entry → Talmud.Person → List Catalog.Entry)
    (choice : objection Catalog.naaman Catalog.damascus Catalog.israel = [Catalog.abana,Catalog.pharpar])
    (actual : Talmud.Person → Catalog.Entry × Nat)
    (wash : actual Catalog.naaman = (Catalog.jordan,7)) :
    actual Catalog.naaman = instruction Catalog.elisha Catalog.naaman ∧
    ∀ r ∈ objection Catalog.naaman Catalog.damascus Catalog.israel, ∀ n, (r,n) ≠ instruction Catalog.elisha Catalog.naaman := by
  rw [wash,sent,choice]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨trivial,fun _ h => (by decide : Catalog.abana ≠ Catalog.jordan) (congrArg Prod.fst h),
    fun _ h => (by decide : Catalog.pharpar ≠ Catalog.jordan) (congrArg Prod.fst h)⟩

/-! 2Ki.6.1 2Ki.6.2 2Ki.6.3 2Ki.6.4 2Ki.6.5 2Ki.6.6 2Ki.6.7 | elisha jordan | Where does Eliseus throw the wood in relation to the loss of the borrowed iron?
Eliseus goes with the company to the Jordan. The iron falls where they are cutting timber and the man takes it up again. The borrower points out the place before the iron floats. Locating the loss and lifting the tool are separated by the intervention of Eliseus. The passage ends with retrieval, leaving return to the lender open. -/
theorem iron (accompanies : Talmud.Person → Catalog.Entry → Prop)
    (present : accompanies Catalog.elisha Catalog.jordan)
    (spot : Nat → Catalog.Entry × Nat)
    (loss pointed wood floats recovered : Nat)
    (a : loss < pointed)
    (b : pointed < wood)
    (c : wood < floats)
    (d : floats < recovered)
    (river : (spot loss).1 = Catalog.jordan)
    (shown : spot pointed = spot loss)
    (cast : spot wood = spot pointed) :
    accompanies Catalog.elisha Catalog.jordan ∧ loss + 4 ≤ recovered ∧
    (spot wood).1 = Catalog.jordan ∧ (spot wood).2 = (spot loss).2 := by
  rw [cast,shown]
  exact ⟨present,by omega,river,rfl⟩

/-! 1Ki.17.2 1Ki.17.3 1Ki.17.4 1Ki.17.5 1Ki.17.6 1Ki.17.7 | elijah cherith jordan | Which water supply fails after Elias goes into hiding?
The torrent lies opposite the Jordan. The command and the place of residence coincide. The report of a dry bed therefore concerns the source from which Elias drank. The fate of the Jordan itself is left open. -/
theorem carith (sent stays : Talmud.Person → Catalog.Entry)
    (opposite : Catalog.Entry → Catalog.Entry)
    (command : sent Catalog.elijah = Catalog.cherith)
    (went : stays Catalog.elijah = sent Catalog.elijah)
    (site : opposite Catalog.cherith = Catalog.jordan)
    (flow : Catalog.Entry → Nat → Prop)
    (early late : Nat)
    (drinking : flow (stays Catalog.elijah) early)
    (dry : ¬flow (sent Catalog.elijah) late) :
    opposite (stays Catalog.elijah) = Catalog.jordan ∧ stays Catalog.elijah ≠ Catalog.jordan ∧
    flow Catalog.cherith early ∧ ¬flow Catalog.cherith late ∧ early ≠ late := by
  rw [went,command] at drinking ⊢
  rw [command] at dry
  exact ⟨site,by decide,drinking,dry,fun h => dry (h ▸ drinking)⟩

/-! 2Ki.2.7 2Ki.2.8 2Ki.2.9 2Ki.2.10 2Ki.2.11 2Ki.2.12 2Ki.2.13 2Ki.2.14 | elijah jordan elisha israel | Does possession of the mantle alone explain each successful crossing?
Both prophets cross when Elias strikes the Jordan. Eliseus sees the departure and calls out about the chariot of Israel. On the return this edition has two strokes. The first fails and the next succeeds with the same mantle, so the result cannot depend on who holds it alone. -/
theorem mantle (owner : Talmud.Person → Talmud.Person)
    (holder : Nat → Talmud.Person)
    (parts : Catalog.Entry → Nat → Bool)
    (before : holder 0 = Catalog.elijah)
    (crossed : parts Catalog.jordan 0 = true)
    (cries : Talmud.Person → Talmud.Person → Prop)
    (chariot : cries Catalog.elisha Catalog.israel)
    (mantle : owner Catalog.elisha = Catalog.elijah)
    (first : holder 1 = Catalog.elisha)
    (again : holder 2 = Catalog.elisha)
    (still : parts Catalog.jordan 1 = false)
    (dry : parts Catalog.jordan 2 = true) :
    holder 0 = owner (holder 1) ∧ cries Catalog.elisha Catalog.israel ∧ parts Catalog.jordan 0 = parts Catalog.jordan 2 ∧
    ¬∃ outcome : Talmud.Person → Bool, ∀ n, parts Catalog.jordan n = outcome (holder n) := by
  rw [before,first,mantle,crossed,dry]
  refine ⟨rfl,chariot,rfl,?_⟩
  rintro ⟨result,rule⟩
  have one := rule 1
  have two := rule 2
  rw [first,still] at one
  rw [again,dry] at two
  exact Bool.false_ne_true (one.trans two.symm)

end Bible.JordanEpisodes
