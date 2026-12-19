import Bible.Catalog

namespace Bible.LukeJordan

/-! Luk.3.1 Luk.3.2 | tiberius annas caiaphas judea pilate galilee herod jetur-h3195h philip-g5376i trachonitis abilene lysanias | How many different regional rulers are named in the fifteenth year of Tiberius?
The list couples Pilate with Judea, Herod with Galilee, Philip with Iturea and Trachonitis and Lysanias with Abilina. Two districts have one tetrarch. Counting five district names therefore gives four regional rulers before the verse about Annas and Caiphas. -/
theorem rulers (year : Talmud.Person → Nat)
    (priest : Talmud.Person → Prop)
    (time : year Catalog.tiberius = 15)
    (both : priest Catalog.annas ∧ priest Catalog.caiaphas) :
    let districts := [(Catalog.judea,Catalog.pilate),(Catalog.galilee,Catalog.herod),(Catalog.«jetur-h3195h»,Catalog.«philip-g5376i»),
   (Catalog.trachonitis,Catalog.«philip-g5376i»),(Catalog.abilene,Catalog.lysanias)]
  year Catalog.tiberius = 15 ∧ (districts.map Prod.fst).Nodup ∧ districts.length = 5 ∧
  (districts.map Prod.snd).eraseDups.length = 4 ∧ priest Catalog.annas ∧ priest Catalog.caiaphas := by
  exact ⟨time,by decide,rfl,by decide,both⟩

/-! Luk.3.2 Luk.3.3 Luk.3.4 Luk.3.5 Luk.3.6 Isa.40.3 Isa.40.4 Isa.40.5 | john zechariah jordan isaiah | How does the movement from the desert to the Jordan fit the saying of Isaias?
The word comes to John son of Zachary in the desert. He preaches in the region of the Jordan. The quotation describes preparing the way by opposite operations on valleys and heights. If both are brought to one level from opposite sides, the total change equals the original difference. -/
theorem path (father : Talmud.Person → Talmud.Person)
    (preaches : Talmud.Person → Catalog.Entry → Prop)
    (source : Talmud.Person → Prop)
    (low high level : Nat)
    (son : father Catalog.john = Catalog.zechariah)
    (river : preaches Catalog.john Catalog.jordan)
    (voice : source Catalog.isaiah)
    (path : low ≤ level ∧ level ≤ high) :
    source Catalog.isaiah ∧ (∃ p, father p = Catalog.zechariah ∧ preaches p Catalog.jordan) ∧ level - low + (high - level) = high - low := by
  exact ⟨voice,⟨_,son,river⟩,by omega⟩

/-! Luk.3.7 Luk.3.8 Luk.3.9 | john abraham | What happens to the appeal to Abraham under the test of fruit?
John challenges the people coming for baptism and rejects ancestry as their answer. In the image every fruitless tree is cut down. Substituting a tree associated with Abraham leaves the conditional unchanged. A rule exempting such a tree would be incompatible with that test if it were fruitless. -/
theorem roots (warns : Talmud.Person → Prop)
    (claims : Nat → Talmud.Person → Prop)
    (fruit cut : Nat → Prop)
    (preacher : warns Catalog.john)
    (axe : ∀ x, ¬ fruit x → cut x) :
    warns Catalog.john ∧ ∀ x, claims x Catalog.abraham → ¬ cut x → fruit x := by
  grind

/-! Luk.3.10 Luk.3.11 | john | How much of the inequality remains after the first response to the crowd?
John’s example has a holder of two coats and someone with none. Giving one to the person without a coat conserves the number of coats and equalizes the two holdings. The instruction applies also to food without attaching the number two to the food supply. -/
theorem coats (answers : Talmud.Person → Prop)
    (gift beforeA beforeB : Nat)
    (reply : answers Catalog.john)
    (caseGiven : beforeA = 2 ∧ beforeB = 0 ∧ gift = 1) :
    answers Catalog.john ∧ beforeA - gift = beforeB + gift ∧ (beforeA - gift) + (beforeB + gift) = beforeA + beforeB := by
  exact ⟨reply,by omega,by omega⟩

/-! Luk.3.12 Luk.3.13 Luk.3.14 | john | Which abuses do the answers to collectors and soldiers each exclude?
John gives the publicans an upper limit on collection. Soldiers hear prohibitions of violence and false accusation along with contentment over pay. A group claiming to observe both replies could exhibit neither a surplus collected nor either of the prohibited acts. -/
theorem limits (answers : Talmud.Person → Prop)
    (due taken : Nat)
    (violence slander content : Prop)
    (reply : answers Catalog.john)
    (limit : taken ≤ due)
    (conduct : ¬ violence ∧ ¬ slander ∧ content) :
    answers Catalog.john ∧ content ∧ ¬ (due < taken ∨ violence ∨ slander) := by
  grind

/-! Luk.3.15 Luk.3.16 Luk.3.17 Luk.3.18 | john jesus | How does the speaker distinguish himself from the one expected?
The people wonder whether John is the Christ. He speaks of his own baptism with water and of one mightier who will baptize with the Holy Ghost and fire and separate wheat from chaff. Identifying the promised figure with Jesus as the narrative proceeds gives distinct agents under the strict comparison. -/
theorem mightier (water winnows : Talmud.Person → Prop)
    (strength : Talmud.Person → Nat)
    (now : water Catalog.john)
    (afterwards : winnows Catalog.jesus)
    (greater : strength Catalog.john < strength Catalog.jesus) :
    water Catalog.john ∧ (∃ p, p ≠ Catalog.john ∧ winnows p ∧ strength Catalog.john < strength p) := by
  exact ⟨now,_,by decide,afterwards,greater⟩

/-! Luk.3.1 Luk.3.19 Luk.3.20 Mrk.6.17 Mrk.6.18 | philip-g5376i trachonitis herodias philip-g5376h john herod | Does Luke’s mention of a brother in the rebuke supply his name?
Luke names Philip in the list of tetrarchs. In the Douay wording the later rebuke of Herod speaks of Herodias as the brother’s wife. Mark supplies Philip there. The directory keeps the two Philip entries distinct, so the shared name alone does not identify the tetrarch with that husband. -/
theorem philips (tetrarch : Talmud.Person → Catalog.Entry → Prop)
    (married imprisons rebukes : Talmud.Person → Talmud.Person → Prop)
    (place : tetrarch Catalog.«philip-g5376i» Catalog.trachonitis)
    (other : married Catalog.herodias Catalog.«philip-g5376h»)
    (word : rebukes Catalog.john Catalog.herod)
    (endOfMinistry : imprisons Catalog.herod Catalog.john) :
    ∃ p q, p ≠ q ∧ tetrarch p Catalog.trachonitis ∧ married Catalog.herodias q ∧ rebukes Catalog.john Catalog.herod ∧ imprisons Catalog.herod Catalog.john := by
  exact ⟨_,_,by decide,place,other,word,endOfMinistry⟩

/-! Luk.3.19 Luk.3.20 Luk.3.21 Luk.3.22 | herod john jesus | Must the order of the prison notice and the baptism scene establish the order of events?
The notice of Herod shutting up John closes the account of the preacher. The next scene places Jesus among the baptized, praying at the opening of heaven and the descent like a dove. As a test, swap the times assigned to the two events while holding the notice and scene in their given order. The order of narration alone permits the reverse order of occurrence. -/
theorem narration (notice scene : Talmud.Person → Nat)
    (gaoler : Talmud.Person → Talmud.Person → Prop)
    (custody : gaoler Catalog.herod Catalog.john)
    (order : notice Catalog.john < scene Catalog.jesus) :
    gaoler Catalog.herod Catalog.john ∧ notice Catalog.john < scene Catalog.jesus ∧ ∃ event : Talmud.Person → Nat, event Catalog.jesus < event Catalog.john ∧ event Catalog.jesus = notice Catalog.john ∧ event Catalog.john = scene Catalog.jesus := by
  refine ⟨custody,order,fun p => if p = Catalog.jesus then notice Catalog.john else scene Catalog.jesus,?_⟩
  simp [show Catalog.john ≠ Catalog.jesus by decide,order]

end Bible.LukeJordan
