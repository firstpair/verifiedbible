import Bible.Catalog

namespace Bible.ApocalypseRiver

/-! Rev.22.1 Rev.22.2 Rev.22.14 Rev.2.7 | paradise-nt | Which tree connects the first letter with the city beside the river?
The promise to the overcomer concerns eating from the tree of life in paradise. The final blessing concerns a right to that tree and entry by the gates. If the two occurrences designate the same tree, the earlier location and later description on both banks apply to one object. That premise about identity has been made explicit. -/
theorem tree (growsIn : Nat → Catalog.Entry → Prop)
    (leftBank rightBank : Nat → Prop)
    (promised shown : Nat)
    (first : growsIn promised Catalog.«paradise-nt»)
    (later : leftBank shown ∧ rightBank shown)
    (identity : promised = shown) :
    ∃ tree, growsIn tree Catalog.«paradise-nt» ∧ leftBank tree ∧ rightBank tree := by
  subst promised
  exact ⟨shown,first,later⟩

/-! Rev.22.1 Rev.22.2 Rev.22.3 |  | Does a tree alongside both banks require twice as many monthly yields?
The account gives twelve fruits and a yield each month. A calendar of twelve months can mark one yield in every month for the tree described on both sides. Counting each month twice would require a further rule that the banks have separate schedules. -/
theorem fruit :
    let months := (List.range 12).map Nat.succ
  let banks := ["one side","other side"]
  months.Nodup ∧ months[0]? = some 1 ∧ months.getLast? = some 12 ∧ months.length = 12 ∧ banks.length * months.length ≠ months.length := by
  decide

/-! Rev.22.3 Rev.22.4 Rev.22.5 | the-lamb | Who bears the name and sees the face in the city without night?
The throne of God and the Lamb remains in the city. The account gives service, seeing and the name on the forehead to the servants. The promise that they reign continues beyond any finite bound. A servant's later reign is therefore compatible with service at the throne. -/
theorem service (serves : Nat → Catalog.Entry → Prop)
    (sees marked : Nat → Prop)
    (reigns : Nat → Nat → Prop)
    (vision : ∀ p, serves p Catalog.«the-lamb» → sees p ∧ marked p ∧ ∀ t, reigns p t) :
    ∀ p, serves p Catalog.«the-lamb» → sees p ∧ marked p ∧ ∀ t, ∃ u, t < u ∧ reigns p u := by
  intro p h
  obtain ⟨s,m,r⟩ := vision p h
  exact ⟨s,m,fun t => ⟨t+1,Nat.lt_succ_self t,r _⟩⟩

/-! Rev.22.6 Rev.22.7 Rev.22.8 Rev.22.9 | john-patmos | Does identifying the hearer also establish that the hearer keeps the prophecy?
The messenger declares the words true and the blessing is for the keeper. John explicitly reports hearing and seeing. Those facts and the stated blessing rule alone do not establish that every hearer keeps the words. The case tests the inference without making a negative claim about John. -/
theorem keeper :
    ¬ ∀ heard saw keeps blessed : Talmud.Person → Prop, heard Catalog.«john-patmos» → saw Catalog.«john-patmos» → (∀ p, keeps p → blessed p) → ∀ p, heard p → keeps p := by
  intro rule
  exact rule (fun _ => True) (fun _ => True) (fun _ => False) (fun _ => True) trivial trivial (fun _ _ => trivial) Catalog.«john-patmos» trivial

/-! Rev.22.10 Rev.10.4 |  | Do the orders about sealing apply to the same words?
The seven thunders are to be sealed. The words of the prophecy of the book are expressly to remain unsealed. With a single meaning of the order at a given time, it cannot have the same object in both instructions. -/
theorem unsealed (sealed : Nat → Prop)
    (thunders prophecy : Nat)
    (first : sealed thunders)
    (last : ¬ sealed prophecy) : thunders ≠ prophecy := by
  intro e
  exact last (e ▸ first)

/-! Rev.22.11 Rev.22.12 Rev.22.13 |  | Does the common announcement of coming make every reward equal?
The sequence names different kinds of conduct and says that each will receive according to works. Reading this as a function of the works gives equal returns for equal inputs. It does not require a constant return for different inputs. -/
theorem recompense (works reward schedule : Nat → Nat)
    (rule : ∀ p, reward p = schedule (works p)) :
    (∀ x y, works x = works y → reward x = reward y) ∧ ¬ (∀ f : Nat → Nat, f 0 = f 1) := by
  constructor
  · intro x y same
    rw [rule x,rule y,same]
  · exact fun h => (by decide : (0:Nat) ≠ 1) (h id)

/-! Rev.22.14 Rev.22.15 Rev.21.27 |  | What limits the right of access to the tree and city in the English blessing?
The blessing promises the right to the tree and entry by the gates. The next verse lists those outside, including practitioners of falsehood. Combining the promise with the ban on entry by a maker of lies excludes a person simultaneously meeting the promise's condition and the exclusion under the same reading of entry. -/
theorem access (washes enters lies tree : Nat → Prop)
    (promise : ∀ p, washes p → tree p ∧ enters p)
    (ban : ∀ p, lies p → ¬ enters p) : ∀ p, washes p → tree p ∧ ¬ lies p := by
  exact fun p h => ⟨(promise _ h).1,fun bad => ban _ bad (promise _ h).2⟩

/-! Rev.22.16 Rev.22.17 | jesus david | How does the testimony to the churches lead to the invitation to take water?
Jesus identifies himself through David and sends his angel. Those hearing the witness are invited to repeat the call. The willing may take water freely. A willing hearer therefore falls under both directions, even though hearing and willingness play different parts. -/
theorem come (root : Talmud.Person → Talmud.Person → Prop)
    (hears : Nat → Talmud.Person → Prop)
    (willing repeatCall mayTake : Nat → Prop)
    (title : root Catalog.jesus Catalog.david)
    (call : ∀ x, hears x Catalog.jesus → repeatCall x)
    (gift : ∀ x, willing x → mayTake x) :
    root Catalog.jesus Catalog.david ∧ ∀ p, hears p Catalog.jesus ∧ willing p → repeatCall p ∧ mayTake p := by
  exact ⟨title,fun x h => ⟨call x h.1,gift x h.2⟩⟩

/-! Rev.22.18 Rev.22.19 |  | Can keeping the word count unchanged evade both warnings?
The warnings address adding to the words and taking away from them. A substitution can involve one of each. A positive and equal number of additions and removals leaves the count unchanged but meets both conditions for the announced consequences. -/
theorem words (initial added removed : Nat)
    (plagues loss : Prop)
    (change : 0 < added)
    (balance : added = removed)
    (addition : 0 < added → plagues)
    (removal : 0 < removed → loss) : initial + added - removed = initial ∧ plagues ∧ loss := by
  exact ⟨by omega,addition change,removal (by omega)⟩

/-! Rev.22.16 Rev.22.20 Rev.22.21 | jesus | Who is addressed in the response to the testimony and who receives the closing wish?
The response asks Jesus to come. The final wish is for the grace of Jesus Christ to be with all the addressees. Anyone in the addressed community is covered by that wish. This application to each hearer does not make each one the person being asked to come. -/
theorem close (asked : Talmud.Person → Prop)
    (addressed : Nat → Prop)
    (graceOf : Talmud.Person → Nat → Prop)
    (response : asked Catalog.jesus)
    (blessing : ∀ p, addressed p → graceOf Catalog.jesus p) :
    asked Catalog.jesus ∧ ¬ ∃ p, addressed p ∧ ¬ graceOf Catalog.jesus p := by
  exact ⟨response,fun ⟨p,h,n⟩ => n (blessing p h)⟩

end Bible.ApocalypseRiver
