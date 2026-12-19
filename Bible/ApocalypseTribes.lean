import Bible.Catalog
import Bible.Patmos

namespace Bible.ApocalypseTribes

/-! Rev.7.1 Rev.7.2 Rev.7.3 Rev.7.4 | israel | Can the permission to hurt earth and sea be exercised while the servants are still being marked?
The second angel's order puts the completion of marking before harm. If all the servants in the announced total are required and even one has yet to receive the sign, the order still restrains harm to earth, sea and trees. This uses the same three-part restriction as the wind argument. -/
theorem restraint (signedFor : Talmud.Person → Nat)
    (land sea trees : Prop)
    (insufficient : signedFor Catalog.israel < 144000)
    (order : land ∨ sea ∨ trees → signedFor Catalog.israel = 144000) :
    ¬ land ∧ ¬ sea ∧ ¬ trees := by
  exact Patmos.winds _ _ _ _ order (Nat.ne_of_lt insufficient)

/-! Rev.7.4 Rev.7.5 Rev.7.6 Rev.7.7 Rev.7.8 | judah tribe-judah reuben tribe-reuben gad tribe-gad asher tribe-asher naphtali tribe-naphtali manasseh tribe-manasseh simeon tribe-simeon levi tribe-levi issachar tribe-issachar zebulun tribe-zebulun joseph tribe-joseph benjamin tribe-benjamin tribe-dan tribe-ephraim | Do the twelve persons behind the tribal names follow the same order as the twelve entries counted in the vision?
Read each group of three in order, pairing the person with the group bearing his name. The two projections are each without repetition. The second projection is exactly the list used in the existing count. Joseph and Manasses both occur in this list. No additional line headed Dan or Ephraim is needed. -/
theorem names :
    let names := [(Catalog.judah,Catalog.«tribe-judah»),(Catalog.reuben,Catalog.«tribe-reuben»),(Catalog.gad,Catalog.«tribe-gad»),(Catalog.asher,Catalog.«tribe-asher»),(Catalog.naphtali,Catalog.«tribe-naphtali»),(Catalog.manasseh,Catalog.«tribe-manasseh»),(Catalog.simeon,Catalog.«tribe-simeon»),(Catalog.levi,Catalog.«tribe-levi»),(Catalog.issachar,Catalog.«tribe-issachar»),(Catalog.zebulun,Catalog.«tribe-zebulun»),(Catalog.joseph,Catalog.«tribe-joseph»),(Catalog.benjamin,Catalog.«tribe-benjamin»)]
  let labels := names.map Prod.snd
  (names.map Prod.fst).Nodup ∧ labels = Patmos.tribes ∧ labels.Nodup ∧ labels[5]? = some Catalog.«tribe-manasseh» ∧ labels[10]? = some Catalog.«tribe-joseph» ∧ Catalog.«tribe-dan» ∉ labels ∧ Catalog.«tribe-ephraim» ∉ labels := by
  decide

/-! Rev.7.4 Rev.7.5 Rev.7.6 Rev.7.7 Rev.7.8 | israel gad judah reuben tribe-gad tribe-judah tribe-reuben asher manasseh naphtali tribe-asher tribe-manasseh tribe-naphtali issachar levi simeon tribe-issachar tribe-levi tribe-simeon benjamin joseph tribe-benjamin tribe-joseph tribe-zebulun zebulun | How many still have to be counted when only the last row of three is left?
The four verses each give three names. With equal amounts and the announced total, the earlier count fixes each amount at twelve thousand. The nine names through Issachar then account for 108,000 and leave 36,000 for Zabulon, Joseph and Benjamin. -/
theorem lastRow (each : Nat)
    (total : Patmos.tribes.length * each = 144000) :
    9 * each = 108000 ∧ 144000 - 9 * each = 3 * each ∧ 3 * each = 36000 := by
  have h := (Patmos.sealed each).2.mp total
  omega

/-! Rev.7.4 Rev.7.9 Rev.7.10 |  | Does hearing a number determine the size of the multitude seen afterwards?
A number is heard in the account of the marking. A multitude beyond human counting is then seen before the Lamb. The report of a number and the inability of a human observer to count are different predicates. Without an assumption connecting those predicates, neither equality nor difference of the groups follows. -/
theorem multitude :
    let reported := fun x : Nat => x = 0
  let countableByObserver := fun _ : Nat => False
  (∃ x y, reported x ∧ ¬ countableByObserver y ∧ x = y) ∧ (∃ x y, reported x ∧ ¬ countableByObserver y ∧ x ≠ y) := by
  exact ⟨⟨0,0,rfl,id,rfl⟩,⟨0,1,rfl,id,by decide⟩⟩

/-! Rev.7.10 Rev.7.11 Rev.7.12 Rev.7.13 Rev.7.14 | elders-throne | Who asks about the white robes and who explains them?
The elders stand within the circle of angels. One elder asks the question. John defers to the speaker who then gives the explanation about tribulation and washing. The same member may ask and explain without assigning the question to all the elders. -/
theorem elder (member : Nat → Catalog.Entry → Prop)
    (asks answers : Nat → Prop)
    (dialogue : ∃ p, member p Catalog.«elders-throne» ∧ asks p ∧ answers p) :
    ¬ ∀ p, member p Catalog.«elders-throne» → asks p → ¬ answers p := by
  obtain ⟨p,h,q,a⟩ := dialogue
  exact fun rule => rule p h q a

/-! Rev.7.12 Rev.7.13 Rev.7.14 Rev.7.15 |  | Which feature of the response is repeated around the list of blessings?
The acclamation begins and ends with Amen. Between the two responses stand seven terms. The service described for the company in white is described in terms of day and night. -/
theorem service :
    let words := ["Amen","benediction","glory","wisdom","thanksgiving","honour","power","strength","Amen"]
  words.head? = words.getLast? ∧ words.count "Amen" = 2 ∧ ((words.erase "Amen").erase "Amen").length = 7 := by
  decide

/-! Rev.7.13 Rev.7.14 Rev.7.15 Rev.7.16 Rev.7.17 Rev.22.1 | the-lamb elders-throne | How does the elder's account lead from the robes to the water of life?
The elder identifies the group. Those in it serve before the throne and are led to living waters by the Lamb. Applying the earlier promise about thirst to this group also excludes the combination of membership, service and continuing thirst. -/
theorem fountains (company serves thirst : Nat → Prop)
    (guide : Catalog.Entry → Nat → Prop)
    (work : ∀ p, company p → serves p)
    (led : ∀ p, company p → guide Catalog.«the-lamb» p)
    (water : ∀ p, guide Catalog.«the-lamb» p → ¬ thirst p) :
    ∀ p, company p → serves p ∧ guide Catalog.«the-lamb» p ∧ ¬ thirst p := by
  intro p h
  exact ⟨work p h,led p h,fun t => Patmos.springs company (guide Catalog.«the-lamb») thirst led water ⟨p,h,t⟩⟩

end Bible.ApocalypseTribes
