import Bible.Catalog
import Bible.Malachi

namespace Bible.MalachiNames

/-! Mal.1.1 Mal.1.2 Mal.1.3 Mal.1.4 Mal.1.5 | malachi israel edom | Whose rebuilding does Israel witness in the warning about borders?
Malachi directs his message to Israel. In the warning Edom proposes to build and the answer predicts another overthrow. If the answer is fulfilled, a witness to an act of building has seen no guarantee of a lasting settlement. -/
theorem borders (address : Talmud.Person → Talmud.Person → Prop)
    (sees : Talmud.Person → Catalog.Entry → Prop)
    (builds remains : Catalog.Entry → Prop)
    (oracle : address Catalog.malachi Catalog.israel)
    (eyes : sees Catalog.israel Catalog.edom)
    (claim : builds Catalog.edom)
    (reply : builds Catalog.edom → ¬ remains Catalog.edom) :
    address Catalog.malachi Catalog.israel ∧ ∃ region, sees Catalog.israel region ∧ builds region ∧ ¬ remains region := by
  exact ⟨oracle,_,eyes,claim,reply claim⟩

/-! Mal.1.11 Mal.1.12 Mal.1.13 Mal.1.14 | gentile | Does the breadth of worship among the nations make every offering acceptable?
The praise of a clean offering in every place is followed by the curse of the deceiver. An acceptable offering in each place is consistent with the rejection of a particular gift. -/
theorem vow (clean : Nat → Nat → Prop)
    (worship : Catalog.Entry → Prop)
    (among : worship Catalog.gentile)
    (somewhere : ∀ place, ∃ n, clean place n)
    (altar bad : Nat)
    (substitution : ¬ clean altar bad) :
    worship Catalog.gentile ∧ ∃ n, clean altar n ∧ n ≠ bad ∧ ¬ (∀ k, clean altar k) := by
  obtain ⟨n,h⟩ := somewhere altar
  exact ⟨among,n,h,fun eq => substitution (eq ▸ h),fun all => substitution (all _)⟩

/-! Mal.2.4 Mal.2.5 Mal.2.6 Mal.2.7 Mal.2.8 Mal.2.11 Mal.2.12 Mal.2.16 Mal.3.3 Mal.3.4 Mal.3.6 | levi judah jerusalem israel | Does a breach of the covenant exclude a later acceptable sacrifice from the same community?
Distinguish the command to Levi, the charge in Judah and Jerusalem and the restoration of worship after purification. The address to the children of Jacob supplies continuity across the change. A breach at one time need not continue after refinement. -/
theorem refiner (keeps cleansed : Talmud.Person → Nat → Prop)
    (received : Talmud.Person → Catalog.Entry → Nat → Prop)
    (continues : Talmud.Person → Prop)
    (now after : Nat)
    (breach : ¬ keeps Catalog.levi now)
    (fault : ¬ received Catalog.judah Catalog.jerusalem now)
    (refined : cleansed Catalog.levi after)
    (offer : ∀ t, cleansed Catalog.levi t → keeps Catalog.levi t ∧ received Catalog.judah Catalog.jerusalem t)
    (children : continues Catalog.israel) :
    continues Catalog.israel ∧ now ≠ after ∧ received Catalog.judah Catalog.jerusalem after ∧
    ¬ (¬ keeps Catalog.levi now → ∀ t, ¬ keeps Catalog.levi t) := by
  obtain ⟨h,gift⟩ := offer after refined
  exact ⟨children,fun eq => fault (eq.symm ▸ gift),gift,fun never => never breach _ h⟩

/-! Mal.4.4 Mal.4.5 Mal.4.6 | moses sinai israel elijah | How do the last two named prophets line up when the chapter boundary changes?
The closing charge recalls Moses and the command at Horeb for all Israel before the promise to send Elijah. The last chapter is part of chapter three in Hebrew. The ordinal distance between the names remains one. -/
theorem last (law : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (remember : law Catalog.moses Catalog.sinai Catalog.israel) :
    let west := [(Catalog.moses,4,4),(Catalog.elijah,4,5)]
    let east := [(Catalog.moses,3,22),(Catalog.elijah,3,23)]
    law east[0].1 Catalog.sinai Catalog.israel ∧ west.map Prod.fst = east.map Prod.fst ∧
    east[1].2.2 - east[0].2.2 = 1 ∧ west[1].2.2 - west[0].2.2 = 1 := by
  exact ⟨remember,by decide,by decide,by decide⟩

end Bible.MalachiNames
