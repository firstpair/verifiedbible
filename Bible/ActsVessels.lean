import Bible.Catalog
import Bible.VoyageToRome

namespace Bible.ActsVessels

/-! Act.27.1 Act.27.2 Act.27.3 | julius band-augusta voyage-prisoners paul italy sidon ship-adramyttium adramyttium aristarchus thessalonica macedonia asia | What distinguishes the centurion’s unit from the group entrusted to him?
Paul and other prisoners are given into the custody of Julius of the band Augusta for the journey to Italy. Aristarchus of Thessalonica in Macedonia accompanies them on a ship of Adrumetum bound along Asia. Permission at Sidon is an act of the officer in charge. The text does not place Aristarchus in either the unit or the prisoner list by name. -/
theorem manifest (unit : Talmud.Person → Catalog.Entry)
    (guards permits : Talmud.Person → Catalog.Entry → Prop)
    (aboard : Talmud.Person → Catalog.Entry → Prop)
    (origin home : Catalog.Entry → Catalog.Entry)
    (purpose : Talmud.Person → Catalog.Entry)
    (officer : unit Catalog.julius = Catalog.«band-augusta» ∧ guards Catalog.julius Catalog.«voyage-prisoners»)
    (task : purpose Catalog.paul = Catalog.italy ∧ permits Catalog.julius Catalog.sidon)
    (ship : home Catalog.«ship-adramyttium» = Catalog.adramyttium ∧ aboard Catalog.paul Catalog.«ship-adramyttium»)
    (company : aboard Catalog.aristarchus Catalog.«ship-adramyttium» ∧ origin Catalog.thessalonica = Catalog.macedonia)
    (coast : Catalog.Entry)
    (course : coast = Catalog.asia) :
    unit Catalog.julius ≠ Catalog.«voyage-prisoners» ∧ guards Catalog.julius Catalog.«voyage-prisoners» ∧ purpose Catalog.paul = Catalog.italy ∧ permits Catalog.julius Catalog.sidon ∧ coast = Catalog.asia ∧ origin Catalog.thessalonica = Catalog.macedonia ∧ ∃ v, home v = Catalog.adramyttium ∧ aboard Catalog.paul v ∧ aboard Catalog.aristarchus v := by
  rw [officer.1]
  exact ⟨by decide,officer.2,task.1,task.2,course,company.2,Catalog.«ship-adramyttium»,ship.1,ship.2,company.1⟩

/-! Act.27.2 Act.27.3 Act.27.4 Act.27.5 Act.27.6 | ship-adramyttium adramyttium ship-wrecked alexandria italy myra lycia julius sidon cyprus cilicia pamphylia | Where do the two ships’ entries meet?
The ship from Adrumetum puts in at Sidon, sails under Cyprus in contrary winds and crosses the sea of Cilicia and Pamphylia. At the port in Lycia Julius moves the party to a ship of Alexandria bound for Italy. Applying the earlier transfer proof to the two vessel keys separates their home ports from the point of transfer. -/
theorem change (home bound finish start region : Catalog.Entry → Catalog.Entry)
    (transfersAt : Talmud.Person → Catalog.Entry)
    (a : home Catalog.«ship-adramyttium» = Catalog.adramyttium)
    (b : home Catalog.«ship-wrecked» = Catalog.alexandria)
    (destination : bound Catalog.«ship-wrecked» = Catalog.italy)
    (handover : finish Catalog.«ship-adramyttium» = Catalog.myra ∧ start Catalog.«ship-wrecked» = Catalog.myra)
    (port : region Catalog.myra = Catalog.lycia ∧ transfersAt Catalog.julius = Catalog.myra) :
    let approach := [Catalog.sidon,Catalog.cyprus,Catalog.cilicia,Catalog.pamphylia,Catalog.myra]
  approach.getLast? = some (transfersAt Catalog.julius) ∧ finish Catalog.«ship-adramyttium» = start Catalog.«ship-wrecked» ∧ region (start Catalog.«ship-wrecked») = Catalog.lycia ∧ Catalog.«ship-adramyttium» ≠ Catalog.«ship-wrecked» ∧ home Catalog.«ship-wrecked» ≠ bound Catalog.«ship-wrecked» := by
  rw [port.2,handover.1,handover.2]
  exact ⟨rfl,rfl,port.1,VoyageToRome.transfer _ home bound _ _ destination a b⟩

/-! Act.27.7 Act.27.8 Act.27.9 Act.27.10 Act.27.11 Act.27.12 | pilot-alexandria ship-wrecked master-alexandria julius paul fair-havens phoenix cnidus caphtor salmone lasea | Whose assessment does Julius prefer in the debate on wintering?
Progress is slow past Gnidus, then along Crete near Salmone to Good-havens by Thalassa. With the fast past, Paul warns of loss. Julius gives greater weight to the pilot and master of the Alexandrian ship. The majority favours Phenice in Crete as winter harbour. The two officers have separate roles and the intended haven differs from the present one. -/
theorem officers (servesOn : Talmud.Person → Catalog.Entry)
    (creditsOver : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (current intended : Catalog.Entry)
    (officers : servesOn Catalog.«pilot-alexandria» = Catalog.«ship-wrecked» ∧ servesOn Catalog.«master-alexandria» = Catalog.«ship-wrecked»)
    (judgment : creditsOver Catalog.julius Catalog.«pilot-alexandria» Catalog.paul ∧ creditsOver Catalog.julius Catalog.«master-alexandria» Catalog.paul)
    (harbours : current = Catalog.«fair-havens» ∧ intended = Catalog.phoenix) :
    let coast := [Catalog.cnidus,Catalog.caphtor,Catalog.salmone,Catalog.«fair-havens»]
  coast.getLast? = some current ∧ Catalog.lasea ∉ coast ∧ current ≠ intended ∧ servesOn Catalog.«pilot-alexandria» = servesOn Catalog.«master-alexandria» ∧ Catalog.«pilot-alexandria» ≠ Catalog.«master-alexandria» ∧ creditsOver Catalog.julius Catalog.«pilot-alexandria» Catalog.paul ∧ creditsOver Catalog.julius Catalog.«master-alexandria» Catalog.paul := by
  have distinct := VoyageToRome.winter _ _ harbours.1 harbours.2
  rw [harbours.1] at distinct ⊢
  exact ⟨rfl,by decide,distinct,officers.1.trans officers.2.symm,by decide,judgment⟩

/-! Act.27.12 Act.27.13 Act.27.14 Act.27.15 Act.20.13 Act.20.14 | ship-wrecked caphtor wind-euroaquilo asson-crete assos | Does the south wind guarantee reaching the intended winter harbour?
In the Cretan passage the English reading prints Asson. Earlier Paul boarded at Assos. Keeping those entries distinct, the crew first take a gentle south wind as a sign that the plan will work. Euroaquilo then catches the Alexandrian ship and the party lets it drive. An initial favourable wind does not entail continuing control. -/
theorem windShift (leavesNear drivenBy : Catalog.Entry → Catalog.Entry)
    (gentleAtStart holdsCourse : Catalog.Entry → Prop)
    (coast : leavesNear Catalog.«ship-wrecked» = Catalog.caphtor)
    (initial : gentleAtStart Catalog.«ship-wrecked»)
    (storm : drivenBy Catalog.«ship-wrecked» = Catalog.«wind-euroaquilo» ∧ ¬ holdsCourse Catalog.«ship-wrecked») :
    Catalog.«asson-crete» ≠ Catalog.assos ∧ leavesNear Catalog.«ship-wrecked» = Catalog.caphtor ∧ drivenBy Catalog.«ship-wrecked» = Catalog.«wind-euroaquilo» ∧ ¬ ∀ s, gentleAtStart s → holdsCourse s := by
  exact ⟨by decide,coast,storm.1,fun h => storm.2 (h _ initial)⟩

/-! Act.27.16 Act.27.17 Act.27.18 Act.27.19 Act.27.20 | boat-alexandria cauda ship-wrecked syrtis | Which object is taken up and which is undergirded?
In the shelter of Cauda the party struggles to secure the boat. After taking it up they undergird the ship and lower the sail yard for fear of the quicksands. The next day they lighten the ship and on the third throw out gear. Sun and stars are lost to view. The boat recovered here can later be lowered while the ship continues to carry the party. -/
theorem boatAndShip (recoveredAt carriedBy : Catalog.Entry → Catalog.Entry)
    (secured undergirded : Catalog.Entry → Nat)
    (fears : Catalog.Entry → Catalog.Entry → Prop)
    (place : recoveredAt Catalog.«boat-alexandria» = Catalog.cauda)
    (relation : carriedBy Catalog.«boat-alexandria» = Catalog.«ship-wrecked»)
    (order : secured Catalog.«boat-alexandria» < undergirded Catalog.«ship-wrecked»)
    (risk : fears Catalog.«ship-wrecked» Catalog.syrtis) :
    recoveredAt Catalog.«boat-alexandria» = Catalog.cauda ∧ carriedBy Catalog.«boat-alexandria» ≠ Catalog.«boat-alexandria» ∧ secured Catalog.«boat-alexandria» < undergirded (carriedBy Catalog.«boat-alexandria») ∧ fears (carriedBy Catalog.«boat-alexandria») Catalog.syrtis := by
  rw [relation]
  exact ⟨place,by decide,order,risk⟩

/-! Act.27.20 Act.27.21 Act.27.22 Act.27.23 Act.27.24 Act.27.25 Act.27.26 | paul caphtor caesar ship-wrecked | Does the promise of safety extend to the hull?
With hope of survival gone Paul recalls the departure from Crete and speaks of an angel’s message. He must stand before Caesar. All sailing with him are given to him and he expects to reach an island, yet the ship is to be lost. The claims have different subjects. A ship carrying only survivors may itself be lost. -/
theorem persons (fromRegion appearsBefore : Talmud.Person → Catalog.Entry → Prop)
    (aboard : Talmud.Person → Catalog.Entry → Prop)
    (survives : Talmud.Person → Prop)
    (lost : Catalog.Entry → Prop)
    (journey : fromRegion Catalog.paul Catalog.caphtor ∧ appearsBefore Catalog.paul Catalog.caesar)
    (company : aboard Catalog.paul Catalog.«ship-wrecked»)
    (promise : ∀ p, aboard p Catalog.«ship-wrecked» → survives p)
    (ship : lost Catalog.«ship-wrecked») :
    fromRegion Catalog.paul Catalog.caphtor ∧ appearsBefore Catalog.paul Catalog.caesar ∧ survives Catalog.paul ∧ ∃ s, lost s ∧ (∃ p, aboard p s) ∧ ∀ p, aboard p s → survives p := by
  exact ⟨journey.1,journey.2,promise _ company,Catalog.«ship-wrecked»,ship,⟨Catalog.paul,company⟩,promise⟩

/-! Act.27.27 Act.27.28 Act.27.29 | voyage-crew ship-wrecked adriatic-sea | Which measurement precedes the four stern anchors?
On the fourteenth night in Adria the sailors sense land. The soundings decrease from twenty to fifteen fathoms. Four anchors are cast from the stern out of fear of rough ground. The difference is a quarter of the first sounding. These numbers give no distance to shore or rate of advance. -/
theorem stern (depth : Catalog.Entry → Nat → Nat)
    (worksOn : Catalog.Entry → Catalog.Entry)
    (sternAnchors : Catalog.Entry → Nat)
    (crew : worksOn Catalog.«voyage-crew» = Catalog.«ship-wrecked»)
    (first : depth Catalog.«adriatic-sea» 1 = 20)
    (next : depth Catalog.«adriatic-sea» 2 = 15)
    (anchors : sternAnchors Catalog.«ship-wrecked» = 4) :
    depth Catalog.«adriatic-sea» 2 < depth Catalog.«adriatic-sea» 1 ∧ 4 * (depth Catalog.«adriatic-sea» 1 - depth Catalog.«adriatic-sea» 2) = depth Catalog.«adriatic-sea» 1 ∧ sternAnchors (worksOn Catalog.«voyage-crew») = 4 := by
  have h := VoyageToRome.soundings depth first next
  rw [crew]
  exact ⟨h.1,by omega,anchors⟩

/-! Act.27.16 Act.27.17 Act.27.29 Act.27.30 Act.27.31 Act.27.32 | voyage-crew boat-alexandria paul julius ship-wrecked voyage-soldiers | Does cutting the ropes by itself prove everyone will survive?
The sailors lower the boat under pretence of laying anchors from the bow. Paul tells Julius and the soldiers that the sailors must remain aboard for the others to be saved. The soldiers cut the boat loose. Taking remaining aboard as necessary gives the implication from safety to staying. Cutting off that means of escape does not supply a converse. -/
theorem boatRopes (lowered cuts : Catalog.Entry → Catalog.Entry → Prop)
    (warns : Talmud.Person → Talmud.Person → Prop)
    (staysOn : Catalog.Entry → Catalog.Entry → Prop)
    (safe : Prop)
    (attempt : lowered Catalog.«voyage-crew» Catalog.«boat-alexandria»)
    (advice : warns Catalog.paul Catalog.julius)
    (necessary : ¬ staysOn Catalog.«voyage-crew» Catalog.«ship-wrecked» → ¬ safe)
    (response : cuts Catalog.«voyage-soldiers» Catalog.«boat-alexandria») :
    lowered Catalog.«voyage-crew» Catalog.«boat-alexandria» ∧ warns Catalog.paul Catalog.julius ∧ cuts Catalog.«voyage-soldiers» Catalog.«boat-alexandria» ∧ (safe → staysOn Catalog.«voyage-crew» Catalog.«ship-wrecked») ∧ ¬ (∀ stay saved : Prop, (¬ stay → ¬ saved) → stay → saved) := by
  refine ⟨attempt,advice,response,by grind,?_⟩
  intro h
  exact h True False (fun _ x => x) trivial

/-! Act.27.33 Act.27.34 Act.27.35 Act.27.36 Act.27.37 Act.27.38 | paul ship-wrecked | How does the count of people relate to the last lightening of the ship?
Near daybreak Paul speaks of the fourteenth day, gives thanks, breaks bread and begins to eat. The others also eat. The narrator gives two hundred threescore and sixteen people aboard. The wheat goes into the sea after the meal. This is an order of events and a count of persons, without a stated number of loaves. -/
theorem bread (day bread : Talmud.Person → Nat)
    (meal wheat persons : Catalog.Entry → Nat)
    (appeal : day Catalog.paul = 14)
    (exampleSet : bread Catalog.paul < meal Catalog.«ship-wrecked»)
    (afterward : meal Catalog.«ship-wrecked» < wheat Catalog.«ship-wrecked»)
    (count : persons Catalog.«ship-wrecked» = 200 + 3 * 20 + 16) :
    day Catalog.paul = 14 ∧ persons Catalog.«ship-wrecked» = 276 ∧ bread Catalog.paul < wheat Catalog.«ship-wrecked» := by
  exact ⟨appeal,by omega,by omega⟩

/-! Act.27.39 Act.27.40 Act.27.41 | ship-wrecked | What do the travellers know when they steer for the creek?
At daylight they see a creek with a shore but cannot identify the land. They take up the anchors, release the rudder bands and hoist the mainsail. The ship grounds where two seas meet. Its bow sticks fast while the stern breaks up. The ship can have a fixed bow without an intact stern. Recognition of the island comes later. -/
theorem grounding (known seesCreek bowFixed sternIntact : Catalog.Entry → Prop)
    (view : seesCreek Catalog.«ship-wrecked» ∧ ¬ known Catalog.«ship-wrecked»)
    (damage : bowFixed Catalog.«ship-wrecked» ∧ ¬ sternIntact Catalog.«ship-wrecked») :
    ¬ (∀ s, seesCreek s → known s) ∧ ¬ (∀ s, bowFixed s → sternIntact s) := by
  grind

/-! Act.27.1 Act.27.42 Act.27.43 | paul voyage-prisoners voyage-soldiers julius | Why does the soldiers’ proposal conflict with the centurion’s intention?
The soldiers propose killing the prisoners to prevent escape by swimming. Julius wants to save Paul and forbids the plan. Since Paul belongs to the prisoner group, the earlier veto argument applies to this group as indexed, regardless of the number of prisoners aboard. -/
theorem prisoners (inGroup : Talmud.Person → Catalog.Entry → Prop)
    (proposes : Catalog.Entry → Catalog.Entry → Prop)
    (kills : Talmud.Person → Talmud.Person → Prop)
    (held : inGroup Catalog.paul Catalog.«voyage-prisoners»)
    (plan : proposes Catalog.«voyage-soldiers» Catalog.«voyage-prisoners»)
    (protection : ¬ kills Catalog.julius Catalog.paul) :
    proposes Catalog.«voyage-soldiers» Catalog.«voyage-prisoners» ∧ ¬ ∀ p, inGroup p Catalog.«voyage-prisoners» → kills Catalog.julius p := by
  exact ⟨plan,VoyageToRome.veto (fun p => inGroup p Catalog.«voyage-prisoners») kills held protection⟩

/-! Act.27.37 Act.27.41 Act.27.42 Act.27.43 Act.27.44 | julius voyage-soldiers ship-wrecked | Do the means of reaching land account for everyone exactly once?
Julius orders swimmers to go first. The rest are conveyed on boards or other parts of the ship. Under a partition by principal means of escape, the two categories of support together account for everyone left after the swimmers. The report that all reach land fixes the number lost even though no size is stated for any group. -/
theorem wreckage (orders : Talmud.Person → Catalog.Entry → Prop)
    (aboard : Catalog.Entry → Nat)
    (swimmers boards other lost : Nat)
    (order : orders Catalog.julius Catalog.«voyage-soldiers»)
    (manifest : aboard Catalog.«ship-wrecked» = 276)
    (partition : swimmers + (boards + other) + lost = aboard Catalog.«ship-wrecked»)
    (arrival : swimmers + (boards + other) = aboard Catalog.«ship-wrecked») :
    orders Catalog.julius Catalog.«voyage-soldiers» ∧ lost = 0 ∧ boards + other = 276 - swimmers ∧ swimmers ≤ 276 := by
  exact ⟨order,by omega,VoyageToRome.survivors swimmers (boards + other) (arrival.trans manifest)⟩

/-! Act.27.2 Act.27.3 Act.27.4 Act.27.5 Act.27.6 Act.27.41 Act.27.42 Act.27.43 Act.27.44 Act.28.1 Act.28.11 Act.28.12 Act.28.13 | ship-adramyttium adramyttium ship-wrecked alexandria ship-castors malta | How many different ships carry the party across the transfer and the wreck?
The ship of Adrumetum is left at the transfer in Lycia. The next vessel, from Alexandria, runs aground and breaks up. The ship with the sign of the Castors, also Alexandrian, winters on Malta and sails on. Applying the replacement argument with these particular ships gives the same home port for the last two and distinct vessels. Counting distinct vessel keys gives three. The small boat is carried aboard and excluded from this list. -/
theorem threeShips (home wintered : Catalog.Entry → Catalog.Entry)
    (canSail : Catalog.Entry → Prop)
    (first : home Catalog.«ship-adramyttium» = Catalog.adramyttium)
    (second : home Catalog.«ship-wrecked» = Catalog.alexandria)
    (third : home Catalog.«ship-castors» = Catalog.alexandria)
    (island : wintered Catalog.«ship-castors» = Catalog.malta)
    (loss : ¬ canSail Catalog.«ship-wrecked»)
    (departure : canSail Catalog.«ship-castors») :
    let vessels := [Catalog.«ship-adramyttium»,Catalog.«ship-wrecked»,Catalog.«ship-castors»]
  vessels.Nodup ∧ vessels.length = 3 ∧ home Catalog.«ship-adramyttium» ≠ home Catalog.«ship-wrecked» ∧ wintered Catalog.«ship-castors» = Catalog.malta ∧ home Catalog.«ship-wrecked» = home Catalog.«ship-castors» ∧ Catalog.«ship-wrecked» ≠ Catalog.«ship-castors» := by
  refine ⟨by decide,rfl,?_,island,VoyageToRome.replacement _ home canSail _ _ second third loss departure⟩
  rw [first,second]
  decide

end Bible.ActsVessels
