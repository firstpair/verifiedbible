import Bible.Catalog

namespace Bible.VoyageToRome

/-! Act.27.1 Act.27.2 Act.27.3 | julius paul sidon italy | Who grants the prisoner leave at Sidon?
Julius receives Paul for the journey to Italy and lets him visit friends at Sidon. The same custodian appears in the transfer and the permission. -/
theorem custody (guards : Talmud.Person → Talmud.Person → Prop)
    (permits : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (transfer : guards Catalog.julius Catalog.paul)
    (leave : permits Catalog.julius Catalog.paul Catalog.sidon) :
    ∃ officer, guards officer Catalog.paul ∧ permits officer Catalog.paul Catalog.sidon := by
  exact ⟨Catalog.julius, transfer, leave⟩

/-! Act.27.2 | aristarchus macedonia thessalonica adramyttium asia | Whose origin is given, and whose course?
The Macedonian Aristarchus is from Thessalonica. The vessel is of Adrumetum and the proposed course follows the coast of Asia. The three geographical labels occupy different roles. -/
theorem origins (fromCity : Talmud.Person → Catalog.Entry)
    (home : fromCity Catalog.aristarchus = Catalog.thessalonica) :
    fromCity Catalog.aristarchus ≠ Catalog.adramyttium ∧
    fromCity Catalog.aristarchus ≠ Catalog.asia ∧ Catalog.thessalonica ≠ Catalog.macedonia := by
  rw [home]
  decide

/-! Act.27.3 Act.27.4 Act.27.5 | sidon cyprus cilicia pamphylia myra | What lies between Sidon and the transfer?
The narrative passes under Cyprus and crosses the sea of Cilicia and Pamphylia. The list distinguishes intervening geographical references from the two endpoints without counting them as port calls. -/
theorem seaLeg :
    ([Catalog.sidon, Catalog.cyprus, Catalog.cilicia, Catalog.pamphylia, Catalog.myra].drop 1).take 3 =
      [Catalog.cyprus, Catalog.cilicia, Catalog.pamphylia] := by
  rfl

/-! Act.14.6 Act.27.5 | myra lystra lycia lystra-douay | Do the two English occurrences of Lystra require the same city?
The English reading in Acts 27 locates the port in Lycia. Greek has Myra there. The directory uses separate keys for the Lycia stop and the city of Acts 14, despite the matching English form. -/
theorem homonyms (label : Catalog.Entry → Catalog.Entry) (region : Catalog.Entry → Catalog.Entry)
    (port : region Catalog.myra = Catalog.lycia)
    (inLycia : label Catalog.myra = Catalog.«lystra-douay»)
    (inActsFourteen : label Catalog.lystra = Catalog.«lystra-douay») :
    label Catalog.myra = label Catalog.lystra ∧ Catalog.myra ≠ Catalog.lystra ∧
    region Catalog.myra = Catalog.lycia := by
  exact ⟨inLycia.trans inActsFourteen.symm, by decide, port⟩

/-! Act.27.2 Act.27.5 Act.27.6 | julius myra adramyttium alexandria italy | How do we distinguish the ships at the transfer?
With one home port for each ship, the ship of Adrumetum and the Alexandrian ship bound for Italy must be distinct. Myra is the transfer point. -/
theorem transfer (Ship : Type) (home destination : Ship → Catalog.Entry) (first second : Ship)
    (bound : destination second = Catalog.italy)
    (a : home first = Catalog.adramyttium) (b : home second = Catalog.alexandria) :
    first ≠ second ∧ home second ≠ destination second := by
  refine ⟨?_, by rw [b, bound]; decide⟩
  intro same
  have equal := a.symm.trans ((congrArg home same).trans b)
  exact (by decide : Catalog.adramyttium ≠ Catalog.alexandria) equal

/-! Act.27.7 Act.27.8 | cnidus salmone caphtor fair-havens lasea | Is the neighbouring city another stop in the account?
The account passes Gnidus and Salmone by Crete and reaches Good-havens. Thalassa is described as nearby. The list of sailing landmarks ends at the harbour and leaves the neighbouring city outside it. -/
theorem approach :
    [Catalog.cnidus, Catalog.caphtor, Catalog.salmone, Catalog.«fair-havens»].getLast? =
      some Catalog.«fair-havens» ∧
    Catalog.lasea ∉ [Catalog.cnidus, Catalog.caphtor, Catalog.salmone, Catalog.«fair-havens»] := by
  decide

/-! Act.27.8 Act.27.9 Act.27.10 Act.27.11 Act.27.12 Act.27.13 | paul julius fair-havens phoenix caphtor | Does the proposed winter harbour coincide with the one they leave?
The company leaves Good-havens hoping to reach Phenice. Distinguishing departure from intention supplies no evidence that the proposed destination was reached. -/
theorem winter (departure intended : Catalog.Entry)
    (fromHere : departure = Catalog.«fair-havens») (forThere : intended = Catalog.phoenix) :
    departure ≠ intended := by
  rw [fromHere, forThere]
  decide

/-! Act.27.16 Act.27.17 | cauda syrtis | Does fearing the quicksands put the ship there?
Cauda is the island under which the boat is secured. The shoal is a feared hazard. A model in which the vessel has passed the island and has yet to encounter the hazard fits both descriptions. -/
theorem hazard : ∃ passed feared : Catalog.Entry → Prop,
    passed Catalog.cauda ∧ feared Catalog.syrtis ∧ ¬passed Catalog.syrtis := by
  exact ⟨fun p => p = Catalog.cauda, fun p => p = Catalog.syrtis, rfl, rfl, by decide⟩

/-! Act.27.26 Act.27.27 Act.27.28 Act.27.29 | paul adriatic-sea | What did the second sounding in Adria establish?
A fall from twenty fathoms to fifteen gives five fathoms less water under the ship. Without the horizontal distance between soundings this calculation supplies no slope. -/
theorem soundings (depth : Catalog.Entry → Nat → Nat)
    (first : depth Catalog.«adriatic-sea» 1 = 20)
    (next : depth Catalog.«adriatic-sea» 2 = 15) :
    depth Catalog.«adriatic-sea» 2 < depth Catalog.«adriatic-sea» 1 ∧
    depth Catalog.«adriatic-sea» 1 - depth Catalog.«adriatic-sea» 2 = 5 := by
  rw [first, next]
  decide

/-! Act.27.31 Act.27.42 Act.27.43 | paul julius | Why does saving Paul preclude the soldiers’ proposal?
The proposal covers every prisoner. Paul is one of them, so Julius cannot both spare him and carry out the proposal in full. -/
theorem veto (prisoner : Talmud.Person → Prop) (kills : Talmud.Person → Talmud.Person → Prop)
    (held : prisoner Catalog.paul) (spared : ¬kills Catalog.julius Catalog.paul) :
    ¬(∀ p, prisoner p → kills Catalog.julius p) := by
  exact fun order => spared (order Catalog.paul held)

/-! Act.27.37 Act.27.43 Act.27.44 | paul julius | How many of the 276 had to rely on other means?
Partition the survivors into swimmers and the rest. Every person reaches land, so each extra swimmer reduces the remainder by one. The text leaves the split open. -/
theorem survivors (swimmers others : Nat) (allSafe : swimmers + others = 276) :
    others = 276 - swimmers ∧ swimmers ≤ 276 := by
  omega

/-! Act.27.26 Act.27.44 Act.28.1 | malta | When does the unnamed island acquire its name?
The island in the prediction is identified with the landing place, and the survivors learn that its name is Melita. The identification uses the later report. -/
theorem landfall (predicted landed : Catalog.Entry)
    (arrival : predicted = landed) (recognition : landed = Catalog.malta) :
    predicted = Catalog.malta := by
  exact arrival.trans recognition

/-! Act.28.7 Act.28.8 Act.28.9 Act.28.10 | publius paul malta | Is the man who offered hospitality the patient Paul visited?
Publius is the host. The patient is his father. Under the ordinary assumption that no one is his own father, their roles belong to different people. -/
theorem host (father : Talmud.Person → Talmud.Person) (patient : Talmud.Person)
    (kin : patient = father Catalog.publius) (distinct : ∀ p, father p ≠ p) :
    patient ≠ Catalog.publius := by
  rw [kin]
  exact distinct Catalog.publius

/-! Act.27.6 Act.27.41 Act.28.11 | alexandria malta | Does the Alexandrian origin identify a single ship?
The grounded vessel breaks up. The vessel with the sign of the Castors sailed after wintering on the island. If the broken ship could no longer sail, common origin cannot make the two vessels identical. -/
theorem replacement (Ship : Type) (home : Ship → Catalog.Entry)
    (sailsAgain : Ship → Prop) (wreck replacementShip : Ship)
    (first : home wreck = Catalog.alexandria) (second : home replacementShip = Catalog.alexandria)
    (lost : ¬sailsAgain wreck) (sailed : sailsAgain replacementShip) :
    home wreck = home replacementShip ∧ wreck ≠ replacementShip := by
  exact ⟨first.trans second.symm, fun same => lost (same.symm ▸ sailed)⟩

/-! Act.28.11 Act.28.12 Act.28.13 Act.28.14 | malta syracuse rhegium puteoli rome | Which two ports follow Syracuse before the road to Rome?
The vessel leaves Melita after three months and stays three days at Syracuse. Rhegium and Puteoli follow. The seven-day stay at Puteoli brings the two stated stays to ten days, excluding sailing time. -/
theorem ports (stay : Catalog.Entry → Nat)
    (first : stay Catalog.syracuse = 3) (last : stay Catalog.puteoli = 7) :
    [Catalog.malta, Catalog.syracuse, Catalog.rhegium, Catalog.puteoli].drop 2 =
    [Catalog.rhegium, Catalog.puteoli] ∧ stay Catalog.syracuse + stay Catalog.puteoli = 10 := by
  rw [first, last]
  decide

/-! Act.28.15 Act.28.16 | paul forum-of-appius three-taverns rome | Were the meeting places the final destination?
The brethren come from Rome to meet Paul at Appii Forum and the Three Taverns. Neither meeting place is the endpoint of the journey. -/
theorem greetings :
    Catalog.rome ∉ [Catalog.«forum-of-appius», Catalog.«three-taverns»] ∧
    Catalog.«forum-of-appius» ≠ Catalog.«three-taverns» := by
  decide

/-! Act.11.19 Act.15.3 Act.21.2 Act.27.12 | phenice phoenicia phoenix caphtor | Does the heading Phenice identify a unique destination?
Earlier journeys refer to the coastal region. The winter proposal names a harbour in Crete. On the two assignments used in the index, the spelling alone cannot distinguish the destinations. -/
theorem phenice (denotes : Catalog.Entry → Catalog.Entry → Prop)
    (region : denotes Catalog.phenice Catalog.phoenicia)
    (harbour : denotes Catalog.phenice Catalog.phoenix) :
    ¬(∀ x y, denotes Catalog.phenice x → denotes Catalog.phenice y → x = y) := by
  intro unique
  exact (by decide : Catalog.phoenicia ≠ Catalog.phoenix) (unique _ _ region harbour)

/-! Luk.2.1 Luk.3.1 Act.25.21 Act.27.24 | caesar augustus tiberius paul | Does Caesar alone identify the ruler in the promise to Paul?
Luke explicitly joins Caesar to Augustus and to Tiberius in different scenes. A single-valued identification based only on that title fails, so the voyage entry leaves the emperor unnamed. -/
theorem title (bears : Talmud.Person → Catalog.Entry → Prop)
    (decree : bears Catalog.augustus Catalog.caesar)
    (reign : bears Catalog.tiberius Catalog.caesar) :
    ¬(∀ p q, bears p Catalog.caesar → bears q Catalog.caesar → p = q) := by
  intro unique
  exact (by decide : Catalog.augustus ≠ Catalog.tiberius) (unique _ _ decree reign)

/-! Act.11.28 Act.18.2 Act.23.26 | claudius-douay claudius lysias felix | Is the author of the letter to Felix the emperor?
The heading Claudius covers the emperor and the commander Claudius Lysias. The two people are distinct directory entries even where the first name agrees. -/
theorem letter (name : Talmud.Person → Catalog.Entry)
    (emperor : name Catalog.claudius = Catalog.«claudius-douay»)
    (commander : name Catalog.lysias = Catalog.«claudius-douay») :
    name Catalog.claudius = name Catalog.lysias ∧ Catalog.claudius ≠ Catalog.lysias := by
  exact ⟨emperor.trans commander.symm, by decide⟩

end Bible.VoyageToRome
