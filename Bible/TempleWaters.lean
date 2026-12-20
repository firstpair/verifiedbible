import Bible.Catalog
import Bible.ShipNames
import Bible.FourRivers
import Bible.TempleSea

namespace Bible.TempleWaters

/-! 2Ch.32.30 2Ch.33.14 1Ki.1.33 1Ki.1.38 1Ki.1.45 Gen.2.13 Sir.24.37 | solomon gihon-spring hezekiah manasseh-h4519h gihon | Does the common spelling put Solomon’s anointing on a river in the Eden list?
The Hebrew name is shared. The Jerusalem spring is the destination in Kings, the diverted source under Ezechias and the landmark beside the wall of Manasses. The Eden key shared with Sirach occurs in both river lists. The Jerusalem key occurs in neither. -/
theorem gihon (anointed source landmark : Talmud.Person → Catalog.Entry)
    (a : anointed Catalog.solomon = Catalog.«gihon-spring»)
    (b : source Catalog.hezekiah = Catalog.«gihon-spring» ∧ landmark Catalog.«manasseh-h4519h» = Catalog.«gihon-spring») :
    anointed Catalog.solomon = source Catalog.hezekiah ∧ source Catalog.hezekiah = landmark Catalog.«manasseh-h4519h» ∧
    Catalog.gihon ∈ FourRivers.genesis ∧ Catalog.gihon ∈ FourRivers.sirach ∧
    source Catalog.hezekiah ∉ FourRivers.genesis ++ FourRivers.sirach := by
  rw [a,b.1,b.2]
  decide

/-! 2Ch.32.2 2Ch.32.3 2Ch.32.4 2Ch.32.5 2Ch.32.30 2Ki.20.20 | hezekiah gihon-spring david jerusalem assyria | Can blocking the water outside and bringing water into the city describe the same defence?
Chronicles gives the aim of denying abundant water to the Assyrians and describes the diversion toward the west of David’s city. Kings describes a pool and conduit. Distinct endpoints allow denial outside and supply inside for a single source. The proof assumes that the diversion supplied the city. -/
theorem waterworks (spring : Talmud.Person → Catalog.Entry)
    (city : Talmud.Person → Catalog.Entry)
    (available : Catalog.Entry → Catalog.Entry → Prop)
    (tunnel : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (a : spring Catalog.hezekiah = Catalog.«gihon-spring» ∧ city Catalog.david = Catalog.jerusalem)
    (b : tunnel Catalog.hezekiah Catalog.«gihon-spring» Catalog.jerusalem)
    (c : ¬ available Catalog.«gihon-spring» Catalog.assyria)
    (supplies : ∀ source target, tunnel Catalog.hezekiah source target → available source target) :
    let source := spring Catalog.hezekiah
    available source (city Catalog.david) ∧ ¬ available source Catalog.assyria ∧
    ¬ ∀ endpoint, available source endpoint ↔ available source (city Catalog.david) := by
  dsimp only
  rw [a.1,a.2]
  have h := supplies _ _ b
  exact ⟨h,c,fun all => c ((all _).mpr h)⟩

/-! 2Ch.2.11 2Ch.2.15 2Ch.2.16 1Ki.5.8 1Ki.5.9 1Ki.5.10 Ezr.3.7 Ezr.3.8 | hiram lebanon solomon joppa jerusalem cyrus | Which port is shared by the transports for the two building projects?
Kings leaves the landing place to Solomon. On reading the promise in Chronicles as that delivery, Joppe is the designated port. The later order of Cyrus again names the sea route from Libanus to Joppe. The inland leg in Chronicles ends in Jerusalem. -/
theorem timber (designates : Talmud.Person → Catalog.Entry)
    (lands : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (inland : Catalog.Entry → Catalog.Entry)
    (kings : lands Catalog.hiram Catalog.lebanon = designates Catalog.solomon)
    (promise : lands Catalog.hiram Catalog.lebanon = Catalog.joppa ∧ inland Catalog.joppa = Catalog.jerusalem)
    (returning : lands Catalog.cyrus Catalog.lebanon = Catalog.joppa) :
    designates Catalog.solomon = Catalog.joppa ∧ lands Catalog.cyrus Catalog.lebanon = designates Catalog.solomon ∧
    inland (designates Catalog.solomon) = Catalog.jerusalem ∧
    (∀ port, port ≠ Catalog.joppa → lands Catalog.hiram Catalog.lebanon ≠ port) := by
  have place := kings.symm.trans promise.1
  exact ⟨place,returning.trans place.symm,place.symm ▸ promise.2,
    fun p hp => ShipNames.timber designates lands kings p (place.symm ▸ hp)⟩

/-! 2Ch.2.10 2Ch.2.11 2Ch.2.15 2Ch.2.16 1Ki.5.9 1Ki.5.10 1Ki.5.11 | solomon hiram | How do the provisions for Hiram’s house compare with those for the woodcutters?
The Douay household allowance in Kings is annual. Chronicles lists the woodcutters’ provisions. Both wheat numerals are 20,000, while the oil numerals differ by a factor of a thousand. The arithmetic compares the written figures without equating recipients, intervals or units. -/
theorem oil (house workers : Talmud.Person → Nat × Nat)
    (recipient : Talmud.Person → Talmud.Person)
    (a : recipient Catalog.solomon = Catalog.hiram ∧ house Catalog.hiram = (20000,20))
    (b : workers Catalog.hiram = (20000,20000)) :
    let payee := recipient Catalog.solomon
    (house payee).1 = (workers payee).1 ∧ (workers payee).2 = 1000 * (house payee).2 ∧
    house payee ≠ workers payee := by
  dsimp only
  rw [a.1,a.2,b]
  decide

/-! 2Ch.4.5 2Ch.4.6 2Ch.4.10 2Ch.4.14 2Ch.4.15 1Ki.7.26 1Ki.7.38 1Ki.7.39 | temple-lavers molten-sea | How large are all ten lavers compared with the Sea in Kings?
Keep the ten lavers for washing offerings distinct from the Sea for the priests. In Douay Kings ten times four gives 40 bates, a fiftieth of the Sea. At the forty of the Latin and Hebrew, ten give 400, a fifth of the same figure. This comparison uses the Kings capacity in both calculations. -/
theorem lavers (count douay latin hebrew : Catalog.Entry → Nat)
    (wash : Catalog.Entry → String)
    (a : count Catalog.«temple-lavers» = 5 + 5 ∧ douay Catalog.«molten-sea» = TempleSea.kings.units)
    (b : douay Catalog.«temple-lavers» = 4 ∧ latin Catalog.«temple-lavers» = 40 ∧ hebrew Catalog.«temple-lavers» = 40)
    (c : wash Catalog.«molten-sea» = "priests" ∧ wash Catalog.«temple-lavers» = "offerings") :
    let n := count Catalog.«temple-lavers»
    wash Catalog.«molten-sea» ≠ wash Catalog.«temple-lavers» ∧ latin Catalog.«temple-lavers» = hebrew Catalog.«temple-lavers» ∧
    50 * (n * douay Catalog.«temple-lavers») = douay Catalog.«molten-sea» ∧
    5 * (n * hebrew Catalog.«temple-lavers») = douay Catalog.«molten-sea» := by
  rw [a.1,a.2,b.1,b.2.1,b.2.2,c.1,c.2]
  decide

/-! 2Ch.20.35 2Ch.20.36 2Ch.20.37 1Ki.22.49 1Ki.22.50 | jehoshaphat ezion-geber ophir tarshish | What is common to the two reports of Josaphat’s failed expedition?
Douay Kings describes an intended voyage to Ophir and ships broken at Asiongaber. Chronicles describes building at Asiongaber for Tharsis. The yard and the reported site of the loss agree. The stated destinations differ, and neither account reports a completed voyage. -/
theorem shipyard (yard broken kings chronicles : Talmud.Person → Catalog.Entry)
    (arrived : Talmud.Person → Catalog.Entry → Prop)
    (a : yard Catalog.jehoshaphat = Catalog.«ezion-geber» ∧ broken Catalog.jehoshaphat = Catalog.«ezion-geber»)
    (b : kings Catalog.jehoshaphat = Catalog.ophir ∧ chronicles Catalog.jehoshaphat = Catalog.tarshish)
    (c : ¬ arrived Catalog.jehoshaphat Catalog.ophir ∧ ¬ arrived Catalog.jehoshaphat Catalog.tarshish) :
    let ports := [kings Catalog.jehoshaphat,chronicles Catalog.jehoshaphat]
    yard Catalog.jehoshaphat = broken Catalog.jehoshaphat ∧ yard Catalog.jehoshaphat ∉ ports ∧ ports.Nodup ∧
    ∀ port ∈ ports, ¬ arrived Catalog.jehoshaphat port := by
  rw [a.1,a.2,b.1,b.2]
  exact ⟨rfl,by decide,by decide,by simpa using c⟩

end Bible.TempleWaters
