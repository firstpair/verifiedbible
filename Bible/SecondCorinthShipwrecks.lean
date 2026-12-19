import Bible.Catalog
import Bible.ShipAccounts
import Bible.SeaPassages
import Bible.PaulJourneys

namespace Bible.SecondCorinthShipwrecks

/-! 2Co.11.25 | paul | Does the duration in the deep identify a particular wreck among the three?
The letter assigns three shipwrecks to Paul and reports a night and a day in the deep. The earlier sea proofs supply two different possible indices and rule out a fourth index within this total. If the whole interval is assigned to a single reported wreck, the bounds alone still do not select one. No assignment of the interval is asserted by the proof. -/
theorem interval (count : Talmud.Person → Nat)
    (report : count Catalog.paul = 3) :
    let fits := fun n => 1 ≤ n ∧ n ≤ count Catalog.paul
  (∃ a b, fits a ∧ fits b ∧ a ≠ b) ∧ ¬ fits 4 := by
  obtain ⟨a,b,lo,h,hi⟩ := ShipAccounts.wrecks count report
  have bound := (SeaPassages.wrecks _ report).2
  exact ⟨⟨a,b,⟨lo,by omega⟩,⟨by omega,hi⟩,Nat.ne_of_lt h⟩,fun f => bound f.2⟩

/-! 2Co.11.25 Act.27.6 Act.27.39 Act.27.40 Act.27.41 Act.27.42 Act.27.43 Act.27.44 | paul ship-wrecked | Can the number of wrecks identify the ship described in Acts?
Acts identifies a ship of Alexandria, describes its grounding and reports that the whole company reached land. The letter gives three wrecks without ship names. Consider assignments to three positions with the Acts ship in different positions or absent entirely. Each fits the numerical constraint. These are tests of the count alone, not reconstructions of the voyage. -/
theorem unnamed (number : Talmud.Person → Nat)
    (report : number Catalog.paul = 3) :
    let ship := some Catalog.«ship-wrecked»
  let models := [[ship,none,none],[none,ship,none],[none,none,ship],[none,none,none]]
  models.Nodup ∧ models.length = 4 ∧ (∀ xs ∈ models, xs.length = number Catalog.paul) ∧ (models.filter (fun xs => xs.contains ship)).length = 3 := by
  rw [report]
  decide

inductive Peril where
    | waters | robbers | ownNation | nations | city | wilderness | sea | falseBrethren
    deriving DecidableEq

open Peril

def perils := [waters,robbers,ownNation,nations,city,wilderness,sea,falseBrethren]

def onWater (p : Peril) : Bool := p == waters || p == sea

/-! 2Co.11.25 2Co.11.26 | paul gentile | How many of the eight descriptions of peril expressly mention water or sea?
Count the repeated phrases after the reference to frequent journeys. Waters appears first and sea seventh, with a separate reference to the Gentiles fourth. The two water expressions can be isolated in their original order. The count is of phrases, and a single danger might meet more than one description. -/
theorem perilsListed :
    perils.length = 8 ∧ perils.Nodup ∧ perils[3]? = some nations ∧ perils[6]? = some sea ∧ perils.filter onWater = [waters,sea] ∧ perils.countP (fun p => !onWater p) = 6 := by
  decide

/-! 2Co.11.25 2Co.11.26 2Co.11.27 | paul gentile | Can the catalog of dangers be exhausted by the wrecks?
Paul mentions the city as well as sea, waters and dangers from the Gentiles. Reuse the earlier distinction between a city danger and a wreck. As soon as one reported danger is outside the wrecks, a classification of all his dangers as wrecks fails. This leaves the causes and locations of his particular wrecks unspecified. -/
theorem cityDanger (danger wreck : Talmud.Person → Nat → Prop)
    (fromGroup : Catalog.Entry → Nat → Prop)
    (cityEvent other : Nat)
    (cityCase : danger Catalog.paul cityEvent)
    (noWreck : ¬ wreck Catalog.paul cityEvent)
    (another : danger Catalog.paul other ∧ fromGroup Catalog.gentile other) :
    fromGroup Catalog.gentile other ∧ ¬ (∀ e, danger Catalog.paul e ↔ wreck Catalog.paul e) := by
  exact ⟨another.2,PaulJourneys.perils (danger Catalog.paul) (wreck Catalog.paul) cityEvent cityCase noWreck⟩

/-! 2Co.11.25 2Co.11.26 2Co.11.27 2Co.11.28 | paul | Does the reported time in the deep give a frequency for every other hardship?
The night and day in the sea has a duration. The following list gives hunger and thirst alongside frequent watchings and fastings. Daily is explicitly applied to concern for the churches. Modeling one recorded period of thirst and daily concern over two days shows why the frequency of the last item cannot simply be transferred to each earlier one. -/
theorem dailyCare (thirst care : Talmud.Person → Nat → Prop)
    (daily : ∀ d, care Catalog.paul d)
    (episode : thirst Catalog.paul 0)
    (gap : ¬ thirst Catalog.paul 1) :
    care Catalog.paul 0 ∧ care Catalog.paul 1 ∧ thirst Catalog.paul 0 ∧ ¬ (∀ d, care Catalog.paul d → thirst Catalog.paul d) := by
  exact ⟨daily _,daily _,episode,fun h => gap (h _ (daily 1))⟩

/-! 2Co.11.28 2Co.11.29 2Co.11.30 2Co.11.31 | jesus | How does the account turn from repeated dangers to the weakness of others?
After the daily care of all the churches Paul asks who is weak without his sharing the weakness. He resolves that any necessary boast will concern infirmity and calls the Father of Jesus to witness. If there is one weak member, the universal response has a concrete instance. It need not be another physical danger. -/
theorem solidarity (weak shares : Nat → Prop)
    (invokesFatherOf : Talmud.Person → Prop)
    (question : ∀ n, weak n → shares n)
    (member : ∃ n, weak n)
    (witness : invokesFatherOf Catalog.jesus) :
    invokesFatherOf Catalog.jesus ∧ ∃ n, weak n ∧ shares n := by
  obtain ⟨n,w⟩ := member
  exact ⟨witness,n,w,question _ w⟩

/-! 2Co.11.32 2Co.11.33 Act.9.23 Act.9.24 Act.9.25 | governor-damascus aretas damascenes-nt damascus paul | Why does a guard at Damascus fail to guarantee capture?
Paul names the governor under King Aretas and the city of the Damascenes. Acts describes a watch at the gates. The letter specifies a window and basket, and both accounts mention the wall. In a model where every guarded gate blocks escape through it, the successful route must lie outside those gates. Neither account calls the basket a boat. -/
theorem basket (serves : Talmud.Person → Talmud.Person → Prop)
    (cityOf : Catalog.Entry → Catalog.Entry)
    (guards : Talmud.Person → Catalog.Entry → Prop)
    (gate : Nat → Prop)
    (escapedBy : Talmud.Person → Nat → Prop)
    (window : Nat)
    (office : serves Catalog.«governor-damascus» Catalog.aretas)
    (place : cityOf Catalog.«damascenes-nt» = Catalog.damascus)
    (watch : guards Catalog.«governor-damascus» Catalog.damascus)
    (limit : ∀ w, gate w → ¬ escapedBy Catalog.paul w)
    (escape : escapedBy Catalog.paul window) :
    serves Catalog.«governor-damascus» Catalog.aretas ∧ guards Catalog.«governor-damascus» (cityOf Catalog.«damascenes-nt») ∧ ¬ gate window := by
  rw [place]
  exact ⟨office,watch,fun g => limit _ g escape⟩

end Bible.SecondCorinthShipwrecks
