import VerifiedTalmud.Flood
import VerifiedTalmud.KalVachomer
import VerifiedTalmud.ArkAtTheJordanAndThreeCarryings
import VerifiedTalmud.ArkAnimalEligibility
import VerifiedTalmud.WindInTheAccountOfJonah
import VerifiedTalmud.JonahAndTheThirdProphecy
import VerifiedTalmud.NoahAdditionalAnimals

namespace Bible.Agreements
open Talmud

-- The numerical assertions in Genesis leave the choice of calendar open.
def floodDate (origin month day : Nat) : Prop :=
  (origin = 1 ∨ origin = 7) ∧ month = origin + 1 ∧ day = 17

/-! Gen.7.11 | noah | Which day of the Flood is common to both calendars?
The second month is relative to a chosen year start. Restrict origins to the two reported readings, with Nisan numbered one. -/
theorem calendars (o m d : Nat) :
    floodDate o m d ↔ Flood.dated Catalog.«rabbi-yehoshua-b-hananyah» Catalog.noah o m d ∨
                       Flood.dated Person.eliezer Catalog.noah o m d := by
  rw [Flood.spring_reading, Flood.autumn_reading]
  unfold floodDate
  omega

def generation (birth age elapsed : Nat) :=
  age = 100 ∧ elapsed = 2 ∧ birth + age = 600 + elapsed

/-! Gen.7.6 Gen.11.10 | noah shem arpachshad | How old was Shem at the Flood?
Noah is six hundred at the Flood. Shem is a hundred two years later. Birth positions count whole years in Noah’s life, without assuming the order of the sons. -/
theorem age_at_flood (birth age elapsed : Nat) :
    generation birth age elapsed ↔
    Flood.ages Catalog.noah Catalog.shem Catalog.arpachshad birth elapsed age ∧
    birth = 502 ∧ 600 - birth = 98 := by
  constructor
  · intro h
    have shared : Flood.ages Catalog.noah Catalog.shem Catalog.arpachshad birth elapsed age :=
      ⟨rfl, rfl, rfl, h.2.1, h.1, h.2.2⟩
    exact ⟨shared, Flood.birth_position _ _ _ shared⟩
  · rintro ⟨⟨_, _, _, e, a, balance⟩, _⟩
    exact ⟨a, e, balance⟩

/-! Gen.7.2 | noah | How many candidates can be set aside while keeping seven?
Model one group of seven, leaving open how the pairs are counted. Start with enough eligible animals. -/
theorem spare_animals (n excluded extra : Nat) (enough : excluded + 7 ≤ n) :
    excluded + extra + 7 ≤ n ↔
    ArkAnimalEligibility.test Catalog.«rabbi-shmuel-b-nahmani» n (excluded + extra) := by
  have ok : ArkAnimalEligibility.test Catalog.«rabbi-shmuel-b-nahmani» n excluded :=
    ⟨rfl, by omega, by omega⟩
  rw [ArkAnimalEligibility.criterion n excluded extra ok]
  omega

/-! Gen.7.2 Gen.8.20 Gen.9.3 | noah | Does the common permission for food distinguish two groups?
In the Talmudic reading the clean animals are distinguished by eligibility for offerings. Hold the later permission for food fixed. -/
theorem offerings (a b : Bool) :
    a ≠ b ↔ NoahAdditionalAnimals.singledOut true a ≠ NoahAdditionalAnimals.singledOut true b :=
  (NoahAdditionalAnimals.difference a b).2.symm

/-! Num.12.14 Num.12.15 | miriam | When can Miriam rejoin the camp?
Compare the stated interval with both dayo calculations. Fourteen days belongs to the uncapped comparison in Bava Kamma. -/
theorem isolation (days : Nat) :
    days = 7 ↔ days = KalVachomer.sages KalVachomer.miriam ∧
               days = KalVachomer.tarfon KalVachomer.miriam := by
  obtain ⟨hs,ht⟩ := KalVachomer.miriam_seven_days
  rw [hs,ht]
  exact ⟨fun h => ⟨h,h⟩, And.left⟩

/-! Jos.3.11 Jos.3.13 Jos.6.12 1Ki.8.3 | jordan joshua jericho | How many occasions of priestly carrying are counted?
Count one occurrence at the Jordan, one at Jericho and one at the return of the ark. The restriction to these three episodes follows Sotah. -/
theorem three_carryings (n : Nat) :
    n = 3 ↔ n = ArkAtTheJordanAndThreeCarryings.priestsCarried 1 1 1 := by
  rw [(ArkAtTheJordanAndThreeCarryings.consequence 1 1 1).2 rfl rfl rfl]

/-! Jon.4.8 | jonah | Can even one other wind still be blowing?
The indices range over the other winds. Their silence is an interpretation in Gittin, additional to the description of the east wind. -/
theorem no_other_wind (w : Nat → Bool) :
    (¬ ∃ i, w i = true) ↔ WindInTheAccountOfJonah.silenced w :=
  ⟨(WindInTheAccountOfJonah.consequence w).2, (WindInTheAccountOfJonah.textualCase w).2⟩

/-! Jon.3.1 2Ki.14.25 | jonah nineveh | Does a second call about Nineveh exclude another subject?
Use Ravina’s subject restriction in Yevamot. A third call is allowed on a different subject. -/
theorem third_call (aboutNineveh : Bool) :
    aboutNineveh = false ↔ JonahAndTheThirdProphecy.spokeAbout 3 aboutNineveh = true := by
  cases aboutNineveh
  · exact ⟨fun _ => JonahAndTheThirdProphecy.consequence.2, fun _ => rfl⟩
  · rw [JonahAndTheThirdProphecy.textualCase.2.2]
    decide

end Bible.Agreements
