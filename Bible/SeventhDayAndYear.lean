import Bible.Catalog
import VerifiedTalmud.RabbiYoseisReasoningAndTwoThousandCubits
import VerifiedTalmud.CircumcisionOnTheEighthDayEvenOnShabbat
import VerifiedTalmud.BurningForTheLawOrToSeparate
import VerifiedTalmud.ParentalRequestsAndDuty
import VerifiedTalmud.ShabbatonMeansRest
import VerifiedTalmud.WoodGathererIdentified
import VerifiedTalmud.AkivaOnPlowingAndHarvest

namespace Bible.SeventhDayAndYear

/-! Exo.16.22 Exo.16.23 Exo.16.25 Exo.16.26 Exo.16.29 Exo.16.30 | sabbath | What does the double gathering on the sixth day supply if no manna is gathered on the seventh?
The instruction to prepare the extra portion in advance precedes the command to eat it on the day of rest. With the same requirement on both days the amount needed on the sixth is exactly double the daily portion. The calculation includes the condition that the first day’s requirement is met. -/
theorem manna (portion sixth : Nat)
    (gather : Catalog.Entry → Nat)
    (rest : gather Catalog.sabbath = 0) :
    sixth = 2 * portion ↔ portion ≤ sixth ∧ sixth - portion + gather Catalog.sabbath = portion := by
  omega

/-! Exo.16.29 Act.1.12 | sabbath | How does the journey called a sabbath day’s journey compare with the two measures in the discussion of Exodus?
Acts describes the distance from the mount without giving a number. Exodus has two instructions about place. The discussion measures the first by four cubits and the second by two thousand. On the reading that uses the larger measure for the journey, exactly five hundred of the smaller measures fit. This is a conditional comparison. -/
theorem limit (journey : Catalog.Entry → Nat)
    (units : Nat)
    (interpretation : journey Catalog.sabbath = Talmud.RabbiYoseisReasoningAndTwoThousandCubits.limit 1) :
    units * Talmud.RabbiYoseisReasoningAndTwoThousandCubits.limit 0 = journey Catalog.sabbath ↔
      units = 500 := by
  obtain ⟨small,large,_⟩ := Talmud.RabbiYoseisReasoningAndTwoThousandCubits.consequence.2
  rw [interpretation,small,large]
  omega

/-! Exo.20.8 Exo.20.9 Exo.20.10 Exo.20.11 Deu.5.12 Deu.5.13 Deu.5.14 Deu.5.15 | sabbath | What remains constant when the explanation of the seventh day changes?
Exodus recalls the making of heaven, earth and sea. Deuteronomy recalls slavery and deliverance. Both distinguish six days of work from the seventh day and include the servants in rest. The two explanations can differ while the allocation of days agrees. -/
theorem twoReasons (work rest : Catalog.Entry → Nat)
    (six : work Catalog.sabbath = 6) :
    work Catalog.sabbath + rest Catalog.sabbath = 7 ↔ rest Catalog.sabbath = 1 := by
  omega

/-! Exo.31.13 Exo.31.14 Exo.31.15 Exo.31.16 Exo.35.2 Lev.23.3 Jhn.7.22 Jhn.7.23 | sabbath | How can the general prohibition be read alongside an eighth-day circumcision?
Exodus calls the sabbath a sign and prohibits work. John refers to circumcision on it. In the discussion the eighth day supplies the permission when the day is a sabbath. When the permitted circumcision is performed, the separate sanction model excludes it. The equivalence is restricted to this case. -/
theorem eighthDay (eighth : Catalog.Entry → Bool) :
    (Talmud.CircumcisionOnTheEighthDayEvenOnShabbat.permittedOnShabbat (eighth Catalog.sabbath) true = true ∧
      Talmud.CircumcisionOnTheEighthDayEvenOnShabbat.deathPenalty true (eighth Catalog.sabbath) = false) ↔
      eighth Catalog.sabbath = true := by
  rw [(Talmud.CircumcisionOnTheEighthDayEvenOnShabbat.textualCase _).2]
  constructor
  · exact And.left
  · intro h
    rw [h]
    decide

/-! Exo.35.2 Exo.35.3 | sabbath | How much difference does separating kindling make to the count of offerings?
The kindling rule follows the general work rule. In the illustrative case one kindling and two other labors bring either two offerings or three. An excess over the number of other labors thus selects the view counting kindling separately. -/
theorem kindling (separate : Catalog.Entry → Bool) :
    2 < Talmud.BurningForTheLawOrToSeparate.sinOfferings 1 2 (separate Catalog.sabbath) ↔
      separate Catalog.sabbath = true := by
  cases separate Catalog.sabbath
  · rw [Talmud.BurningForTheLawOrToSeparate.textualCase.2]
    decide
  · rw [Talmud.BurningForTheLawOrToSeparate.consequence.2]
    decide

/-! Lev.19.3 Lev.19.30 Lev.26.2 | sabbath | Does the duty to respect parents authorize a request contrary to the command that follows?
The first notice puts parents and sabbaths in one verse. Two later notices repeat the pairing of sabbaths and sanctuary. In the imported rule a request that conflicts with a duty shared by parent and child is not to be followed. With a parental request fixed, a conflict is exactly what blocks compliance. -/
theorem parents (conflict : Catalog.Entry → Bool) :
    Talmud.ParentalRequestsAndDuty.follow true (conflict Catalog.sabbath) = false ↔ conflict Catalog.sabbath = true := by
  cases conflict Catalog.sabbath
  · decide
  · rw [(Talmud.ParentalRequestsAndDuty.shared true).2]
    decide

/-! Lev.16.31 Lev.23.27 Lev.23.32 | sabbath | How can an observance on the tenth begin on the evening of the ninth?
The rest and affliction are stated together in both laws. Leviticus 23 gives the tenth day and an evening-to-evening interval beginning on the ninth. Numbering successive evening boundaries gives exactly one interval rather than two complete days. -/
theorem evening (start finish : Catalog.Entry → Nat)
    (ninth : start Catalog.sabbath = 9)
    (ordered : start Catalog.sabbath < finish Catalog.sabbath) :
    finish Catalog.sabbath = 10 ↔ finish Catalog.sabbath - start Catalog.sabbath = 1 := by
  omega

/-! Lev.23.11 Lev.23.15 Lev.23.16 | sabbath | Why does the count after the sabbath give fifty days rather than forty-nine?
The day of the sheaf is the first counted day after the boundary. Seven complete weeks end on day forty-nine and the following day is the fiftieth. The calculation works for any date chosen for the initial boundary. -/
theorem sheaf (date : Catalog.Entry → Nat)
    (sheaf last : Nat)
    (begins : sheaf = date Catalog.sabbath + 1)
    (complete : last = date Catalog.sabbath + 7 * 7) :
    last + 1 = date Catalog.sabbath + 50 ∧ last + 1 - sheaf = 49 := by
  omega

/-! Lev.23.24 | sabbath | What does the calendar verse need to supply both readings in the discussion?
The seventh month opens with a rest and a memorial marked by a blast. In the imported analysis the two terms for remembrance and blast supply two sets of verses. Their joint use excludes either term alone. -/
theorem memorial (memory blast : Catalog.Entry → Bool) :
    Talmud.ShabbatonMeansRest.versesSupply (memory Catalog.sabbath) (blast Catalog.sabbath) = true ↔
      ¬ (memory Catalog.sabbath = false ∨ blast Catalog.sabbath = false) := by
  rw [(Talmud.ShabbatonMeansRest.textualCase _ _).2]
  cases memory Catalog.sabbath <;> cases blast Catalog.sabbath <;> decide

/-! Lev.23.38 Lev.23.39 | booths-festival sabbath | Which days of rest bracket the seven days of ingathering?
The festival starts on the fifteenth. The first and eighth are both rests even though only the first lies inside the opening seven days. These observances are described in addition to regular sabbaths. No weekday is derived from the date. -/
theorem eighth (start : Catalog.Entry → Nat)
    (fifteenth : start Catalog.«booths-festival» = 15)
    (rests : Catalog.Entry → List Nat)
    (order : rests Catalog.sabbath = [start Catalog.«booths-festival»,start Catalog.«booths-festival» + 7]) :
    rests Catalog.sabbath = [15,22] ∧ (rests Catalog.sabbath).filter (· < 22) = [15] := by
  rw [order,fifteenth]
  decide

/-! Lev.24.5 Lev.24.6 Lev.24.8 Num.28.9 Num.28.10 | sabbath | How do the weekly quantities of bread and lambs compare?
Twelve loaves in two rows of six are renewed each sabbath. Numbers prescribes two lambs on that day in addition to the regular offering. Counting only this weekly increment gives six loaves per additional lamb over any number of weeks. -/
theorem weekly (weeks : Nat)
    (loaves lambs : Catalog.Entry → Nat)
    (bread : loaves Catalog.sabbath = weeks * (2 * 6))
    (extra : lambs Catalog.sabbath = weeks * 2) :
    loaves Catalog.sabbath = 6 * lambs Catalog.sabbath ∧ (0 < lambs Catalog.sabbath ↔ 0 < weeks) := by
  omega

/-! Lev.25.2 Lev.25.4 Lev.25.6 | sabbath | Can the same crop connect work in the sixth year and harvest in the eighth to the seventh year?
The land is to rest in the seventh year even though its produce supplies food. In Rabbi Akiva’s account the sixth-year plowing rule depends on benefit to the seventh, and the eighth-year harvest rule on growth in the seventh. Under those two distinct tests both restrictions apply exactly if both conditions hold. -/
theorem land (benefits grew : Catalog.Entry → Bool) :
    (Talmud.AkivaOnPlowingAndHarvest.plowingForbidden 6 (benefits Catalog.sabbath) = true ∧
      Talmud.AkivaOnPlowingAndHarvest.harvestForbidden (grew Catalog.sabbath) 8 = true) ↔
      benefits Catalog.sabbath = true ∧ grew Catalog.sabbath = true := by
  obtain ⟨_,p,q⟩ := (Talmud.AkivaOnPlowingAndHarvest.textualCase true).2
  obtain ⟨r,s,_⟩ := Talmud.AkivaOnPlowingAndHarvest.consequence.2
  cases benefits Catalog.sabbath <;> cases grew Catalog.sabbath <;> simp [p,q,r,s]

/-! Lev.26.34 Lev.26.35 Lev.26.43 | sabbath | Can the years of rest in desolation be counted as years of prior cultivation as well?
The law contrasts rests missed during occupation with rest during desolation. If each missed rest is supplied by a distinct year of desolation, the number supplied cannot exceed the years available. No duration for the exile is fixed in these verses. -/
theorem desolation (missed supplied : Catalog.Entry → Nat)
    (years : Nat)
    (full : missed Catalog.sabbath ≤ supplied Catalog.sabbath)
    (oneEach : supplied Catalog.sabbath ≤ years) :
    missed Catalog.sabbath ≤ years ∧ (years = missed Catalog.sabbath → supplied Catalog.sabbath = years) := by
  omega

/-! Num.15.32 Num.27.3 | sabbath | Does certainty about an identification remove the objection to making it public?
The account of gathering sticks gives no personal name. The discussion raises an objection either way about teaching the proposed identification. Its model assigns a nonzero charge exactly when the identification is taught, independently of whether it is true. -/
theorem gatherer (correct taught : Catalog.Entry → Bool) :
    Talmud.WoodGathererIdentified.charges (correct Catalog.sabbath) (taught Catalog.sabbath) ≠ 0 ↔
      taught Catalog.sabbath = true := by
  obtain ⟨yes,no⟩ := (Talmud.WoodGathererIdentified.consequence (correct Catalog.sabbath)).2
  cases taught Catalog.sabbath
  · rw [no]
    decide
  · exact iff_of_true yes rfl

end Bible.SeventhDayAndYear
