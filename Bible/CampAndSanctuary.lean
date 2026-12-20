import Bible.Catalog
import VerifiedTalmud.TwoGoatsIdenticalInThreeWays

namespace Bible.CampAndSanctuary

open Talmud

/-! Lev.11.1 Lev.11.2 Lev.11.3 Lev.11.44 Lev.11.45 Lev.11.46 Lev.11.47 Lev.12.1 Lev.12.2 Lev.12.3 Lev.13.1 Lev.13.2 Lev.14.1 Lev.14.2 Lev.14.33 Lev.14.34 Lev.15.1 Lev.15.2 Lev.15.31 | moses aaron israel | Is Aaron named in every introductory formula from the food laws to the laws of discharges?
Count the six introductions, including the separate openings for a person and a house in chapter fourteen. Moses is named six times, Aaron four times. The charge to teach Israel includes both in the first and last introductions. -/
theorem whoIsAddressed (opening : List (List Talmud.Person))
    (addresses : opening = [[Catalog.moses,Catalog.aaron],[Catalog.moses],[Catalog.moses,Catalog.aaron],[Catalog.moses],[Catalog.moses,Catalog.aaron],[Catalog.moses,Catalog.aaron]])
    (teach : Talmud.Person → Talmud.Person → Prop)
    (duty : ∀ x ∈ [Catalog.moses,Catalog.aaron], teach x Catalog.israel) :
    opening.flatten.count Catalog.moses = 6 ∧ opening.flatten.count Catalog.aaron = 4 ∧ teach Catalog.moses Catalog.israel ∧ teach Catalog.aaron Catalog.israel := by
  rw [addresses]
  exact ⟨by decide,by decide,duty _ (by decide),duty _ (by decide)⟩

/-! Lev.11.44 Lev.11.45 Lev.11.46 Lev.11.47 Lev.18.1 Lev.18.2 Lev.18.3 Lev.18.4 Lev.19.33 Lev.19.34 Lev.19.35 Lev.19.36 | moses israel egypt canaan | Does the departure from Egypt authorize the customs of the new land?
Moses tells Israel to follow neither set of customs. The same departure from Egypt is recalled in the rules on food, on treatment of strangers and on measures. In the rule on customs even the new destination is excluded. -/
theorem twoLands (tells : Talmud.Person → Talmud.Person → Prop)
    (word : tells Catalog.moses Catalog.israel)
    (allowed : Catalog.Entry → Prop)
    (rule : tells Catalog.moses Catalog.israel → ∀ site ∈ [Catalog.egypt,Catalog.canaan], ¬ allowed site) :
    Catalog.egypt ≠ Catalog.canaan ∧ ¬ (allowed Catalog.egypt ∨ allowed Catalog.canaan) := by
  exact ⟨by decide,fun h => h.elim (rule word _ (by decide)) (rule word _ (by decide))⟩

/-! Lev.13.1 Lev.13.2 Lev.13.3 Lev.14.1 Lev.14.2 Lev.14.3 Lev.14.33 Lev.14.34 Lev.14.35 Lev.14.36 | aaron eleazar canaan | Does naming Aaron exclude the other priests in his family?
The instruction allows the person to be brought either to Aaron or to one of his sons. The later instruction concerns inspection of a house after entry into Chanaan. The alternatives for the person do not restrict the inspector to Aaron alone. -/
theorem examination (son : Talmud.Person → Talmud.Person → Prop)
    (eligible : Talmud.Person → Prop)
    (rule : ∀ x, eligible x ↔ x = Catalog.aaron ∨ son x Catalog.aaron)
    (kin : son Catalog.eleazar Catalog.aaron)
    (house : Catalog.Entry → Prop)
    (land : house Catalog.canaan) :
    house Catalog.canaan ∧ eligible Catalog.aaron ∧ ∃ x, eligible x ∧ x ≠ Catalog.aaron := by
  exact ⟨land,(rule _).2 (.inl rfl),Catalog.eleazar,(rule _).2 (.inr kin),by decide⟩

/-! Lev.16.1 Lev.16.2 Lev.16.3 Lev.16.4 Lev.16.5 Lev.16.6 Lev.16.11 | moses aaron holy-place | Can the high priest treat the sanctuary as always open?
Moses transmits a restriction to Aaron. Under the rule that entry requires preparation, being unprepared rules out entry even for the person who makes atonement for the people. -/
theorem approach (warn : Talmud.Person → Talmud.Person → Prop)
    (report : warn Catalog.moses Catalog.aaron)
    (enter : Talmud.Person → Catalog.Entry → Prop)
    (ready : Talmud.Person → Prop)
    (law : warn Catalog.moses Catalog.aaron → (enter Catalog.aaron Catalog.«holy-place» → ready Catalog.aaron)) :
    ¬ ready Catalog.aaron → ¬ enter Catalog.aaron Catalog.«holy-place» := by
  exact fun n h => n (law report h)

/-! Lev.16.5 Lev.16.6 Lev.16.7 Lev.16.8 Lev.16.9 Lev.16.10 | israel aaron | Do the two goats brought from Israel need to look alike for the lots to differ?
Aaron assigns different lots to the pair. The discussion distinguishes the ideal of matching in appearance, height and value from validity. Given matching height and price, appearance alone decides the ideal in that comparison. -/
theorem lots (fromPeople : Talmud.Person → Talmud.Person → Nat)
    (pair : fromPeople Catalog.israel Catalog.aaron = 2)
    (lot : Talmud.Person → Nat → Bool)
    (different : lot Catalog.aaron 1 ≠ lot Catalog.aaron 2)
    (look : Bool) :
    fromPeople Catalog.israel Catalog.aaron = 2 ∧ lot Catalog.aaron 1 ≠ lot Catalog.aaron 2 ∧ TwoGoatsIdenticalInThreeWays.goatsValid look true = true ∧ TwoGoatsIdenticalInThreeWays.idealPair look true true = true ↔ look = true := by
  rw [(TwoGoatsIdenticalInThreeWays.textualCase look).2,(TwoGoatsIdenticalInThreeWays.consequence _ _ _).2]
  simp [pair,different]

/-! Lev.16.15 Lev.16.16 Lev.16.17 Lev.16.18 Lev.16.19 Lev.16.20 Lev.16.21 Lev.16.22 Lev.16.23 | holy-place aaron israel | Does the ban on other people inside the tent include those for whom Aaron prays?
Israel benefits from the atonement. The rule on presence concerns who is inside while the high priest makes it. Taking Israel as the congregation, the prayer reaches beyond the person allowed inside. -/
theorem alone (inside : Talmud.Person → Catalog.Entry → Prop)
    (covered : Talmud.Person → Talmud.Person → Prop)
    (alone : ∀ x, inside x Catalog.«holy-place» → x = Catalog.aaron)
    (people : covered Catalog.aaron Catalog.israel) :
    ∃ x, covered Catalog.aaron x ∧ ¬ inside x Catalog.«holy-place» := by
  exact ⟨Catalog.israel,people,fun h => (by decide : Catalog.israel ≠ Catalog.aaron) (alone _ h)⟩

/-! Lev.16.19 Lev.16.20 Lev.16.21 Lev.16.22 Lev.16.23 Lev.16.24 Lev.16.29 Lev.16.30 Lev.16.31 Lev.16.32 Lev.16.33 Lev.16.34 | aaron holy-place israel moses | Does the return to the tent create a second day of atonement?
Aaron returns after sending away the live goat. Multiple acts occur within the annual ordinance that Moses gives for Israel. Counting acts and counting years are different operations. -/
theorem returnToTent (clean : Talmud.Person → Catalog.Entry → Nat)
    (confess : Talmud.Person → Talmud.Person → Nat)
    (back : Talmud.Person → Catalog.Entry → Nat)
    (order : clean Catalog.aaron Catalog.«holy-place» < confess Catalog.aaron Catalog.israel)
    (next : confess Catalog.aaron Catalog.israel < back Catalog.aaron Catalog.«holy-place»)
    (days : Talmud.Person → Talmud.Person → Nat)
    (once : days Catalog.moses Catalog.israel = 1) :
    clean Catalog.aaron Catalog.«holy-place» ≠ back Catalog.aaron Catalog.«holy-place» ∧ days Catalog.moses Catalog.israel < 2 := by
  omega

/-! Lev.17.1 Lev.17.2 Lev.17.3 Lev.17.4 Lev.17.5 Lev.17.6 Lev.17.7 Lev.17.8 Lev.17.9 | aaron moses israel | Does moving the slaughter outside the camp remove the stated condition?
Moses addresses Aaron, his sons and Israel. The case covers the two locations. In either location failing to bring the specified animal to the prescribed door is enough to violate the rule in this passage. -/
theorem camp (audience : Talmud.Person → List Talmud.Person)
    (named : Catalog.aaron ∈ audience Catalog.moses ∧ Catalog.israel ∈ audience Catalog.moses)
    (bring : Prop)
    (violation : Bool → Prop)
    (law : ∀ inside, Catalog.israel ∈ audience Catalog.moses → ¬ bring → violation inside) :
    Catalog.aaron ∈ audience Catalog.moses ∧ (¬ bring → violation true ∧ violation false) := by
  exact ⟨named.1,fun h => ⟨law _ named.2 h,law _ named.2 h⟩⟩

/-! Lev.17.10 Lev.17.11 Lev.17.12 Lev.17.13 Lev.17.14 | israel | Do the two groups receive different commands about the blood of hunted game?
The children of Israel and resident strangers are both addressed. The absence of permission to eat blood is compatible with two positive actions, pouring it out and covering it with earth. -/
theorem blood (member : Talmud.Person → Talmud.Person → Prop)
    (stranger eat pour cover : Talmud.Person → Prop)
    (rule : ∀ p, member p Catalog.israel ∨ stranger p → ¬ eat p ∧ pour p ∧ cover p) :
    ∀ p q, member p Catalog.israel → stranger q → (eat p ↔ eat q) ∧ pour p ∧ cover q := by
  intro p q h k
  obtain ⟨no,a,_⟩ := rule p (.inl h)
  obtain ⟨alsoNo,_,b⟩ := rule q (.inr k)
  exact ⟨by simp [no,alsoNo],a,b⟩

/-! Lev.19.1 Lev.19.2 Lev.20.1 Lev.20.2 Lev.21.1 Lev.21.16 Lev.21.17 Lev.21.18 Lev.21.19 Lev.21.20 Lev.21.21 Lev.21.22 Lev.21.23 Lev.21.24 | moses israel aaron | Does the change of audience restrict the final report to the priests?
The calls to the whole congregation and the instructions to the priests are distinct. Moses concludes by speaking to Aaron and his sons and to the children of Israel. The last report reaches both audiences. -/
theorem differentHearers (speak : Talmud.Person → Talmud.Person → Nat → Prop)
    (assembly : speak Catalog.moses Catalog.israel 19 ∧ speak Catalog.moses Catalog.israel 20)
    (endOfLaw : speak Catalog.moses Catalog.aaron 21 ∧ speak Catalog.moses Catalog.israel 21) :
    ∃ chapter, speak Catalog.moses Catalog.israel chapter ∧ (∀ k ∈ [Catalog.aaron,Catalog.israel], speak Catalog.moses k (chapter+1)) := by
  exact ⟨20,assembly.2,by simpa using endOfLaw⟩

/-! Lev.21.16 Lev.21.17 Lev.21.18 Lev.21.19 Lev.21.20 Lev.21.21 Lev.21.22 Lev.21.23 Lev.22.1 Lev.22.2 Lev.22.3 Lev.22.4 Lev.22.14 Lev.22.15 Lev.22.16 | moses aaron israel | Is permission to eat the priestly bread sufficient for approaching the altar?
For the descendant of Aaron described in chapter twenty-one, the text permits eating and bars approach. Chapter twenty-two imposes a distinct restriction concerning the holy things of Israel in uncleanness. Keep the first example within the case of a clean descendant. -/
theorem bread (speaks : Talmud.Person → Talmud.Person → Prop)
    (word : speaks Catalog.moses Catalog.aaron)
    (son : Talmud.Person → Talmud.Person → Prop)
    (eat approach clean : Talmud.Person → Prop)
    (gift : Talmud.Person → Talmud.Person → Prop)
    (p : Talmud.Person)
    (kin : son p Catalog.aaron)
    (pure : clean p)
    (food : gift Catalog.israel p)
    (allowed : speaks Catalog.moses Catalog.aaron → son p Catalog.aaron → clean p → gift Catalog.israel p → eat p)
    (barred : ¬ approach p) : ¬ ∀ x, son x Catalog.aaron → eat x → approach x := by
  exact fun h => barred (h _ kin (allowed word kin pure food))

/-! Lev.22.17 Lev.22.18 Lev.22.19 Lev.22.20 Lev.22.26 Lev.22.27 Lev.22.28 Lev.22.29 Lev.22.30 Lev.22.31 Lev.22.32 Lev.22.33 | moses aaron israel egypt | Does the eighth day replace the condition about a blemish?
Moses tells Aaron and Israel the conditions for acceptance. Reaching the eighth day removes the age objection for the animal under discussion. A blemish still excludes acceptance under the rule for this offering. -/
theorem age (tells : Talmud.Person → Talmud.Person → Prop)
    (word : tells Catalog.moses Catalog.aaron ∧ tells Catalog.moses Catalog.israel)
    (leave : Talmud.Person → Catalog.Entry → Prop)
    (memory : leave Catalog.israel Catalog.egypt)
    (valid : Nat → Bool → Prop)
    (law : ∀ day marked, tells Catalog.moses Catalog.israel → valid day marked → 8 ≤ day ∧ marked = false) :
    tells Catalog.moses Catalog.aaron ∧ leave Catalog.israel Catalog.egypt ∧ ¬ valid 7 false ∧ ¬ valid 8 true := by
  exact ⟨word.1,memory,fun h => (by decide : ¬ 8 ≤ 7) (law _ _ word.2 h).1,fun h => Bool.noConfusion (law _ _ word.2 h).2⟩

end Bible.CampAndSanctuary
