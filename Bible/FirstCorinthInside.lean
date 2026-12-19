import Bible.Catalog

namespace Bible.FirstCorinthInside

/-! 1Co.5.1 1Co.5.2 Lev.18.8 | man-at-corinth fathers-wife-corinth gentile | Which relationship makes the reported case specific?
The man is reported to have his father's wife. The comparison with the nations concerns that relationship. Leviticus names the same kinship boundary. Apply a rule against taking a father's wife to the pair identified in the report. Neither personal name nor the woman's relation to the man by birth is supplied. -/
theorem report (has fathersWifeOf : Talmud.Person → Talmud.Person → Prop)
    (usualAmong : Catalog.Entry → Prop)
    (violation : Talmud.Person → Prop)
    (report : has Catalog.«man-at-corinth» Catalog.«fathers-wife-corinth»)
    (relationship : fathersWifeOf Catalog.«man-at-corinth» Catalog.«fathers-wife-corinth»)
    (comparison : ¬ usualAmong Catalog.gentile)
    (rule : ∀ m w, has m w → fathersWifeOf m w → violation m) :
    violation Catalog.«man-at-corinth» ∧ ¬ usualAmong Catalog.gentile := by
  exact ⟨rule _ _ report relationship,comparison⟩

/-! 1Co.5.2 1Co.5.3 1Co.5.4 | man-at-corinth jesus | How can an absent writer take part in the assembly’s decision?
Paul distinguishes bodily absence from presence in spirit. He describes a decision already made and a gathering in the name of Jesus. The account therefore rules out requiring the writer's physical attendance for every judgment he reports. -/
theorem presence (physicallyPresent presentInSpirit : Prop)
    (judged assembledInName : Talmud.Person → Prop)
    (distance : ¬ physicallyPresent)
    (participation : presentInSpirit ∧ judged Catalog.«man-at-corinth»)
    (assembly : assembledInName Catalog.jesus) :
    presentInSpirit ∧ assembledInName Catalog.jesus ∧ ¬ (∀ p, judged p → physicallyPresent) := by
  grind

/-! 1Co.5.3 1Co.5.4 1Co.5.5 | man-at-corinth satan jesus | What is the difference between the proposed act and its stated end?
The direction to deliver the man to Satan is given with a purpose concerning flesh and spirit and a horizon at the day of Jesus. Treat the latter as a purpose of the direction. Its presence in an instruction alone cannot prove that the result has already occurred. -/
theorem purpose (deliver : Talmud.Person → Catalog.Entry → Prop)
    (aimedAtDay : Talmud.Person → Talmud.Person → Prop)
    (direction : deliver Catalog.«man-at-corinth» Catalog.satan)
    (purpose : ∀ p, deliver p Catalog.satan → aimedAtDay p Catalog.jesus) :
    aimedAtDay Catalog.«man-at-corinth» Catalog.jesus ∧ ¬ (∀ intended attained : Prop, intended → attained) := by
  exact ⟨purpose _ direction,fun h => h True False trivial⟩

/-! 1Co.5.6 1Co.5.7 1Co.5.8 Exo.12.15 | jesus passover | Why can even a little old leaven matter to the whole celebration?
Paul invokes the effect of a little leaven on the lump, identifies Christ with the paschal sacrifice and calls for a feast marked by sincerity and truth. In the comparison, if the new lump must be free from corruption and any retained old leaven spreads it, the condition reaches even the smallest positive amount. -/
theorem leaven (sacrifice : Talmud.Person → Catalog.Entry → Prop)
    (old : Nat)
    (corrupted fit : Prop)
    (pasch : sacrifice Catalog.jesus Catalog.passover)
    (spread : 0 < old → corrupted)
    (feast : fit → ¬ corrupted) :
    sacrifice Catalog.jesus Catalog.passover ∧ (fit → old = 0) := by
  refine ⟨pasch,fun h => ?_⟩
  exact Nat.eq_zero_of_not_pos (fun p => feast h (spread p))

/-! 1Co.5.9 1Co.5.10 1Co.5.11 |  | Why does the earlier instruction require a restriction of scope?
Paul explains that avoiding all contact with every such wrongdoer would entail leaving the world. He specifies one called a brother and includes shared eating. Under the stated practical limit, a universal avoidance rule cannot be the intended application. -/
theorem scope (stay avoidAll : Prop)
    (impossible : avoidAll → ¬ stay)
    (remain : stay) : ¬ avoidAll := by
  exact fun all => impossible all remain

/-! 1Co.5.11 1Co.5.12 1Co.5.13 | man-at-corinth | Who is inside the scope of the community's judgment?
The meal restriction is applied to a person called a brother and engaged in the specified conduct. Paul assigns those outside to God's judgment and directs the removal of the person within. With both conditions supplied, the internal case cannot be transferred to the outside category. -/
theorem jurisdiction (brother listed inside judge avoidMeal : Talmud.Person → Prop)
    (person : brother Catalog.«man-at-corinth» ∧ listed Catalog.«man-at-corinth» ∧ inside Catalog.«man-at-corinth»)
    (table : ∀ p, brother p → listed p → avoidMeal p)
    (order : ∀ p, inside p → listed p → judge p) :
    judge Catalog.«man-at-corinth» ∧ avoidMeal Catalog.«man-at-corinth» ∧ ¬ (∀ p, judge p → ¬ inside p) := by
  grind

end Bible.FirstCorinthInside
