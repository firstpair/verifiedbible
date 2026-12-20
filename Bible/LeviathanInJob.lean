import Bible.Catalog
import VerifiedTalmud.LeviathanSigns
import VerifiedTalmud.ShieldInTheHourOfArrogance
import VerifiedTalmud.PrinceOfTheSeaRefuses

namespace Bible.LeviathanInJob

def images (creature : Catalog.Entry) : List (Nat × List String) :=
    if creature = Catalog.leviathan then
      [(4,["garment","mouth"]),(5,["doors","teeth"]),(6,["shields","scales"]),
       (9,["fire","morning"]),(10,["mouth","torches","fire"]),(11,["nostrils","smoke","pot"]),
       (12,["coals","flame","mouth"]),(13,["neck","strength"]),(14,["flesh"]),
       (15,["heart","stone","anvil"]),(22,["deep sea","pot"])] else []

def places (creature : Catalog.Entry) (term : String) :=
    ((images creature).filter fun (_, terms) => terms.contains term).map Prod.fst

/-! Job.40.10 Job.40.20 Job.41.1 Job.41.2 Job.41.3 | leviathan behemoth | Does the reader need a separate rule about ownership for each creature?
The challenge shifts from rousing the creature to asking who has given first. If the general claim covers everything under heaven, the two creatures can be tested separately without two rules for repayment. -/
theorem priority (under owns advanced : Catalog.Entry → Prop)
    (universal : ∀ x, under x → owns x)
    (prior : ∀ x, advanced x → ¬ owns x)
    (water : under Catalog.leviathan)
    (land : under Catalog.behemoth) :
    ¬ advanced Catalog.leviathan ∧ ¬ advanced Catalog.behemoth := by
  exact ⟨fun h => prior _ h (universal _ water), fun h => prior _ h (universal _ land)⟩

/-! Job.41.3 Job.41.4 Job.41.5 Job.41.10 Job.41.12 | leviathan | How does the mouth change from an object of inquiry to a source of fire?
After the reference to words the questions concern the mouth and the doors of the face. In the later description the mouth occurs twice more. The list keeps the word “doors” separate from the word “mouth”. -/
theorem mouth :
    places Catalog.leviathan "mouth" = [4,10,12] ∧ places Catalog.leviathan "doors" = [5] ∧
      places Catalog.leviathan "teeth" = [5] ∧
      (places Catalog.leviathan "mouth").filter (fun v => v > 5) = [10,12] := by
  decide

/-! Job.41.6 Job.41.7 Job.41.8 | leviathan | What would a single place that admits air do to the account of the scales?
One join that admitted air would contradict the statement that no air passes between them. A finite sequence makes the first and last possible joins explicit. A row of one scale has no interior join to test. -/
theorem armour (gap : Catalog.Entry → Nat → Prop)
    (n : Nat)
    (closed : ∀ i, i+1 < n → ¬ gap Catalog.leviathan i) :
    ¬ (∃ i, i+1 < n ∧ gap Catalog.leviathan i) ∧
      (n ≤ 1 → ¬ ∃ i, i+1 < n) := by
  constructor
  · rintro ⟨i,hi,hg⟩
    exact closed i hi hg
  · omega

/-! Job.41.6 Job.41.21 | leviathan | Does identifying the shields with scales suffice for the two signs in the discussion?
The phrase about shields is explained as scales. The reading takes its other sign from a later line. When the first identification is retained, the completeness test in the discussion still depends on the second. -/
theorem singleSign (sign : Catalog.Entry → Talmud.LeviathanSigns.Sign → Prop)
    (scale : sign Catalog.leviathan .scales) :
    Talmud.LeviathanSigns.sufficient Talmud.Catalog.«rabbi-yose-b-dormasqit»
        (sign Catalog.leviathan) ↔ sign Catalog.leviathan .fins := by
  rw [Talmud.LeviathanSigns.exact, and_iff_right scale]

/-! Job.41.6 Job.41.7 Job.41.8 | leviathan | Do the two Talmud discussions use the image of a shield in the same way?
One locates a sign on a fish. The other asks about restraint in the hour of arrogance. With the time fixed, the second application changes when the shield is withheld. The anatomical reading stays fixed. -/
theorem twoShields (passes : Bool) :
    (places Catalog.leviathan "shields" = [6] ∧
       Talmud.LeviathanSigns.words[26]? = some "קשקשים" ∧
       Talmud.ShieldInTheHourOfArrogance.troublesSealed passes true = true) ↔ passes = true := by
  have image : places Catalog.leviathan "shields" = [6] := by decide
  have identified : Talmud.LeviathanSigns.words[26]? = some "קשקשים" :=
      (Talmud.LeviathanSigns.both .scales).2.2
  rw [and_iff_right image, and_iff_right identified]
  cases passes
  · rw [(Talmud.ShieldInTheHourOfArrogance.consequence true).2]
  · rw [(Talmud.ShieldInTheHourOfArrogance.textualCase true).2.1]

/-! Job.41.9 Job.41.10 Job.41.11 Job.41.12 Job.41.22 | leviathan | Does the boiling pot compare the same object in both places?
In the first sequence the lamps and flame issue from the mouth. Between them smoke from the nostrils resembles a heated pot. The second pot describes what happens to the deep. The comparison recurs with a different subject. -/
theorem breath :
    places Catalog.leviathan "pot" = places Catalog.leviathan "nostrils" ++ places Catalog.leviathan "deep sea" ∧
      places Catalog.leviathan "nostrils" = [11] ∧ places Catalog.leviathan "deep sea" = [22] ∧
      places Catalog.leviathan "fire" ++ places Catalog.leviathan "flame" = [9,10,12] := by
  decide

/-! Job.41.13 Job.41.14 Job.41.15 Job.41.16 | leviathan | Where does the comparison to the anvil fall in the sequence of actions?
Strength in the neck and the joining of the flesh precede the hard heart. Both stone and anvil occur with the heart. The next line describes fear when the creature rises. The order does not ascribe that fear to the creature. -/
theorem heart :
    places Catalog.leviathan "neck" ++ places Catalog.leviathan "flesh" ++
        places Catalog.leviathan "heart" = [13,14,15] ∧
      places Catalog.leviathan "heart" = places Catalog.leviathan "anvil" ∧
      places Catalog.leviathan "stone" = [16 - 1] := by
  decide

/-! Job.41.16 Job.41.24 | leviathan | Can the fear of the witnesses be attributed to the creature they see?
The two directions of fear differ. In a relation between an observer and the creature, being feared by an observer does not require fearing that observer. With the closing description granted, the two subjects cannot be identical. -/
theorem fear (fears : Catalog.Entry → Catalog.Entry → Prop)
    (observer : Catalog.Entry)
    (witness : fears observer Catalog.leviathan)
    (fearless : ∀ y, ¬ fears Catalog.leviathan y) :
    observer ≠ Catalog.leviathan ∧ ¬ fears Catalog.leviathan observer := by
  exact ⟨fun e => fearless _ (e ▸ witness), fearless _⟩

def proud (k : Catalog.Entry) : String := if k = Catalog.«rahab-h7294» then "רהב" else ""

/-! Job.9.13 Job.26.12 Isa.51.9 | rahab-h7294 | What distinguishes Rahab in the three Hebrew passages?
Job first mentions the helpers, then speaks of striking Rahab in the description of the sea. The appeal in Isaiah pairs a different verb with the same name. In the Talmud account the prince of the sea is named and the blow follows the refusal to swallow the waters. -/
theorem proudOne (swallowed : Bool) :
    ((Talmud.PrinceOfTheSeaRefuses.paragraph10.drop 6).take 3 =
         ["ים",proud Catalog.«rahab-h7294»,"שמו"] ∧
       Talmud.PrinceOfTheSeaRefuses.struck swallowed = true) ↔ swallowed = false := by
  have named : (Talmud.PrinceOfTheSeaRefuses.paragraph10.drop 6).take 3 =
       ["ים",proud Catalog.«rahab-h7294»,"שמו"] := by decide
  rw [and_iff_right named]
  exact (Talmud.PrinceOfTheSeaRefuses.textualCase swallowed).2

/-! Job.9.13 Job.26.12 Isa.51.9 | rahab-h7294 | Does the mention of helpers give them the same grammatical role as Rahab in the other clauses?
In the first Hebrew selection the helpers stoop. In the second a blow is directed at Rahab. The participle in the third addresses the arm that cut Rahab. The shared final word alone does not identify the preceding words. -/
theorem distinctVerbs :
    let phrases := [["שחחו","עזרי","רהב"],["מחץ","רהב"],["המחצבת","רהב"]]
    phrases.all (fun p => p.getLast? == some (proud Catalog.«rahab-h7294»)) = true ∧
      (phrases.map (fun p => p.dropLast.getLast?)).Nodup := by
  decide

end Bible.LeviathanInJob
