import Bible.Catalog
import VerifiedTalmud.JudahsGuaranteeForBenjamin

namespace Bible.JosephHouse

open Talmud

/-! Gen.42.36 Gen.42.37 Gen.42.38 Gen.43.8 Gen.43.9 Gen.44.32 Gen.44.33 Gen.44.34 | israel judah benjamin reuben | What distinguishes Ruben’s offer from Juda’s guarantee for Benjamin in the discussion in Bava Batra?
The first test asks whether a person undertook an obligation and another relied on him. The second asks whether he took the person into his charge and promised a return. Holding the undertaking and the promise fixed makes the remaining conditions explicit. The passage does not report acceptance of Ruben’s offer. -/
theorem undertaking (relies entrusts : Talmud.Person → Talmud.Person → Talmud.Person → Bool) :
    JudahsGuaranteeForBenjamin.guarantorBound true (relies Catalog.israel Catalog.judah Catalog.benjamin) = true ∧
    JudahsGuaranteeForBenjamin.unconditionalGuarantee (entrusts Catalog.israel Catalog.reuben Catalog.benjamin) true = true ↔
    relies Catalog.israel Catalog.judah Catalog.benjamin = true ∧ entrusts Catalog.israel Catalog.reuben Catalog.benjamin = true := by
  rw [(JudahsGuaranteeForBenjamin.textualCase _ _).2,(JudahsGuaranteeForBenjamin.consequence _ _).2]
  simp

/-! Gen.46.8 Gen.46.9 Gen.46.10 Exo.6.14 Exo.6.15 | simeon jemuel jamin ohad jachin zerah-h2226l shaul-h7586h a-wife-of-simeon canaanite-woman israel egypt | What identifies the last son of Simeon in the two registers?
Both lists close the six sons with Saul, son of a Chanaanite woman. The directory gives the first five a common unnamed mother. Keep that reconstruction as a hypothesis. The two maternal entries are outside the count of sons going to Egypt. -/
theorem shaul (sons : Talmud.Person → List Talmud.Person)
    (list : sons Catalog.simeon = [Catalog.jemuel,Catalog.jamin,Catalog.ohad,Catalog.jachin,Catalog.«zerah-h2226l»,Catalog.«shaul-h7586h»])
    (mother : Talmud.Person → Talmud.Person)
    (first : ∀ p ∈ (sons Catalog.simeon).take 5, mother p = Catalog.«a-wife-of-simeon»)
    (last : mother Catalog.«shaul-h7586h» = Catalog.«canaanite-woman»)
    (going : Talmud.Person → Catalog.Entry)
    (country : going Catalog.israel = Catalog.egypt) :
    going Catalog.israel = Catalog.egypt ∧ (sons Catalog.simeon).length = 6 ∧ (sons Catalog.simeon).getLast? = some Catalog.«shaul-h7586h» ∧
    (∀ p ∈ (sons Catalog.simeon).take 5, mother p ≠ mother Catalog.«shaul-h7586h») ∧ mother Catalog.«shaul-h7586h» ∉ sons Catalog.simeon := by
  refine ⟨country,by rw [list]; rfl,by rw [list]; rfl,fun p h => ?_,?_⟩
  · rw [first p h,last]
    decide
  · rw [last,list]
    decide

/-! Gen.38.3 Gen.38.4 Gen.38.5 Gen.38.6 Gen.38.7 Gen.38.8 Gen.38.9 Gen.38.10 Gen.46.8 Gen.46.12 Gen.46.26 Gen.46.27 | judah er onan shelah-h7956 perez zerah hezron hamul canaan israel egypt | Why can a son in the genealogy be absent from the party going to Egypt?
Her and Onan are named in Juda’s line. The text records their deaths in Chanaan. The remaining three sons and two grandsons through Phares account for five descendants in that branch besides Juda himself. -/
theorem beforeTheJourney (sons : Talmud.Person → List Talmud.Person)
    (line : sons Catalog.judah = [Catalog.er,Catalog.onan,Catalog.«shelah-h7956»,Catalog.perez,Catalog.zerah])
    (next : sons Catalog.perez = [Catalog.hezron,Catalog.hamul])
    (death : Talmud.Person → Catalog.Entry)
    (a : death Catalog.er = Catalog.canaan)
    (b : death Catalog.onan = Catalog.canaan)
    (way : Talmud.Person → Catalog.Entry)
    (down : way Catalog.israel = Catalog.egypt) :
    let travelling := ((sons Catalog.judah).erase Catalog.er).erase Catalog.onan ++ sons Catalog.perez
    death Catalog.er = death Catalog.onan ∧ death Catalog.er ≠ way Catalog.israel ∧ travelling.Nodup ∧ travelling.length = 5 ∧ Catalog.perez ∈ travelling := by
  rw [line,next,a,b,down]
  decide

/-! Gen.35.16 Gen.35.17 Gen.35.18 Gen.35.19 Gen.35.20 Gen.46.15 Gen.46.18 Gen.46.19 Gen.46.20 Gen.46.21 Gen.46.22 Gen.46.23 Gen.46.24 Gen.46.25 Gen.46.26 Gen.48.5 Gen.48.6 Gen.48.7 | israel paddan bethlehem egypt mesopotamia canaan rachel ephraim manasseh | What does Jacob recall when adopting the sons of Joseph?
Jacob recalls coming from Paddan in Mesopotamia and burying Rachel on the way to Bethlehem in Chanaan. Joseph’s sons were born before Jacob came to Egypt. The two points of arrival distinguish the events, even though the same family is in view. -/
theorem twoReturns (route : Talmud.Person → List Catalog.Entry)
    (way : route Catalog.israel = [Catalog.paddan,Catalog.bethlehem,Catalog.egypt])
    (region : Catalog.Entry → Catalog.Entry)
    (a : region Catalog.paddan = Catalog.mesopotamia)
    (b : region Catalog.bethlehem = Catalog.canaan)
    (road : Talmud.Person → Catalog.Entry)
    (buried : road Catalog.rachel = Catalog.bethlehem)
    (born : Talmud.Person → Catalog.Entry)
    (one : born Catalog.ephraim = Catalog.egypt)
    (two : born Catalog.manasseh = Catalog.egypt) :
    region (road Catalog.rachel) ≠ region Catalog.paddan ∧ born Catalog.manasseh = born Catalog.ephraim ∧ (route Catalog.israel).getLast? = some (born Catalog.ephraim) ∧ road Catalog.rachel ≠ born Catalog.ephraim := by
  rw [buried,b,a,two,one,way]
  decide

/-! Gen.29.24 Gen.29.29 Gen.46.18 Gen.46.19 Gen.46.20 Gen.46.21 Gen.46.22 Gen.46.23 Gen.46.24 Gen.46.25 | laban leah zilpah rachel bilhah israel | How do the two handmaids link the wedding accounts to the household total?
Laban gives Zelpha to Lia and Bala to Rachel. Their two branches in the household of Israel are listed separately from the branches of their mistresses. Together they account for twenty-three of the seventy. -/
theorem twoGifts (gives : Talmud.Person → Talmud.Person → Talmud.Person)
    (a : gives Catalog.laban Catalog.leah = Catalog.zilpah)
    (b : gives Catalog.laban Catalog.rachel = Catalog.bilhah)
    (count : Talmud.Person → Talmud.Person → Nat)
    (c : count Catalog.israel Catalog.zilpah = 16)
    (d : count Catalog.israel Catalog.bilhah = 7) :
    gives Catalog.laban Catalog.leah ≠ gives Catalog.laban Catalog.rachel ∧ count Catalog.israel (gives Catalog.laban Catalog.leah) + count Catalog.israel (gives Catalog.laban Catalog.rachel) = 23 ∧ 70 - 23 = 33 + 14 := by
  rw [a,b,c,d]
  decide

/-! Gen.41.45 Gen.41.50 Gen.41.51 Gen.41.52 Gen.46.19 Gen.46.20 Gen.46.21 Gen.46.22 Gen.46.27 | manasseh joseph asenath ephraim israel rachel potiphera on | Why are Joseph’s two sons counted in Rachel’s line although they are already in Egypt?
The two sons are born to Joseph and Aseneth, daughter of the priest of Heliopolis. Trace the paternal grandmother and maternal grandfather separately for both. The household register includes both children before counting who travelled. -/
theorem bornThere (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (a : parents Catalog.manasseh = (Catalog.joseph,Catalog.asenath))
    (b : parents Catalog.ephraim = (Catalog.joseph,Catalog.asenath))
    (c : parents Catalog.joseph = (Catalog.israel,Catalog.rachel))
    (father : Talmud.Person → Talmud.Person)
    (d : father Catalog.asenath = Catalog.potiphera)
    (priest : Catalog.Entry → Talmud.Person)
    (e : priest Catalog.on = Catalog.potiphera) :
    ∀ p ∈ [Catalog.manasseh,Catalog.ephraim], (parents (parents p).1).2 = Catalog.rachel ∧ father (parents p).2 = priest Catalog.on := by
  intro p hp
  simp at hp
  rcases hp with rfl | rfl <;> simp [a,b,c,d,e]

end Bible.JosephHouse
