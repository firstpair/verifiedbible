import Bible.Catalog
import VerifiedTalmud.AdamShownTheGenerations
import VerifiedTalmud.DoubleFruitAndDoubleFace
import VerifiedTalmud.FiveCreatedBeforeTheWorld
import VerifiedTalmud.FloodGenerationSealed
import VerifiedTalmud.SinsThatBringLeprosy
import VerifiedTalmud.GodRegretsOrIsComforted
import VerifiedTalmud.PresenceAboveTenHandbreadths

namespace Bible.GardenAndFlood

open Talmud

/-! Gen.3.9 Gen.3.10 | adam | Who both receives the question and is the subject of Rav’s comment?
The reply in the first person follows the call to Adam. Sanhedrin 38b attributes an interpretation of the question to Rav. The check identifies the addressee and the subject of the comment without making the interpretation a premise of the Bible text. -/
theorem address (person : Talmud.Person)
    (reply : Talmud.Person → Bool)
    (answered : reply Catalog.adam = true) :
    (AdamShownTheGenerations.saidAbout Talmud.Catalog.rav = some person ∧ reply person = true) ↔ person = Catalog.adam := by
  have h : AdamShownTheGenerations.saidAbout Talmud.Catalog.rav = some Catalog.adam := AdamShownTheGenerations.consequence.2
  rw [h,Option.some.injEq]
  exact ⟨fun h => h.1.symm,by rintro rfl; exact ⟨rfl,answered⟩⟩

/-! Gen.2.22 Psa.138.5 | adam | How does the reading of the two sides of Adam constrain the count of faces?
Eruvin 18a connects the psalm’s Hebrew words for behind and before with one reading of the formation of woman. If both sides have a face and the total is two, neither side can have two. The competing reading of the rib is left open. -/
theorem faces (front back : Nat)
    (seen : 0 < front ∧ 0 < back) :
    (DoubleFruitAndDoubleFace.inPassage Catalog.adam = true ∧ front + back = 2) ↔ front = 1 ∧ back = 1 := by
  have h := DoubleFruitAndDoubleFace.consequence front back
  constructor
  · rintro ⟨_,e⟩
    omega
  · exact fun ⟨f,b⟩ => ⟨h.1.2.2.2.1,h.2 f b⟩

/-! Gen.2.8 | eden | Where does Eden fall among the five things listed before creation?
Nedarim 39b begins this group of five citations with the garden and ends with the name of the Messiah. The three slots in between exclude a second endpoint. The order is the order of the quotations. -/
theorem garden (place : Catalog.Entry)
    (label : Catalog.Entry → String)
    (garden : label Catalog.eden = "גן עדן")
    (unique : ∀ p, label p = label Catalog.eden → p = Catalog.eden)
    (n : Nat) :
    (FiveCreatedBeforeTheWorld.createdFirst.head? = some (label place) ∧
      FiveCreatedBeforeTheWorld.createdFirst.getLast? ≠ some (label place) ∧
      FiveCreatedBeforeTheWorld.createdFirst.length = n + 2) ↔ place = Catalog.eden ∧ n = 3 := by
  rw [FiveCreatedBeforeTheWorld.textualCase.2.1,FiveCreatedBeforeTheWorld.textualCase.2.2,
      FiveCreatedBeforeTheWorld.consequence.2.1,Option.some.injEq]
  constructor
  · rintro ⟨a,_,b⟩
    exact ⟨unique _ (a.symm.trans garden.symm),by omega⟩
  · rintro ⟨rfl,rfl⟩
    rw [garden]
    decide

/-! Gen.6.5 Gen.6.13 Gen.7.11 | noah | Which word connects the great wickedness with the great deep, and what seals the sentence?
Sanhedrin 108a takes the word רבה from the account of wrongdoing and repeats it in the citation of the flood. In the same discussion robbery seals the sentence. The two occurrences of the word remain in place whether or not the other offences are counted. -/
theorem great (word : String)
    (theft : Bool) :
    (FloodGenerationSealed.paragraph10[17]? = some word ∧
      FloodGenerationSealed.paragraph10[29]? = some word ∧
      ∀ other, FloodGenerationSealed.sealed other theft = true) ↔
    word = "רבה" ∧ theft = true := by
  have a : FloodGenerationSealed.paragraph10[17]? = some "רבה" := rfl
  have b : FloodGenerationSealed.paragraph10[29]? = some "רבה" := rfl
  simp only [a,b,Option.some.injEq,(FloodGenerationSealed.consequence _ _).2]
  simp [eq_comm]

/-! Gen.12.17 Gen.12.15 Gen.12.18 | pharaoh-h6547g sarah abraham pharaoh | Which household illustrates the third of the three cases of affliction?
Arakhin 16a places Pharao’s house under the heading of forbidden relations. With the other two grounds absent, that heading is decisive in its model. The episode concerns Sarai, Abram’s wife. The title Pharao alone cannot identify the king of the Exodus. -/
theorem house (king wife husband : Talmud.Person)
    (relation : Bool)
    (record : Talmud.Person → Option (Talmud.Person × Talmud.Person))
    (told : record Catalog.«pharaoh-h6547g» = some (Catalog.sarah,Catalog.abraham)) :
    ((king = Catalog.«pharaoh-h6547g» ∧ king ≠ Catalog.pharaoh) ∧ record king = some (wife,husband) ∧
      SinsThatBringLeprosy.leprosyFor false false relation = true) ↔
    king = Catalog.«pharaoh-h6547g» ∧ wife = Catalog.sarah ∧ husband = Catalog.abraham ∧ relation = true := by
  have rel : SinsThatBringLeprosy.leprosyFor false false relation = true ↔ relation = true := by
    cases relation
    · rw [((SinsThatBringLeprosy.textualCase false false false).2.mpr ⟨rfl,rfl,rfl⟩)]
    · rw [(SinsThatBringLeprosy.consequence false false).2]
  rw [rel]
  constructor
  · rintro ⟨⟨rfl,_⟩,e,r⟩
    rw [told,Option.some.injEq,Prod.mk.injEq] at e
    exact ⟨rfl,e.1.symm,e.2.symm,r⟩
  · rintro ⟨rfl,rfl,rfl,r⟩
    exact ⟨⟨rfl,by decide⟩,told,r⟩

/-! Gen.6.6 Exo.32.14 |  | When do the two readings of the same verb give different answers?
Sanhedrin 108a compares the verb וינחם in Genesis and Exodus. Rav Dimi’s reading approves the preparation of graves. The second reading draws on the relenting in Exodus. The answers in this model differ precisely when the graves have been prepared. -/
theorem relenting (graves : Bool) :
    (GodRegretsOrIsComforted.paragraph15[3]? = GodRegretsOrIsComforted.paragraph16[17]? ∧
      GodRegretsOrIsComforted.approves true graves ≠ GodRegretsOrIsComforted.approves false graves) ↔
    graves = true := by
  rw [(GodRegretsOrIsComforted.textualCase graves).2,(GodRegretsOrIsComforted.consequence graves).2]
  cases graves <;> decide

/-! Exo.19.20 | moses sinai | Does Moses ascending Sinai put both parties on the same side of the boundary?
Sukkah 5a reads descent and ascent with a boundary at ten handbreadths. Of the two sample heights nine and eleven, only one assignment respects the two domains. The heights illustrate the reading and give no measurement of the mountain. -/
theorem summit (called : Talmud.Person → Catalog.Entry → Nat)
    (human divine : Nat)
    (summit : called Catalog.moses Catalog.sinai = human)
    (examples : (human = 9 ∧ divine = 11) ∨ (human = 11 ∧ divine = 9)) :
    (PresenceAboveTenHandbreadths.divineRealm true divine = true ∧
      PresenceAboveTenHandbreadths.divineRealm false (called Catalog.moses Catalog.sinai) = true) ↔ human < divine := by
  rw [summit]
  rcases examples with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [PresenceAboveTenHandbreadths.consequence.2.1,PresenceAboveTenHandbreadths.textualCase.2.2.2]
    decide
  · rw [PresenceAboveTenHandbreadths.textualCase.2.2.1,PresenceAboveTenHandbreadths.consequence.2.2]
    decide

end Bible.GardenAndFlood
