import Bible.Catalog

/-! The force at the springs, the duration of the water shortage,
the speeches in Bethulia and the departure through the gate. -/
namespace Bible.Variants.JudithSiege
open Catalog

-- ru.Jdt.6.15 ru.Jdt.10.6 | Chabri stands at the gate with Charmi, the son of Melchiel.
theorem gate (father : Talmud.Person → Talmud.Person)
    (atGate : Catalog.Entry → Talmud.Person → Prop)
    (family : father «charmi-judith» = «melehias-judith»)
    (elders : ∀ p ∈ [«ozias-bethulia»,«chabri-judith»,«charmi-judith»], atGate bethulia p) :
    ∃ p q, p ≠ q ∧ atGate bethulia p ∧ atGate bethulia q ∧ father q = «melehias-judith» :=
  ⟨«chabri-judith»,«charmi-judith»,by decide,elders _ (by simp),elders _ (by simp),family⟩

-- ru.Jdt.7.8 | Leaders of the sons of Esau join the Moabite and coastal commanders.
theorem allies (chiefs : Talmud.Person → Prop)
    (commanders : Catalog.Entry → Prop) (coast : Prop)
    (report : chiefs esau ∧ commanders moab ∧ coast) :
    ¬ (chiefs esau → ¬ commanders moab ∨ ¬ coast) := by
  intro exclusion
  exact (exclusion report.1).elim (fun no => no report.2.1) (fun no => no report.2.2)

-- ru.Jdt.7.17 | The troops from Ammon add to the five thousand Assyrians at the springs.
theorem springs (force : Catalog.Entry → Nat)
    (tookWater : Catalog.Entry → Talmud.Person → Prop)
    (assyr : force assyria = 5000)
    (ammonites : 0 < force ammon)
    (springsTaken : ∀ p ∈ [ammon,assyria], tookWater p israel) :
    5000 < force ammon + force assyria ∧ tookWater ammon israel ∧ tookWater assyria israel :=
  ⟨by omega,springsTaken _ (by simp),springsTaken _ (by simp)⟩

-- ru.Jdt.7.20 | The water vessels are empty after thirty-four days of the Assyrian siege.
theorem shortage (duration : Catalog.Entry → Nat)
    (remaining : Catalog.Entry → Nat → Nat)
    (siege : duration assyria = 34)
    (empty : remaining bethulia (duration assyria) = 0) :
    remaining bethulia 34 = 0 ∧ 4 * 7 < duration assyria ∧ duration assyria < 5 * 7 := by
  rw [siege] at empty ⊢
  exact ⟨empty,by decide,by decide⟩

-- ru.Jdt.8.3 | Judith’s husband is buried in a field whose location is given relative to Dothan.
theorem grave (Field : Type) (tomb : Talmud.Person → Field)
    (byTown : Field → Catalog.Entry → Prop)
    (husband : Talmud.Person → Talmud.Person)
    (family : husband «judith-douay» = «manasses-judith»)
    (place : byTown (tomb «manasses-judith») dothan) :
    ∃ field, tomb (husband «judith-douay») = field ∧ byTown field dothan :=
  ⟨tomb «manasses-judith»,congrArg tomb family,place⟩

-- ru.Jdt.8.11 | Judith challenges the pledge to surrender Bethulia if help fails to arrive.
theorem pledge (help : Prop) (surrender : Catalog.Entry → Prop)
    (promise : ¬ help → surrender bethulia) :
    ¬ surrender bethulia → ¬¬ help :=
  fun refusal missing => refusal (promise missing)

-- ru.Jdt.8.26 | Jacob tended the flock of his maternal uncle Laban in Syrian Mesopotamia.
theorem flock (mother brother : Talmud.Person → Talmud.Person)
    (tends : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (district : Catalog.Entry → Catalog.Entry)
    (kin : brother (mother israel) = laban)
    (work : tends israel laban mesopotamia) (place : district mesopotamia = syria) :
    ∃ r, district r = syria ∧ tends israel (brother (mother israel)) r :=
  ⟨mesopotamia,place,by rwa [kin]⟩

-- ru.Jdt.9.1 | Judith’s cry coincides with the evening incense in Jerusalem.
theorem incense (prayer : Talmud.Person → Nat)
    (offering : Catalog.Entry → Nat) (evening : Nat)
    (time : offering jerusalem = evening)
    (hour : prayer «judith-douay» = offering jerusalem) :
    prayer «judith-douay» = evening :=
  hour.trans time

-- ru.Jdt.9.12 | The prayer invokes the creator of the waters as the God of Israel’s inheritance.
theorem waters (Addressee : Type) (ofPeople : Talmud.Person → Addressee)
    (creatorOfWaters askedToHear : Addressee → Prop)
    (invocation : creatorOfWaters (ofPeople israel))
    (petition : askedToHear (ofPeople israel)) :
    ∃ who, creatorOfWaters who ∧ askedToHear who :=
  ⟨ofPeople israel,invocation,petition⟩

-- ru.Jdt.9.13 | The threat in the prayer concerns the sanctuary on Zion.
theorem sanctuary (site : Catalog.Entry → Prop)
    (threatens : Talmud.Person → Catalog.Entry → Prop) (zion : site jerusalem)
    (danger : ∃ p, threatens p jerusalem) :
    ∃ p city, site city ∧ threatens p city := by
  obtain ⟨p,h⟩ := danger
  exact ⟨p,jerusalem,zion,h⟩

-- ru.Jdt.9.14 ru.Jdt.10.1 | The prayer to the God of Israel addresses the only defender it acknowledges.
theorem defender (God : Type) (protects : God → Talmud.Person → Prop) (addressee : God)
    (only : ∀ d, protects d israel → d = addressee) :
    ∀ a b, protects a israel → protects b israel → a = b :=
  fun a b ha hb => (only a ha).trans (only b hb).symm

-- ru.Jdt.10.2 | Judith returns to the house in which she spends Sabbaths.
theorem house (House : Type) (observes : Talmud.Person → Catalog.Entry → House)
    (enters : Talmud.Person → House → Prop)
    (home : House) (days : observes «judith-douay» sabbath = home)
    (returning : enters «judith-douay» home) :
    enters «judith-douay» (observes «judith-douay» sabbath) := by
  rwa [days]

-- ru.Jdt.10.3 | After washing, Judith puts on clothes she wore in her husband’s lifetime.
theorem garments (Garment : Type)
    (woreDuring : Talmud.Person → Garment → Talmud.Person → Prop)
    (washed : Talmud.Person → Nat) (dressed : Talmud.Person → Garment → Nat)
    (g : Garment) (former : woreDuring «judith-douay» g «manasses-judith»)
    (order : washed «judith-douay» < dressed «judith-douay» g) :
    ∃ item, woreDuring «judith-douay» item «manasses-judith» ∧
      dressed «judith-douay» item ≠ washed «judith-douay» :=
  ⟨g,former,Ne.symm (Nat.ne_of_lt order)⟩

-- ru.Jdt.10.8 | The blessing asks for joy for Israel and honour for Jerusalem.
theorem blessing (joyFor : Talmud.Person → Prop) (honourFor : Catalog.Entry → Prop)
    (asks : Prop → Prop)
    (prayer : asks (joyFor israel ∧ honourFor jerusalem)) :
    ∃ people city, asks (joyFor people ∧ honourFor city) :=
  ⟨israel,jerusalem,prayer⟩

-- ru.Jdt.10.19 | Wonder at Judith’s appearance extends to the people of Israel.
theorem wonder (admires : Talmud.Person → Prop)
    (occasion : admires «judith-douay»)
    (response : admires «judith-douay» → admires israel) :
    ∃ a b, a ≠ b ∧ admires a ∧ admires b :=
  ⟨«judith-douay»,israel,by decide,occasion,response occasion⟩

end Bible.Variants.JudithSiege
