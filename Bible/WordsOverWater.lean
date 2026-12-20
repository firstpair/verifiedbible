import Bible.Catalog

namespace Bible.WordsOverWater

/-! Jon.2.2 Jon.2.3 Jon.2.6 Jon.2.7 | jonah sheol | How does the prayer distinguish the voice heard below from the life brought up?
The directory unites the underworld and pit language in a single entry. Douay uses “hell” in Jonah’s cry and “corruption” for what he escapes. Hearing and deliverance concern the same supplicant, while the two expressions remain distinct. -/
theorem downAndUp (cry rescue : Talmud.Person → Catalog.Entry)
    (heard raised : Talmud.Person → Prop)
    (voice : cry Catalog.jonah = Catalog.sheol)
    (life : rescue Catalog.jonah = Catalog.sheol)
    (answered : heard Catalog.jonah)
    (up : raised Catalog.jonah) :
    ∃ p, heard p ∧ raised p ∧ cry p = rescue p ∧
    ("hell",cry p) ≠ ("corruption",rescue p) := by
  exact ⟨_,answered,up,voice.trans life.symm,by simp⟩

/-! Sng.8.6 Sng.8.7 Jas.3.4 Jas.3.5 Jas.3.6 | sheol | What changes between the Song’s flame and the fire in the image of the tongue?
In the Song an image of the underworld expresses the hardness of jealousy. In James the underworld is described as the source of a fire. Strong waters fail to quench love in the first image, and a small member can set a whole course ablaze in the second. -/
theorem fire (comparison source : Catalog.Entry → Prop)
    (quenches spreads : Prop)
    (hard : comparison Catalog.sheol)
    (lit : source Catalog.sheol)
    (waters : ¬ quenches)
    (tongue : spreads) : (∃ term, comparison term ∧ source term) ∧ ¬ (spreads → quenches) := by
  exact ⟨⟨_,hard,lit⟩,fun h => waters (h tongue)⟩

/-! Jhn.6.22 Jhn.6.24 Jhn.6.25 Jhn.6.26 | capernaum jesus rabbi | Does finding the teacher on the far shore reveal when he crossed?
The crowd reaches Capharnaum and addresses Jesus as Rabbi. Their observations leave open the hour of arrival. Two different hours can both precede the question at the same place. -/
theorem rabbi (found : Catalog.Entry → Talmud.Person)
    (address : Talmud.Person → Catalog.Entry)
    (shore : found Catalog.capernaum = Catalog.jesus)
    (call : address Catalog.jesus = Catalog.rabbi)
    (question : Nat)
    (time : 2 ≤ question) :
    address (found Catalog.capernaum) = Catalog.rabbi ∧
    ∃ early late : Nat, early < late ∧ late < question := by
  rw [shore,call]
  exact ⟨rfl,0,1,by decide,by omega⟩

/-! Act.16.12 Act.16.13 Act.16.14 Act.16.15 | lydia thyatira paul philippi sabbath | What locates Lydia’s hearing of Paul independently of her city of origin?
The company goes out of Philippi to the river on the sabbath. The listener is identified as a seller from Thyatira. Her origin and the location of the gathering have different keys. -/
theorem outside (origin : Talmud.Person → Catalog.Entry)
    (hears : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (home : origin Catalog.lydia = Catalog.thyatira)
    (river : hears Catalog.lydia Catalog.paul Catalog.philippi Catalog.sabbath) :
    ∃ p, hears p Catalog.paul Catalog.philippi Catalog.sabbath ∧ origin p ≠ Catalog.philippi := by
  refine ⟨_,river,?_⟩
  rw [home]
  decide

/-! Act.2.1 Act.20.15 Act.20.16 1Co.16.8 1Co.16.9 2Ma.12.32 | ephesus weeks jerusalem pentecost-ma | Why does Paul plan to remain in Ephesus in one passage and sail past it in the other?
Pentecost bounds a stay in the letter and sets the target for Jerusalem in Acts. A stay that uses positive time can turn a feasible sailing plan into a late arrival. The march after Pentecost in Second Machabees belongs to another account. -/
theorem pentecost (stayUntil reachBy : Catalog.Entry → Catalog.Entry)
    (stay : stayUntil Catalog.ephesus = Catalog.weeks)
    (goal : reachBy Catalog.jerusalem = Catalog.weeks)
    (sailing delay remaining : Nat)
    (possible : sailing ≤ remaining) :
    stayUntil Catalog.ephesus = reachBy Catalog.jerusalem ∧ Catalog.weeks ≠ Catalog.«pentecost-ma» ∧
    (remaining < sailing + delay ↔ remaining - sailing < delay) := by
  exact ⟨stay.trans goal.symm,by decide,by omega⟩

/-! Jdg.12.5 Jdg.12.6 | shibboleth jordan | Can one word in the register give two different outcomes at the Jordan?
The two Douay forms differ by a single c. The same entry indexes the prompt Scibboleth and the answer Sibboleth. A decision using only the catalog entry cannot separate the two pronunciations at the ford. -/
theorem ford (form : String → Catalog.Entry)
    (prompt : form "Scibboleth" = Catalog.shibboleth)
    (answer : form "Sibboleth" = Catalog.shibboleth) :
    ("Scibboleth".toList.erase 'c' = "Sibboleth".toList) ∧
    ¬ ∃ pass : Catalog.Entry → Catalog.Entry → Bool, pass Catalog.jordan (form "Scibboleth") = true ∧
      pass Catalog.jordan (form "Sibboleth") = false := by
  rw [prompt,answer]
  refine ⟨by decide,?_⟩
  rintro ⟨pass,h,k⟩
  rw [h] at k
  contradiction

end Bible.WordsOverWater
