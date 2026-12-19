import Bible.Catalog

namespace Bible.SecondCorinthTitus

/-! 2Co.7.1 2Co.7.2 2Co.7.3 |  | Does the request for reception assign blame to the readers?
After appealing for cleansing in light of the promises, the writers deny injuring, corrupting or taking advantage of anyone. They also deny intending condemnation and describe the readers as in their hearts. No person can supply a counterexample to the three denials together if each denial holds as stated. -/
theorem receive (injured corrupted exploited : Nat → Prop)
    (condemning : Prop)
    (first : ∀ n, ¬ injured n)
    (second : ∀ n, ¬ corrupted n)
    (third : ∀ n, ¬ exploited n)
    (intent : ¬ condemning) : ¬ condemning ∧ ¬ ∃ n, injured n ∨ corrupted n ∨ exploited n := by
  refine ⟨intent,?_⟩
  rintro ⟨n,h|h|h⟩
  · exact first n h
  · exact second n h
  · exact third n h

/-! 2Co.7.4 2Co.7.5 2Co.7.6 2Co.7.7 | macedonia titus | How does the arrival of Titus affect the claim about joy in tribulation?
The writers recall unrest in Macedonia, conflicts outside and fears within. Comfort comes through Titus and through the account he brings of the readers' own response. Those are two grounds for comfort during distress. The presence of joy therefore need not date the end of the distress. -/
theorem macedonia (distress joy : Catalog.Entry → Prop)
    (arrived reported : Talmud.Person → Catalog.Entry → Prop)
    (trial : distress Catalog.macedonia)
    (visit : arrived Catalog.titus Catalog.macedonia)
    (news : reported Catalog.titus Catalog.macedonia)
    (effect : ∀ p, arrived Catalog.titus p → reported Catalog.titus p → joy p) :
    ¬ ∀ p, distress p → ¬ joy p := by
  exact fun h => h _ trial (effect _ visit news)

/-! 2Co.7.7 2Co.7.8 2Co.7.9 |  | Could the writer have regretted the letter and now welcome its outcome?
The language about possible earlier regret is followed by a denial of present regret. Paul acknowledges temporary pain and welcomes the change it brought. Conditional on the earlier regret, the two assessments therefore require distinct times. The proof leaves that earlier condition hypothetical. -/
theorem regret (regrets : Nat → Prop)
    (thenTime now : Nat)
    (gladAtChange : Prop)
    (present : ¬ regrets now)
    (result : gladAtChange) : gladAtChange ∧ (regrets thenTime → thenTime ≠ now) := by
  exact ⟨result,fun h eq => present (eq ▸ h)⟩

/-! 2Co.7.9 2Co.7.10 |  | Why does the mere presence of sorrow fail to determine the outcome?
The writer distinguishes sorrow according to God leading to penance and salvation from worldly sorrow leading to death. In a comparison with both kinds and incompatible outcomes, one common description as sorrow does not force a common outcome. The two instances are hypothetical tests of the contrast. -/
theorem twoSorrows (sorrow penance salvation death : Nat → Prop)
    (a b : Nat)
    (first : sorrow a ∧ penance a)
    (second : sorrow b ∧ death b)
    (fruit : penance a → salvation a)
    (contrast : death b → ¬ salvation b) : a ≠ b ∧ ¬ (∀ x, sorrow x → salvation x) := by
  grind

/-! 2Co.7.10 2Co.7.11 |  | How many effects are set before the concluding assessment of the matter?
Beginning with carefulness, Paul adds six further descriptions of the readers' response. The list contains seven distinct expressions. Fear precedes desire and zeal follows it. The tally is of expressions and does not claim seven distinct actions or seven actors. -/
theorem evidence :
    let effects := ["carefulness","defence","indignation","fear","desire","zeal","revenge"]
  effects.length = 7 ∧ effects.Nodup ∧ (effects.drop 3).take 3 = ["fear","desire","zeal"] := by
  decide

/-! 2Co.7.11 2Co.7.12 2Co.7.13 |  | Does Paul say that his own wrong prompted the letter?
The text distinguishes the one who did the wrong from the one who suffered it, then names the purpose of showing care before God. The grammatical subject of writing is not thereby assigned the role of wrongdoer. Two assignments with the same writer and different offenders test what the distinction by itself establishes. -/
theorem parties :
    ∃ writer victim first second : Nat, first ≠ victim ∧ second ≠ victim ∧ writer = first ∧ writer ≠ second := by
  exact ⟨1,0,1,2,by decide,by decide,rfl,by decide⟩

/-! 2Co.7.13 2Co.7.14 2Co.7.15 2Co.7.16 | titus | What confirms the earlier speech to Titus about the readers?
Paul rejoices that the readers refreshed the spirit of Titus. He says his earlier boasting to Titus proved true, then describes the visitor remembering the reception and obedience he encountered. The prior claim and the later evidence belong to different times while referring to the same people. -/
theorem confidence (boast memory : Talmud.Person → Nat)
    (refreshed confirmed : Talmud.Person → Prop)
    (sequence : boast Catalog.titus < memory Catalog.titus)
    (welcome : refreshed Catalog.titus)
    (report : confirmed Catalog.titus) :
    refreshed Catalog.titus ∧ confirmed Catalog.titus ∧ boast Catalog.titus ≠ memory Catalog.titus := by
  exact ⟨welcome,report,Nat.ne_of_lt sequence⟩

end Bible.SecondCorinthTitus
