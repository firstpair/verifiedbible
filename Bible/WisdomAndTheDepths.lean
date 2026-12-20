import Bible.Catalog

namespace Bible.WisdomAndTheDepths

/-! Wis.1.14 Wis.2.1 Wis.5.14 | sheol | Whose argument is it that no one is known to have come back?
Wisdom introduces the speakers as reasoning wrongly and later attributes words to sinners in hell. The report of an assertion can be true while what is asserted is false. Separating speaker and narrator avoids converting the first speech into an axiom of the book. -/
theorem whoSays (says : Prop → Prop)
    (returned : Talmud.Person → Catalog.Entry → Prop)
    (report : says (¬ ∃ p, returned p Catalog.sheol))
    (counter : ∃ p, returned p Catalog.sheol) : ¬ ∀ claim, says claim → claim := by
  exact fun h => h _ report counter

/-! Wis.10.18 Wis.10.19 Wis.17.13 | red-sea sheol | Does language about the depth establish a single physical location for all three images?
The Red Sea crossing and drowning are followed by the phrase about the depth of hell. Later the comparison concerns the deepest hell and sleep. The nouns name different settings. Comparing the phrases does not assign a geographical location to the last image. -/
theorem redSea :
    let phrases : List (Catalog.Entry × String) := [(Catalog.«red-sea»,"through"),
      (Catalog.sheol,"from the depth"),(Catalog.sheol,"from the lowest and deepest")]
    (phrases.map Prod.fst).eraseDups.length = 2 ∧
      (phrases.map Prod.snd).Nodup ∧ (phrases.map Prod.fst).count (Catalog.sheol) = 2 := by
  decide

/-! Sir.9.17 Sir.14.12 Sir.14.17 Sir.21.11 | sheol | What time remains for the act of justice urged in Ecclesiasticus?
The warnings join the urgency of doing justice with the end of the sinner’s road. On the assumption that work must precede descent, a last opportunity on the immediately preceding day leaves no strictly intermediate whole day. -/
theorem before (limit : Catalog.Entry → Nat)
    (last : Nat)
    (endDay : limit Catalog.sheol = last + 1) :
    last < limit Catalog.sheol ∧ ¬ ∃ d : Nat, last < d ∧ d < limit Catalog.sheol := by
  omega

/-! Sir.28.25 Sir.51.7 Sir.51.9 | sheol | Does the preference in the warning about the tongue imply that descent is desirable?
The warning ranks the death caused by an evil tongue as worse. The prayer seeks rescue from the depths and from an unclean tongue. Ranking one danger as worse than another is consistent with wishing to avoid both. -/
theorem tongue (harm : Catalog.Entry → Nat)
    (tongue : Nat)
    (severe : harm Catalog.sheol < tongue)
    (danger : 0 < harm Catalog.sheol) :
    0 < tongue ∧ 0 < harm Catalog.sheol ∧ harm Catalog.sheol ≠ tongue := by
  omega

end Bible.WisdomAndTheDepths
