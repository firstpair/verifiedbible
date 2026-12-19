import Bible.Catalog

namespace Bible.FirstCorinthSpeech

/-! 1Co.14.1 1Co.14.2 1Co.14.3 1Co.14.4 1Co.14.5 |  | What exception matters to the comparison between a tongue and prophecy?
Paul encourages both, prefers prophecy in the assembly, and names interpretation as an exception. A tongue may build up the speaker while the community lacks access to it. In the uninterpreted case, the difference between self and community is enough to account for the preference under the stated aim. -/
theorem listeners (tongue interpreted speakerBuilt churchBuiltByTongue churchBuiltByProphecy : Prop)
    (voice : tongue)
    (alone : tongue → speakerBuilt)
    (need : tongue → churchBuiltByTongue → interpreted)
    (prophecy : churchBuiltByProphecy) :
    ¬ interpreted → speakerBuilt ∧ churchBuiltByProphecy ∧ ¬ churchBuiltByTongue := by
  grind

/-! 1Co.14.5 1Co.14.6 |  | What would have to be missing for the proposed visit to bring no benefit of the stated kind?
Paul lists revelation, knowledge, prophecy and teaching as ways his speech might benefit the listeners. Reading the list as a necessary disjunction makes absence of all four sufficient to defeat the proposed benefit. Absence of only one is a different test. -/
theorem profit (benefit revelation knowledge prophecy teaching : Prop)
    (need : benefit → revelation ∨ knowledge ∨ prophecy ∨ teaching) :
    ¬ revelation ∧ ¬ knowledge ∧ ¬ prophecy ∧ ¬ teaching → ¬ benefit := by
  grind

/-! 1Co.14.7 1Co.14.8 1Co.14.9 |  | How does an indistinct trumpet make the comparison with speech work?
The pipe and harp illustrate the need for distinctions. For the trumpet take two different orders producing the very same sound. A hearer given only that sound cannot recover both orders correctly. The model makes intelligibility depend on whether the signal preserves the distinction. -/
theorem signal (sound : Nat → Nat)
    (advance halt : Nat)
    (orders : advance ≠ halt)
    (confused : sound advance = sound halt) :
    ¬ ∃ hear : Nat → Nat, hear (sound advance) = advance ∧ hear (sound halt) = halt := by
  rintro ⟨hear,a,h⟩
  exact orders (a.symm.trans ((congrArg hear confused).trans h))

/-! 1Co.14.9 1Co.14.10 1Co.14.11 1Co.14.12 |  | Is a voice without significance just because a hearer cannot understand it?
Paul speaks of many voices and describes reciprocal foreignness when the force of the voice is unknown. Failure to understand can occur on the hearer's side while the voice still has significance. This possibility motivates attention to the community's understanding. -/
theorem strangers (meaningful understood speakerForeign listenerForeign : Prop)
    (voice : meaningful)
    (limit : ¬ understood)
    (relation : ¬ understood → speakerForeign ∧ listenerForeign) :
    speakerForeign ∧ listenerForeign ∧ ¬ (meaningful → understood) := by
  grind

/-! 1Co.14.13 1Co.14.14 1Co.14.15 |  | What more does the proposed prayer ask for?
Prayer in a tongue is described as prayer of the spirit with understanding unfruitful. Paul directs the speaker to pray for interpretation and resolves to pray and sing with both spirit and understanding. A practice satisfying only the first condition falls short of the paired aim. -/
theorem prayer (spirit understanding : Nat → Prop)
    (before afterPrayer : Nat)
    (initial : spirit before ∧ ¬ understanding before)
    (aim : spirit afterPrayer ∧ understanding afterPrayer) :
    before ≠ afterPrayer ∧ ¬ (∀ x, spirit x → understanding x) := by
  grind

/-! 1Co.14.16 1Co.14.17 |  | Can a well-spoken thanksgiving leave the hearer unable to answer?
The person at the place of the unlearned cannot knowingly respond Amen without understanding what was said. Paul explicitly grants the quality of the thanksgiving while denying the other's edification. The hearer's response cannot be guaranteed by the speaker's quality alone. -/
theorem amen (goodThanks knows canAnswer builtUp : Prop)
    (quality : goodThanks)
    (barrier : ¬ knows)
    (need : canAnswer → knows)
    (effect : ¬ builtUp) : ¬ canAnswer ∧ ¬ (goodThanks → builtUp) := by
  grind

/-! 1Co.14.18 1Co.14.19 1Co.14.20 |  | What does the numerical comparison say about instruction by length?
Paul contrasts five intelligible words for instruction with ten thousand in a tongue. The longer speech contains two thousand times as many words. Taking his preference in church as an ordering of the two speeches rules out strict increase of preference with word count in every case. -/
theorem five (value : Nat → Nat)
    (preference : value 10000 < value 5) :
    10000 = 2000 * 5 ∧ ¬ (∀ a b, a < b → value a < value b) := by
  exact ⟨by decide,fun h => Nat.lt_asymm preference (h _ _ (by decide : 5 < 10000))⟩

end Bible.FirstCorinthSpeech
