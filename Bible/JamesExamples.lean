import Bible.Catalog
import Bible.James
import Bible.JamesSpeech

namespace Bible.JamesExamples

/-! Jas.1.1 Jas.1.2 Jas.1.3 Jas.1.4 Jas.2.1 Jas.2.2 Jas.2.3 Jas.2.4 Jas.2.5 | james-g2385i jesus | Does the number of tribes limit the prohibition of partiality to the wealthy?
James introduces himself as a servant of Jesus and addresses twelve dispersed tribes. Applying the prohibition of partiality to every tribe, any two rich and poor hearers in the same tribe have the same claim to a seat under the proposed impartial rule. The twelve tribes are counted independently of their wealth. -/
theorem scattered (servant : Talmud.Person → Talmud.Person → Prop)
    (greeting : servant Catalog.«james-g2385i» Catalog.jesus)
    (seat : Fin 12 → Bool → Nat)
    (impartial : ∀ t, seat t true = seat t false) :
    servant Catalog.«james-g2385i» Catalog.jesus ∧ ¬∃ t, seat t true < seat t false := by
  refine ⟨greeting,?_⟩
  rintro ⟨t,h⟩
  exact Nat.ne_of_lt h (impartial t)

/-! Jas.2.21 Jas.2.22 Jas.2.23 Jas.2.24 Gen.15.6 Gen.22.9 | abraham isaac | How are the crediting of faith and its completion by works attributed to one person?
Genesis names Abraham as the believer and Isaac as the son bound on the altar. Applying the two premises in James to this same Abraham gives both credited belief and faith made complete in the action. The altar episode is kept distinct from the earlier reckoning. -/
theorem altar (believes credited completed : Talmud.Person → Prop)
    (offers : Talmud.Person → Talmud.Person → Prop)
    (faith : believes Catalog.abraham)
    (altar : offers Catalog.abraham Catalog.isaac)
    (reckoning : ∀ p, believes p → credited p)
    (cooperation : ∀ p, believes p → offers p Catalog.isaac → completed p) :
    credited Catalog.abraham ∧ completed Catalog.abraham := by
  exact James.abraham _ _ _ _ (reckoning _) (cooperation _) altar faith

/-! Jas.2.25 Jas.2.26 Jos.2.1 Jos.2.15 Jos.2.16 | joshua jericho rahab | How does Rahab’s example supply the action in the analogy of faith and works?
Joshua sends two men to Jericho. Rahab receives them and provides a different way out. The two actions together give an instance of works. A lack of works cannot be inferred from the example. -/
theorem otherWay (sends : Talmud.Person → Catalog.Entry → Nat → Prop)
    (mission : sends Catalog.joshua Catalog.jericho 2)
    (receives directs works : Talmud.Person → Prop)
    (host : receives Catalog.rahab)
    (route : directs Catalog.rahab)
    (criterion : ∀ p, receives p ∧ directs p → works p) :
    sends Catalog.joshua Catalog.jericho 2 ∧ works Catalog.rahab ∧ ¬∀ p, ¬works p := by
  have w := (James.rahab _ _ _ (criterion _) host route).1
  exact ⟨mission,w,fun no => no _ w⟩

/-! Jas.5.10 Jas.5.11 Job.1.20 Job.1.21 Job.1.22 Job.42.10 | job | What universal exclusion does the example of Job disprove?
James calls the enduring blessed and invokes Job’s patience. With the suffering and endurance of Job as the particular witness, suffering cannot by itself exclude someone from the blessing. The same shared key identifies Job of Uz. -/
theorem patience (suffers endures blessed : Talmud.Person → Prop)
    (report : suffers Catalog.job ∧ endures Catalog.job)
    (rule : ∀ p, endures p → blessed p) :
    blessed Catalog.job ∧ ¬∀ p, suffers p → ¬blessed p := by
  exact ⟨rule _ report.2,JamesSpeech.patience _ _ _ Catalog.job report rule⟩

end Bible.JamesExamples
