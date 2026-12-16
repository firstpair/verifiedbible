
namespace Bible.EstherLetters

/-! Est.13.1 Est.16.1 | artaxerxes-esther india cush | Does either letter address more provinces than the other?
Both greetings give the same number and geographic endpoints. Equal numbers do not by themselves identify individual recipients. -/
theorem reach (first second : Nat) (a : first = 127) (b : second = 127) : first = second ∧ ¬ first < second := by
  omega

/-! Est.13.2 Est.13.3 Est.13.4 Est.13.5 Est.13.6 Est.13.7 Est.16.2 Est.16.3 Est.16.4 Est.16.5 Est.16.6 Est.16.7 Est.16.8 Est.16.10 Est.16.11 Est.16.12 Est.16.13 Est.16.14 Est.16.15 Est.16.16 | haman mordecai esther | Which premise of the first letter is undermined by the second?
The first letter takes the adviser’s allegation of disobedience as a reason for collective suspicion. The later letter reports lawful conduct. An instance of a law-abiding subject defeats a universal allegation. -/
theorem advice {Subject : Type} (lawful : Subject → Prop) (w : Subject) (h : lawful w) :
    ¬ (∀ person, ¬ lawful person) := by
  exact fun all => all w h

/-! Est.16.7 Est.16.8 Est.16.9 Est.16.17 Est.16.18 Est.16.19 | artaxerxes-esther haman | How does the new letter direct its readers to handle the old one?
A change in judgment is explained by changed information. The letter explicitly voids the former direction. A reader following the latest applicable direction cannot treat the revoked one as still binding. -/
theorem change (issued revoked : Bool) (r : revoked = true) : (issued && !revoked) = false := by
  simp [r]

/-! Est.13.6 Est.16.20 Est.10.13 | adar purim | Do the letters give identical dates?
Keep the Douay dates distinct. The first letter says the fourteenth and the second says the thirteenth. The celebration begins one day after the second date. This comparison preserves a textual difference. -/
theorem dates (first second start : Nat) (a : first = 14) (b : second = 13) (c : start = 14) : first ≠ second ∧ second + 1 = start := by
  omega

/-! Est.16.21 Est.16.22 Est.16.23 Est.16.24 Est.9.26 Est.9.27 Est.9.28 | purim | Does a single celebration fulfill an instruction to remember every year?
The letter extends the observance into the future. A missed later year is enough to refute compliance in every year, even if the first observance occurred. -/
theorem annual (kept : Nat → Prop) (first : kept 0) (later : Nat) (miss : ¬ kept later) :
    later ≠ 0 ∧ ¬ (∀ year, kept year) := by
  exact ⟨fun eq => miss (eq.symm ▸ first), fun all => miss (all later)⟩

/-! Est.13.8 Est.13.9 Est.13.10 Est.13.11 Est.13.15 Est.13.16 Est.13.17 Est.13.18 | mordecai abraham | What role does the claim about irresistible power play in Mordecai’s prayer?
The prayer distinguishes ability from intention. In the conditional argument no opposition can defeat a decision to save. The petition asks for that decision. -/
theorem appeal (wills opposed : Prop) (power : wills → ¬ opposed) : ¬ (wills ∧ opposed) := by
  exact fun h => power h.1 h.2

/-! Est.13.12 Est.13.13 Est.13.14 | mordecai haman | Does the refusal to bow entail refusal of every form of service?
Mordecai distinguishes a form of service he says he would undertake from the worship he refuses. A willingness to serve alongside a refusal to worship defeats the proposed implication. -/
theorem refusal (serve worship : Prop) (s : serve) (w : ¬ worship) : ¬ (¬ worship → ¬ serve) := by
  exact fun h => h w s

/-! Est.14.1 Est.14.2 Est.14.3 Est.14.4 Est.14.5 Est.14.6 Est.14.7 Est.14.15 Est.14.16 Est.14.17 Est.14.18 Est.14.19 | esther abraham | Is the queen’s public role sufficient to infer her private preference?
Esther contrasts her necessary appearances and her distress. Represent these as separate predicates. An appearance under obligation supplies a counterexample to an inference of delight. -/
theorem distress (appears delights : Prop) (a : appears) (d : ¬ delights) : ¬ (appears → delights) := by
  exact fun h => d (h a)

/-! Est.14.8 Est.14.9 Est.14.10 Est.14.11 Est.14.12 Est.14.13 Est.14.14 Est.15.1 Est.15.2 Est.15.3 | esther mordecai | Which two parts of Mordecai’s instruction are reflected in Esther’s petition?
He asks her to call on God and to speak to the king. Asking for well-ordered speech fulfills the first step and prepares the second. The request alone does not report a completed audience. -/
theorem petition (prays speaks : Prop) (p : prays) : (prays ∧ speaks) ↔ speaks := by
  exact ⟨And.right, fun s => ⟨p,s⟩⟩

/-! Est.15.4 Est.15.5 Est.15.6 Est.15.7 Est.15.8 Est.15.9 Est.15.10 Est.15.16 Est.15.17 Est.15.18 Est.15.19 | esther | How can an outwardly cheerful entrance accompany fear?
The narrator reports both the outward colour and the inward distress. Esther later describes her fear. Taking both observations together excludes the inference that a cheerful appearance guarantees calm. -/
theorem appearance (cheer fear : Prop) (c : cheer) (f : fear) : ¬ (cheer → ¬ fear) := by
  exact fun h => h c f

/-! Est.15.11 Est.15.12 Est.15.13 Est.15.14 Est.15.15 Est.4.11 Est.5.2 | esther | What follows from an exception for Esther?
The king assures her that the rule does not apply to her. An exception defeats an unrestricted universal statement without settling the rule for any other particular person. -/
theorem exception {Person : Type} (applies : Person → Prop) (queen : Person) (h : ¬ applies queen) : ¬ (∀ p, applies p) := by
  exact fun all => h (all queen)

end Bible.EstherLetters
