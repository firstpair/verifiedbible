import Bible.Catalog
import VerifiedTalmud.SabbathKeeperForgiven
import VerifiedTalmud.MyHonorers

namespace Bible.SignAndSanctuary

/-! Isa.56.2 Isa.56.4 Isa.56.6 | sabbath | Can the earlier conduct by itself distinguish the two outcomes in the discussion of keeping the day?
Isaias names keeping the sabbath among the descriptions of the blessed person, eunuchs and strangers. The Talmud’s particular claim about forgiveness holds the present observance fixed while varying the case of earlier idolatry. Both cases together give exactly the same condition on observance. -/
theorem keeper (keeps : Catalog.Entry → Bool) :
    (∀ past, Talmud.SabbathKeeperForgiven.forgiven (keeps Catalog.sabbath) past = true) ↔
      keeps Catalog.sabbath = true := by
  constructor
  · intro h
    exact (Talmud.SabbathKeeperForgiven.textualCase _ true).2.mp (h true)
  · intro h past
    exact (Talmud.SabbathKeeperForgiven.textualCase _ past).2.mpr h

/-! Isa.58.13 | sabbath | What distinction does the discussion draw about pursuing one’s affairs on the day of rest?
The text connects honoring the day with leaving one’s own pursuits. In the imported model a personal pursuit is allowed under the exception for a heavenly purpose. Its absence together with a personal pursuit is exactly the case excluded. -/
theorem affairs (personal holy : Catalog.Entry → Bool) :
    Talmud.MyHonorers.allowed (personal Catalog.sabbath) (holy Catalog.sabbath) = false ↔
      personal Catalog.sabbath = true ∧ holy Catalog.sabbath = false := by
  obtain ⟨no,yes⟩ := (Talmud.MyHonorers.consequence true).2
  cases personal Catalog.sabbath
  · rw [(Talmud.MyHonorers.textualCase _).2]
    simp
  · cases holy Catalog.sabbath
    · rw [no]
      decide
    · rw [yes]
      decide

/-! Isa.1.13 Isa.66.23 Lam.1.7 Lam.2.6 Hos.2.11 | sabbath | Do descriptions of lost observance exclude later worship at recurring times?
The former feasts are mocked or forgotten, and Osee speaks of an end to mirth. Isaias distinguishes a rejection of the assemblies from a later prospect of worship. If the latter recurs at every sabbath from a later point, the earlier interruption can still be represented. -/
theorem times (lost renewed : Nat)
    (later : lost < renewed) :
    ∃ held : Catalog.Entry → Nat → Prop, ¬ held Catalog.sabbath lost ∧ ∀ n, held Catalog.sabbath (renewed + n) := by
  refine ⟨fun _ n => renewed ≤ n, Nat.not_le_of_lt later, ?_⟩
  intro n
  omega

def plural (k : Catalog.Entry) := if k = Catalog.sabbath then ["שבתותי","שבתתי"] else []

/-! Ezk.20.12 Ezk.20.13 Ezk.20.16 Ezk.20.20 Ezk.20.21 Ezk.20.24 | sabbath | How does the description of the second generation repeat that of the first?
The gift as a sign is followed by two reports of profanation. The renewed injunction is again followed by two reports. The first of the four accusations spells “my sabbaths” with one fewer letter. All four have the same verb in the Hebrew account. -/
theorem twoGroups :
    let first := [["שבתותי","נתתי"],["שבתתי","חללו"],["שבתותי","חללו"]]
    let second := [["שבתותי","קדשו"],["שבתותי","חללו"],["שבתותי","חללו"]]
    ((first ++ second).filterMap List.head?).all (plural Catalog.sabbath).contains = true ∧
      first.tail.map List.getLast? = second.tail.map List.getLast? ∧ first.tail ≠ second.tail ∧
      (first ++ second).flatten.count "חללו" = 4 := by
  decide

/-! Ezk.21.23 | sabbath | Does the phrase about leisure of sabbaths have either spelling used for the sabbaths in the preceding chapter?
Douay uses that expression in the description of the oracle. The corresponding Hebrew in 21:28 has שבעי שבעות. Neither spelling matches the two forms in chapter 20. The subject index follows the wording a Douay reader encounters. -/
theorem oracle :
    let oracle := ["בעיניהם","שבעי","שבעות","להם","והוא","מזכיר","עון"]
    (oracle.drop 1).take 2 = ["שבעי","שבעות"] ∧ oracle.filter (plural Catalog.sabbath).contains = [] := by
  decide

/-! Ezk.22.8 Ezk.22.26 Ezk.23.38 Ezk.44.24 Ezk.45.17 | sabbath | Can the later duty of the priests be inferred to have been carried out merely from the instruction?
The accusation joins neglect of holy things and profanation of sabbaths. The later instruction requires the priests to sanctify them, and the prince is assigned offerings. A duty and its violation do not imply that every duty is performed. -/
theorem duties (required kept : Catalog.Entry → Prop)
    (law : required Catalog.sabbath)
    (failure : ¬ kept Catalog.sabbath) : ¬ (∀ d, required d → kept d) := by
  exact fun all => failure (all _ law)

/-! Ezk.46.1 Ezk.46.2 Ezk.46.12 | sabbath | Why does the gate opening for a voluntary offering give no fixed closing hour for the sabbath?
The prince’s voluntary offering follows the sabbath form, yet the gate closes after his exit. The earlier instruction leaves it open until evening. If the closing on exit is earlier than evening, the two closing times cannot be identified. The calculation assumes that ordering explicitly. -/
theorem close (close : Catalog.Entry → Nat)
    (voluntary evening : Nat)
    (leaveOpen : evening ≤ close Catalog.sabbath)
    (early : voluntary < evening) : voluntary < close Catalog.sabbath := by
  omega

end Bible.SignAndSanctuary
