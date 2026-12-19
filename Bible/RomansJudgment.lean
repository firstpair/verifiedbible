import Bible.Catalog

namespace Bible.RomansJudgment

/-! Rom.2.1 Rom.2.2 Rom.2.3 |  | What happens when the judge does what he condemns?
The opening turns the preceding charge back on a person who judges someone else and does the same things. If judgment reaches everyone who does them, holding the role of judge cannot secure an exception. The person judging provides a witness against that exception. -/
theorem judge (judges : Nat → Nat → Prop)
    (does answerable : Nat → Prop)
    (a b : Nat)
    (charge : judges a b)
    (alike : does a ∧ does b)
    (truth : ∀ n, does n → answerable n) :
    answerable b ∧ ¬ (∀ n, judges n b → ¬ answerable n) := by
  exact ⟨truth b alike.2,fun h => h a charge (truth a alike.1)⟩

/-! Rom.2.4 Rom.2.5 Rom.2.6 |  | Can patience be read as a guarantee against a later reckoning?
Goodness and patience lead toward penance. The next sentence considers a person who remains hard of heart and stores up wrath for the day of judgment. In this case a present delay and a future reckoning are compatible. An invitation alone is insufficient to infer a change of heart. -/
theorem delay (patience called repented storesUp : Prop)
    (kindness : patience)
    (purpose : patience → called)
    (hard : ¬ repented)
    (account : ¬ repented → storesUp) : called ∧ storesUp ∧ ¬ (called → repented) := by
  grind

/-! Rom.2.6 Rom.2.7 Rom.2.8 Rom.2.9 Rom.2.10 Rom.2.11 | judah greeks-nt | What changes when the person doing good or evil belongs to the other people?
The passage assigns life to perseverance in good and indignation to disobedience. It then repeats the order of Jew and Greek for both trouble and peace. The same outcome rules apply when the roles of two people are exchanged. -/
theorem impartial (line : Nat → Talmud.Person → Prop)
    (among : Nat → Catalog.Entry → Prop)
    (good evil peace trouble : Nat → Prop)
    (j g : Nat)
    (pair : line j Catalog.judah ∧ among g Catalog.«greeks-nt»)
    (reward : ∀ n, good n → peace n)
    (cost : ∀ n, evil n → trouble n) :
    line j Catalog.judah ∧ among g Catalog.«greeks-nt» ∧ (good j ∧ evil g → peace j ∧ trouble g) ∧ (good g ∧ evil j → peace g ∧ trouble j) := by
  exact ⟨pair.1,pair.2,fun h => ⟨reward _ h.1,cost _ h.2⟩,fun h => ⟨reward _ h.1,cost _ h.2⟩⟩

/-! Rom.2.12 Rom.2.13 |  | How do the two cases of sin cover someone whose relation to the law is unknown?
One clause treats sin without the law and another treats sin under it. Dividing on possession of the law accounts for both. The next verse assigns weight to doing. Hearing by itself cannot block either consequence in the first division. -/
theorem hearing (sinned underLaw perish judged : Prop)
    (outside : sinned → ¬ underLaw → perish)
    (inside : sinned → underLaw → judged) :
    sinned → (perish ∧ ¬ underLaw) ∨ (judged ∧ underLaw) := by
  grind

/-! Rom.2.13 Rom.2.14 Rom.2.15 Rom.2.16 | gentile jesus | What can the Gentile example show about the work written in the heart?
The Gentiles in the example do by nature what the law prescribes while lacking the law. Their conscience bears witness and their thoughts may accuse or defend. Paul places judgment of secrets through Jesus in this setting. An inner witness can occur without possession of the written law. -/
theorem witness (hasLaw doesWork witness : Catalog.Entry → Prop)
    (judgeSecrets : Talmud.Person → Prop)
    (conduct : ¬ hasLaw Catalog.gentile ∧ doesWork Catalog.gentile)
    (mark : ∀ g, ¬ hasLaw g → doesWork g → witness g)
    (day : judgeSecrets Catalog.jesus) :
    judgeSecrets Catalog.jesus ∧ ¬ (∀ g, witness g → hasLaw g) := by
  exact ⟨day,fun h => conduct.1 (h _ (mark _ conduct.1 conduct.2))⟩

/-! Rom.2.17 Rom.2.18 Rom.2.19 Rom.2.20 Rom.2.21 Rom.2.22 Rom.2.23 | judah | What tests the claim to guide those in darkness?
The addressee bears the Jewish name, knows the law and claims to instruct others. Paul tests that claim with theft, adultery and sacrilege. Even one breach of a prohibition one teaches defeats a claim to practice every prohibition taught. -/
theorem teacher (called : Talmud.Person → Prop)
    (forbids does : Nat → Prop)
    (theft adultery sacrilege : Nat)
    (address : called Catalog.judah)
    (teaching : forbids theft ∧ forbids adultery ∧ forbids sacrilege)
    (breach : does theft ∨ does adultery ∨ does sacrilege) :
    called Catalog.judah ∧ ¬ (∀ act, forbids act → ¬ does act) := by
  grind

/-! Rom.2.23 Rom.2.24 | gentile | How does the charge reach beyond the person boasting in the law?
Paul first connects transgression by the one who boasts with dishonour to God. He then cites the reproach to the name among the Gentiles. Those among whom a report circulates and the person held responsible have different roles in the argument. -/
theorem honour (boasts transgresses dishonour : Prop)
    (reproachAmong : Catalog.Entry → Prop)
    (conduct : boasts ∧ transgresses)
    (effect : boasts → transgresses → dishonour)
    (report : dishonour → reproachAmong Catalog.gentile) :
    dishonour ∧ reproachAmong Catalog.gentile := by
  grind

/-! Rom.2.25 Rom.2.26 Rom.2.27 |  | Can the two people in the comparison exchange their standing?
Consider a marked person who breaks the law and an unmarked person who fulfills it. Applying the two counting rules to that pair reverses their standing under the sign. The reversal explains how the second could judge the first. -/
theorem reversal (marked keeps counted : Nat → Prop)
    (a b : Nat)
    (first : marked a ∧ ¬ keeps a)
    (second : ¬ marked b ∧ keeps b)
    (loss : ∀ n, marked n → ¬ keeps n → ¬ counted n)
    (credit : ∀ n, ¬ marked n → keeps n → counted n) : a ≠ b ∧ ¬ counted a ∧ counted b := by
  grind

/-! Rom.2.28 Rom.2.29 | judah | Whose praise goes with the inward description?
Paul closes the comparison by speaking of the Jew inwardly and circumcision of the heart in spirit. On his criterion, divine praise attaches to that inward description. An outward designation alone leaves the inward condition to be tested. -/
theorem heart (outward inward praised : Talmud.Person → Prop)
    (criterion : praised Catalog.judah ↔ inward Catalog.judah) :
    (outward Catalog.judah ∧ ¬ inward Catalog.judah → ¬ praised Catalog.judah) ∧ (inward Catalog.judah → praised Catalog.judah) := by
  grind

end Bible.RomansJudgment
