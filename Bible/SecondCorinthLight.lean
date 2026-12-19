import Bible.Catalog

namespace Bible.SecondCorinthLight

/-! 2Co.4.1 2Co.4.2 2Co.4.3 2Co.4.4 | jesus | Who is responsible for obscurity in the two descriptions?
The writers renounce concealment and the manipulation of the word. They then allow that the gospel may be hidden to those whose perception is described as blinded. A hearer lacking sight of the glory of Christ supplies a possible case of obscurity even when concealment by the speaker is denied. -/
theorem hidden (conceals : Prop)
    (hidden blinded : Nat → Prop)
    (perceives : Nat → Talmud.Person → Prop)
    (denial : ¬ conceals)
    (caseGiven : ∃ n, hidden n ∧ blinded n)
    (effect : ∀ n, blinded n → ¬ perceives n Catalog.jesus) :
    ∃ n, hidden n ∧ ¬ perceives n Catalog.jesus ∧ ¬ conceals := by
  obtain ⟨n,h,b⟩ := caseGiven
  exact ⟨n,h,effect n b,denial⟩

/-! 2Co.4.4 2Co.4.5 2Co.4.6 Gen.1.3 | jesus paul | Which person is the subject of preaching and which is the servant?
Paul names Christ as the image of God, disclaims preaching himself, and identifies himself with the servants. Recalling the command for light in Genesis, he speaks of knowledge in the face of Jesus. The preacher and the subject cannot be interchanged while preserving those assignments. -/
theorem faces (proclaimed servant glorySeenIn : Talmud.Person → Prop)
    (message : proclaimed Catalog.jesus ∧ ¬ proclaimed Catalog.paul)
    (work : servant Catalog.paul)
    (light : glorySeenIn Catalog.jesus) :
    servant Catalog.paul ∧ glorySeenIn Catalog.jesus ∧ ¬ (∀ p, servant p → proclaimed p) := by
  exact ⟨work,light,fun h => message.2 (h _ work)⟩

/-! 2Co.4.6 2Co.4.7 |  | What can carrying a treasure establish about the source of its power?
The writers describe treasure carried in earthen vessels and locate the excellence of the power with God. One vessel bearing a gift whose source lies elsewhere disproves the assumption that the bearer must supply what it carries. The earthen vessel here is part of the comparison. -/
theorem vessels (carries : Nat → Nat → Prop)
    (source : Nat → Nat)
    (vessel treasure god : Nat)
    (held : carries vessel treasure)
    (origin : source treasure = god)
    (apart : god ≠ vessel) : ¬ ∀ x y, carries x y → source y = x := by
  exact fun h => apart (origin.symm.trans (h _ _ held))

/-! 2Co.4.8 2Co.4.9 |  | What is denied in the four pairs of hardships?
The report sets each experience beside a worse outcome denied, from tribulation through being cast down. Given a pair at each of four positions, every one is a counterexample to the corresponding claim that the first inevitably produces the second. No ordering of the hardships by severity is assumed. -/
theorem pairs (experienced outcome : Fin 4 → Prop)
    (report : ∀ i, experienced i ∧ ¬ outcome i) : ∀ i, ¬ (experienced i → outcome i) := by
  exact fun i h => (report i).2 (h (report i).1)

/-! 2Co.4.10 2Co.4.11 2Co.4.12 | jesus | Does the purpose of being exposed to death require the disappearance of mortal flesh?
The repeated purpose is the manifestation of the life of Jesus precisely in a mortal body. Paul then distinguishes death working in the writers and life in the readers. In a case where the stated purpose is realized in the bearer, mortality cannot exclude that manifestation. -/
theorem manifest (mortal carriesDeath : Nat → Prop)
    (manifests : Nat → Talmud.Person → Prop)
    (writer : Nat)
    (report : mortal writer ∧ carriesDeath writer)
    (purposeMet : carriesDeath writer → manifests writer Catalog.jesus) :
    ¬ ∀ n, mortal n → ¬ manifests n Catalog.jesus := by
  exact fun all => all _ report.1 (purposeMet report.2)

/-! 2Co.4.13 2Co.4.14 2Co.4.15 Psa.115.1 | jesus | How does the Psalm's first-person inference become a plural declaration?
The quotation links belief to speech. The writers take up this link in the plural and place beside it the hope that the one who raised Jesus will raise them with him and present them with the readers. Given the two premises, the writers can speak while the shared presentation remains future. -/
theorem believed (believe speak presented : Prop)
    (raised : Talmud.Person → Prop)
    (faith : believe)
    (pattern : believe → speak)
    (basis : raised Catalog.jesus)
    (promise : raised Catalog.jesus → presented) : speak ∧ presented := by
  exact ⟨pattern faith,promise basis⟩

/-! 2Co.4.1 2Co.4.16 2Co.4.17 2Co.4.18 |  | Do outward decay and inward renewal contradict each other?
Paul repeats the refusal to faint, contrasting outward decay with daily renewal and the present trial with eternal glory. Use two measures over the same pair of days. A decrease in the outer measure and an increase in the inner one preclude treating them as a single measure at both times. -/
theorem duration (outward inward : Nat → Nat)
    (t : Nat)
    (decay : outward (t+1) < outward t)
    (renewal : inward t < inward (t+1)) :
    ¬ (outward t = inward t ∧ outward (t+1) = inward (t+1)) := by
  omega

end Bible.SecondCorinthLight
