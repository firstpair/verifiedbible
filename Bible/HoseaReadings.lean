namespace Bible.HoseaReadings

/-! Hos.2.2 Hos.2.3 Hos.2.14 Hos.2.15 | hosea | Does wilderness always mean abandonment?
The warning imagines a desolate landscape. The later promise places a conversation and an opening of hope in the wilderness. Under the promise, one wilderness encounter suffices to refute the generalization that the setting excludes hope. -/
theorem wilderness (Moment : Type) (desert hope : Moment → Prop)
    (promise : ∃ t, desert t ∧ hope t) : ¬ ∀ t, desert t → ¬ hope t := by
  obtain ⟨t,d,h⟩ := promise
  exact fun rule => rule t d h

/-! Hos.2.6 Hos.2.7 Hos.2.8 | hosea | What makes returning attractive when the paths close?
The speaker compares her former situation with the present. Blocking the path explains why the search fails. A second premise, that life was better before, supplies the stated reason for returning. -/
theorem path (before now : Nat) (blocked found : Prop) (barrier : blocked)
    (effect : blocked → ¬ found) :
    (¬ found ∧ now < before) ↔ 0 < before - now := by
  exact ⟨fun h => Nat.sub_pos_of_lt h.2,fun h => ⟨effect barrier,by omega⟩⟩

/-! Hos.4.10 | hosea | Does eating ensure satisfaction?
The oracle pairs eating with continued hunger. Even one instance of eating without being filled rules out the general implication for every meal. -/
theorem hunger (Meal : Type) (eats full : Meal → Prop)
    (warning : ∃ m, eats m ∧ ¬ full m) : ¬ ∀ m, eats m → full m := by
  obtain ⟨m,e,h⟩ := warning
  exact fun rule => h (rule m e)

/-! Hos.4.13 Hos.4.19 | hosea | What does the shade explain?
Shade explains the choice of a site. The sacrifices there become grounds for shame. The two links can be composed while preserving the difference between the appeal of the site and the judgment about the practice. -/
theorem shade (shade sacrifice shame : Prop) (choice : shade → sacrifice)
    (result : sacrifice → shame) : shade → shame := by
  exact fun h => result (choice h)

/-! Hos.4.15 | hosea | Can the warning to Judah stand even if Israel goes astray?
The warning grants Israel’s departure for the sake of argument and asks Judah to abstain. With that departure granted, compliance with the conditional turns entirely on Judah’s response. -/
theorem judah (israel judah : Prop) (given : israel) :
    (israel → ¬ judah) ↔ ¬ judah := by
  exact ⟨fun f => f given,fun h _ => h⟩

/-! Hos.5.1 | hosea | Why does the charge against the guardians carry special force?
The charge describes a reversal of duty. If anyone who watches faithfully must avoid ensnaring those entrusted to them, a single counterexample defeats a claim of universal fidelity. -/
theorem guardians (Person : Type) (entrusted caught : Person → Prop)
    (charge : ∃ p, entrusted p ∧ caught p) : ¬ ∀ p, entrusted p → ¬ caught p := by
  obtain ⟨p,e,c⟩ := charge
  exact fun h => h p e c

/-! Hos.5.11 Hos.10.13 Hos.10.15 | hosea | Which conclusions depend on the choice of a path?
One oracle explains Ephraim’s oppression by what the people followed. The later harvest image links trust in their ways to the evil they reap. Read these as two applications of a common premise about the path chosen. -/
theorem ways (path oppression harvest : Prop) :
    (path → oppression ∧ harvest) ↔ (path → oppression) ∧ (path → harvest) := by
  exact ⟨fun h => ⟨fun p => (h p).1,fun p => (h p).2⟩,fun h p => ⟨h.1 p,h.2 p⟩⟩

/-! Hos.7.2 | hosea | Can the people’s private assessment hide their deeds?
The speaker says that all the deeds are before him. Any particular deed is therefore visible on that premise, regardless of what its author thinks has been remembered. -/
theorem deeds (Act : Type) (done seen : Act → Prop) (all : ∀ a, done a → seen a) :
    ¬ ∃ a, done a ∧ ¬ seen a := by
  rintro ⟨a,d,h⟩
  exact h (all a d)

/-! Hos.7.6 Hos.7.7 | hosea | Does quiet at night rule out heat in the morning?
The oven image distinguishes a night of sleep from morning heat. Given the two observations, sleep at night cannot guarantee the absence of heat at every later moment. This does not require any assumption about the temperature at night. -/
theorem oven (sleeps hot : Nat → Prop) (night morning : Nat) (rest : sleeps night)
    (order : night < morning) (heat : hot morning) :
    ¬ (sleeps night → ∀ t, night < t → ¬ hot t) := by
  exact fun h => h rest morning order heat

/-! Hos.8.1 Hos.8.2 | hosea | Does a claim to know God answer the covenant charge?
The next verse supplies the people’s profession of knowledge. The charge still alleges both breach of covenant and violation of law. Granting the profession as an utterance cannot remove either allegation. -/
theorem claim (profession breach violation : Prop) (said : profession)
    (charge : breach ∧ violation) : ¬ (profession → ¬ breach ∨ ¬ violation) := by
  exact fun h => (h said).elim (fun a => a charge.1) (fun b => b charge.2)

/-! Hos.8.11 | hosea | What happens when the number of altars grows?
Under the reading that each additional altar becomes another occasion of wrongdoing, the count of occasions increases by exactly the number added. This calculation assumes one occasion per altar. -/
theorem altars (old added : Nat) : old + added > old ↔ added > 0 := by omega

/-! Hos.9.6 Hos.9.17 | hosea | Does flight from destruction ensure a home?
The account pairs flight with displacement and speaks of wandering among nations. Treat rejection as the link between refusing to listen and wandering. The conclusion follows without specifying which country receives the people. -/
theorem wandering (listened rejected wander : Prop) (cause : ¬ listened → rejected)
    (result : rejected → wander) (refusal : ¬ listened) : wander := by
  exact result (cause refusal)

/-! Hos.9.16 | hosea | Why consider offspring after describing a dried root?
The second clause grants the apparent exception for argument’s sake and denies lasting fruit even then. If survival requires offspring and offspring would fail to survive, neither case supplies lasting fruit. -/
theorem root (born survives : Prop) (requiresBirth : survives → born)
    (exceptional : born → ¬ survives) : ¬ survives := by
  exact fun h => exceptional (requiresBirth h) h

/-! Hos.10.3 Hos.11.5 | hosea | Is having no king incompatible with rule by Assyria?
The first complaint concerns a king of one’s own. The later warning describes foreign rule. Treating the two offices as distinct permits both statements without implying that nobody governs. -/
theorem king (localKing foreignKing : Prop) (lost : ¬ localKing) (assyria : foreignKing) :
    ¬ localKing ∧ (localKing ∨ foreignKing) := by
  exact ⟨lost,.inr assyria⟩

/-! Hos.10.5 | hosea | How can the same attendants rejoice and mourn?
The verse contrasts earlier rejoicing in the calf’s glory with mourning over its departure. If the glory was present then and absent now, those descriptions belong to distinct occasions. -/
theorem glory (present : Nat → Prop) (thenTime now : Nat) (past : present thenTime)
    (gone : ¬ present now) : thenTime ≠ now := by
  exact fun h => gone (h ▸ past)

/-! Hos.12.2 Hos.12.6 | hosea israel | What does the call to return ask of the listener?
The judgment according to deeds precedes the command to return. Keeping mercy and justice together still leaves an instruction to wait for God. Under the first two conditions that last instruction determines whether all three are met. -/
theorem returnCall (mercy justice hope : Prop) (kept : mercy ∧ justice) :
    (mercy ∧ justice ∧ hope) ↔ hope := by
  exact ⟨fun h => h.2.2,fun h => ⟨kept.1,kept.2,h⟩⟩

/-! Hos.14.1 Hos.14.2 Hos.14.5 | hosea | Can a warning of judgment precede a promise of healing?
Samaria’s rebellion grounds the judgment. The call to return follows, then a promise of healing. A later end to anger rules out the claim that anger persists at every subsequent moment. -/
theorem healing (angry : Nat → Prop) (judgment healing : Nat)
    (order : judgment < healing) (ended : ¬ angry healing) :
    ¬ ∀ t, judgment < t → angry t := by exact fun h => ended (h healing order)

end Bible.HoseaReadings
