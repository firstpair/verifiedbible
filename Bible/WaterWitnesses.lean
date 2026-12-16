import Bible.Catalog

namespace Bible.WaterWitnesses

/-! Act.8.26 Act.8.27 Act.8.28 Act.8.29 Act.8.30 | philip candace | Which instruction brings Philip within hearing of the reader?
The road instruction places Philip on the route. The second directs him to the chariot. On the assumption that this brings him within earshot of a person reading aloud, the two steps explain how the question becomes possible. -/
theorem approach (route joined reading heard : Prop) (went : route) (obeyed : route → joined)
    (aloud : reading) (earshot : joined ∧ reading → heard) : heard :=
  earshot ⟨obeyed went, aloud⟩

/-! Act.8.32 Act.8.33 Act.8.34 Act.8.35 Isa.53.7 Isa.53.8 | philip jesus isaiah | How does Philip’s interpretation address the reader’s two alternatives?
The reader asks whether the passage concerns the prophet himself or another. Taking Philip’s proclamation of Jesus as identifying the subject supplies an interpretive premise. The distinction between Isaiah and Jesus then places the answer in the second category. -/
theorem referent (subject : Talmud.Person) (reading : subject = Catalog.jesus) :
    subject ≠ Catalog.isaiah ∧ ∃ p, p ≠ Catalog.isaiah ∧ subject = p := by
  subst subject
  exact ⟨by decide, Catalog.jesus, by decide, rfl⟩

/-! Act.8.38 Act.8.39 | philip | Is continued companionship a condition of the traveler’s joy?
After baptism Philip disappears from view. The man continues rejoicing. The sequence gives one occasion of joy without Philip being visible. -/
theorem journey (visible rejoices : Nat → Prop) (later : Nat) (apart : ¬ visible later)
    (joy : rejoices later) : ¬ ∀ t, rejoices t → visible t :=
  fun rule => apart (rule later joy)

/-! Jhn.4.5 Jhn.4.6 Jhn.4.7 Jhn.4.8 Jhn.4.9 | jesus israel joseph | What makes the request at Jacob’s well surprising?
Jesus asks a Samaritan woman for water while the disciples are away. If asking for water counts as interaction, the request defeats a strict universal ban understood as a description of what people actually do. It need not disprove a customary norm. -/
theorem request {Person : Type} (jew samaritan : Person → Prop) (asks speaks : Person → Person → Prop)
    (a b : Person) (first : jew a) (second : samaritan b) (request : asks a b)
    (bridge : ∀ x y, asks x y → speaks x y) :
    ¬ ∀ x y, jew x → samaritan y → ¬ speaks x y :=
  fun rule => rule a b first second (bridge a b request)

/-! Jhn.4.10 Jhn.4.15 | jesus | What follows from the possibility that she would ask?
The Douay wording includes “perhaps.” A possible request in one circumstance and a refusal in another are compatible with the same knowledge. The woman’s subsequent request supplies an actual response without turning possibility into necessity. -/
theorem perhaps {Case : Type} (knows asks : Case → Prop) (a b : Case)
    (yes : knows a ∧ asks a) (no : knows b ∧ ¬ asks b) :
    (∃ c, knows c ∧ asks c) ∧ ¬ ∀ c, knows c → asks c :=
  ⟨⟨a, yes⟩, fun rule => no.2 (rule b no.1)⟩

/-! Jhn.4.13 Jhn.4.14 Jhn.4.15 | jesus | Can the two descriptions of water denote the same gift in the same sense?
Fix the same recipient and sense of future thirst. Opposite predictions then force a distinction between the two gifts. An interpretation changing the sense of thirst would need a different model. -/
theorem thirst {Gift : Type} (thirst : Gift → Prop) (drawn offered : Gift)
    (again : thirst drawn) (neverAgain : ¬ thirst offered) : drawn ≠ offered :=
  fun eq => neverAgain (eq ▸ again)

/-! Jhn.2.8 Jhn.2.9 | jesus | Does tasting the wine identify where it came from?
The steward tastes without knowing its source. The servants who drew the water know the source. These two states of knowledge must be distinguished at that moment. -/
theorem knowledge {Person : Type} (knows tasted : Person → Prop) (steward servant : Person)
    (sample : tasted steward) (unknown : ¬ knows steward) (drew : knows servant) :
    steward ≠ servant ∧ ¬ ∀ p, tasted p → knows p :=
  ⟨fun eq => unknown (eq.symm ▸ drew), fun rule => unknown (rule _ sample)⟩

/-! Jhn.2.9 Jhn.2.10 Jhn.2.11 | jesus | In what sense is the order of serving unusual at Cana?
Read the steward’s comparison as ranking the later wine above the earlier one. His usual order puts the better wine first. That strict ordering cannot also hold at this feast. John’s interpretation as a sign is a separate claim. -/
theorem wine (first last : Nat) (praise : first < last) : ¬ last ≤ first :=
  Nat.not_le_of_lt praise

/-! Jhn.9.7 Jhn.9.8 Jhn.9.9 Jhn.9.10 Jhn.9.11 | jesus | Why can neighbors recognize a man yet ask how his sight changed?
Treat the man’s testimony as fixing his identity across the two observations. Substitution transfers the earlier condition to the same individual without transferring it to the later time. -/
theorem identity {Person : Type} (before after : Person → Prop) (beggar speaker : Person)
    (identity : beggar = speaker) (blind : ¬ before beggar) (sees : after speaker) :
    ¬ before speaker ∧ ¬ ∀ p, after p → before p := by
  subst beggar
  exact ⟨blind, fun rule => blind (rule _ sees)⟩

/-! Jas.3.3 Jas.3.4 Jas.3.5 Jas.3.6 |  | Which inference about size do the bit, helm and tongue challenge?
A small part can influence a much larger whole. The first two examples refute a universal restriction on such influence. Applying the analogy to speech still needs James’s own claim about its effects. -/
theorem rudder {Part : Type} (small directs : Part → Prop) (bit helm tongue : Part)
    (horse : small bit ∧ directs bit) (ship : small helm ∧ directs helm)
    (speech : small tongue ∧ directs tongue) :
    (¬ ∀ p, small p → ¬ directs p) ∧ directs helm ∧ directs tongue :=
  ⟨fun rule => rule bit horse.1 horse.2, ship.2, speech.2⟩

/-! Heb.6.18 Heb.6.19 Heb.6.20 | jesus melchizedek | What connects the image of the anchor to the forerunner?
Hope reaches within the veil. The following verse identifies that destination as where Jesus entered. Under that identification, hope and the forerunner have a shared destination without being identical. -/
theorem anchor {Place : Type} (reaches : Place → Prop) (entered : Talmud.Person → Place → Prop)
    (inside : Place) (anchor : reaches inside) (prior : entered Catalog.jesus inside) :
    ∃ p, reaches p ∧ entered Catalog.jesus p :=
  ⟨inside, anchor, prior⟩

/-! Rev.22.1 Rev.22.2 Rev.22.3 Rev.22.4 Rev.22.5 |  | Does absence of a lamp imply darkness in the city by the river?
The vision supplies another source of illumination. Under its assertion that divine light removes the need for lamp and sun, illumination and freedom from both needs can hold together. -/
theorem light (light lampNeeded sunNeeded : Prop) (throne : light)
    (sufficient : light → ¬ lampNeeded ∧ ¬ sunNeeded) :
    ¬ (light → lampNeeded ∨ sunNeeded) := by
  obtain ⟨lamp, sun⟩ := sufficient throne
  exact fun rule => (rule throne).elim lamp sun

end Bible.WaterWitnesses
