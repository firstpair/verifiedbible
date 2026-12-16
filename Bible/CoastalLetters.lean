import Bible.Catalog

namespace Bible.CoastalLetters

/-! 1Ma.3.32 1Ma.3.33 1Ma.3.34 1Ma.3.35 1Ma.3.36 1Ma.3.37 | lysias-regent antiochus-illustrious | What does leaving half with Lysias imply about the remainder?
The commission includes the division of territory called coasts in this translation. The account then distinguishes the retained half from the half that departs. -/
theorem assignment (whole left departed : Nat) (division : left + departed = whole) :
    whole = 2 * left ↔ left = departed := by
  omega

/-! 1Ma.4.9 1Ma.4.10 1Ma.4.11 Exo.14.30 | machabeus | Does recalling the Red Sea alone yield the new appeal?
The address adds a premise about the covenant to the remembered deliverance. On that reading the appeal follows by way of confidence in mercy. -/
theorem memory (past covenant mercy appeal : Prop) (memory : past) (hope : past ∧ covenant → mercy)
    (prayer : mercy → appeal) : covenant → appeal := by
  exact fun c => prayer (hope ⟨memory,c⟩)

/-! 1Ma.4.23 | machabeus | Does the reference to sea purple locate the whole scene at sea?
The list qualifies the purple by its source. A collection can contain an item of marine origin while other items have different origins. -/
theorem purple (marine : String → Prop) (purple : marine "purple") (gold : ¬ marine "gold") :
    (∃ item ∈ ["gold","silver","purple"], marine item) ∧
    ¬ (∀ item ∈ ["gold","silver","purple"], marine item) := by
  exact ⟨⟨"purple",by decide,purple⟩, fun all => gold (all "gold" (by decide))⟩

/-! 1Ma.5.37 1Ma.5.38 1Ma.5.39 | raphon timotheus-raphon | Do the report and the preceding narration locate the camp on the same bank?
Both statements locate the tents beyond the torrent at Raphon. Fix the observer’s side before comparing the two reports. -/
theorem report (observer reported narrated : Bool) (a : reported ≠ observer)
    (b : narrated ≠ observer) : reported = narrated := by
  cases observer <;> cases reported <;> cases narrated <;> simp_all

/-! 1Ma.5.40 1Ma.5.41 1Ma.5.42 1Ma.5.43 | timotheus-raphon machabeus raphon | Are the two statements at the torrent logical converses?
The speech gives a consequence for crossing first and another for waiting. A converse would run from the first consequence back to its premise. The two conditionals alone do not supply that inference. -/
theorem alternatives  : ¬ ∀ a b c d : Prop, (a → b) → (c → d) → (b → a) := by
  intro h
  exact h False True False True (fun _ => trivial) (fun _ => trivial) trivial

/-! 1Ma.6.29 1Ma.11.38 | demetrius-crete | Which group is excepted from the general dismissal?
The later account makes the island contingent an exception. A general rule qualified by that exception permits someone to remain without contradicting it. -/
theorem island {Person : Type} (islander dismissed : Person → Prop)
    (rule : ∀ p, ¬ islander p → dismissed p) (stays : ∃ p, ¬ dismissed p) :
    ∃ p, ¬ ¬ islander p ∧ ¬ dismissed p := by
  obtain ⟨p,h⟩ := stays
  exact ⟨p,fun n => h (rule p n),h⟩

/-! 1Ma.7.1 1Ma.7.2 1Ma.7.3 1Ma.7.4 2Ma.14.1 | demetrius-seleucus demetrius-crete tripolis rome | Can the two descriptions of the arrival refer to the same king?
The account of a coastal arrival from Rome and the report of a fleet at Tripolis both identify Demetrius by Seleucus. The directory distinguishes him from his son who returns from Crete. -/
theorem harbour (first later : Talmud.Person) (a : first = Catalog.«demetrius-seleucus»)
    (b : later = Catalog.«demetrius-seleucus») : first = later ∧ later ≠ Catalog.«demetrius-crete» := by
  subst first
  subst later
  decide

/-! 1Ma.7.8 1Ma.7.24 | bacchides-river | Does a later visit identify the territory that a governor ruled?
The account describes Bacchides by a jurisdiction beyond the river, then describes a journey in Juda. Following one person through distinct regions does not identify those regions. -/
theorem governor {Place : Type} (office visit : Place) (there : Place → Prop)
    (a : there office) (b : there visit) (different : office ≠ visit) :
    ¬ ∀ x y, there x → there y → x = y := by
  exact fun unique => different (unique office visit a b)

/-! 1Ma.9.32 1Ma.9.33 1Ma.9.34 | asphar tekoa jonathan-apphus simon-thasi | Which brothers are named at the lake of Asphar?
Jonathan and Simon are the named pair. The text also mentions companions, so the number of named brothers is a lower bound on the company. -/
theorem lake (companions : Nat) :
    [Catalog.«jonathan-apphus»,Catalog.«simon-thasi»].Nodup ∧
    (2 + companions = 2 ↔ companions = 0) := by
  exact ⟨by decide,by omega⟩

/-! 1Ma.9.42 1Ma.9.43 1Ma.9.44 1Ma.9.45 1Ma.9.46 1Ma.9.47 1Ma.9.48 1Ma.9.49 | jonathan-apphus jordan | What changes between the two descriptions of the Jordan?
Returning to the bank and later reaching the other side refer to two moments. If the same group occupies different banks, the times cannot coincide. -/
theorem banks (bank : Nat → Bool) (returnTime later : Nat) (first : bank returnTime = false)
    (second : bank later = true) : returnTime ≠ later := by
  intro h
  exact Bool.false_ne_true (first.symm.trans ((congrArg bank h).trans second))

/-! 1Ma.7.1 1Ma.10.50 1Ma.10.67 1Ma.10.68 1Ma.10.69 1Ma.15.1 | demetrius-seleucus demetrius-crete crete | Does the return from Crete overturn the earlier report of death?
The king and the son who bears his name are distinct people. The return of the son therefore does not put the father among those who returned. -/
theorem demetrius (visitor : Talmud.Person) (son : visitor = Catalog.«demetrius-crete») :
    visitor ≠ Catalog.«demetrius-seleucus» := by
  subst visitor
  decide

/-! 1Ma.10.75 1Ma.10.76 1Ma.11.6 | joppa jonathan-apphus | Can the gates of Joppe be both closed and open in the narrative?
The first refusal and the later opening have different times. The subsequent meeting with the king is another visit to Joppe. -/
theorem welcome (openAt : Nat → Prop) (arrival entry : Nat) (a : ¬ openAt arrival) (b : openAt entry)
    (order : arrival ≤ entry) : arrival < entry := by
  have h : arrival ≠ entry := fun same => a (same ▸ b)
  omega

/-! 1Ma.10.86 1Ma.11.60 1Ma.12.33 1Ma.12.34 1Ma.13.11 | jonathan-apphus simon-thasi jonathan-absalom ashkelon joppa | How many visitors are hidden by the repeated names?
Two episodes at Ascalon name Jonathan, then another names Simon. The Jonathan sent to Joppe in chapter thirteen is the son of Absalom. Count the distinct directory keys. -/
theorem ascalon  : [Catalog.«jonathan-apphus»,Catalog.«simon-thasi»,Catalog.«jonathan-absalom»].Nodup := by
  decide

/-! 1Ma.11.6 1Ma.11.7 1Ma.11.8 1Ma.11.9 1Ma.12.30 | eleutherus jonathan-apphus ptolemee-egypt jerusalem joppa | Does travelling as far as the Eleutherus imply crossing it?
The first journey ends with a return to Jerusalem. The later report explicitly places others across the river. A traveller can reach a boundary without passing it. -/
theorem eleutherus (river : Nat) : ∃ peak : Nat, river ≤ peak ∧ ¬ river < peak := by
  exact ⟨river,Nat.le_refl _,Nat.lt_irrefl _⟩

/-! 1Ma.12.36 1Ma.12.37 | caphetetha jerusalem | Is the repair by the eastern brook the whole proposal?
The plan includes more than one undertaking. A report about the eastern wall alone cannot settle whether every undertaking is complete. -/
theorem brook (wall : Prop) (repaired : wall) :
    ∃ other : Prop, wall ∧ ¬ (wall ∧ other) := by
  exact ⟨False,repaired,fun h => h.2⟩

/-! 1Ma.14.4 1Ma.14.5 1Ma.14.34 | simon-thasi joppa gezer | Why does the narrator single out Joppe?
The passage pairs Joppe with Gazara, but only the former is called the haven opening access to the islands. The two places have different directory identities. -/
theorem entrance (port : Catalog.Entry) (choice : port = Catalog.joppa) : port ≠ Catalog.gezer := by
  subst port
  decide

/-! 1Ma.15.1 1Ma.15.2 1Ma.15.3 1Ma.15.10 1Ma.15.11 1Ma.15.12 1Ma.15.13 1Ma.15.14 1Ma.15.25 1Ma.15.37 | antiochus-demetrius tryphon dor orthosias simon-thasi | Does the letter from the islands describe an arrival already completed?
Keep the letter, the entry into the country and the later departure for Orthosias separate. Under the narrative sequence the last event necessarily follows the first. -/
theorem letter (letter entry departure : Nat) (a : letter < entry) (b : entry < departure) :
    letter < departure ∧ departure - letter ≥ 2 := by
  omega

/-! 1Ma.15.28 1Ma.15.35 | joppa gezer simon-thasi | Does the reply specify a separate sum for each town?
The reply offers a hundred talents for the two places together. Even with positive integer allocations there is more than one possible share for Joppe. -/
theorem offer  : ∃ a b : Nat, a ≠ b ∧ 0 < a ∧ 0 < b ∧ a < 100 ∧ b < 100 ∧
    a + (100 - a) = 100 ∧ b + (100 - b) = 100 := by
  exact ⟨40,50,by decide⟩

/-! 1Ma.15.38 1Ma.15.39 1Ma.15.40 1Ma.16.5 1Ma.16.6 1Ma.16.9 | cendebeus jabneel john-simon | Does a title covering the coast identify a single town?
Distinguish the appointment over the coast from a visit to Jamnia. Even a named town visited by the appointee need not exhaust the territory of the office. -/
theorem commission {Town : Type} (district : Town → Prop) (jamnia other : Town) (h : district other)
    (apart : other ≠ jamnia) : ¬ ∀ t, district t → t = jamnia := by
  exact fun claim => apart (claim other h)

end Bible.CoastalLetters
