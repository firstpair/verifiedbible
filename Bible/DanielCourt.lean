import Bible.Catalog

namespace Bible.DanielCourt

/-! Dan.1.1 Dan.1.2 Dan.5.1 Dan.5.2 Dan.5.3 Dan.5.4 Dan.5.23 | jehoiakim judah belshazzar nebuchadnezzar jerusalem babylon | How do the vessels connect the two royal courts?
The opening account follows vessels from Jerusalem to Babylon. The feast recalls their origin. Assuming the recalled vessels are among those transferred, their use at the feast establishes that at least one transferred vessel was used. -/
theorem transfer (taken : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat → Prop)
    (served : Talmud.Person → Nat → Prop)
    (kingOf : Talmud.Person → Talmud.Person → Prop)
    (throne : kingOf Catalog.jehoiakim Catalog.judah)
    (origin : ∀ v, served Catalog.belshazzar v → taken Catalog.nebuchadnezzar Catalog.jerusalem Catalog.babylon v)
    (feast : ∃ v, served Catalog.belshazzar v) :
    kingOf Catalog.jehoiakim Catalog.judah ∧ ∃ v, taken Catalog.nebuchadnezzar Catalog.jerusalem Catalog.babylon v ∧ served Catalog.belshazzar v := by
  obtain ⟨v,h⟩ := feast
  exact ⟨throne,v,origin v h,h⟩

/-! Dan.1.3 Dan.1.4 Dan.1.5 Dan.1.6 Dan.1.7 Dan.2.26 Dan.4.5 Dan.4.6 Dan.5.1 Dan.5.12 Dan.5.13 | ashpenaz israel chaldea daniel judea judah hananiah mishael azariah belshazzar | Does Baltassar name the king who calls for Daniel?
The naming scene assigns Baltassar to Daniel. Chapter five has King Baltasar summon him. Resolve the two Douay spellings to their separate records and check the four trainees together. The order to Asphenez concerns children of Israel. Those named are from Juda, studying the tongue of the Chaldeans. The king later asks about the captivity of Juda. -/
theorem names (recruits : Talmud.Person → Talmud.Person → Prop)
    (training : Talmud.Person → Catalog.Entry → Prop)
    (captive : Talmud.Person → Catalog.Entry → Prop)
    (tribe : Talmud.Person → Talmud.Person → Prop)
    (source : recruits Catalog.ashpenaz Catalog.israel)
    (languageOfCourt : training Catalog.ashpenaz Catalog.chaldea)
    (question : captive Catalog.daniel Catalog.judea)
    (house : tribe Catalog.daniel Catalog.judah) :
    let names := [("Baltassar",Catalog.daniel),("Sidrach",Catalog.hananiah),("Misach",Catalog.mishael),("Abdenago",Catalog.azariah)]
    let people := names.map Prod.snd
    recruits Catalog.ashpenaz Catalog.israel ∧ training Catalog.ashpenaz Catalog.chaldea ∧
    captive people[0] Catalog.judea ∧ tribe people[0] Catalog.judah ∧ people.Nodup ∧
    Catalog.belshazzar ∉ people ∧ people.length = 4 := by
  exact ⟨source,languageOfCourt,question,house,by decide,by decide,by decide⟩

/-! Dan.1.5 Dan.1.8 Dan.1.9 Dan.1.10 Dan.1.11 Dan.1.12 Dan.1.13 Dan.1.14 Dan.1.15 Dan.1.16 | melzar daniel hananiah mishael azariah | Does a ten-day comparison establish a result for every later day?
Daniel proposes assessing appearance after ten days. A sequence with a favorable observation on day ten and an unfavorable one later shows why that limited observation alone cannot guarantee the future. -/
theorem trial (over : Talmud.Person → List Talmud.Person)
    (guard : over Catalog.melzar = [Catalog.daniel,Catalog.hananiah,Catalog.mishael,Catalog.azariah]) :
    ∃ favorable : Talmud.Person → Nat → Prop, (∀ p ∈ over Catalog.melzar, favorable p 10) ∧
    ¬ (∀ p ∈ over Catalog.melzar, ∀ d, 10 ≤ d → favorable p d) := by
  refine ⟨fun _ d => d = 10,fun _ _ => rfl,?_⟩
  intro h
  have k : 11 = 10 := h Catalog.daniel (by rw [guard]; decide) 11 (by decide)
  omega

/-! Dan.1.17 Dan.1.18 Dan.1.19 Dan.1.20 Dan.1.21 | nebuchadnezzar daniel hananiah mishael azariah cyrus | Does the gift of general learning distinguish Daniel from the other three?
The text attributes learning to all four and mentions understanding visions separately for Daniel. Universal learning leaves the individual distribution of the second gift open. -/
theorem skills (tested : Talmud.Person → List Talmud.Person)
    (learned visions : Talmud.Person → Prop)
    (continued : Talmud.Person → Talmud.Person → Nat → Prop)
    (panel : tested Catalog.nebuchadnezzar = [Catalog.daniel,Catalog.hananiah,Catalog.mishael,Catalog.azariah])
    (all : ∀ p ∈ tested Catalog.nebuchadnezzar, learned p)
    (gift : visions Catalog.daniel)
    (year : continued Catalog.daniel Catalog.cyrus 1) :
    (∃ p ∈ tested Catalog.nebuchadnezzar, learned p ∧ visions p ∧ continued p Catalog.cyrus 1) ∧
    ¬ (∀ p ∈ tested Catalog.nebuchadnezzar, learned p → p = Catalog.daniel) := by
  rw [panel] at all ⊢
  exact ⟨⟨Catalog.daniel,by decide,all Catalog.daniel (by decide),gift,year⟩,fun h => (by decide : Catalog.azariah ≠ Catalog.daniel) (h Catalog.azariah (by decide) (all Catalog.azariah (by decide)))⟩

/-! Dan.2.1 Dan.2.2 Dan.2.3 Dan.2.4 Dan.2.5 Dan.2.6 Dan.2.7 Dan.2.8 Dan.2.9 Dan.2.10 Dan.2.11 Dan.2.26 Dan.2.27 Dan.2.28 Dan.2.29 Dan.2.30 | chaldea aramaic nebuchadnezzar daniel | Why does the king ask for the dream before accepting an interpretation?
The king wants evidence of independent knowledge. If the same explanation could follow two different dreams, that explanation alone cannot recover which dream he had. A successful recovery for every dream requires an injective explanation. The Chaldeans reply in Syriac and ask the king to disclose the dream. Daniel later distinguishes what he reports from what human skill could recover. -/
theorem demand (asked : Catalog.Entry → Catalog.Entry → Talmud.Person → Prop)
    (reports : Talmud.Person → Talmud.Person → Nat → Prop)
    (request : asked Catalog.chaldea Catalog.aramaic Catalog.nebuchadnezzar)
    (explain recover : Nat → Nat)
    (test : ∀ d, recover (explain d) = d)
    (a b : Nat)
    (answer : reports Catalog.daniel Catalog.nebuchadnezzar a)
    (same : explain a = explain b) :
    asked Catalog.chaldea Catalog.aramaic Catalog.nebuchadnezzar ∧ a = b ∧ reports Catalog.daniel Catalog.nebuchadnezzar b := by
  have eq := (test a).symm.trans ((congrArg recover same).trans (test b))
  exact ⟨request,eq,eq ▸ answer⟩

/-! Dan.2.12 Dan.2.13 Dan.2.14 Dan.2.15 Dan.2.16 Dan.2.17 Dan.2.18 Dan.2.19 Dan.2.24 Dan.2.25 | daniel arioch judea babylon hananiah mishael azariah | What changes between the order against the wise men and Daniel’s appeal?
The proposed reason for the order is that nobody can make the matter known. The newly available report provides a counterexample if Daniel can make it known. -/
theorem appeal (canTell : Talmud.Person → Prop)
    (found : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (concern : Talmud.Person → Catalog.Entry → Prop)
    (shares : Talmud.Person → List Talmud.Person)
    (answer : canTell Catalog.daniel)
    (escort : found Catalog.arioch Catalog.daniel Catalog.judea)
    (danger : concern Catalog.daniel Catalog.babylon)
    (house : shares Catalog.daniel = [Catalog.hananiah,Catalog.mishael,Catalog.azariah]) :
    (∃ p, found Catalog.arioch p Catalog.judea ∧ concern p Catalog.babylon ∧ canTell p ∧ (shares p).length = 3) ∧
    ¬ ∀ p, ¬ canTell p := by
  exact ⟨⟨Catalog.daniel,escort,danger,answer,by rw [house]; rfl⟩,fun h => h _ answer⟩

/-! Dan.2.18 Dan.2.19 Dan.2.20 Dan.2.21 Dan.2.22 Dan.2.23 Dan.2.27 Dan.2.28 Dan.2.29 Dan.2.30 Dan.2.46 Dan.2.47 Dan.2.48 Dan.2.49 | daniel nebuchadnezzar babylon hananiah mishael azariah | Does the answer require Daniel to claim exceptional personal wisdom?
Daniel distinguishes receiving the secret from originating it through superior wisdom. In the stated model, receiving what one could not independently derive is enough to distinguish the two abilities. -/
theorem revelation (received own canTell : Talmud.Person → Prop)
    (advanced : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (appointed : Catalog.Entry → List Talmud.Person)
    (secret : received Catalog.daniel)
    (share : ∀ p, received p → canTell p)
    (limit : ¬ own Catalog.daniel)
    (rank : advanced Catalog.nebuchadnezzar Catalog.daniel Catalog.babylon)
    (province : appointed Catalog.babylon = [Catalog.hananiah,Catalog.mishael,Catalog.azariah]) :
    advanced Catalog.nebuchadnezzar Catalog.daniel Catalog.babylon ∧ Catalog.daniel ∉ appointed Catalog.babylon ∧
    ¬ (∀ p, canTell p → own p) := by
  rw [province]
  exact ⟨rank,by decide,fun rule => limit (rule _ (share _ secret))⟩

inductive Material where
  | gold | silver | brass | iron | clay
  deriving DecidableEq

def statue : List (List Material) :=
  [[.gold], [.silver], [.brass], [.iron], [.iron, .clay]]

/-! Dan.2.31 Dan.2.32 Dan.2.33 Dan.2.34 Dan.2.35 Dan.2.36 Dan.2.37 Dan.2.38 Dan.2.39 Dan.2.40 Dan.2.41 Dan.2.42 Dan.2.43 | daniel nebuchadnezzar | Do five material descriptions require a fifth numbered kingdom?
The feet share iron with the legs and add clay. The interpretation calls the iron kingdom fourth and describes division at the feet. The test identifies which material spans the final two zones. -/
theorem materials (m : Material) : (m ∈ statue[3]! ∧ m ∈ statue[4]!) ↔ m = .iron := by
  cases m <;> decide

/-! Dan.2.34 Dan.2.35 Dan.2.44 Dan.2.45 | daniel | How does the final kingdom differ from the earlier ones in the interpretation?
Each earlier rule has an end. A kingdom that continues beyond every proposed ending cannot share that finite duration. -/
theorem duration (continues : Nat → Prop) (lasting : ∀ n, continues n) :
    ¬ ∃ last, ∀ n, last < n → ¬ continues n := by
  rintro ⟨last,ends⟩; exact ends (last+1) (by omega) (lasting _)

/-! Dan.4.1 Dan.4.2 Dan.4.3 Dan.4.4 Dan.4.5 Dan.4.6 Dan.4.7 Dan.4.8 Dan.4.9 Dan.4.15 Dan.4.16 Dan.4.17 Dan.4.18 Dan.4.19 | babylon nebuchadnezzar chaldea daniel | Who is addressed by the tree interpretation?
The king describes the tree and Daniel identifies it with the person being addressed. If both identifications are accepted, the tree and the king have the same referent in the interpretation. -/
theorem tree (interprets : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (consulted : Talmud.Person → Catalog.Entry → Prop)
    (court : king Catalog.babylon = Catalog.nebuchadnezzar)
    (wise : consulted Catalog.nebuchadnezzar Catalog.chaldea)
    (meaning : interprets Catalog.daniel = king Catalog.babylon) :
    interprets Catalog.daniel = Catalog.nebuchadnezzar ∧ consulted (interprets Catalog.daniel) Catalog.chaldea := by
  rw [meaning,court]
  exact ⟨rfl,wise⟩

/-! Dan.4.10 Dan.4.11 Dan.4.12 Dan.4.13 Dan.4.14 Dan.4.20 Dan.4.21 Dan.4.22 Dan.4.23 Dan.4.28 Dan.4.29 Dan.4.30 Dan.4.31 Dan.4.32 Dan.4.33 Dan.4.34 | nebuchadnezzar | Why is the surviving root important for the restoration?
Read the remaining root as the promise that rule will be restored after acknowledgment. Given that promise and the acknowledgment, restoration follows even after the earlier loss. The sequence distinguishes loss at one time from restoration at another. -/
theorem stump (root knows : Talmud.Person → Prop)
    (rules : Talmud.Person → Nat → Prop)
    (start : Nat)
    (left : root Catalog.nebuchadnezzar)
    (loss : ¬ rules Catalog.nebuchadnezzar start)
    (ack : knows Catalog.nebuchadnezzar)
    (promise : ∀ p, root p → knows p → rules p (start + 7)) :
    ¬ rules Catalog.nebuchadnezzar start ∧ ∃ t, start < t ∧ rules Catalog.nebuchadnezzar t := by
  exact ⟨loss,start + 7,by omega,promise _ left ack⟩

/-! Dan.4.24 Dan.4.25 Dan.4.26 Dan.4.27 Dan.4.28 Dan.4.29 Dan.4.30 | daniel nebuchadnezzar babylon | Does the twelve-month delay by itself establish that the king followed the advice?
The advice precedes the interval. A model in which time passes without compliance shows why elapsed months alone cannot prove compliance. -/
theorem counsel (advises : Talmud.Person → Talmud.Person → Prop)
    (boast : Talmud.Person → Catalog.Entry → Nat → Prop)
    (plea : advises Catalog.daniel Catalog.nebuchadnezzar)
    (city : boast Catalog.nebuchadnezzar Catalog.babylon 12) :
    ∃ complied : Talmud.Person → Prop, advises Catalog.daniel Catalog.nebuchadnezzar ∧
    ¬ (∀ p, boast p Catalog.babylon 12 → complied p) := by
  exact ⟨fun p => p ≠ Catalog.nebuchadnezzar,plea,fun h => h _ city rfl⟩

/-! Dan.5.5 Dan.5.6 Dan.5.7 Dan.5.8 Dan.5.9 Dan.5.10 Dan.5.11 Dan.5.12 Dan.5.13 Dan.5.14 Dan.5.15 Dan.5.16 Dan.5.17 Dan.5.29 | daniel nebuchadnezzar chaldea judea babylon belshazzar | Is accepting the promised gifts a condition for explaining the writing?
Daniel offers to explain the words while declining the gifts. The later order conferring honours is a separate act. Under the offer the act of interpretation does not require prior acceptance. -/
theorem authority (served : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (fromLand : Talmud.Person → Catalog.Entry → Prop)
    (declares : Talmud.Person → Talmud.Person → Prop)
    (accepts : Talmud.Person → Catalog.Entry → Prop)
    (known : served Catalog.daniel Catalog.nebuchadnezzar Catalog.chaldea)
    (origin : fromLand Catalog.daniel Catalog.judea)
    (declines : ¬ accepts Catalog.daniel Catalog.babylon)
    (offers : declares Catalog.daniel Catalog.belshazzar) :
    (∃ p, served p Catalog.nebuchadnezzar Catalog.chaldea ∧ fromLand p Catalog.judea ∧ declares p Catalog.belshazzar) ∧
    ¬ (∀ p, declares p Catalog.belshazzar → accepts p Catalog.babylon) := by
  exact ⟨⟨_,known,origin,offers⟩,fun rule => declines (rule _ offers)⟩

/-! Dan.5.18 Dan.5.19 Dan.5.20 Dan.5.21 Dan.5.22 Dan.5.23 Dan.5.24 | belshazzar nebuchadnezzar daniel | What does Daniel say the king knew before acting?
Daniel cites the humiliation and restoration of the earlier ruler. He explicitly joins knowledge of that example with failure to humble oneself. It is a counterexample to assuming knowledge ensures imitation. -/
theorem precedent (knows : Talmud.Person → Talmud.Person → Prop)
    (humble : Talmud.Person → Prop)
    (rebukes : Talmud.Person → Talmud.Person → Prop)
    (history : knows Catalog.belshazzar Catalog.nebuchadnezzar)
    (rebuke : rebukes Catalog.daniel Catalog.belshazzar)
    (failure : ¬ humble Catalog.belshazzar) :
    rebukes Catalog.daniel Catalog.belshazzar ∧ ¬ ∀ p, knows p Catalog.nebuchadnezzar → humble p := by
  exact ⟨rebuke,fun rule => failure (rule _ history)⟩

/-! Dan.5.25 Dan.5.26 Dan.5.27 Dan.5.28 Dan.5.29 Dan.5.30 Dan.5.31 | daniel belshazzar chaldea darius-h1867i media persia | Which parts of the interpretation concern weighing and which concern division?
The three words concern numbering, weighing and division. Keep the interpretation about the Medes and Persians distinct from the report of the succession of Darius the Mede at age sixty-two. -/
theorem writing (explains : Talmud.Person → Talmud.Person → List String)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (after : Talmud.Person → Talmud.Person → Nat → Prop)
    (words : explains Catalog.daniel Catalog.belshazzar = ["MANE","THECEL","PHARES"])
    (old : rules Catalog.belshazzar Catalog.chaldea)
    (newKing : after Catalog.«darius-h1867i» Catalog.belshazzar 62)
    (king : rules Catalog.«darius-h1867i» Catalog.media) :
    let line := explains Catalog.daniel Catalog.belshazzar
    line[1]? = some "THECEL" ∧ line[2]? = some "PHARES" ∧
    rules Catalog.belshazzar Catalog.chaldea ∧ ∃ p, after p Catalog.belshazzar 62 ∧ ∃ r ∈ [Catalog.media,Catalog.persia], rules p r := by
  rw [words]
  exact ⟨by decide,by decide,old,_,newKing,Catalog.media,by decide,king⟩

/-! Dan.6.1 Dan.6.2 Dan.6.3 | darius-h1867i daniel | If the administrative work were shared equally, how many governors would report to each prince?
The text states 120 governors and three princes. Forty follows if reporting groups are equal and disjoint. No equality of workloads is asserted by the passage itself. -/
theorem division (princes : Talmud.Person → List Talmud.Person)
    (governors : Talmud.Person → Nat)
    (panel : (princes Catalog.«darius-h1867i»).length = 3)
    (rank : Catalog.daniel ∈ princes Catalog.«darius-h1867i»)
    (total : governors Catalog.«darius-h1867i» = 120)
    (perPrince : Nat) :
    Catalog.daniel ∈ princes Catalog.«darius-h1867i» ∧ ((princes Catalog.«darius-h1867i»).length * perPrince =
    governors Catalog.«darius-h1867i» ↔ perPrince = 40) := by
  rw [panel,total]
  exact ⟨rank,by omega⟩

/-! Dan.6.4 Dan.6.5 Dan.6.6 Dan.6.7 Dan.6.8 Dan.6.9 Dan.6.10 Dan.6.11 Dan.6.12 Dan.6.13 | media persia darius-h1867i daniel judea jerusalem | Why does the exception in the decree fail to protect Daniel’s customary prayers?
During the thirty days, the exception is limited to petitions addressed to the king. A prayer to another recipient falls outside that exception even if it is habitual. -/
theorem exception (fromLand : Talmud.Person → Catalog.Entry → Prop)
    (faces : Talmud.Person → Catalog.Entry → Prop)
    (law : Catalog.Entry → Catalog.Entry → Talmud.Person → Nat)
    (decree : law Catalog.media Catalog.persia Catalog.«darius-h1867i» = 30)
    (origin : fromLand Catalog.daniel Catalog.judea)
    (windows : faces Catalog.daniel Catalog.jerusalem)
    (praysTo : Talmud.Person → Talmud.Person → Prop)
    (other : ¬ praysTo Catalog.daniel Catalog.«darius-h1867i»)
    (day : Nat)
    (start : 1 ≤ day)
    (during : day ≤ 30) :
    ∃ p, fromLand p Catalog.judea ∧ faces p Catalog.jerusalem ∧
    ¬ (day < 1 ∨ law Catalog.media Catalog.persia Catalog.«darius-h1867i» < day ∨ praysTo p Catalog.«darius-h1867i») := by
  rw [decree]
  exact ⟨Catalog.daniel,origin,windows,fun h => other ((h.resolve_left (by omega)).resolve_left (by omega))⟩

/-! Dan.6.14 Dan.6.15 Dan.6.16 Dan.6.17 Dan.6.18 | darius-h1867i media persia daniel | Why does the desire to rescue Daniel fail to reverse the decree?
The officials assert that a signed decree cannot be altered. With that premise, the king’s preference cannot produce a permitted amendment. -/
theorem sealedOrder (signed : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (wants amend : Talmud.Person → Talmud.Person → Prop)
    (law : signed Catalog.«darius-h1867i» Catalog.media Catalog.persia)
    (care : wants Catalog.«darius-h1867i» Catalog.daniel)
    (fixed : ∀ k, signed k Catalog.media Catalog.persia → ¬ amend k Catalog.daniel) :
    ¬ (∀ k, wants k Catalog.daniel → amend k Catalog.daniel) := by
  exact fun h => fixed _ law (h _ care)

/-! Dan.6.19 Dan.6.20 Dan.6.21 Dan.6.22 Dan.6.23 Dan.6.24 Dan.6.25 Dan.6.26 Dan.6.27 Dan.6.28 Dan.14.30 Dan.14.31 Dan.14.39 | daniel darius-h1867i cyrus persia | Are the two lions’ den scenes on the same timetable?
The first king returns at dawn after the night. The other account gives six days before a visit on the seventh. Under the convention that the next morning is day two, the two visit numbers differ by five. -/
theorem morning (visit : Talmud.Person → Nat → Nat)
    (under : Talmud.Person → Talmud.Person → Prop)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (first : visit Catalog.daniel 1 = 2)
    (second : visit Catalog.daniel 2 = 7)
    (continued : under Catalog.daniel Catalog.«darius-h1867i» ∧ under Catalog.daniel Catalog.cyrus)
    (king : rules Catalog.cyrus Catalog.persia) :
    visit Catalog.daniel 1 ≠ visit Catalog.daniel 2 ∧ visit Catalog.daniel 2 - visit Catalog.daniel 1 = 5 ∧
    under Catalog.daniel Catalog.«darius-h1867i» ∧ ∃ p, under Catalog.daniel p ∧ rules p Catalog.persia := by
  exact ⟨by omega,by omega,continued.1,_,continued.2,king⟩

end Bible.DanielCourt
