import Bible.Catalog

namespace Bible.JacobsWell

/-! Jhn.1.19 Jhn.1.20 Jhn.1.21 Jhn.1.22 Jhn.1.23 Jhn.1.24 Jhn.1.25 Isa.40.3 | john elijah | Does John accept any of the three proposed identities?
The delegation asks about the Christ, Elias and the prophet before asking why John baptizes. The three denials leave the image of a voice in the wilderness as a different answer. -/
theorem identity (christ elias prophet : Prop) (a : ¬ christ) (b : ¬ elias) (c : ¬ prophet) :
    ¬ (christ ∨ elias ∨ prophet) := by
  exact fun h => h.elim a (fun x => x.elim b c)

/-! Jhn.1.28 Jhn.10.40 Jhn.11.1 Jhn.11.18 | john bethany-jordan bethany beth-barah jordan lazarus | Which Bethania does the return beyond the Jordan recall?
The directory distinguishes the place where John baptized from the village of Lazarus near Jerusalem. Following the return to the first baptism site fixes the directory key. -/
theorem bethany (site : Catalog.Entry) (returnTo : site = Catalog.«bethany-jordan») :
    site ≠ Catalog.«bethany» ∧ site ≠ Catalog.«beth-barah» := by
  subst site
  decide

/-! Jhn.2.1 Jhn.2.2 Jhn.2.3 Jhn.2.4 Jhn.2.5 Jhn.2.6 Jhn.2.7 Jhn.2.8 | jesus cana | Which part of the instructions covers filling the jars?
Apply the instruction to follow whatever Jesus says to the particular order to fill the jars. Compliance is a separate premise. -/
theorem servants {Task : Type} (ordered done : Task → Prop) (fill : Task)
    (obey : ∀ t, ordered t → done t) (instruction : ordered fill) :
    done fill ∧ ¬ (ordered fill ∧ ¬ done fill) := by
  exact ⟨obey fill instruction, fun h => h.2 (obey fill h.1)⟩

/-! Jhn.3.1 Jhn.3.2 Jhn.3.3 Jhn.3.4 Jhn.3.5 Jhn.3.6 | nicodemus jesus | Does the objection about a second physical birth settle the question?
Nicodemus asks whether an old man can be born again. Unless spiritual birth requires another physical birth, denying the latter leaves the former logically possible. -/
theorem born (again : Prop) (impossible : ¬ again) :
    ¬ (∀ spiritual : Prop, ¬ again → ¬ spiritual) := by
  exact fun h => h True impossible trivial

/-! Jhn.3.6 Jhn.3.7 Jhn.3.8 | nicodemus jesus | Can hearing a voice settle where it came from?
The comparison describes a hearer who does not know either endpoint. The example rules out inferring knowledge of the entire course from hearing alone. -/
theorem heard (hear origin destination : Prop) (sound : hear) (unknown : ¬ origin ∧ ¬ destination) :
    ¬ (hear → origin ∨ destination) := by
  exact fun claim => (claim sound).elim unknown.1 unknown.2

/-! Jhn.3.22 Jhn.3.23 Jhn.3.24 Jhn.3.25 Jhn.3.26 Jhn.4.1 Jhn.4.2 Jhn.4.3 | jesus john aenon salim | Do reports about Jesus baptizing require him to have done so personally?
The narrator distinguishes the activity of the group from that of its members. The disciples can perform it even when Jesus does not do so himself. John is still at Ennon before imprisonment. -/
theorem aenon {Person : Type} (leader : Person) (baptizes : Person → Prop)
    (disciples : ∃ p, baptizes p) (clarification : ¬ baptizes leader) :
    ∃ p, p ≠ leader ∧ baptizes p := by
  obtain ⟨p,h⟩ := disciples
  exact ⟨p,fun eq => clarification (eq ▸ h),h⟩

/-! Jhn.4.3 Jhn.4.4 Jhn.4.5 Jhn.4.6 Jhn.4.7 Jhn.4.8 Jhn.4.27 Jhn.4.28 Jhn.4.29 Jhn.4.30 | jesus sychar jacobs-well woman-at-well | What changes between the request for water and the return of the disciples?
The disciples leave for food before the conversation and return while Jesus speaks. The woman leaves her jar and goes to the city after their return. -/
theorem sychar (leave request returnTime city : Nat) (a : leave < request)
    (b : request ≤ returnTime) (c : returnTime < city) :
    leave < city ∧ city - leave = (request - leave) + (returnTime - request) + (city - returnTime) := by
  omega

/-! Jhn.4.16 Jhn.4.17 Jhn.4.18 Jhn.4.19 | jesus woman-at-well | Does the statement about five past husbands contradict the present answer?
Count former and current husbands separately. With five former husbands and none now the cumulative count is still five. The current companion is excluded by the reply. -/
theorem husband (former current : Nat) (past : former = 5) :
    current = 0 ↔ former + current = 5 := by
  omega

/-! Jhn.4.20 Jhn.4.21 Jhn.4.22 Jhn.4.23 Jhn.4.24 | jesus woman-at-well jerusalem | Do the two proposed locations settle how someone worships?
The reply specifies spirit and truth. In a model using these as the test, changing the site alone cannot change its result. -/
theorem worship (spirit truth : Prop) :
    (∀ _site : Bool, spirit ∧ truth) ↔ spirit ∧ truth := by
  exact ⟨fun h => h true,fun h _ => h⟩

/-! Jhn.4.25 Jhn.4.26 Jhn.4.27 Jhn.4.28 Jhn.4.29 Jhn.4.30 | jesus woman-at-well | How can an identification lead to an invitation to investigate?
Distinguish the statement made to the woman from what her neighbours know. A report can identify the speaker for them without requiring that all have met him. -/
theorem messiah {Person : Type} (speaker expected reported : Person)
    (claim : speaker = expected) (report : reported = speaker) : reported = expected := by
  exact report.trans claim

/-! Jhn.4.31 Jhn.4.32 Jhn.4.33 Jhn.4.34 | jesus | Does the answer about food require a visitor to have brought a meal?
Test the disciples’ question against the explanation about doing the sender’s will. Under that explanation, doing the work can coexist with receiving no meal. -/
theorem food (work : Prop) (doing : work) :
    ∃ brought : Prop, (work ∨ brought) ∧ ¬ brought := by
  exact ⟨False, .inl doing, id⟩

/-! Jhn.4.35 Jhn.4.36 Jhn.4.37 Jhn.4.38 | jesus | Can the reaper claim all the labour of the harvest?
A distinct sower who has already laboured supplies a counterexample to the claim that the reaper is the only contributor. -/
theorem harvest {Worker : Type} (sower reaper : Worker) (labour : Worker → Prop)
    (apart : sower ≠ reaper) (earlier : labour sower) :
    ¬ ∀ p, labour p → p = reaper := by
  exact fun claim => apart (claim sower earlier)

/-! Jhn.4.28 Jhn.4.29 Jhn.4.30 Jhn.4.39 Jhn.4.40 Jhn.4.41 Jhn.4.42 | woman-at-well sychar samaritans jesus | What changes when the people hear for themselves?
The woman’s words initiate the visit. On hearing Jesus the townspeople have another ground for belief. Deleting the first report from the later set still leaves a witness. -/
theorem testimony (grounds : List String) (heard : "heard directly" ∈ grounds) :
    "heard directly" ∈ grounds.filter (· != "report") := by
  exact List.mem_filter.mpr ⟨heard,by decide⟩

/-! Jhn.4.40 Jhn.4.41 Jhn.4.42 Jhn.4.43 Jhn.4.44 Jhn.4.45 | jesus galilee | Does a welcome prove that a prophet is honoured at home?
The narrator connects the reception to what the Galileans saw at the feast. A welcome and the proverb about honour can both stand unless a welcome entails honour. -/
theorem welcome (welcome honour : Prop) (received : welcome) (proverb : ¬ honour) :
    ¬ (welcome → honour) := by
  exact fun rule => proverb (rule received)

/-! Jhn.2.1 Jhn.2.11 Jhn.4.46 Jhn.4.47 Jhn.4.54 Jhn.21.2 Jos.19.28 | cana kanah galilee jesus | Which Cana connects the two signs?
John locates both episodes in Galilee. The directory keeps the town in Josue separate even though the Douay spelling coincides. -/
theorem twoSigns (first second : Catalog.Entry) (a : first = Catalog.cana) (b : second = Catalog.cana) :
    first = second ∧ second ≠ Catalog.kanah := by
  subst first
  subst second
  decide

/-! Jhn.4.46 Jhn.4.47 Jhn.4.48 Jhn.4.49 Jhn.4.50 Jhn.4.51 Jhn.4.52 Jhn.4.53 Jhn.4.54 | jesus cana capernaum | Which comparison persuaded the father?
The servants date the change to the seventh hour of the preceding day. Compare on a common clock. The testimony concerns the time of improvement, distinct from the later meeting. -/
theorem hour (promise recovery meeting : Nat) (word : promise = 7)
    (report : recovery = 7) (later : 24 ≤ meeting) :
    promise = recovery ∧ recovery < meeting ∧ 17 ≤ meeting - recovery := by
  omega

end Bible.JacobsWell
