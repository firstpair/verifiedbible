import Bible.Catalog

namespace Bible.JerusalemPools

/-! Jhn.1.44 Jhn.5.1 Jhn.5.2 Jhn.5.3 Jhn.9.7 Jhn.12.21 | bethesda bethsaida shelah-h7975a jerusalem | Which places are distinguished by the setting?
The Douay spelling Bethsaida occurs for the town of the disciples and for the Jerusalem pond. The five porches identify the latter. Siloe in chapter nine is a third directory entry. -/
theorem names  : [Catalog.bethesda, Catalog.bethsaida, Catalog.«shelah-h7975a»].Nodup := by
  decide

/-! Jhn.5.2 Jhn.5.3 Jhn.5.4 Jhn.5.5 Jhn.5.6 Jhn.5.7 | bethesda | Why does the man say that someone else reaches the pool first?
Model times after the water moves. An earlier arrival rules out first place regardless of how many other people wait under the five porches. -/
theorem arrival {Person : Type} (time : Person → Nat) (man : Person)
    (earlier : ∃ p, time p < time man) : ¬ ∀ p, time man ≤ time p := by
  obtain ⟨p,h⟩ := earlier
  exact fun first => Nat.not_le_of_lt h (first p)

/-! Jhn.5.5 Jhn.5.6 Jhn.5.7 Jhn.5.8 Jhn.5.9 | bethesda jesus | Do thirty-eight years of illness mean thirty-eight years beside the pond?
The duration reported is that of the illness. Even if the wait at this location is included in that period, more than one duration is possible. -/
theorem duration (years : Nat) (duration : years = 38) :
    ∃ a b : Nat, 0 < a ∧ a < b ∧ b ≤ years := by
  exact ⟨1,2,by omega⟩

/-! Jhn.5.4 Jhn.5.5 Jhn.5.6 Jhn.5.7 Jhn.5.8 Jhn.5.9 | jesus bethesda | Does the statement about the first entrant exclude another route to recovery?
A sufficient condition for recovery need not be necessary. An instance of recovery without first place is consistent with the stated implication. -/
theorem first (first healed : Prop) (well : healed) (behind : ¬ first) :
    (first → healed) ∧ ¬ (healed → first) := by
  exact ⟨fun _ => well, fun converse => behind (converse well)⟩

/-! Jhn.5.8 Jhn.5.9 Jhn.5.10 Jhn.5.11 Jhn.5.12 Jhn.5.13 | jesus bethesda | Can the healed man report an instruction without knowing the speaker’s name?
He reports what the healer told him before he can identify him. The account separates knowing the instruction from identifying its author. -/
theorem instruction (knowsOrder knowsName : Prop) (answer : knowsOrder) (unknown : ¬ knowsName) :
    ¬ (knowsOrder → knowsName) := by
  exact fun h => unknown (h answer)

/-! Jhn.5.12 Jhn.5.13 Jhn.5.14 Jhn.5.15 Jhn.5.16 | jesus bethesda | How can two different answers about the healer be consistent?
If the man lacks the name when first asked but can give it after the temple meeting, those observations cannot refer to the same instant. -/
theorem later (knows : Nat → Prop) (before after : Nat) (first : ¬ knows before)
    (temple : knows after) : before ≠ after := by
  exact fun eq => first (eq ▸ temple)

/-! Jhn.5.16 Jhn.5.17 Jhn.5.18 | jesus | What does the reply add to the dispute about the sabbath?
Keep the initial objection and the later interpretation of the reply distinct. Treat the second as an additional ground advanced by the opponents. -/
theorem objection (sabbath claim first second : Prop) (a : sabbath → first) (b : claim → second) :
    sabbath ∧ claim → first ∧ second := by
  exact fun h => ⟨a h.1,b h.2⟩

/-! Jhn.5.19 Jhn.5.20 Jhn.5.21 | jesus | How does the discourse link what the Son sees to what he does?
Model the showing and imitation as inclusions between sets of works. The intermediate step can then be removed without assuming that all works are identical. -/
theorem works {Work : Type} (father shown son : Work → Prop)
    (shows : ∀ w, father w → shown w) (does : ∀ w, shown w → son w) :
    ∀ w, father w → son w := by
  exact fun w h => does w (shows w h)

/-! Jhn.5.22 Jhn.5.23 | jesus | What does the warning about withholding honour imply?
The text connects withholding honour from the Son with withholding it from the sender. Contraposition rules out one particular combination. -/
theorem honour (son father : Prop) (warning : ¬ son → ¬ father) : ¬ (father ∧ ¬ son) := by
  exact fun h => warning h.2 h.1

/-! Jhn.5.24 Jhn.5.25 Jhn.5.26 Jhn.5.27 | jesus | What consequences are joined to hearing and believing?
Keep hearing and belief together when applying the promise. If judgment still follows for a hearer, these premises exclude belief in the specified sense. -/
theorem life (hears trusts life judged : Prop) (promise : hears ∧ trusts → life ∧ ¬ judged) :
    hears → judged → ¬ trusts := by
  exact fun h j t => (promise ⟨h,t⟩).2 j

/-! Jhn.5.28 Jhn.5.29 Jhn.5.30 | jesus | Does hearing the same voice force the same outcome?
The account gives distinct consequences for the two kinds of conduct. When those outcomes exclude each other, a person cannot fall under both descriptions in this division. -/
theorem outcomes (good evil life judgment : Prop) (a : good → life) (b : evil → judgment)
    (apart : life → ¬ judgment) : ¬ (good ∧ evil) := by
  exact fun h => apart (a h.1) (b h.2)

/-! Jhn.5.31 Jhn.5.32 Jhn.5.33 Jhn.5.34 Jhn.5.35 Jhn.5.36 Jhn.5.37 | john jesus | Is the case presented as self-testimony alone?
The appeal to John already supplies a witness distinct from Jesus. The speech goes on to distinguish the works and the Father’s testimony from that human witness. -/
theorem witness (testifies : Talmud.Person → Prop) (heard : testifies Catalog.john) :
    ¬ ∀ w, testifies w → w = Catalog.jesus := by
  intro h
  have apart : Catalog.john ≠ Catalog.jesus := by decide
  exact apart (h _ heard)

/-! Jhn.5.38 Jhn.5.39 Jhn.5.40 | jesus | Is searching the scriptures sufficient to come to the speaker?
The rebuke pairs study with refusal. That pair rules out an unconditional inference from one activity to the other. -/
theorem search (search come : Prop) (study : search) (refusal : ¬ come) : ¬ (search → come) := by
  exact fun rule => refusal (rule study)

/-! Jhn.5.41 Jhn.5.42 Jhn.5.43 Jhn.5.44 | jesus | Which recognition does the question distinguish?
The argument addresses those seeking approval from each other while neglecting the other source. The model applies the objection only to that combination. -/
theorem approval (peerApproval divine trust : Prop) (objection : peerApproval ∧ ¬ divine → ¬ trust) :
    trust → peerApproval → ¬ ¬ divine := by
  exact fun t m d => objection ⟨m,d⟩ t

/-! Jhn.5.45 Jhn.5.46 Jhn.5.47 | moses jesus | Does a possible response to Moses guarantee belief?
The Douay text says perhaps. One possible outcome supporting belief cannot establish that all possible outcomes support it. -/
theorem moses (believe : Bool → Prop) (possible : believe true) (alternative : ¬ believe false) :
    (∃ outcome, believe outcome) ∧ ¬ (∀ outcome, believe outcome) := by
  exact ⟨⟨true,possible⟩,fun h => alternative (h false)⟩

/-! Jhn.9.1 Jhn.9.2 Jhn.9.3 | jesus | Does the question about blindness exhaust its possible explanations?
The reply rejects blaming either the man or his parents for his blindness. The model concerns the stated cause in this case. -/
theorem falseChoice (blind ownFault parentalFault : Prop) (caseSeen : blind)
    (a : ¬ ownFault) (b : ¬ parentalFault) : ¬ (blind → ownFault ∨ parentalFault) := by
  exact fun choices => (choices caseSeen).elim a b

/-! Jhn.9.4 Jhn.9.5 Jhn.9.6 Jhn.9.7 | shelah-h7975a jesus | What limit does the image of day and night place on work?
If work in the comparison cannot occur at or after nightfall, the act described must precede that boundary. -/
theorem daylight (work night : Nat) (possible : Prop) (limit : night ≤ work → ¬ possible)
    (performed : possible) : work < night := by
  have h : ¬ night ≤ work := fun n => limit n performed
  omega

/-! Jhn.9.8 Jhn.9.9 Jhn.9.10 Jhn.9.11 Jhn.9.12 | shelah-h7975a jesus | Which question remains unanswered after the account of Siloe?
The man can describe the washing and say who sent him while lacking knowledge of the sender’s current location. -/
theorem whereabouts (how who whereNow : Prop) (answer : how ∧ who) (missing : ¬ whereNow) :
    ¬ (how ∧ who → whereNow) := by
  exact fun h => missing (h answer)

/-! Jhn.9.13 Jhn.9.14 Jhn.9.15 Jhn.9.16 Jhn.9.17 | pharisees jesus | Why do the two assessments of the sign divide the hearers?
The reported arguments use two different tests for divine origin. Applying both tests to the reported event produces opposite conclusions, exposing their incompatibility here. -/
theorem division (sabbath sign fromGod : Prop) (day : sabbath) (event : sign) :
    ¬ ((sabbath → ¬ fromGod) ∧ (sign → fromGod)) := by
  exact fun tests => tests.1 day (tests.2 event)

/-! Jhn.9.18 Jhn.9.19 Jhn.9.20 Jhn.9.21 Jhn.9.22 Jhn.9.23 | jesus | How much of the testimony do the parents supply?
The parents confirm identity and blindness from birth. They refer the questions about how and by whom to their son. Their limited testimony cannot establish knowledge of the whole explanation. -/
theorem parents (identity birth how who : Prop) (known : identity ∧ birth) (unknown : ¬ how ∧ ¬ who) :
    ¬ (identity ∧ birth → how ∨ who) := by
  exact fun rule => (rule known).elim unknown.1 unknown.2

/-! Jhn.9.24 Jhn.9.25 Jhn.9.26 Jhn.9.27 | jesus | Can the man report a change without settling the accusation?
The witness contrasts two observations of his sight. The observations distinguish the times without resolving the disputed assessment of the healer. -/
theorem beforeAfter (sees : Nat → Prop) (thenTime now : Nat) (prior : ¬ sees thenTime) (later : sees now)
    (order : thenTime ≤ now) : thenTime < now := by
  have h : thenTime ≠ now := fun e => prior (e ▸ later)
  omega

/-! Jhn.9.28 Jhn.9.29 Jhn.9.30 Jhn.9.31 Jhn.9.32 Jhn.9.33 Jhn.9.34 | moses jesus | How does the witness respond to uncertainty about origin?
He argues from the opened eyes using a necessary condition of his own. The deduction depends explicitly on his premise about what someone without divine authority can do. -/
theorem answer (fromGod opens : Prop) (claim : ¬ fromGod → ¬ opens) (witness : opens) :
    ¬ ¬ fromGod := by
  exact fun n => claim n witness

/-! Jhn.9.35 Jhn.9.36 Jhn.9.37 Jhn.9.38 | jesus | How does the man’s question about identity become a confession?
He expresses willingness conditional on identification. Once the speaker identifies himself, the conditional can be applied to him. -/
theorem meeting {Person : Type} (speaker son : Person) (trust : Person → Prop)
    (willing : ∀ p, p = son → trust p) (reply : speaker = son) : trust speaker := by
  exact willing speaker reply

/-! Jhn.9.39 Jhn.9.40 Jhn.9.41 | pharisees jesus | What tension closes the exchange about sight?
Use the closing conditional about blindness in the sense of the argument. The statement that guilt remains rules out that particular description. -/
theorem blind (blind guilt : Prop) (reply : blind → ¬ guilt) (remains : guilt) : ¬ blind := by
  exact fun h => reply h remains

end Bible.JerusalemPools
