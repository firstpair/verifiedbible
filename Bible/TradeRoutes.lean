import Bible.Catalog

namespace Bible.TradeRoutes

/-! 1Ki.10.11 1Ki.10.12 2Ch.9.10 2Ch.9.11 | solomon hiram ophir | What use of the imported wood survives the difference between rails and stairs?
Both accounts describe instruments for singers. If the architectural descriptions are left open, their shared mention of harps still supplies a common use. -/
theorem wood {Use : Type} (kings chronicles : Use → Prop) (harp : Use)
    (first : kings harp) (second : chronicles harp) : ¬ ∀ u, kings u → ¬ chronicles u :=
  fun disjoint => disjoint harp first second

/-! Neh.13.16 Neh.13.17 Neh.13.19 Neh.13.20 Neh.13.21 | nehemiah tyre jerusalem | Did closing the gates immediately end all visits by merchants?
The account distinguishes selling fish on the Sabbath from subsequently waiting outside. If a visit includes waiting outside a shut gate, the later absence of merchants cannot be dated to the first closure. -/
theorem marketDay (closed waiting visit : Nat → Prop) (day : Nat) (gate : closed day)
    (outside : waiting day) (counts : ∀ d, waiting d → visit d) :
    ¬ ∀ d, closed d → ¬ visit d :=
  fun rule => rule day gate (counts day outside)

/-! Isa.23.2 Isa.23.3 Isa.23.4 Isa.23.5 Isa.23.6 | isaiah tyre sidon | Why would Egypt grieve over news about Tyre?
Isaiah joins Sidon’s sea traffic, the Nile harvest and Egyptian grief. Reading trade in the harvest as a reason for concern gives the connection if disruption of that market matters to Egypt. This economic explanation is an interpretive premise. -/
theorem revenue (harvest disruption concern grief : Prop) (revenue : harvest)
    (market : harvest ∧ disruption → concern) (response : concern → grief) :
    ¬ grief → ¬ disruption :=
  fun denial loss => denial (response (market ⟨revenue, loss⟩))

/-! Isa.23.7 Isa.23.8 Isa.23.9 Isa.23.10 Isa.23.11 | isaiah tyre | Does the rank of the merchants protect Tyre in the argument of the oracle?
The question about the city’s past glory is answered with a purpose of humbling pride. If rank is present and disgrace follows that purpose, the case refutes the claim that rank always prevents disgrace. -/
theorem counsel (rank purpose disgrace : Prop) (princes : rank) (answer : purpose)
    (effective : purpose → disgrace) : ¬ (rank → ¬ disgrace) :=
  fun shield => shield princes (effective answer)

/-! Isa.23.15 Isa.23.16 Isa.23.17 | isaiah tyre | Are the two mentions of seventy years successive intervals?
On the reading that the song of remembrance and the return to trade are dated from the same start, the two dates coincide. Adding another seventy years would put the return too late. -/
theorem seventy (start song trade : Nat) (memory : song = start + 70)
    (returning : trade = start + 70) : song = trade ∧ trade ≠ song + 70 := by
  omega

/-! Isa.23.17 Isa.23.18 | isaiah tyre | Does resuming trade imply that the proceeds are stored?
The prophecy pairs renewed commerce with dedicating its proceeds to food and clothing. Under its explicit prohibition of storage, even a positive return does not imply a positive reserve. -/
theorem proceeds (income stores : Nat) (earned : 0 < income) (dedicated : stores = 0) :
    ¬ (0 < income → 0 < stores) := by
  omega

/-! Ezk.26.14 Ezk.26.15 Ezk.26.16 Ezk.26.17 Ezk.26.18 | ezekiel tyre | How does news of the port’s destruction reach the lament of the princes?
The oracle addresses the former maritime city and asks whether the islands will shake. The fall occasions alarm and the alarm occasions a lament. Under these two links, indifference would be incompatible with hearing the news. -/
theorem lament (news alarm lament : Prop) (islands : news → alarm) (princes : alarm → lament) :
    ¬ lament → ¬ news :=
  fun quiet report => quiet (princes (islands report))

/-! Ezk.27.1 Ezk.27.2 Ezk.27.3 Ezk.27.10 Ezk.27.11 Ezk.27.33 Ezk.27.34 | ezekiel tyre | Does Tyre’s claim of perfection imply permanence?
The lament recalls the city’s beauty, the contributions of many peoples and its wealth before describing loss at sea. If the earlier and later descriptions concern Tyre, they disprove a guarantee of permanence from earlier beauty and prosperity. -/
theorem beauty (beautiful wealthy lost : Catalog.Entry → Prop)
    (adorned : beautiful Catalog.tyre) (rich : wealthy Catalog.tyre)
    (fall : lost Catalog.tyre) : ¬ ∀ c, beautiful c ∧ wealthy c → ¬ lost c :=
  fun rule => rule _ ⟨adorned, rich⟩ fall

/-! Ezk.27.35 Ezk.27.36 Rev.18.11 Rev.18.14 Rev.18.15 Rev.18.16 | tyre babylon | What makes the merchants’ earlier riches compatible with later mourning?
Ezekiel records reactions to the port’s loss. Revelation explicitly gives the loss of buyers as a reason for mourning. A merchant enriched earlier who now lacks a buyer defeats the inference from former wealth to present demand. -/
theorem buyers {Trader : Type} (rich buyer mourns : Trader → Prop) (merchant : Trader)
    (past : rich merchant) (now : ¬ buyer merchant) (reason : ∀ m, ¬ buyer m → mourns m) :
    (∃ m, rich m ∧ mourns m) ∧ ¬ ∀ m, rich m → buyer m :=
  ⟨⟨merchant, past, reason _ now⟩, fun rule => now (rule _ past)⟩

end Bible.TradeRoutes
