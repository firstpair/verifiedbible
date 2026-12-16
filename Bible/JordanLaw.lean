
namespace Bible.JordanLaw

/-! Gen.13.10 Gen.13.11 Gen.13.12 | jordan abraham lot sodom | How does Lot’s choice separate the households?
Lot chooses the watered plain and settles near Sodom. Abraham stays in Chanaan. If each household has a single home in this account and the selected homes differ, the households no longer share a home. -/
theorem plain {Place : Type} (abraham lot plain : Place)
    (choice : lot = plain) (apart : abraham ≠ plain) : abraham ≠ lot :=
  fun together => apart (together.trans choice)

/-! Gen.32.7 Gen.32.8 Gen.32.10 | jordan israel | Why does Jacob speak of returning in two companies?
Earlier he divides the company so that if one group is lost the other can escape. On his stated expectation, even the loss of the first would not amount to the loss of both. -/
theorem companies (first second : Prop) (plan : ¬ first → second) : ¬ (¬ first ∧ ¬ second) :=
  fun both => both.2 (plan both.1)

/-! Gen.50.10 Gen.50.11 | jordan joseph egypt | How does the mourning place acquire its name?
The party mourns beyond the Jordan. The local witnesses identify the mourning with Egypt and the account connects their description to the name. The place of observation and the people named need not coincide. -/
theorem mourning {Place People : Type} (observed named : Place → People → Prop)
    (site : Place) (egypt : People) (witnesses : observed site egypt)
    (naming : ∀ p g, observed p g → named p g) : ∃ p, observed p egypt ∧ named p egypt :=
  ⟨site, witnesses, naming site egypt witnesses⟩

/-! Num.13.30 Num.13.31 Num.13.32 | jordan caleb | Does a report of who lives beside the river settle whether Israel can enter?
The scouts agree on inhabitants but give opposing recommendations. If they share the geographical report and differ over entry, the report alone cannot determine their advice. -/
theorem report {Scout : Type} (report recommend : Scout → Prop) (a b : Scout)
    (common : report a ∧ report b) (split : recommend a ∧ ¬ recommend b) :
    ¬ ∀ x y, report x → report y → (recommend x ↔ recommend y) :=
  fun uniform => split.2 ((uniform a b common.1 common.2).mp split.1)

/-! Num.22.1 Num.26.3 Num.26.63 Num.31.12 Num.33.48 Num.33.50 Num.35.1 Num.36.13 Deu.1.5 Deu.4.46 | jordan moses jericho | What links the census and the instructions near Jericho?
The itinerary, census, return to camp and instructions repeatedly locate the people on the plains of Moab. Using a location at the scale of a region gives a shared setting without assuming every event happened on the same day. -/
theorem camp {Region : Type} (camp census instructions moab : Region)
    (arrival : camp = moab) (count : census = moab) (law : instructions = moab) :
    camp = census ∧ census = instructions :=
  ⟨arrival.trans count.symm, count.trans law.symm⟩

/-! Num.32.5 Num.32.19 Num.32.21 Num.32.29 Num.32.30 Num.32.32 | jordan moses reuben gad | How does Moses distinguish a permanent holding from the duty to cross?
The tribes seek a holding east of the river and accept a temporary crossing. Moses promises Galaad upon fulfillment and a different settlement if they refuse. Assume the two allotments are exclusive and the other conditions for allocation have been met. -/
theorem choice (cross galaad west : Prop) (promise : cross → galaad)
    (alternative : ¬ cross → west) (exclusive : galaad → ¬ west) : galaad ↔ cross :=
  ⟨fun east => Classical.byContradiction fun stay => exclusive east (alternative stay), promise⟩

/-! Num.34.12 Num.34.15 Deu.3.8 Deu.3.17 Deu.4.47 Deu.4.49 Jos.12.1 Jos.12.7 Jos.13.8 Jos.13.32 Jos.18.7 | jordan moses joshua | Can “beyond the Jordan” by itself fix the compass direction?
The allocation in Moab concerns the eastern side. Joshua 12 also uses the expression with an explicit western orientation. The two uses refute a fixed equation of “beyond” with east. -/
theorem easternShare {Text : Type} (beyond east : Text → Prop) (a b : Text)
    (eastern : beyond a ∧ east a) (western : beyond b ∧ ¬ east b) :
    a ≠ b ∧ ¬ ∀ t, beyond t → east t :=
  ⟨fun e => western.2 (e ▸ eastern.2), fun rule => western.2 (rule b western.1)⟩

/-! Num.35.10 Num.35.13 Num.35.14 Deu.4.41 Deu.4.42 Deu.4.43 Jos.20.8 Jos.21.36 | jordan moses joshua | Do the three eastern refuge cities exhaust the provision?
Numbers calls for six in all. Deuteronomy and Joshua identify the three east of the river. Counting the eastern list once leaves three for the other side. -/
theorem refuge (east west total : Nat) (partition : total = east + west)
    (law : total = 6) (selected : east = 3) : west = 3 ∧ east < total := by
  omega

/-! Deu.3.20 Jos.1.14 Jos.1.15 Jos.22.4 | jordan moses joshua | When may the eastern tribes return home?
Their own inheritance is already assigned. The undertaking continues until their brothers have rest. Joshua later cites that rest as the reason for releasing them. -/
theorem rest (holding rest released : Prop) (prior : holding)
    (waitFor : released → rest) (order : holding ∧ rest → released) : released ↔ rest :=
  ⟨waitFor, fun peace => order ⟨prior, peace⟩⟩

/-! Deu.3.23 Deu.3.24 Deu.3.25 Deu.3.26 Deu.3.27 Deu.3.28 Deu.4.21 Deu.4.22 Deu.31.2 Jos.1.2 | jordan moses joshua | Does permission to see the land entail permission to cross?
Moses asks to go over and see. He is told to look, denied passage and directed to strengthen Joshua. The distinction between the two men prevents extending the denial to everyone. -/
theorem sight {Person : Type} (see cross : Person → Prop) (m j : Person)
    (view : see m) (denied : ¬ cross m) (successor : cross j) :
    (¬ ∀ p, see p → cross p) ∧ (¬ ∀ p, ¬ cross p) ∧ m ≠ j :=
  ⟨fun rule => denied (rule m view), fun none => none j successor,
    fun same => denied (same.symm ▸ successor)⟩

/-! Deu.2.29 Deu.9.1 Deu.11.31 Deu.12.10 Num.33.51 | jordan moses | What separates passage to the river from settlement beyond it?
The travel request treats reaching the river as a stage. The later instructions distinguish crossing, taking possession and dwelling in the land. Treat those as consecutive milestones, allowing possession and residence to begin together. -/
theorem destination (river cross possess dwell : Nat) (approach : river ≤ cross)
    (entry : cross < possess) (settle : possess ≤ dwell) : river < dwell ∧ cross ≠ dwell := by
  omega

/-! Deu.4.26 Deu.30.17 Deu.30.18 Deu.31.13 Deu.32.47 | jordan moses | Is a long stay guaranteed by entry into the land?
Moses distinguishes entry from continuing in the land. The warning associates turning away with a short stay and the instruction associates keeping the law with length of days. If both directions apply to the same people, a long stay excludes the warned condition. -/
theorem duration (turn keep longStay : Prop) (warning : turn → ¬ longStay)
    (promise : keep → longStay) : (longStay → ¬ turn) ∧ (keep → ¬ turn) :=
  ⟨fun years away => warning away years, fun faithful away => warning away (promise faithful)⟩

/-! Deu.27.2 Deu.27.3 Deu.27.4 | jordan moses | Why set up the stones as the people cross?
The instruction joins erection, preparation and writing. If each word of the law must be inscribed, omitting even one specified word defeats completion even with all stones standing. -/
theorem inscription {Word : Type} (law written : Word → Prop) (complete : Prop)
    (requirement : complete → ∀ w, law w → written w)
    (gap : ∃ w, law w ∧ ¬ written w) : ¬ complete := by
  obtain ⟨w, required, absent⟩ := gap
  exact fun done => absent (requirement done w required)

end Bible.JordanLaw
