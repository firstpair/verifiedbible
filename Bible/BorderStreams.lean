
namespace Bible.BorderStreams

/-! Num.21.12 Deu.2.13 Deu.2.14 | zered | Does arriving at the Zered date every earlier camp?
The account gives thirty-eight years from Cadesbarne to the crossing. A stop before the crossing can divide that interval in more than one way. -/
theorem years (before after : Nat) (h : before + after = 38) : before ≤ 38 ∧ after ≤ 38 ∧ ∃ x y : Nat, x + y = 38 ∧ x ≠ before := by
  refine ⟨by omega, by omega, ?_⟩
  by_cases b : before = 0
  · exact ⟨38,0,rfl,by omega⟩
  · exact ⟨0,38,rfl,Ne.symm b⟩

/-! Num.21.13 Num.21.15 Num.22.36 Jdg.11.18 Jdg.11.19 | arnon jephthah balak | Does reaching a border imply entering Moab?
Jephthah distinguishes the camp across the Arnon from entry into Moab. Balak later comes out to a border town. A meeting on the boundary alone gives no proof of entry. -/
theorem approach (atEdge entered : Prop) (edge : atEdge) (outside : ¬ entered) : ¬ (atEdge → entered) := by
  exact fun h => outside (h edge)

/-! Num.21.24 Num.21.26 Num.21.28 Jdg.11.19 Jdg.11.21 Jdg.11.22 | arnon jabbok sihon jephthah | Who held the land immediately before Israel acquired it?
Model the reported succession of holders. A previous Moabite claim and the immediate Amorrite predecessor answer different questions. The ordering alone settles no question about rightful ownership. -/
theorem prior {Holder : Type} (moab sihon israel : Holder) (h : moab ≠ sihon) :
    [moab,sihon,israel][1]? = some sihon ∧ [moab,sihon,israel][1]? ≠ some moab := by
  simp [Ne.symm h]

/-! Deu.2.24 Deu.2.36 Deu.2.37 Deu.3.16 Jos.12.2 | arnon jabbok | Does the report of taking every town include the Ammonite bank?
Restrict the universal claim to the towns in the campaign. If a town on the Jabbok was left untouched, the universal claim itself excludes it from that domain. -/
theorem limits {Town : Type} (campaign taken : Town → Prop) (all : ∀ x, campaign x → taken x)
    (bank : Town) (untouched : ¬ taken bank) : ¬ campaign bank := by
  exact fun h => untouched (all bank h)

/-! Deu.3.8 Deu.3.12 Deu.4.48 Jos.13.9 Jos.13.16 | arnon | Does a common starting point make two territories equal?
The regional survey and the tribal allotment both start at Aroer. Model them as intervals with that common origin. A shorter reach gives a strict inclusion even with a shared first point. -/
theorem nested (start localEnd farEnd : Nat) (h : start ≤ localEnd) (k : localEnd < farEnd) :
    (∀ p, start ≤ p ∧ p ≤ localEnd → start ≤ p ∧ p ≤ farEnd) ∧
    ∃ p, start ≤ p ∧ p ≤ farEnd ∧ ¬ p ≤ localEnd := by
  exact ⟨fun _ hp => ⟨hp.1, Nat.le_trans hp.2 (Nat.le_of_lt k)⟩, farEnd, by omega⟩

/-! Isa.15.7 Isa.16.2 Jer.48.20 | arnon brook-of-the-willows | Which details distinguish the movements in the Moab oracles?
Isaiah describes movement toward the willows and compares people at the crossing to displaced birds. Jeremiah commands that news be told at the Arnon. Announcing displacement at a place does not imply that every hearer fled through it. -/
theorem moab (told fled : Prop) (news : told) (stayed : ¬ fled) : ¬ (told → fled) := by
  exact fun rule => stayed (rule news)

/-! Num.34.5 Jos.15.4 Jos.15.47 | brook-of-egypt | Is the torrent the last point in both southern boundary lists?
The detailed lists go from Asemona to the torrent and on to the sea. The coastal towns are described by the same two water landmarks. The intermediate landmark and the terminus play different roles. -/
theorem ending {Site : Type} (asemona brook sea : Site) (h : brook ≠ sea) :
    [asemona,brook,sea].getLast? = some sea ∧ [asemona,brook,sea].getLast? ≠ some brook := by
  simp [Ne.symm h]

/-! Jos.13.3 Amo.6.15 2Ch.7.8 | brook-of-egypt brook-of-the-arabah | How much does a shared endpoint establish about a boundary?
Joshua uses an Egyptian watercourse as a limit. Amos and Chronicles both mention Emath but name different torrents. If the other endpoints differ, sharing Emath cannot identify the two spans. -/
theorem terms {Site : Type} (emath egypt desert : Site) : (emath,egypt) = (emath,desert) ↔ egypt = desert := by
  simp

/-! 1Ki.8.65 2Ch.7.8 2Ch.7.9 | brook-of-egypt solomon | How can the assembly from Emath to Egypt keep a seven-day and a fourteen-day observance?
Chronicles distinguishes dedication from the festival. Counting both successive seven-day periods explains the combined duration in Kings. -/
theorem feast (dedication feast : Nat) (d : dedication = 7) (f : feast = 7) : dedication + feast = 14 ∧ feast < dedication + feast := by
  omega

/-! Ezk.47.19 Ezk.48.28 | brook-of-egypt ezekiel | Does the shorter description of Gad’s edge preserve the outer points?
Compare the Douay lists by dropping the intermediate torrent from the longer list. Thamar, Cades and the sea remain in order. -/
theorem south {Site : Type} (thamar cades torrent sea : Site) :
    [thamar,cades,torrent,sea].eraseIdx 2 = [thamar,cades,sea] := by
  rfl

end Bible.BorderStreams
