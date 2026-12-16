import Bible.Catalog

namespace Bible.JeremiahCoasts

/-! Jer.6.23 Jer.50.42 Jer.51.55 | jeremiah babylon | Does a shared roar identify a single scene?
The first two descriptions compare a voice to the sea. The third speaks of many waters. Repetition of a sound across different settings prevents identification of a setting from that sound alone. -/
theorem roar {Scene Sound : Type} (image : Scene → Sound) (a b : Scene)
    (distinct : a ≠ b) (same : image a = image b) :
    ¬ ∃ recover : Sound → Scene, ∀ s, recover (image s) = s := by
  rintro ⟨recover, h⟩
  exact distinct ((h a).symm.trans ((congrArg recover same).trans (h b)))

/-! Jer.47.2 Jer.47.4 Jer.47.7 | philistia tyre sidon ashkelon jeremiah | How far does the image of the overflowing torrent extend?
The opening description takes in the land and everything in it. Apply that scope to the coastal districts, including the named example of Ascalon. The image alone does not locate a historical flood. -/
theorem coast {Place : Type} (district land included : Place → Prop)
    (inside : ∀ x, district x → land x) (whole : ∀ x, land x → included x)
    (ascalon : Place) (named : district ascalon) :
    included ascalon ∧ ¬ ∃ x, district x ∧ ¬ included x := by
  refine ⟨whole _ (inside _ named), ?_⟩
  rintro ⟨x, d, out⟩
  exact out (whole _ (inside _ d))

/-! Jer.48.32 Jer.48.34 | sibmah jazer jazer-sea nimrim moab | Is the sea of Jazer the only water named in the lament?
The vine reaches the sea of Jazer in verse 32. Verse 34 names the waters of Nemrim. The two catalog labels are distinct. No claim about the course of a waterway follows from the labels. -/
theorem moab : Catalog.«jazer-sea» ≠ Catalog.nimrim ∧
    Catalog.jazer ≠ Catalog.«jazer-sea» := by decide

/-! Jer.49.23 | hamath arpad damascus | What does the image of a troubled sea say about rest?
The named cities hear news that brings distress. Model the loss of rest as the result of distress and apply the chain to the two hearers separately. -/
theorem news (heard troubled rests : Bible.Catalog.Entry → Prop)
    (reports : heard Catalog.hamath ∧ heard Catalog.arpad)
    (effect : ∀ x, heard x → troubled x) (care : ∀ x, troubled x → ¬ rests x) :
    ¬ (rests Catalog.hamath ∨ rests Catalog.arpad) :=
  fun h => h.elim (care _ (effect _ reports.1)) (care _ (effect _ reports.2))

/-! Jer.51.13 Jer.51.32 | babylon jeremiah | Does living by many waters guarantee access to a ford?
The address describes abundance while the report describes loss of access. Even many nearby waters cannot furnish an available crossing if all the fords are unavailable. -/
theorem fords {Site : Type} (ford openToTravel : Site → Prop)
    (closed : ∀ x, ford x → ¬ openToTravel x) : ¬ ∃ x, ford x ∧ openToTravel x := by
  rintro ⟨x,f,p⟩
  exact closed _ f p

/-! Jer.50.38 Jer.51.36 Jer.51.42 | babylon jeremiah | Can the image of a drying spring coexist with the sea covering Babylon?
Separate the city’s own supply from the overwhelming waves. The two descriptions can coexist when the quantities differ. Reading both as the same quantity at the same moment makes their conditions inconsistent. -/
theorem drought : (∃ supply waves : Nat, supply = 0 ∧ 0 < waves) ∧
    ¬ ∃ amount : Nat, amount = 0 ∧ 0 < amount := by
  refine ⟨⟨0,1,rfl,by decide⟩, ?_⟩
  rintro ⟨_,rfl,h⟩
  exact Nat.lt_irrefl _ h

end Bible.JeremiahCoasts
