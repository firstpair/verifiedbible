import Bible.Catalog

namespace Bible.SecondCorinthVeil

/-! 2Co.3.1 2Co.3.2 2Co.3.3 | jesus | Does calling the community a letter make writing in ink necessary?
Asked about letters of recommendation, Paul describes the readers themselves as the letter of Christ, ministered through the writers and publicly read. He expressly sets aside ink as the medium. This letter therefore defeats the proposed rule that anything publicly readable must be written in ink. -/
theorem letter (letterOf : Nat → Talmud.Person → Prop)
    (readable ink : Nat → Prop)
    (church : Nat)
    (report : letterOf church Catalog.jesus ∧ readable church)
    (medium : ¬ ink church) : letterOf church Catalog.jesus ∧ ¬ (∀ x, readable x → ink x) := by
  exact ⟨report.1,fun h => medium (h church report.2)⟩

/-! 2Co.3.3 2Co.3.6 Jer.31.33 Ezk.36.26 |  | Which features of the comparison come from the two prophetic images?
Jeremiah places the writing of the law in the heart. Ezekiel describes the removal of a stony heart and the gift of a heart of flesh and a new spirit. Paul speaks of an inscription by the Spirit on hearts of flesh. Treat writing in the heart and the change of material as independent features. Their conjunction distinguishes this description from writing on stone. -/
theorem heart (inscribed flesh stone : Nat → Prop)
    (letter : Nat)
    (writing : inscribed letter)
    (medium : flesh letter)
    (opposition : ∀ x, flesh x → ¬ stone x) : ∃ x, inscribed x ∧ flesh x ∧ ¬ stone x := by
  exact ⟨letter,writing,medium,opposition _ medium⟩

/-! 2Co.3.4 2Co.3.5 2Co.3.6 | jesus | How can Paul claim confidence and disclaim independent sufficiency?
Confidence is said to come through Christ. Capacity to serve the new covenant is attributed to God, while sufficiency from the writers themselves is denied. Their capacity for that ministry can follow from the external source with no appeal to self-sufficiency. -/
theorem source (confidentThrough : Talmud.Person → Prop)
    (sufficientOfSelf madeFit ministers : Prop)
    (confidence : confidentThrough Catalog.jesus)
    (denial : ¬ sufficientOfSelf)
    (gift : madeFit)
    (effect : madeFit → ministers) :
    confidentThrough Catalog.jesus ∧ ministers ∧ ¬ (ministers → sufficientOfSelf) := by
  grind

/-! 2Co.3.7 2Co.3.8 2Co.3.9 Exo.34.29 Exo.34.30 | israel moses | How does the greater-glory comparison depend on the earlier glory?
The letter recalls the response of the children of Israel to Moses' face. It grants glory even to the ministry engraved on stones and argues to a greater glory for the ministry of the Spirit. The comparison needs the extra ordering premise. Merely having two ministries would not supply it. -/
theorem greater (couldGaze : Talmud.Person → Talmud.Person → Prop)
    (earlier later : Nat)
    (response : ¬ couldGaze Catalog.israel Catalog.moses)
    (glory : 0 < earlier)
    (comparison : earlier < later) : ¬ couldGaze Catalog.israel Catalog.moses ∧ 1 < later := by
  exact ⟨response,by omega⟩

/-! 2Co.3.9 2Co.3.10 2Co.3.11 |  | Does losing prominence in comparison mean the earlier ministry never had glory?
Paul speaks of something glorious losing its standing in the presence of a glory that exceeds it, then contrasts what passes with what remains. In a relative ranking an earlier positive value can still fail to be greatest. There is no inference to an original value of zero. -/
theorem surpassing (old lasting : Nat)
    (positive : 0 < old)
    (surpassing : old < lasting) : old ≠ 0 ∧ ¬ lasting ≤ old := by
  omega

/-! 2Co.3.12 2Co.3.13 2Co.3.14 Exo.34.33 Exo.34.34 Exo.34.35 | israel moses | Was the covering on Moses' face permanent in the Exodus account?
Paul recalls Moses veiling his face before the children of Israel. Exodus describes both the covering and its removal on entering to speak with the Lord. These observations rule out treating the physical covering as continuously present. The application to reading is a further step in the letter. -/
theorem veil (covered : Talmud.Person → Nat → Prop)
    (beforePeople : Nat → Talmud.Person → Prop)
    (outward inward : Nat)
    (before : beforePeople outward Catalog.israel)
    (veiled : covered Catalog.moses outward)
    (removed : ¬ covered Catalog.moses inward) :
    beforePeople outward Catalog.israel ∧ outward ≠ inward ∧ ¬ (∀ t, covered Catalog.moses t) := by
  grind

/-! 2Co.3.14 2Co.3.15 2Co.3.16 | jesus moses | What happens if the condition for removal holds at a reading of Moses?
The text describes a veil upon the heart in the reading of Moses and its removal on turning to the Lord. Christ is named in the claim about removal. A reading at which the veil remains cannot simultaneously meet the stated condition. The comparison does not equate the reader with the person whose writings are read. -/
theorem reading (reads removedIn : Nat → Talmud.Person → Prop)
    (turns veiled : Nat → Prop)
    (rule : ∀ n, turns n → removedIn n Catalog.jesus)
    (change : ∀ n, removedIn n Catalog.jesus → ¬ veiled n) :
    ∀ n, reads n Catalog.moses ∧ veiled n → ¬ turns n := by
  exact fun n h t => change _ (rule _ t) h.2

/-! 2Co.3.16 2Co.3.17 2Co.3.18 |  | What two claims are made about the Spirit and the uncovered face?
Paul associates the presence of the Spirit with liberty and describes those beholding with uncovered face as transformed into the same image by the Spirit. For two participants meeting the stated conditions, both are free and their target image is one. No equation of the participants themselves follows. -/
theorem liberty (spirit beholds free : Nat → Prop)
    (image : Nat → Nat)
    (target : Nat)
    (liberty : ∀ p, spirit p → free p)
    (change : ∀ p, spirit p → beholds p → image p = target) :
    ∀ a b, spirit a ∧ beholds a → spirit b ∧ beholds b → free a ∧ free b ∧ image a = image b := by
  intro a b x y
  exact ⟨liberty _ x.1,liberty _ y.1,(change _ x.1 x.2).trans (change _ y.1 y.2).symm⟩

end Bible.SecondCorinthVeil
