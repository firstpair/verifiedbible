import Bible.Catalog
import VerifiedTalmud.NavotCursedGodAndKing
import VerifiedTalmud.SatanInclinationAndAngelOfDeath

namespace Bible.WordsForWrongdoing

def belial (k : Catalog.Entry) := if k = Catalog.satan then "בליעל" else ""

def direct (k : Catalog.Entry) := if k = Catalog.satan then "השטן" else ""

/-! Deu.13.13 Jdg.19.22 Jdg.20.13 1Sa.2.12 1Sa.10.27 2Ch.13.7 | satan | Does STEP’s shared heading imply that every one of these passages names Satan?
The language is about people who lead a town astray, the men of Gabaa, the sons of Heli, those who reject Saul and the opponents of Roboam. The unpointed Hebrew in these six windows uses the expression with Belial. It differs from the designation of the adversary in Job. -/
theorem plural :
    let lines := [["אנשים","בני","בליעל"],["אנשי","בני","בליעל"],["האנשים","בני","בליעל"],
      ["עלי","בני","בליעל"],["ובני","בליעל","אמרו"],["רקים","בני","בליעל"]]
    lines.map (fun l => l.count (belial Catalog.satan)) = List.replicate 6 1 ∧
      lines.flatten.count "בני" = 5 ∧ lines.flatten.count "ובני" = 1 ∧
      direct Catalog.satan ∉ lines.flatten := by
  decide

/-! 1Sa.1.16 1Sa.25.17 1Sa.25.25 2Sa.16.7 2Sa.20.1 | satan | Do all uses of the expression have the same speaker or force?
Anna asks that the expression not be applied to her. The servant warns about Nabal, and Abigail uses a different construction for him. Semei uses it as a curse, and the narrator supplies Seba’s own name. The words immediately before the designation distinguish daughter, son and man. -/
theorem speakers :
    let anna := ["בת","בליעל"]
    let servant := ["בן","בליעל"]
    let abigail := ["איש","הבליעל","הזה","על","נבל"]
    let curse := ["ואיש","הבליעל"]
    let seba := ["איש","בליעל","ושמו","שבע"]
    [anna,servant,seba].map (fun l => l[1]?) = List.replicate 3 (some (belial Catalog.satan)) ∧
      [anna.head?,servant.head?,seba.head?].Nodup ∧ abigail[1]? = curse[1]? ∧
      curse[1]? ≠ anna[1]? ∧ seba.drop 2 = ["ושמו","שבע"] := by
  decide

/-! 1Sa.30.22 2Sa.22.5 2Sa.22.6 2Sa.23.6 Nam.1.15 | satan | What changes when the term appears in the song about floods?
Douay uses “wicked and unjust men” in the dispute over spoils and “transgressors” in the saying about thorns. The song speaks of floods of Belial and Nahum of Belial passing through no more. The comparison strips only the conjunction in the first two examples. The flood phrase has no kinship term. -/
theorem floods :
    let dispute := ["איש","רע","ובליעל"]
    let thorns := ["ובליעל","כקוץ"]
    let floods := ["נחלי","בליעל","יבעתני"]
    let prophet := ["בך","בליעל","כלה","נכרת"]
    dispute.getLast? = thorns.head? ∧ dispute.getLast? = some ("ו" ++ belial Catalog.satan) ∧
      floods[1]? = prophet[1]? ∧ floods.take 2 = ["נחלי",belial Catalog.satan] ∧ "בני" ∉ floods := by
  decide

/-! 1Ki.21.10 1Ki.21.13 | satan | Why can the charge against Naboth include the king under either view of inheritance?
The order calls for two sons of Belial. The account of their testimony uses the phrase again, though Douay changes to “sons of the devil”. The Talmud considers a legal reason and the purpose of increasing anger. If the king does not inherit, only the second explains his mention in this model. -/
theorem accusers (anger : Bool) :
    let witnesses := ["שני","האנשים","בני","בליעל"]
    (witnesses.getLast? = some (belial Catalog.satan) ∧
      (Talmud.NavotCursedGodAndKing.words.drop 11).take 4 = ["ברך","נבות","אלהים","ומלך"] ∧
      Talmud.NavotCursedGodAndKing.mentionKing false anger = true) ↔ anger = true := by
  dsimp only
  have quote := (Talmud.NavotCursedGodAndKing.textualCase anger).1.2
  rw [and_iff_right (by decide),and_iff_right quote]
  obtain ⟨yes,no⟩ := (Talmud.NavotCursedGodAndKing.consequence false).2
  cases anger
  · rw [no]
  · rw [yes]

/-! Job.2.6 Job.2.7 | satan | What does the instruction to spare Job’s life contribute to the interpretation of the adversary?
The narrative names the adversary who goes out and strikes Job. Reish Lakish’s explanation also speaks of the evil inclination and the angel of death. Counting the third aspect adds one to the total whether or not the second is counted. The full count needs both identifications. -/
theorem aspects (inclination angel : Catalog.Entry → Bool) :
    Talmud.SatanInclinationAndAngelOfDeath.aspects (inclination Catalog.satan) (angel Catalog.satan) = 3 ↔
      inclination Catalog.satan = true ∧ angel Catalog.satan = true := by
  have plus := (Talmud.SatanInclinationAndAngelOfDeath.consequence (inclination Catalog.satan)).2
  have full := (Talmud.SatanInclinationAndAngelOfDeath.textualCase false false).2.1
  cases h : angel Catalog.satan
  · cases inclination Catalog.satan <;> decide
  · constructor
    · rw [plus]
      cases inclination Catalog.satan <;> decide
    · intro both
      rw [both.1]
      exact full

/-! Wis.2.24 Sir.21.30 1Ti.6.9 | satan | Is the same claim made about the devil in the three Douay passages?
Wisdom links the devil’s envy to death. Ecclesiasticus describes a curse that rebounds on the speaker. The warning about wealth in Timothy names a snare whose owner is explicit in Douay and absent in the supplied Greek clause. The comparison keeps the English contexts apart. -/
theorem voices :
    let word := fun (k : Catalog.Entry) => if k = Catalog.satan then "devil" else ""
    let envy := ["envy","of","the","devil"]
    let curse := ["ungodly","curseth","the","devil"]
    let wealth := ["snare","of","the","devil"]
    let greek := ["πειρασμον","και","παγιδα","και","επιθυμιας"]
    [envy,curse,wealth].filterMap List.getLast? = List.replicate 3 (word Catalog.satan) ∧
      [envy.head?,curse.head?,wealth.head?].Nodup ∧ "διαβολου" ∉ greek := by
  decide

end Bible.WordsForWrongdoing
