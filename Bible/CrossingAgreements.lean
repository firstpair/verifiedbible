import VerifiedTalmud.HowTheCampWasStruck
import VerifiedTalmud.WhoTookJosephsBones
import VerifiedTalmud.JosephAndTheLeviteCamp
import VerifiedTalmud.JosephWithinCamp
import VerifiedTalmud.KindlingNeitherEarlyNorLate
import VerifiedTalmud.RebellionAtTheSea
import VerifiedTalmud.PlacesOfMiraclesFromTheSeaToJericho
import VerifiedTalmud.ThreeInPharaohsCounsel
import VerifiedTalmud.YoursOLordIsTheGreatness
import VerifiedTalmud.SongLikeHallelOrLikeShema
import VerifiedTalmud.FlocksThatRecognizedHimFirst
import VerifiedTalmud.BindingTheLulavForBeauty
import VerifiedTalmud.PenPassedOverTheWriting
import VerifiedTalmud.FourAcquisitions
import VerifiedTalmud.HandsOfTheRighteous

namespace Bible.CrossingAgreements
open Talmud

/-! Exo.13.19 Jos.24.32 | moses joseph | Why do Exodus and Joshua supply different answers to who carried the bones?
The Talmud contrasts the named agent Moses with the collective attribution to Israel. The flag selects which verse is being read. The identity of Joseph remains fixed. This test identifies the wording of each account and leaves open how the work was shared. -/
theorem bearer (exodus : Bool) :
    WhoTookJosephsBones.bonesTakenBy exodus = "Moses" ↔ exodus = true := by
  have h := WhoTookJosephsBones.textualCase.2
  cases exodus
  · rw [h.2]
    decide
  · rw [h.1]
    decide

/-! Exo.13.19 | moses joseph | Do the two discussions put the repeated words “with him” in the same place?
The discussion of the Levite camp adds seven introductory words. After allowing for those words, the positions of both occurrences agree. Indices start at zero and refer to the Hebrew paragraphs. -/
theorem withHim (n : Nat) : n ∈ JosephWithinCamp.atWords ["עמו"] ↔
    n + 7 ∈ (JosephWithinCamp.atWords ["עמו"]).map (· + 7) := by
  rw [JosephAndTheLeviteCamp.consequence.2.2.1, JosephWithinCamp.boundary.2.2.1]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-! Exo.13.21 Exo.13.22 |  | How does the change from cloud to fire enter the discussion of timing?
The commentary uses the continuity of the pillars to discuss lighting at the proper time. With lateness excluded, avoiding an early start is the exact remaining condition in its model. -/
theorem light (early : Bool) :
    KindlingNeitherEarlyNorLate.properTime early false = true ↔ early = false := by
  rw [(KindlingNeitherEarlyNorLate.textualCase early).2]
  simp

/-! Exo.14.11 | moses | How does the commentary arrive at two occasions of protest?
The complaint in Exodus supplies the descent in the commentary’s count. The exposition also counts an ascent. With one descent fixed, the total of two requires exactly one ascent. -/
theorem complaints (up : Nat) : 1 + up = 2 ↔ up = 1 := by
  constructor
  · omega
  · exact (RebellionAtTheSea.textualCase 1 up).2 rfl

/-! Exo.14.16 Jos.4.23 Jos.4.24 | moses jordan | How many other sites complete the list with the three crossings and three stones?
The commentary groups the sea, Jordan and streams of Arnon as crossings. With three stones also counted, a list of eight places requires two further entries. -/
theorem crossings (others : Nat) :
    PlacesOfMiraclesFromTheSeaToJericho.miracleSites 3 3 others = 8 ↔ others = 2 := by
  constructor
  · unfold PlacesOfMiraclesFromTheSeaToJericho.miracleSites
    omega
  · exact (PlacesOfMiraclesFromTheSeaToJericho.textualCase 3 3 others).2 rfl rfl

/-! Gen.9.11 Exo.14.23 Exo.14.27 | noah moses | How does the commentary reconcile the covenant after the flood with the return of the sea?
It distinguishes a flood brought upon people from people entering the water themselves. With the first possibility excluded by the oath as interpreted here, absence of both causes is equivalent to absence of entry. -/
theorem floodOath (entered : Bool) :
    ThreeInPharaohsCounsel.byWater false entered = false ↔ entered = false := by
  rw [(ThreeInPharaohsCounsel.textualCase false entered).2.2]
  simp

/-! Exo.14.31 1Ch.29.11 | moses david | Which reading connects greatness to the crossing?
The two interpretations assign different events to the first attribute in the prayer. The imported register uses 0 for creation and 5 for the division of the sea. The second assignment identifies Rabbi Akiva’s view. -/
theorem greatness (akiva : Bool) :
    YoursOLordIsTheGreatness.refersTo akiva 0 = 5 ↔ akiva = true := by
  cases akiva
  · rw [YoursOLordIsTheGreatness.textualCase.2.1]
    decide
  · rw [(YoursOLordIsTheGreatness.consequence 0).2.1]
    decide

/-! Exo.15.1 | moses | How do response and unison differ in the readings of the song?
With the response after every phrase enabled and the unison alternative available, the Hallel setting selects response and rules out unison. Switching that setting off reverses the two outcomes. -/
theorem song (hallel : Bool) :
    SongLikeHallelOrLikeShema.respondsAfter hallel true = true ↔
      ¬ SongLikeHallelOrLikeShema.inUnison true hallel = true := by
  rw [(SongLikeHallelOrLikeShema.textualCase hallel true).2,
    (SongLikeHallelOrLikeShema.consequence true hallel).2.2]
  cases hallel <;> decide

/-! Exo.15.2 |  | Who recognizes the speaker’s God first in the homily?
The homily gives the first recognition at the sea to the children raised in the fields. Fixing the scene at the sea leaves that description as the distinguishing condition. -/
theorem recognition (field : Bool) :
    FlocksThatRecognizedHimFirst.recognizedFirst field true = true ↔ field = true := by
  have h := FlocksThatRecognizedHimFirst.consequence.2
  cases field
  · rw [h.2]
  · rw [h.1]

/-! Exo.15.2 |  | How does the appeal to beauty affect two different practices?
Two discussions read the song as a call to beautify observance. On the Rabbis’ views modeled here, the same beauty requirement motivates binding the lulav and rules out tracing over the writing. The comparison holds when both cases use the same requirement. -/
theorem beauty (beauty : Bool) :
    BindingTheLulavForBeauty.mitzvaToBind false beauty = true ↔
    PenPassedOverTheWriting.valid false beauty = false := by
  rw [(BindingTheLulavForBeauty.consequence beauty).2,
    (PenPassedOverTheWriting.consequence false beauty).2]
  simp

/-! Exo.15.16 |  | What does counting Israel contribute to the list of acquisitions?
The song calls the people a possession. The commentary counts Torah, heaven and earth together, the Temple and Israel. If the first three entries count once each, a total of four requires one entry for Israel. -/
theorem possession (people : Nat) :
    FourAcquisitions.acquisitions 1 1 1 people = 4 ↔ people = 1 := by
  constructor
  · unfold FourAcquisitions.acquisitions
    omega
  · intro one
    exact one.symm ▸ FourAcquisitions.consequence.2

/-! Exo.15.17 |  | When does a plural expression challenge the comparison of hands?
The discussion contrasts the two hands associated with the sanctuary with one hand in creation. In the objection modeled by the commentary, a plural challenges the contrast precisely when it refers to hands and excludes a reading as fingers. -/
theorem hands (plural fingers : Bool) :
    HandsOfTheRighteous.objection plural fingers = true ↔ fingers = false ∧ plural = true :=
  (HandsOfTheRighteous.consequence plural fingers).2.trans and_comm

/-! Exo.14.31 | moses | How does the commentary distinguish the image of a hand from that of a finger?
The phrase about the hand at the sea enters a comparison of two interpretations in a later discussion. Restricting the candidates to Rabbi Eliezer and Rabbi Yehoshua, the hand reading identifies the former and the finger reading identifies the latter. -/
theorem hand (p : Person)
    (candidates : p = Catalog.«rabbi-eliezer-b-hyrcanus» ∨ p = Catalog.«rabbi-yehoshua-b-hananyah») :
    HowTheCampWasStruck.meansOf p = some "יד" ↔ HowTheCampWasStruck.meansOf p ≠ some "אצבע" := by
  have h := HowTheCampWasStruck.textualCase.2
  rcases candidates with rfl | rfl
  · rw [h.1]
    decide
  · rw [h.2]
    decide

/-! Num.21.14 Exo.14.31 1Ch.29.11 | david | Does the association with the streams of Arnon survive a change of interpreter?
In the commentary’s first assignment the fifth attribute points to Arnon, coded 4. Rabbi Akiva assigns a different event to every attribute. Hence the Arnon code for that position identifies the first assignment. -/
theorem streams (akiva : Bool) :
    YoursOLordIsTheGreatness.refersTo akiva 4 = 4 ↔ akiva = false := by
  have first := YoursOLordIsTheGreatness.textualCase.2.2.2
  have other := (YoursOLordIsTheGreatness.consequence 4).2.2.2
  cases akiva
  · exact ⟨fun _ => rfl, fun _ => first⟩
  · exact ⟨fun h => False.elim (other (h.trans first.symm)), fun h => Bool.noConfusion h⟩

end Bible.CrossingAgreements
