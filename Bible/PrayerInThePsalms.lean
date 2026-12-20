import Bible.Catalog
import VerifiedTalmud.AbayeStudyPlace
import VerifiedTalmud.ElazarGatesOfTears
import VerifiedTalmud.EleazarGatesOfTears
import VerifiedTalmud.GodOfJacobAndTheBeam
import VerifiedTalmud.GravityBeforePrayerProofTexts
import VerifiedTalmud.PsalmOfFlightNotLament
import VerifiedTalmud.ScholarsBuildPeace
import VerifiedTalmud.ScrollPlacesAndScripts
import VerifiedTalmud.VigilanceInEveningAndMorning

namespace Bible.PrayerInThePsalms

open Talmud

/-! Psa.25.1 Psa.25.8 | david | Which activity changes place after Abaye hears David’s verse about the house?
Megillah 29a distinguishes study from prayer. Abaye already prayed at the synagogue. Hearing the verse marks the transition in where he studied. In the model a change from no synagogue study to synagogue study selects the two stages in that order. -/
theorem study (early late : Bool) :
    (AbayeStudyPlace.inPassage Catalog.david = true ∧
      AbayeStudyPlace.studiesInSynagogue early ≠ true ∧
      AbayeStudyPlace.studiesInSynagogue late = true) ↔ early = false ∧ late = true := by
  have a := AbayeStudyPlace.consequence early
  have b := AbayeStudyPlace.consequence late
  have d : AbayeStudyPlace.inPassage Catalog.david = true := a.1.2.2.2.1
  rw [d,b.2,Ne,a.2]
  cases early <;> cases late <;> decide

/-! Psa.38.13 Lam.3.8 |  | Which four words of the plea are shared in the two discussions of the gates of tears?
Both Berakhot 32b and Bava Metzia 59a end the citation with the plea for attention to tears. The discussion uses a singular noun for a tear in one account and a plural in the other. The four words in the psalm remain identical. The negation before the third occurrence of the verb belongs to the gates of tears. -/
theorem tears (q : List String) :
    ((ElazarGatesOfTears.words.drop 36).take 4 = q ∧
      (EleazarGatesOfTears.words.drop 36).take 4 = q ∧
      (ElazarGatesOfTears.words.drop 23).take 4 ≠ (EleazarGatesOfTears.words.drop 23).take 4) ↔
    q = ["אל","דמעתי","אל","תחרש"] := by
  rw [ElazarGatesOfTears.consequence.1.2.2,EleazarGatesOfTears.consequence.1.2.2.2,
      ElazarGatesOfTears.textualCase.1.2.2.2,EleazarGatesOfTears.textualCase.1.2.2]
  exact ⟨fun h => h.1.symm,fun h => ⟨h.symm,h.symm,by decide⟩⟩

/-! Psa.19.2 Mat.1.2 Mat.1.16 | abraham isaac israel jacob | Whose name does the psalm invoke on the day of trouble?
Berakhot 64a contrasts Jacob with Abraham and Isaac in this petition. Matthew’s genealogy names two Jacobs. The first, Isaac’s son, is the patriarch indexed as Israel. The other is Joseph’s father. Filtering the four candidates by the Talmud reading returns the first Jacob alone. -/
theorem jacob (chosen : List Talmud.Person) :
    [Catalog.abraham,Catalog.isaac,Catalog.israel,Catalog.jacob].filter GodOfJacobAndTheBeam.invoked = chosen ↔ chosen = [Catalog.israel] := by
  have i : GodOfJacobAndTheBeam.invoked Catalog.israel = true := GodOfJacobAndTheBeam.textualCase.2.1
  have a : GodOfJacobAndTheBeam.invoked Catalog.abraham = false := GodOfJacobAndTheBeam.textualCase.2.2
  have h : GodOfJacobAndTheBeam.invoked Catalog.isaac = false := by decide
  have j : GodOfJacobAndTheBeam.invoked Catalog.jacob = false := by decide
  simp [a,i,h,j,eq_comm]

/-! Psa.2.11 1Sa.1.10 | hannah | Which proposed rule for approaching prayer survives both objections?
Berakhot 30b considers whether the example is exceptional, as with Anna’s grief, or whether the verse admits an alternative plain reading. In the two-flag model the final appeal to rejoicing with trembling succeeds exactly when both objections are absent. -/
theorem rejoicing (special other : Bool) :
    GravityBeforePrayerProofTexts.provesGravity special other = true ↔
    special = false ∧ other = false := by
  cases special with
  | true => rw [(GravityBeforePrayerProofTexts.textualCase other).2]
            simp
  | false => cases other
             · rw [GravityBeforePrayerProofTexts.consequence.2.2]
               decide
             · rw [GravityBeforePrayerProofTexts.consequence.2.1]
               decide

/-! Psa.3.1 Psa.3.2 | david absalom | Whose flight frames the complaint about many enemies?
The heading names David and Absalom. Berakhot 7b asks why the flight is called a psalm where one might expect a lament. The model’s code two is the expected lament. The direction of the flight and that expectation do not change the printed heading. -/
theorem flight (traveller pursuer : Talmud.Person)
    (reported : Nat)
    (heading : reported = 1) :
    (traveller ∈ [Catalog.david,Catalog.absalom] ∧ PsalmOfFlightNotLament.fledFrom traveller = some pursuer ∧
      PsalmOfFlightNotLament.expectedTitle true ≠ reported) ↔ traveller = Catalog.david ∧ pursuer = Catalog.absalom := by
  have d : PsalmOfFlightNotLament.fledFrom Catalog.david = some Catalog.absalom := PsalmOfFlightNotLament.textualCase.2
  have a : PsalmOfFlightNotLament.fledFrom Catalog.absalom = none := PsalmOfFlightNotLament.consequence.2.2.2
  rw [heading]
  constructor
  · rintro ⟨h,e,_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · rw [d] at e
      exact ⟨rfl,(Option.some.inj e).symm⟩
    · rw [a] at e
      contradiction
  · rintro ⟨rfl,rfl⟩
    exact ⟨by simp,d,PsalmOfFlightNotLament.consequence.2.2.1⟩

/-! Psa.118.165 Psa.121.6 Psa.121.7 Psa.121.8 Psa.121.9 Psa.28.11 | jerusalem | Which place does the petition for the house hold in the five citations on peace?
The discussion in Berakhot 64a quotes three adjacent verses for Jerusalem after the verse on love of the law, then ends with the blessing of peace. The petition for the house is fourth. Removing that entry leaves only four citation slots. -/
theorem peace (refs : Catalog.Entry → List (Nat × Nat))
    (order : refs Catalog.jerusalem = [(118,165),(121,7),(121,8),(121,9),(28,11)])
    (n : Nat) :
    (n = ScholarsBuildPeace.versesOfPeace 1 1 1 1 1 ∧ (refs Catalog.jerusalem)[n-2]? = some (121,9)) ↔
    n = ((refs Catalog.jerusalem).erase (121,9)).length + 1 := by
  rw [order,(ScholarsBuildPeace.consequence 1 1 1 1 1).2 rfl rfl rfl rfl rfl]
  change (n = 5 ∧ _) ↔ n = 5
  constructor
  · exact And.left
  · rintro rfl
    exact ⟨rfl,by decide⟩

/-! Psa.15.8 Deu.17.18 Deu.17.19 | tribe-levi | Can the command to keep the scroll near the king permit carrying it everywhere?
Sanhedrin 21b appeals to the psalm’s expression of constant presence. The same passage excepts a bathhouse and a privy. In a list of proposed stops, permission at every stop is equivalent to the absence of both exceptions at each one. -/
theorem scroll (route : List (Bool × Bool)) :
    (∀ stop ∈ route, ScrollPlacesAndScripts.mayCarry stop.1 stop.2 = true) ↔
    ¬ ∃ stop ∈ route, stop.1 = true ∨ stop.2 = true := by
  simp only [(ScrollPlacesAndScripts.textualCase _ _).2]
  simp

/-! Psa.5.4 Psa.5.5 |  | Does counting two guarded prayers tell us which was added?
Berakhot 6b adds evening in one teaching and morning in the other. With afternoon included, the count is two precisely when exactly one of the other two is selected. The morning quotation extends across the Douay verse division. -/
theorem morning (evening morning : Bool) :
    VigilanceInEveningAndMorning.guarded true evening morning = 2 ↔ evening ≠ morning := by
  cases evening <;> cases morning
  · decide
  · rw [VigilanceInEveningAndMorning.consequence.2]
    decide
  · rw [VigilanceInEveningAndMorning.textualCase.2]
    decide
  · decide

end Bible.PrayerInThePsalms
