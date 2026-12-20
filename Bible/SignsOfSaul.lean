import Bible.Catalog
import Bible.OneSamuelSaul
import Bible.OneSamuelDavid
import Bible.OneSamuelFugitive
import VerifiedTalmud.AshiAndTheTwoCountingTexts
import VerifiedTalmud.MerabGivenToAdriel

namespace Bible.SignsOfSaul

open Talmud

/-! 1Sa.9.27 1Sa.10.1 1Sa.10.2 1Sa.10.9 1Sa.10.10 | rachel zelzah samuel saul | Which event precedes the signs on Saul’s journey?
Samuel first dismisses the servant and anoints Saul. The encounter specified near Rachel’s tomb and the later signs follow their parting. Events on one day can still be ordered. -/
theorem anointing (anoints : Talmud.Person → Talmud.Person → Nat)
    (leaves : Talmud.Person → Nat)
    (meets : Talmud.Person → Catalog.Entry → Nat)
    (grave : Talmud.Person → Catalog.Entry)
    (place : grave Catalog.rachel = Catalog.zelzah)
    (before : anoints Catalog.samuel Catalog.saul < leaves Catalog.saul)
    (after : leaves Catalog.saul < meets Catalog.saul (grave Catalog.rachel)) :
    anoints Catalog.samuel Catalog.saul < meets Catalog.saul Catalog.zelzah := by
  rw [place] at after
  omega

/-! 1Sa.14.6 1Sa.14.7 1Sa.14.8 1Sa.14.9 1Sa.14.10 1Sa.14.11 1Sa.14.12 | jonathan philistia | Which of Jonathan’s two signals is reported by the Philistines?
The sign distinguishes waiting from going up. The words of the garrison select the second branch. Jonathan tells his companion to follow. -/
theorem comeUp (call : Catalog.Entry → Bool)
    (climb : Talmud.Person → Bool)
    (rule : climb Catalog.jonathan = call Catalog.philistia)
    (answer : call Catalog.philistia = true) :
    (if climb Catalog.jonathan then "go up" else "stand still") = "go up" := by
  exact (OneSamuelSaul.sign _).mpr (rule.trans answer)

/-! 1Sa.14.52 | saul philistia | Whom does Saul recruit during the Philistine war?
The rule covers every man Saul sees to be both valiant and fit for war. If a man is passed over, at least one of the two tests failed or Saul did not see him. -/
theorem recruits (sees recruits : Talmud.Person → Talmud.Person → Prop)
    (valiant : Talmud.Person → Prop)
    (fit : Talmud.Person → Catalog.Entry → Prop)
    (rule : ∀ p, sees Catalog.saul p → valiant p → fit p Catalog.philistia → recruits Catalog.saul p) :
    ∀ p, ¬recruits Catalog.saul p → ¬sees Catalog.saul p ∨ ¬valiant p ∨ ¬fit p Catalog.philistia := by
  grind

/-! 1Sa.11.8 1Sa.15.4 1Sa.15.5 | saul telaim israel judah amalek | What remains of the counting argument if Bezec names a place?
Ashi’s objection leaves a second text. With the place reading admitted, evidence in both cases holds exactly when the lambs argument holds. The Douay says “as lambs” where the indexed place reading gives Telaim. Counted separately, the two contingents before the ambush total 210,000. -/
theorem counting (lambs : Bool)
    (post : Talmud.Person → Catalog.Entry)
    (site : post Catalog.saul = Catalog.telaim)
    (men : Catalog.Entry → Talmud.Person → Nat)
    (army : men Catalog.telaim Catalog.israel = 200000)
    (other : men Catalog.telaim Catalog.judah = 10000)
    (ambush : Talmud.Person → Catalog.Entry → Prop)
    (battle : ambush Catalog.saul Catalog.amalek) :
    (AshiAndTheTwoCountingTexts.inPassage Catalog.saul = true ∧ AshiAndTheTwoCountingTexts.evidence true lambs = true ∧ AshiAndTheTwoCountingTexts.evidence false lambs = true ∧ ambush Catalog.saul Catalog.amalek ∧ men (post Catalog.saul) Catalog.israel + men (post Catalog.saul) Catalog.judah = 210000) ↔ lambs = true := by
  obtain ⟨facts,test⟩ := AshiAndTheTwoCountingTexts.consequence lambs
  rw [site,army,other]
  constructor
  · exact fun h => test.mp ⟨h.2.2.1,h.2.1⟩
  · exact fun h => ⟨facts.2.2.1,(test.mpr h).2,(test.mpr h).1,battle,rfl⟩

/-! 1Sa.17.4 1Sa.17.8 1Sa.17.9 1Sa.17.10 1Sa.17.11 1Sa.17.48 1Sa.17.49 1Sa.17.50 1Sa.17.51 | saul philistia israel david goliath | Which service would the champion’s terms require after the encounter?
The terms reported to Saul make each side’s service conditional on the outcome. Apply the branch in which David overcomes Goliath. This proves the obligation under the challenge, without inferring actual service. -/
theorem conditions (hears : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (wins : Talmud.Person → Talmud.Person → Bool)
    (challenge : hears Catalog.saul Catalog.philistia Catalog.israel)
    (result : wins Catalog.david Catalog.goliath = true) :
    hears Catalog.saul Catalog.philistia Catalog.israel ∧ (if wins Catalog.david Catalog.goliath then "Philistines serve" else "Israel serves") = "Philistines serve" := by
  exact ⟨challenge,(OneSamuelDavid.terms _).mpr result⟩

/-! 1Sa.18.17 1Sa.18.18 1Sa.18.19 1Sa.18.20 1Sa.18.21 1Sa.18.25 1Sa.18.26 1Sa.18.27 | saul david michal merab adriel | Does the marriage assigned to Merob agree with the Talmud’s reading?
The imported account names Saul, David, Merob, Hadriel and Michol. Its marriage relation sends Merob to Hadriel. Substituting a candidate for the husband succeeds precisely for Hadriel. -/
theorem merab (p : Talmud.Person) :
    (MerabGivenToAdriel.inPassage Catalog.saul = true ∧ MerabGivenToAdriel.inPassage Catalog.david = true ∧ MerabGivenToAdriel.inPassage Catalog.michal = true ∧ MerabGivenToAdriel.givenTo Catalog.merab = some p) ↔ p = Catalog.adriel := by
  obtain ⟨facts,given⟩ := MerabGivenToAdriel.textualCase
  have marriage : MerabGivenToAdriel.givenTo Catalog.merab = some Catalog.adriel := given
  rw [marriage]
  constructor
  · exact fun h => (Option.some.inj h.2.2.2).symm
  · rintro rfl
    exact ⟨facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1,rfl⟩

/-! 1Sa.20.5 1Sa.20.6 1Sa.20.7 1Sa.20.8 1Sa.20.18 1Sa.20.19 1Sa.20.20 1Sa.20.21 1Sa.20.22 1Sa.20.23 1Sa.20.27 1Sa.20.28 1Sa.20.29 1Sa.20.30 1Sa.20.31 1Sa.20.32 1Sa.20.33 1Sa.20.34 1Sa.20.35 1Sa.20.36 1Sa.20.37 1Sa.20.38 1Sa.20.39 1Sa.20.40 | jonathan david bethlehem saul ezel-stone | Are the two signals given to David consistent?
Jonathan offers Bethlehem as the explanation of David’s absence. Saul’s anger rules out the peaceful outcome in the first test. The shot beyond the boy calls for departure in the second test beside the stone Ezel. -/
theorem byEzel (reason : Talmud.Person → Talmud.Person → Catalog.Entry)
    (angry : Talmud.Person → Bool)
    (beyond : Talmud.Person → Catalog.Entry → Bool)
    (message : reason Catalog.jonathan Catalog.david = Catalog.bethlehem)
    (feast : angry Catalog.saul = true)
    (shot : beyond Catalog.jonathan Catalog.«ezel-stone» = true) :
    reason Catalog.jonathan Catalog.david = Catalog.bethlehem ∧ (if angry Catalog.saul then "evil determined" else "peace") ≠ "peace" ∧ (if beyond Catalog.jonathan Catalog.«ezel-stone» then "go" else "come") = "go" := by
  refine ⟨message,?_,(OneSamuelFugitive.arrows _).mpr shot⟩
  intro peaceful
  have h := (OneSamuelFugitive.test _).mp peaceful
  rw [feast] at h
  contradiction

end Bible.SignsOfSaul
