import Bible.Catalog
import VerifiedTalmud.OverMeansPrecedence

namespace Bible.MessengersAtWater

open Talmud

/-! 2Sa.2.12 2Sa.2.13 2Sa.2.29 | abner arabah jordan beth-horon-passage bithron mahanaim | What part of Abner’s night journey can the readings share?
Both accounts describe the crossing of the Jordan after the march through the plain. The Douay continues through Beth-horon to camp. The Hebrew names Bithron and Manaim. The common prefix does not equate the two names after the river. -/
theorem abnerRoute (route : Talmud.Person → Bool → List Catalog.Entry)
    (west : route Catalog.abner false = [Catalog.arabah,Catalog.jordan,Catalog.«beth-horon-passage»])
    (east : route Catalog.abner true = [Catalog.arabah,Catalog.jordan,Catalog.bithron,Catalog.mahanaim]) :
    (route Catalog.abner false).take 2 = (route Catalog.abner true).take 2 ∧ (route Catalog.abner false)[2]? ≠ (route Catalog.abner true)[2]? ∧ (route Catalog.abner true).getLast? = some Catalog.mahanaim := by
  rw [west,east]
  decide

/-! 2Sa.15.22 2Sa.15.23 2Sa.15.24 2Sa.15.25 2Sa.15.26 2Sa.15.27 2Sa.15.28 2Sa.15.29 | david kidron levi zadok abiathar jerusalem | Did everyone who reached the brook continue with David?
David passes the Cedron. The Levites bring the ark with Sadoc and Abiathar. The king tells Sadoc to return it. The two priests go back to Jerusalem. Reaching the crossing and continuing the flight are different conditions. -/
theorem arkReturns (atBrook : Talmud.Person → Catalog.Entry → Prop)
    (withArk : Talmud.Person → Talmud.Person → Prop)
    (returns : Talmud.Person → Catalog.Entry → Prop)
    (continues : Talmud.Person → Prop)
    (crossing : atBrook Catalog.david Catalog.kidron ∧ continues Catalog.david)
    (bearers : withArk Catalog.levi Catalog.zadok)
    (priests : ∀ p ∈ [Catalog.zadok,Catalog.abiathar], atBrook p Catalog.kidron ∧ returns p Catalog.jerusalem)
    (back : ∀ p, returns p Catalog.jerusalem → ¬continues p) :
    withArk Catalog.levi Catalog.zadok ∧ (∃ p, atBrook p Catalog.kidron ∧ continues p) ∧ ¬∀ p, atBrook p Catalog.kidron → continues p := by
  obtain ⟨s,r⟩ := priests Catalog.zadok (by decide)
  exact ⟨bearers,⟨_,crossing⟩,fun h => back _ r (h _ s)⟩

/-! 2Sa.17.15 2Sa.17.16 2Sa.17.17 2Sa.17.18 2Sa.17.19 2Sa.17.20 2Sa.17.21 2Sa.17.22 | jonathan-h3083i ahimaaz en-rogel bahurim absalom david ahithophel jerusalem | Can the warning reach the king even though the servants search the house?
Jonathan and Achimaas wait at the fountain of Rogel. They hide in a well at Bahurim. Absalom’s servants return to Jerusalem without finding them. Both messengers come out and warn David about Achitophel’s advice. -/
theorem atTheWell (waitAt hideAt : Talmud.Person → Catalog.Entry)
    (seek : Talmud.Person → Talmud.Person → Prop)
    (found : Talmud.Person → Talmud.Person → Prop)
    (servantsReturnTo : Talmud.Person → Catalog.Entry)
    (warn : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (two : ∀ p ∈ [Catalog.«jonathan-h3083i»,Catalog.ahimaaz], waitAt p = Catalog.«en-rogel» ∧ hideAt p = Catalog.bahurim ∧ seek Catalog.absalom p ∧ ¬found Catalog.absalom p ∧ warn p Catalog.david Catalog.ahithophel)
    (home : servantsReturnTo Catalog.absalom = Catalog.jerusalem) :
    servantsReturnTo Catalog.absalom ≠ hideAt Catalog.ahimaaz ∧ waitAt Catalog.«jonathan-h3083i» = waitAt Catalog.ahimaaz ∧ ∀ p ∈ [Catalog.«jonathan-h3083i»,Catalog.ahimaaz], seek Catalog.absalom p ∧ ¬found Catalog.absalom p ∧ warn p Catalog.david Catalog.ahithophel := by
  have a := two Catalog.ahimaaz (by decide)
  have j := two Catalog.«jonathan-h3083i» (by decide)
  rw [home,a.2.1,j.1,a.1]
  exact ⟨by decide,rfl,fun p h => (two p h).2.2⟩

/-! 2Sa.17.21 2Sa.17.22 2Sa.17.23 2Sa.17.24 2Sa.17.26 | david jordan absalom mahanaim israel gilead | Whose crossing was complete by daybreak?
David’s company crosses by daybreak and he reaches the camp at Manaim. Absalom also passes the Jordan and Israel camps with him in Galaad. The later force is outside the first universal claim. Assigning its crossing a later time is consistent with the first report. -/
theorem twoCrossings (withDavid : Talmud.Person → Prop)
    (crossedByDawn : Talmud.Person → Catalog.Entry → Prop)
    (crosses : Talmud.Person → Catalog.Entry → Prop)
    (camp : Talmud.Person → Catalog.Entry)
    (leader : Talmud.Person → Talmud.Person)
    (king : withDavid Catalog.david)
    (complete : ∀ p, withDavid p → crossedByDawn p Catalog.jordan)
    (separate : ¬withDavid Catalog.absalom)
    (later : crosses Catalog.absalom Catalog.jordan)
    (sites : camp Catalog.david = Catalog.mahanaim ∧ leader Catalog.israel = Catalog.absalom ∧ camp Catalog.absalom = Catalog.gilead) :
    crossedByDawn Catalog.david Catalog.jordan ∧ crosses Catalog.absalom Catalog.jordan ∧ camp (leader Catalog.israel) ≠ camp Catalog.david ∧ ∃ early : Talmud.Person → Prop, (∀ p, withDavid p → early p) ∧ ¬early Catalog.absalom := by
  rw [sites.1,sites.2.1,sites.2.2]
  exact ⟨complete _ king,later,by decide,withDavid,fun _ h => h,separate⟩

/-! 2Sa.18.19 2Sa.18.20 2Sa.18.21 2Sa.18.22 2Sa.18.23 2Sa.18.24 2Sa.18.25 2Sa.18.26 2Sa.18.27 | cushite-runner cush joab ahimaaz | How can the second man sent be the first to arrive?
Joab sends the Cushite, then Achimaas, who overtakes him. The Talmud cites these words for precedence. Its witness for Achimaas uses the same person as the roster here. The two orders differ precisely when he arrives first under the recorded dispatch order. -/
theorem passesTheCushite (sent : Talmud.Person → Talmud.Person → Nat)
    (arrives : Talmud.Person → Nat)
    (people : Talmud.Person → Catalog.Entry)
    (identity : people Catalog.«cushite-runner» = Catalog.cush)
    (dispatch : sent Catalog.joab Catalog.«cushite-runner» < sent Catalog.joab Catalog.ahimaaz) :
    (OverMeansPrecedence.inPassage Catalog.ahimaaz = true ∧ people Catalog.«cushite-runner» = Catalog.cush ∧ sent Catalog.joab Catalog.«cushite-runner» < sent Catalog.joab Catalog.ahimaaz ∧ OverMeansPrecedence.precedence true (decide (arrives Catalog.ahimaaz < arrives Catalog.«cushite-runner»)) = true) ↔ arrives Catalog.ahimaaz < arrives Catalog.«cushite-runner» := by
  obtain ⟨words,rule⟩ := OverMeansPrecedence.textualCase true (decide (arrives Catalog.ahimaaz < arrives Catalog.«cushite-runner»))
  rw [rule.1,decide_eq_true_eq]
  exact ⟨fun h => h.2.2.2,fun h => ⟨words.2.2.1,identity,dispatch,h⟩⟩

/-! 2Sa.19.15 2Sa.19.16 2Sa.19.17 2Sa.19.18 2Sa.19.23 | judah gilgal shimei gera bahurim benjamin ziba saul jordan david | Who reaches the fords before the king?
Juda gathers at Galgal to bring the king across. Semei son of Gera comes from Bahurim with a thousand Benjamites. Siba, servant of Saul’s house, has fifteen sons and twenty servants. Count his group separately, leaving any overlap with the thousand open. -/
theorem forTheKing (meeting : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (city : Talmud.Person → Catalog.Entry)
    (escort : Talmud.Person → Talmud.Person → Nat)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (sons servants : Talmud.Person → Nat)
    (arrival : Talmud.Person → Catalog.Entry → Nat)
    (gather : meeting Catalog.judah = Catalog.gilgal)
    (man : father Catalog.shimei = Catalog.gera ∧ city Catalog.shimei = Catalog.bahurim)
    (thousand : escort Catalog.shimei Catalog.benjamin = 1000)
    (house : serves Catalog.ziba Catalog.saul ∧ sons Catalog.ziba = 15 ∧ servants Catalog.ziba = 20)
    (early : arrival Catalog.ziba Catalog.jordan < arrival Catalog.david Catalog.jordan) :
    meeting Catalog.judah ≠ city Catalog.shimei ∧ father Catalog.shimei = Catalog.gera ∧ escort Catalog.shimei Catalog.benjamin = 1000 ∧ ∃ p, serves p Catalog.saul ∧ 1 + sons p + servants p = 36 ∧ arrival p Catalog.jordan < arrival Catalog.david Catalog.jordan := by
  rw [gather,man.2]
  exact ⟨by decide,man.1,thousand,_,house.1,by omega,early⟩

/-! 2Sa.19.31 2Sa.19.32 2Sa.19.33 2Sa.19.34 2Sa.19.35 2Sa.19.36 2Sa.19.37 2Sa.19.38 2Sa.19.39 2Sa.19.40 | barzillai rogelim gileadites jordan chimham gilgal judah israel | Which companion continues beyond the Jordan?
The Galaadite Berzellai comes down from Rogelim to escort the king. After the crossing he turns back while Chamaam goes on to Galgal. The report distinguishes all of Juda from half of Israel. -/
theorem crossAndReturn (home : Talmud.Person → Catalog.Entry)
    (people : Talmud.Person → Catalog.Entry)
    (cross : Talmud.Person → Catalog.Entry → Prop)
    (next : Talmud.Person → Catalog.Entry)
    (halves : Talmud.Person → Nat)
    (host : home Catalog.barzillai = Catalog.rogelim ∧ people Catalog.barzillai = Catalog.gileadites)
    (ford : cross Catalog.barzillai Catalog.jordan ∧ cross Catalog.chimham Catalog.jordan)
    (separate : next Catalog.barzillai = home Catalog.barzillai ∧ next Catalog.chimham = Catalog.gilgal)
    (escort : halves Catalog.judah = 2 ∧ halves Catalog.israel = 1) :
    people Catalog.barzillai = Catalog.gileadites ∧ halves Catalog.judah = 2 * halves Catalog.israel ∧ ∃ p q, cross p Catalog.jordan ∧ cross q Catalog.jordan ∧ next p ≠ next q := by
  refine ⟨host.2,by omega,_,_,ford.1,ford.2,?_⟩
  rw [separate.1,separate.2,host.1]
  decide

end Bible.MessengersAtWater
