import Bible.Catalog

namespace Bible.NationsAndSanctuary

/-! 1Ma.2.12 1Ma.2.68 1Ma.3.45 1Ma.3.48 1Ma.4.45 1Ma.4.58 1Ma.4.60 | gentile jerusalem | Does the removal of reproach erase the earlier breach?
The lament over the sanctuary and the later dismantling of the altar describe past desecration. At the dedication the people rejoice. The wall round Sion is directed at a possible return. Present safety cannot establish that no breach ever occurred. -/
theorem altar (treads : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (before now : Nat)
    (breach : treads Catalog.gentile Catalog.jerusalem before)
    (secure : ¬ treads Catalog.gentile Catalog.jerusalem now) :
    before ≠ now ∧ ¬ (¬ treads Catalog.gentile Catalog.jerusalem now → ∀ t, ¬ treads Catalog.gentile Catalog.jerusalem t) := by
  refine ⟨?_,fun never => never secure before breach⟩
  intro eq
  subst before
  exact secure breach

/-! 1Ma.3.10 1Ma.4.7 1Ma.4.14 | apollonius-sword gentile | Can the strength of a camp settle the outcome of the battle?
Apollonius gathers forces in chapter three. The later account calls a camp strong and records a rout. The common group designation does not identify the two forces. The latter account alone refutes an inference from equipment to victory. -/
theorem camp (raised : Talmud.Person → Catalog.Entry → Nat → Prop)
    (strong routed : Catalog.Entry → Nat → Prop)
    (force camp : Nat)
    (levy : raised Catalog.«apollonius-sword» Catalog.gentile force)
    (arms : strong Catalog.gentile camp)
    (flight : routed Catalog.gentile camp) :
    (∃ n, raised Catalog.«apollonius-sword» Catalog.gentile n) ∧ ¬ (∀ n, strong Catalog.gentile n → ¬ routed Catalog.gentile n) := by
  exact ⟨⟨force,levy⟩,fun rule => rule _ arms flight⟩

/-! 1Ma.5.9 1Ma.5.57 1Ma.6.18 | gentile israel gilead | Who takes the initiative in the two descriptions of fighting?
In Galaad an assembly against the Israelites precedes flight to Datheman. A later proposal seeks fame by attacking the surrounding nations. At the castle men seek to strengthen those nations. Treat an attack and a proposal as different kinds of evidence. -/
theorem initiative (attack : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (propose : Talmud.Person → Catalog.Entry → Prop)
    (reinforce : Catalog.Entry → Prop)
    (muster : attack Catalog.gentile Catalog.israel Catalog.gilead)
    (plan : propose Catalog.israel Catalog.gentile)
    (aid : reinforce Catalog.gentile) :
    ∃ group, attack group Catalog.israel Catalog.gilead ∧ propose Catalog.israel group ∧ reinforce group := by
  exact ⟨Catalog.gentile,muster,plan,aid⟩

/-! 1Ma.7.23 1Ma.13.41 | gentile machabeus alcimus | Does the end of the yoke make the nations the greatest source of harm in every earlier report?
Judas judges the harm from Alcimus and his party greater. The later notice dates release from the yoke to year 170. That date leaves the earlier strict comparison intact. -/
theorem comparison (observes : Talmud.Person → Talmud.Person → Nat)
    (harm : Catalog.Entry → Nat)
    (ends : Catalog.Entry → Nat)
    (more : harm Catalog.gentile < observes Catalog.machabeus Catalog.alcimus)
    (date : ends Catalog.gentile = 170) :
    ends Catalog.gentile = 170 ∧ ¬ ∀ p, observes Catalog.machabeus p ≤ harm Catalog.gentile := by
  exact ⟨date,fun all => Nat.not_le_of_lt more (all _)⟩

/-! 2Ma.1.26 2Ma.1.27 2Ma.1.28 | israel gentile | Would gathering those scattered finish the prayer for the return of the people?
The prayer asks separately for gathering, release of those held by the nations and recognition of Israel’s God. If gathering has been granted, completing this part of the petition still requires both release and recognition. -/
theorem gathering (gathered : Talmud.Person → Prop)
    (free : Talmud.Person → Catalog.Entry → Prop)
    (knows : Catalog.Entry → Talmud.Person → Prop)
    (returning : gathered Catalog.israel) :
    (gathered Catalog.israel ∧ free Catalog.israel Catalog.gentile ∧ knows Catalog.gentile Catalog.israel) ↔
    free Catalog.israel Catalog.gentile ∧ knows Catalog.gentile Catalog.israel := by
  simp [returning]

/-! 2Ma.6.4 2Ma.6.8 2Ma.6.9 | ptolemeans judah gentile | What follows for someone covered by the decree but free of its sentence?
Temple abuses are followed by a decree proposed by the Ptolemeans. Refusal to follow the ways imposed on the Jews brings a sentence. Someone covered by that decree who escapes the sentence must, under that rule, have submitted. This is a conditional consequence of the rule. -/
theorem decree (proposed : Catalog.Entry → Prop)
    (subject : Talmud.Person → Nat → Prop)
    (conforms : Nat → Catalog.Entry → Prop)
    (sentenced : Nat → Prop)
    (proposal : proposed Catalog.ptolemeans)
    (rule : proposed Catalog.ptolemeans → ∀ p, subject Catalog.judah p → ¬ conforms p Catalog.gentile → sentenced p) :
    ∀ p, subject Catalog.judah p → ¬ sentenced p → conforms p Catalog.gentile := by
  intro p applies safe
  apply Classical.byContradiction
  exact fun refuses => safe (rule proposal p applies refuses)

/-! 2Ma.11.2 2Ma.11.3 2Ma.11.11 2Ma.11.12 | lysias-regent gentile | Can the loss of horsemen simply be subtracted from the stated force of eighty thousand?
The force is given as eighty thousand men and the horsemen. The reported losses distinguish footmen from horsemen. On a reading that adds the cavalry to the stated number, the remaining head count depends on the original cavalry strength. The intention of settling the nations in the city is a plan. -/
theorem horses (plans : Talmud.Person → Catalog.Entry → Prop)
    (intention : plans Catalog.«lysias-regent» Catalog.gentile)
    (foot cavalry : Nat)
    (size : foot = 80000)
    (enough : 1600 ≤ cavalry) :
    plans Catalog.«lysias-regent» Catalog.gentile ∧ foot + cavalry - (11000 + 1600) = 69000 + (cavalry - 1600) ∧
    (foot + cavalry - (11000 + 1600) = 69000 ↔ cavalry = 1600) := by
  exact ⟨intention,by omega,by omega⟩

/-! 2Ma.14.12 2Ma.14.13 2Ma.14.14 2Ma.15.10 | gentile machabeus judea nicanor-ma | Does seeking Nicanor’s help prove that an oath was kept?
Those who had fled from Judas in Judea come to Nicanor. Judas later speaks of broken oaths by the nations. The report about the group leaves open which particular individuals had sworn. A report of flight alone contains no universal guarantee. -/
theorem oaths (fled : Catalog.Entry → Talmud.Person → Catalog.Entry → Prop)
    (joins : Catalog.Entry → Talmud.Person → Prop)
    (kept : Catalog.Entry → Prop)
    (flight : fled Catalog.gentile Catalog.machabeus Catalog.judea)
    (appeal : joins Catalog.gentile Catalog.«nicanor-ma»)
    (breach : ¬ kept Catalog.gentile) :
    ¬ (∀ group, fled group Catalog.machabeus Catalog.judea → joins group Catalog.«nicanor-ma» → kept group) := by
  exact fun rule => breach (rule _ flight appeal)

end Bible.NationsAndSanctuary
