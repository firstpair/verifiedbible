import Bible.Catalog

namespace Bible.ActsLetter

/-! Act.15.1 Act.15.2 Act.15.3 Act.15.4 Act.15.5 | judea moses pharisee | Does the teaching reported from Judea assert sufficiency or necessity?
Men from Judea make circumcision according to Moses a necessary condition of salvation. At Jerusalem some believing Pharisees also demand keeping the law. Modelling the first claim as “saved implies circumcised” gives its contrapositive. A case with circumcision but without salvation satisfies this implication too. -/
theorem necessary (fromRegion urgedBy : Catalog.Entry → Prop)
    (customOf : Talmud.Person → Prop)
    (saved circumcised : Prop)
    (origin : fromRegion Catalog.judea ∧ customOf Catalog.moses)
    (further : urgedBy Catalog.pharisee)
    (claim : saved → circumcised) :
    fromRegion Catalog.judea ∧ customOf Catalog.moses ∧ urgedBy Catalog.pharisee ∧ (¬ circumcised → ¬ saved) ∧ ∃ s c : Prop, (s → c) ∧ ¬ (c → s) := by
  exact ⟨origin.1,origin.2,further,fun h a => h (claim a),False,True,fun _ => trivial,fun h => h trivial⟩

/-! Act.15.2 Act.15.3 Act.15.4 Act.15.5 Act.15.6 | paul jerusalem barnabas phoenicia gentile samaria | How do Paul and Barnabas report conversions while a question remains open?
The two go up to Jerusalem to seek a decision from the apostles and elders. Through Phenice and Samaria the conversion of the Gentiles causes joy. Reception at Jerusalem and a report of the work precede the assembly about circumcision. The occurrence of conversions is compatible with continuing debate about the requirement. -/
theorem consultation (sentTo : Talmud.Person → Catalog.Entry)
    (joyAbout : Catalog.Entry → Catalog.Entry → Prop)
    (debate : Prop)
    (trip : sentTo Catalog.paul = Catalog.jerusalem ∧ sentTo Catalog.barnabas = Catalog.jerusalem)
    (news : joyAbout Catalog.phoenicia Catalog.gentile ∧ joyAbout Catalog.samaria Catalog.gentile)
    (meeting : debate) :
    sentTo Catalog.paul = sentTo Catalog.barnabas ∧ debate ∧ ∃ g, joyAbout Catalog.phoenicia g ∧ joyAbout Catalog.samaria g := by
  exact ⟨trip.1.trans trip.2.symm,meeting,Catalog.gentile,news⟩

/-! Act.15.7 Act.15.8 Act.15.9 Act.15.10 Act.15.11 | gentile peter jesus | What common ground does Peter claim for both groups?
Peter recalls Gentiles hearing through him, receiving the Spirit and having hearts purified by faith. He asks why they should bear a yoke that neither the speakers nor their fathers could bear. His conclusion puts both groups under the same grace of Jesus Christ. A rule for everyone receiving that grace then applies in both cases. -/
theorem yoke (heardThrough : Catalog.Entry → Talmud.Person → Prop)
    (graceFor : Talmud.Person → Catalog.Entry → Prop)
    (ours : Catalog.Entry)
    (saved : Catalog.Entry → Prop)
    (hearing : heardThrough Catalog.gentile Catalog.peter)
    (same : graceFor Catalog.jesus ours ∧ graceFor Catalog.jesus Catalog.gentile)
    (means : ∀ g, graceFor Catalog.jesus g → saved g) :
    heardThrough Catalog.gentile Catalog.peter ∧ saved ours ∧ saved Catalog.gentile := by
  exact ⟨hearing,means _ same.1,means _ same.2⟩

/-! Act.15.12 Act.15.13 Act.15.14 Act.15.15 Act.15.16 Act.15.17 Act.15.18 Amo.9.11 Amo.9.12 | barnabas gentile paul james-g2385i peter david | How does James relate the report of Simon to the prophets?
Barnabas and Paul recount signs among the Gentiles. James recalls Simon’s account of a people taken from the Gentiles and quotes the rebuilding of David’s fallen tabernacle and the seeking of the nations. The group named in the missionary report and Simon’s account is also included in James’s application of the quotation. -/
theorem testimony (signs reports includes : Talmud.Person → Catalog.Entry → Prop)
    (recalls restoration : Talmud.Person → Talmud.Person → Prop)
    (mission : signs Catalog.barnabas Catalog.gentile ∧ signs Catalog.paul Catalog.gentile)
    (simon : recalls Catalog.«james-g2385i» Catalog.peter ∧ reports Catalog.peter Catalog.gentile)
    (prophecy : restoration Catalog.«james-g2385i» Catalog.david ∧ includes Catalog.«james-g2385i» Catalog.gentile) :
    recalls Catalog.«james-g2385i» Catalog.peter ∧ restoration Catalog.«james-g2385i» Catalog.david ∧ ∃ g, signs Catalog.barnabas g ∧ signs Catalog.paul g ∧ reports Catalog.peter g ∧ includes Catalog.«james-g2385i» g := by
  exact ⟨simon.1,prophecy.1,Catalog.gentile,mission.1,mission.2,simon.2,prophecy.2⟩

inductive Abstention where
    | idols | fornication | strangled | blood
    deriving DecidableEq

open Abstention

def proposal := [idols,fornication,strangled,blood]

def letter := [idols,blood,strangled,fornication]

def recalled := [idols,blood,strangled,fornication]

/-! Act.15.19 Act.15.20 Act.15.21 Act.15.28 Act.15.29 Act.21.25 | gentile moses | Are the four topics of the instructions the same in all three lists?
James proposes a letter for converts from the Gentiles and mentions the sabbath reading of Moses. Treating “pollutions of idols” and “things sacrificed to idols” as the shared topic of idols yields the same four topics in the proposal, the letter and the later account. Blood and fornication exchange positions. The later account follows the letter’s order. -/
theorem four (addressed : Catalog.Entry → Prop)
    (readWeekly : Talmud.Person → Prop)
    (scope : addressed Catalog.gentile ∧ readWeekly Catalog.moses) :
    addressed Catalog.gentile ∧ readWeekly Catalog.moses ∧ proposal.Nodup ∧ proposal.length = 4 ∧ proposal ≠ letter ∧ letter = recalled ∧ ∀ x, x ∈ proposal ↔ x ∈ letter := by
  refine ⟨scope.1,scope.2,by decide,rfl,by decide,rfl,?_⟩
  intro x
  cases x <;> decide

/-! Act.15.22 Act.15.23 Act.15.24 Act.15.25 Act.15.26 Act.15.27 | gentile antioch syria cilicia barnabas jesus paul judas-g2455m silas | Why are two men sent with the written decision?
The greeting addresses Gentile brethren in Antioch, Syria and Cilicia. The authors deny having authorized earlier troubling words. Judas called Barsabas and Silas are chosen to give the same message orally. They accompany Barnabas and Paul, commended for risking their lives for the name of Jesus. The oral and written contents can therefore be tested for agreement. -/
theorem authorization (addressed : Catalog.Entry → Catalog.Entry → Prop)
    (riskedFor : Talmud.Person → Talmud.Person → Prop)
    (says : Talmud.Person → String)
    (written : String)
    (places : addressed Catalog.gentile Catalog.antioch ∧ addressed Catalog.gentile Catalog.syria ∧ addressed Catalog.gentile Catalog.cilicia)
    (service : riskedFor Catalog.barnabas Catalog.jesus ∧ riskedFor Catalog.paul Catalog.jesus)
    (confirmation : says Catalog.«judas-g2455m» = written ∧ says Catalog.silas = written) :
    addressed Catalog.gentile Catalog.antioch ∧ addressed Catalog.gentile Catalog.syria ∧ addressed Catalog.gentile Catalog.cilicia ∧ riskedFor Catalog.barnabas Catalog.jesus ∧ riskedFor Catalog.paul Catalog.jesus ∧ says Catalog.«judas-g2455m» = says Catalog.silas := by
  grind

/-! Act.15.28 Act.15.29 Act.15.30 Act.15.31 Act.15.32 | antioch judas-g2455m silas | What happens between the arrival of the letter and the prophets’ encouragement?
The messengers assemble the believers in Antioch and deliver the letter. Reading its restricted list brings joy. Judas and Silas then encourage and confirm the brethren at length. The first response precedes this extended oral encouragement. -/
theorem console (delivered readAt joyAt : Catalog.Entry → Nat)
    (encouragement : Talmud.Person → Nat)
    (delivery : delivered Catalog.antioch < readAt Catalog.antioch)
    (response : readAt Catalog.antioch ≤ joyAt Catalog.antioch)
    (prophets : joyAt Catalog.antioch < encouragement Catalog.«judas-g2455m» ∧ joyAt Catalog.antioch < encouragement Catalog.silas) :
    delivered Catalog.antioch < encouragement Catalog.«judas-g2455m» ∧ delivered Catalog.antioch < encouragement Catalog.silas := by
  omega

/-! Act.15.32 Act.15.33 Act.15.34 Act.15.35 | judas-g2455m silas antioch jerusalem paul barnabas | Does being dismissed in peace require both prophets to leave together?
After the general dismissal the English reading says that Silas stays and Judas alone departs to Jerusalem. Paul and Barnabas continue teaching in Antioch. The case of Silas distinguishes permission to go from actual departure. This conclusion depends on the wording at verse 34. -/
theorem dismissal (dismissed : Talmud.Person → Prop)
    (stays goes : Talmud.Person → Catalog.Entry → Prop)
    (leave : dismissed Catalog.«judas-g2455m» ∧ dismissed Catalog.silas)
    (choice : stays Catalog.silas Catalog.antioch ∧ goes Catalog.«judas-g2455m» Catalog.jerusalem ∧ ¬ goes Catalog.silas Catalog.jerusalem)
    (work : stays Catalog.paul Catalog.antioch ∧ stays Catalog.barnabas Catalog.antioch) :
    stays Catalog.silas Catalog.antioch ∧ goes Catalog.«judas-g2455m» Catalog.jerusalem ∧ stays Catalog.paul Catalog.antioch ∧ stays Catalog.barnabas Catalog.antioch ∧ ¬ ∀ p, dismissed p → goes p Catalog.jerusalem := by
  grind

/-! Act.15.36 Act.15.37 Act.15.38 Act.15.39 Act.13.13 | mark pamphylia paul barnabas | Which earlier departure becomes a reason against taking Mark?
Paul proposes revisiting the brethren. Barnabas wishes to take John Mark. Paul objects on the ground that Mark had withdrawn in Pamphylia. Barnabas then takes Mark to Cyprus. The record of withdrawal is compatible with renewed service and inconsistent with a universal veto on taking him again. -/
theorem disagreement (departed : Talmud.Person → Catalog.Entry → Prop)
    (opposes takes : Talmud.Person → Talmud.Person → Prop)
    (before : departed Catalog.mark Catalog.pamphylia)
    (dispute : opposes Catalog.paul Catalog.mark)
    (afterward : takes Catalog.barnabas Catalog.mark) :
    opposes Catalog.paul Catalog.mark ∧ ¬ ∀ p q, departed q Catalog.pamphylia → ¬ takes p q := by
  grind

/-! Act.15.39 Act.15.40 Act.15.41 | barnabas cyprus paul syria cilicia mark silas | Which of the two routes is explicitly a sailing?
Barnabas takes Mark and sails to Cyprus. Paul chooses Silas and goes through Syria and Cilicia confirming churches. The two pairs share no member. Only the first route is described with a verb of sailing here. -/
theorem twoParties (sails passes : Talmud.Person → Catalog.Entry → Prop)
    (sea : sails Catalog.barnabas Catalog.cyprus)
    (regions : passes Catalog.paul Catalog.syria ∧ passes Catalog.paul Catalog.cilicia) :
    sails Catalog.barnabas Catalog.cyprus ∧ passes Catalog.paul Catalog.syria ∧ passes Catalog.paul Catalog.cilicia ∧ ([Catalog.barnabas,Catalog.mark] ++ [Catalog.paul,Catalog.silas]).Nodup := by
  exact ⟨sea,regions.1,regions.2,by decide⟩

end Bible.ActsLetter
