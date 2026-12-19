import Bible.Catalog

namespace Bible.RomansMission

/-! Rom.15.1 Rom.15.2 Rom.15.3 Rom.15.4 Psa.68.10 | jesus | How does a psalm about reproaches support a duty toward the weak?
Those who are stronger are asked to bear infirmities and seek their neighbour’s good. Paul applies the words about reproaches to Jesus as an example of foregoing self-pleasing and says earlier writing serves instruction and hope. The inference to a duty uses the explicit premise of taking this conduct as a pattern. -/
theorem reproaches (bears seeksOwn : Talmud.Person → Prop)
    (learn hope bearWeak : Prop)
    (pattern : bears Catalog.jesus ∧ ¬ seeksOwn Catalog.jesus)
    (useOfText : learn)
    (exampleForUs : bears Catalog.jesus → ¬ seeksOwn Catalog.jesus → bearWeak)
    (comfort : learn → hope) : bearWeak ∧ hope := by
  exact ⟨exampleForUs pattern.1 pattern.2,comfort useOfText⟩

/-! Rom.15.5 Rom.15.6 Rom.15.7 | jesus | How does receiving one another follow the pattern of being received?
Paul asks for a common mind according to Jesus and one voice in glorifying God. Jesus’ reception of the addressees supplies the model for mutual welcome. Applying it in both directions shows the obligation is reciprocal. The prayer for unity is kept distinct from a claim about current agreement. -/
theorem welcome (receivedBy : Nat → Talmud.Person → Prop)
    (welcomeDue : Nat → Nat → Prop)
    (mindIn praiseThrough : Talmud.Person → Prop)
    (aim : mindIn Catalog.jesus → praiseThrough Catalog.jesus)
    (model : ∀ x y, receivedBy x Catalog.jesus → receivedBy y Catalog.jesus → welcomeDue x y) :
    ∀ a b, receivedBy a Catalog.jesus ∧ receivedBy b Catalog.jesus → welcomeDue a b ∧ welcomeDue b a ∧ (mindIn Catalog.jesus → praiseThrough Catalog.jesus) := by
  exact fun a b h => ⟨model _ _ h.1 h.2,model _ _ h.2 h.1,aim⟩

/-! Rom.15.8 Rom.15.9 2Sa.22.50 Psa.17.50 | jesus gentile | Can confirmation of the promises coexist with praise among Gentiles?
Paul describes Jesus as serving the circumcision to confirm promises to the fathers. He then gives the Gentiles a place in glorifying God for mercy. The earlier song speaks of singing among the nations. Both aims can be affirmed together, ruling out an inference to exclusive praise. -/
theorem promises (confirms : Talmud.Person → Prop)
    (praises : Catalog.Entry → Prop)
    (first : confirms Catalog.jesus)
    (second : praises Catalog.gentile) :
    confirms Catalog.jesus ∧ ¬ (confirms Catalog.jesus → ¬ praises Catalog.gentile) := by
  exact ⟨first,fun h => h first second⟩

/-! Rom.15.9 Rom.15.10 Rom.15.11 Rom.15.12 Rom.15.13 Deu.32.43 Psa.116.1 Isa.11.10 | gentile isaiah jesse | How does the last of the four Gentile sayings lead into the prayer for hope?
Singing among Gentiles, rejoicing with the people and a call to universal praise precede the saying attributed to Isaiah about the root of Jesse. Romans uses the language of hope in the last saying and the following prayer. The four sayings form one sequence even though they use different verbs. -/
theorem series (song joy praise : Catalog.Entry → Nat)
    (root : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (prayer : Nat)
    (places : song Catalog.gentile = 9 ∧ joy Catalog.gentile = 10 ∧ praise Catalog.gentile = 11)
    (last : root Catalog.isaiah Catalog.jesse Catalog.gentile = 12)
    (next : prayer = 13) :
    song Catalog.gentile < joy Catalog.gentile ∧ joy Catalog.gentile < praise Catalog.gentile ∧ praise Catalog.gentile < root Catalog.isaiah Catalog.jesse Catalog.gentile ∧ root Catalog.isaiah Catalog.jesse Catalog.gentile + 1 = prayer := by
  omega

/-! Rom.15.14 Rom.15.15 Rom.15.16 | jesus gentile | Does a bold reminder imply that the readers cannot admonish one another?
Paul expresses confidence in their knowledge and ability to admonish. He explains his own reminder by the grace given him for ministry among Gentiles in the service of Jesus. His readers’ ability and the occasion for his writing thus appear together. -/
theorem reminder (capable reminded : Prop)
    (ministry : Talmud.Person → Catalog.Entry → Prop)
    (confidence : capable)
    (commission : ministry Catalog.jesus Catalog.gentile)
    (reason : ministry Catalog.jesus Catalog.gentile → reminded) :
    reminded ∧ ¬ (reminded → ¬ capable) := by
  grind

/-! Rom.15.16 Rom.15.17 Rom.15.18 Rom.15.19 | jerusalem illyricum jesus gentile | What limit does Paul set on the work he will claim?
Paul attributes the obedience of Gentiles by word and deed to what Jesus worked through him. He names Jerusalem and Illyricum as the limits of the ministry he describes. Taking his restriction on speech seriously, a claimed work even at the far limit must meet the same condition. -/
theorem reach (claimed : Catalog.Entry → Prop)
    (throughFor : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (span : claimed Catalog.jerusalem ∧ claimed Catalog.illyricum)
    (limit : ∀ place, claimed place → throughFor Catalog.jesus Catalog.gentile place) :
    throughFor Catalog.jesus Catalog.gentile Catalog.illyricum ∧ throughFor Catalog.jesus Catalog.gentile Catalog.jerusalem ∧ Catalog.illyricum ≠ Catalog.jerusalem := by
  exact ⟨limit _ span.2,limit _ span.1,by decide⟩

/-! Rom.15.19 Rom.15.20 Rom.15.21 Rom.15.22 Isa.52.15 | jesus | What constraint on the field of work helps explain the delay?
Paul’s stated aim is to proclaim Jesus where he has not been named, avoiding another’s foundation. The citation concerns people without a prior report. Under this policy a new field he selects cannot simultaneously be a place already reached in the stipulated sense. He gives the work as a reason for his delay. -/
theorem foundation (selected : Nat → Prop)
    (alreadyNamed : Talmud.Person → Nat → Prop)
    (policy : ∀ p, selected p → ¬ alreadyNamed Catalog.jesus p) :
    ¬ ∃ p, selected p ∧ alreadyNamed Catalog.jesus p := by
  rintro ⟨p,h,prior⟩
  exact policy p h prior

/-! Rom.15.22 Rom.15.23 Rom.15.24 Rom.15.25 Rom.15.28 Rom.15.29 | jerusalem rome spain jesus | What order does the plan for Spain put on the intended visits?
Paul has wanted to see the readers for years. He speaks first of serving at Jerusalem and handing over the fruit, then of passing through Rome on the way to Spain with the blessing of Jesus. The inequalities order parts of the plan. They establish no arrival date or completed crossing. -/
theorem spain (planned : Catalog.Entry → Nat)
    (blessingOf : Talmud.Person → Prop)
    (first : planned Catalog.jerusalem < planned Catalog.rome)
    (onward : planned Catalog.rome < planned Catalog.spain)
    (confidence : blessingOf Catalog.jesus) :
    planned Catalog.jerusalem < planned Catalog.spain ∧ planned Catalog.rome ≠ planned Catalog.spain ∧ blessingOf Catalog.jesus := by
  exact ⟨Nat.lt_trans first onward,Nat.ne_of_lt onward,confidence⟩

/-! Rom.15.25 Rom.15.26 Rom.15.27 Rom.15.28 | macedonia jerusalem achaia gentile | Can the gift for Jerusalem be both voluntary and a debt?
Macedonia and Achaia are pleased to contribute for the poor at Jerusalem. Paul also grounds an obligation of material service in Gentile participation in spiritual things. Applied to the donors in this account, willingness and obligation can coincide. -/
theorem contribution (gives : Catalog.Entry → Catalog.Entry → Prop)
    (shares owes : Catalog.Entry → Prop)
    (offer : gives Catalog.macedonia Catalog.jerusalem ∧ gives Catalog.achaia Catalog.jerusalem)
    (participation : shares Catalog.gentile)
    (principle : ∀ p, shares p → owes p)
    (donors : owes Catalog.gentile → owes Catalog.macedonia ∧ owes Catalog.achaia) :
    ∃ region, gives region Catalog.jerusalem ∧ owes region ∧ (gives Catalog.achaia Catalog.jerusalem ∧ owes Catalog.achaia) := by
  have pair := donors (principle _ participation)
  exact ⟨_,offer.1,pair.1,offer.2,pair.2⟩

/-! Rom.15.30 Rom.15.31 Rom.15.32 Rom.15.33 | jesus judea jerusalem | What has to be distinguished in the request for prayer?
Paul appeals through Jesus for prayer about deliverance from opponents in Judea and acceptance of his service at Jerusalem. He also hopes for a joyful visit by God’s will and closes with peace. The two local requests are both part of the appeal, even though their outcomes remain open. -/
theorem requests (through : Talmud.Person → Prop)
    (deliverance acceptance : Catalog.Entry → Prop)
    (joy peace : Prop)
    (appeal : through Catalog.jesus)
    (requests : through Catalog.jesus → deliverance Catalog.judea ∧ acceptance Catalog.jerusalem)
    (closing : joy ∧ peace) :
    acceptance Catalog.jerusalem ∧ deliverance Catalog.judea ∧ joy ∧ peace := by
  exact ⟨(requests appeal).2,(requests appeal).1,closing⟩

end Bible.RomansMission
