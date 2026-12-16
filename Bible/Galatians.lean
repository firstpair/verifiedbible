namespace Bible.Galatians

/-! Gal.1.8 Gal.1.9 | paul | Does a messenger’s rank exempt him from the repeated warning?
Paul includes himself and even an angel in the warning. Apply the rule for any preacher to both named cases, conditional on a different message. -/
theorem messenger {α : Type} (us angel : α) (other warned : α → Prop)
    (rule : ∀ p, other p → warned p) :
    (other us → warned us) ∧ (other angel → warned angel) := by
  exact ⟨rule us,rule angel⟩

/-! Gal.1.10 | paul jesus | What allegiance does Paul exclude in claiming to serve Christ?
Take pleasing people in the rival sense posed by the question. The conditional excludes that motive given his claim of service. -/
theorem service (please serve : Prop) (test : please → ¬ serve) (s : serve) :
    ¬ please := by exact fun p => test p s

/-! Gal.2.2 Gal.2.3 Gal.2.4 Gal.2.5 | paul jesus | Did consultation imply surrender to the demand?
Paul reports a private consultation to guard his work and a refusal to yield to those seeking servitude. The two reports together refute an inference from consultation to submission. -/
theorem conference (consult yieldDemand : Prop) (report : consult) (refusal : ¬ yieldDemand) :
    ¬ (consult → yieldDemand) := by exact fun h => refusal (h report)

/-! Gal.2.11 Gal.2.12 Gal.2.13 Gal.2.14 | paul barnabas | Why does Paul challenge Cephas before the group?
The withdrawal spreads even to Barnabas. Under Paul’s consistency test, living after the Gentile manner conflicts with compelling Gentiles to adopt Jewish practice. Distinguish the reported spread from the normative verdict. -/
theorem antioch (withdraw follows lives compels : Prop)
    (spread : withdraw → follows) (standard : lives → ¬ compels)
    (w : withdraw) (l : lives) : follows ∧ ¬ compels := by exact ⟨spread w,standard l⟩

/-! Gal.2.16 Gal.2.21 | paul jesus | What follows if law alone could justify?
Paul’s closing conditional would render Christ’s death vain. Rejecting that consequence rules out this route to justification, leaving faith under his stated alternatives. -/
theorem justification (law faith vain : Prop) (routes : law ∨ faith)
    (cost : law → vain) (meaning : ¬ vain) : faith := by
  exact routes.elim (fun l => False.elim (meaning (cost l))) id

/-! Gal.2.18 | paul | What would rebuilding establish against the builder?
If restoring what he dismantled makes him a transgressor, he cannot both restore it and deny the charge under that rule. -/
theorem rebuild (restore guilty : Prop) (rule : restore → guilty) :
    ¬ (restore ∧ ¬ guilty) := by exact fun h => h.2 (rule h.1)

/-! Gal.3.2 Gal.3.3 Gal.3.4 Gal.3.5 | paul | Which question can the Galatians’ experience answer?
Paul appeals to the reception of the Spirit and asks separately whether suffering was in vain. Given his alternatives and rejection of works as the source, hearing follows regardless of the answer about suffering. -/
theorem experience (works hearing vain : Prop) (routes : works ∨ hearing)
    (excluded : ¬ works) : (vain → hearing) ∧ (¬ vain → hearing) := by
  have h := routes.resolve_left excluded
  exact ⟨fun _ => h,fun _ => h⟩

/-! Gal.3.6 Gal.3.7 Gal.3.8 Gal.3.9 Gen.15.6 Gen.12.3 | paul abraham | How does Paul join Abraham’s belief to the blessing of the nations?
Genesis reports belief reckoned as justice and a promise of blessing. Paul supplies two interpretive rules for those of faith. Apply both to the same person without assuming that descent alone suffices. -/
theorem blessing {α : Type} (faith children blessed : α → Prop)
    (kin : ∀ p, faith p → children p) (promise : ∀ p, faith p → blessed p)
    (p : α) (f : faith p) : children p ∧ blessed p := by
  exact ⟨kin p f,promise p f⟩

/-! Gal.3.11 Gal.3.12 Hab.2.4 | paul | What extra premise does the appeal to Habacuc require?
The claim that the just live by faith needs Paul’s contrast between faith and law to exclude justification by law. Use that contrast explicitly. -/
theorem live (just faith byLaw : Prop) (prophet : just → faith)
    (contrast : byLaw → ¬ faith) : just → ¬ byLaw := by
  exact fun j l => contrast l (prophet j)

/-! Gal.3.15 Gal.3.16 Gal.3.17 Gal.3.18 | paul abraham jesus | Can the law four hundred and thirty years later cancel the promise?
Model the interval as Paul gives it. Arithmetic establishes priority alone. Protection against cancellation comes from the analogy with a confirmed testament, applied here as an explicit premise. -/
theorem interval (promise law : Nat) (confirmed cancelled : Prop)
    (gap : law = promise + 430) (sealed : confirmed)
    (analogy : confirmed → promise < law → ¬ cancelled) :
    promise < law ∧ ¬ cancelled := by
  have earlier : promise < law := by omega
  exact ⟨earlier,analogy sealed earlier⟩

/-! Gal.3.19 Gal.3.21 Gal.3.22 | paul jesus | Does a temporary function entail power to give life?
Paul assigns the law a role concerning transgressions until the promised seed comes. If a life-giving law would justify, denial of justification by law excludes that power while leaving its temporary role intact. -/
theorem functionOfLaw (temporary givesLife justifies : Prop) (role : temporary)
    (test : givesLife → justifies) (excluded : ¬ justifies) :
    temporary ∧ ¬ givesLife := by exact ⟨role,fun g => excluded (test g)⟩

/-! Gal.3.23 Gal.3.24 Gal.3.25 Gal.3.26 Gal.4.6 Gal.4.7 | paul jesus | What changes when the pedagogue’s charge ends?
Paul connects faith to sonship, sonship to the sending of the Spirit and to inheritance. The end of tutelage is a separate consequence of faith’s arrival. -/
theorem heirs (faith tutelage sons spirit inherit : Prop) (endGuard : faith → ¬ tutelage)
    (adoption : faith → sons) (sent : sons → spirit) (title : sons → inherit)
    (f : faith) : ¬ tutelage ∧ spirit ∧ inherit := by
  exact ⟨endGuard f,sent (adoption f),title (adoption f)⟩

/-! Gal.4.10 Gal.4.11 Gal.4.12 Gal.4.19 Gal.4.20 | paul | Has fear of wasted labour ended Paul’s appeal?
He expresses fear about the observances, asks the readers to follow his example and wishes to be present. His continued appeal defeats the inference that anxiety means abandonment. -/
theorem concern (fear appeal presentWish : Prop) (anxiety : fear)
    (request : appeal) (wish : presentWish) :
    ¬ (fear → ¬ appeal ∨ ¬ presentWish) := by
  exact fun h => (h anxiety).elim (fun n => n request) (fun n => n wish)

/-! Gal.4.15 Gal.4.16 | paul | Does the offer of eyes establish that a gift occurred?
Paul describes what the readers would have done if possible before asking whether candour has made him an enemy. A conditional offer and even a true statement can coexist with no transfer. -/
theorem eyes : ∃ possible given candid : Prop,
    (possible → given) ∧ candid ∧ ¬ given := by
  exact ⟨False,False,True,id,True.intro,id⟩

/-! Gal.5.2 Gal.5.3 Gal.5.4 | paul jesus | What cost does Paul attach to accepting circumcision here?
In the dispute about seeking justification through law, Paul warns of two consequences. Apply both warnings to the same decision. -/
theorem obligation (accept benefit bound : Prop) (warning : accept → ¬ benefit)
    (debt : accept → bound) : accept → bound ∧ ¬ benefit := by
  exact fun a => ⟨debt a,warning a⟩

/-! Gal.5.13 Gal.5.14 Gal.5.15 Lev.19.18 | paul | Why warn about mutual destruction after commanding love?
Paul contrasts service in love with biting one another. If biting violates love and calls for vigilance, the command and the warning address complementary cases. Vigilance is a duty here, not a prediction of destruction. -/
theorem neighbours (love bite beware : Prop) (conflict : bite → ¬ love)
    (warning : bite → beware) : (love → ¬ bite) ∧ (bite → beware) := by
  exact ⟨fun l b => conflict b l,warning⟩

/-! Gal.5.16 Gal.5.17 Gal.5.18 Gal.5.25 | paul | What does walking in the Spirit add to the exhortation?
Treat walking as the response called for from those who live in the Spirit. Given that response and the Spirit’s leading, apply the two distinct consequences concerning contrary desire and subjection to law. -/
theorem walk (alive responds walks led indulges underLaw : Prop)
    (obedience : alive ∧ responds → walks) (opposition : walks → ¬ indulges)
    (freedom : led → ¬ underLaw) (a : alive) (r : responds) (l : led) :
    ¬ indulges ∧ ¬ underLaw := by exact ⟨opposition (obedience ⟨a,r⟩),freedom l⟩

/-! Gal.6.1 Gal.6.2 Gal.6.3 | paul | Is the person correcting a neighbour exempt from self-examination?
The instruction combines gentle restoration and watchfulness. Apply the warning about inflated self-assessment to the helper as well. -/
theorem helper (fault gentle watch proud empty deceived : Prop)
    (duty : fault → gentle ∧ watch) (risk : proud ∧ empty → deceived)
    (f : fault) (e : empty) : gentle ∧ watch ∧ (proud → deceived) := by
  exact ⟨(duty f).1,(duty f).2,fun p => risk ⟨p,e⟩⟩

/-! Gal.6.9 Gal.6.10 | paul | Does priority for the household of faith exclude outsiders?
The instruction to do good while there is opportunity ranges over everyone. Special concern for a household member can coexist with a duty toward a person outside it. -/
theorem opportunity {α : Type} (household good priority : α → Prop)
    (time : Prop) (general : time → ∀ p, good p)
    (special : ∀ p, household p → priority p) (a b : α)
    (now : time) (inside : household a) :
    (good a ∧ priority a) ∧ (¬ household b → good b) := by
  exact ⟨⟨general now a,special a inside⟩,fun _ => general now b⟩

end Bible.Galatians
