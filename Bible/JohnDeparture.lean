import Bible.Catalog

namespace Bible.JohnDeparture

/-! Jhn.16.1 Jhn.16.2 Jhn.16.3 Jhn.16.4 Jhn.16.5 |  | Can a warning be given in advance without being given from the very beginning?
The warning about exclusion and killing is meant to prevent stumbling. Those who do these things will think themselves serving God. The disciples are to remember the warning when the hour comes. The explanation distinguishes the earlier time with them from the time of telling and from the event itself. -/
theorem remember (beginning warning event : Nat)
    (delay : beginning < warning)
    (advance : warning < event) : beginning < event ∧ warning ≠ beginning ∧ warning ≠ event := by
  omega

/-! Jhn.16.5 Jhn.16.6 Jhn.16.7 | paraclete-john | What relation between departure and arrival is actually expressed?
The news of departure fills the disciples with sorrow. Jesus says that without his going the Paraclete will not come, and if he goes he will send him. One clause concerns coming and one sending. To derive coming from going one must add that the sending is effective. The opposite implication already follows. -/
theorem sending (goes : Prop)
    (comes sent : Catalog.Entry → Prop)
    (first : ¬ goes → ¬ comes Catalog.«paraclete-john»)
    (second : goes → sent Catalog.«paraclete-john») :
    (comes Catalog.«paraclete-john» → goes) ∧ ((sent Catalog.«paraclete-john» → comes Catalog.«paraclete-john») → (comes Catalog.«paraclete-john» ↔ goes)) := by
  grind

/-! Jhn.16.8 Jhn.16.9 Jhn.16.10 Jhn.16.11 |  | Which three kinds of conviction follow the arrival of the Paraclete?
The saying treats sin in relation to unbelief, justice in relation to going to the Father and judgment in relation to the prince already judged. The promise joins all three. On that reading failure of any part rules out its fulfillment as a whole. -/
theorem threeSubjects (comes sin justice judgment : Prop)
    (promise : comes → sin ∧ justice ∧ judgment) : ¬ sin ∨ ¬ justice ∨ ¬ judgment → ¬ comes := by
  grind

/-! Jhn.16.12 Jhn.16.13 Jhn.16.14 Jhn.16.15 | paraclete-john | Why can teaching be delayed without being described as independent speech?
The present limit is the disciples’ capacity. The Spirit of truth will teach, speak what he hears and show what is to come. The declaration that he receives what belongs to the speaker links future teaching to its source. Under the stated transmission rule a heard item cannot be excluded merely because it was deferred. -/
theorem hearing (heard speaks : Catalog.Entry → Nat → Prop)
    (deferred : Nat → Prop)
    (word : ∀ i, heard Catalog.«paraclete-john» i → speaks Catalog.«paraclete-john» i) :
    ¬ ∃ i, deferred i ∧ heard Catalog.«paraclete-john» i ∧ ¬ speaks Catalog.«paraclete-john» i := by
  grind

/-! Jhn.16.16 Jhn.16.17 Jhn.16.18 Jhn.16.19 Jhn.16.20 | jesus | Do the repeated words a little while name the same event?
The disciples puzzle over not seeing and seeing again. Jesus recognizes what they want to ask. The answer distinguishes a coming grief from joy that follows. On the sequential reading even two intervals of equal positive length end at different times. No calendar date is supplied. -/
theorem intervals (knowsQuestion : Talmud.Person → Prop)
    (start length : Nat)
    (question : knowsQuestion Catalog.jesus)
    (positive : 0 < length) :
    knowsQuestion Catalog.jesus ∧ start + length < start + length + length := by
  exact ⟨question,by omega⟩

/-! Jhn.16.20 Jhn.16.21 Jhn.16.22 |  | How does the comparison with childbirth address the change of feeling?
The woman’s sorrow in labour and joy after the birth belong to different stages. Likewise sorrow now and joy at seeing the speaker again describe the same disciples at different times. If the promised joy cannot then be taken away, its persistence starts at that later point. -/
theorem joy (now meeting : Nat)
    (sad joy : Nat → Prop)
    (present : sad now ∧ ¬ joy now)
    (promise : ∀ t, meeting ≤ t → joy t) : now < meeting ∧ sad now ∧ joy meeting := by
  exact ⟨Nat.lt_of_not_ge (fun h => present.2 (promise _ h)),present.1,promise _ (Nat.le_refl _)⟩

/-! Jhn.16.23 Jhn.16.24 Jhn.16.25 Jhn.16.26 Jhn.16.27 Jhn.16.28 |  | How can the disciples ask nothing of the speaker and still ask in his name?
The clauses distinguish questioning the speaker from making a request of the Father in his name. The coming plain speech and the Father’s love are then given as reasons for confidence. Keeping the addressees distinct allows the two descriptions to hold together. -/
theorem asking (questionSpeaker askFather receives : Prop)
    (day : ¬ questionSpeaker ∧ askFather)
    (promise : askFather → receives) : receives ∧ ¬ (askFather → questionSpeaker) := by
  grind

/-! Jhn.16.29 Jhn.16.30 Jhn.16.31 Jhn.16.32 Jhn.16.33 | jesus | What resolves the two statements about being left alone?
After the disciples profess belief Jesus predicts that they will scatter to their own places. He then says that the Father is with him. Desertion by companions and absence of every companion differ in scope. The promise of peace also occurs beside a warning of tribulation. -/
theorem alone (leave : Talmud.Person → Prop)
    (withFather : Talmud.Person → Prop)
    (alone : Talmud.Person → Prop)
    (scattering : leave Catalog.jesus)
    (presence : withFather Catalog.jesus)
    (meaning : ∀ p, alone p → ¬ withFather p) : ¬ ∀ p, leave p → alone p := by
  exact fun h => meaning _ (h _ scattering) presence

end Bible.JohnDeparture
