import Bible.Catalog

/-! The Synodal text distinguishes the father, Товит, and the son,
Товия. It calls Raguel’s wife Една. The directory keeps the same
individuals under the English headings used for their family. -/
namespace Bible.Variants.Tobit
open Catalog

-- ru.Tob.1.3 | The narrator’s companions came with him to Nineveh in Assyria.
theorem exiles (city : Talmud.Person → Catalog.Entry)
    (country : Catalog.Entry → Catalog.Entry)
    (companion : Talmud.Person → Prop)
    (arrival : city «tobias-elder» = nineveh) (region : country nineveh = assyria)
    (together : ∀ p, companion p → city p = city «tobias-elder») :
    ∀ p, companion p → city p = nineveh ∧ country (city p) = assyria := by
  intro p h
  rw [together p h,arrival]
  exact ⟨rfl,region⟩

-- ru.Tob.1.5 | The account includes Naphtali’s house among those sacrificing to Baal.
theorem tribes (offers : Catalog.Entry → Catalog.Entry → Prop)
    (report : offers «tribe-naphtali» baal) :
    ¬ ∀ tribe, offers tribe baal → tribe ≠ «tribe-naphtali» :=
  fun excludes => excludes _ report rfl

-- ru.Tob.1.7 | Priests receive altar gifts and the Levites receive a tenth of the produce.
theorem offerings (giftToDescendants : Talmud.Person → Prop)
    (tenth : Catalog.Entry → Nat) (produce : Nat)
    (priests : giftToDescendants aaron)
    (levites : 10 * tenth «tribe-levi» = produce) :
    giftToDescendants aaron ∧ tenth «tribe-levi» = produce / 10 ∧
      produce - tenth «tribe-levi» = 9 * tenth «tribe-levi» := by
  exact ⟨priests, by omega, by omega⟩

-- ru.Tob.1.15 | The change of reign interrupts the route to Media.
theorem reign (successor : Talmud.Person → Talmud.Person)
    (canTravel : Talmud.Person → Catalog.Entry → Prop)
    (change : successor shalmaneser = sennacherib)
    (closed : ¬ canTravel sennacherib media) :
    ¬ canTravel (successor shalmaneser) media := by
  rwa [change]

-- ru.Tob.1.17 | A dead kinsman seen beyond the wall of Nineveh receives burial.
theorem burial (kin seen buried : Talmud.Person → Prop)
    (leftDeadOutside : Talmud.Person → Catalog.Entry → Prop)
    (care : ∀ p, kin p → seen p → leftDeadOutside p nineveh → buried p) :
    ∀ p, kin p → leftDeadOutside p nineveh → ¬ buried p → ¬ seen p :=
  fun p relative outside missing saw => missing (care p relative saw outside)

-- ru.Tob.1.19 | A man of Nineveh makes the report. Tobit leaves the city.
theorem informer (fromCity fled : Talmud.Person → Catalog.Entry → Prop)
    (reports : Talmud.Person → Talmud.Person → Prop)
    (informant : ∃ p, fromCity p nineveh ∧ reports p «tobias-elder»)
    (flight : fled «tobias-elder» nineveh) :
    ∃ p city, fromCity p city ∧ reports p «tobias-elder» ∧ fled «tobias-elder» city := by
  obtain ⟨p,origin,report⟩ := informant
  exact ⟨p,nineveh,origin,report,flight⟩

-- ru.Tob.1.20 ru.Tob.2.1 | Anna and the younger Tobias are the same two people in the loss and return accounts.
theorem family (wife child : Talmud.Person → Talmud.Person)
    (married : wife «tobias-elder» = «anna-tobias»)
    (father : child «tobias-elder» = «tobias-younger») :
    [wife «tobias-elder»,child «tobias-elder»] = [«anna-tobias»,«tobias-younger»] ∧
    wife «tobias-elder» ≠ child «tobias-elder» := by
  rw [married,father]
  decide

-- ru.Tob.1.21 | The killers flee to Ararat. The new king puts Ahiqar in charge of the accounts.
theorem succession (days : Nat) (successor comptroller : Talmud.Person → Talmud.Person)
    (flight : Talmud.Person → Catalog.Entry) (a b : Talmud.Person)
    (time : days < 50) (escape : flight a = ararat ∧ flight b = ararat)
    (king : successor sennacherib = esarhaddon)
    (appointment : comptroller esarhaddon = «achior-tob») :
    days ≤ 49 ∧ flight a = flight b ∧ comptroller (successor sennacherib) = «achior-tob» := by
  rw [king]
  exact ⟨by omega,escape.1.trans escape.2.symm,appointment⟩

-- ru.Tob.1.22 | The intercessor who helps Tobit return to Nineveh is second to Esarhaddon.
theorem intercession (deputy : Talmud.Person → Talmud.Person)
    (petitions : Talmud.Person → Talmud.Person → Prop)
    (returns : Talmud.Person → Catalog.Entry → Prop)
    (office : deputy esarhaddon = «achior-tob»)
    (help : petitions «achior-tob» «tobias-elder»)
    (home : returns «tobias-elder» nineveh) :
    ∃ p, petitions (deputy esarhaddon) p ∧ returns p nineveh := by
  rw [office]
  exact ⟨«tobias-elder»,help,home⟩

-- ru.Tob.2.10 | Ahiqar sustains Tobit up to his departure.
theorem sustenance (leaves : Talmud.Person → Nat)
    (feeds : Talmud.Person → Talmud.Person → Nat → Prop)
    (first : Nat)
    (help : ∀ day, first ≤ day → day < leaves «achior-tob» →
      feeds «achior-tob» «tobias-elder» day) :
    ∀ day, first ≤ day → ¬ feeds «achior-tob» «tobias-elder» day →
      leaves «achior-tob» ≤ day :=
  fun d h missing => Nat.le_of_not_lt (fun earlier => missing (help d h earlier))

-- ru.Tob.3.17 | The mission concerns two families, the elder’s sight and the younger’s marriage.
theorem mission (father : Talmud.Person → Talmud.Person)
    (toHeal : Talmud.Person → Prop) (toBind : Catalog.Entry → Prop)
    (toMarry : Talmud.Person → Talmud.Person → Prop)
    (son : father «tobias-younger» = «tobias-elder»)
    (daughter : father «sara-raguel» = «raguel-tob»)
    (task : toHeal «tobias-elder» ∧ toMarry «sara-raguel» «tobias-younger» ∧
      toBind «asmodeus-tob») :
    ∃ bride groom, toMarry bride groom ∧ toHeal (father groom) ∧
      father bride ≠ father groom ∧ toBind «asmodeus-tob» := by
  refine ⟨«sara-raguel»,«tobias-younger»,task.2.1,?_,?_,task.2.2⟩
  · rw [son]
    exact task.1
  · rw [son,daughter]
    decide

-- ru.Tob.4.12 | Noah, Abraham, Isaac and Jacob supply four distinct examples in the marriage counsel.
theorem examples (marriedAmongKin blessed : Talmud.Person → Prop)
    (report : ∀ p ∈ [noah,abraham,isaac,israel], marriedAmongKin p ∧ blessed p) :
    [noah,abraham,isaac,israel].Nodup ∧
      ∃ a b, a ≠ b ∧ marriedAmongKin a ∧ blessed a ∧ marriedAmongKin b ∧ blessed b := by
  have x := report noah (by simp)
  have y := report israel (by simp)
  exact ⟨by decide,noah,israel,by decide,x.1,x.2,y⟩

-- ru.Tob.5.14 | Tobit recalls sharing the journey to Jerusalem with Ananias.
theorem pilgrimage (visited : Talmud.Person → Catalog.Entry → Prop)
    (trip : ∀ p ∈ [«tobias-elder»,«ananias-tob»], visited p jerusalem) :
    ∃ city, visited «tobias-elder» city ∧ visited «ananias-tob» city :=
  ⟨jerusalem,trip _ (by simp),trip _ (by simp)⟩

-- ru.Tob.6.13 | The plan puts the wedding after the return from Rages and invokes the law of Moses.
theorem plan (returnDay : Catalog.Entry → Nat) (wedding : Nat)
    (boundBy : Talmud.Person → Talmud.Person → Prop)
    (time : returnDay «rages-media» ≤ wedding)
    (law : boundBy «raguel-tob» moses) :
    boundBy «raguel-tob» moses ∧ ∀ day, day < returnDay «rages-media» → day ≠ wedding :=
  ⟨law,fun _ before => Nat.ne_of_lt (Nat.lt_of_lt_of_le before time)⟩

-- ru.Tob.6.14 ru.Tob.7.9 | Tobias addresses his companion as Azarias. The narrator identifies him as Raphael.
theorem addressed (guide addressedAs : Talmud.Person → Talmud.Person)
    (companion : guide «tobias-younger» = raphael)
    (azarias : addressedAs «tobias-younger» = raphael) :
    guide «tobias-younger» = addressedAs «tobias-younger» ∧
      guide «tobias-younger» ≠ «tobias-younger» := by
  rw [companion,azarias]
  decide

-- ru.Tob.6.18 | The two companions reach Ecbatana together.
theorem arrival (reaches : Talmud.Person → Catalog.Entry → Prop)
    (party : ∀ p ∈ [«tobias-younger»,raphael], reaches p ecbatana) :
    ∃ p q, p ≠ q ∧ reaches p ecbatana ∧ reaches q ecbatana :=
  ⟨«tobias-younger»,raphael,by decide,party _ (by simp),party _ (by simp)⟩

-- ru.Tob.10.12 | Edna entrusts her daughter Sara to Tobias.
theorem entrusted (mother : Talmud.Person → Talmud.Person)
    (entrusts : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (kin : mother «sara-raguel» = «anna-raguel»)
    (charge : entrusts «anna-raguel» «sara-raguel» «tobias-younger») :
    ∃ p, entrusts (mother p) p «tobias-younger» ∧ mother p ≠ «anna-tobias» := by
  refine ⟨«sara-raguel»,?_⟩
  rw [kin]
  exact ⟨charge,by decide⟩

-- ru.Tob.10.13 | On departure Tobias blesses both Raguel and Edna.
theorem farewell (spouse : Talmud.Person → Talmud.Person)
    (blesses : Talmud.Person → Talmud.Person → Prop)
    (marriage : spouse «raguel-tob» = «anna-raguel»)
    (parting : ∀ p ∈ [«raguel-tob»,«anna-raguel»], blesses «tobias-younger» p) :
    ∃ p, p ≠ spouse p ∧ blesses «tobias-younger» p ∧ blesses «tobias-younger» (spouse p) := by
  refine ⟨«raguel-tob»,?_⟩
  rw [marriage]
  exact ⟨by decide,parting _ (by simp),parting _ (by simp)⟩

-- ru.Tob.11.8 | Anna’s greeting on seeing her son ends with both of them in tears.
theorem greeting (child : Talmud.Person → Talmud.Person)
    (weeps : Talmud.Person → Prop) (son : child «anna-tobias» = «tobias-younger»)
    (both : weeps «anna-tobias» ∧ weeps «tobias-younger») :
    ∃ p, p ≠ child p ∧ weeps p ∧ weeps (child p) := by
  refine ⟨«anna-tobias»,?_⟩
  rw [son]
  exact ⟨by decide,both⟩

-- ru.Tob.11.14 | The son whom Tobit sees is the traveller reporting what happened in Media.
theorem report (son : Talmud.Person → Talmud.Person)
    (sees : Talmud.Person → Talmud.Person → Prop)
    (recounts : Talmud.Person → Catalog.Entry → Prop)
    (family : son «tobias-elder» = «tobias-younger»)
    (sight : sees «tobias-elder» «tobias-younger») (news : recounts «tobias-younger» media) :
    sees «tobias-elder» (son «tobias-elder») ∧ recounts (son «tobias-elder») media := by
  rw [family]
  exact ⟨sight,news⟩

-- ru.Tob.11.18 | Seven days of celebration run through the sixth day after the start.
theorem week (start last : Talmud.Person → Nat)
    (ordered : start «tobias-younger» ≤ last «tobias-younger»)
    (duration : last «tobias-younger» - start «tobias-younger» + 1 = 7) :
    last «tobias-younger» = start «tobias-younger» + 6 := by
  omega

-- ru.Tob.13.8 | The invitation to praise in Jerusalem applies to each person addressed.
theorem praise (addressed : Talmud.Person → Prop)
    (called : Talmud.Person → Catalog.Entry → Prop)
    (everyone : ∀ p, addressed p → called p jerusalem) :
    ¬ ∃ p, addressed p ∧ ¬ called p jerusalem := by
  rintro ⟨p,h,excepted⟩
  exact excepted (everyone p h)

-- ru.Tob.13.17 | The stone from Ophir and the streets of Jerusalem have different locations.
theorem pavement (Stone : Type) (origin usedIn : Stone → Catalog.Entry)
    (promise : ∃ s, origin s = ophir ∧ usedIn s = jerusalem) :
    ∃ s, origin s ≠ usedIn s := by
  obtain ⟨s,a,b⟩ := promise
  exact ⟨s,by rw [a,b]; decide⟩

-- ru.Tob.14.4 ru.Tob.14.8 | The warning attributed to Jonah concerns Nineveh. Media is the recommended refuge.
theorem warning (warnedOf : Talmud.Person → Catalog.Entry → Prop)
    (goTo : Talmud.Person → Catalog.Entry)
    (prophecy : warnedOf jonah nineveh)
    (counsel : goTo «tobias-younger» = media) :
    ∃ city, warnedOf jonah city ∧ city ≠ goTo «tobias-younger» :=
  ⟨nineveh,prophecy,by rw [counsel]; decide⟩

-- ru.Tob.14.10 | The advice to leave Nineveh recalls the deliverance of Ahiqar.
theorem deliverance (leave : Talmud.Person → Catalog.Entry → Prop)
    (rescued : Talmud.Person → Prop)
    (instruction : leave «tobias-younger» nineveh)
    (exampleGiven : rescued «achior-tob») :
    ∃ p q, leave p nineveh ∧ rescued q ∧ p ≠ q :=
  ⟨«tobias-younger»,«achior-tob»,instruction,exampleGiven,by decide⟩

-- ru.Tob.14.12 | After Anna’s burial the family leaves for Raguel’s home in Ecbatana.
theorem emigration (burial : Talmud.Person → Nat)
    (home : Talmud.Person → Catalog.Entry)
    (move : Talmud.Person → Catalog.Entry → Nat → Prop) (day : Nat)
    (date : burial «anna-tobias» < day) (destination : home «raguel-tob» = ecbatana)
    (journey : move «tobias-younger» ecbatana day) :
    ∃ d, burial «anna-tobias» < d ∧ move «tobias-younger» (home «raguel-tob») d :=
  ⟨day,date,by rwa [destination]⟩

-- ru.Tob.14.14 | The Synodal account gives the younger Tobias an age of 127 in Ecbatana in Media.
theorem lifespan (age : Talmud.Person → Nat)
    (city : Talmud.Person → Catalog.Entry) (region : Catalog.Entry → Catalog.Entry)
    (years : age «tobias-younger» = 127)
    (death : city «tobias-younger» = ecbatana) (place : region ecbatana = media) :
    120 < age «tobias-younger» ∧ region (city «tobias-younger») = media := by
  rw [years,death,place]
  decide

end Bible.Variants.Tobit
