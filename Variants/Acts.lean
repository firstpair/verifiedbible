import Bible.VoyageToRome

/-! The same audience can be described by a broader group term in
one edition and by a specific people in another. Keep statements about
preaching, hearing, believing and accusations separate. -/
namespace Bible.Variants.Acts
open Catalog

-- el.Act.13.42 ru.Act.13.42 | The Gentiles ask to hear the same words on the next Sabbath.
theorem again (Words Day : Type) (today : Day) (next : Day → Day)
    (observance : Day → Catalog.Entry)
    (requested : Catalog.Entry → Day → Words → Prop) (message : Words)
    (petition : requested gentile (next today) message)
    (day : observance (next today) = sabbath) (later : next today ≠ today) :
    ∃ d, d ≠ today ∧ observance d = sabbath ∧ requested gentile d message :=
  ⟨next today,later,day,petition⟩

-- el.Act.16.1 el.Act.16.3 ru.Act.16.1 ru.Act.16.3 | Timothy’s father is Greek. The later notice concerns who knew it.
theorem father (parent : Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (known : Talmud.Person → Catalog.Entry → Prop)
    (family : parent timothy = «father-of-timothy»)
    (greek : origin «father-of-timothy» = «greeks-nt»)
    (notice : known (parent timothy) «greeks-nt») :
    origin (parent timothy) = «greeks-nt» ∧
      ∃ p, parent timothy = p ∧ known p (origin p) := by
  rw [family] at notice ⊢
  exact ⟨greek,«father-of-timothy»,rfl,by rwa [greek]⟩

-- el.Act.17.4 ru.Act.17.4 | Some Greek worshippers join both Paul and Silas.
theorem companions (group : Talmud.Person → Catalog.Entry → Prop)
    (worships : Talmud.Person → Prop) (joins : Talmud.Person → Talmud.Person → Prop)
    (people : ∃ p, group p «greeks-nt» ∧ worships p ∧ joins p paul ∧ joins p silas) :
    ∃ p, group p «greeks-nt» ∧ worships p ∧
      ∀ leader ∈ [paul,silas], joins p leader := by
  obtain ⟨p,g,w,a,b⟩ := people
  exact ⟨p,g,w,by simp [a,b]⟩

-- el.Act.17.12 ru.Act.17.12 | The believers in Berea include Greek women of standing.
theorem bereans (Person : Type) (community : Person → Catalog.Entry → Prop)
    (women distinguished believes : Person → Prop)
    (report : ∃ p, community p «greeks-nt» ∧ women p ∧ distinguished p ∧ believes p) :
    ¬ ∀ p, women p → distinguished p → believes p → ¬ community p «greeks-nt» := by
  obtain ⟨p,greek,w,d,h⟩ := report
  exact fun all => all p w d h greek

-- el.Act.19.10 it.Act.19.10 ru.Act.19.10 | Those who heard in Asia include the Greek residents.
theorem province (Person : Type) (resident member : Person → Catalog.Entry → Prop)
    (heard : Person → Nat → Prop) (years : Nat)
    (duration : years = 2) (reach : ∀ p, resident p asia → heard p years) :
    ¬ ∃ p, member p «greeks-nt» ∧ resident p asia ∧ ¬ heard p 2 := by
  rintro ⟨p,_,there,missed⟩
  exact missed (duration ▸ reach p there)

-- el.Act.19.17 ru.Act.19.17 | The report reaches the Greeks living in Ephesus.
theorem report (Person : Type) (resident member : Person → Catalog.Entry → Prop)
    (knows fears : Person → Prop)
    (heard : ∀ p, resident p ephesus → member p «greeks-nt» → knows p)
    (fear : ∀ p, resident p ephesus → fears p) :
    ∀ p, member p «greeks-nt» → resident p ephesus → knows p ∧ fears p :=
  fun p g r => ⟨heard p r g,fear p r⟩

-- el.Act.20.21 ru.Act.20.21 | The testimony to the Greeks includes repentance and faith together.
theorem testimony (repentance : Catalog.Entry → Prop)
    (faith : Catalog.Entry → Talmud.Person → Prop)
    (both : repentance «greeks-nt» ∧ faith «greeks-nt» jesus) :
    ¬ (repentance «greeks-nt» ↔ ¬ faith «greeks-nt» jesus) :=
  fun opposite => opposite.mp both.1 both.2

-- el.Act.21.28 ru.Act.21.28 | An accusation of bringing Greeks into the temple can be recorded without assuming its truth.
theorem accusation :
    ∃ charged : Talmud.Person → Catalog.Entry → Prop,
      ∃ broughtInside : Talmud.Person → Catalog.Entry → Prop,
        charged paul «greeks-nt» ∧ ¬ broughtInside paul «greeks-nt» := by
  exact ⟨fun who people => who = paul ∧ people = «greeks-nt»,
    fun _ _ => False, ⟨rfl,rfl⟩, id⟩

-- el.Act.18.21 ru.Act.18.21 | Paul plans to keep the feast in Jerusalem and makes his return conditional.
theorem farewell (intends : Talmud.Person → Catalog.Entry → Prop)
    (returns : Talmud.Person → Catalog.Entry → Prop) (permitted : Prop)
    (feast : intends paul jerusalem)
    (promise : permitted → returns paul ephesus) :
    intends paul jerusalem ∧ (¬ returns paul ephesus → ¬ permitted) :=
  ⟨feast,fun missing yes => missing (promise yes)⟩

-- ru.Act.28.1 | Paul’s companions learn the name of the island after reaching land.
theorem island (shores : Talmud.Person → Catalog.Entry)
    (withPerson : Talmud.Person → Talmud.Person → Prop)
    (recognizes : Talmud.Person → Catalog.Entry → Prop)
    (destination : Catalog.Entry)
    (arrival : destination = shores paul)
    (company : ∃ p, withPerson p paul)
    (landing : ∀ p, withPerson p paul → shores p = shores paul)
    (report : ∀ p, withPerson p paul → recognizes p malta ∧ shores p = malta) :
    destination = malta ∧ ∃ p, withPerson p paul ∧ recognizes p destination := by
  obtain ⟨p,friend⟩ := company
  have discovery := report p friend
  have here := (landing p friend).symm.trans discovery.2
  have result := VoyageToRome.landfall destination (shores paul) arrival here
  exact ⟨result,p,friend,by rw [result]; exact discovery.1⟩

end Bible.Variants.Acts
