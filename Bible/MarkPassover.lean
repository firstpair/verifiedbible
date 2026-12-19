import Bible.Catalog

namespace Bible.MarkPassover

/-! Mrk.14.1 Mrk.14.2 Mrk.14.10 Mrk.14.11 | judas | What constraint on timing precedes Judas’s offer?
The leaders seek an arrest by stealth and wish to avoid a tumult at the festival two days away. Judas then looks for a convenient occasion after a promise of money. Avoiding the festival admits occasions on either side. The promise in this account specifies no amount. -/
theorem timing (seeks : Talmud.Person → Prop)
    (offer : seeks Catalog.judas)
    (today feast : Nat)
    (two : feast = today + 2) :
    seeks Catalog.judas ∧ ∃ a b, today < a ∧ a < feast ∧ feast < b := by
  exact ⟨offer,today+1,feast+1,by omega,by omega,by omega⟩

/-! Mrk.14.3 Mrk.14.4 Mrk.14.5 Mrk.14.6 | simon bethany jesus woman-bethany | What does the estimate of the ointment’s value establish about a possible sale?
A woman breaks the alabaster box at Simon’s house in Bethany. The critics speak of a sale for more than three hundred pence. Jesus defends her action. The strict lower bound excludes exactly three hundred as their estimate while leaving many amounts possible. It describes no completed sale. -/
theorem price (house : Talmud.Person → Catalog.Entry)
    (defends : Talmud.Person → Talmud.Person → Prop)
    (value : Nat)
    (place : house Catalog.simon = Catalog.bethany)
    (word : defends Catalog.jesus Catalog.«woman-bethany»)
    (estimate : 300 < value) :
    house Catalog.simon = Catalog.bethany ∧ defends Catalog.jesus Catalog.«woman-bethany» ∧ value ≠ 300 ∧ ∃ p, 300 < p ∧ p ≠ value := by
  exact ⟨place,word,by omega,value+1,by omega,by omega⟩

/-! Mrk.14.6 Mrk.14.7 Mrk.14.8 Mrk.14.9 | woman-bethany jesus | Which opportunity has a time limit in the reply at Bethany?
The poor remain available for help. The woman has acted before the burial during a limited opportunity. Later preaching can recount the act after that opportunity has closed. The time of the memorial is distinct from the time available for the anointing. -/
theorem memorial (anoints buried : Talmud.Person → Nat)
    (preach : Nat → Prop)
    (remember : Talmud.Person → Nat → Prop)
    (early : anoints Catalog.«woman-bethany» < buried Catalog.jesus)
    (word : ∀ t, preach t → remember Catalog.«woman-bethany» t) :
    ∀ t, buried Catalog.jesus ≤ t → preach t → anoints Catalog.«woman-bethany» < t ∧ remember Catalog.«woman-bethany» t := by
  exact fun t a h => ⟨Nat.lt_of_lt_of_le early a,word t h⟩

/-! Mrk.14.12 Mrk.14.13 Mrk.14.14 Mrk.14.15 Mrk.14.16 Luk.22.8 Luk.22.9 Luk.22.10 Luk.22.11 Luk.22.12 Luk.22.13 | peter pitcher-bearer john-g2491h passover-host | How does the pitcher locate the room without identifying the host by name?
In Mark two are sent to follow a water carrier. Luke names Peter and John. They address the master of the house he enters, who shows a furnished room. The inference needs a common house. It uses no inequality between the two roles. -/
theorem pitcher (follows : Talmud.Person → Talmud.Person → Prop)
    (enters owns : Talmud.Person → Nat)
    (shows : Talmud.Person → Nat → Prop)
    (two : follows Catalog.peter Catalog.«pitcher-bearer» ∧ follows Catalog.«john-g2491h» Catalog.«pitcher-bearer»)
    (address : enters Catalog.«pitcher-bearer» = owns Catalog.«passover-host»)
    (room : shows Catalog.«passover-host» (owns Catalog.«passover-host»)) :
    ∃ p, follows Catalog.peter p ∧ follows Catalog.«john-g2491h» p ∧ ∃ host, owns host = enters p ∧ shows host (enters p) := by
  exact ⟨_,two.1,two.2,_,address.symm,by rw [address] <;> exact room⟩

/-! Mrk.14.17 Mrk.14.18 Mrk.14.19 Mrk.14.20 Mrk.14.21 | jesus | Does the question of betrayal exclude anyone merely for sharing the meal?
The twelve arrive in the evening. Jesus says one eating with him will betray him and specifies one who dips in the dish. Their sorrow and individual questions precede the warning about the betrayer. At least one table companion is therefore a counterexample to immunity through sharing bread. -/
theorem dish (eats dips betrays : Talmud.Person → Talmud.Person → Prop)
    (warning : ∃ p, eats p Catalog.jesus ∧ dips p Catalog.jesus ∧ betrays p Catalog.jesus) :
    ¬ (∀ p, eats p Catalog.jesus → dips p Catalog.jesus → ¬ betrays p Catalog.jesus) := by
  grind

/-! Mrk.14.22 Mrk.14.23 Mrk.14.24 Mrk.14.25 Mrk.14.26 | jesus olives-mount | Does everyone drinking at the supper determine the date of the next drink?
Jesus breaks bread, gives the chalice and speaks of the covenant. The company drinks before the hymn and the departure for the mount of Olives. The statement about a future drink in the kingdom rules out an intervening drink. It gives no date for that future occasion. -/
theorem cup (breaks gives : Talmud.Person → Nat)
    (goes : Catalog.Entry → Nat)
    (drinks : Talmud.Person → Nat → Prop)
    (meal hymn future : Nat)
    (table : breaks Catalog.jesus ≤ gives Catalog.jesus ∧ gives Catalog.jesus ≤ meal)
    (outward : meal < hymn ∧ hymn ≤ goes Catalog.«olives-mount»)
    (vow : ∀ t, meal < t → t < future → ¬ drinks Catalog.jesus t) :
    breaks Catalog.jesus < goes Catalog.«olives-mount» ∧ (∀ t, meal < t → drinks Catalog.jesus t → future ≤ t) := by
  refine ⟨by omega,?_⟩
  intro t h d
  exact Nat.le_of_not_gt (fun k => vow t h k d)

/-! Mrk.14.27 Mrk.14.28 Mrk.14.29 Mrk.14.30 Mrk.14.31 Zec.13.7 | peter jesus galilee | Does scattering the sheep foreclose a later meeting in Galilee?
Jesus cites the struck shepherd and scattered sheep, then promises to precede them to Galilee after rising. Peter disputes the prediction of his own failure. A denial before the promised meeting is compatible with that sequence. The promise of going ahead does not say nobody will scatter. -/
theorem scattered (scatter rising : Nat)
    (denial : Talmud.Person → Nat)
    (leads : Talmud.Person → Catalog.Entry → Nat)
    (order : scatter ≤ denial Catalog.peter ∧ denial Catalog.peter < rising)
    (promise : rising < leads Catalog.jesus Catalog.galilee) :
    scatter < leads Catalog.jesus Catalog.galilee ∧ denial Catalog.peter + 2 ≤ leads Catalog.jesus Catalog.galilee := by
  grind

/-! Mrk.14.32 Mrk.14.33 Mrk.14.34 Mrk.14.35 Mrk.14.36 Mrk.14.37 Mrk.14.38 | jesus gethsemane peter james john-g2491h | What does the question to Simon establish about the command to the three?
At Gethsemani Jesus takes Peter, James and John farther and asks them to watch. The prayer recognizes the Father’s will even while requesting removal of the chalice. Peter’s sleep on the return alone prevents a claim of uninterrupted watch by all three. -/
theorem awake (whereAt : Talmud.Person → Catalog.Entry)
    (watches : Talmud.Person → Prop)
    (place : whereAt Catalog.jesus = Catalog.gethsemane)
    (asleep : ¬ watches Catalog.peter) :
    whereAt Catalog.jesus = Catalog.gethsemane ∧ ¬ (∀ p ∈ [Catalog.peter,Catalog.james,Catalog.«john-g2491h»], watches p) := by
  exact ⟨place,fun h => asleep (h _ (by simp))⟩

/-! Mrk.14.37 Mrk.14.38 Mrk.14.39 Mrk.14.40 Mrk.14.41 Mrk.14.42 |  | How many findings of sleep are stated before the final summons to rise?
The first two returns explicitly find them asleep. On the third return the words about sleep and rest are followed by the announcement of the hour and the command to rise. A record with an unspecified third observation preserves both explicit findings without treating an imperative as a third report. -/
theorem returns :
    let reports : List (Option Bool) := [some true,some true,none]
  reports.length = 3 ∧ reports.filterMap id = [true,true] ∧ reports.getLast? = some none := by
  decide

/-! Mrk.14.42 Mrk.14.43 Mrk.14.44 Mrk.14.45 Mrk.14.46 | judas jesus | What makes the kiss a usable signal for the arresting company?
Judas arrives while Jesus is speaking. The company already knows the agreed sign. A kiss of the designated man plus the instruction to seize whoever is kissed explains how the company can act without a spoken name. Uniqueness of the target needs an extra condition on whom Judas kisses. -/
theorem kiss (kisses holds : Talmud.Person → Talmud.Person → Prop)
    (force : Talmud.Person)
    (sign : ∀ p, kisses Catalog.judas p → holds force p)
    (greeting : kisses Catalog.judas Catalog.jesus)
    (alone : ∀ p, kisses Catalog.judas p → p = Catalog.jesus) :
    holds force Catalog.jesus ∧ ∀ p q, kisses Catalog.judas p → kisses Catalog.judas q → p = q := by
  exact ⟨sign _ greeting,fun p q h k => (alone _ h).trans (alone _ k).symm⟩

/-! Mrk.14.47 Mat.26.51 Luk.22.50 Luk.22.51 Jhn.18.10 Jhn.18.26 | servant-at-arrest malchus peter jesus | Which of the four accounts supplies both personal names in the incident of the ear?
The three Synoptic accounts describe the injured servant by his office. Luke specifies the right ear and the healing by Jesus. John supplies the names Peter and Malchus, and later mentions the servant’s kinsman. The correspondence below maps a role to a named person without inserting either name into Mark’s text. -/
theorem servant (identified : Talmud.Person → Talmud.Person)
    (struck healed : Talmud.Person → Talmud.Person → Prop)
    (servant : identified Catalog.«servant-at-arrest» = Catalog.malchus)
    (ear : struck Catalog.peter Catalog.malchus)
    (hand : healed Catalog.jesus (identified Catalog.«servant-at-arrest»)) :
    let names : List (Option (Talmud.Person × Talmud.Person)) := [none,none,none,some (Catalog.peter,Catalog.malchus)]
  names.filterMap id = [(Catalog.peter,Catalog.malchus)] ∧ struck Catalog.peter (identified Catalog.«servant-at-arrest») ∧ healed Catalog.jesus Catalog.malchus := by
  rw [servant] at hand ⊢
  exact ⟨rfl,ear,hand⟩

/-! Mrk.14.48 Mrk.14.49 Mrk.14.50 Mrk.14.51 Mrk.14.52 | jesus young-man-linen | Does seizing the young man entail keeping him in custody?
Jesus contrasts the armed seizure with his daily public teaching in the temple. The disciples flee. A young man follows and is caught, yet abandons his linen cloth and escapes. An initial hold need not be lasting custody even in the same arrest scene. -/
theorem cloth (teaches caught escapes : Talmud.Person → Prop)
    (temple : teaches Catalog.jesus)
    (linen : caught Catalog.«young-man-linen» ∧ escapes Catalog.«young-man-linen») :
    teaches Catalog.jesus ∧ ¬ (∀ p, caught p → ¬ escapes p) := by
  grind

/-! Mrk.14.53 Mrk.14.54 Mrk.14.55 Mrk.14.56 Mrk.14.57 Mrk.14.58 Mrk.14.59 | peter jesus | Why did the number of witnesses fail to meet the council’s purpose?
Peter follows at a distance while Jesus is before the council. Many speak and some report a saying about the temple, yet agreement is missing. If the proposed basis for condemnation requires agreement, even a plurality of witnesses cannot supply it on the given evidence. -/
theorem witnesses (followed : Talmud.Person → Talmud.Person → Prop)
    (count : Nat)
    (agree enough : Prop)
    (court : followed Catalog.peter Catalog.jesus)
    (many : 2 ≤ count)
    (conflict : ¬ agree)
    (test : enough → 2 ≤ count ∧ agree) :
    followed Catalog.peter Catalog.jesus ∧ ¬ (2 ≤ count → enough) := by
  grind

/-! Mrk.14.60 Mrk.14.61 Mrk.14.62 Mrk.14.63 Mrk.14.64 Mrk.14.65 | jesus | Is the silence of Jesus maintained through the second question?
The high priest first asks for an answer to the allegations. The second question concerns identity. The reply to that question is followed by the tearing of garments, the appeal to what the assembly has heard, condemnation and abuse. The silence belongs to the earlier exchange. -/
theorem questions (answers : Talmud.Person → Nat → Prop)
    (allegation identity : Nat)
    (silent : ¬ answers Catalog.jesus allegation)
    (reply : answers Catalog.jesus identity) :
    allegation ≠ identity ∧ ¬ (∀ q, ¬ answers Catalog.jesus q) := by
  grind

/-! Mrk.14.29 Mrk.14.30 Mrk.14.31 Mrk.14.66 Mrk.14.67 Mrk.14.68 Mrk.14.69 Mrk.14.70 Mrk.14.71 Mrk.14.72 | jesus nazareth peter galilee | How do three denials fit the two crowings in Mark?
The maid connects Peter with Jesus of Nazareth. Peter denies it and the cock crows. Another denial precedes the appeal to his Galilean origin. After the third denial the cock crows again and Peter recalls the prediction. Exactly one denial precedes the first crowing and all three precede the second. -/
theorem crowings (fromTown : Talmud.Person → Catalog.Entry)
    (region : Talmud.Person → Catalog.Entry)
    (first second third crow again : Nat)
    (accusation : fromTown Catalog.jesus = Catalog.nazareth ∧ region Catalog.peter = Catalog.galilee)
    (order : first < crow ∧ crow < second ∧ second < third ∧ third < again) :
    fromTown Catalog.jesus = Catalog.nazareth ∧ region Catalog.peter = Catalog.galilee ∧
  [first,second,third].filter (· < crow) = [first] ∧ [first,second,third].filter (· < again) = [first,second,third] := by
  refine ⟨accusation.1,accusation.2,?_⟩
  simp [order.1,show ¬ second < crow by omega,show ¬ third < crow by omega,
        show first < again by omega,show second < again by omega,order.2.2.2]

end Bible.MarkPassover
