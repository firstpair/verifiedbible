import Bible.Catalog

namespace Bible.StormWitnesses

/-! Gen.6.13 Gen.6.18 Gen.8.20 Gen.9.8 Gen.9.9 Gen.9.17 | noah | Who connects the warning, the altar and the covenant sign?
Noe receives the warning, builds the altar after the flood and hears the explanation of the sign. His sons also hear the covenant. A common witness need not be the only hearer. -/
theorem altar (warned builds hears : Talmud.Person → Prop)
    (warning : warned Catalog.noah)
    (offering : builds Catalog.noah)
    (sign : hears Catalog.noah) : ∃ p, warned p ∧ builds p ∧ hears p := by
  exact ⟨_,warning,offering,sign⟩

/-! Wis.10.4 Sir.44.17 Sir.44.18 Sir.44.19 2Pe.2.5 | noah | How many others are preserved with Noe?
Wisdom describes the just man guided on wood. Ecclesiasticus names Noe, the remnant and the covenant. The second letter of Peter calls him the eighth, leaving seven others when he is counted once. -/
theorem remnant (saved : List Talmud.Person)
    (size : saved.length = 8)
    (aboard : Catalog.noah ∈ saved) : (saved.erase Catalog.noah).length = 7 := by
  rw [List.length_erase_of_mem aboard, size]

/-! Mat.24.37 Mat.24.38 Mat.24.39 Luk.17.26 Luk.17.27 | noah | What event closes the period of ordinary activity in both accounts?
Both comparisons describe meals and marriages up to the day Noe entered the ark. Identifying that day in both accounts gives a common boundary without assigning a calendar date. -/
theorem entry (day : Talmud.Person → Nat) (matthew luke : Nat)
    (first : matthew = day Catalog.noah)
    (second : luke = day Catalog.noah) : matthew = luke := by
  exact first.trans second.symm

/-! Gen.10.1 Gen.10.32 | noah shem ham japheth | How many sons stand at the head of the post-flood families?
The chapter opens with Sem, Cham and Japheth and closes with the families of Noe. Counting the father among the three sons would confuse the two generations. -/
theorem families : [Catalog.shem,Catalog.ham,Catalog.japheth].eraseDups.length = 3 ∧ Catalog.noah ∉ [Catalog.shem,Catalog.ham,Catalog.japheth] := by
  decide

/-! Jon.1.1 Jon.1.2 Jon.1.3 | amittai jonah nineveh tarshish | Does the opening name the father as the traveller?
The commission goes to Jonas son of Amathi. Ninive is the commanded destination and Tharsis the destination he chooses. Both destinations belong to the son’s account. -/
theorem charge (sent flees : Talmud.Person → Catalog.Entry → Prop)
    (order : sent Catalog.jonah Catalog.nineveh)
    (flight : flees Catalog.jonah Catalog.tarshish) : ∃ p, p ≠ Catalog.amittai ∧ sent p Catalog.nineveh ∧ flees p Catalog.tarshish ∧ Catalog.nineveh ≠ Catalog.tarshish := by
  exact ⟨Catalog.jonah,by decide,order,flight,by decide⟩

/-! Jon.2.1 Jon.2.2 Jon.2.11 Mat.12.39 Mat.12.40 | jonah | Which part of the fish account fixes the duration of the sign?
Jonas prays from inside the fish and is released onto dry land. Matthew repeats the time inside, three days and three nights. Adding the two counts measures named periods without assuming six full days. -/
theorem periods (days nights : Talmud.Person → Nat)
    (day : days Catalog.jonah = 3)
    (night : nights Catalog.jonah = 3) : days Catalog.jonah = nights Catalog.jonah ∧ days Catalog.jonah + nights Catalog.jonah = 6 := by
  omega

/-! Mat.12.41 Luk.11.29 Luk.11.30 Luk.11.32 | jonah nineveh | Which city and preacher are paired in both comparisons?
Luke calls Jonas a sign to the Ninivites. Both accounts appeal to the city’s repentance at his preaching. Agreement on that pair supplies a common witness to the comparison. -/
theorem repentance (matthew luke : Catalog.Entry → Talmud.Person → Prop)
    (a : matthew Catalog.nineveh Catalog.jonah)
    (b : luke Catalog.nineveh Catalog.jonah) : ∃ city preacher, matthew city preacher ∧ luke city preacher := by
  exact ⟨_,_,a,b⟩

/-! Luk.11.30 Luk.11.31 Luk.11.32 | queen-of-sheba sheba solomon jonah nineveh | Which visitor travels to hear wisdom between the two references to Jonas?
The queen of the south is indexed under Sheba. She journeys to hear Solomon, whereas the Ninivites hear Jonas. The two hearings differ both in speaker and associated place. -/
theorem hearers (heard : Talmud.Person → Talmud.Person → Prop)
    (visit : heard Catalog.«queen-of-sheba» Catalog.solomon) : (∃ p, heard Catalog.«queen-of-sheba» p ∧ p ≠ Catalog.jonah) ∧ Catalog.sheba ≠ Catalog.nineveh := by
  exact ⟨⟨_,visit,by decide⟩,by decide⟩

/-! Exo.15.4 Exo.15.19 | pharaoh red-sea israel | Who loses chariots in the sea of the song?
The song names Pharao’s chariots and captains at the Red Sea. The later reprise recalls Israel walking on dry ground. The two groups share the site with different outcomes. -/
theorem song (lost crossed : Talmud.Person → Catalog.Entry → Prop)
    (army : lost Catalog.pharaoh Catalog.«red-sea»)
    (people : crossed Catalog.israel Catalog.«red-sea») : ∃ place, lost Catalog.pharaoh place ∧ crossed Catalog.israel place := by
  exact ⟨_,army,people⟩

/-! 2Ki.2.1 2Ki.2.11 | elijah elisha gilgal-h1537h | Do both travellers from Galgal ascend in the whirlwind?
Elias and Eliseus leave Galgal together. The chariot separates them and Elias ascends. The departure therefore includes a companion distinct from the one taken up. -/
theorem whirlwind (left : Talmud.Person → Catalog.Entry → Prop)
    (ascends : Talmud.Person → Prop)
    (first : left Catalog.elijah Catalog.«gilgal-h1537h»)
    (second : left Catalog.elisha Catalog.«gilgal-h1537h»)
    (taken : ascends Catalog.elijah) : ∃ x y, left x Catalog.«gilgal-h1537h» ∧ left y Catalog.«gilgal-h1537h» ∧ ascends x ∧ x ≠ y := by
  exact ⟨_,_,first,second,taken,by decide⟩

/-! Job.38.1 Job.40.1 | job | How far apart are the two openings from the whirlwind?
The Lord addresses Job out of the whirlwind at the opening of chapters 38 and 40. Exactly one chapter number lies strictly between them. -/
theorem answer (addressed : Nat → Talmud.Person → Prop)
    (first : addressed 38 Catalog.job)
    (second : addressed 40 Catalog.job) : ∃ p, addressed 38 p ∧ addressed 40 p ∧ ∀ n : Nat, 38 < n → n < 40 → n = 39 := by
  exact ⟨_,first,second,by omega⟩

/-! Psa.80.8 | meribah | Does being heard in the tempest exclude being tested at the waters?
The same speaker reports deliverance and testing. The waters of contradiction are indexed as Meribah. The two reports together exclude a rule that rescue prevents any such test. -/
theorem tempest (rescued : Prop)
    (tested : Catalog.Entry → Prop)
    (heard : rescued)
    (trial : tested Catalog.meribah) : ¬(rescued → ∀ p, ¬tested p) := by
  exact fun rule => rule heard _ trial

/-! Isa.21.1 Isa.41.16 | negeb israel | Do the two whirlwind images assign the same role to the south and to Israel?
The first comparison gives the south as a direction of approach. In the second Israel is named in the title of the Holy One in whom the hearer rejoices. The two directory references serve separate roles. -/
theorem winds (direction title : String → Prop)
    (south : direction Catalog.negeb.slug)
    (holy : title Catalog.israel.slug) : ∃ x y, direction x ∧ title y ∧ x ≠ y := by
  exact ⟨Catalog.negeb.slug,Catalog.israel.slug,south,holy,by decide⟩

/-! Jer.46.7 Jer.46.8 | egypt nile | Who answers the question about the rising flood?
The first verse asks who rises like a flood. The next names Egypt. The Nile entry identifies the river image, while Egypt answers the question about the advancing power. -/
theorem rising (compared : Catalog.Entry → Catalog.Entry → Prop)
    (reply : compared Catalog.egypt Catalog.nile) : ∃ x, compared x Catalog.nile ∧ x ≠ Catalog.nile := by
  exact ⟨_,reply,by decide⟩

end Bible.StormWitnesses
