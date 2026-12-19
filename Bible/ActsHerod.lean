import Bible.Catalog

namespace Bible.ActsHerod

/-! Act.12.1 Act.12.2 Act.12.3 Act.12.4 Act.12.5 | herod-g2264i james john-g2491h judah peter | Do the two arrests have the same reported outcome at this point?
Herod kills James the brother of John with the sword. Seeing the pleasure of the Jews, he takes Peter during the days of unleavened bread. The plan to bring Peter out after the pasch and the church’s continued prayer concern the living prisoner. An execution and an intention to present someone later are different stages. -/
theorem prisoners (kills detains : Talmud.Person → Talmud.Person → Prop)
    (brother : Talmud.Person → Talmud.Person)
    (prayedFor approvalAmong : Talmud.Person → Prop)
    (first : kills Catalog.«herod-g2264i» Catalog.james ∧ brother Catalog.james = Catalog.«john-g2491h»)
    (reaction : approvalAmong Catalog.judah)
    (second : detains Catalog.«herod-g2264i» Catalog.peter ∧ prayedFor Catalog.peter) :
    approvalAmong Catalog.judah ∧ kills Catalog.«herod-g2264i» Catalog.james ∧ brother Catalog.james = Catalog.«john-g2491h» ∧ detains Catalog.«herod-g2264i» Catalog.peter ∧ prayedFor Catalog.peter ∧ Catalog.james ≠ Catalog.peter := by
  exact ⟨reaction,first.1,first.2,second.1,second.2,by decide⟩

/-! Act.12.4 Act.12.5 Act.12.6 Act.12.7 | herod-g2264i peter | What can be counted from the description of the guard?
Four files are assigned to guard Peter. On the night before Herod’s intended appearance Peter sleeps between two soldiers with two chains, with keepers also at the door. The chains fall at the angel’s command. The English count of files gives no size per file. Two different positive sizes yield different totals. -/
theorem files (files betweenSoldiers chains remaining : Talmud.Person → Nat)
    (plans : Talmud.Person → Talmud.Person → Prop)
    (order : plans Catalog.«herod-g2264i» Catalog.peter)
    (guard : files Catalog.peter = 4 ∧ betweenSoldiers Catalog.peter = 2)
    (fetters : chains Catalog.peter = 2 ∧ remaining Catalog.peter = 0) :
    plans Catalog.«herod-g2264i» Catalog.peter ∧ remaining Catalog.peter < chains Catalog.peter ∧ chains Catalog.peter = betweenSoldiers Catalog.peter ∧ ∃ m n : Nat, 0 < m ∧ 0 < n ∧ files Catalog.peter * m ≠ files Catalog.peter * n := by
  rw [guard.1]
  exact ⟨order,by omega,by omega,3,4,by decide⟩

/-! Act.12.7 Act.12.8 Act.12.9 Act.12.10 Act.12.11 | peter herod-g2264i judah | When does Peter recognize the escape as real?
Peter is told to dress and follows while still thinking he sees a vision. They pass the first and second wards and the iron gate and go along a street. Only after the angel leaves does he identify the rescue from Herod and from the expectation of the Jewish people. Recognition follows the opening of the gate. -/
theorem wards (wardOne wardTwo gate departure : Nat)
    (knows : Talmud.Person → Nat)
    (rescuedFrom expectationsOf : Talmud.Person → Talmud.Person → Prop)
    (wards : wardOne < wardTwo ∧ wardTwo < gate)
    (street : gate < departure ∧ departure < knows Catalog.peter)
    (judgment : rescuedFrom Catalog.peter Catalog.«herod-g2264i» ∧ expectationsOf Catalog.peter Catalog.judah) :
    wardOne < knows Catalog.peter ∧ gate < knows Catalog.peter ∧ rescuedFrom Catalog.peter Catalog.«herod-g2264i» ∧ expectationsOf Catalog.peter Catalog.judah := by
  exact ⟨by omega,by omega,judgment⟩

/-! Act.12.12 Act.12.25 | mary-g3137l mark husband-of-mary | Which parent does the account identify at the house of prayer?
Peter comes to the house of Mary, mother of John surnamed Mark. The same surname identifies the traveller taken from Jerusalem at the chapter’s end. The directory includes an inferred father for family navigation. The description supplies only the mother’s name. Projecting the named parent therefore excludes that inferred record. -/
theorem house (mother : Talmud.Person → Talmud.Person)
    (owner traveller : Talmud.Person)
    (house : owner = Catalog.«mary-g3137l» ∧ mother Catalog.mark = owner)
    (endOfTrip : traveller = Catalog.mark) :
    mother traveller = Catalog.«mary-g3137l» ∧ mother traveller ≠ Catalog.«husband-of-mary» := by
  rw [endOfTrip,house.2,house.1]
  exact ⟨rfl,by decide⟩

/-! Act.12.13 Act.12.14 Act.12.15 Act.12.16 | rhoda peter | Who recognizes Peter before anyone opens the gate?
Rhode recognizes Peter’s voice and runs in with the news for joy, leaving the gate shut. The others question her and propose his angel. Peter keeps knocking until they open and see him. Rhode’s recognition therefore precedes the sight that astonishes the group. -/
theorem voice (hears reports : Talmud.Person → Talmud.Person → Nat)
    (opening sight : Nat)
    (runner : hears Catalog.rhoda Catalog.peter < reports Catalog.rhoda Catalog.peter)
    (delay : reports Catalog.rhoda Catalog.peter < opening)
    (proof : opening ≤ sight) :
    hears Catalog.rhoda Catalog.peter < opening ∧ reports Catalog.rhoda Catalog.peter < sight := by
  omega

/-! Act.12.2 Act.12.17 | james john-g2491h james-g2385i | Which James is to hear of the escape?
The James killed earlier in the chapter is explicitly John’s brother. Peter now asks the company to tell James and the brethren about his release. If the intended recipient is living at this point he cannot be the man already put to death. The directory keeps two entries. -/
theorem twoJames (living : Talmud.Person → Prop)
    (brother : Talmud.Person → Talmud.Person)
    (kin : brother Catalog.james = Catalog.«john-g2491h»)
    (dead : ¬ living Catalog.james)
    (recipient : living Catalog.«james-g2385i») :
    brother Catalog.james = Catalog.«john-g2491h» ∧ Catalog.james ≠ Catalog.«james-g2385i» := by
  exact ⟨kin,fun eq => dead (eq.symm ▸ recipient)⟩

/-! Act.12.18 Act.12.19 Act.12.20 | herod-g2264i peter judea caesarea blastus tyre sidon | What common interest brings two coastal peoples to Herod?
After the unsuccessful search for Peter and examination of the keepers Herod leaves Judea for Caesarea. Tyre and Sidon secure the favour of Blastus the chamberlain and seek peace with the king on whom they depend for food. The text gives their motive without specifying how supplies reached them. -/
theorem embassy (sought chamberlain : Talmud.Person → Talmud.Person → Prop)
    (leaves stays : Talmud.Person → Catalog.Entry)
    (needsFrom seeksPeace : Catalog.Entry → Talmud.Person → Prop)
    (search : sought Catalog.«herod-g2264i» Catalog.peter)
    (route : leaves Catalog.«herod-g2264i» = Catalog.judea ∧ stays Catalog.«herod-g2264i» = Catalog.caesarea)
    (court : chamberlain Catalog.blastus Catalog.«herod-g2264i»)
    (food : needsFrom Catalog.tyre Catalog.«herod-g2264i» ∧ needsFrom Catalog.sidon Catalog.«herod-g2264i»)
    (request : seeksPeace Catalog.tyre Catalog.«herod-g2264i» ∧ seeksPeace Catalog.sidon Catalog.«herod-g2264i») :
    sought Catalog.«herod-g2264i» Catalog.peter ∧ leaves Catalog.«herod-g2264i» = Catalog.judea ∧ stays Catalog.«herod-g2264i» = Catalog.caesarea ∧ chamberlain Catalog.blastus Catalog.«herod-g2264i» ∧ ∀ g, g = Catalog.tyre ∨ g = Catalog.sidon → needsFrom g Catalog.«herod-g2264i» ∧ seeksPeace g Catalog.«herod-g2264i» := by
  grind

/-! Act.12.21 Act.12.22 Act.12.23 Act.12.24 | herod-g2264i | Does the acclaim identify the reason the narrator gives for the king’s end?
Herod delivers an oration in royal apparel. The people acclaim a divine voice. The narrator attributes the blow to his failure to give glory to God. His death is followed by the growth of the word. The acclaim and a failure to give glory can coexist. -/
theorem acclamation (acclaimed givesGlory dies : Talmud.Person → Prop)
    (growth : Prop)
    (crowd : acclaimed Catalog.«herod-g2264i»)
    (account : ¬ givesGlory Catalog.«herod-g2264i» ∧ dies Catalog.«herod-g2264i»)
    (afterward : growth) :
    growth ∧ dies Catalog.«herod-g2264i» ∧ ¬ ∀ p, acclaimed p → givesGlory p := by
  grind

/-! Act.12.25 Act.11.30 | barnabas jerusalem paul mark | Which traveller is added to the pair entrusted with relief?
Barnabas and Saul had been sent with aid. They return from Jerusalem after completing their ministry and take John surnamed Mark. Adding the companion at the end of this list gives three distinct people. The wording alone gives no earlier role for him in delivering the relief. -/
theorem companion (returnsFrom : Talmud.Person → Catalog.Entry)
    (trip : returnsFrom Catalog.barnabas = Catalog.jerusalem ∧ returnsFrom Catalog.paul = Catalog.jerusalem) :
    let carriers := [Catalog.barnabas,Catalog.paul]
  (∀ p ∈ carriers, returnsFrom p = Catalog.jerusalem) ∧ Catalog.mark ∉ carriers ∧ (carriers ++ [Catalog.mark]).Nodup := by
  exact ⟨by simp [trip.1,trip.2],by decide,by decide⟩

end Bible.ActsHerod
