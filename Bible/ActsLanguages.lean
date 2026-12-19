import Bible.Catalog

namespace Bible.ActsLanguages

/-! Act.2.1 Act.2.2 Act.2.3 Act.2.4 |  | What does the distribution of tongues add to the report of a sound filling the house?
The assembly is in one place. A sound like wind fills the house. The tongues are described as resting on each and all are filled. Applying these statements to each member excludes an overlooked member, even though the original description of the sound referred to the house as a whole. -/
theorem each (there rests filled : Nat → Prop)
    (tongues : ∀ p, there p → rests p)
    (gift : ∀ p, there p → filled p) : ¬ ∃ p, there p ∧ (¬ rests p ∨ ¬ filled p) := by
  grind

/-! Act.2.5 Act.2.6 Act.2.7 Act.2.8 | judah jerusalem galilee | Why is the listeners’ surprise compatible with a single place of origin for the speakers?
The Jews in Jerusalem hear the speakers as Galileans and report hearing their own native languages. On the assumption of two hearers with distinct native tongues, hearing in each one’s own language precludes one uniform language as heard. The claim concerns what each hears and leaves the mechanism open. -/
theorem language (gathered : Talmud.Person → Catalog.Entry → Prop)
    (fromPlace : Catalog.Entry → Prop)
    (native heard : Nat → Nat)
    (meeting : gathered Catalog.judah Catalog.jerusalem)
    (origin : fromPlace Catalog.galilee)
    (report : ∀ h, heard h = native h)
    (different : ∃ a b, native a ≠ native b) :
    gathered Catalog.judah Catalog.jerusalem ∧ fromPlace Catalog.galilee ∧ ¬ ∃ t, ∀ h, heard h = t := by
  obtain ⟨a,b,n⟩ := different
  refine ⟨meeting,origin,?_⟩
  rintro ⟨t,h⟩
  exact n (by rw [←report a,←report b,h,h])

/-! Act.2.8 Act.2.9 Act.2.10 Act.2.11 | libya cyrene judah parthians media elam mesopotamia judea cappadocia pontus asia phrygia pamphylia egypt rome caphtor arabia | Why does counting every entry in the Pentecost list overstate the number of independent origins?
The first line has eight people or place designations. In the next, Cyrene locates the part of Libya and is kept in the same slot. The list ends with Cretes and Arabians. Reckoning the visitors from Rome once and the two descriptions Jews and proselytes separately from geography gives fifteen slots. This is one segmentation of the sentence, without a claim that there were exactly fifteen languages. -/
theorem origins (aboutPlace : Catalog.Entry → Catalog.Entry → Prop)
    (describes : Talmud.Person → Prop)
    (location : aboutPlace Catalog.libya Catalog.cyrene)
    (group : describes Catalog.judah) :
    let origins := [Catalog.parthians,Catalog.media,Catalog.elam,Catalog.mesopotamia,Catalog.judea,Catalog.cappadocia,Catalog.pontus,Catalog.asia,Catalog.phrygia,Catalog.pamphylia,Catalog.egypt,Catalog.libya,Catalog.rome,Catalog.caphtor,Catalog.arabia]
  origins.length = 15 ∧ origins.Nodup ∧ Catalog.cyrene ∉ origins ∧ aboutPlace Catalog.libya Catalog.cyrene ∧ describes Catalog.judah := by
  exact ⟨rfl,by decide,by decide,location,group⟩

/-! Act.2.12 Act.2.13 Act.2.14 Act.2.15 Act.2.16 Act.1.26 | peter judea jerusalem judah joel-h3100t | What premise about the hour does Peter’s reply to the mockers require?
Peter stands with the eleven, addresses the men of Judea and the inhabitants of Jerusalem and appeals to the third hour. A clock reading alone would not refute drunkenness. If the proposed explanation requires a later hour, the reported hour excludes it. Peter then introduces Joel’s alternative account. -/
theorem thirdHour (addresses : Talmud.Person → Catalog.Entry → Prop)
    (hearers : Talmud.Person → Prop)
    (quotes : Talmud.Person → Talmud.Person → Prop)
    (hour : Nat)
    (drunk : Prop)
    (audience : addresses Catalog.peter Catalog.judea ∧ addresses Catalog.peter Catalog.jerusalem ∧ hearers Catalog.judah)
    (next : quotes Catalog.peter Catalog.«joel-h3100t»)
    (time : hour = 3)
    (assumption : drunk → 3 < hour) :
    addresses Catalog.peter Catalog.judea ∧ addresses Catalog.peter Catalog.jerusalem ∧ hearers Catalog.judah ∧ quotes Catalog.peter Catalog.«joel-h3100t» ∧ ¬ drunk := by
  grind

/-! Act.2.16 Act.2.17 Act.2.18 Act.2.19 Act.2.20 Act.2.21 Jol.2.28 Jol.2.29 Jol.2.30 Jol.2.31 Jol.2.32 | joel-h3100t | What changes in the order of visions and dreams when Peter quotes Joel?
The two accounts assign visions to young men and dreams to old men. Joel names the old first after the sons and daughters. Acts reverses that order. The signs and the promise to those calling on the Lord follow. The two ordered pairs still describe the same assignments. -/
theorem prophecy (source : Talmud.Person → Prop)
    (cited : source Catalog.«joel-h3100t») :
    let inJoel := [("old","dreams"),("young","visions")]
  let inActs := [("young","visions"),("old","dreams")]
  source Catalog.«joel-h3100t» ∧ inJoel ≠ inActs ∧ inJoel.reverse = inActs := by
  exact ⟨cited,by decide,rfl⟩

/-! Act.2.22 Act.2.23 Act.2.24 Act.2.32 | peter israel jesus nazareth | What continuity does the demonstration to Israel require?
Peter names Jesus of Nazareth, recalls the signs and speaks of the one handed over and killed. He identifies the one raised with the same person and says the group are witnesses. The argument needs a common subject across those events. Separate reports with unrelated subjects would not suffice. -/
theorem samePerson (addresses : Talmud.Person → Talmud.Person → Prop)
    (town : Talmud.Person → Catalog.Entry)
    (signs killed raised : Talmud.Person → Prop)
    (hearers : addresses Catalog.peter Catalog.israel)
    (name : town Catalog.jesus = Catalog.nazareth)
    (account : signs Catalog.jesus ∧ killed Catalog.jesus ∧ raised Catalog.jesus) :
    addresses Catalog.peter Catalog.israel ∧ ∃ p, town p = Catalog.nazareth ∧ signs p ∧ killed p ∧ raised p := by
  exact ⟨hearers,_,name,account⟩

/-! Act.2.25 Act.2.26 Act.2.27 Act.2.28 Act.2.29 Act.2.30 Act.2.31 Psa.15.8 Psa.15.9 Psa.15.10 Psa.15.11 | david jesus | How does the appeal to David’s tomb affect the application of the psalm?
The words Peter quotes include hope for the flesh and the promise against corruption. He points to David’s burial and treats David as a prophet speaking of Christ. If the person described is free from corruption and David underwent it, the speaker cannot be the sole referent on that reading. -/
theorem speaker (saysOf : Talmud.Person → Talmud.Person → Prop)
    (corrupted : Talmud.Person → Prop)
    (prophecy : saysOf Catalog.david Catalog.jesus)
    (burial : corrupted Catalog.david)
    (promise : ¬ corrupted Catalog.jesus) : ∃ p, saysOf Catalog.david p ∧ p ≠ Catalog.david := by
  exact ⟨_,prophecy,fun e => promise (e.symm ▸ burial)⟩

/-! Act.2.32 Act.2.33 Act.2.34 Act.2.35 Act.2.36 Psa.109.1 | peter israel david jesus | Which second contrast concerning David supports Peter’s conclusion?
The appeal to witnesses of the resurrection leads to the gift now seen and heard. Peter adds that David did not ascend and quotes the invitation to sit at the right hand. If the exalted person ascended, the invitation is applied beyond David himself. The conclusion is addressed to the house of Israel. -/
theorem rightHand (announces : Talmud.Person → Talmud.Person → Prop)
    (ascended exalted : Talmud.Person → Prop)
    (word : announces Catalog.peter Catalog.israel)
    (contrast : ¬ ascended Catalog.david)
    (test : ∀ p, exalted p → ascended p)
    (claim : exalted Catalog.jesus) :
    announces Catalog.peter Catalog.israel ∧ ¬ exalted Catalog.david ∧ ascended Catalog.jesus := by
  grind

/-! Act.2.37 Act.2.38 Act.2.39 Act.2.40 Act.2.41 | peter jesus | Which recipients are actually counted after the appeal to be baptized?
Peter answers the question about what to do with repentance and baptism in the name of Jesus. The promise extends to children and people far off whom the Lord calls. Those receiving the word are baptized. The approximate three thousand are additions on that day. The wider promise is not a census of that group. -/
theorem baptism (preaches : Talmud.Person → Talmud.Person → Prop)
    (receives baptized added : Nat → Prop)
    (speech : preaches Catalog.peter Catalog.jesus)
    (response : ∀ p, receives p → baptized p)
    (counted : ∀ p, added p → receives p) :
    preaches Catalog.peter Catalog.jesus ∧ ¬ ∃ p, added p ∧ ¬ baptized p := by
  grind

/-! Act.2.42 Act.2.43 Act.2.44 Act.2.45 Act.2.46 Act.2.47 | jerusalem | Does distributing in common require equal quantities for everyone?
Teaching, breaking bread, prayer and signs at Jerusalem accompany common possession. Distribution is described in terms of need. Under the simple interpretation that each share meets the corresponding need exactly, two unequal needs yield unequal quantities. Continued additions to the group do not impose equal allocations. -/
theorem sharing (signs : Catalog.Entry → Prop)
    (need share : Nat → Nat)
    (city : signs Catalog.jerusalem)
    (rule : ∀ p, share p = need p) :
    signs Catalog.jerusalem ∧ ∀ a b, need a < need b → share a < share b := by
  exact ⟨city,fun a b h => by rw [rule,rule]; exact h⟩

end Bible.ActsLanguages
