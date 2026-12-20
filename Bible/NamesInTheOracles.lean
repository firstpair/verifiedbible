import Bible.Catalog

namespace Bible.NamesInTheOracles

/-! Jer.2.8 Jer.2.23 Jer.7.9 Jer.9.14 Jer.11.13 Jer.11.17 Jer.32.29 | baal jerusalem | What evidence does the challenge in the valley invite the hearer to test?
The denial concerns following Baalim. The charges name inherited practice, offerings, altars as numerous as the streets of Jerusalem and rites on the roofs. A single recorded offering contradicts a denial covering all acts, even if the number of streets is unknown. -/
theorem denial (streets : Catalog.Entry → Nat)
    (altars : Catalog.Entry → Nat)
    (offered follows : Catalog.Entry → Prop)
    (count : altars Catalog.baal = streets Catalog.jerusalem)
    (roofs : offered Catalog.baal)
    (criterion : ∀ k, offered k → follows k) :
    altars Catalog.baal = streets Catalog.jerusalem ∧ ¬ (∀ k, ¬ follows k) := by
  exact ⟨count,fun denial => denial _ (criterion _ roofs)⟩

/-! Jer.2.8 Jer.12.16 Jer.23.13 Jer.23.27 | baal lord | Is the practice taught in the past the one required for the offered restoration?
The prophets of Samaria are accused of speaking by Baal, and dreams are compared with the earlier forgetting. The invitation in chapter 12 reverses the direction of teaching and changes the name invoked in the oath. -/
theorem oaths (old newName : Catalog.Entry)
    (before : old = Catalog.baal)
    (afterwards : newName = Catalog.lord)
    (taught : Catalog.Entry → Prop)
    (restored : Prop)
    (promise : taught newName → restored) :
    old ≠ newName ∧ (taught Catalog.lord → restored) := by
  rw [before,afterwards]
  rw [afterwards] at promise
  exact ⟨by decide,promise⟩

/-! Hos.2.8 Hos.2.13 Hos.2.17 Hos.11.2 Hos.13.1 Zep.1.4 Zep.1.5 | baal molech | Why does a later removal of the name leave room for the charges about earlier worship?
Hosea describes the use of the gifts, the burning of incense and the offering of sacrifices, then speaks of removing the names of Baalim. Sophonias also couples removal of Baal with a charge concerning divided allegiance and oaths by Melchom. The statements belong to different times. -/
theorem remembered (earlier later : Catalog.Entry → Prop)
    (incense : earlier Catalog.baal)
    (oath : earlier Catalog.molech)
    (removal : ¬ later Catalog.baal) :
    earlier Catalog.molech ∧ ¬ (∀ k, earlier k → later k) := by
  exact ⟨oath,fun h => removal (h _ incense)⟩

/-! Hos.10.14 | baal salmana-hosea shalmaneser | Does the printed reference to the house that judged Baal place Salmana on the same side of the attack in both readings?
In Douay the house that judged Baal destroys Salmana. The Russian clause gives Salman as the attacker at Beth-arbel. Recording the position of the name in each comparison preserves the reversal without assuming a historical identification. -/
theorem victim (victim : Talmud.Person → Bool)
    (targetOfHouse : Catalog.Entry → Talmud.Person)
    (douay : targetOfHouse Catalog.baal = Catalog.«salmana-hosea»)
    (struck : victim Catalog.«salmana-hosea» = true)
    (attacker : victim Catalog.shalmaneser = false) :
    victim (targetOfHouse Catalog.baal) ≠ victim Catalog.shalmaneser := by
  rw [douay,struck,attacker]
  decide

/-! Jer.48.7 Jer.48.46 Num.21.29 Jdg.11.24 | chemosh moab | Which part of the earlier lament about Chamos recurs in the judgment on Moab?
Numbers speaks of sons in flight and daughters in captivity. Jeremias includes both among the captives and also names the captivity of Chamos with priests and princes. Jephte’s argument about possession is distinct from the lists of captives. -/
theorem chamos :
    let early := (Catalog.chemosh,Catalog.moab,["daughters"])
    let late := (Catalog.chemosh,Catalog.moab,["sons","daughters"])
    early.1 = late.1 ∧ early.2.1 = late.2.1 ∧
    (late.2.2.filter fun s => decide (s ∉ early.2.2)) = ["sons"] := by
  decide

/-! Jer.49.1 Jer.49.3 Amo.1.15 1Ch.20.2 | molech | Which companions in the captivity of Melchom occur in both prophecies?
Jeremias first questions the occupation of Gad, then names priests and princes. Amos names princes. The Douay heading Melchom also occurs with the crown taken by David. A shared spelling does not decide whether every passage intends the same bearer. -/
theorem melchom :
    let reports := [(Catalog.molech,["priests","princes"]),(Catalog.molech,["princes"])]
    let common := ["priests","princes"].filter fun s => reports.all fun t => decide (s ∈ t.2)
    common = ["princes"] ∧ (reports.map Prod.fst).eraseDups = [Catalog.molech] := by
  decide

/-! Jer.51.44 Dan.14.27 | babylon bel | Do the oracle and the accusation in Babylon have the same object?
Jeremias threatens to bring out what Bel has swallowed. The crowd in Daniel accuses the king of destroying Bel and killing the dragon. Agreement on the name of the idol supplies no second reference to the dragon in the oracle. -/
theorem bel (oracle accusation : Catalog.Entry → Catalog.Entry)
    (threat : oracle Catalog.babylon = Catalog.bel)
    (charge : accusation Catalog.babylon = Catalog.bel) :
    ∃ idol, oracle Catalog.babylon = idol ∧ accusation Catalog.babylon = idol ∧ idol ≠ Catalog.babylon := by
  exact ⟨_,threat,charge,by decide⟩

/-! Amo.5.26 Act.7.43 | sikkuth kiyyun molech rephan | Which parts of the carried images are preserved in the speech of Stephen?
The STEP terms at Amos 5:26 are Sikkuth and Kiyyun. In the English reading of Acts the tabernacle and the star are associated with Moloch and Rempham. Pairing by the two descriptions leaves the four catalog identifiers distinct. -/
theorem tabernacleAndStar :
    let source := [("tabernacle",Catalog.sikkuth),("star",Catalog.kiyyun)]
    let speech := [("tabernacle",Catalog.molech),("star",Catalog.rephan)]
    source.map Prod.fst = speech.map Prod.fst ∧
    ((source ++ speech).map Prod.snd).Nodup := by
  decide

/-! Isa.65.11 | fortune destiny | How many separate items does the source distinguish in the table and the drink offering?
The Hebrew line has Gad and Meni. STEP uses Fortune and Destiny. Douay names fortune and mentions the libation without a second proper name. The two clause positions survive when one name is left implicit. -/
theorem table :
    let source := [("table",some Catalog.fortune),("drink",some Catalog.destiny)]
    let english := [("table",some Catalog.fortune),("drink",none)]
    source.map Prod.fst = english.map Prod.fst ∧
    source.filterMap Prod.snd = [Catalog.fortune,Catalog.destiny] ∧ english.filterMap Prod.snd = [Catalog.fortune] := by
  decide

/-! Jer.46.25 Nam.3.8 | alexandria thebes amon-h0528 | Which difference remains when the names in the two passages about Egypt are aligned?
Both English passages say Alexandria. The source index at both locations includes Amon and Thebes. Nahum’s image of surrounding waters cannot by itself erase the difference between the city names. -/
theorem rivers (english source : Bool → Catalog.Entry)
    (douay : ∀ b, english b = Catalog.alexandria)
    (place : ∀ b, source b = Catalog.thebes)
    (also : Catalog.Entry → Catalog.Entry → Prop)
    (name : also Catalog.thebes Catalog.«amon-h0528») :
    ∀ b, also (source b) Catalog.«amon-h0528» ∧ source b ≠ english b := by
  intro b
  rw [place,douay]
  exact ⟨name,by decide⟩

/-! 1Sa.31.10 | ashtaroth-h6252g beth-ashtoreth beth-shean | Where does the account place the armour and the body of Saul?
The armour is in the temple of Astaroth and the body is on the wall at Bethsan. Giving the sanctuary and the town their own entries keeps the two statements separate. -/
theorem separated (shrineOf : Catalog.Entry → Catalog.Entry)
    (armour body : Catalog.Entry)
    (temple : shrineOf Catalog.«ashtaroth-h6252g» = Catalog.«beth-ashtoreth»)
    (arms : armour = shrineOf Catalog.«ashtaroth-h6252g»)
    (wall : body = Catalog.«beth-shean») : armour ≠ body := by
  rw [arms,temple,wall]
  decide

/-! Psa.52.1 Psa.87.1 | david mahalath-h4257 maskil heman-h1968g | Which two terms recur in the two musical headings, despite the change in the person named?
The English Maeleth and Maheleth point to the same term. Both headings have the term for understanding as well. The first attributes the psalm to David, the other names Eman the Ezrahite. -/
theorem twoHeadings :
    let first := (Catalog.david,[Catalog.«mahalath-h4257»,Catalog.maskil])
    let second := (Catalog.«heman-h1968g»,[Catalog.«mahalath-h4257»,Catalog.maskil])
    first.2 = second.2 ∧ first.2.Nodup ∧ first.1 ≠ second.1 := by
  decide

end Bible.NamesInTheOracles
