import Bible.Catalog

namespace Bible.ActsCyprus

/-! Act.13.1 Act.13.2 Act.13.3 | barnabas antioch lucius cyrene manaen herod simeon-g4826i paul | How many of the named teachers are set apart for this journey?
The Antioch list includes Barnabas, Simon called Niger, Lucius of Cyrene, Manahen the foster brother of Herod the tetrarch, and Saul. The call singles out Barnabas and Saul. Removing those two after the prayer and laying on of hands leaves three of the five named people. The verse allows other teachers too. -/
theorem commission (based origin : Talmud.Person → Catalog.Entry)
    (fosterBrother : Talmud.Person → Talmud.Person → Prop)
    (city : based Catalog.barnabas = Catalog.antioch)
    (fromCyrene : origin Catalog.lucius = Catalog.cyrene)
    (kin : fosterBrother Catalog.manaen Catalog.herod) :
    let teachers := [Catalog.barnabas,Catalog.«simeon-g4826i»,Catalog.lucius,Catalog.manaen,Catalog.paul]
  based Catalog.barnabas = Catalog.antioch ∧ origin Catalog.lucius = Catalog.cyrene ∧ fosterBrother Catalog.manaen Catalog.herod ∧ teachers.Nodup ∧ (teachers.erase Catalog.barnabas).erase Catalog.paul = [Catalog.«simeon-g4826i»,Catalog.lucius,Catalog.manaen] := by
  exact ⟨city,fromCyrene,kin,by decide,by decide⟩

/-! Act.13.4 Act.13.5 Act.13.6 Act.13.13 | barnabas seleucia cyprus paul mark salamis paphos bar-jesus judah perga | What connects the end of the first sailing to the start of the next?
Barnabas and Saul sail from Seleucia to Cyprus and preach in the synagogues at Salamina with John assisting. After traversing the island they encounter Bar-jesu at Paphos. The later sailing starts there. Treating Cyprus as the containing island leaves a route with two sailing legs and a distinct intervening passage across the island. -/
theorem twoSailings (sails : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (helpsAt metAt : Talmud.Person → Catalog.Entry → Prop)
    (island : Catalog.Entry → Catalog.Entry)
    (amongPeopleOf : Talmud.Person → Talmud.Person → Prop)
    (pair : sails Catalog.barnabas Catalog.seleucia Catalog.cyprus ∧ sails Catalog.paul Catalog.seleucia Catalog.cyprus)
    (start : helpsAt Catalog.mark Catalog.salamis)
    (across : island Catalog.salamis = Catalog.cyprus ∧ island Catalog.paphos = Catalog.cyprus)
    (endPoint : metAt Catalog.«bar-jesus» Catalog.paphos ∧ amongPeopleOf Catalog.«bar-jesus» Catalog.judah)
    (next : sails Catalog.paul Catalog.paphos Catalog.perga) :
    sails Catalog.barnabas Catalog.seleucia (island Catalog.salamis) ∧ sails Catalog.paul Catalog.seleucia (island Catalog.paphos) ∧ helpsAt Catalog.mark Catalog.salamis ∧ Catalog.salamis ≠ Catalog.paphos ∧ metAt Catalog.«bar-jesus» Catalog.paphos ∧ amongPeopleOf Catalog.«bar-jesus» Catalog.judah ∧ sails Catalog.paul Catalog.paphos Catalog.perga := by
  rw [across.1,across.2]
  exact ⟨pair.1,pair.2,start,by decide,endPoint.1,endPoint.2,next⟩

/-! Act.13.6 Act.13.7 Act.13.8 Act.13.9 Act.13.10 Act.13.11 Act.13.12 Act.13.21 | bar-jesus paul saul sergius-paulus barnabas | Which names at Paphos can be combined without confusing the speakers?
The magician Bar-jesu is called Elymas. The proconsul Sergius Paulus asks to hear Barnabas and Saul. Saul is also called Paul. Neither the shared form Paul nor the later mention of King Saul identifies the missionary with the proconsul or the king. Four roles remain after resolving the two pairs of names. -/
theorem names (elymas missionarySaul kingSaul : Talmud.Person)
    (invites : Talmud.Person → Talmud.Person → Prop)
    (gloss : elymas = Catalog.«bar-jesus»)
    (otherName : missionarySaul = Catalog.paul)
    (king : kingSaul = Catalog.saul)
    (request : invites Catalog.«sergius-paulus» Catalog.barnabas ∧ invites Catalog.«sergius-paulus» missionarySaul) :
    invites Catalog.«sergius-paulus» Catalog.barnabas ∧ invites Catalog.«sergius-paulus» Catalog.paul ∧ [elymas,missionarySaul,Catalog.«sergius-paulus»,kingSaul].Nodup := by
  subst elymas missionarySaul kingSaul
  exact ⟨request.1,request.2,by decide⟩

/-! Act.13.7 Act.13.8 Act.13.9 Act.13.10 Act.13.11 Act.13.12 | bar-jesus sergius-paulus paul | Is the attempted diversion of the proconsul successful?
Elymas tries to turn the proconsul away from the faith. Paul rebukes him and foretells a temporary blindness. Elymas seeks someone to lead him and the proconsul believes. The stated purpose of the opposition and the outcome therefore diverge. -/
theorem contrary (opposes rebukes : Talmud.Person → Talmud.Person → Prop)
    (needsGuide believes : Talmud.Person → Prop)
    (aim : opposes Catalog.«bar-jesus» Catalog.«sergius-paulus»)
    (word : rebukes Catalog.paul Catalog.«bar-jesus»)
    (events : needsGuide Catalog.«bar-jesus» ∧ believes Catalog.«sergius-paulus») :
    rebukes Catalog.paul Catalog.«bar-jesus» ∧ needsGuide Catalog.«bar-jesus» ∧ ¬ ∀ a b, opposes a b → ¬ believes b := by
  grind

/-! Act.13.1 Act.13.13 Act.13.14 Act.13.15 | paul paphos perga pamphylia antioch-g0490h pisidia mark jerusalem antioch | Does arriving in Antioch after Perge bring Paul back to the sending city?
Paul’s company sails from Paphos to Perge in Pamphylia. John leaves for Jerusalem. The others reach Antioch of Pisidia and enter the synagogue where they receive an invitation after the readings. The first Antioch and this one have distinct keys, so the repeated city name alone cannot complete a circuit. -/
theorem antiochs (leavesFrom goesTo : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (crossing : leavesFrom Catalog.paul = Catalog.paphos ∧ goesTo Catalog.paul = Catalog.perga)
    (place : region Catalog.perga = Catalog.pamphylia ∧ region Catalog.«antioch-g0490h» = Catalog.pisidia)
    (split : goesTo Catalog.mark = Catalog.jerusalem) :
    leavesFrom Catalog.paul = Catalog.paphos ∧ region (goesTo Catalog.paul) = Catalog.pamphylia ∧ goesTo Catalog.mark = Catalog.jerusalem ∧ region Catalog.«antioch-g0490h» = Catalog.pisidia ∧ Catalog.antioch ≠ Catalog.«antioch-g0490h» := by
  rw [crossing.2]
  exact ⟨crossing.1,place.1,split,place.2,by decide⟩

end Bible.ActsCyprus
