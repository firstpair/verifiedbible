import Bible.Catalog

namespace Bible.SongWitnesses

/-! Sng.1.1 Sng.1.4 | solomon | Where does the Hebrew heading place Solomon in relation to the first spoken line?
The name at the first address is supplied by the Hebrew title. The opening English line about the kiss corresponds to Hebrew 1:2. Douay names Solomon explicitly in the image of the curtains at 1:4. The title alone does not settle who is speaking. -/
theorem title :
    let opening : List (String × Option Talmud.Person × Nat) := [("לִשְׁלֹמֹֽה",some Catalog.solomon,1),("יִשָּׁקֵ֙נִי֙",none,2)]
    let english : List (String × Option Talmud.Person × Nat) := [("kiss of his mouth",none,1),("curtains of Solomon",some Catalog.solomon,4)]
    (opening ++ english).filterMap (fun x => x.2.1.map (fun p => (p,x.2.2))) = [(Catalog.solomon,1),(Catalog.solomon,4)] ∧
    (opening.drop 1).map (fun x => x.2.1) = (english.take 1).map (fun x => x.2.1) := by
  decide

/-! Sng.3.9 Sng.3.10 Sng.3.11 Sng.4.4 | jerusalem solomon david | Can the king in the wedding procession be read off the name of the tower?
The invitation to the daughters of Sion names Solomon in his crown. The later comparison with a thousand bucklers names David’s tower. The two royal names have different functions in the poem. -/
theorem crown (invites : Catalog.Entry → Talmud.Person → Prop)
    (namedFor : Talmud.Person)
    (seen : Talmud.Person)
    (call : invites Catalog.jerusalem Catalog.solomon)
    (crown : seen = Catalog.solomon)
    (tower : namedFor = Catalog.david) : invites Catalog.jerusalem seen ∧ seen ≠ namedFor := by
  rw [crown,tower]
  exact ⟨call,by decide⟩

/-! Sng.4.11 Sng.4.14 Sng.4.15 | lebanon | Do all five texts name the mountain region in both the scent and the water comparisons?
In English, Latin and Italian the garments smell of frankincense. The Russian and Hebrew comparison names Lebanon. All five locate the running water at Lebanon. The aligned lists follow that language order. -/
theorem scentAndSpring :
    let scent : List (String × Option Catalog.Entry) := [("frankincense",none),("thuris",none),("d'incenso",none),("Ливана",some Catalog.lebanon),("לְבָנֽוֹן",some Catalog.lebanon)]
    let water := [("from Libanus",Catalog.lebanon),("de Libano",Catalog.lebanon),("dal Libano",Catalog.lebanon),("с Ливана",Catalog.lebanon),("מִן־לְבָנֽוֹן",Catalog.lebanon)]
    (water.map Prod.snd).eraseDups = [Catalog.lebanon] ∧
    ((scent.zip water).filter (fun row => row.1.2 == some row.2.2)).map (fun row => row.1.1) = ["Ливана","לְבָנֽוֹן"] := by
  decide

/-! Sng.6.11 Sng.6.12 Sng.7.1 | shulammites | How many calls to return precede the question about the Sulamitess?
Four commands in Douay 6:12 precede the question at 7:1. The corresponding Russian and Hebrew verse combines the call and the question. In both divisions the woman addressed in the calls is the subject of the question. -/
theorem acrossChapters :
    let western := [((6,12),Catalog.shulammites,4),((7,1),Catalog.shulammites,0)]
    let eastern := [((7,1),Catalog.shulammites,4),((7,1),Catalog.shulammites,0)]
    western.map Prod.snd = eastern.map Prod.snd ∧ (western.map Prod.fst).Nodup ∧
    (eastern.map Prod.fst).eraseDups = [(7,1)] ∧ (eastern.map (fun x => x.2.2)).sum = 4 := by
  decide

end Bible.SongWitnesses
