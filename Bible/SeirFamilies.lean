import Bible.Catalog

namespace Bible.SeirFamilies

/-! Gen.36.1 Gen.36.2 Gen.36.3 Gen.36.4 Gen.36.5 Gen.36.10 Gen.36.14 Gen.36.18 Gen.36.24 Gen.36.25 | reuel esau mahalath ishmael oholibamah anah zibeon hivites | How are Rahuel and Oolibama located in the register?
Rahuel belongs to the line of Esau and the daughter of Ismael. Oolibama belongs to another branch, traced to Ana and Sebeon the Hevite. Use the next generation only for the parent relation. The wording about Ana differs between the notices. -/
theorem lines (parents : Talmud.Person → Talmud.Person × Talmud.Person)
    (child : parents Catalog.reuel = (Catalog.esau,Catalog.mahalath))
    (parent : Talmud.Person → Talmud.Person)
    (a : parent Catalog.mahalath = Catalog.ishmael)
    (b : parent Catalog.oholibamah = Catalog.anah)
    (c : parent Catalog.anah = Catalog.zibeon)
    (people : Talmud.Person → Catalog.Entry)
    (group : people Catalog.zibeon = Catalog.hivites) :
    parent (parents Catalog.reuel).2 ≠ parent (parent Catalog.oholibamah) ∧ people (parent (parent Catalog.oholibamah)) = Catalog.hivites := by
  rw [child]
  simp only [a,b,c,group]
  decide

/-! Gen.36.20 Gen.36.21 Gen.36.22 Gen.36.23 Gen.36.24 Gen.36.25 Gen.36.29 Gen.36.30 | esau edom seir horites seir-h8165b lotan shobal zibeon ana-seir dishon ezer dishan hori hemam timna | What distinguishes the Horites of Seir from Hori himself?
The list of local dukes names Lotan in Seir, in the land of Edom. Hori and Heman belong to his sons. Thamna is his sister. Keep the phrase about Esau’s country separate from the seven family names in the list of sons of Seir. -/
theorem elders (land : Talmud.Person → Catalog.Entry)
    (country : land Catalog.esau = Catalog.edom)
    (people : Catalog.Entry → Catalog.Entry)
    (residents : people Catalog.seir = Catalog.horites)
    (sons : Talmud.Person → List Talmud.Person)
    (elders : sons Catalog.«seir-h8165b» = [Catalog.lotan,Catalog.shobal,Catalog.zibeon,Catalog.«ana-seir»,Catalog.dishon,Catalog.ezer,Catalog.dishan])
    (children : sons Catalog.lotan = [Catalog.hori,Catalog.hemam])
    (sister : Talmud.Person → Talmud.Person)
    (woman : sister Catalog.lotan = Catalog.timna) :
    land Catalog.esau = Catalog.edom ∧ people Catalog.seir = Catalog.horites ∧ Catalog.lotan ∈ sons Catalog.«seir-h8165b» ∧
    Catalog.hori ∉ sons Catalog.«seir-h8165b» ∧ Catalog.hori ∈ sons Catalog.lotan ∧ sister Catalog.lotan ∉ sons Catalog.lotan := by
  rw [elders,children,woman]
  exact ⟨country,residents,by decide,by decide,by decide,by decide⟩

/-! Gen.36.20 Gen.36.21 Gen.36.22 Gen.36.23 Gen.36.24 Gen.36.25 Gen.36.26 Gen.36.27 Gen.36.28 Gen.36.29 Gen.36.30 | zibeon aiah-h0345g anah dishon-h1787h oholibamah ana-seir dishon | Which Ana finds the waters in the wilderness?
The finder is introduced among the children of Sebeon. At that point the passage calls Sebeon his father. A son Dison and a daughter Oolibama follow. The register keeps Dison the son of Seir apart from this Dison. The spelling of the duke Ana in verse 29 remains open. -/
theorem spring (children : Talmud.Person → List Talmud.Person)
    (first : children Catalog.zibeon = [Catalog.«aiah-h0345g»,Catalog.anah])
    (next : children Catalog.anah = [Catalog.«dishon-h1787h»,Catalog.oholibamah])
    (finder : Talmud.Person)
    (name : finder = Catalog.anah) :
    finder ∈ children Catalog.zibeon ∧ finder ≠ Catalog.«ana-seir» ∧ Catalog.dishon ∉ children finder ∧
    Catalog.«dishon-h1787h» ∈ children finder ∧ Catalog.oholibamah ∈ children finder := by
  rw [name,first,next]
  decide

/-! Gen.36.22 Gen.36.23 Gen.36.24 Gen.36.25 Gen.36.26 Gen.36.27 Gen.36.28 | shobal alvan manahath ebal shepho onam-h0208g dishon hemdan eshban ithran-h3506g cheran ezer bilhan zaavan akan dishan uz-h5780i aran | How many names follow under the other four branches of Seir?
Read the sons of Sobal, Dison, Eser and Disan in their four groups. These are branch subtotals. The children of Lotan, Sebeon and Ana are treated separately. The order of the last two fathers is significant for Aram. -/
theorem families (sons : Talmud.Person → List Talmud.Person)
    (a : sons Catalog.shobal = [Catalog.alvan,Catalog.manahath,Catalog.ebal,Catalog.shepho,Catalog.«onam-h0208g»])
    (b : sons Catalog.dishon = [Catalog.hemdan,Catalog.eshban,Catalog.«ithran-h3506g»,Catalog.cheran])
    (c : sons Catalog.ezer = [Catalog.bilhan,Catalog.zaavan,Catalog.akan])
    (d : sons Catalog.dishan = [Catalog.«uz-h5780i»,Catalog.aran]) :
    let group := sons Catalog.shobal ++ sons Catalog.dishon ++ sons Catalog.ezer ++ sons Catalog.dishan
    group.Nodup ∧ group.length = 5 + 4 + 3 + 2 ∧ Catalog.aran ∉ sons Catalog.dishon ∧ Catalog.aran ∈ sons Catalog.dishan := by
  rw [a,b,c,d]
  decide

/-! Gen.36.31 Gen.36.32 Gen.36.33 Gen.36.34 Gen.36.35 Gen.36.36 Gen.36.37 Gen.36.38 Gen.36.39 | bela-h1106g beor-h1160g jobab zerah-h2226h hadad-h1908g bedad dinhabah bozrah avith hadad-h1908h pau husham teman midian moab | Which Adad is linked with the defeat of Madian in Moab?
The fourth ruler is the son of Badad and his city is Avith. The final king is based at Phau. Read the father, place and battle notices beside Bela, Jobab and Husam. The two rulers occupy distinct places in the succession. -/
theorem courts (father : Talmud.Person → Talmud.Person)
    (a : father Catalog.«bela-h1106g» = Catalog.«beor-h1160g»)
    (b : father Catalog.jobab = Catalog.«zerah-h2226h»)
    (c : father Catalog.«hadad-h1908g» = Catalog.bedad)
    (places : Talmud.Person → Catalog.Entry)
    (one : places Catalog.«bela-h1106g» = Catalog.dinhabah)
    (two : places Catalog.jobab = Catalog.bozrah)
    (four : places Catalog.«hadad-h1908g» = Catalog.avith)
    (eight : places Catalog.«hadad-h1908h» = Catalog.pau)
    (district : Talmud.Person → Talmud.Person)
    (third : district Catalog.husham = Catalog.teman)
    (victory : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (report : victory Catalog.«hadad-h1908g» Catalog.midian Catalog.moab) :
    [father Catalog.«bela-h1106g»,father Catalog.jobab,father Catalog.«hadad-h1908g»].Nodup ∧ district Catalog.husham = Catalog.teman ∧
    [places Catalog.«bela-h1106g»,places Catalog.jobab,places Catalog.«hadad-h1908g»,places Catalog.«hadad-h1908h»].Nodup ∧
    ∃ p, father p = Catalog.bedad ∧ p ≠ Catalog.«hadad-h1908h» ∧ victory p Catalog.midian Catalog.moab := by
  rw [a,b,c,one,two,four,eight]
  exact ⟨by decide,third,by decide,⟨_,c,by decide,report⟩⟩

end Bible.SeirFamilies
