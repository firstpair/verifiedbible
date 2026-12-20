import Bible.Catalog

namespace Bible.GenesisPlains

/-! Gen.9.18 Gen.9.19 Gen.10.1 Gen.10.21 Gen.10.22 Gen.10.23 | shem noah japheth ham | What does the description of Sem tell us about Japheth?
The kinship in the opening of Sem’s register can be read back against the three brothers named after the flood. This conclusion about shared parentage needs no decision about which brother was older. -/
theorem brothers (father : Talmud.Person → Talmud.Person)
    (one : father Catalog.shem = Catalog.noah)
    (two : father Catalog.japheth = Catalog.noah)
    (three : father Catalog.ham = Catalog.noah) :
    father Catalog.shem = father Catalog.japheth ∧ ∃ p, p ∉ [Catalog.shem,Catalog.japheth] ∧ father p = father Catalog.shem := by
  rw [one,two]
  exact ⟨rfl,⟨_,by decide,three⟩⟩

/-! Gen.13.8 Gen.13.9 Gen.13.10 Gen.13.11 Gen.13.12 Gen.13.13 Gen.14.12 Gen.19.22 Gen.19.23 Gen.19.24 Gen.19.25 | jordan egypt zoar lot sodom abraham canaan gomorrah | Does the comparison with Egypt put Lot in Egypt?
The watered plain around the Jordan is compared with Egypt on the way to Segor. Lot takes the Jordan region and settles in Sodom. The comparison does not put either household in Egypt. The cities later overthrown include the one in which Lot is taken. -/
theorem choice (choice home : Talmud.Person → Catalog.Entry)
    (comparison : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (image : comparison Catalog.jordan = (Catalog.egypt,Catalog.zoar))
    (first : choice Catalog.lot = Catalog.jordan)
    (stay : home Catalog.lot = Catalog.sodom)
    (other : home Catalog.abraham = Catalog.canaan) :
    home Catalog.lot ∈ [Catalog.sodom,Catalog.gomorrah] ∧ (comparison (choice Catalog.lot)).1 ∉ [home Catalog.abraham,home Catalog.lot] ∧ home Catalog.lot ≠ home Catalog.abraham := by
  rw [first,image,stay,other]
  decide

/-! Gen.14.5 Gen.14.6 Gen.14.7 Gen.14.8 | chedorlaomer seir el-paran kadesh engedi siddim-valley horites amalek amorites | What comes between the first conquests and the battle in the valley?
The campaign passes the Horites at Seir and runs to Elpharan, then turns to the spring of Cades. The next targets are the country of Amalec and the Amorrhites at Asasonthamar. Compare the two sides of the turn. -/
theorem turn (way : Talmud.Person → List Catalog.Entry)
    (route : way Catalog.chedorlaomer = [Catalog.seir,Catalog.«el-paran»,Catalog.kadesh,Catalog.engedi,Catalog.«siddim-valley»])
    (targets : Catalog.Entry → List Catalog.Entry)
    (south : targets Catalog.seir = [Catalog.horites])
    (returning : targets Catalog.kadesh = [Catalog.amalek,Catalog.amorites]) :
    (way Catalog.chedorlaomer).drop 2 = [Catalog.kadesh,Catalog.engedi,Catalog.«siddim-valley»] ∧
    ((targets Catalog.seir) ++ (targets Catalog.kadesh)).Nodup ∧ (targets Catalog.seir).length < (targets Catalog.kadesh).length := by
  rw [route,south,returning]
  decide

/-! Gen.14.12 Gen.14.13 Gen.14.14 Gen.14.24 | abraham mamre hebrews mamre-h4471h amorites eshcol aner father-of-mamre lot | Why is Mambre indexed twice at the news of Lot’s capture?
Abram the Hebrew lives at Mambre. The Amorrhite ally Mambre is a brother of Escol and Aner. In the family reconstruction the brothers share an unnamed father. This assumption supplies a parent for the index without adding a fourth ally to the shares. -/
theorem alliance (group : Talmud.Person → Catalog.Entry)
    (home : Talmud.Person → Catalog.Entry)
    (father : Talmud.Person → Talmud.Person)
    (whereabouts : home Catalog.abraham = Catalog.mamre)
    (one : group Catalog.abraham = Catalog.hebrews)
    (two : group Catalog.«mamre-h4471h» = Catalog.amorites)
    (kin : ∀ p ∈ [Catalog.«mamre-h4471h»,Catalog.eshcol,Catalog.aner], father p = Catalog.«father-of-mamre») :
    let allies := [Catalog.«mamre-h4471h»,Catalog.eshcol,Catalog.aner]
    home Catalog.abraham = Catalog.mamre ∧ group Catalog.abraham ≠ group Catalog.«mamre-h4471h» ∧
    father Catalog.aner = father Catalog.eshcol ∧ father Catalog.«mamre-h4471h» ∉ allies ∧ Catalog.lot ∉ allies := by
  rw [one,two,kin Catalog.aner (by decide),kin Catalog.eshcol (by decide),kin Catalog.«mamre-h4471h» (by decide)]
  exact ⟨whereabouts,by decide,rfl,by decide,by decide⟩

/-! Gen.14.16 Gen.14.17 Gen.14.18 | abraham sodom chedorlaomer shaveh king-s-valley | Does the king’s vale add another meeting to the return journey?
After the defeat of Chodorlahomor, the king of Sodom goes out to meet Abram. Save and the king’s vale are the two descriptions of that meeting place in this verse. The identification is local to this account. -/
theorem meeting (meeting : Talmud.Person → Catalog.Entry → Talmud.Person → Catalog.Entry)
    (here : meeting Catalog.abraham Catalog.sodom Catalog.chedorlaomer = Catalog.shaveh)
    (also : Catalog.Entry → Catalog.Entry)
    (alias : also Catalog.shaveh = Catalog.«king-s-valley») :
    let place := meeting Catalog.abraham Catalog.sodom Catalog.chedorlaomer
    also place = Catalog.«king-s-valley» ∧ place ≠ also place := by
  rw [here]
  exact ⟨alias,by rw [alias]; decide⟩

/-! Gen.16.6 Gen.16.7 Gen.16.8 Gen.16.9 Gen.16.10 Gen.16.11 Gen.16.12 Gen.16.13 Gen.16.14 Gen.24.62 Gen.25.11 | hagar beer-lahai-roi shur kadesh bered-h1260g isaac | How is the place of Agar’s encounter located?
The spring on the road to Sur is identified by the well between Cades and Barad. Compare that well with Isaac’s later dwelling. Neither endpoint of the description is the well itself. -/
theorem well (place : Talmud.Person → Catalog.Entry)
    (road : Catalog.Entry → Catalog.Entry)
    (between : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (spring : place Catalog.hagar = Catalog.«beer-lahai-roi»)
    (way : road Catalog.«beer-lahai-roi» = Catalog.shur)
    (bounds : between Catalog.«beer-lahai-roi» = (Catalog.kadesh,Catalog.«bered-h1260g»))
    (abode : place Catalog.isaac = Catalog.«beer-lahai-roi») :
    place Catalog.hagar = place Catalog.isaac ∧ road (place Catalog.hagar) = Catalog.shur ∧
    place Catalog.isaac ∉ [(between (place Catalog.hagar)).1,(between (place Catalog.hagar)).2] := by
  rw [spring,abode,bounds]
  exact ⟨rfl,way,by decide⟩

end Bible.GenesisPlains
