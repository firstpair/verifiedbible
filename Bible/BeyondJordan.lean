import Bible.Catalog
import Bible.Itinerary
import VerifiedTalmud.BeyondTheJordanAndOnward
import VerifiedTalmud.TeacherExileAcademy
import VerifiedTalmud.ZebulunAndTheHiddenTreasures

namespace Bible.BeyondJordan

open Talmud

/-! Deu.2.36 Deu.2.37 Deu.3.8 Deu.3.12 Deu.3.16 Deu.4.46 Deu.4.47 Deu.4.48 Deu.4.49 | aroer arnon ammon jabbok jordan hermon-mount gilead | How can every town have fallen while Ammon was left alone?
The account limits the claim to the permitted region. Aroer lies by the Arnon. Galaad lies within the description while the Jeboc marks the Ammonite boundary. The description of the two kingdoms beyond the Jordan runs from the Arnon northward to Hermon. -/
theorem limits (bank : Catalog.Entry → Catalog.Entry)
    (first : bank Catalog.aroer = Catalog.arnon)
    (other : bank Catalog.ammon = Catalog.jabbok)
    (extent : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (beyond : extent Catalog.jordan = (Catalog.arnon,Catalog.«hermon-mount»))
    (inside taken : Catalog.Entry → Prop)
    (all : ∀ p, inside p → taken p)
    (included : inside Catalog.gilead)
    (except : ¬ taken Catalog.ammon) :
    (extent Catalog.jordan).1 = bank Catalog.aroer ∧ bank Catalog.ammon ≠ bank Catalog.aroer ∧
  taken Catalog.gilead ∧ ¬ inside Catalog.ammon := by
  rw [beyond,first,other]
  exact ⟨rfl,by decide,all _ included,fun h => except (all _ h)⟩

/-! Deu.4.21 Deu.4.22 Deu.4.23 Deu.4.24 Deu.4.25 Deu.4.26 Deu.30.17 Deu.30.18 Deu.30.19 Deu.30.20 | israel jordan | Does permission to cross imply a permanent right to remain?
The people are to cross the Jordan. The later warning allows loss of the land after entry. In the case specified by the warning, crossing cannot entail continued possession. -/
theorem tenure (cross : Talmud.Person → Catalog.Entry → Prop)
    (entry : cross Catalog.israel Catalog.jordan)
    (turns stays : Talmud.Person → Prop)
    (warning : turns Catalog.israel → ¬ stays Catalog.israel)
    (case : turns Catalog.israel) :
    ¬ (cross Catalog.israel Catalog.jordan → stays Catalog.israel) := by
  exact fun claim => warning case (claim entry)

/-! Deu.4.41 Deu.4.42 Deu.4.43 Jos.20.8 | moses jordan reuben tribe-reuben bezer gad tribe-gad ramoth manasseh tribe-manasseh golan gilead bashan | Which three eastern cities correspond to the three divisions?
Moses separates Bosor for Ruben, Ramoth in Galaad for Gad and Golan in Basan for Manasses. The same three names appear in Josue. Check each tribe and each city once and identify the last two regions. -/
theorem refuge (setApart : Talmud.Person → Catalog.Entry → List (Talmud.Person × Catalog.Entry × Catalog.Entry))
    (sites : setApart Catalog.moses Catalog.jordan = [(Catalog.reuben,Catalog.«tribe-reuben»,Catalog.bezer),(Catalog.gad,Catalog.«tribe-gad»,Catalog.ramoth),(Catalog.manasseh,Catalog.«tribe-manasseh»,Catalog.golan)])
    (district : Catalog.Entry → Catalog.Entry)
    (ramoth : district Catalog.ramoth = Catalog.gilead)
    (golan : district Catalog.golan = Catalog.bashan)
    (later : List Catalog.Entry)
    (joshua : later = [Catalog.bezer,Catalog.ramoth,Catalog.golan]) :
    let grants := setApart Catalog.moses Catalog.jordan
  (grants.map fun d => d.2.1).Nodup ∧ (grants.map fun d => d.2.2) = later ∧
  later.Nodup ∧ later.length = 3 ∧ (later.tail.map district) = [Catalog.gilead,Catalog.bashan] := by
  rw [sites,joshua]
  refine ⟨by decide,rfl,by decide,rfl,?_⟩
  change [district Catalog.ramoth,district Catalog.golan] = _
  rw [ramoth,golan]

/-! Deu.4.41 Deu.4.42 Deu.4.43 | bezer ramoth golan | If a teacher goes to one of these cities, when does the school move too?
The text gives refuge to an involuntary killer who bore no prior enmity. The discussion adds the case of a teacher. Restrict the destination to one of the three eastern cities and apply its rule about preserving instruction. -/
theorem teacher (destination : Catalog.Entry)
    (city : destination ∈ [Catalog.bezer,Catalog.ramoth,Catalog.golan])
    (exile : Catalog.Entry → Bool) :
    destination ∈ [Catalog.bezer,Catalog.ramoth,Catalog.golan] ∧ TeacherExileAcademy.academyMoves (exile destination) = true ↔
  exile destination = true := by
  rw [(TeacherExileAcademy.textualCase _).2]
  exact ⟨And.right,fun e => ⟨city,e⟩⟩

/-! Deu.10.6 Deu.10.7 Deu.10.8 Deu.10.9 Num.33.30 Num.33.31 Num.33.32 Num.33.33 Num.33.37 Num.33.38 Num.33.39 | israel bene-jaakan moserah hor-haggidgad jotbathah aaron hor-mount eleazar levi tribe-levi moseroth | Which consecutive stops do the two itineraries share?
Deuteronomy places the notice of Aaron’s death and Eleazar’s succession at Mosera. Numbers gives Hor for the death. Keep both notices and the order printed in each list. The leg from Gadgad to Jetebatha in the land of torrents occurs in both. -/
theorem torrents (route : Talmud.Person → List Catalog.Entry)
    (here : route Catalog.israel = [Catalog.«bene-jaakan»,Catalog.moserah,Catalog.«hor-haggidgad»,Catalog.jotbathah])
    (reports : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (sites : reports Catalog.aaron = (Catalog.moserah,Catalog.«hor-mount»))
    (next : Talmud.Person → Talmud.Person)
    (son : next Catalog.aaron = Catalog.eleazar)
    (appointed : Talmud.Person → Catalog.Entry)
    (tribe : appointed Catalog.levi = Catalog.«tribe-levi») :
    (reports Catalog.aaron).1 ≠ (reports Catalog.aaron).2 ∧ next Catalog.aaron ≠ Catalog.aaron ∧ appointed Catalog.levi = Catalog.«tribe-levi» ∧
  ((route Catalog.israel).drop 2).map (·.slug) = (Itinerary.places.drop 28).take 2 ∧
  (Catalog.«hor-haggidgad».slug,Catalog.jotbathah.slug) ∈ Itinerary.legs ∧
  (Itinerary.places.drop 26).take 2 = [Catalog.moseroth.slug,Catalog.«bene-jaakan».slug] := by
  rw [here,sites,son,tribe]
  decide

/-! Deu.11.29 Deu.11.30 Deu.11.31 Deu.27.11 Deu.27.12 Deu.27.13 Deu.27.14 | jordan canaan arabah gilgal moreh gerizim-mount ebal-mount | Is the crossing of the Jordan sufficient to locate the two mountains?
The directions mention the plain in Chanaan, Galgala and the place indexed as Moreh. Garizim and Hebal are two different mountains. With the crossing granted, Rabbi Yehuda’s reading still requires going farther. -/
theorem further (landmarks : Catalog.Entry → List Catalog.Entry)
    (here : landmarks Catalog.jordan = [Catalog.canaan,Catalog.arabah,Catalog.gilgal,Catalog.moreh])
    (hills : List Catalog.Entry)
    (two : hills = [Catalog.«gerizim-mount»,Catalog.«ebal-mount»])
    (onward : Bool) :
    (landmarks Catalog.jordan).Nodup ∧ hills.Nodup ∧ BeyondTheJordanAndOnward.farSide true onward = true ↔ onward = true := by
  rw [here,two,(BeyondTheJordanAndOnward.consequence true onward).2]
  simp only [true_and]
  exact ⟨fun h => h.2.2,fun h => ⟨by decide,by decide,h⟩⟩

/-! Deu.11.29 Deu.27.11 Deu.27.12 Deu.27.13 Deu.27.14 | jordan gerizim-mount simeon levi judah issachar joseph benjamin ebal-mount reuben gad asher zebulun dan naphtali ephraim manasseh | Do the two mountains account for the twelve sons of Jacob?
After the Jordan crossing six names are given on each side. Levi and Joseph both appear here. Combining the lists yields twelve distinct names with neither Ephraim nor Manasses counted separately. Dan uses the common entry for the tribe and its territory. -/
theorem sides (side : Catalog.Entry → Catalog.Entry → List (Sum Talmud.Person Catalog.Entry))
    (bless : side Catalog.jordan Catalog.«gerizim-mount» = [.inl Catalog.simeon,.inl Catalog.levi,.inl Catalog.judah,.inl Catalog.issachar,.inl Catalog.joseph,.inl Catalog.benjamin])
    (curse : side Catalog.jordan Catalog.«ebal-mount» = [.inl Catalog.reuben,.inl Catalog.gad,.inl Catalog.asher,.inl Catalog.zebulun,.inr Catalog.dan,.inl Catalog.naphtali]) :
    let a := side Catalog.jordan Catalog.«gerizim-mount»
  let b := side Catalog.jordan Catalog.«ebal-mount»
  a.length = 6 ∧ b.length = 6 ∧ (a ++ b).Nodup ∧ (a ++ b).length = 12 ∧
  .inl Catalog.ephraim ∉ a ++ b ∧ .inl Catalog.manasseh ∉ a ++ b := by
  rw [bless,curse]
  decide

/-! Deu.32.48 Deu.32.49 Deu.32.50 Deu.32.51 Deu.32.52 Deu.34.1 Deu.34.2 Deu.34.3 Deu.34.4 Deu.34.5 Num.20.22 Num.20.23 Num.20.24 Num.20.25 Num.20.26 Num.20.27 Num.20.28 Num.20.29 Num.20.30 | aaron hor-mount moses nebo-mount abarim-mountains moab jericho meribah zin canaan israel | Which parts of the final ascent correspond to Aaron’s death?
Moses is directed to Nebo in Abarim opposite Jericho. Aaron ascended Hor. Though the deaths are compared, their two summits are distinct. The reason for the prohibition on entry refers to the waters of contradiction in Sin. Seeing Chanaan and entering it have different conditions. -/
theorem twoSummits (mount : Talmud.Person → Catalog.Entry)
    (a : mount Catalog.aaron = Catalog.«hor-mount»)
    (m : mount Catalog.moses = Catalog.«nebo-mount»)
    (range : Catalog.Entry → Catalog.Entry)
    (abarim : range Catalog.«nebo-mount» = Catalog.«abarim-mountains»)
    (location : Catalog.Entry → Catalog.Entry × Catalog.Entry)
    (facing : location Catalog.«nebo-mount» = (Catalog.moab,Catalog.jericho))
    (cause : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (waters : cause Catalog.moses = (Catalog.meribah,Catalog.zin))
    (sees enters : Talmud.Person → Catalog.Entry → Prop)
    (vision : sees Catalog.moses Catalog.canaan)
    (barred : ¬ enters Catalog.moses Catalog.canaan)
    (grant : enters Catalog.israel Catalog.canaan) :
    mount Catalog.moses ≠ mount Catalog.aaron ∧ range (mount Catalog.moses) = Catalog.«abarim-mountains» ∧
  (location (mount Catalog.moses)).1 ≠ (cause Catalog.moses).2 ∧ enters Catalog.israel Catalog.canaan ∧
  ¬ (sees Catalog.moses Catalog.canaan → enters Catalog.moses Catalog.canaan) := by
  rw [m,a,abarim,facing,waters]
  exact ⟨by decide,rfl,by decide,grant,fun claim => barred (claim vision)⟩

/-! Deu.27.12 Deu.27.13 Deu.33.6 Deu.33.7 Deu.33.8 Deu.33.12 Deu.33.13 Deu.33.14 Deu.33.15 Deu.33.16 Deu.33.17 Deu.33.18 Deu.33.19 Deu.33.20 Deu.33.21 Deu.33.22 Deu.33.23 Deu.33.24 | reuben judah levi benjamin joseph zebulun issachar gad dan naphtali asher ephraim manasseh simeon | How is the list of blessings different from the two lists on the mountains?
The blessings open with Ruben and Juda. The two sons are mentioned within Joseph’s blessing. Zabulon and Issachar share a line and Simeon has no separate address in this text. Check the eleven division names against the twelve on the mountains. -/
theorem divisions (addressed : List (Sum Talmud.Person Catalog.Entry))
    (order : addressed = [.inl Catalog.reuben,.inl Catalog.judah,.inl Catalog.levi,.inl Catalog.benjamin,.inl Catalog.joseph,.inl Catalog.zebulun,
        .inl Catalog.issachar,.inl Catalog.gad,.inr Catalog.dan,.inl Catalog.naphtali,.inl Catalog.asher])
    (branches : Talmud.Person → List Talmud.Person)
    (two : branches Catalog.joseph = [Catalog.ephraim,Catalog.manasseh])
    (mountains : List (Sum Talmud.Person Catalog.Entry))
    (sides : mountains = [.inl Catalog.simeon,.inl Catalog.levi,.inl Catalog.judah,.inl Catalog.issachar,.inl Catalog.joseph,.inl Catalog.benjamin,
        .inl Catalog.reuben,.inl Catalog.gad,.inl Catalog.asher,.inl Catalog.zebulun,.inr Catalog.dan,.inl Catalog.naphtali]) :
    addressed.length = 11 ∧ addressed.Nodup ∧ (mountains.erase (.inl Catalog.simeon)).Perm addressed ∧
  ((branches Catalog.joseph).map (Sum.inl (β := Catalog.Entry))).all (fun p => !addressed.contains p) = true := by
  rw [order,two,sides]
  decide

/-! Deu.33.13 Deu.33.14 Deu.33.15 Deu.33.16 Deu.33.17 | joseph ephraim manasseh | Does Joseph’s blessing give dew and the deep separate recipients?
The blessing on Joseph joins the dew above and the deep beneath. The closing comparison names Ephraim and Manasses. Both are branches of the same recipient of the blessing on the land. -/
theorem dew (gift : String → Talmud.Person)
    (dew : gift "dew" = Catalog.joseph)
    (deep : gift "deep" = Catalog.joseph)
    (father : Talmud.Person → Talmud.Person)
    (first : father Catalog.ephraim = Catalog.joseph)
    (second : father Catalog.manasseh = Catalog.joseph) :
    gift "dew" = gift "deep" ∧ [Catalog.ephraim,Catalog.manasseh].map father = [gift "dew",gift "deep"] := by
  simp only [List.map_cons,List.map_nil,dew,deep,first,second,and_self]

/-! Deu.33.18 Deu.33.19 | zebulun issachar | What is shared in the blessing of Zabulon and Issachar?
One rejoices in going out, the other in his tents. The following verse speaks of the abundance of the sea and treasures of sand. In the passage about Zabulon, Rav Yosef’s gloss names three treasures. Check the Hebrew wording, then apply the condition on profit to a buyer who takes goods from Zabulon. -/
theorem beach (occupation : Talmud.Person → String)
    (out : occupation Catalog.zebulun = "going out")
    (home : occupation Catalog.issachar = "tents")
    (paid : Bool) :
    occupation Catalog.zebulun ≠ occupation Catalog.issachar ∧
  (ZebulunAndTheHiddenTreasures.words.drop 44).take 10 = ["שפוני","זה","חלזון","טמוני","זו","טרית","חול","זו","זכוכית","לבנה"] ∧
  ZebulunAndTheHiddenTreasures.inPassage Catalog.zebulun = true ∧
  ZebulunAndTheHiddenTreasures.profits true paid = true ↔ paid = true := by
  obtain ⟨names,rule⟩ := ZebulunAndTheHiddenTreasures.consequence paid
  rw [out,home]
  exact ⟨fun h => rule.mp h.2.2.2,fun h => ⟨by decide,by decide,names.1,rule.mpr h⟩⟩

/-! Deu.34.1 Deu.34.2 Deu.34.3 Deu.34.4 | moses moab-plains nebo-mount pisgah jericho gilead dan naphtali ephraim manasseh judah negeb jericho-valley zoar abraham isaac israel | Does the extent of the view describe a second journey by Moses?
Moses goes from the plains of Moab to Nebo and looks from the summit of Phasga opposite Jericho. The list of places seen reaches from Galaad to Dan and through the south and the plain of Jericho to Segor. Keep the ascent distinct from this survey and the promise to the three patriarchs. -/
theorem sight (ascent : Talmud.Person → List Catalog.Entry)
    (climb : ascent Catalog.moses = [Catalog.«moab-plains»,Catalog.«nebo-mount»,Catalog.pisgah])
    (opposite : Catalog.Entry → Catalog.Entry)
    (city : opposite Catalog.pisgah = Catalog.jericho)
    (view : Talmud.Person → List (Sum Talmud.Person Catalog.Entry))
    (extent : view Catalog.moses = [.inr Catalog.gilead,.inr Catalog.dan,.inl Catalog.naphtali,.inl Catalog.ephraim,.inl Catalog.manasseh,.inl Catalog.judah,
        .inr Catalog.negeb,.inr Catalog.«jericho-valley»,.inr Catalog.zoar])
    (promise : List Talmud.Person)
    (fathers : promise = [Catalog.abraham,Catalog.isaac,Catalog.israel]) :
    (view Catalog.moses).getLast? = some (.inr Catalog.zoar) ∧ Catalog.zoar ∉ ascent Catalog.moses ∧
  opposite Catalog.pisgah ≠ Catalog.«jericho-valley» ∧ (view Catalog.moses).Nodup ∧ promise.Nodup := by
  rw [climb,city,extent,fathers]
  decide

end Bible.BeyondJordan
