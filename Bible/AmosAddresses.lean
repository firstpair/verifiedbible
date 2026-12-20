import Bible.Catalog

namespace Bible.AmosAddresses

/-! Amo.1.1 Amo.1.2 Hos.1.1 | amos tekoa jeroboam-h3379h joash-h3101j jerusalem carmel-mount uzziah judah israel jotham ahaz hezekiah | Which two kings in Osee’s title also date the words of Amos?
Amos is placed among the shepherds of Thecua, two years before the earthquake. The opening voice is from Sion, with Carmel withering. Both dates name Ozias of Judah and Jeroboam son of Joas of Israel. The extra Judean kings in Osee leave these two common points intact. -/
theorem date (among : Talmud.Person → Catalog.Entry → Prop)
    (son : Talmud.Person → Talmud.Person → Prop)
    (heardAt : Catalog.Entry → Catalog.Entry → Prop)
    (flock : among Catalog.amos Catalog.tekoa)
    (dynasty : son Catalog.«jeroboam-h3379h» Catalog.«joash-h3101j»)
    (echo : heardAt Catalog.jerusalem Catalog.«carmel-mount») :
    let amos := [(Catalog.uzziah,Catalog.judah),(Catalog.«jeroboam-h3379h»,Catalog.israel)]
    let hosea := [(Catalog.uzziah,Catalog.judah),(Catalog.jotham,Catalog.judah),(Catalog.ahaz,Catalog.judah),(Catalog.hezekiah,Catalog.judah),(Catalog.«jeroboam-h3379h»,Catalog.israel)]
    among Catalog.amos Catalog.tekoa ∧ heardAt Catalog.jerusalem Catalog.«carmel-mount» ∧
    hosea.filter amos.contains = amos ∧ son amos[1].1 Catalog.«joash-h3101j» := by
  exact ⟨flock,echo,by decide,dynasty⟩

/-! Amo.1.3 Amo.1.4 Amo.1.5 Amo.1.13 | damascus gilead ammon hazael ben-hadad-h1130i syria kir-h7024b aven-valley beth-eden | Which land is named in the two charges of violence against its inhabitants?
The charge against Damascus concerns threshing Galaad. The one against Ammon concerns enlargement of a border there. In the first oracle the two royal names and the two affected districts are distinguished from Syria’s destination in exile. -/
theorem gilead (injures : Catalog.Entry → Catalog.Entry → Prop)
    (fire : Talmud.Person → Prop)
    (exile : Catalog.Entry → Catalog.Entry → Prop)
    (iron : injures Catalog.damascus Catalog.gilead)
    (border : injures Catalog.ammon Catalog.gilead)
    (houses : fire Catalog.hazael ∧ fire Catalog.«ben-hadad-h1130i»)
    (captives : exile Catalog.syria Catalog.«kir-h7024b») :
    fire Catalog.hazael ∧ fire Catalog.«ben-hadad-h1130i» ∧ (∃ place, injures Catalog.damascus place ∧ injures Catalog.ammon place) ∧
    ∃ dest, exile Catalog.syria dest ∧ dest ∉ [Catalog.«aven-valley»,Catalog.«beth-eden»] := by
  exact ⟨houses.1,houses.2,⟨_,iron,border⟩,_,captives,by decide⟩

/-! Amo.1.6 Amo.1.7 Amo.1.8 Amo.1.9 Amo.1.10 Amo.1.11 Amo.1.12 Amo.2.1 Amo.2.2 | gaza edom tyre moab philistia teman-h8487h bozrah kerioth-moab | Is Edom always the party charged with the offence?
In the first two cases Gaza and Tyre hand over captives to Edom. Edom next faces a charge of its own, with fire in Theman and Bosra. Finally Moab is charged in connection with the bones of Edom’s king. The repetition of Edom changes its role. -/
theorem edom :
    let counts := [(Catalog.gaza,Catalog.edom,"captives"),(Catalog.tyre,Catalog.edom,"captives"),(Catalog.moab,Catalog.edom,"bones")]
    let fires := [(Catalog.philistia,Catalog.gaza),(Catalog.edom,Catalog.«teman-h8487h»),(Catalog.edom,Catalog.bozrah),(Catalog.moab,Catalog.«kerioth-moab»)]
    (counts.map (fun p => p.2.1)).eraseDups = [Catalog.edom] ∧
    (counts.filter (fun p => p.2.2 == "captives")).map Prod.fst = [Catalog.gaza,Catalog.tyre] ∧
    (fires.filter (fun p => p.1 == Catalog.edom)).map Prod.snd = [Catalog.«teman-h8487h»,Catalog.bozrah] ∧
    Catalog.edom ∉ counts.map Prod.fst := by
  decide

/-! Amo.2.4 Amo.2.5 Amo.2.6 Amo.2.9 Amo.2.10 Amo.2.11 Amo.2.12 Amo.3.1 Amo.5.25 | judah jerusalem israel egypt amorites nazirites | Can the family delivered from Egypt appeal to that deliverance as an exemption from judgment?
The charges turn from Judah and Jerusalem to Israel. The same house is reminded of the forty years and the dispossession of the Amorites. Giving wine to the Nazarites is an example where a people who received a gift can frustrate it. -/
theorem wilderness (threatens : Talmud.Person → Catalog.Entry → Prop)
    (led gave offeredWine : Talmud.Person → Catalog.Entry → Prop)
    (judged : Talmud.Person → Prop)
    (fire : threatens Catalog.judah Catalog.jerusalem)
    (silver : judged Catalog.israel)
    (journey : led Catalog.israel Catalog.egypt)
    (land : gave Catalog.israel Catalog.amorites)
    (raised : gave Catalog.israel Catalog.nazirites)
    (opposed : offeredWine Catalog.israel Catalog.nazirites) :
    threatens Catalog.judah Catalog.jerusalem ∧ ¬ (∀ p, led p Catalog.egypt → gave p Catalog.amorites → ¬ judged p) ∧
    ∃ p gift, gave p gift ∧ offeredWine p gift := by
  exact ⟨fire,fun h => h _ journey land silver,_,_,raised,opposed⟩

/-! Amo.3.12 Amo.3.13 Amo.3.14 Amo.4.1 Amo.4.2 Amo.4.3 Amo.4.4 Amo.4.5 | samaria damascus bashan harmon israel bethel | Is the extraction of a fragment enough to establish that every inhabitant is safe?
The shepherd’s rescue of a fragment is compared with the few escaping in Samaria. Damascus appears in the bed image, Basan in the address to the cattle on the mountain. The threat of expulsion to Armon rules out a reading of the image as universal security. -/
theorem couch (comparison : Catalog.Entry → Catalog.Entry → Prop)
    (rescued : Catalog.Entry → Nat → Prop)
    (cast : Catalog.Entry → Catalog.Entry → Nat → Prop)
    (visit : Talmud.Person → Catalog.Entry → Prop)
    (sofa : comparison Catalog.samaria Catalog.damascus)
    (cattle : comparison Catalog.samaria Catalog.bashan)
    (piece : ∃ n, rescued Catalog.samaria n)
    (breach : ∃ n, cast Catalog.samaria Catalog.harmon n)
    (loss : ∀ n, cast Catalog.samaria Catalog.harmon n → ¬ rescued Catalog.samaria n)
    (altars : visit Catalog.israel Catalog.bethel) :
    comparison Catalog.samaria Catalog.damascus ∧ comparison Catalog.samaria Catalog.bashan ∧ visit Catalog.israel Catalog.bethel ∧
    ¬ ((∃ n, rescued Catalog.samaria n) → ∀ n, rescued Catalog.samaria n) := by
  obtain ⟨n,h⟩ := breach
  exact ⟨sofa,cattle,altars,fun rule => loss n h (rule piece n)⟩

/-! Amo.4.4 Amo.4.5 Amo.4.10 Amo.4.11 Amo.4.12 Amo.5.1 Amo.5.2 Amo.5.3 Amo.5.4 Amo.5.5 Amo.5.6 Amo.5.15 Amo.8.14 | israel joseph bethel gilgal beersheba samaria dan | How many places in the call to multiply transgressions are named in the warning against pilgrimage?
The ironic invitation names two sites. Both reappear in the warning, with Bersabee added. That third site is also named in the oath. The house of Israel hears the appeal, and mercy on the remnant of Joseph is still a hope. -/
theorem pilgrimage (called hope : Talmud.Person → Prop)
    (seek : called Catalog.israel)
    (remnant : hope Catalog.joseph) :
    let invitation := [Catalog.bethel,Catalog.gilgal]
    let warning := [Catalog.bethel,Catalog.gilgal,Catalog.beersheba]
    let oath := [Catalog.samaria,Catalog.dan,Catalog.beersheba]
    warning.filter invitation.contains = invitation ∧ warning.filter oath.contains = [Catalog.beersheba] ∧
    called Catalog.israel ∧ hope Catalog.joseph := by
  exact ⟨by decide,by decide,seek,remnant⟩

/-! Amo.4.10 Amo.4.11 Amo.4.12 Amo.5.1 Amo.5.2 Amo.5.3 Amo.5.4 | egypt sodom gomorrah israel | Does reducing the scale of the city change the proportion left?
The comparison with Egypt and the overthrow of Sodom and Gomorrha leads to an appeal to Israel. A thousand reduced to a hundred and a hundred reduced to ten leave equal shares. The quantities lost differ by a factor of ten. -/
theorem remnant (likened : Talmud.Person → Catalog.Entry → Prop)
    (examples : ∀ x ∈ [Catalog.egypt,Catalog.sodom,Catalog.gomorrah], likened Catalog.israel x)
    (left : Talmud.Person → Nat → Nat)
    (large : left Catalog.israel 1000 = 100)
    (small : left Catalog.israel 100 = 10) :
    likened Catalog.israel Catalog.egypt ∧ left Catalog.israel 1000 * 100 = left Catalog.israel 100 * 1000 ∧
    1000 - left Catalog.israel 1000 = 10 * (100 - left Catalog.israel 100) := by
  refine ⟨examples _ (by decide),?_⟩
  omega

/-! Amo.6.1 Amo.6.2 Amo.6.5 Amo.6.6 Amo.6.7 Amo.6.8 | gath philistia israel david joseph calneh hamath jerusalem samaria | Does wealth in the two capitals exempt them from a comparison with other kingdoms?
The journey begins as a challenge to the confident in Sion and Samaria. The places to examine are Chalane, Emath and Geth of the Philistines. The revellers compare their music with David’s while failing to grieve over Joseph. The two comparisons concern different things. -/
theorem fare (cityOf : Catalog.Entry → Catalog.Entry → Prop)
    (leaders : Talmud.Person → Prop)
    (imitate grieve : Talmud.Person → Prop)
    (district : cityOf Catalog.gath Catalog.philistia)
    (heads : leaders Catalog.israel)
    (music : imitate Catalog.david)
    (indifference : ¬ grieve Catalog.joseph) :
    let stops := [Catalog.calneh,Catalog.hamath,Catalog.gath]
    [Catalog.jerusalem,Catalog.samaria].filter stops.contains = [] ∧ cityOf stops[2] Catalog.philistia ∧
    leaders Catalog.israel ∧ ¬ (imitate Catalog.david → grieve Catalog.joseph) := by
  exact ⟨by decide,district,heads,fun h => indifference (h music)⟩

/-! Amo.6.14 Amo.6.15 | lo-debar ashteroth-karnaim israel hamath brook-of-the-arabah | Is the torrent of the desert an endpoint of the boast or of the answering threat?
Lo-debar and Karnaim correspond to the play on nothing and horns in the boast. The next verse threatens Israel from the entrance of Emath to the torrent of the desert. The English text uses verses fourteen and fifteen. In Hebrew and Russian the corresponding verses are thirteen and fourteen. -/
theorem ravine :
    let boast := [Catalog.«lo-debar»,Catalog.«ashteroth-karnaim»]
    let threat := (Catalog.israel,[Catalog.hamath,Catalog.«brook-of-the-arabah»])
    let west := [(14,boast),(15,threat.2)]
    let east := [(13,boast),(14,threat.2)]
    west.map (fun p => (p.1-1,p.2)) = east ∧ (west[0].2 ++ east[1].2).Nodup ∧
    threat.1 = Catalog.israel ∧ east[1].2.getLast? = some Catalog.«brook-of-the-arabah» := by
  decide

end Bible.AmosAddresses
