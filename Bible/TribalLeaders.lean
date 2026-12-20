import Bible.Catalog
import Bible.NumbersCensus

namespace Bible.TribalLeaders

open NumbersCensus

-- Each division is indexed by its name and tribe. Keep the prince and his father in separate fields.

abbrev Division := (Sum Talmud.Person Catalog.Entry × Catalog.Entry) × Talmud.Person × Talmud.Person

abbrev rollOf (group : List Division) := group.map (fun d => d.2.1)

/-! Num.1.7 Num.1.8 Num.1.9 Num.2.3 Num.2.4 Num.2.5 Num.2.6 Num.2.7 Num.2.8 Num.2.9 Num.7.12 Num.7.13 Num.7.14 Num.7.15 Num.7.16 Num.7.17 Num.7.18 Num.7.19 Num.7.20 Num.7.21 Num.7.22 Num.7.23 Num.7.24 Num.7.25 Num.7.26 Num.7.27 Num.7.28 Num.7.29 Num.10.14 Num.10.15 Num.10.16 | judah tribe-judah nahshon amminadab issachar tribe-issachar nethanel zuar zebulun tribe-zebulun eliab-h0446g helon | Who leads the eastern camp on the march?
Nahasson leads the divisions of Juda, Issachar and Zabulon. Pair each prince with his father, then compare the marching order and days 1 to 3 of the dedication with the census figures for these three tribes. -/
theorem east (camp : List Division)
    (named : camp = [((.inl Catalog.judah,Catalog.«tribe-judah»),Catalog.nahshon,Catalog.amminadab),
        ((.inl Catalog.issachar,Catalog.«tribe-issachar»),Catalog.nethanel,Catalog.zuar),
        ((.inl Catalog.zebulun,Catalog.«tribe-zebulun»),Catalog.«eliab-h0446g»,Catalog.helon)])
    (gifts : List Talmud.Person)
    (days : gifts = [Catalog.nahshon,Catalog.nethanel,Catalog.«eliab-h0446g»])
    (depart : List Talmud.Person)
    (order : depart = [Catalog.nahshon,Catalog.nethanel,Catalog.«eliab-h0446g»]) :
    rollOf camp = gifts ∧ gifts = depart ∧ depart.head? = some Catalog.nahshon ∧
  (camp.map fun d => d.2.2).Nodup ∧ (camp.map fun d => d.1.2).Nodup ∧
  ((camps[0]!).map (count sinai)) = [74600,54400,57400] ∧
  ((camps[0]!).map (count sinai)).sum = 186400 := by
  rw [named,days,order]
  decide

/-! Num.1.5 Num.1.6 Num.1.14 Num.2.10 Num.2.11 Num.2.12 Num.2.13 Num.2.14 Num.2.15 Num.2.16 Num.7.30 Num.7.31 Num.7.32 Num.7.33 Num.7.34 Num.7.35 Num.7.36 Num.7.37 Num.7.38 Num.7.39 Num.7.40 Num.7.41 Num.7.42 Num.7.43 Num.7.44 Num.7.45 Num.7.46 Num.7.47 Num.10.18 Num.10.19 Num.10.20 | reuben tribe-reuben elizur shedeur simeon tribe-simeon shelumiel zurishaddai gad tribe-gad eliasaph deuel | Who leads the southern camp on the march?
Helisur leads the divisions of Ruben, Simeon and Gad. Pair each prince with his father, then compare the marching order and days 4 to 6 of the dedication with the census figures for these three tribes. -/
theorem south (camp : List Division)
    (named : camp = [((.inl Catalog.reuben,Catalog.«tribe-reuben»),Catalog.elizur,Catalog.shedeur),
        ((.inl Catalog.simeon,Catalog.«tribe-simeon»),Catalog.shelumiel,Catalog.zurishaddai),
        ((.inl Catalog.gad,Catalog.«tribe-gad»),Catalog.eliasaph,Catalog.deuel)])
    (gifts : List Talmud.Person)
    (days : gifts = [Catalog.elizur,Catalog.shelumiel,Catalog.eliasaph])
    (depart : List Talmud.Person)
    (order : depart = [Catalog.elizur,Catalog.shelumiel,Catalog.eliasaph]) :
    rollOf camp = gifts ∧ gifts = depart ∧ depart.head? = some Catalog.elizur ∧
  (camp.map fun d => d.2.2).Nodup ∧ (camp.map fun d => d.1.2).Nodup ∧
  ((camps[1]!).map (count sinai)) = [46500,59300,45650] ∧
  ((camps[1]!).map (count sinai)).sum = 151450 := by
  rw [named,days,order]
  decide

/-! Num.1.10 Num.1.11 Num.1.32 Num.2.18 Num.2.19 Num.2.20 Num.2.21 Num.2.22 Num.2.23 Num.2.24 Num.7.48 Num.7.49 Num.7.50 Num.7.51 Num.7.52 Num.7.53 Num.7.54 Num.7.55 Num.7.56 Num.7.57 Num.7.58 Num.7.59 Num.7.60 Num.7.61 Num.7.62 Num.7.63 Num.7.64 Num.7.65 Num.10.22 Num.10.23 Num.10.24 | ephraim tribe-ephraim elishama ammihud manasseh tribe-manasseh gamaliel pedahzur benjamin tribe-benjamin abidan gideoni joseph | Who leads the western camp on the march?
Elisama leads the divisions of Ephraim, Manasses and Benjamin. Pair each prince with his father, then compare the marching order and days 7 to 9 of the dedication with the census figures for these three tribes. Joseph supplies the first two divisions through his sons. -/
theorem west (camp : List Division)
    (named : camp = [((.inl Catalog.ephraim,Catalog.«tribe-ephraim»),Catalog.elishama,Catalog.ammihud),
        ((.inl Catalog.manasseh,Catalog.«tribe-manasseh»),Catalog.gamaliel,Catalog.pedahzur),
        ((.inl Catalog.benjamin,Catalog.«tribe-benjamin»),Catalog.abidan,Catalog.gideoni)])
    (gifts : List Talmud.Person)
    (days : gifts = [Catalog.elishama,Catalog.gamaliel,Catalog.abidan])
    (depart : List Talmud.Person)
    (order : depart = [Catalog.elishama,Catalog.gamaliel,Catalog.abidan])
    (sons : Talmud.Person → List Talmud.Person)
    (brothers : sons Catalog.joseph = [Catalog.ephraim,Catalog.manasseh]) :
    rollOf camp = gifts ∧ gifts = depart ∧ depart.head? = some Catalog.elishama ∧
  (camp.map fun d => d.2.2).Nodup ∧ (camp.map fun d => d.1.2).Nodup ∧
  ((camps[2]!).map (count sinai)) = [40500,32200,35400] ∧
  ((camps[2]!).map (count sinai)).sum = 108100 ∧
  ((camp.take 2).map fun d => d.1.1) = (sons Catalog.joseph).map Sum.inl := by
  rw [named,days,order,brothers]
  decide

/-! Num.1.12 Num.1.13 Num.1.15 Num.2.25 Num.2.26 Num.2.27 Num.2.28 Num.2.29 Num.2.30 Num.2.31 Num.7.66 Num.7.67 Num.7.68 Num.7.69 Num.7.70 Num.7.71 Num.7.72 Num.7.73 Num.7.74 Num.7.75 Num.7.76 Num.7.77 Num.7.78 Num.7.79 Num.7.80 Num.7.81 Num.7.82 Num.7.83 Num.10.25 Num.10.26 Num.10.27 | dan tribe-dan ahiezer ammishaddai asher tribe-asher pagiel ochran naphtali tribe-naphtali ahira enan | Who leads the northern camp on the march?
Ahiezer leads the divisions of Dan, Aser and Nephtali. Pair each prince with his father, then compare the marching order and days 10 to 12 of the dedication with the census figures for these three tribes. -/
theorem north (camp : List Division)
    (named : camp = [((.inr Catalog.dan,Catalog.«tribe-dan»),Catalog.ahiezer,Catalog.ammishaddai),
        ((.inl Catalog.asher,Catalog.«tribe-asher»),Catalog.pagiel,Catalog.ochran),
        ((.inl Catalog.naphtali,Catalog.«tribe-naphtali»),Catalog.ahira,Catalog.enan)])
    (gifts : List Talmud.Person)
    (days : gifts = [Catalog.ahiezer,Catalog.pagiel,Catalog.ahira])
    (depart : List Talmud.Person)
    (order : depart = [Catalog.ahiezer,Catalog.pagiel,Catalog.ahira]) :
    rollOf camp = gifts ∧ gifts = depart ∧ depart.head? = some Catalog.ahiezer ∧
  (camp.map fun d => d.2.2).Nodup ∧ (camp.map fun d => d.1.2).Nodup ∧
  ((camps[3]!).map (count sinai)) = [62700,41500,53400] ∧
  ((camps[3]!).map (count sinai)).sum = 157600 := by
  rw [named,days,order]
  decide

/-! Num.2.17 Num.2.32 Num.2.33 Num.2.34 Num.7.1 Num.7.2 Num.7.3 Num.7.4 Num.7.5 Num.7.6 Num.7.7 Num.7.8 Num.7.9 Num.7.10 Num.7.11 Num.10.17 Num.10.21 | moses levi gershon merari kohath ithamar aaron israel nahshon elizur elishama ahiezer | Does the tent make a fifth military camp?
Moses receives the gifts of Israel’s princes. The Levites carry the tent and its furnishings outside the four army totals. Ithamar son of Aaron directs Merari’s work. The four wagons assigned to Merari and two to Gerson use up all six before any allocation to Caath. -/
theorem centre (wagons : Talmud.Person → Talmud.Person → Nat)
    (given : wagons Catalog.moses Catalog.levi = 6)
    (shares : Talmud.Person → Nat)
    (g : shares Catalog.gershon = 2)
    (m : shares Catalog.merari = 4)
    (allocation : shares Catalog.gershon + shares Catalog.merari + shares Catalog.kohath = wagons Catalog.moses Catalog.levi)
    (over father : Talmud.Person → Talmud.Person)
    (chief : over Catalog.merari = Catalog.ithamar)
    (p : father Catalog.ithamar = Catalog.aaron)
    (army : Talmud.Person → List Talmud.Person)
    (captains : army Catalog.israel = [Catalog.nahshon,Catalog.elizur,Catalog.elishama,Catalog.ahiezer]) :
    shares Catalog.kohath = 0 ∧ father (over Catalog.merari) = Catalog.aaron ∧
  Catalog.levi ∉ army Catalog.israel ∧ (army Catalog.israel).length = camps.length := by
  rw [chief,p,captains]
  exact ⟨by omega, by decide⟩

end Bible.TribalLeaders
