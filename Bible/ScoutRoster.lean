import Bible.Catalog
import VerifiedTalmud.AhimanBuiltAnat
import VerifiedTalmud.SpiesNamedForTheirDeeds

namespace Bible.ScoutRoster

open Talmud

/-! Num.13.4 Num.13.5 Num.13.6 Num.13.7 Num.13.8 Num.13.9 Num.13.10 Num.13.11 Num.13.12 Num.13.13 Num.13.14 Num.13.15 Num.13.16 Num.13.17 Num.14.36 Num.14.37 Num.14.38 | moses tribe-reuben shammua-h8051g zaccur-h2139g tribe-simeon shaphat-h8202g hori-h2753g tribe-judah caleb jephunneh tribe-issachar igal-h3008g joseph-h3130h tribe-ephraim joshua nun tribe-benjamin palti-h6406g raphu tribe-zebulun gaddiel sodi tribe-joseph gaddi susi tribe-dan ammiel-h5988g gemalli tribe-asher sethur michael-h4317g tribe-naphtali nahbi vophsi tribe-gad geuel machi | Which two divisions retain their scouts after the report?
Read each line as tribe, scout and father. The order is the order of the commission. Filter by the two survivors named in chapter 14. Caleb and Josue represent Juda and Ephraim respectively. -/
theorem survivors (sent : Talmud.Person → List (Catalog.Entry × Talmud.Person × Talmud.Person))
    (roll : sent Catalog.moses = [(Catalog.«tribe-reuben»,Catalog.«shammua-h8051g»,Catalog.«zaccur-h2139g»),
        (Catalog.«tribe-simeon»,Catalog.«shaphat-h8202g»,Catalog.«hori-h2753g»),
        (Catalog.«tribe-judah»,Catalog.caleb,Catalog.jephunneh),
        (Catalog.«tribe-issachar»,Catalog.«igal-h3008g»,Catalog.«joseph-h3130h»),
        (Catalog.«tribe-ephraim»,Catalog.joshua,Catalog.nun),
        (Catalog.«tribe-benjamin»,Catalog.«palti-h6406g»,Catalog.raphu),
        (Catalog.«tribe-zebulun»,Catalog.gaddiel,Catalog.sodi),
        (Catalog.«tribe-joseph»,Catalog.gaddi,Catalog.susi),
        (Catalog.«tribe-dan»,Catalog.«ammiel-h5988g»,Catalog.gemalli),
        (Catalog.«tribe-asher»,Catalog.sethur,Catalog.«michael-h4317g»),
        (Catalog.«tribe-naphtali»,Catalog.nahbi,Catalog.vophsi),
        (Catalog.«tribe-gad»,Catalog.geuel,Catalog.machi)])
    (alive : List Talmud.Person)
    (exceptions : alive = [Catalog.joshua,Catalog.caleb]) :
    let party := sent Catalog.moses
  party.length = 12 ∧ (party.map Prod.fst).Nodup ∧ (party.map fun s => s.2.1).Nodup ∧
  party.filter (fun s => alive.contains s.2.1) =
  [(Catalog.«tribe-judah»,Catalog.caleb,Catalog.jephunneh),(Catalog.«tribe-ephraim»,Catalog.joshua,Catalog.nun)] := by
  rw [roll,exceptions]
  decide

/-! Num.13.5 Num.13.6 Num.13.7 Num.13.8 Num.13.9 Num.13.10 Num.13.11 Num.13.12 Num.13.13 Num.13.14 Num.13.15 Num.13.16 | reuben simeon judah issachar ephraim benjamin zebulun manasseh dan asher naphtali gad igal-h3008g joseph-h3130h gaddi susi joseph | Is the father of Igal the Joseph named with Gaddi’s division?
The two occurrences have different roles. Keep Igal’s father apart from the tribal ancestor of Manasses. The eighth scout bears the name of the stock of Joseph through Manasses, while the fourth represents Issachar. -/
theorem twoJosephs (patrons : List (Sum Talmud.Person Catalog.Entry))
    (order : patrons = [.inl Catalog.reuben,.inl Catalog.simeon,.inl Catalog.judah,.inl Catalog.issachar,.inl Catalog.ephraim,.inl Catalog.benjamin,
        .inl Catalog.zebulun,.inl Catalog.manasseh,.inr Catalog.dan,.inl Catalog.asher,.inl Catalog.naphtali,.inl Catalog.gad])
    (father : Talmud.Person → Talmud.Person)
    (fourth : father Catalog.«igal-h3008g» = Catalog.«joseph-h3130h»)
    (eighth : father Catalog.gaddi = Catalog.susi)
    (branch : father Catalog.manasseh = Catalog.joseph) :
    patrons[3]? = some (.inl Catalog.issachar) ∧ patrons[7]? = some (.inl Catalog.manasseh) ∧
  father Catalog.«igal-h3008g» ≠ father Catalog.manasseh ∧ father Catalog.gaddi ≠ father Catalog.manasseh := by
  rw [order,fourth,eighth,branch]
  decide

/-! Num.13.5 Num.13.14 Num.13.15 | sethur michael-h4317g nahbi vophsi | Whose names are interpreted in the discussion of the scouts?
The passage adds Nahabi son of Vapsi to Sthur son of Michael. Compare those two pairs with the count in Sotah. This reading of the names is independent of who survived. -/
theorem names (pairs : List (Talmud.Person × Talmud.Person))
    (readings : pairs = [(Catalog.sethur,Catalog.«michael-h4317g»),(Catalog.nahbi,Catalog.vophsi)])
    (unexplained : Nat) :
    12 - pairs.length = unexplained ↔ 12 - SpiesNamedForTheirDeeds.interpreted 1 1 = unexplained := by
  rw [readings,SpiesNamedForTheirDeeds.consequence.2.1]
  rfl

/-! Num.13.23 | anak ahiman sheshai talmai-h8526g negeb hebron egypt zoan | Which three sons of Enac are associated with cities in Sotah?
Hebron is reached by the southern route. Distinguish the three sons named there from the two cities compared by age. Giving one foundation to each of the three sons yields the count in the Talmud. Only Achiman has a shared catalog key in this list. -/
theorem builders (sons : Talmud.Person → List Talmud.Person)
    (three : sons Catalog.anak = [Catalog.ahiman,Catalog.sheshai,Catalog.«talmai-h8526g»])
    (way : Catalog.Entry → Catalog.Entry)
    (fromSouth : way Catalog.negeb = Catalog.hebron)
    (city : Catalog.Entry → Catalog.Entry)
    (egypt : city Catalog.egypt = Catalog.zoan)
    (n : Nat) :
    ((sons Catalog.anak).length = n ∧ (sons Catalog.anak).Nodup ∧ way Catalog.negeb ≠ city Catalog.egypt) ↔
  AhimanBuiltAnat.cities 1 1 1 = n := by
  rw [three,fromSouth,egypt,(AhimanBuiltAnat.textualCase 1 1 1).2 rfl rfl rfl]
  exact ⟨fun h => h.1, fun h => ⟨h,by decide⟩⟩

/-! Num.13.24 Num.13.25 Num.13.26 Num.13.27 Num.13.28 | israel eshcol-valley | Which fruit accounts for the torrent’s name?
The party of Israel carries samples of three kinds from the valley. Counting the two bearers of the single cluster does not double the number of clusters. The branches of the argument concern fruit kinds and carriers separately. -/
theorem cluster (gathered : Talmud.Person → Catalog.Entry → List String)
    (cut : gathered Catalog.israel Catalog.«eshcol-valley» = ["grapes","pomegranates","figs"])
    (bearers : String → Nat)
    (pair : bearers "grapes" = 2) :
    let fruits := gathered Catalog.israel Catalog.«eshcol-valley»
  fruits.length = 3 ∧ fruits.count "grapes" = 1 ∧ fruits.count "grapes" < bearers "grapes" := by
  rw [cut,pair]
  decide

/-! Num.13.29 Num.13.30 Num.13.31 Num.13.32 Num.13.33 | caleb israel moses | Can both accounts of the party’s ability be accepted together?
Caleb quiets the protest against Moses and urges an advance. The other speakers deny the very ability he asserts. Accepting both judgments about the same expedition would give a contradiction. -/
theorem opposed (accept : Talmud.Person → Prop)
    (able : Talmud.Person → Prop)
    (otherReport : Prop)
    (yes : accept Catalog.caleb → able Catalog.israel)
    (no : otherReport → ¬ able Catalog.israel)
    (objects : Talmud.Person → Talmud.Person → Prop)
    (crowd : objects Catalog.israel Catalog.moses) :
    objects Catalog.israel Catalog.moses ∧ ¬ (accept Catalog.caleb ∧ otherReport) := by
  exact ⟨crowd, fun h => no h.2 (yes h.1)⟩

end Bible.ScoutRoster
