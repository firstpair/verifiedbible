import Bible.Catalog

namespace Bible.CypressAndCedar

/-! Sir.24.15 Sir.24.17 Deu.4.48 | jerusalem lebanon hermon-mount | Do the two occurrences of Sion in the wisdom poem require one place key?
The dwelling in the city stands beside Jerusalem. In the tree comparison Russian 24:14 speaks of the mountains of Hermon, while the Western versions say Sion. Deuteronomy also calls Hermon Sion. Keeping both readings prevents the repeated word alone from identifying the sites. -/
theorem sion :
    let sites := [("Sion",Catalog.jerusalem),("Libanus",Catalog.lebanon),("Sion",Catalog.«hermon-mount»)]
    let cypress := [("mount Sion",Catalog.«hermon-mount»),("monte Sion",Catalog.«hermon-mount»),("monte di Sion",Catalog.«hermon-mount»),("горах Ермонских",Catalog.«hermon-mount»)]
    (sites.filter (fun x => x.1 == "Sion")).map Prod.snd = [Catalog.jerusalem,Catalog.«hermon-mount»] ∧
    (sites.map Prod.snd).Nodup ∧ (cypress.map Prod.snd).eraseDups = [Catalog.«hermon-mount»] := by
  decide

end Bible.CypressAndCedar
