import Bible.Catalog

namespace Bible.TemplesAndTorrents

/-! 1Ki.11.5 1Ki.11.7 | ashtoreth sidon molech ammon chemosh moab | Which name occurs in both the worship list and the building list under Solomon?
Astarthe is associated with Sidon, Chamos with Moab and Moloch with Ammon. The two lists overlap in the last association. Preserving the names with the places keeps this comparison independent of list order. -/
theorem twoLists :
    let worshipped := [(Catalog.ashtoreth,Catalog.sidon),(Catalog.molech,Catalog.ammon)]
    let builtFor := [(Catalog.chemosh,Catalog.moab),(Catalog.molech,Catalog.ammon)]
    worshipped.filter (fun t => decide (t ∈ builtFor)) = [(Catalog.molech,Catalog.ammon)] ∧
    builtFor.filter (fun t => decide (t ∉ worshipped)) = [(Catalog.chemosh,Catalog.moab)] := by
  decide

/-! 1Ki.14.15 1Ki.14.23 2Ki.17.10 | asherah | What connects the warning about the reed with the later accounts of the high hills?
The earlier warning uses the reed shaking in water and threatens scattering beyond the river because of the groves. Reports from the two kingdoms place groves on high hills and under trees. The proof separates the shared ground for the warning from any inference that the scattering has already happened. -/
theorem riverAndGroves (report : Bool → Catalog.Entry → Prop)
    (warning : Catalog.Entry → Prop)
    (hills : ∀ kingdom, report kingdom Catalog.asherah)
    (reed : warning Catalog.asherah) :
    ∃ cause, warning cause ∧ report true cause ∧ report false cause := by
  exact ⟨_,reed,hills true,hills false⟩

/-! 1Ki.16.31 1Ki.16.32 1Ki.16.33 2Ki.13.6 2Ki.17.16 2Ki.21.3 | ahab baal asherah manasseh-h4519h | What part of the account of Achab is repeated in the account of Manasses?
Achab serves Baal, builds an altar in Samaria and plants a grove. A grove is still reported in Samaria. The northern account pairs groves with service of Baal. Manasses builds altars and makes groves on the earlier pattern. These actions occur under two different rulers. -/
theorem precedent (altar grove : Talmud.Person → Catalog.Entry → Prop)
    (earlier : altar Catalog.ahab Catalog.baal ∧ grove Catalog.ahab Catalog.asherah)
    (later : altar Catalog.«manasseh-h4519h» Catalog.baal ∧ grove Catalog.«manasseh-h4519h» Catalog.asherah) :
    ¬ ∃ only, ∀ p, altar p Catalog.baal → grove p Catalog.asherah → p = only := by
  rintro ⟨only,h⟩
  have eq := (h _ earlier.1 earlier.2).trans (h _ later.1 later.2).symm
  exact (by decide : Catalog.ahab ≠ Catalog.«manasseh-h4519h») eq

/-! 1Ki.18.21 1Ki.18.22 1Ki.18.40 | baal kishon | What does the order that none escape add to the number at Carmel?
Elias asks the people to choose, compares one prophet with four hundred and fifty and sends the captured group to Cison. Given an accounting of the same group, the entire count reaches the torrent exactly when no one escapes. -/
theorem atTheKishon (count atRiver : Catalog.Entry → Nat)
    (escaped : Nat)
    (assembly : count Catalog.baal = 450)
    (group : atRiver Catalog.kishon + escaped = count Catalog.baal) :
    atRiver Catalog.kishon = 450 ↔ escaped = 0 := by
  omega

/-! 2Ki.23.4 2Ki.23.5 2Ki.23.6 2Ki.23.7 2Ki.23.14 2Ki.23.15 | baal asherah kidron | Which residue went to Bethel and which to the graves?
The vessels for Baal, the grove and the host of heaven are removed and burned. The list in the proof selects the first two. The grove itself is also burned at Cedron. The treatment of the graves and the burning of the grove at Bethel preserve the distinction between the two destinations. -/
theorem ashes (forVessels : List Catalog.Entry)
    (objects : forVessels = [Catalog.baal,Catalog.asherah])
    (burnedAt : Bool → Catalog.Entry)
    (valley : ∀ load, burnedAt load = Catalog.kidron)
    (toBethel : Bool → Bool)
    (ashes : toBethel false = true)
    (dust : toBethel true = false) :
    Catalog.asherah ∈ forVessels ∧ burnedAt false = burnedAt true ∧
    ¬ ∃ f : Catalog.Entry → Bool, ∀ load, toBethel load = f (burnedAt load) := by
  have same := (valley false).trans (valley true).symm
  rw [objects]
  refine ⟨by decide,same,?_⟩
  rintro ⟨f,h⟩
  have eq := (h false).trans ((congrArg f same).trans (h true).symm)
  rw [ashes,dust] at eq
  contradiction

/-! 2Ki.17.30 2Ki.17.31 | babylon succoth-benoth cuthah nergal hamath ashima ivvah nibhaz tartak | Which of the listed origins is associated with two of the first five names?
The Babylonian, Cuthite and Emath entries each contribute a single name. The next entry joins Nebahaz with Tharthac. The later pair associated with Sepharvaim is a separate clause. -/
theorem settlers :
    let groups := [(Catalog.babylon,[Catalog.«succoth-benoth»]),(Catalog.cuthah,[Catalog.nergal]),
      (Catalog.hamath,[Catalog.ashima]),(Catalog.ivvah,[Catalog.nibhaz,Catalog.tartak])]
    (groups.flatMap Prod.snd).Nodup ∧ (groups.flatMap Prod.snd).length = 5 ∧
    (groups.filter (fun g => g.2.length > 1)).map Prod.fst = [Catalog.ivvah] := by
  decide

/-! 2Ki.17.31 Isa.37.38 | nisroch adrammelech sharezer ararat adrammelech-h0152g anammelech esarhaddon | How can the same form occur beside Anamelech and beside Sarasar?
The first passage names a pair associated with Sepharvaim. In the second, the sons in the temple of Nesroch flee to Ararat and Asarhaddon succeeds. Their Adramelech has a different key from the one in the first list. -/
theorem adrammelech (flee : Talmud.Person → Catalog.Entry → Prop)
    (temple : Catalog.Entry)
    (whereAt : temple = Catalog.nisroch)
    (flight : ∀ p ∈ [Catalog.adrammelech,Catalog.sharezer], flee p Catalog.ararat) :
    let first := [Catalog.«adrammelech-h0152g»,Catalog.anammelech]
    Catalog.adrammelech ∉ first ∧ flee Catalog.adrammelech Catalog.ararat ∧ flee Catalog.sharezer Catalog.ararat ∧
    Catalog.esarhaddon ∉ [Catalog.adrammelech,Catalog.sharezer] ∧ temple ≠ Catalog.ararat := by
  rw [whereAt]
  exact ⟨by decide,flight _ (by simp),flight _ (by simp),by decide,by decide⟩

/-! Jdg.8.33 Jdg.9.4 Jdg.9.46 | abimelech baal-berith shechem | Which sanctuary appears both as a source of money and as a refuge at Sichem?
After the covenant, Abimelech receives seventy weights of silver from the temple of Baalberith. The tower inhabitants take shelter in the temple of Berith. Both forms lead to one directory key. The amount pertains to the first action. -/
theorem treasuryAndRefuge (paid : Talmud.Person → Catalog.Entry → Nat)
    (shelter : Catalog.Entry → Catalog.Entry)
    (silver : paid Catalog.abimelech Catalog.«baal-berith» = 70)
    (tower : shelter Catalog.shechem = Catalog.«baal-berith») :
    paid Catalog.abimelech (shelter Catalog.shechem) = 70 ∧
    ∃ temple, shelter Catalog.shechem = temple ∧ 0 < paid Catalog.abimelech temple := by
  rw [tower,silver]
  exact ⟨rfl,_,rfl,by omega⟩

/-! 1Sa.5.7 1Ma.10.84 1Ma.11.4 | jonathan-apphus dagon ashdod | Which event at the temple of Dagon is shown to a later visitor?
In Samuel the people of Azotus report the weight of the hand upon them and Dagon. In First Machabees Jonathan burns the temple. The next chapter shows the site of that fire. A shared key for the place does not date the earlier report to the time of Jonathan. -/
theorem azotus (burns : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (shown : Catalog.Entry × Catalog.Entry)
    (fire : burns Catalog.«jonathan-apphus» Catalog.dagon Catalog.ashdod)
    (site : shown = (Catalog.dagon,Catalog.ashdod)) :
    burns Catalog.«jonathan-apphus» shown.1 shown.2 ∧ shown.1 ≠ shown.2 := by
  rw [site]
  exact ⟨fire,by decide⟩

end Bible.TemplesAndTorrents
