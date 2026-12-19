import Bible.Catalog

namespace Bible.EpisodeWells

/-! Gen.16.15 Gen.21.9 Gen.21.12 Gen.21.13 Gen.21.14 Gen.21.15 Gen.21.16 Gen.21.17 Gen.21.18 Gen.21.19 Gen.21.20 Gen.21.21 | hagar ishmael abraham beersheba paran egypt | How does the source of the boy’s water change between dismissal and settlement?
Abraham sends Agar into the wilderness of Bersabee with a bottle. After it is empty the well supplies water for the same boy. The naming in chapter 16 identifies him as Ismael. The place where he lives and the country from which his mother takes a wife are distinct. -/
theorem hagar (son : Talmud.Person → Talmud.Person)
    (child : son Catalog.hagar = Catalog.ishmael)
    (sent : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (journey : sent Catalog.abraham Catalog.hagar Catalog.beersheba)
    (water : Talmud.Person → Nat → Nat)
    (dry refill : Nat)
    (spent : water Catalog.hagar dry = 0)
    (well : 0 < water Catalog.hagar refill)
    (drink : Talmud.Person → Talmud.Person → Nat → Prop)
    (offer : drink Catalog.hagar (son Catalog.hagar) refill)
    (home originOfWife : Talmud.Person → Catalog.Entry)
    (homeIn : home (son Catalog.hagar) = Catalog.paran)
    (marriage : originOfWife (son Catalog.hagar) = Catalog.egypt) :
    sent Catalog.abraham Catalog.hagar Catalog.beersheba ∧ water Catalog.hagar dry < water Catalog.hagar refill ∧
    drink Catalog.hagar Catalog.ishmael refill ∧ home Catalog.ishmael ≠ originOfWife Catalog.ishmael := by
  rw [← child,spent,homeIn,marriage]
  exact ⟨journey,well,offer,by decide⟩

/-! Gen.24.10 Gen.24.11 Gen.24.12 Gen.24.13 Gen.24.14 Gen.24.15 Gen.24.16 Gen.24.17 Gen.24.18 Gen.24.19 Gen.24.20 Gen.24.21 Gen.24.22 Gen.24.23 Gen.24.24 Gen.24.25 Gen.24.26 Gen.24.27 | rebekah bethuel milcah nahor abraham mesopotamia isaac | Does Rebecca’s response at the well also establish that the servant has found Abraham’s kin?
Rebecca gives water to the traveller and offers water for the camels. The kinship claim has an additional source. She names Bathuel, Melcha and Nachor, who is identified as Abraham’s brother. The inference combines the two sorts of evidence. -/
theorem pitcher (father mother husband : Talmud.Person → Talmud.Person)
    (brother : Talmud.Person → Talmud.Person → Prop)
    (line : father Catalog.rebekah = Catalog.bethuel)
    (family : mother Catalog.bethuel = Catalog.milcah)
    (house : husband Catalog.milcah = Catalog.nahor)
    (kin : brother Catalog.nahor Catalog.abraham)
    (city : Talmud.Person → Catalog.Entry)
    (place : city Catalog.nahor = Catalog.mesopotamia)
    (drink camels sign : Talmud.Person → Prop)
    (asked : ∀ p, drink p → camels p → sign p)
    (cup : drink Catalog.rebekah)
    (offer : camels Catalog.rebekah)
    (intended : Talmud.Person → Talmud.Person)
    (master : intended Catalog.abraham = Catalog.isaac) :
    sign Catalog.rebekah ∧ brother (husband (mother (father Catalog.rebekah))) Catalog.abraham ∧
    city (husband (mother (father Catalog.rebekah))) = Catalog.mesopotamia ∧
    intended Catalog.abraham ≠ father Catalog.rebekah := by
  rw [line,family,house,master]
  exact ⟨asked _ cup offer,kin,place,by decide⟩

/-! Gen.26.15 Gen.26.16 Gen.26.17 Gen.26.18 Gen.26.19 Gen.26.20 Gen.26.21 Gen.26.22 | abimelech-h0040g isaac gerar philistia abraham esek sitnah rehoboth-h7344g | Does restoration of Abraham’s wells settle the disputes about Isaac’s new digging?
After Abimelech sends Isaac away, he reopens the wells stopped by the Palestines. The next three names refer to separate episodes. Calumny and Enmity record quarrels. Latitude is the first in that sequence without a quarrel. The place names use their catalog equivalents. -/
theorem room (depart : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (away : depart Catalog.«abimelech-h0040g» Catalog.isaac Catalog.gerar)
    (stopped : Catalog.Entry → Talmud.Person → Prop)
    (blocked : stopped Catalog.philistia Catalog.abraham)
    (restores : Talmud.Person → Talmud.Person → Prop)
    (opened : restores Catalog.isaac Catalog.abraham)
    (wells : List Catalog.Entry)
    (names : wells = [Catalog.esek,Catalog.sitnah,Catalog.«rehoboth-h7344g»])
    (claimed : Catalog.Entry → Catalog.Entry → Bool)
    (a : claimed Catalog.gerar Catalog.esek = true)
    (b : claimed Catalog.gerar Catalog.sitnah = true)
    (c : claimed Catalog.gerar Catalog.«rehoboth-h7344g» = false) :
    depart Catalog.«abimelech-h0040g» Catalog.isaac Catalog.gerar ∧ stopped Catalog.philistia Catalog.abraham ∧
    restores Catalog.isaac Catalog.abraham ∧ wells.filter (claimed Catalog.gerar) = [Catalog.esek,Catalog.sitnah] ∧
    wells.find? (fun w => !(claimed Catalog.gerar w)) = some Catalog.«rehoboth-h7344g» := by
  rw [names]
  refine ⟨away,blocked,opened,?_,?_⟩ <;> simp [a,b,c]

/-! Gen.32.9 Gen.32.10 Gen.32.11 Gen.32.12 Gen.32.22 Gen.32.23 Gen.32.24 Gen.32.25 Gen.32.26 Gen.32.27 Gen.32.28 Gen.32.29 Gen.32.30 Gen.32.31 | israel jordan jabbok peniel | Which crossing belongs to the prayer and which to the night of wrestling?
Jacob recalls a crossing of the Jordan with his staff. He later sends his household across the Jaboc and is alone when he wrestles. The name Israel is given before he calls the place Phanuel. The prayer and the night scene therefore describe distinct points in his journey. -/
theorem ford (cross : Talmud.Person → Catalog.Entry → Nat)
    (alone named : Talmud.Person → Nat)
    (place : Talmud.Person → Catalog.Entry)
    (memory : cross Catalog.israel Catalog.jordan < cross Catalog.israel Catalog.jabbok)
    (house : cross Catalog.israel Catalog.jabbok < alone Catalog.israel)
    (blessing : alone Catalog.israel < named Catalog.israel)
    (here : place Catalog.israel = Catalog.peniel) :
    Catalog.jordan ≠ Catalog.jabbok ∧ cross Catalog.israel Catalog.jordan < alone Catalog.israel ∧
    cross Catalog.israel Catalog.jabbok < named Catalog.israel ∧ place Catalog.israel ≠ Catalog.jabbok := by
  rw [here]
  exact ⟨by decide,Nat.lt_trans memory house,Nat.lt_trans house blessing,by decide⟩

/-! Exo.2.1 Exo.2.2 Exo.2.3 Exo.2.4 Exo.2.5 Exo.2.6 Exo.2.7 Exo.2.8 Exo.2.9 Exo.2.10 Exo.6.20 | moses jochebed amram levi hebrews daughter-of-pharaoh-h6547o nile pharaoh-h6547i | Whom does the child’s sister bring back to Pharao’s daughter?
The child is recognized as Hebrew and the sister offers a Hebrew nurse. The princess agrees. The woman she brings is also the child’s mother. Reading this scene with the genealogy identifies the parents from Levi’s house and distinguishes the princess from the nurse. -/
theorem nurse (mother father house nurse patron : Talmud.Person → Talmud.Person)
    (family : mother Catalog.moses = Catalog.jochebed)
    (parent : father Catalog.moses = Catalog.amram)
    (line : house Catalog.amram = Catalog.levi)
    (origin : Talmud.Person → Catalog.Entry)
    (child : origin Catalog.moses = Catalog.hebrews)
    (river : Talmud.Person → Catalog.Entry)
    (found : river Catalog.«daughter-of-pharaoh-h6547o» = Catalog.nile)
    (royal : father Catalog.«daughter-of-pharaoh-h6547o» = Catalog.«pharaoh-h6547i»)
    (commission : patron Catalog.moses = Catalog.«daughter-of-pharaoh-h6547o»)
    (call : nurse Catalog.moses = mother Catalog.moses)
    (hebrew : origin (nurse Catalog.moses) = Catalog.hebrews) :
    house (father Catalog.moses) = Catalog.levi ∧ father (patron Catalog.moses) = Catalog.«pharaoh-h6547i» ∧
    river (patron Catalog.moses) = Catalog.nile ∧ origin (nurse Catalog.moses) = origin Catalog.moses ∧
    nurse Catalog.moses = Catalog.jochebed ∧ patron Catalog.moses ≠ nurse Catalog.moses := by
  rw [parent,line,commission,royal,found,child,hebrew,call,family]
  decide

/-! Exo.7.15 Exo.7.16 Exo.7.17 Exo.7.18 Exo.7.19 Exo.7.20 Exo.7.21 | moses pharaoh hebrews aaron egypt nile | Which effects at the river bear out the warning to Pharao?
Moses is sent to Pharao and relays the instruction to Aaron concerning the waters of Egypt. The sign in the river is followed by dead fish and the inability to drink. Both effects concern the Nile. A statement about the river alone does not identify every pool as a river. -/
theorem river (warn : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (warning : warn Catalog.moses Catalog.pharaoh Catalog.hebrews)
    (order : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (command : order Catalog.moses Catalog.aaron Catalog.egypt)
    (river : Catalog.Entry → Catalog.Entry)
    (place : river Catalog.egypt = Catalog.nile)
    (blood fishDie potable : Catalog.Entry → Prop)
    (sign : blood Catalog.nile)
    (effects : ∀ s, blood s → fishDie s ∧ ¬potable s) :
    warn Catalog.moses Catalog.pharaoh Catalog.hebrews ∧ order Catalog.moses Catalog.aaron Catalog.egypt ∧
    fishDie (river Catalog.egypt) ∧ ¬potable (river Catalog.egypt) := by
  rw [place]
  exact ⟨warning,command,effects _ sign⟩

/-! Exo.15.22 Exo.15.23 Exo.15.24 Exo.15.25 Exo.15.26 Exo.15.27 | moses israel red-sea shur marah elim egypt | Which observations belong at Mara and which at Elim?
Moses leads Israel away from the Red Sea through Sur. Bitter water is made sweet at Mara. The warning about the afflictions of Egypt belongs to the same scene. The twelve springs and seventy palms are counted at Elim. The two reports cannot describe an unchanged supply at Mara. -/
theorem elim (leads : Talmud.Person → Talmud.Person → List Catalog.Entry)
    (route : leads Catalog.moses Catalog.israel = [Catalog.«red-sea»,Catalog.shur,Catalog.marah,Catalog.elim])
    (sweet : Catalog.Entry → Nat → Prop)
    (before after : Nat)
    (bitter : ¬sweet Catalog.marah before)
    (healed : sweet Catalog.marah after)
    (warns : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (evils : warns Catalog.israel Catalog.marah Catalog.egypt)
    (counts : Catalog.Entry → Nat × Nat)
    (rest : counts Catalog.elim = (12,70)) :
    ((leads Catalog.moses Catalog.israel).drop 2) = [Catalog.marah,Catalog.elim] ∧ before ≠ after ∧
    warns Catalog.israel Catalog.marah Catalog.egypt ∧ (counts Catalog.elim).1 < (counts Catalog.elim).2 ∧ Catalog.marah ≠ Catalog.elim := by
  rw [route,rest]
  exact ⟨rfl,fun h => bitter (h.symm ▸ healed),evils,by decide,by decide⟩

/-! Num.20.7 Num.20.8 Num.20.9 Num.20.10 Num.20.11 Num.20.12 Num.20.13 | moses meribah israel aaron | Does providing water for Israel and the cattle entail permission to lead the people into the land?
Moses strikes the rock twice. People and animals drink. The judgment at the Water of contradiction excludes Moses and Aaron from bringing the congregation in. The successful provision of water and the exclusion are consistent within this account. -/
theorem meribah (blows : Talmud.Person → Catalog.Entry → Nat)
    (struck : blows Catalog.moses Catalog.meribah = 2)
    (drank : Talmud.Person → Catalog.Entry → Prop)
    (herds : Catalog.Entry → Prop)
    (people : drank Catalog.israel Catalog.meribah)
    (cattle : herds Catalog.meribah)
    (lead : Talmud.Person → Talmud.Person → Prop)
    (excluded : ∀ p ∈ [Catalog.moses,Catalog.aaron], ¬lead p Catalog.israel) :
    blows Catalog.moses Catalog.meribah = 2 ∧ ¬(drank Catalog.israel Catalog.meribah ∧ herds Catalog.meribah →
      lead Catalog.moses Catalog.israel ∨ lead Catalog.aaron Catalog.israel) := by
  refine ⟨struck,fun rule => ?_⟩
  rcases rule ⟨people,cattle⟩ with h | h
  · exact excluded Catalog.moses (by decide) h
  · exact excluded Catalog.aaron (by decide) h

end Bible.EpisodeWells
