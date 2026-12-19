import Bible.Catalog

namespace Bible.EzekielGog

/-! Ezk.38.1 Ezk.38.2 Ezk.38.3 Ezk.38.4 Ezk.38.5 Ezk.38.6 Ezk.38.7 | gog magog meshech tubal persia cush libya gomer beth-togarmah | How many keys describe the leader and land, and which ones belong to the allied companies?
Gog is addressed as prince in relation to Mosoch and Thubal, with Magog named as his land. The ensuing companies come from Persia, Ethiopia, Libya, Gomer and the house of Thogorma. Counting the five allied headings separately avoids counting Gog’s own name and land as two extra companies. -/
theorem command :
    let command := [Catalog.gog.slug,Catalog.magog.slug,Catalog.meshech.slug,Catalog.tubal.slug]
  let allies := [Catalog.persia.slug,Catalog.cush.slug,Catalog.libya.slug,Catalog.gomer.slug,Catalog.«beth-togarmah».slug]
  command.Nodup ∧ allies.Nodup ∧ allies.length = 5 ∧ command.any allies.contains = false := by
  decide

/-! Ezk.38.8 Ezk.38.9 Ezk.38.10 Ezk.38.11 Ezk.38.12 Ezk.38.13 | sheba dedan tarshish israel | Does asking about the intended plunder put the merchants among the attacking force?
After many days the force rises like a storm against Israel’s unwalled settlements. The plan is to take spoil. Saba, Dedan and the merchants of Tharsis ask about that plan. Their words can be represented without assigning any of the questioners to the besieging force. -/
theorem spoils (ask : Catalog.Entry → Talmud.Person → Prop)
    (question : ∀ p ∈ [Catalog.sheba,Catalog.dedan,Catalog.tarshish], ask p Catalog.israel) :
    ∃ attacks : Catalog.Entry → Talmud.Person → Prop, ∀ p ∈ [Catalog.sheba,Catalog.dedan,Catalog.tarshish], ask p Catalog.israel ∧ ¬ attacks p Catalog.israel := by
  exact ⟨fun _ _ => False,fun p hp => ⟨question p hp,id⟩⟩

/-! Ezk.38.8 Ezk.38.9 Ezk.38.14 Ezk.38.15 Ezk.38.16 Ezk.38.17 | gog israel | What does the second comparison to a cloud add to the earlier one?
The first compares the multitude to storm and cloud as it rises. The second places Gog’s approach from the north over Israel, connects it to earlier prophetic speech and makes the event visible to nations. The storm and the cloud need not denote separate invasions. -/
theorem cloud (comes : Talmud.Person → Talmud.Person → Nat → Prop)
    (storm cloud : Nat → Prop)
    (described : ∃ t, comes Catalog.gog Catalog.israel t ∧ storm t ∧ cloud t) :
    ¬ ∀ a b, comes Catalog.gog Catalog.israel a → comes Catalog.gog Catalog.israel b → storm a → cloud b → a ≠ b := by
  obtain ⟨t,h,s,c⟩ := described
  exact fun splitDates => splitDates t t h h s c rfl

/-! Ezk.38.18 Ezk.38.19 Ezk.38.20 Ezk.38.21 Ezk.38.22 Ezk.38.23 | gog israel | How far does the shaking at Gog’s approach reach beyond land animals?
Gog’s coming upon Israel is followed by trembling that includes fish and birds as well as beasts, creeping things and people. Walls also fall. The following sword, pestilence, blood, violent rain, hail, fire and brimstone are means of judgement, distinct from the list of those shaken. -/
theorem creatures (comes : Talmud.Person → Talmud.Person → Prop)
    (day : comes Catalog.gog Catalog.israel) :
    let shaken := ["fish","birds","beasts","creeping things","people"]
  let blows := ["sword","pestilence","blood","rain","hail","fire","brimstone"]
  comes Catalog.gog Catalog.israel ∧ shaken.take 2 = ["fish","birds"] ∧ shaken.length = 5 ∧ blows.length = 7 ∧ shaken.any blows.contains = false := by
  refine ⟨day,?_⟩
  decide

/-! Ezk.39.1 Ezk.39.2 Ezk.39.3 Ezk.39.4 Ezk.39.5 | gog meshech tubal israel | What happens to the two parts of the archer’s equipment on the mountains?
The address to Gog repeats Mosoch and Thubal, then brings him to the mountains of Israel. The left hand loses the bow and the right the arrows. If shooting needs both, restoring only one cannot restore that capacity before the fall. -/
theorem hands (prince : Talmud.Person → Catalog.Entry → Prop)
    (against : Talmud.Person → Talmud.Person → Prop)
    (command : prince Catalog.gog Catalog.meshech ∧ prince Catalog.gog Catalog.tubal)
    (land : against Catalog.gog Catalog.israel)
    (bow arrows shoot : Prop)
    (need : shoot → bow ∧ arrows) :
    prince Catalog.gog Catalog.meshech ∧ prince Catalog.gog Catalog.tubal ∧ against Catalog.gog Catalog.israel ∧ ((bow ∧ ¬ arrows) ∨ (arrows ∧ ¬ bow) → ¬ shoot) := by
  grind

/-! Ezk.39.6 Ezk.39.7 Ezk.39.8 | magog israel gentile | Is the fire confined to Magog?
Magog and those living securely on the islands are both addressed. Recognition of the name is then attributed to Israel and to the Gentiles. If an inhabited island is distinct from Magog and included in the fire, the geographical consequence cannot be limited to Magog alone. -/
theorem islands (burns island : Catalog.Entry → Prop)
    (knownIn : Talmud.Person → Prop)
    (knownTo : Catalog.Entry → Prop)
    (main : burns Catalog.magog)
    (coasts : ∀ p, island p → burns p)
    (other : ∃ p, island p ∧ p ≠ Catalog.magog)
    (sign : knownIn Catalog.israel ∧ knownTo Catalog.gentile) :
    (knownIn Catalog.israel ∧ knownTo Catalog.gentile) ∧ ∃ p, burns p ∧ burns Catalog.magog ∧ p ≠ Catalog.magog := by
  obtain ⟨p,h,k⟩ := other
  exact ⟨sign,p,coasts p h,main,k⟩

/-! Ezk.39.9 Ezk.39.10 Ezk.39.11 Ezk.39.12 Ezk.39.13 Ezk.39.14 | israel | Do the seven years of fuel and seven months of burial give the same end date?
The people of Israel use arms for fuel instead of forest wood for seven years. Burial occupies seven months before the further search. Even under a shared start and a lower bound of twelve months per year, the end of the fuel period is at least seventy-seven months after the end of the first burial period. -/
theorem twoSevens (start : Talmud.Person → Nat)
    (perYear burn bury : Nat)
    (months : 12 ≤ perYear)
    (fuel : burn = start Catalog.israel + 7 * perYear)
    (burial : bury = start Catalog.israel + 7) : bury + 77 ≤ burn := by
  omega

/-! Ezk.39.11 Ezk.39.15 Ezk.39.16 | travelers-valley hamon-gog-valley gog israel hamonah | How can a search under the earlier valley name recover a later burial reference?
The valley of the travellers east of the sea in Israel receives the name Valley of the Multitude of Gog. A later marker sends buriers there. Treating the two names as denoting one valley preserves the burial destination. Amona is the name assigned to the city. -/
theorem valley (denotes : Catalog.Entry → Nat)
    (burial : Talmud.Person → Talmud.Person → Nat)
    (named : denotes Catalog.«travelers-valley» = denotes Catalog.«hamon-gog-valley»)
    (there : burial Catalog.gog Catalog.israel = denotes Catalog.«hamon-gog-valley») :
    burial Catalog.gog Catalog.israel = denotes Catalog.«travelers-valley» ∧ Catalog.hamonah.slug ∉ [Catalog.«travelers-valley».slug,Catalog.«hamon-gog-valley».slug] := by
  exact ⟨there.trans named.symm,by decide⟩

/-! Ezk.39.12 Ezk.39.13 Ezk.39.14 Ezk.39.15 Ezk.39.16 | hamon-gog-valley | Is marking a bone itself the final act of burial?
After the general burial, appointed searchers traverse the land. A person who sees a bone sets a sign by it until the buriers place it in the valley. At any time between placement of the sign and burial, the marker can still be needed. -/
theorem marker (found mark : Nat)
    (buriedAt : Catalog.Entry → Nat)
    (steps : found ≤ mark ∧ mark < buriedAt Catalog.«hamon-gog-valley») :
    ∃ t, found ≤ t ∧ mark ≤ t ∧ t < buriedAt Catalog.«hamon-gog-valley» := by
  exact ⟨mark,steps.1,Nat.le_refl _,steps.2⟩

/-! Ezk.39.17 Ezk.39.18 Ezk.39.19 Ezk.39.20 | israel bashan | Why should the livestock description and the gathering place have different fields?
Birds and beasts assemble on Israel’s mountains. The description invokes fat animals, indexed with Basan in the Hebrew, and explicitly names horses, riders and warriors at the table. A label associated with the animals need not locate the gathering there. -/
theorem table :
    let feast := (Catalog.israel.slug,Catalog.bashan.slug,["horses","horsemen","warriors"])
  feast.1 ≠ feast.2.1 ∧ feast.2.2.Nodup ∧ feast.2.2.length = 3 := by
  decide

/-! Ezk.39.21 Ezk.39.22 Ezk.39.23 Ezk.39.24 | israel | Do the nations and the house of Israel learn exactly the same proposition?
The nations see judgement and learn why Israel entered captivity. Israel recognizes its God from that day onward. The two contents have different logical forms. Knowledge of one event at a fixed time alone cannot establish continuing knowledge at every future time. -/
theorem knowledge (knowsCause : Talmud.Person → Nat → Prop)
    (day : Nat)
    (report : knowsCause Catalog.israel day) :
    ∃ recognizes : Talmud.Person → Nat → Prop, knowsCause Catalog.israel day ∧ recognizes Catalog.israel day ∧ ¬ ∀ t, day ≤ t → recognizes Catalog.israel t := by
  refine ⟨fun _ t => t = day,report,rfl,?_⟩
  intro h
  have := h (day+1) (by omega)
  omega

/-! Ezk.39.25 Ezk.39.26 Ezk.39.27 Ezk.39.28 Ezk.39.29 | israel | What does leaving none behind add to the announcement of a gathering?
Israel’s return follows exile and remembrance of transgression. The final promise of the spirit accompanies an explicit denial that anyone is left there. For every member of the dispersed group the denial of a remaining exile is equivalent to universal return within that group. -/
theorem allReturn (exiled returned : Talmud.Person → Nat → Prop) :
    (¬ ∃ p, exiled Catalog.israel p ∧ ¬ returned Catalog.israel p) ↔ ∀ p, exiled Catalog.israel p → returned Catalog.israel p := by
  grind

end Bible.EzekielGog
