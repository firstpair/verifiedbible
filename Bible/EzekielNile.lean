import Bible.Catalog

namespace Bible.EzekielNile

/-! Ezk.29.1 Ezk.29.2 Ezk.29.3 Ezk.29.4 Ezk.29.5 Ezk.29.9 | hophra egypt nile | Is the object of making the same in both river boasts in this edition?
The dated oracle to Pharaoh of Egypt describes the dragon in its rivers. The Douay says “I made myself” in verse 3 and “I made it” in verse 9. Both claim the river. Using the Pharaoh and Nile keys keeps the two objects of making distinct. -/
theorem boast :
    let king := (Catalog.hophra.slug,Catalog.egypt.slug)
  let first := (king,Catalog.nile.slug,king.1)
  let later := (king,Catalog.nile.slug,Catalog.nile.slug)
  first.1 = later.1 ∧ first.2.1 = later.2.1 ∧ first.2.2 ≠ later.2.2 := by
  decide

/-! Ezk.29.3 Ezk.29.4 Ezk.29.5 | nile | Why do the fish leave the river along with the dragon?
The bridle draws the dragon out and fish cling to its scales. The following scene puts both in the desert. Modelling attachment through the transfer, a fish that starts in the river and remains attached ends outside it. The inference is limited to such fish. -/
theorem scales (fish attached outOf : Catalog.Entry → Nat → Prop)
    (drawn : Catalog.Entry → Prop)
    (dragon : drawn Catalog.nile)
    (scales : ∀ p, fish Catalog.nile p → attached Catalog.nile p)
    (transfer : ∀ p, drawn Catalog.nile → attached Catalog.nile p → outOf Catalog.nile p) :
    ¬ ∃ p, fish Catalog.nile p ∧ ¬ outOf Catalog.nile p := by
  grind

/-! Ezk.29.6 Ezk.29.7 Ezk.29.8 | israel egypt | What does the reed comparison say about the cost of relying on Egypt?
Israel grasps and leans on a reed. It breaks, wounds and gives way. The following sword extends the sentence to the land. If a dependable support must not injure someone who leans on it, the injury itself rules out dependability. -/
theorem reed (leans hurt : Talmud.Person → Catalog.Entry → Prop)
    (reliable : Catalog.Entry → Prop)
    (support : leans Catalog.israel Catalog.egypt)
    (breaks : leans Catalog.israel Catalog.egypt → hurt Catalog.israel Catalog.egypt)
    (safe : ∀ p s, reliable s → leans p s → ¬ hurt p s) : ¬ reliable Catalog.egypt := by
  grind

/-! Ezk.29.9 Ezk.29.10 Ezk.29.11 Ezk.29.12 | egypt syene cush migdol | What geographical order is supplied by the two readings of the southern limit?
The sentence against Egypt and its rivers runs to the border of Ethiopia. The Douay has the tower of Syene, while the Hebrew reading supplies Migdol and Syene. Keeping the two itineraries leaves a common last pair of labels for Syene and Cush, without forcing two separate towns into the English phrase. -/
theorem syene :
    let english := [Catalog.egypt,Catalog.syene,Catalog.cush]
  let indexed := [Catalog.egypt,Catalog.migdol,Catalog.syene,Catalog.cush]
  english.drop 1 = indexed.drop 2 ∧ Catalog.migdol ∉ english ∧ indexed.length = english.length + 1 := by
  decide

/-! Ezk.29.11 Ezk.29.12 Ezk.29.13 Ezk.29.14 Ezk.29.15 Ezk.29.16 | egypt pathros israel | What does the end of the forty years restore?
After forty years of desolation and dispersal the Egyptians are gathered in Phatures. Their kingdom remains low and ceases to be Israel’s confidence. Date and destination belong to restoration, while reliance and rule over other nations do not follow from return. -/
theorem forty (start : Nat)
    (back : Catalog.Entry → Catalog.Entry → Nat)
    (trusted : Talmud.Person → Catalog.Entry → Nat → Prop)
    (date : back Catalog.egypt Catalog.pathros = start + 40)
    (independent : ∀ t, back Catalog.egypt Catalog.pathros ≤ t → ¬ trusted Catalog.israel Catalog.egypt t) :
    back Catalog.egypt Catalog.pathros - start = 40 ∧ ¬ trusted Catalog.israel Catalog.egypt (start + 40) := by
  constructor
  · omega
  · exact independent _ (by omega)

/-! Ezk.29.1 Ezk.29.17 Ezk.29.18 Ezk.29.19 Ezk.29.20 Ezk.29.21 | nebuchadnezzar babylon tyre egypt israel | Does the place named as payment coincide with the place of the army’s labour?
The notice of year twenty-seven follows one in year ten. Nabuchodonosor of Babylon has rendered hard service at Tyre without pay there. Egypt is assigned for wages. The concluding promise concerns Israel and the prophet’s speech. Identifying the field of labour with the source of wages would give incompatible claims about payment. -/
theorem wages (king : Talmud.Person → Catalog.Entry → Prop)
    (paid served : Talmud.Person → Catalog.Entry → Prop)
    (promised : Talmud.Person → Prop)
    (reign : king Catalog.nebuchadnezzar Catalog.babylon)
    (labour : served Catalog.nebuchadnezzar Catalog.tyre ∧ ¬ paid Catalog.nebuchadnezzar Catalog.tyre)
    (wage : paid Catalog.nebuchadnezzar Catalog.egypt)
    (horn : promised Catalog.israel) :
    promised Catalog.israel ∧ ∃ k, king k Catalog.babylon ∧ served k Catalog.tyre ∧ paid k Catalog.egypt ∧ Catalog.tyre ≠ Catalog.egypt := by
  exact ⟨horn,_,reign,labour.1,wage,fun h => labour.2 (h.symm ▸ wage)⟩

/-! Ezk.30.1 Ezk.30.2 Ezk.30.3 Ezk.30.4 Ezk.30.5 Ezk.30.6 Ezk.30.7 Ezk.30.8 | cush libya lydia-region lud arabia egypt migdol syene | Why does the number of directory keys differ from the number of allies named in the English line?
The day against Egypt extends to those who uphold her, with Syene and the Migdol reading marking the extent. Ethiopia, Libya, Lydia and Chub include two surface names under Libya. Lud and the Lydia region are separate annotations, and Arabia belongs to a concordance reading of the mixed crowd. Distinct names and distinct keys measure different things. -/
theorem allies :
    let written := [("Ethiopia",Catalog.cush.slug),("Libya",Catalog.libya.slug),("Lydia",Catalog.«lydia-region».slug),("Chub",Catalog.libya.slug)]
  let indexed := (written.map Prod.snd ++ [Catalog.lud.slug,Catalog.arabia.slug]).eraseDups
  let region := [Catalog.egypt.slug,Catalog.migdol.slug,Catalog.syene.slug]
  written.length = 4 ∧ (written.map Prod.snd).eraseDups.length = 3 ∧ indexed.length = 5 ∧ region.any indexed.contains = false := by
  decide

/-! Ezk.30.4 Ezk.30.9 Ezk.30.10 Ezk.30.11 Ezk.30.12 | cush nebuchadnezzar babylon egypt nile | Do the ships carrying alarm to Ethiopia identify the agent of the blow against Egypt?
Messengers in ships disturb the confidence of Ethiopia on Egypt’s day. The next word names Nabuchodonosor of Babylon as the agent of the blow against Egypt, followed by the drying of the river channels. The recipient of the maritime warning is distinct from the kingdom of the army and the land struck. -/
theorem ships (warned struck dry : Catalog.Entry → Prop)
    (rules : Talmud.Person → Catalog.Entry → Prop)
    (byShip : warned Catalog.cush)
    (king : rules Catalog.nebuchadnezzar Catalog.babylon)
    (blow : struck Catalog.egypt)
    (channels : dry Catalog.nile) :
    warned Catalog.cush ∧ rules Catalog.nebuchadnezzar Catalog.babylon ∧ struck Catalog.egypt ∧ dry Catalog.nile ∧ Catalog.cush.slug ∉ [Catalog.babylon.slug,Catalog.egypt.slug] := by
  exact ⟨byShip,king,blow,channels,by decide⟩

/-! Ezk.30.13 Ezk.30.14 Ezk.30.15 Ezk.30.16 | egypt memphis pathros tahpanhes alexandria pelusium zoan thebes | How many sites in the fire and judgement sequence change keys between the Douay and the Hebrew?
Both sequences begin with Memphis and Phatures. At verse 14 Douay Taphnis and Alexandria correspond to Zoan and No in Hebrew, the latter indexed as Thebes. Alexandria and No recur in verses 15 and 16, while Pelusium and Memphis retain their keys. Thus two distinct substitutions affect four slots. -/
theorem cities (land : Catalog.Entry → Prop)
    (oracle : land Catalog.egypt) :
    let en := [Catalog.memphis,Catalog.pathros,Catalog.tahpanhes,Catalog.alexandria,Catalog.pelusium,Catalog.alexandria,Catalog.pelusium,Catalog.alexandria,Catalog.memphis]
  let he := [Catalog.memphis,Catalog.pathros,Catalog.zoan,Catalog.thebes,Catalog.pelusium,Catalog.thebes,Catalog.pelusium,Catalog.thebes,Catalog.memphis]
  let changes := (en.zip he).filter (fun p => p.1 != p.2)
  land Catalog.egypt ∧ en.length = he.length ∧ changes.length = 4 ∧ changes.eraseDups = [(Catalog.tahpanhes,Catalog.zoan),(Catalog.alexandria,Catalog.thebes)] := by
  refine ⟨oracle,?_⟩
  decide

/-! Ezk.30.14 Ezk.30.17 Ezk.30.18 Ezk.30.19 | tahpanhes zoan on pi-beseth egypt | Why does looking up Taphnis require attention to the verse number?
Heliopolis and Bubastus are paired in verse 17. The next verse places the breaking of Egypt’s sceptres at Taphnis. The Hebrew city there has the Tahpanhes key, whereas the earlier fire at Taphnis has the Zoan key in Hebrew. A single spelling substitution across the chapter would miss the second match. -/
theorem taphnis :
    let early := (Catalog.tahpanhes,Catalog.zoan)
  let late := (Catalog.tahpanhes,Catalog.tahpanhes)
  let between := [Catalog.on,Catalog.«pi-beseth»]
  early.1 = late.1 ∧ early.2 ≠ late.2 ∧ early.2 ∉ between ∧ late.2 ∉ between ∧ Catalog.egypt ∉ between := by
  decide

/-! Ezk.30.20 Ezk.30.21 Ezk.30.22 Ezk.30.23 Ezk.30.24 Ezk.30.25 Ezk.30.26 | hophra egypt babylon | Which king is able to hold the sword when the two descriptions are combined?
In year eleven the unbound broken arm of Pharaoh cannot regain the grip. Egypt is scattered as the arms of Babylon’s king are strengthened and receive the sword. Assigning possession at this point to the king’s realm gives two different outcomes. -/
theorem arms (holds : Catalog.Entry → Prop)
    (king : Talmud.Person → Catalog.Entry → Prop)
    (canGrip : Talmud.Person → Prop)
    (pharaoh : king Catalog.hophra Catalog.egypt)
    (broken : ¬ canGrip Catalog.hophra)
    (need : ∀ k c, king k c → holds c → canGrip k)
    (given : holds Catalog.babylon) :
    holds Catalog.babylon ∧ ¬ holds Catalog.egypt ∧ Catalog.babylon ≠ Catalog.egypt := by
  grind

/-! Ezk.31.1 Ezk.31.2 Ezk.31.3 Ezk.31.4 Ezk.31.5 Ezk.31.6 Ezk.31.7 Ezk.31.8 Ezk.31.9 | hophra egypt eden assyria lebanon | Why is the cedar chosen for the comparison with Pharaoh?
The question to Egypt’s king is answered with Assyria as a cedar in Libanus. Waters and the deep nourish roots, wide branches shelter birds, beasts and nations, and the trees of paradise are envious. If none in Eden exceeds it in height, every taller candidate must come from outside that comparison set. -/
theorem cedar (king : Talmud.Person → Catalog.Entry → Prop)
    (tree : Catalog.Entry → Catalog.Entry → Nat)
    (inGarden : Catalog.Entry → Nat → Prop)
    (address : king Catalog.hophra Catalog.egypt)
    (height : ∀ h, inGarden Catalog.eden h → h ≤ tree Catalog.assyria Catalog.lebanon) :
    king Catalog.hophra Catalog.egypt ∧ ∀ h, tree Catalog.assyria Catalog.lebanon < h → ¬ inGarden Catalog.eden h := by
  grind

/-! Ezk.31.6 Ezk.31.10 Ezk.31.11 Ezk.31.12 Ezk.31.13 Ezk.31.14 |  | Does the presence of birds and beasts prove that the tree still stands?
Height breeds pride, strangers fell the tree and peoples withdraw from its shade. Birds and animals occupy its ruins. The continuing presence of animals cannot distinguish intact branches from fallen ones, even for a tree nourished by water. -/
theorem shelter (animals stands : Nat → Prop)
    (growth : animals 0 ∧ stands 0)
    (ruins : animals 1 ∧ ¬ stands 1) : ¬ ∃ f : Prop → Prop, ∀ t, stands t ↔ f (animals t) := by
  intro ⟨f,h⟩
  have same : animals 0 = animals 1 := propext ⟨fun _ => ruins.1,fun _ => growth.1⟩
  have first := (h 0).mp growth.2
  rw [same] at first
  exact ruins.2 ((h 1).mpr first)

/-! Ezk.31.14 Ezk.31.15 Ezk.31.16 Ezk.31.17 Ezk.31.18 | lebanon eden hophra | What reversal in the role of water accompanies the fall?
The high tree had risen by abundant water. At its descent the deep covers it and the rivers are withheld. Libanus mourns and the trees of Eden appear below. The closing address applies the descent to Pharaoh. A shared end does not make the three subjects identical. -/
theorem deep (mourns below : Catalog.Entry → Prop)
    (falls : Talmud.Person → Prop)
    (grief : mourns Catalog.lebanon)
    (trees : below Catalog.eden)
    (endOfComparison : below Catalog.eden → falls Catalog.hophra) :
    mourns Catalog.lebanon ∧ falls Catalog.hophra ∧ [Catalog.lebanon.slug,Catalog.eden.slug,Catalog.hophra.slug].Nodup := by
  exact ⟨grief,endOfComparison trees,by decide⟩

/-! Ezk.32.1 Ezk.32.2 Ezk.32.3 Ezk.32.4 Ezk.32.5 Ezk.32.6 | hophra egypt | How does the place of the dragon change in the lament for Pharaoh?
The king of Egypt is likened to a lion and a sea dragon churning the rivers. A net drawn up by many peoples carries the figure onto open land. The spreading of flesh and blood over hills and channels follows that removal. The point of capture separates the two settings. -/
theorem net (king : Talmud.Person → Catalog.Entry → Prop)
    (water land : Talmud.Person → Nat)
    (haul : Nat)
    (address : king Catalog.hophra Catalog.egypt)
    (sequenceOfEvents : water Catalog.hophra < haul ∧ haul < land Catalog.hophra) :
    king Catalog.hophra Catalog.egypt ∧ water Catalog.hophra + 2 ≤ land Catalog.hophra := by
  grind

/-! Ezk.32.7 Ezk.32.8 Ezk.32.9 Ezk.32.10 Ezk.32.11 Ezk.32.12 | babylon egypt | Why does the fear of other kings extend beyond the land that is struck?
The darkened heavens over the land are followed by astonishment among distant peoples and trembling kings. The sword is assigned to the king of Babylon and the defeat to Egypt. If even one distant observer trembles, the effect is wider than the named place of defeat. -/
theorem darkness (strikes : Catalog.Entry → Catalog.Entry → Prop)
    (fears : Catalog.Entry → Prop)
    (agent : strikes Catalog.babylon Catalog.egypt)
    (kings : ∃ p, p ≠ Catalog.egypt ∧ fears p) :
    strikes Catalog.babylon Catalog.egypt ∧ ¬ ∀ p, fears p → p = Catalog.egypt := by
  grind

/-! Ezk.32.2 Ezk.32.13 Ezk.32.14 Ezk.32.15 Ezk.32.16 | egypt | Can the now clear rivers be read as evidence that Egypt’s inhabitants have prospered?
After the trampling of the streams, the feet and hooves that stir the water disappear. The rivers flow like oil amid desolation. The lament thus supplies a case where clear water accompanies loss of population, defeating the proposed inference. -/
theorem clear (trampled clear desolate : Catalog.Entry → Prop)
    (still : ¬ trampled Catalog.egypt)
    (flow : ¬ trampled Catalog.egypt → clear Catalog.egypt)
    (lament : desolate Catalog.egypt) : ¬ ∀ p, clear p → ¬ desolate p := by
  grind

/-! Ezk.32.1 Ezk.32.17 Ezk.32.18 Ezk.32.19 Ezk.32.20 Ezk.32.21 | egypt | Can the interval between the laments be read off from the two days of the month?
The first lament in year twelve specifies month twelve, day one. The next word about Egypt descending to the pit gives day fifteen and year twelve without a month number in this text. Fourteen days follows if both dates are in the same month. The two stated day numbers alone leave that premise open. -/
theorem twoDates :
    let first := (Catalog.egypt,12,12,1)
  let observed := fun m : Nat => (Catalog.egypt,12,m,15)
  let reported := fun r : Catalog.Entry × Nat × Nat × Nat => (r.1,r.2.1,r.2.2.2)
  reported (observed 11) = reported (observed 12) ∧ (observed 11).2.2.1 ≠ first.2.2.1 ∧ (observed 12).2.2.1 = first.2.2.1 ∧ (observed 12).2.2.2 - first.2.2.2 = 14 := by
  decide

/-! Ezk.32.22 Ezk.32.23 Ezk.32.24 Ezk.32.25 Ezk.32.26 Ezk.32.27 Ezk.32.28 Ezk.32.29 Ezk.32.30 | assyria elam meshech-tubal edom sidon meshech tubal | How should the joint name Mosoch and Thubal be counted among the groups in the pit?
Assur and Elam are followed by the pair Mosoch and Thubal, then Edom and the northern princes with the group indexed as Sidon. The concordance supplies a joint key as well as individual keys for the pair. Expanding the joint key adds one name to this selected list without adding another contingent. -/
theorem pit :
    let groups := [Catalog.assyria,Catalog.elam,Catalog.«meshech-tubal»,Catalog.edom,Catalog.sidon]
  let expanded := groups.flatMap (fun g => if g == Catalog.«meshech-tubal» then [Catalog.meshech,Catalog.tubal] else [g])
  expanded.Nodup ∧ Catalog.«meshech-tubal» ∉ expanded ∧ expanded.length = groups.length + 1 := by
  decide

/-! Ezk.32.21 Ezk.32.31 Ezk.32.32 | hophra | Does the comfort Pharaoh takes from seeing others change his place among the slain?
The mighty speak from below. Pharaoh sees the companies there and receives comfort concerning his own multitude, yet his place with the slain is stated again. Consolation and continued defeat occur together in the closing lines. -/
theorem comfort (comforted fallen : Talmud.Person → Prop)
    (sees : comforted Catalog.hophra)
    (place : fallen Catalog.hophra) : ¬ ∀ p, comforted p → ¬ fallen p := by
  grind

end Bible.EzekielNile
