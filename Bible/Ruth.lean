import Bible.Catalog

namespace Bible.Ruth

/-! Rut.1.1 Rut.1.2 Rut.1.3 Rut.1.4 Rut.1.5 | elimelech bethlehem judah naomi moab mahlon chilion orpah ruth | Who remains of the six people introduced during the family’s stay in Moab?
The four who leave Bethlehem in Juda are joined by two wives in Moab. Removing the three named deaths leaves Naomi, Orpha and Ruth. This count is confined to the six people in the account. -/
theorem household (home : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Talmud.Person)
    (birthplace : home Catalog.elimelech = Catalog.bethlehem)
    (district : region Catalog.bethlehem = Catalog.judah)
    (residence : Talmud.Person → Catalog.Entry)
    (stay : residence Catalog.naomi = Catalog.moab)
    (outward wives deaths : List Talmud.Person)
    (leaving : outward = [Catalog.elimelech,Catalog.naomi,Catalog.mahlon,Catalog.chilion])
    (unions : wives = [Catalog.orpah,Catalog.ruth])
    (losses : deaths = [Catalog.elimelech,Catalog.mahlon,Catalog.chilion]) :
    region (home Catalog.elimelech) = Catalog.judah ∧ residence Catalog.naomi ≠ home Catalog.elimelech ∧
    (outward ++ wives).filter (fun p => !(deaths.contains p)) = [Catalog.naomi,Catalog.orpah,Catalog.ruth] := by
  rw [birthplace, district, stay, leaving, unions, losses]
  decide

/-! Rut.1.1 Rut.1.6 Rut.1.7 Rut.1.8 Rut.1.9 Rut.1.10 | naomi bethlehem judah orpah ruth moab | Why can Naomi’s decision to go home point the two younger women in the other direction?
Naomi leaves Moab to return to Juda. If home for her means Bethlehem and for the two women it means their mothers’ houses in Moab, the advice to go home has different destinations. -/
theorem journeys (home : Talmud.Person → Catalog.Entry)
    (region : Catalog.Entry → Talmud.Person)
    (hers : home Catalog.naomi = Catalog.bethlehem)
    (district : region Catalog.bethlehem = Catalog.judah)
    (theirs : ∀ p ∈ [Catalog.orpah,Catalog.ruth], home p = Catalog.moab) :
    region (home Catalog.naomi) = Catalog.judah ∧ ∀ p ∈ [Catalog.orpah,Catalog.ruth], home p ≠ home Catalog.naomi := by
  rw [hers, district]
  refine ⟨rfl, ?_⟩
  intro p hp
  rw [theirs p hp]
  decide

/-! Rut.1.11 Rut.1.12 Rut.1.13 | naomi | Could immediate conception remove the wait for grown sons?
Naomi grants her daughters the earliest imagined start. If the time to maturity already exceeds the wait they can afford, a later birth cannot make her proposal feasible. -/
theorem waiting (time : Talmud.Person → Nat)
    (delay growing : Nat)
    (limit : time Catalog.naomi < growing) :
    time Catalog.naomi < delay + growing ∧ (delay + growing = growing ↔ delay = 0) := by
  omega

/-! Rut.1.14 Rut.1.15 Rut.1.16 Rut.1.17 Rut.1.18 | orpah naomi ruth | Can Orpha’s return establish that both women will leave Naomi?
They heard the same appeal. Orpha turned back, and Ruth stayed with Naomi. A single prediction about both women therefore fails whichever response it predicts. -/
theorem appeal (stays : Talmud.Person → Talmud.Person → Prop)
    (returned : ¬ stays Catalog.orpah Catalog.naomi)
    (clung : stays Catalog.ruth Catalog.naomi) :
    ¬ ∃ response : Prop, ∀ p ∈ [Catalog.orpah,Catalog.ruth], stays p Catalog.naomi ↔ response := by
  rintro ⟨a,h⟩
  exact returned ((h _ (by simp)).mpr ((h _ (by simp)).mp clung))

/-! Rut.1.19 Rut.1.20 Rut.1.21 Rut.1.22 | naomi ruth moab bethlehem | Can returning empty mean arriving entirely alone?
Naomi describes herself as returning empty. The account of the journey from Moab to Bethlehem names Ruth as her companion. Any interpretation excluding every companion would contradict that account. -/
theorem empty (empty : Talmud.Person → Prop)
    (withOn : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (words : empty Catalog.naomi)
    (companion : withOn Catalog.ruth Catalog.naomi Catalog.moab Catalog.bethlehem) :
    ¬ (∀ p, empty p → ∀ q, ¬ withOn q p Catalog.moab Catalog.bethlehem) := by
  exact fun alone => alone _ words _ companion

/-! Rut.2.1 Rut.2.2 Rut.2.3 Rut.2.4 Rut.2.5 Rut.2.6 Rut.2.7 | boaz elimelech ruth naomi | Who knows the identity of the field’s owner?
The narrator introduces Boaz and tells the reader whose field Ruth entered. The later conversation supplies her identity to Boaz. Knowledge by the reader and knowledge by a character are separate claims. -/
theorem knowledge (reader character : Bool) :
    (reader = true ∧ character = false) ↔ ¬(reader = true → character = true) := by
  cases reader <;> cases character <;> decide

/-! Rut.2.1 Rut.2.2 Rut.2.3 Rut.2.4 Rut.2.5 Rut.2.6 Rut.2.7 | boaz ruth elimelech bethlehem naomi moab | Which two descriptions converge in the same field?
The narrator identifies the owner as a relative of Elimelech. The overseer describes the woman who came from Moab with Naomi. Substitution brings their two descriptions together without attributing the reader’s knowledge to either character. -/
theorem fieldReport (owner worker : Talmud.Person)
    (kin : Talmud.Person → Talmud.Person → Prop)
    (came : Talmud.Person → Catalog.Entry → Prop)
    (withOn : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (field : owner = Catalog.boaz)
    (gleaner : worker = Catalog.ruth)
    (relation : kin Catalog.boaz Catalog.elimelech)
    (fromTown : came Catalog.boaz Catalog.bethlehem)
    (report : withOn Catalog.ruth Catalog.naomi Catalog.moab) :
    kin owner Catalog.elimelech ∧ came owner Catalog.bethlehem ∧ withOn worker Catalog.naomi Catalog.moab ∧ worker ≠ owner := by
  rw [field,gleaner]
  exact ⟨relation,fromTown,report,by decide⟩

/-! Rut.2.8 Rut.2.9 Rut.2.10 Rut.2.11 Rut.2.12 Rut.2.13 | ruth israel boaz | Can foreign origin exclude everyone from the water Boaz offers his workers?
Ruth calls herself a stranger. Boaz allows her to drink from the vessels and speaks of refuge under the wings of the God of Israel. Her case is enough to refute an absolute bar on strangers in that field. -/
theorem stranger (foreign : Talmud.Person → Talmud.Person → Prop)
    (mayDrink : Talmud.Person → Talmud.Person → Prop)
    (origin : foreign Catalog.ruth Catalog.israel)
    (offer : mayDrink Catalog.boaz Catalog.ruth) :
    ¬ (∀ p, foreign p Catalog.israel → ¬ mayDrink Catalog.boaz p) := by
  exact fun bar => bar _ origin offer

/-! Rut.2.14 Rut.2.15 Rut.2.16 Rut.2.17 Rut.2.18 | boaz ruth | How does Boaz’s meal affect the account of what Ruth brought home?
The threshed barley and what Ruth kept from the meal are reported separately. Counting the remainder as barley increases the barley tally whenever a positive amount is added. -/
theorem provisions (barley : Talmud.Person → Nat)
    (meal : Talmud.Person → Talmud.Person → Nat)
    (left : 0 < meal Catalog.boaz Catalog.ruth) :
    barley Catalog.ruth + meal Catalog.boaz Catalog.ruth ≠ barley Catalog.ruth ∧
    (barley Catalog.ruth, meal Catalog.boaz Catalog.ruth) ≠ (barley Catalog.ruth, 0) := by
  simp [Nat.ne_of_gt left]

/-! Rut.2.19 Rut.2.20 Rut.2.21 Rut.2.22 Rut.2.23 | ruth moab boaz naomi | How can one choice satisfy both Boaz and Naomi?
Ruth of Moab reports the instruction to keep close to Boaz’s reapers. Naomi recommends his maids. Every choice in the smaller group also satisfies the first instruction. -/
theorem harvest (fromLand : Talmud.Person → Catalog.Entry)
    (maid worker : Talmud.Person → Talmud.Person → Prop)
    (company : Talmud.Person → Talmud.Person)
    (advises : Talmud.Person → Talmud.Person → Prop)
    (origin : fromLand Catalog.ruth = Catalog.moab)
    (women : ∀ w, maid Catalog.boaz w → worker Catalog.boaz w)
    (counsel : ∀ w, advises Catalog.naomi w ↔ maid Catalog.boaz w)
    (choice : maid Catalog.boaz (company Catalog.ruth)) :
    ∃ p, fromLand p = Catalog.moab ∧ advises Catalog.naomi (company p) ∧ worker Catalog.boaz (company p) := by
  exact ⟨Catalog.ruth,origin,(counsel _).mpr choice,women _ choice⟩

/-! Rut.3.1 Rut.3.2 Rut.3.3 Rut.3.4 Rut.3.5 Rut.3.6 | naomi ruth boaz | Which of Naomi’s instructions are covered by the report of compliance?
Ruth promises to carry out Naomi’s instructions. Among them is to observe where Boaz lies down. The report that she did all she was asked to do covers that instruction as well as the preparations. -/
theorem instructions (Task : Type)
    (observe : Talmud.Person → Task)
    (asked : Talmud.Person → Talmud.Person → Task → Prop)
    (done : Talmud.Person → Task → Prop)
    (report : ∀ task, asked Catalog.naomi Catalog.ruth task → done Catalog.ruth task)
    (request : asked Catalog.naomi Catalog.ruth (observe Catalog.boaz)) :
    done Catalog.ruth (observe Catalog.boaz) ∧ ¬ ∃ t, asked Catalog.naomi Catalog.ruth t ∧ ¬ done Catalog.ruth t := by
  refine ⟨report _ request, ?_⟩
  rintro ⟨t,h,no⟩
  exact no (report t h)

/-! Rut.3.7 Rut.3.8 Rut.3.9 Rut.3.10 Rut.3.11 Rut.3.12 | ruth boaz | Is being a close relative the same as being the closest?
Ruth identifies herself and appeals to kinship. Boaz affirms the relationship and identifies someone nearer. With a nearer relative present, being kin alone cannot establish priority. -/
theorem priority (kin nearer : Bool) :
    (kin = true ∧ (kin && !nearer) = false) ↔ kin = true ∧ nearer = true := by
  cases kin <;> cases nearer <;> decide

/-! Rut.3.7 Rut.3.8 Rut.3.9 Rut.3.10 Rut.3.11 Rut.3.12 | boaz ruth | Does the relationship acknowledged by Boaz establish his priority?
Ruth appeals to Boaz as a near relative. He agrees and says another man is nearer. Rank the relatives by smaller numbers for nearer kin. The other man then defeats any claim that Boaz has the lowest rank. -/
theorem nearerClaim (kin : Talmud.Person → Talmud.Person → Prop)
    (rank : Talmud.Person → Talmud.Person → Nat)
    (other : Talmud.Person)
    (related : kin Catalog.boaz Catalog.ruth)
    (first : kin other Catalog.ruth)
    (nearer : rank other Catalog.ruth < rank Catalog.boaz Catalog.ruth) :
    kin Catalog.boaz Catalog.ruth ∧ ¬ ∀ p, kin p Catalog.ruth → rank Catalog.boaz Catalog.ruth ≤ rank p Catalog.ruth := by
  exact ⟨related, fun best => Nat.not_le_of_lt nearer (best other first)⟩

/-! Rut.3.12 Rut.3.13 Rut.4.4 Rut.4.5 Rut.4.6 | boaz ruth | When does the promise of Boaz become the applicable branch?
Boaz undertakes to act if the nearer relative declines. At the gate an initial willingness to take the field is followed by refusal of the combined obligation. The decision about the whole obligation determines which branch applies. -/
theorem redeemer (field acceptsMarriage : Bool) :
    (field && acceptsMarriage) = false ↔ field = false ∨ acceptsMarriage = false := by
  cases field <;> cases acceptsMarriage <;> decide

/-! Rut.3.12 Rut.3.13 Rut.4.4 Rut.4.5 Rut.4.6 | naomi ruth moab boaz | Which answer at the gate brings the promise of Boaz into effect?
Boaz promises to act if the nearer man declines. The man first agrees to the field but yields his right when the duty toward Ruth the Moabitess is stated. The original agreement is insufficient to keep the promise from taking effect. -/
theorem combinedOffer (takes : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (accepts : Talmud.Person → Talmud.Person → Prop)
    (near : Talmud.Person)
    (first : accepts near Catalog.naomi)
    (promise : ¬ takes near Catalog.ruth Catalog.moab → takes Catalog.boaz Catalog.ruth Catalog.moab)
    (yields : ¬ takes near Catalog.ruth Catalog.moab) :
    takes Catalog.boaz Catalog.ruth Catalog.moab ∧ ¬ (accepts near Catalog.naomi → takes near Catalog.ruth Catalog.moab) := by
  exact ⟨promise yields,fun inference => yields (inference first)⟩

/-! Rut.3.14 Rut.3.15 Rut.3.16 Rut.3.17 Rut.3.18 | boaz ruth naomi | What does the gift establish before the nearer man’s decision?
Naomi is told that Boaz did not want Ruth to return empty. The six measures establish a positive gift to report. A rule against empty hands alone would also allow a smaller gift. -/
theorem barley (gives : Talmud.Person → Talmud.Person → Nat)
    (reports : Talmud.Person → Talmud.Person → Nat)
    (gift : gives Catalog.boaz Catalog.ruth = 6)
    (account : reports Catalog.ruth Catalog.naomi = gives Catalog.boaz Catalog.ruth) :
    0 < reports Catalog.ruth Catalog.naomi ∧ ∃ n, 0 < n ∧ n < reports Catalog.ruth Catalog.naomi := by
  rw [account,gift]
  exact ⟨by decide,1,by decide,by decide⟩

/-! Rut.4.1 Rut.4.2 Rut.4.3 Rut.4.4 Rut.4.5 Rut.4.6 | boaz naomi moab elimelech ruth | Can the first assent bind the nearer man to the added condition?
Boaz describes the sale by Naomi on her return from Moab. Fix the man’s assent to the land of Elimelech. With that assent, rejecting the complete transaction is equivalent to rejecting the added condition concerning Ruth. -/
theorem gate (announced : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (purchase : Talmud.Person → Talmud.Person → Prop)
    (marriage : Talmud.Person → Talmud.Person → Prop)
    (near : Talmud.Person)
    (notice : announced Catalog.boaz Catalog.naomi Catalog.moab)
    (yes : purchase near Catalog.elimelech) :
    ¬ (announced Catalog.boaz Catalog.naomi Catalog.moab ∧ purchase near Catalog.elimelech ∧ marriage near Catalog.ruth) ↔ ¬ marriage near Catalog.ruth := by
  simp [notice,yes]

/-! Rut.4.7 Rut.4.8 Rut.4.9 Rut.4.10 Rut.4.11 | boaz ruth mahlon | What does the public declaration cover after the sandal changes hands?
The custom confirms a transfer. Boaz names both the property and the marriage when he calls for witnesses. A record of the field alone would leave the second part of that declaration unconfirmed. -/
theorem witnesses (field marriage : Bool) :
    (field = true ∧ (field && marriage) = false) ↔ field = true ∧ marriage = false := by
  cases field <;> cases marriage <;> decide

/-! Rut.4.7 Rut.4.8 Rut.4.9 Rut.4.10 Rut.4.11 | israel boaz elimelech chilion mahlon naomi ruth moab | What would a record of the property alone omit from the declaration?
After the sandal changes hands according to the custom in Israel, Boaz names three former owners and also his marriage to Ruth the Moabitess. A witness who can confirm the three purchases needs the marriage to complete the record. -/
theorem publicTransfer (cession : Talmud.Person → Talmud.Person → Prop)
    (buys : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (takes : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (custom : cession Catalog.israel Catalog.boaz)
    (title : ∀ p ∈ [Catalog.elimelech,Catalog.chilion,Catalog.mahlon], buys Catalog.boaz Catalog.naomi p) :
    (cession Catalog.israel Catalog.boaz ∧ buys Catalog.boaz Catalog.naomi Catalog.elimelech ∧ buys Catalog.boaz Catalog.naomi Catalog.chilion ∧
    buys Catalog.boaz Catalog.naomi Catalog.mahlon ∧ takes Catalog.boaz Catalog.ruth Catalog.moab) ↔ takes Catalog.boaz Catalog.ruth Catalog.moab := by
  simp [custom, title Catalog.elimelech (by simp), title Catalog.chilion (by simp), title Catalog.mahlon (by simp)]

/-! Rut.4.11 Rut.4.12 Rut.4.13 Rut.4.14 Rut.4.15 Rut.4.16 Rut.4.17 | obed israel ruth boaz naomi | How can the women speak of a son for Naomi when Ruth gave birth?
The women ask that the child’s name be preserved in Israel. The neighbours call him Obed. Ruth bore him to Boaz, and Naomi cared for him. Distinguishing birth and nursing allows both reports to hold for this one child. -/
theorem carers (born : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (nurse bless : Talmud.Person → Talmud.Person → Prop)
    (prayer : bless Catalog.obed Catalog.israel)
    (birth : born Catalog.ruth Catalog.boaz Catalog.obed)
    (care : nurse Catalog.naomi Catalog.obed)
    (oneMother : ∀ p q, born p Catalog.boaz Catalog.obed → born q Catalog.boaz Catalog.obed → p = q) :
    ∃ child p, bless child Catalog.israel ∧ nurse p child ∧ ¬ born p Catalog.boaz child := by
  refine ⟨Catalog.obed,Catalog.naomi,prayer,care,fun h => ?_⟩
  exact (by decide : Catalog.naomi ≠ Catalog.ruth) (oneMother _ _ h birth)

def line : List String :=
  ["perez","hezron","ram","amminadab","nahshon","salmon","boaz","obed","jesse","david"]

/-! Rut.4.17 Rut.4.18 Rut.4.19 Rut.4.20 Rut.4.21 Rut.4.22 | perez hezron ram amminadab nahshon salmon boaz obed jesse david | How does the neighbours’ account connect with the longer genealogy?
The neighbours name Obed and the line to David. The ten names in the genealogy end with the same three people and give nine consecutive parent and child pairs. The link from Boaz to Obed joins the two parts. -/
theorem lineage :
    let people := [Catalog.perez,Catalog.hezron,Catalog.ram,Catalog.amminadab,Catalog.nahshon,Catalog.salmon,Catalog.boaz,Catalog.obed,Catalog.jesse,Catalog.david]
    people.length = line.length ∧ line.length = 10 ∧ line.drop 7 = ["obed","jesse","david"] ∧
    people.drop 7 = [Catalog.obed,Catalog.jesse,Catalog.david] ∧ (people.zip people.tail)[6]? = some (Catalog.boaz,Catalog.obed) ∧
    (people.zip people.tail) = [(Catalog.perez,Catalog.hezron),(Catalog.hezron,Catalog.ram),(Catalog.ram,Catalog.amminadab),
     (Catalog.amminadab,Catalog.nahshon),(Catalog.nahshon,Catalog.salmon),(Catalog.salmon,Catalog.boaz),(Catalog.boaz,Catalog.obed),(Catalog.obed,Catalog.jesse),(Catalog.jesse,Catalog.david)] ∧
    (people.zip people.tail).length = 9 ∧ people.Nodup ∧ line.Nodup := by
  decide

end Bible.Ruth
