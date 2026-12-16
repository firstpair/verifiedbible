namespace Bible.Ruth

/-! Rut.1.1 Rut.1.2 Rut.1.3 Rut.1.4 Rut.1.5 | elimelech naomi mahlon chilion ruth orpah moab bethlehem | Who remains of the household introduced at the beginning?
Four family members leave Bethlehem. Two marriages add Ruth and Orpah to the account. The deaths of Elimelech and both sons leave the three widows. The count follows the people introduced in these verses. -/
theorem household (travellers spouses losses : Nat)
    (t : travellers = 4) (s : spouses = 2) (d : losses = 3) :
    travellers + spouses - losses = 3 := by
  omega

/-! Rut.1.1 Rut.1.6 Rut.1.7 Rut.1.8 Rut.1.9 Rut.1.10 | naomi moab bethlehem | Does a reason for Naomi to return also settle what her daughters-in-law should do?
News of food in Judah reverses the circumstance of famine for Naomi. Her counsel to the younger women still directs them to their own families. The model separates the reasons by allowing Naomi to return while the others remain. -/
theorem journeys :
    ∃ naomi daughters : Bool, naomi = true ∧ ¬(naomi = true → daughters = true) := by
  exact ⟨true,false,rfl,fun h => Bool.false_ne_true (h rfl)⟩

/-! Rut.1.11 Rut.1.12 Rut.1.13 | naomi ruth orpah | Why does Naomi ask about waiting even if she could have sons immediately?
She grants the strongest version of the imagined alternative. Even with no delay before a birth, the time needed to grow up remains. Any delay before birth only increases the wait. -/
theorem waiting (delay growing : Nat) :
    growing ≤ delay + growing ∧ (delay + growing = growing ↔ delay = 0) := by
  omega

/-! Rut.1.14 Rut.1.15 Rut.1.16 Rut.1.17 Rut.1.18 | naomi orpah ruth | What does Ruth’s answer show about Orpah’s example?
Both women heard Naomi’s plea. Orpah returned and Ruth stayed. The same appeal therefore cannot by itself determine a single answer for both women. -/
theorem appeal (orpah ruth : Bool) (returned : orpah = true) (stayed : ruth = false) :
    orpah ≠ ruth := by
  simp [returned,stayed]

/-! Rut.1.19 Rut.1.20 Rut.1.21 Rut.1.22 | naomi ruth bethlehem | What does Naomi’s description of returning empty leave out?
Naomi describes losses and asks to be called Mara. The narrator also says that Ruth came with her. An interpretation of emptiness as having no companion would conflict with the narrator’s report. -/
theorem empty (empty accompanied : Prop) (words : empty) (withRuth : accompanied) :
    ¬(empty → ¬accompanied) := by
  exact fun reading => reading words withRuth

/-! Rut.2.1 Rut.2.2 Rut.2.3 Rut.2.4 Rut.2.5 Rut.2.6 Rut.2.7 | boaz elimelech ruth naomi | Who knows the identity of the field’s owner?
The narrator introduces Boaz and tells the reader whose field Ruth entered. The later conversation supplies her identity to Boaz. Knowledge by the reader and knowledge by a character are separate claims. -/
theorem knowledge (reader character : Bool) :
    (reader = true ∧ character = false) ↔ ¬(reader = true → character = true) := by
  cases reader <;> cases character <;> decide

/-! Rut.2.8 Rut.2.9 Rut.2.10 Rut.2.11 Rut.2.12 Rut.2.13 | boaz ruth naomi | How does Boaz answer the question about showing favour to a stranger?
Ruth mentions her foreign origin. Boaz recalls what she did for Naomi and the home she left. The case of Ruth receiving favour while a stranger refutes an absolute exclusion of strangers. -/
theorem stranger (foreign favoured : Prop) (origin : foreign) (welcome : favoured) :
    ¬(foreign → ¬favoured) := by
  exact fun exclusion => exclusion origin welcome

/-! Rut.2.14 Rut.2.15 Rut.2.16 Rut.2.17 Rut.2.18 | ruth boaz naomi | Why distinguish the grain Ruth gathered from the food she saved?
The narrative reports the gleaning and the remainder of the meal separately. One can give both to Naomi without treating the prepared food as part of the measure of barley. The ordered pair preserves the separate accounts. -/
theorem provisions (grain saved otherGrain otherSaved : Nat) :
    (grain,saved) = (otherGrain,otherSaved) ↔ grain = otherGrain ∧ saved = otherSaved := by
  simp

/-! Rut.2.19 Rut.2.20 Rut.2.21 Rut.2.22 Rut.2.23 | naomi ruth boaz | Why can Ruth follow both pieces of advice?
Boaz asks Ruth to stay with his workers. Naomi specifically advises staying with his women. If every member of this smaller group belongs to his workforce, choosing from that group satisfies both instructions. -/
theorem harvest (Worker : Type) (women workforce : Worker → Prop)
    (included : ∀ w, women w → workforce w) (w : Worker) :
    women w ∧ workforce w ↔ women w := by
  exact ⟨And.left,fun h => ⟨h,included w h⟩⟩

/-! Rut.3.1 Rut.3.2 Rut.3.3 Rut.3.4 Rut.3.5 Rut.3.6 | naomi ruth boaz | What does the report of Ruth’s compliance add to her promise?
Ruth promises to do what Naomi has asked. The narrator then reports that she did so. Any particular instruction included in the request is covered by that report. -/
theorem instructions (Task : Type) (asked done : Task → Prop)
    (report : ∀ task, asked task → done task) (task : Task) (request : asked task) :
    done task := by
  exact report task request

/-! Rut.3.7 Rut.3.8 Rut.3.9 Rut.3.10 Rut.3.11 Rut.3.12 | ruth boaz | Is being a close relative the same as being the closest?
Ruth identifies herself and appeals to kinship. Boaz affirms the relationship and identifies someone nearer. With a nearer relative present, being kin alone cannot establish priority. -/
theorem priority (kin nearer : Bool) :
    (kin = true ∧ (kin && !nearer) = false) ↔ kin = true ∧ nearer = true := by
  cases kin <;> cases nearer <;> decide

/-! Rut.3.12 Rut.3.13 Rut.4.4 Rut.4.5 Rut.4.6 | boaz ruth | When does the promise of Boaz become the applicable branch?
Boaz undertakes to act if the nearer relative declines. At the gate an initial willingness to take the field is followed by refusal of the combined obligation. The decision about the whole obligation determines which branch applies. -/
theorem redeemer (field acceptsMarriage : Bool) :
    (field && acceptsMarriage) = false ↔ field = false ∨ acceptsMarriage = false := by
  cases field <;> cases acceptsMarriage <;> decide

/-! Rut.3.14 Rut.3.15 Rut.3.16 Rut.3.17 Rut.3.18 | naomi ruth boaz | What does the gift of six measures establish before the hearing?
The quantity Ruth reports to Naomi agrees with the gift described by the narrator. Naomi still advises waiting for the outcome. That same gift is compatible with either answer by the nearer relative. -/
theorem barley (gift : Nat) (reported : gift = 6) :
    ∃ a b : Bool, (gift,a).1 = 6 ∧ (gift,b).1 = 6 ∧ a ≠ b := by
  exact ⟨true,false,reported,reported,Ne.symm Bool.false_ne_true⟩

/-! Rut.4.1 Rut.4.2 Rut.4.3 Rut.4.4 Rut.4.5 Rut.4.6 | boaz naomi ruth elimelech | Can agreement to take the field survive an added condition?
The first answer concerns the land. When the condition involving Ruth is added, the relative declines. Holding assent to the field fixed, refusal of the combined undertaking is equivalent to declining the added condition. -/
theorem gate (land condition : Prop) (yes : land) :
    ¬(land ∧ condition) ↔ ¬condition := by
  exact ⟨fun h c => h ⟨yes,c⟩,fun h p => h p.2⟩

/-! Rut.4.7 Rut.4.8 Rut.4.9 Rut.4.10 Rut.4.11 | boaz ruth mahlon | What does the public declaration cover after the sandal changes hands?
The custom confirms a transfer. Boaz names both the property and the marriage when he calls for witnesses. A record of the field alone would leave the second part of that declaration unconfirmed. -/
theorem witnesses (field marriage : Bool) :
    (field = true ∧ (field && marriage) = false) ↔ field = true ∧ marriage = false := by
  cases field <;> cases marriage <;> decide

/-! Rut.4.11 Rut.4.12 Rut.4.13 Rut.4.14 Rut.4.15 Rut.4.16 Rut.4.17 | ruth naomi boaz obed rachel leah perez | How can the women speak of a son for Naomi when Ruth gave birth?
The witnesses bless the household. The narrative then distinguishes Ruth giving birth from Naomi caring for the child. Two different people can stand in these roles for the same child without equating the roles. -/
theorem carers (Person : Type) (birth care : Person → Prop) (r n : Person)
    (different : r ≠ n) (mother : birth r) (nurse : care n) :
    ∃ a b, birth a ∧ care b ∧ a ≠ b := by
  exact ⟨r,n,mother,nurse,different⟩

def line : List String :=
  ["perez","hezron","ram","amminadab","nahshon","salmon","boaz","obed","jesse","david"]

/-! Rut.4.17 Rut.4.18 Rut.4.19 Rut.4.20 Rut.4.21 Rut.4.22 | perez hezron ram amminadab nahshon salmon boaz obed jesse david | How does the neighbours’ account connect with the longer genealogy?
The neighbours name Obed and the line to David. The ten names in the final genealogy end with that same three-name sequence. The list has nine successive parent-child links. -/
theorem lineage :
    line.length = 10 ∧ line.drop 7 = ["obed","jesse","david"] ∧
    (line.zip line.tail).length = 9 ∧ line.Nodup := by
  decide

end Bible.Ruth
