import Bible.Catalog

namespace Bible.JudgesSamson

-- Samson's answers to Dalila: the false ones, then the true one.
def bindings : List String := ["seven green cords", "new ropes", "seven locks woven", "razor"]

/-! Jdg.13.1 Jdg.13.2 Jdg.13.3 Jdg.13.4 Jdg.13.5 Jdg.13.24 | manoah dan zorah israel philistia samson | What was Manue’s wife told?
Manue belongs to Dan and lives in Saraa. His childless wife will bear a son who begins Israel’s deliverance. A change in the number of children requires the two descriptions to refer to different times. -/
theorem barrenToMother (origin : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (home : origin Catalog.manoah = (Catalog.dan,Catalog.zorah))
    (children : Talmud.Person → Nat → Nat)
    (early late : Nat)
    (none : children Catalog.manoah early = 0)
    (son : 0 < children Catalog.manoah late)
    (begin : Talmud.Person → Catalog.Entry → Talmud.Person)
    (promise : begin Catalog.israel Catalog.philistia = Catalog.samson) :
    early ≠ late ∧ (origin Catalog.manoah).2 = Catalog.zorah ∧ begin Catalog.israel Catalog.philistia ≠ Catalog.manoah := by
  rw [home,promise]
  refine ⟨?_,rfl,by decide⟩
  intro h
  rw [← h,none] at son
  contradiction

/-! Jdg.13.6 Jdg.13.7 Jdg.13.8 Jdg.13.9 Jdg.13.10 Jdg.13.11 | manoah nazirites | What did Manue pray?
Manue asks for guidance about the promised Nazarite. The angel returns to his wife when she is alone. Manue sees him only after she brings him to the field. -/
theorem cameAgain (asked : Talmud.Person → Catalog.Entry)
    (rule : asked Catalog.manoah = Catalog.nazirites)
    (visit call attend : Talmud.Person → Nat)
    (first : visit Catalog.manoah < call Catalog.manoah)
    (thenCame : call Catalog.manoah < attend Catalog.manoah) :
    asked Catalog.manoah = Catalog.nazirites ∧ visit Catalog.manoah + 2 ≤ attend Catalog.manoah := by
  exact ⟨rule,by omega⟩

/-! Jdg.13.4 Jdg.13.7 Jdg.13.12 Jdg.13.13 Jdg.13.14 | manoah | What was the rule for the mother?
The repeated instructions to Manue include the three restrictions earlier reported by his wife. The renewed wording explicitly covers everything from the vine. -/
theorem sameRule (hear : Talmud.Person → List String)
    (again : hear Catalog.manoah = ["vine","wine","strong drink","unclean food"])
    (first : List String)
    (wife : first = ["wine","strong drink","unclean food"]) :
    (hear Catalog.manoah).tail = first ∧ (hear Catalog.manoah).length = first.length + 1 ∧
  ∀ x ∈ first,x ∈ hear Catalog.manoah := by
  rw [again,wife]
  decide

/-! Jdg.13.15 Jdg.13.16 Jdg.13.17 Jdg.13.18 | manoah | What is the angel’s name?
Manue asks for the messenger’s name in order to honour him when the promise is fulfilled. The reply calls the name wonderful. The earlier instruction directs a burnt offering to the Lord. Keep the two recipients distinct. -/
theorem wonderful (ask offer : Talmud.Person → String)
    (question : ask Catalog.manoah = "messenger")
    (instruction : offer Catalog.manoah = "Lord")
    (reply : String → String)
    (answer : reply "messenger" = "wonderful") :
    reply (ask Catalog.manoah) = "wonderful" ∧ ask Catalog.manoah ≠ offer Catalog.manoah := by
  rw [question,instruction,answer]
  decide

/-! Jdg.13.16 Jdg.13.19 Jdg.13.20 Jdg.13.21 | manoah | How did Manue know it was an angel?
Manue does not recognise the messenger at the meal invitation. The ascent with the flame precedes his recognition. A single unchanging state of knowledge cannot describe both scenes. -/
theorem ascended (knows : Talmud.Person → Nat → Prop)
    (invite flame later : Nat)
    (order : invite < flame ∧ flame ≤ later)
    (before : ¬ knows Catalog.manoah invite)
    (after : knows Catalog.manoah later) :
    invite < later ∧ ¬ (∀ a b,knows Catalog.manoah a ↔ knows Catalog.manoah b) := by
  exact ⟨Nat.lt_of_lt_of_le order.1 order.2,fun h => before ((h _ _).mp after)⟩

/-! Jdg.13.22 Jdg.13.23 Jdg.13.24 | manoah samson | Would they die?
Manue fears death. His wife argues that an intention to kill them would have precluded accepting their offering and revealing the promise. Either fact suffices for her conclusion. -/
theorem wouldNotKill (kill accepted : Talmud.Person → Prop)
    (showed : Talmud.Person → Talmud.Person → Prop)
    (rule : kill Catalog.manoah → ¬ accepted Catalog.manoah ∧ ¬ showed Catalog.manoah Catalog.samson) :
    accepted Catalog.manoah ∨ showed Catalog.manoah Catalog.samson → ¬ kill Catalog.manoah := by
  intro h k
  exact h.elim (rule k).1 (rule k).2

/-! Jdg.14.1 Jdg.14.2 Jdg.14.3 Jdg.14.4 Jdg.14.5 Jdg.14.6 Jdg.14.7 | samson timnah israel philistia | What did Samson do on the way to Thamnatha?
On the road to a Philistine marriage at Thamnatha, Samson tears the lion apart empty-handed. He does not tell his parents. Philistine rule over Israel does not prevent that feat. -/
theorem emptyHanded (whereTo : Talmud.Person → Catalog.Entry)
    (road : whereTo Catalog.samson = Catalog.timnah)
    (rule : Talmud.Person → Catalog.Entry)
    (power : rule Catalog.israel = Catalog.philistia)
    (weapons : Talmud.Person → List String)
    (empty : weapons Catalog.samson = [])
    (won told : Talmud.Person → Catalog.Entry → Prop)
    (lion : won Catalog.samson Catalog.timnah)
    (hidden : ¬ told Catalog.samson Catalog.timnah) :
    rule Catalog.israel = Catalog.philistia ∧ weapons Catalog.samson = [] ∧
  ¬ (∀ p,won p (whereTo p) → told p (whereTo p)) := by
  refine ⟨power,empty,fun h => hidden ?_⟩
  rw [← road]
  exact h _ (by rw [road]; exact lion)

/-! Jdg.14.8 Jdg.14.9 | samson | What was in the carcass?
Samson eats some honey and gives some to his parents. He withholds its source. Receiving a share does not entail learning where it came from. -/
theorem honey (took ate gave : Talmud.Person → Nat)
    (split : took Catalog.samson = ate Catalog.samson + gave Catalog.samson)
    (someAte : 0 < ate Catalog.samson)
    (someGiven : 0 < gave Catalog.samson)
    (revealed : Talmud.Person → Prop)
    (secret : ¬ revealed Catalog.samson) :
    gave Catalog.samson < took Catalog.samson ∧ ate Catalog.samson < took Catalog.samson ∧
  ¬ (∀ p,0 < gave p → revealed p) := by
  exact ⟨by omega,by omega,fun h => secret (h _ someGiven)⟩

/-! Jdg.14.10 Jdg.14.11 Jdg.14.12 Jdg.14.13 | samson | What was the wager?
Under the wager one side owes thirty shirts and thirty coats. Which side pays depends on the answer arriving within the seven days of the feast. Only one side pays in either case. -/
theorem wager (count : Talmud.Person → Nat)
    (companions : count Catalog.samson = 30)
    (day : Nat) :
    let n := count Catalog.samson + count Catalog.samson
  let due := if day ≤ 7 then (n,0) else (0,n)
  due.1 + due.2 = 60 ∧ (due.1 = 60 ↔ day ≤ 7) := by
  rw [companions]
  by_cases h : day ≤ 7 <;> simp [h]

/-! Jdg.14.8 Jdg.14.14 Jdg.14.18 | samson | What is the riddle?
The same lion is the eater and the strong one. Honey answers both the food and sweetness clues. Read the word pairs in the light of the earlier discovery. -/
theorem riddle (answer : Talmud.Person → String → String)
    (a : answer Catalog.samson "eater" = "lion")
    (b : answer Catalog.samson "strong" = "lion")
    (c : answer Catalog.samson "food" = "honey")
    (d : answer Catalog.samson "sweet" = "honey") :
    (answer Catalog.samson "eater",answer Catalog.samson "food") = (answer Catalog.samson "strong",answer Catalog.samson "sweet") ∧
  answer Catalog.samson "eater" ≠ answer Catalog.samson "sweet" := by
  rw [a,b,c,d]
  decide

/-! Jdg.14.15 Jdg.14.16 Jdg.14.17 Jdg.14.18 | samson | How was the riddle answered?
Samson tells his wife on the seventh day. She passes the answer to the men, who reply before sunset. Within those bounds both disclosures and the public answer must fall on the same day. -/
theorem plowedWithHeifer (told : Talmud.Person → Nat)
    (wife answer : Nat)
    (day : told Catalog.samson = 7)
    (relayed : told Catalog.samson ≤ wife)
    (after : wife ≤ answer)
    (deadline : answer ≤ 7) :
    wife = told Catalog.samson ∧ answer = 7 ∧ ¬ answer < 7 := by
  omega

/-! Jdg.14.12 Jdg.14.13 Jdg.14.19 Jdg.14.20 | samson ashkelon | How did Samson pay?
Samson takes the clothing of thirty men at Ascalon to pay the wager. If each provides one shirt and one coat, this supplies exactly the two promised lots for thirty companions. -/
theorem thirtyGarments (slain : Talmud.Person → Catalog.Entry → Nat)
    (n : slain Catalog.samson Catalog.ashkelon = 30)
    (shirts coats : Nat)
    (one : shirts = slain Catalog.samson Catalog.ashkelon)
    (two : coats = slain Catalog.samson Catalog.ashkelon) :
    shirts = 30 ∧ coats = 30 ∧ shirts + coats = 60 := by
  omega

/-! Jdg.15.1 Jdg.15.2 Jdg.15.3 | samson philistia | What prompts Samson’s claim to be blameless?
The father had given Samson’s wife to another man and now offers her younger sister. The new offer cannot restore the same marriage. The claim about retaliation against the Philistines is Samson’s own. -/
theorem blameless (wife offer : Talmud.Person → Talmud.Person)
    (age : Talmud.Person → Nat)
    (younger : age (offer Catalog.samson) < age (wife Catalog.samson))
    (claim : Talmud.Person → Catalog.Entry → Prop)
    (says : claim Catalog.samson Catalog.philistia) :
    offer Catalog.samson ≠ wife Catalog.samson ∧ claim Catalog.samson Catalog.philistia := by
  refine ⟨?_,says⟩
  intro h; rw [h] at younger; exact Nat.lt_irrefl _ younger

/-! Jdg.15.4 Jdg.15.5 Jdg.15.6 Jdg.15.7 Jdg.15.8 | samson philistia timnah etam-h5862g | How were the foxes answered?
The Philistines ask who burned their crops. The answer points to Samson’s marriage at Thamnatha. The attack on the family and Samson’s reprisal precede his retreat to Etam. -/
theorem revenge (fire reprisal : Talmud.Person → Catalog.Entry → Nat)
    (house : Catalog.Entry → Nat)
    (refuge : Talmud.Person → Catalog.Entry → Nat)
    (one : fire Catalog.samson Catalog.philistia < house Catalog.timnah)
    (two : house Catalog.timnah < reprisal Catalog.samson Catalog.philistia)
    (three : reprisal Catalog.samson Catalog.philistia < refuge Catalog.samson Catalog.«etam-h5862g») :
    fire Catalog.samson Catalog.philistia + 3 ≤ refuge Catalog.samson Catalog.«etam-h5862g» := by
  omega

/-! Jdg.15.9 Jdg.15.10 Jdg.15.11 Jdg.15.12 Jdg.15.13 | judah tribe-judah etam-h5862g philistia lehi samson | How many came to bind Samson?
Three thousand men of Juda go down to Etam and agree to bind Samson without killing him. They bring him up to Lechi where the Philistines are camped. Binding and killing are separate conditions of the agreement. -/
theorem threeThousand (tribe : Talmud.Person → Catalog.Entry)
    (house : tribe Catalog.judah = Catalog.«tribe-judah»)
    (party : Catalog.Entry → Catalog.Entry → Nat)
    (many : party Catalog.«tribe-judah» Catalog.«etam-h5862g» = 3000)
    (camp : Catalog.Entry → Catalog.Entry)
    (opposition : camp Catalog.philistia = Catalog.lehi)
    (bind kill : Talmud.Person → Talmud.Person → Prop)
    (deliver : bind Catalog.judah Catalog.samson)
    (oath : ¬ kill Catalog.judah Catalog.samson) :
    party (tribe Catalog.judah) Catalog.«etam-h5862g» = 3000 ∧ camp Catalog.philistia ≠ Catalog.«etam-h5862g» ∧
  ¬ (∀ x,bind Catalog.judah x → kill Catalog.judah x) := by
  rw [house,many,opposition]
  exact ⟨rfl,by decide,fun h => oath (h _ deliver)⟩

/-! Jdg.15.11 Jdg.15.14 Jdg.15.15 Jdg.15.16 Jdg.15.17 Jdg.15.18 Jdg.15.19 | judah samson philistia lehi ramath-lehi en-hakkore | How many fell by the jawbone?
At Lechi Samson reports a thousand struck with the jawbone. That is a third of the size of the earlier party from Juda. The place called Ramathlechi and the spring named for his cry have different entries. -/
theorem jawbone (escort : Talmud.Person → Nat)
    (men : escort Catalog.judah = 3000)
    (fell : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (count : fell Catalog.samson Catalog.philistia Catalog.lehi = 1000)
    (named : Talmud.Person → List Catalog.Entry)
    (sites : named Catalog.samson = [Catalog.«ramath-lehi»,Catalog.«en-hakkore»]) :
    3 * fell Catalog.samson Catalog.philistia Catalog.lehi = escort Catalog.judah ∧ (named Catalog.samson).Nodup := by
  rw [men,count,sites]
  decide

/-! Jdg.15.20 Jdg.16.31 | samson israel philistia | How long did Samson judge?
After the account of the spring, the term of Samson’s judgeship is given as twenty years. The notice at his burial repeats that duration. If both notices report the same term the total remains twenty. -/
theorem twenty (notice : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (era : notice Catalog.samson Catalog.israel Catalog.philistia = 20)
    (burial : Talmud.Person → Nat)
    (same : burial Catalog.samson = notice Catalog.samson Catalog.israel Catalog.philistia) :
    burial Catalog.samson = 20 ∧ notice Catalog.samson Catalog.israel Catalog.philistia + burial Catalog.samson ≠ burial Catalog.samson := by
  omega

/-! Jdg.16.1 Jdg.16.2 Jdg.16.3 | samson gaza hebron philistia | What did Samson carry from Gaza?
At midnight Samson removes both doors from Gaza with the posts and bolt. The hill where he deposits them faces Hebron. The waiting Philistines planned an attack at morning light. -/
theorem gates (town facing : Talmud.Person → Catalog.Entry)
    (fromCity : town Catalog.samson = Catalog.gaza)
    (hill : facing Catalog.samson = Catalog.hebron)
    (take : Talmud.Person → List String)
    (parts : take Catalog.samson = ["door","door","posts","bolt"])
    (leave : Talmud.Person → Nat)
    (ambush : Catalog.Entry → Nat)
    (night : leave Catalog.samson < ambush Catalog.philistia) :
    town Catalog.samson ≠ facing Catalog.samson ∧ (take Catalog.samson).count "door" = 2 ∧
  ¬ ambush Catalog.philistia ≤ leave Catalog.samson := by
  rw [fromCity,hill,parts]
  exact ⟨by decide,by decide,by omega⟩

/-! Jdg.16.4 Jdg.16.5 Jdg.16.6 | samson delilah sorek-valley philistia | What did the princes offer Dalila?
In the valley of Sorec, each Philistine prince promises Dalila eleven hundred pieces for finding the secret of Samson’s strength. Leave the number of contributors open. The five-prince case gives fifty-five hundred. -/
theorem silver (met : Talmud.Person → Talmud.Person → Catalog.Entry)
    (valley : met Catalog.samson Catalog.delilah = Catalog.«sorek-valley»)
    (princes : Catalog.Entry → Nat)
    (pay : Talmud.Person → Nat)
    (each : pay Catalog.delilah = princes Catalog.philistia * 1100) :
    met Catalog.samson Catalog.delilah = Catalog.«sorek-valley» ∧ (pay Catalog.delilah = 5500 ↔ princes Catalog.philistia = 5) := by
  exact ⟨valley,by omega⟩

/-! Jdg.16.7 Jdg.16.8 Jdg.16.9 | philistia samson | What was the first answer?
Seven moist cords break at the warning. The first proposed restraint therefore gives no sufficient condition for holding Samson. -/
theorem first (cords : Catalog.Entry → Talmud.Person → Nat)
    (seven : cords Catalog.philistia Catalog.samson = 7)
    (held : Talmud.Person → Prop)
    (free : ¬ held Catalog.samson) :
    bindings.head? = some "seven green cords" ∧ ¬ (∀ p,cords Catalog.philistia p = 7 → held p) := by
  exact ⟨rfl,fun f => free (f _ seven)⟩

/-! Jdg.16.10 Jdg.16.11 Jdg.16.12 | delilah samson philistia | What was the second answer?
The new ropes in the second answer have not been used before. Samson breaks them when Dalila cries out about the Philistines. Compare this failure with the first. -/
theorem second (tried : Talmud.Person → Talmud.Person → List String)
    (twice : tried Catalog.delilah Catalog.samson = ["seven green cords","new ropes"])
    (held : Catalog.Entry → String → Prop)
    (failed : ∀ x,x ∈ tried Catalog.delilah Catalog.samson → ¬ held Catalog.philistia x) :
    bindings.take 2 = tried Catalog.delilah Catalog.samson ∧ ¬ held Catalog.philistia "new ropes" ∧
  ¬ held Catalog.philistia "seven green cords" := by
  rw [twice] at failed ⊢
  exact ⟨rfl,failed _ (by decide),failed _ (by decide)⟩

/-! Jdg.16.13 Jdg.16.14 Jdg.16.15 | delilah samson philistia | What was the third answer?
The third trial involves seven locks and the loom. Samson draws out the pin. These first three unsuccessful trials lead Dalila to count three deceptions. -/
theorem third (tested : Talmud.Person → Talmud.Person → List String)
    (three : tested Catalog.delilah Catalog.samson = bindings.take 3)
    (success : Catalog.Entry → String → Bool)
    (none : ∀ x,x ∈ tested Catalog.delilah Catalog.samson → success Catalog.philistia x = false) :
    (tested Catalog.delilah Catalog.samson).getLast? = some "seven locks woven" ∧
  (tested Catalog.delilah Catalog.samson).length = 3 ∧ success Catalog.philistia "seven locks woven" = false := by
  rw [three] at none ⊢
  exact ⟨rfl,rfl,none _ (by decide)⟩

/-! Jdg.13.5 Jdg.16.16 Jdg.16.17 Jdg.16.18 Jdg.16.19 Jdg.16.20 Jdg.16.21 | samson nazirites delilah philistia gaza | How did Samson not know?
The fourth disclosure concerns the Nazarite’s uncut hair. Dalila calls the princes again. This time Samson expects to escape but his strength has left him and he is taken to Gaza. -/
theorem fourthTrue (vow : Talmud.Person → Catalog.Entry)
    (consecrated : vow Catalog.samson = Catalog.nazirites)
    (called : Talmud.Person → Catalog.Entry)
    (lords : called Catalog.delilah = Catalog.philistia)
    (prison : Catalog.Entry → Catalog.Entry)
    (city : prison Catalog.philistia = Catalog.gaza)
    (expects free : Talmud.Person → Bool)
    (thought : expects Catalog.samson = true)
    (captured : free Catalog.samson = false) :
    bindings[3]? = some "razor" ∧ vow Catalog.samson = Catalog.nazirites ∧
  prison (called Catalog.delilah) = Catalog.gaza ∧ expects Catalog.samson ≠ free Catalog.samson := by
  rw [consecrated,lords,city,thought,captured]
  decide

/-! Jdg.16.22 Jdg.16.23 Jdg.16.24 Jdg.16.25 | philistia dagon samson | What did the Philistines celebrate?
The Philistines credit Dagon with Samson’s capture. His hair starts to grow again. The two facts can hold together, so the celebration cannot establish that his hair stayed as short as it was. -/
theorem hairGrew (honour : Catalog.Entry → Catalog.Entry)
    (feast : honour Catalog.philistia = Catalog.dagon)
    (shorn now : Talmud.Person → Nat)
    (growth : shorn Catalog.samson < now Catalog.samson) :
    honour Catalog.philistia = Catalog.dagon ∧ ¬ (∀ p,shorn p = now p) := by
  exact ⟨feast,fun h => (Nat.ne_of_lt growth) (h _)⟩

/-! Jdg.15.16 Jdg.16.26 Jdg.16.27 Jdg.16.28 Jdg.16.29 Jdg.16.30 | philistia samson | How many were on the roof?
About three thousand watch from the roof. The count is approximate. Independently, the final toll exceeds all Samson’s earlier killings taken together. Including the thousand at Lechi puts the combined toll above two thousand. -/
theorem pillars (watch prior finalCount : Catalog.Entry → Nat)
    (estimate : watch Catalog.philistia = 3000)
    (atLehi : 1000 ≤ prior Catalog.philistia)
    (more : prior Catalog.philistia < finalCount Catalog.philistia)
    (supports : Talmud.Person → Nat)
    (two : supports Catalog.samson = 2) :
    watch Catalog.philistia = 3000 ∧ supports Catalog.samson = 2 ∧
  2000 < prior Catalog.philistia + finalCount Catalog.philistia := by
  exact ⟨estimate,two,by omega⟩

/-! Jdg.13.25 Jdg.16.31 | mahaneh-dan zorah eshtaol manoah samson israel | Where was Samson buried?
Samson’s burial in the tomb of Manue is between Saraa and Esthaol. Compare the same pair at the beginning of his activity in the camp of Dan and the twenty years assigned to him in Israel. -/
theorem buried (between : Catalog.Entry → List Catalog.Entry)
    (start : between Catalog.«mahaneh-dan» = [Catalog.zorah,Catalog.eshtaol])
    (grave : Talmud.Person → List Catalog.Entry)
    (endOf : grave Catalog.manoah = [Catalog.zorah,Catalog.eshtaol])
    (father : Talmud.Person → Talmud.Person)
    (son : father Catalog.samson = Catalog.manoah)
    (years : Talmud.Person → Talmud.Person → Nat)
    (term : years Catalog.samson Catalog.israel = 20) :
    grave (father Catalog.samson) = between Catalog.«mahaneh-dan» ∧ (grave Catalog.manoah).Nodup ∧
  years Catalog.samson Catalog.israel = 20 := by
  rw [son,endOf,start,term]
  decide

end Bible.JudgesSamson
