import Bible.Catalog

namespace Bible.OneSamuelGilboa

-- Named destinations in the list of presents, including groups of towns (30:27–31).
def presents : List String := ["Bethel", "Ramoth", "Jether", "Aroer", "Sephamoth", "Esthamo", "Rachal", "Jerameel", "Ceni", "Arama", "lake Asan", "Athach", "Hebron"]

/-! 1Sa.26.1 1Sa.26.2 1Sa.26.3 1Sa.26.4 | ziph saul gibeah israel hachilah jeshimon david | How many sought David in Ziph?
Ziph’s report reaches Saul at Gabaa. Saul takes three thousand Israelites in pursuit and camps on Hachila facing Jesimon. David sends scouts to check that Saul has arrived. -/
theorem threeThousand (reports : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (troops : Talmud.Person → Talmud.Person → Nat)
    (camp : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (scouts : Talmud.Person → Talmud.Person → Prop)
    (news : reports Catalog.ziph Catalog.saul = Catalog.gibeah)
    (levy : troops Catalog.saul Catalog.israel = 3000)
    (post : camp Catalog.saul = (Catalog.hachilah,Catalog.jeshimon))
    (check : scouts Catalog.david Catalog.saul) :
    ∃ p, reports Catalog.ziph p ≠ (camp p).1 ∧ troops p Catalog.israel = 3000 ∧ scouts Catalog.david p := by
  exact ⟨Catalog.saul,by rw [news,post]; decide,levy,check⟩

/-! 1Sa.26.5 1Sa.26.6 1Sa.26.7 1Sa.26.8 | david ahimelech-h0288h abishai heth zeruiah joab husband-of-zeruiah saul abner ner | Who went down with David?
David asks Achimelech the Hethite and Abisai. Abisai answers and goes. He and Joab belong to Sarvia’s household. The family index supplies an unnamed father, while the verse itself names the mother. -/
theorem oneStroke (father mother : Talmud.Person → Talmud.Person)
    (guard : Talmud.Person → Talmud.Person)
    (asked : Talmud.Person → List Talmud.Person)
    (goes : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (people : Talmud.Person → Talmud.Person)
    (choices : asked Catalog.david = [Catalog.«ahimelech-h0288h»,Catalog.abishai])
    (hittite : people Catalog.«ahimelech-h0288h» = Catalog.heth)
    (family : mother Catalog.abishai = Catalog.zeruiah ∧ mother Catalog.joab = Catalog.zeruiah)
    (index : father Catalog.abishai = Catalog.«husband-of-zeruiah»)
    (watch : guard Catalog.saul = Catalog.abner ∧ father Catalog.abner = Catalog.ner)
    (volunteer : goes Catalog.abishai Catalog.david Catalog.saul) :
    Catalog.«ahimelech-h0288h» ∈ asked Catalog.david ∧ people Catalog.«ahimelech-h0288h» = Catalog.heth ∧ ∃ p ∈ asked Catalog.david, goes p Catalog.david Catalog.saul ∧ mother p = mother Catalog.joab ∧ father p ≠ father (guard Catalog.saul) := by
  rw [choices,hittite,watch.1,watch.2]
  refine ⟨by decide,rfl,Catalog.abishai,by decide,volunteer,?_,?_⟩
  · rw [family.1,family.2]
  · rw [index]; decide

/-! 1Sa.26.9 1Sa.26.10 1Sa.26.11 1Sa.26.12 1Sa.26.13 1Sa.26.14 1Sa.26.15 1Sa.26.16 | david abishai saul abner ner israel | Why did David not kill Saul?
David forbids Abisai to strike Saul. From across the gap he challenges Abner son of Ner to account for the missing spear and cup of water. -/
theorem anointed (forbids : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (father king : Talmud.Person → Talmud.Person)
    (kept : Talmud.Person → Talmud.Person → String → Prop)
    (restraint : forbids Catalog.david Catalog.abishai Catalog.saul)
    (family : father Catalog.abner = Catalog.ner)
    (office : king Catalog.israel = Catalog.saul)
    (cup : ¬kept Catalog.abner Catalog.saul "cup") :
    forbids Catalog.david Catalog.abishai (king Catalog.israel) ∧ ∃ p, father p = Catalog.ner ∧ ¬∀ thing, kept p (king Catalog.israel) thing := by
  rw [office]
  exact ⟨restraint,_,family,fun h => cup (h "cup")⟩

/-! 1Sa.26.17 1Sa.26.18 1Sa.26.19 1Sa.26.20 | israel saul david | What did David ask?
David asks why the king of Israel has come out to seek one flea, like a partridge hunted in the mountains. -/
theorem partridge (king : Talmud.Person → Talmud.Person)
    (hunts : Talmud.Person → Talmud.Person → Prop)
    (office : king Catalog.israel = Catalog.saul)
    (pursuit : hunts Catalog.saul Catalog.david) :
    hunts (king Catalog.israel) Catalog.david ∧ king Catalog.israel ≠ Catalog.david := by
  rw [office]
  exact ⟨pursuit,by decide⟩

/-! 1Sa.26.21 1Sa.26.22 | saul david | What did David return?
David points out the king’s spear and offers to have one of Saul’s servants fetch it. His offer alone does not specify which servant came. -/
theorem spearReturned (owner keeper :  String → Talmud.Person)
    (weapon : owner "spear" = Catalog.saul)
    (held : keeper "spear" = Catalog.david) :
    owner "spear" ≠ keeper "spear" := by
  rw [weapon,held]
  decide

/-! 1Sa.26.23 1Sa.26.24 1Sa.26.25 | david saul | How will the Lord reward?
David values Saul’s life and asks the Lord to value his in turn. His appeal concerns the same measure of care. -/
theorem measure (values : Talmud.Person → Talmud.Person → Nat)
    (asks : Talmud.Person → Nat)
    (precious : 0 < values Catalog.david Catalog.saul)
    (appeal : asks Catalog.david = values Catalog.david Catalog.saul) :
    0 < asks Catalog.david := by
  omega

/-! 1Sa.27.1 1Sa.27.2 1Sa.27.3 1Sa.27.4 | gath achish maoch david israel philistia ahinoam abigail jezreel-h3157g nabal carmel saul | Why did Saul stop seeking David?
David believes he must leave Israel. At Geth he is received by Achis son of Maoch. His two wives are Achinoam of Jezrahel and Abigail, formerly the wife of Nabal of Carmel. Saul stops pursuing him. -/
theorem sixHundred (father : Talmud.Person → Talmud.Person)
    (king : Catalog.Entry → Talmud.Person)
    (route : Talmud.Person → Talmud.Person × Catalog.Entry × Catalog.Entry)
    (home : Talmud.Person → Catalog.Entry)
    (house : Talmud.Person → List Talmud.Person)
    (former : Talmud.Person → Talmud.Person)
    (seeks : Talmud.Person → Talmud.Person → Prop)
    (city : king Catalog.gath = Catalog.achish)
    (line : father Catalog.achish = Catalog.maoch)
    (flight : route Catalog.david = (Catalog.israel,Catalog.philistia,Catalog.gath))
    (wives : house Catalog.david = [Catalog.ahinoam,Catalog.abigail])
    (first : home Catalog.ahinoam = Catalog.«jezreel-h3157g»)
    (second : former Catalog.abigail = Catalog.nabal ∧ home Catalog.nabal = Catalog.carmel)
    (report : ¬seeks Catalog.saul Catalog.david) :
    father (king (route Catalog.david).2.2) = Catalog.maoch ∧ (house Catalog.david).length = 2 ∧ home Catalog.ahinoam ≠ home (former Catalog.abigail) ∧ ¬seeks Catalog.saul Catalog.david := by
  simp [flight,city,line,wives,first,second.1,second.2,report]
  decide

/-! 1Sa.27.5 1Sa.27.6 1Sa.27.7 | achish david ziklag judah philistia | How long did David live among the Philistines?
Achis gives David Siceleg, later attached to the kings of Juda. The Douay, Latin and Italian give four months in Philistia. The Russian reads a year and four months. Counting the year as twelve months makes the difference explicit. -/
theorem sixteenMonths (gift : Talmud.Person → Talmud.Person → Catalog.Entry)
    (heldBy : Catalog.Entry → Talmud.Person)
    (douay russian : Talmud.Person → Catalog.Entry → Nat)
    (grant : gift Catalog.achish Catalog.david = Catalog.ziklag)
    (town : heldBy Catalog.ziklag = Catalog.judah)
    (shorter : douay Catalog.david Catalog.philistia = 4)
    (longer : russian Catalog.david Catalog.philistia = 12 + 4) :
    heldBy (gift Catalog.achish Catalog.david) = Catalog.judah ∧ russian Catalog.david Catalog.philistia = 16 ∧ russian Catalog.david Catalog.philistia - douay Catalog.david Catalog.philistia = 12 := by
  rw [grant,town]
  exact ⟨rfl,by omega,by omega⟩

/-! 1Sa.27.8 1Sa.27.9 | david geshur-south girzites amalek shur egypt achish | Whom did David raid?
The groups named on the way to Sur and Egypt are Gessuri, Gerzi and the Amalecites. David returns to Achis after the raids. -/
theorem threeRaided (targets : Talmud.Person → List Catalog.Entry)
    (road : Catalog.Entry → Catalog.Entry)
    (returns : Talmud.Person → Talmud.Person → Prop)
    (list : targets Catalog.david = [Catalog.«geshur-south»,Catalog.girzites,Catalog.amalek])
    (way : road Catalog.shur = Catalog.egypt)
    (court : returns Catalog.david Catalog.achish) :
    (targets Catalog.david).Nodup ∧ (targets Catalog.david).length = 3 ∧ road Catalog.shur ∉ targets Catalog.david ∧ returns Catalog.david Catalog.achish := by
  rw [list,way]
  exact ⟨by decide,by decide,by decide,court⟩

/-! 1Sa.27.8 1Sa.27.10 1Sa.27.11 1Sa.27.12 | david achish negeb judah jerahmeel kenite gath philistia israel amalek | What did David tell Achis?
David describes raids in the south of Juda, Jerameel and Ceni. Achis believes this will make David odious to Israel. His report and the preceding list give different targets. -/
theorem believed (report : Talmud.Person → Talmud.Person → Catalog.Entry → List (Sum Talmud.Person Catalog.Entry))
    (home : Talmud.Person → Catalog.Entry)
    (accepts : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (people : Catalog.Entry → Catalog.Entry)
    (words : report Catalog.david Catalog.achish Catalog.negeb = [.inl Catalog.judah,.inl Catalog.jerahmeel,.inr Catalog.kenite])
    (town : home Catalog.achish = Catalog.gath)
    (country : people Catalog.gath = Catalog.philistia)
    (trust : accepts Catalog.achish Catalog.david Catalog.israel) :
    people (home Catalog.achish) = Catalog.philistia ∧ accepts Catalog.achish Catalog.david Catalog.israel ∧ Sum.inr Catalog.amalek ∉ report Catalog.david Catalog.achish Catalog.negeb := by
  rw [town,country,words]
  exact ⟨rfl,trust,by decide⟩

/-! 1Sa.28.1 1Sa.28.2 | philistia israel achish david | What did Achis appoint?
As the Philistines gather against Israel, Achis tells David he will be keeper of his head for ever. -/
theorem keeper (against : Catalog.Entry → Talmud.Person → Prop)
    (keeper : Talmud.Person → Nat → Talmud.Person)
    (war : against Catalog.philistia Catalog.israel)
    (charge : ∀ n, keeper Catalog.achish n = Catalog.david) :
    against Catalog.philistia Catalog.israel ∧ ¬∃ n, keeper Catalog.achish n ≠ Catalog.david := by
  exact ⟨war,fun ⟨n,h⟩ => h (charge n)⟩

/-! 1Sa.28.3 1Sa.28.4 1Sa.28.5 1Sa.28.6 | samuel ramatha-samuel israel gilboa philistia shunem saul | Why did Saul seek a medium?
Samuel is buried in Ramatha. Israel and the Philistines are at Gelboe and Sunam. The Douay reports no answer to Saul by dream, priest or prophet. -/
theorem threeSilent (tomb : Talmud.Person → Catalog.Entry)
    (camp : Talmud.Person → Catalog.Entry)
    (enemy : Catalog.Entry → Catalog.Entry)
    (reply : Talmud.Person → String → Prop)
    (grave : tomb Catalog.samuel = Catalog.«ramatha-samuel»)
    (line : camp Catalog.israel = Catalog.gilboa ∧ enemy Catalog.philistia = Catalog.shunem)
    (silence : ¬reply Catalog.saul "dream" ∧ ¬reply Catalog.saul "priest" ∧ ¬reply Catalog.saul "prophet") :
    tomb Catalog.samuel ∉ [camp Catalog.israel,enemy Catalog.philistia] ∧ ¬∃ way ∈ ["dream","priest","prophet"], reply Catalog.saul way := by
  rw [grave,line.1,line.2]
  exact ⟨by decide,by simp [silence.1,silence.2.1,silence.2.2]⟩

/-! 1Sa.28.7 1Sa.28.8 1Sa.28.9 1Sa.28.10 | saul en-dor | How did Saul go to the woman?
Disguised, by night, with two men; he swore no evil would come to her. -/
theorem disguised (companions : Talmud.Person → Catalog.Entry → Nat)
    (night : companions Catalog.saul Catalog.«en-dor» = 2) :
    1 + companions Catalog.saul Catalog.«en-dor» = 3 := by
  omega

/-! 1Sa.28.11 1Sa.28.12 1Sa.28.13 1Sa.28.14 | samuel saul | How did the woman know it was Saul?
When she saw Samuel she cried out: “Thou art Saul.” An old man came up, covered with a mantle. -/
theorem recognized (sees recognizes : Talmud.Person → Prop)
    (vision : sees Catalog.samuel)
    (cry : sees Catalog.samuel → recognizes Catalog.saul) :
    ∃ p q, p ≠ q ∧ sees p ∧ recognizes q := by
  exact ⟨Catalog.samuel,Catalog.saul,by decide,vision,cry vision⟩

/-! 1Sa.28.15 1Sa.28.16 1Sa.28.17 1Sa.28.18 1Sa.28.19 | samuel saul amalek david israel philistia | What did Samuel foretell?
Samuel recalls Saul’s failure over Amalec. The speech names David as recipient of the kingdom and announces defeat for Israel and death for Saul and his sons the next day. -/
theorem tomorrow (rebuke : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (successor : Talmud.Person → Talmud.Person)
    (defeat : Talmud.Person → Catalog.Entry → Nat)
    (endDay : Talmud.Person → Nat)
    (today : Nat)
    (reproof : rebuke Catalog.samuel Catalog.saul Catalog.amalek)
    (transfer : successor Catalog.saul = Catalog.david)
    (war : defeat Catalog.israel Catalog.philistia = today + 1)
    (death : endDay Catalog.saul = today + 1) :
    rebuke Catalog.samuel Catalog.saul Catalog.amalek ∧ successor Catalog.saul ≠ Catalog.saul ∧ endDay Catalog.saul = defeat Catalog.israel Catalog.philistia := by
  rw [transfer]
  exact ⟨reproof,by decide,by omega⟩

/-! 1Sa.28.20 1Sa.28.21 1Sa.28.22 | saul samuel | Why did Saul fall?
For fear of Samuel’s words, and he had eaten no bread all that day and night. -/
theorem fasting (frightened : Talmud.Person → Talmud.Person → Prop)
    (eats : Talmud.Person → Bool → Prop)
    (fear : frightened Catalog.saul Catalog.samuel)
    (fast : ¬eats Catalog.saul false ∧ ¬eats Catalog.saul true) :
    frightened Catalog.saul Catalog.samuel ∧ ¬∃ night, eats Catalog.saul night := by
  exact ⟨fear,fun ⟨n,h⟩ => by cases n <;> simp [fast.1,fast.2] at h⟩

/-! 1Sa.28.23 1Sa.28.24 1Sa.28.25 | saul | What did the woman set before him?
A fatted calf and unleavened bread; they ate and went away that night. -/
theorem fattedCalf (meal : Talmud.Person → List String)
    (supper : meal Catalog.saul = ["fatted calf","unleavened bread"]) :
    "unleavened bread" ∈ meal Catalog.saul ∧ (meal Catalog.saul).length = 2 := by
  rw [supper]
  decide

/-! 1Sa.29.1 1Sa.29.2 1Sa.29.3 | philistia aphek israel jezreel hebrews achish david saul | What did the princes ask?
At Aphec the Philistine princes question the presence of Hebrews while Israel camps by the fountain in Jezrahel. Achis identifies David as a former servant of Saul. -/
theorem vouched (camp : Catalog.Entry → Catalog.Entry)
    (fountain : Talmud.Person → Catalog.Entry)
    (questions : Catalog.Entry → Catalog.Entry → Prop)
    (vouches : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (army : camp Catalog.philistia = Catalog.aphek)
    (spring : fountain Catalog.israel = Catalog.jezreel)
    (objection : questions Catalog.philistia Catalog.hebrews)
    (reply : vouches Catalog.achish Catalog.david Catalog.saul) :
    camp Catalog.philistia ≠ fountain Catalog.israel ∧ questions Catalog.philistia Catalog.hebrews ∧ ∃ p, vouches p Catalog.david Catalog.saul := by
  rw [army,spring]
  exact ⟨by decide,objection,_,reply⟩

/-! 1Sa.29.4 1Sa.29.5 | philistia david saul | Why was David sent back?
“Lest he become an adversary to us in the battle … Is not this David, to whom they sung … David his ten thousands?” -/
theorem adversary (fears : Catalog.Entry → Talmud.Person → Prop)
    (praise : Talmud.Person → Nat)
    (danger : fears Catalog.philistia Catalog.david)
    (song : praise Catalog.david = 10000 ∧ praise Catalog.saul = 1000) :
    ∃ p, fears Catalog.philistia p ∧ praise Catalog.saul < praise p := by
  exact ⟨_,danger,by omega⟩

/-! 1Sa.29.6 1Sa.29.7 1Sa.29.8 1Sa.29.9 1Sa.29.10 1Sa.29.11 | achish david philistia jezreel | How did Achis send him away?
“Thou art good in my sight, as an angel of God,” but the princes have said, he shall not go up. -/
theorem angel (approves : Talmud.Person → Talmud.Person → Prop)
    (allows : Catalog.Entry → Talmud.Person → Prop)
    (advance : Catalog.Entry → Catalog.Entry)
    (good : approves Catalog.achish Catalog.david)
    (refusal : ¬allows Catalog.philistia Catalog.david)
    (march : advance Catalog.philistia = Catalog.jezreel) :
    advance Catalog.philistia = Catalog.jezreel ∧ ¬∀ p, approves Catalog.achish p → allows Catalog.philistia p := by
  exact ⟨march,fun h => refusal (h _ good)⟩

/-! 1Sa.30.1 1Sa.30.2 1Sa.30.3 1Sa.30.4 1Sa.30.5 | amalek negeb ziklag david ahinoam abigail jezreel-h3157g nabal carmel | What did David find at Siceleg?
Amalec raids the south and burns Siceleg. David’s wives are captives. Achinoam is from Jezrahel, and Abigail was the wife of Nabal of Carmel. -/
theorem slainNone (raids : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (wives : Talmud.Person → List Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (former : Talmud.Person → Talmud.Person)
    (captive dead : Talmud.Person → Prop)
    (fire : raids Catalog.amalek Catalog.negeb Catalog.ziklag)
    (house : wives Catalog.david = [Catalog.ahinoam,Catalog.abigail])
    (family : home Catalog.ahinoam = Catalog.«jezreel-h3157g» ∧ former Catalog.abigail = Catalog.nabal ∧ home Catalog.nabal = Catalog.carmel)
    (taken : captive Catalog.ahinoam ∧ captive Catalog.abigail)
    (spared : ∀ p, captive p → ¬dead p) :
    raids Catalog.amalek Catalog.negeb Catalog.ziklag ∧ home Catalog.ahinoam ≠ home (former Catalog.abigail) ∧ ∀ p ∈ wives Catalog.david, ¬dead p := by
  rw [family.1,family.2.1,family.2.2,house]
  exact ⟨fire,by decide,by simp [spared _ taken.1,spared _ taken.2]⟩

/-! 1Sa.30.6 1Sa.30.7 1Sa.30.8 | abiathar ahimelech david | What did the Lord answer?
“Pursue after them: for thou shalt surely overtake them, and take the prey.” -/
theorem pursue (father : Talmud.Person → Talmud.Person)
    (asks : Talmud.Person → Talmud.Person → Prop)
    (go recovers : Talmud.Person → Prop)
    (priest : father Catalog.abiathar = Catalog.ahimelech)
    (question : asks Catalog.david Catalog.abiathar)
    (answer : asks Catalog.david Catalog.abiathar → go Catalog.david → recovers Catalog.david) :
    ∃ p, father p = Catalog.ahimelech ∧ asks Catalog.david p ∧ (go Catalog.david → recovers Catalog.david) := by
  exact ⟨_,priest,question,answer question⟩

/-! 1Sa.30.11 1Sa.30.12 1Sa.30.13 1Sa.30.14 1Sa.30.15 | david egypt amalek negeb cherethite judah caleb ziklag | Who led David to the camp?
A servant from Egypt guides David to the raiders from Amalec. He describes the attack on the southern country and the burning of Siceleg. The three days since his master left him match the period without food or water. -/
theorem threeDays (guide : Talmud.Person → Catalog.Entry)
    (master : Catalog.Entry → Catalog.Entry)
    (targets : Catalog.Entry → List (Sum Talmud.Person Catalog.Entry))
    (days hungry : Catalog.Entry → Nat)
    (rescued : guide Catalog.david = Catalog.egypt)
    (owner : master Catalog.egypt = Catalog.amalek)
    (report : targets Catalog.negeb = [.inr Catalog.cherethite,.inl Catalog.judah,.inl Catalog.caleb,.inr Catalog.ziklag])
    (fast : hungry Catalog.egypt = 3)
    (left : days Catalog.egypt = 3) :
    master (guide Catalog.david) = Catalog.amalek ∧ days (guide Catalog.david) = hungry (guide Catalog.david) ∧ Sum.inr Catalog.ziklag ∈ targets Catalog.negeb := by
  rw [rescued,owner,fast,left,report]
  decide

/-! 1Sa.30.10 1Sa.30.16 1Sa.30.17 | philistia judah david | How many Amalecites escaped?
The raiders celebrate spoil from the Philistines and Juda. Four hundred young men escape on camels. This number equals the count of David’s pursuit party, but the two counts refer to different parties. -/
theorem fourHundredFled (spoil : Catalog.Entry → Talmud.Person → Prop)
    (pursuers : Talmud.Person → Nat)
    (fugitives : Nat)
    (loot : spoil Catalog.philistia Catalog.judah)
    (attack : pursuers Catalog.david = 400)
    (escaped : fugitives = 400) :
    spoil Catalog.philistia Catalog.judah ∧ fugitives = pursuers Catalog.david := by
  exact ⟨loot,escaped.trans attack.symm⟩

/-! 1Sa.30.18 1Sa.30.19 1Sa.30.20 | david amalek | Was anything missing?
“Nothing missing small or great”: David recovered all, and the flocks were called David’s prey. -/
theorem nothingMissing (taken recovered : Talmud.Person → Catalog.Entry → Nat → Prop)
    (allGoods : ∀ x, taken Catalog.david Catalog.amalek x → recovered Catalog.david Catalog.amalek x) :
    ¬∃ x, taken Catalog.david Catalog.amalek x ∧ ¬recovered Catalog.david Catalog.amalek x := by
  exact fun ⟨x,h,n⟩ => n (allGoods x h)

/-! 1Sa.30.26 1Sa.30.27 1Sa.30.28 1Sa.30.29 1Sa.30.30 1Sa.30.31 | david ziklag judah baalath-beer negeb bethel-h1008h jattir aroer-h6177i siphmoth eshtemoa racal jerahmeel kenite hormah bor-ashan athach hebron | To whom did David send the spoil?
From Siceleg David sends presents to the elders of Juda. The list gives thirteen named destinations from Bethel to Hebron, including groups of towns, then leaves other places unnamed. -/
theorem thirteen (sends : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (south : Catalog.Entry → Catalog.Entry)
    (places : List (Sum Talmud.Person Catalog.Entry))
    (gifts : sends Catalog.david Catalog.ziklag Catalog.judah)
    (location : south Catalog.«baalath-beer» = Catalog.negeb)
    (roll : places = [.inr Catalog.«bethel-h1008h»,.inr Catalog.«baalath-beer»,.inr Catalog.jattir,.inr Catalog.«aroer-h6177i»,.inr Catalog.siphmoth,.inr Catalog.eshtemoa,.inr Catalog.racal,.inl Catalog.jerahmeel,.inr Catalog.kenite,.inr Catalog.hormah,.inr Catalog.«bor-ashan»,.inr Catalog.athach,.inr Catalog.hebron]) :
    sends Catalog.david Catalog.ziklag Catalog.judah ∧ places.length = 13 ∧ places.Nodup ∧ places.getLast? = some (.inr Catalog.hebron) ∧ (places.zip presents)[10]? = some (.inr Catalog.«bor-ashan»,"lake Asan") ∧ Sum.inr (south Catalog.«baalath-beer») ∉ places := by
  rw [roll,location]
  exact ⟨gifts,by decide⟩

/-! 1Sa.31.1 1Sa.31.2 1Sa.31.3 | israel philistia gilboa-mount saul jonathan abinadab malchi-shua | Who fell on Gelboe?
Jonathan, Abinadab and Melchisua; the archers overtook Saul and wounded him. -/
theorem threeSons (battle : Talmud.Person → Catalog.Entry → Catalog.Entry)
    (fallen : Talmud.Person → List Talmud.Person)
    (field : battle Catalog.israel Catalog.philistia = Catalog.«gilboa-mount»)
    (sons : fallen Catalog.saul = [Catalog.jonathan,Catalog.abinadab,Catalog.«malchi-shua»]) :
    battle Catalog.israel Catalog.philistia = Catalog.«gilboa-mount» ∧ (fallen Catalog.saul).Nodup ∧ (fallen Catalog.saul).length = 3 := by
  rw [sons]
  exact ⟨field,by decide,rfl⟩

/-! 1Sa.31.4 1Sa.31.5 1Sa.31.6 1Sa.31.7 | saul israel jordan philistia | Who died that day?
The king, three sons and armourbearer are counted before the wider reference to the men who fell. These five give a lower bound. The Israelites beyond the Jordan flee at the news. -/
theorem allDied (sons : Talmud.Person → Nat)
    (total : Nat)
    (beyond : Talmud.Person → Catalog.Entry → Prop)
    (occupy : Catalog.Entry → Prop)
    (family : sons Catalog.saul = 3)
    (included : 1 + sons Catalog.saul + 1 ≤ total)
    (flight : beyond Catalog.israel Catalog.jordan)
    (towns : beyond Catalog.israel Catalog.jordan → occupy Catalog.philistia) :
    5 ≤ total ∧ occupy Catalog.philistia := by
  exact ⟨by omega,towns flight⟩

/-! 1Sa.31.8 1Sa.31.9 1Sa.31.10 | philistia saul gilboa-mount beth-ashtoreth beth-shean | What was done to Saul’s body?
The Philistines find Saul on Gelboe. They put his armour in the temple of Astaroth and hang his body on the wall of Bethsan. -/
theorem threePlaces (finds : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (armour body : Talmud.Person → Catalog.Entry)
    (nextDay : finds Catalog.philistia Catalog.saul = Catalog.«gilboa-mount»)
    (spoils : armour Catalog.saul = Catalog.«beth-ashtoreth»)
    (wall : body Catalog.saul = Catalog.«beth-shean») :
    [finds Catalog.philistia Catalog.saul,armour Catalog.saul,body Catalog.saul].Nodup := by
  rw [nextDay,spoils,wall]
  decide

/-! 1Sa.31.11 1Sa.31.12 1Sa.31.13 | jabesh gilead philistia saul beth-shean | Who buried Saul?
The valiant men of Jabes Galaad, walking all night, burned the bodies and fasted seven days. -/
theorem sevenDaysFast (district : Catalog.Entry → Catalog.Entry)
    (heard : Catalog.Entry → Catalog.Entry → Prop)
    (fromWall : Catalog.Entry → Talmud.Person → Catalog.Entry)
    (fast : Catalog.Entry → Nat)
    (city : district Catalog.jabesh = Catalog.gilead)
    (report : heard Catalog.jabesh Catalog.philistia)
    (night : fromWall Catalog.jabesh Catalog.saul = Catalog.«beth-shean»)
    (days : fast Catalog.jabesh = 7) :
    ∃ town, district town = Catalog.gilead ∧ heard town Catalog.philistia ∧ fromWall town Catalog.saul ≠ town ∧ fast town = 7 := by
  exact ⟨_,city,report,by rw [night]; decide,days⟩

end Bible.OneSamuelGilboa
