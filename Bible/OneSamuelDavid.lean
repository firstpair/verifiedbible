import Bible.Catalog

namespace Bible.OneSamuelDavid

-- Jesse's sons passed over before David (16:6–10).
def passedOver : List String := ["Eliab", "Abinadab", "Samma"]
def jesseSons : Nat := 8

-- Goliath's armour in sicles (17:5–7).
def mail : Nat := 5000
def spearHead : Nat := 600

/-! 1Sa.16.1 1Sa.16.2 1Sa.16.3 1Sa.16.4 1Sa.16.5 | samuel saul bethlehem jesse israel | How was Samuel to go to Bethlehem?
Samuel fears Saul. He goes to Bethlehem for the sacrifice and invites Isai, from whose house a king for Israel is to be chosen. -/
theorem peaceable (fears invites : Talmud.Person → Talmud.Person → Prop)
    (destination : Talmud.Person → Catalog.Entry)
    (house : Talmud.Person → Talmud.Person)
    (danger : fears Catalog.samuel Catalog.saul)
    (journey : destination Catalog.samuel = Catalog.bethlehem)
    (invitation : invites Catalog.samuel Catalog.jesse)
    (choice : house Catalog.israel = Catalog.jesse) :
    ∃ p, fears p Catalog.saul ∧ destination p = Catalog.bethlehem ∧ invites p (house Catalog.israel) := by
  rw [choice]
  exact ⟨_,danger,journey,invitation⟩

/-! 1Sa.16.6 1Sa.16.7 1Sa.16.8 1Sa.16.9 1Sa.16.10 | jesse samuel eliab abinadab-h0041i shimeah | Why was Eliab passed over?
“Man seeth those things that appear, but the Lord beholdeth the heart.” Seven sons passed before Samuel. -/
theorem sevenPassed (shown : Talmud.Person → Talmud.Person → List Talmud.Person)
    (others : List Talmud.Person)
    (order : shown Catalog.jesse Catalog.samuel = [Catalog.eliab,Catalog.«abinadab-h0041i»,Catalog.shimeah] ++ others)
    (count : (shown Catalog.jesse Catalog.samuel).length = 7) :
    others.length = 4 ∧ (shown Catalog.jesse Catalog.samuel).take 3 = [Catalog.eliab,Catalog.«abinadab-h0041i»,Catalog.shimeah] := by
  rw [order] at *
  simp only [List.length_append,List.length_cons,List.length_nil] at count
  exact ⟨by omega,rfl⟩

/-! 1Sa.16.11 1Sa.16.12 1Sa.16.13 | jesse david samuel ramatha-samuel | Who remained?
The youngest, keeping the sheep: ruddy and beautiful. “Arise, and anoint him, for this is he.” -/
theorem youngest (youngest : Talmud.Person → Talmud.Person)
    (anoints : Talmud.Person → Talmud.Person → Prop)
    (returnsTo : Talmud.Person → Catalog.Entry)
    (boy : youngest Catalog.jesse = Catalog.david)
    (oil : anoints Catalog.samuel Catalog.david)
    (home : returnsTo Catalog.samuel = Catalog.«ramatha-samuel») :
    ∃ p, anoints p (youngest Catalog.jesse) ∧ returnsTo p = Catalog.«ramatha-samuel» := by
  rw [boy]
  exact ⟨_,oil,home⟩

/-! 1Sa.16.14 1Sa.16.15 1Sa.16.16 1Sa.16.17 1Sa.16.18 | saul jesse bethlehem | What did Saul’s servants advise?
Saul asks for a good player. A servant describes a son of Isai of Bethlehem who has that skill. -/
theorem harp (father : Talmud.Person → Talmud.Person)
    (city : Talmud.Person → Catalog.Entry)
    (player : Talmud.Person → Prop)
    (meets : Talmud.Person → Talmud.Person → Prop)
    (request : ∀ p, player p → meets p Catalog.saul)
    (report : ∃ p, father p = Catalog.jesse ∧ player p)
    (origin : city Catalog.jesse = Catalog.bethlehem) :
    ∃ p, city (father p) = Catalog.bethlehem ∧ meets p Catalog.saul := by
  obtain ⟨p,h,s⟩ := report
  exact ⟨p,by rw [h,origin],request p s⟩

/-! 1Sa.16.19 1Sa.16.20 1Sa.16.21 1Sa.16.22 1Sa.16.23 | jesse david saul | What happened when David played?
Isai sent bread, wine and a kid; when David played, Saul was refreshed and the evil spirit departed. -/
theorem refreshed (sends : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (plays : Talmud.Person → Nat → Prop)
    (relief troubled : Talmud.Person → Nat → Prop)
    (sent : sends Catalog.jesse Catalog.david Catalog.saul)
    (effect : ∀ t, plays Catalog.david t → relief Catalog.saul t ∧ ¬troubled Catalog.saul t) :
    ∃ p, sends Catalog.jesse p Catalog.saul ∧ ¬∃ t, plays p t ∧ troubled Catalog.saul t := by
  exact ⟨_,sent,fun ⟨t,h,u⟩ => (effect t h).2 u⟩

/-! 1Sa.17.1 1Sa.17.2 1Sa.17.3 1Sa.17.4 | judah socoh ephes-dammim azekah philistia saul israel elah-valley goliath gath | How tall was Goliath?
The Douay describes Goliath of Geth as six cubits and a span. The armies stand on opposite sides of the valley. The Philistine camp lies between Socho and Azeca in Juda. -/
theorem sixAndSpan (territory : Talmud.Person → List Catalog.Entry)
    (camp : Catalog.Entry → Catalog.Entry)
    (valley : Talmud.Person → Talmud.Person → Catalog.Entry)
    (fromTown : Talmud.Person → Catalog.Entry)
    (height : Talmud.Person → Nat × Nat)
    (region : territory Catalog.judah = [Catalog.socoh,Catalog.«ephes-dammim»,Catalog.azekah])
    (post : camp Catalog.philistia = Catalog.«ephes-dammim»)
    (field : valley Catalog.saul Catalog.israel = Catalog.«elah-valley»)
    (home : fromTown Catalog.goliath = Catalog.gath)
    (size : height Catalog.goliath = (6,1)) :
    camp Catalog.philistia ∈ territory Catalog.judah ∧ camp Catalog.philistia ≠ valley Catalog.saul Catalog.israel ∧ ∃ warrior, fromTown warrior = Catalog.gath ∧ height warrior = (6,1) := by
  rw [post,region,field]
  exact ⟨by decide,by decide,_,home,size⟩

/-! 1Sa.17.6 1Sa.17.7 | goliath | How heavy was the spear?
The spear head weighed six hundred sicles of iron, beside a coat of mail of five thousand sicles of brass. -/
theorem armour : spearHead + mail = 5600 ∧ spearHead < mail := by decide

/-! 1Sa.17.8 1Sa.17.9 1Sa.17.10 1Sa.17.11 | goliath saul | What were Goliath’s terms?
One man for one: “If he be able … we will be servants to you: but if I prevail … you shall be servants.” -/
theorem terms (wins : Bool) : (if wins then "Philistines serve" else "Israel serves") = "Philistines serve" ↔ wins = true := by
  cases wins <;> decide

/-! 1Sa.17.12 1Sa.17.13 1Sa.17.14 1Sa.17.15 1Sa.17.16 | jesse saul eliab abinadab-h0041i shimeah judah bethlehem david philistia | How long did Goliath present himself?
Of the eight sons of Isai of Bethlehem Juda, the three eldest follow Saul. David goes back to tend the sheep. The challenge is repeated morning and evening for forty days. -/
theorem fortyDays (sons : Talmud.Person → Nat)
    (follow : Talmud.Person → List Talmud.Person)
    (home : Talmud.Person → Talmud.Person × Catalog.Entry)
    (days : Catalog.Entry → Nat)
    (shepherd : Talmud.Person → Catalog.Entry → Prop)
    (count : sons Catalog.jesse = jesseSons)
    (elders : follow Catalog.saul = [Catalog.eliab,Catalog.«abinadab-h0041i»,Catalog.shimeah])
    (father : home Catalog.jesse = (Catalog.judah,Catalog.bethlehem))
    (sheep : shepherd Catalog.david Catalog.bethlehem)
    (duration : days Catalog.philistia = 40) :
    sons Catalog.jesse - (follow Catalog.saul).length = 5 ∧ Catalog.david ∉ follow Catalog.saul ∧ shepherd Catalog.david (home Catalog.jesse).2 ∧ days Catalog.philistia * 2 = 80 := by
  rw [count,elders,father,duration]
  exact ⟨rfl,by decide,sheep,rfl⟩

/-! 1Sa.17.17 1Sa.17.18 1Sa.17.19 | jesse david saul israel philistia elah-valley | What did David carry?
An ephi of frumenty, ten loaves for his brethren, and ten cheeses for the tribune. -/
theorem tenAndTen (shipment : Talmud.Person → Talmud.Person → Nat × Nat)
    (front : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry)
    (loads : shipment Catalog.jesse Catalog.david = (10,10))
    (camp : front Catalog.saul Catalog.israel Catalog.philistia = Catalog.«elah-valley») :
    front Catalog.saul Catalog.israel Catalog.philistia = Catalog.«elah-valley» ∧ (shipment Catalog.jesse Catalog.david).1 + (shipment Catalog.jesse Catalog.david).2 = 20 := by
  rw [loads]
  exact ⟨camp,rfl⟩

/-! 1Sa.17.20 1Sa.17.21 1Sa.17.22 1Sa.17.23 1Sa.17.24 | jesse david magala-camp philistia goliath gath israel | What did David see at the camp?
David goes as Isai commands. At Magala he hears Goliath of Geth, the Philistine champion. The men of Israel run away. -/
theorem fled (sent : Talmud.Person → Talmud.Person → Catalog.Entry)
    (champion : Catalog.Entry → Talmud.Person)
    (city : Talmud.Person → Catalog.Entry)
    (flees : Talmud.Person → Talmud.Person → Prop)
    (errand : sent Catalog.jesse Catalog.david = Catalog.«magala-camp»)
    (challenge : champion Catalog.philistia = Catalog.goliath)
    (origin : city Catalog.goliath = Catalog.gath)
    (flight : flees Catalog.israel Catalog.goliath) :
    sent Catalog.jesse Catalog.david = Catalog.«magala-camp» ∧ city (champion Catalog.philistia) = Catalog.gath ∧ flees Catalog.israel (champion Catalog.philistia) := by
  rw [challenge]
  exact ⟨errand,origin,flight⟩

/-! 1Sa.17.25 1Sa.17.26 1Sa.17.27 | david israel philistia | What reward was offered?
Great riches, the king’s daughter, and his father’s house free of tribute in Israel. -/
theorem threeRewards (hears : Talmud.Person → Talmud.Person → Catalog.Entry → List String)
    (terms : hears Catalog.david Catalog.israel Catalog.philistia = ["wealth","marriage","freedom for his father’s house"]) :
    (hears Catalog.david Catalog.israel Catalog.philistia).Nodup ∧ (hears Catalog.david Catalog.israel Catalog.philistia).length = 3 := by
  rw [terms]
  decide

/-! 1Sa.17.28 1Sa.17.29 1Sa.17.30 1Sa.17.31 | eliab david saul | What did Eliab accuse?
“I know thy pride, and the naughtiness of thy heart.” David answered: “Is there not cause to speak?” -/
theorem cause (accuses heardBy : Talmud.Person → Talmud.Person → Prop)
    (rebuke : accuses Catalog.eliab Catalog.david)
    (word : heardBy Catalog.david Catalog.saul) :
    ∃ speaker, accuses Catalog.eliab speaker ∧ heardBy speaker Catalog.saul ∧ speaker ≠ Catalog.eliab := by
  exact ⟨_,rebuke,word,by decide⟩

/-! 1Sa.17.32 1Sa.17.33 1Sa.17.34 1Sa.17.35 1Sa.17.36 1Sa.17.37 | david saul philistia | What was David’s argument?
David argues from deliverance from lion and bear to deliverance from the Philistine. The inference uses his stated confidence that the same help will continue. -/
theorem lionAndBear (reports : Talmud.Person → Talmud.Person → String → Prop)
    (expects : Talmud.Person → Catalog.Entry → Prop)
    (examples : reports Catalog.david Catalog.saul "lion" ∧ reports Catalog.david Catalog.saul "bear")
    (analogy : ∀ p, reports p Catalog.saul "lion" → reports p Catalog.saul "bear" → expects p Catalog.philistia) :
    ∃ p, reports p Catalog.saul "lion" ∧ expects p Catalog.philistia := by
  exact ⟨_,examples.1,analogy _ examples.1 examples.2⟩

/-! 1Sa.17.38 1Sa.17.39 | david saul | Why did David put off Saul’s armour?
“I cannot go thus, for I am not used to it.” -/
theorem notUsed (usedTo canGoIn : Talmud.Person → Talmud.Person → Prop)
    (condition : ∀ p q, canGoIn p q → usedTo p q)
    (new : ¬usedTo Catalog.david Catalog.saul) :
    ¬canGoIn Catalog.david Catalog.saul := by
  exact fun h => new (condition _ _ h)

/-! 1Sa.17.41 1Sa.17.42 1Sa.17.43 1Sa.17.44 | david philistia goliath | Why did Goliath despise David?
A ruddy young man with a staff: “Am I a dog, that thou comest to me with a staff?” -/
theorem aDog (brings : Talmud.Person → String → Prop)
    (despises : Catalog.Entry → Talmud.Person → Prop)
    (staff : brings Catalog.david "staff")
    (contempt : despises Catalog.philistia Catalog.david) :
    ∃ p, despises Catalog.philistia p ∧ brings p "staff" := by
  exact ⟨_,contempt,staff⟩

/-! 1Sa.17.45 1Sa.17.46 1Sa.17.47 | david philistia israel | With what does the Lord save?
“The Lord saveth not with sword and spear: for it is his battle.” -/
theorem notSword (addresses : Talmud.Person → Catalog.Entry → Prop)
    (depends : Talmud.Person → String → Prop)
    (challenge : addresses Catalog.david Catalog.philistia)
    (faith : ¬depends Catalog.israel "sword" ∧ ¬depends Catalog.israel "spear") :
    addresses Catalog.david Catalog.philistia ∧ ¬∃ w ∈ ["sword","spear"], depends Catalog.israel w := by
  exact ⟨challenge,by simp [faith.1,faith.2]⟩

/-! 1Sa.17.40 1Sa.17.48 1Sa.17.49 1Sa.17.50 1Sa.17.51 | david philistia goliath | How did Goliath fall?
David chooses five smooth stones from the brook and slings one at the Philistine. On that count four of the five are unused when the stone strikes. -/
theorem oneStone (selected : Talmud.Person → Nat)
    (slung : Talmud.Person → Catalog.Entry → Nat)
    (remaining : Nat)
    (brook : selected Catalog.david = 5)
    (shot : slung Catalog.david Catalog.philistia = 1)
    (partition : selected Catalog.david = slung Catalog.david Catalog.philistia + remaining) :
    remaining = 4 ∧ slung Catalog.david Catalog.philistia < remaining := by
  omega

/-! 1Sa.17.52 1Sa.17.53 1Sa.17.54 | israel philistia judah shaaraim gath ekron david jerusalem | How far did Israel pursue?
Israel and Juda chase the Philistines. The wounded lie along the way of Saraim as far as Geth and Accaron. David takes the head to Jerusalem. -/
theorem pursued (pursue : Talmud.Person → Catalog.Entry → Prop)
    (road : Catalog.Entry → List Catalog.Entry)
    (city : Talmud.Person → Catalog.Entry)
    (shout : pursue Catalog.israel Catalog.philistia ∧ pursue Catalog.judah Catalog.philistia)
    (wounded : road Catalog.shaaraim = [Catalog.gath,Catalog.ekron])
    (headTo : city Catalog.david = Catalog.jerusalem) :
    pursue Catalog.israel Catalog.philistia ∧ pursue Catalog.judah Catalog.philistia ∧ city Catalog.david ∉ road Catalog.shaaraim := by
  rw [wounded,headTo]
  exact ⟨shout.1,shout.2,by decide⟩

/-! 1Sa.17.55 1Sa.17.56 1Sa.17.57 1Sa.17.58 | saul abner david philistia jesse bethlehem | What did Saul ask?
“Whose son is this young man?” “I am the son of thy servant Isai the Bethlehemite.” -/
theorem whoseSon (asks : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (opponent : Catalog.Entry → Talmud.Person)
    (father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (question : asks Catalog.saul Catalog.abner Catalog.david)
    (warrior : opponent Catalog.philistia = Catalog.david)
    (reply : father Catalog.david = Catalog.jesse)
    (origin : home Catalog.jesse = Catalog.bethlehem) :
    asks Catalog.saul Catalog.abner (opponent Catalog.philistia) ∧ home (father (opponent Catalog.philistia)) = Catalog.bethlehem := by
  rw [warrior,reply,origin]
  exact ⟨question,rfl⟩

/-! 1Sa.18.1 1Sa.18.2 1Sa.18.3 1Sa.18.4 | saul david jonathan | What did Jonathan give David?
His coat, garments, sword, bow and girdle; his soul was knit with David’s. -/
theorem gifts (keeps : Talmud.Person → Talmud.Person → Prop)
    (gifts : Talmud.Person → Talmud.Person → List String)
    (court : keeps Catalog.saul Catalog.david)
    (gift : gifts Catalog.jonathan Catalog.david = ["coat","garments","sword","bow","girdle"]) :
    ∃ friend, keeps Catalog.saul friend ∧ "bow" ∈ gifts Catalog.jonathan friend ∧ (gifts Catalog.jonathan friend).length = 5 := by
  refine ⟨_,court,?_⟩
  rw [gift]
  decide

/-! 1Sa.18.5 1Sa.18.6 1Sa.18.7 1Sa.18.8 1Sa.18.9 | israel philistia saul david | What did the women sing?
The comparison in the song uses thousands for Saul and tens of thousands for David. The relative size of the units explains the grievance without giving a total of slain. -/
theorem tenThousands (praise : Talmud.Person → Catalog.Entry → Talmud.Person → Nat)
    (first : praise Catalog.israel Catalog.philistia Catalog.saul = 1000)
    (second : praise Catalog.israel Catalog.philistia Catalog.david = 10000) :
    praise Catalog.israel Catalog.philistia Catalog.david = 10 * praise Catalog.israel Catalog.philistia Catalog.saul ∧ praise Catalog.israel Catalog.philistia Catalog.saul < praise Catalog.israel Catalog.philistia Catalog.david := by
  omega

/-! 1Sa.18.10 1Sa.18.11 1Sa.18.12 | david saul | How often did David escape the spear?
Twice he stepped aside from the presence of Saul. -/
theorem twice (avoids : Talmud.Person → Talmud.Person → Nat)
    (escapes : avoids Catalog.david Catalog.saul = 2) :
    1 < avoids Catalog.david Catalog.saul ∧ avoids Catalog.david Catalog.saul ≤ 2 := by
  omega

/-! 1Sa.18.13 1Sa.18.14 1Sa.18.15 1Sa.18.16 | saul david israel judah | Why did Saul beware of David?
Captain over a thousand, he behaved wisely; all Israel and Juda loved him. -/
theorem thousand (appoints : Talmud.Person → Talmud.Person → Nat)
    (loves : Talmud.Person → Talmud.Person → Prop)
    (command : appoints Catalog.saul Catalog.david = 1000)
    (favour : loves Catalog.israel Catalog.david ∧ loves Catalog.judah Catalog.david) :
    ∃ captain, appoints Catalog.saul captain = 1000 ∧ ∀ p ∈ [Catalog.israel,Catalog.judah], loves p captain := by
  exact ⟨_,command,by simp [favour.1,favour.2]⟩

/-! 1Sa.18.17 1Sa.18.18 1Sa.18.19 | saul merab david israel philistia adriel meholathites | What was the condition for Merob?
Saul offers Merob to David on condition of service against the Philistines. She is given to Hadriel the Molathite. -/
theorem merob (offers : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (service : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (husband : Talmud.Person → Talmud.Person)
    (origin : Talmud.Person → Catalog.Entry)
    (pledge : offers Catalog.saul Catalog.merab Catalog.david)
    (charge : service Catalog.david Catalog.israel Catalog.philistia)
    (marriage : husband Catalog.merab = Catalog.adriel)
    (town : origin Catalog.adriel = Catalog.meholathites) :
    service Catalog.david Catalog.israel Catalog.philistia ∧ ∃ daughter, offers Catalog.saul daughter Catalog.david ∧ husband daughter ≠ Catalog.david ∧ origin (husband daughter) = Catalog.meholathites := by
  refine ⟨charge,_,pledge,?_⟩
  rw [marriage, town]
  decide

/-! 1Sa.18.20 1Sa.18.21 1Sa.18.22 1Sa.18.23 1Sa.18.24 | michal david saul philistia | Why did Saul offer Michol?
“That she may be a stumblingblock to him.” David: “I am a poor man, and of small ability.” -/
theorem stumbling (offers : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (loves : Talmud.Person → Talmud.Person → Prop)
    (snare : Talmud.Person → Catalog.Entry → Prop)
    (affection : loves Catalog.michal Catalog.david)
    (offer : offers Catalog.saul Catalog.michal Catalog.david)
    (plan : snare Catalog.david Catalog.philistia) :
    ∃ daughter, offers Catalog.saul daughter Catalog.david ∧ loves daughter Catalog.david ∧ snare Catalog.david Catalog.philistia := by
  exact ⟨_,offer,affection,plan⟩

/-! 1Sa.18.25 1Sa.18.26 1Sa.18.27 | saul michal david philistia | How many did David bring?
A hundred were asked; he slew two hundred and brought them. -/
theorem double (asked : Talmud.Person → Talmud.Person → Nat)
    (brought : Talmud.Person → Catalog.Entry → Nat)
    (price : asked Catalog.saul Catalog.michal = 100)
    (count : brought Catalog.david Catalog.philistia = 200) :
    brought Catalog.david Catalog.philistia = 2 * asked Catalog.saul Catalog.michal ∧ asked Catalog.saul Catalog.michal < brought Catalog.david Catalog.philistia := by
  omega

/-! 1Sa.18.28 1Sa.18.29 1Sa.18.30 | michal david saul philistia | What did Saul understand?
“The Lord was with David”; Michol loved him, and Saul became his enemy continually. -/
theorem enemy (loves opposes : Talmud.Person → Talmud.Person → Prop)
    (success : Talmud.Person → Catalog.Entry → Prop)
    (wife : loves Catalog.michal Catalog.david)
    (king : opposes Catalog.saul Catalog.david)
    (war : success Catalog.david Catalog.philistia) :
    ∃ p, loves Catalog.michal p ∧ opposes Catalog.saul p ∧ success p Catalog.philistia := by
  exact ⟨_,wife,king,war⟩

/-! 1Sa.19.1 1Sa.19.2 1Sa.19.3 | saul david jonathan | What did Jonathan do?
He warned David to hide, and stood beside his father in the field to speak for him. -/
theorem warned (threat : Talmud.Person → Talmud.Person → Prop)
    (warns : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (order : threat Catalog.saul Catalog.david)
    (loyalty : threat Catalog.saul Catalog.david → warns Catalog.jonathan Catalog.david Catalog.saul) :
    ∃ p, p ≠ Catalog.saul ∧ warns p Catalog.david Catalog.saul := by
  exact ⟨Catalog.jonathan,by decide,loyalty order⟩

/-! 1Sa.19.4 1Sa.19.5 1Sa.19.6 1Sa.19.7 | jonathan david saul israel philistia | How did Jonathan plead?
“He put his life in his hand, and slew the Philistine … wherefore then wilt thou sin against innocent blood?” Saul swore he should not be slain. -/
theorem innocent (defends : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (rescued : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (spared : Talmud.Person → Talmud.Person → Prop)
    (appeal : defends Catalog.jonathan Catalog.david Catalog.saul)
    (service : rescued Catalog.david Catalog.israel Catalog.philistia)
    (oath : ∀ p, defends Catalog.jonathan p Catalog.saul → rescued p Catalog.israel Catalog.philistia → spared Catalog.saul p) :
    ∃ p, rescued p Catalog.israel Catalog.philistia ∧ spared Catalog.saul p := by
  exact ⟨_,service,oath _ appeal service⟩

/-! 1Sa.19.8 1Sa.19.9 1Sa.19.10 | david philistia saul | What happened when David played again?
Saul tried to nail him to the wall; the spear struck the wall and David fled. -/
theorem spearMissed (defeats : Talmud.Person → Catalog.Entry → Prop)
    (aims hits : Talmud.Person → Talmud.Person → Prop)
    (war : defeats Catalog.david Catalog.philistia)
    (target : aims Catalog.saul Catalog.david)
    (wall : ¬hits Catalog.saul Catalog.david) :
    ∃ p, defeats p Catalog.philistia ∧ aims Catalog.saul p ∧ ¬hits Catalog.saul p := by
  exact ⟨_,war,target,wall⟩

/-! 1Sa.19.11 1Sa.19.12 1Sa.19.13 1Sa.19.14 1Sa.19.15 1Sa.19.16 1Sa.19.17 | david michal saul | How did Michol deceive the messengers?
Michol lets David down through the window. She places an image in bed. Saul’s messengers are looking for a person who has already escaped. -/
theorem image (escapes : Talmud.Person → Talmud.Person → Prop)
    (seeks : Talmud.Person → Talmud.Person → Prop)
    (inBed : Talmud.Person → Prop)
    (window : escapes Catalog.david Catalog.michal)
    (guards : seeks Catalog.saul Catalog.david)
    (gone : ∀ p, escapes p Catalog.michal → ¬inBed p) :
    ∃ p, seeks Catalog.saul p ∧ ¬inBed p := by
  exact ⟨_,guards,gone _ window⟩

/-! 1Sa.19.18 1Sa.19.19 1Sa.19.20 1Sa.19.21 | david samuel naioth ramatha-samuel saul | What happened to Saul’s messengers?
Three times he sent, and three times they prophesied with the company at Najoth. -/
theorem thriceSent (place : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (orders : Talmud.Person → Talmud.Person → Nat)
    (met : place Catalog.david = place Catalog.samuel)
    (prophet : place Catalog.samuel = (Catalog.naioth,Catalog.«ramatha-samuel»))
    (attempts : orders Catalog.saul Catalog.david = 3) :
    place Catalog.david = (Catalog.naioth,Catalog.«ramatha-samuel») ∧ 2 < orders Catalog.saul Catalog.david := by
  rw [met,prophet,attempts]
  decide

/-! 1Sa.19.22 1Sa.19.23 1Sa.19.24 | saul samuel david secu naioth ramatha-samuel | What did Saul do at Najoth?
Saul asks for Samuel and David by the great cistern at Socho. He reaches Najoth in Ramatha and prophesies too. -/
theorem alsoAmong (asksAt : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry)
    (prophecy : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (question : asksAt Catalog.saul Catalog.samuel Catalog.david = Catalog.secu)
    (answer : prophecy Catalog.saul Catalog.naioth Catalog.«ramatha-samuel») :
    ∃ p, prophecy p Catalog.naioth Catalog.«ramatha-samuel» ∧ asksAt p Catalog.samuel Catalog.david ≠ Catalog.naioth := by
  refine ⟨_,answer,?_⟩
  rw [question]
  decide

end Bible.OneSamuelDavid
