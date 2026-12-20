import Bible.Catalog

namespace Bible.EstherCourt

/-! Est.1.1 Est.1.2 Est.1.3 Est.1.4 Est.1.5 Est.1.6 Est.1.7 Est.1.9 | ahasuerus india cush susa persia media vashti | How many days does the account assign to the successive royal feasts in Susan?
The reign of Assuerus extends from India to Ethiopia. A display for the princes including the Persians and Medes is followed by seven days for the city. Vasthi also holds a feast for the women. It has no separate duration in this sum. -/
theorem feasts (realm : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (head : Talmud.Person → Catalog.Entry)
    (guest : Catalog.Entry → Prop)
    (host : Talmud.Person → Catalog.Entry → Prop)
    (days : Talmud.Person → Nat → Nat)
    (span : realm Catalog.ahasuerus Catalog.india Catalog.cush = 127)
    (seat : head Catalog.ahasuerus = Catalog.susa)
    (lords : guest Catalog.persia ∧ guest Catalog.media)
    (women : host Catalog.vashti Catalog.susa)
    (display : days Catalog.ahasuerus 1 = 180)
    (localDays : days Catalog.ahasuerus 2 = 7) :
    realm Catalog.ahasuerus Catalog.india Catalog.cush = 127 ∧ guest Catalog.media ∧ guest Catalog.persia ∧ host Catalog.vashti (head Catalog.ahasuerus) ∧
    days Catalog.ahasuerus 1 + days Catalog.ahasuerus 2 = 187 := by
  rw [seat,display,localDays]
  exact ⟨span,lords.2,lords.1,women,rfl⟩

/-! Est.1.7 Est.1.8 | ahasuerus | Does serving a drink compel acceptance?
The narrative pairs generous provision with permission to decline. Model a guest who declines. The presence of the offer cannot force acceptance in that case. -/
theorem choice (offer accepts : Prop) (given : offer) (declined : ¬ accepts) : ¬ (offer → accepts) := by
  exact fun rule => declined (rule given)

/-! Est.1.10 Est.1.11 Est.1.12 Est.1.13 Est.1.14 Est.1.15 Est.1.16 | mehuman biztha harbona bigtha abagtha zethar carkas carshena shethar admatha tarshish-h8659j meres marsena memucan ahasuerus vashti persia media | Do the seven princes in the legal consultation repeat the names of the seven eunuchs?
Two ordered lists have the same size. The king consults the princes after the eunuchs return from their mission to Vasthi. Mamuchan is last among the princes and answers first in the recorded consultation. -/
theorem council :
    let messengers := [Catalog.mehuman,Catalog.biztha,Catalog.harbona,Catalog.bigtha,Catalog.abagtha,Catalog.zethar,Catalog.carkas]
    let princes := [Catalog.carshena,Catalog.shethar,Catalog.admatha,Catalog.«tarshish-h8659j»,Catalog.meres,Catalog.marsena,Catalog.memucan]
    let principals := [Catalog.ahasuerus,Catalog.vashti]
    let countries := [Catalog.persia,Catalog.media]
    messengers.length = princes.length ∧ princes.length = 7 ∧ countries.Nodup ∧
    (messengers ++ princes ++ principals).Nodup ∧ princes.getLast? = some Catalog.memucan := by
  decide

/-! Est.1.10 Est.1.11 Est.1.12 Est.1.16 Est.1.17 Est.1.18 Est.1.19 Est.1.20 Est.1.21 Est.1.22 | vashti ahasuerus memucan persia media | Is the queen’s refusal sufficient proof that all the wives of the princes will imitate her?
Mamuchan predicts the effect of Vasthi’s refusal on the Persian and Median households. Even one wife who knows the story and declines to follow the example would disprove the prediction without calling the queen’s act into question. -/
theorem generalization (refuses predicts : Talmud.Person → Talmud.Person → Prop)
    (wives : Catalog.Entry → Nat → Prop)
    (knows imitates : Nat → Talmud.Person → Prop)
    (order : refuses Catalog.vashti Catalog.ahasuerus)
    (counsel : predicts Catalog.memucan Catalog.vashti)
    (exception : ∃ n, (wives Catalog.persia n ∨ wives Catalog.media n) ∧ knows n Catalog.vashti ∧ ¬ imitates n Catalog.vashti) :
    predicts Catalog.memucan Catalog.vashti ∧ ¬ (refuses Catalog.vashti Catalog.ahasuerus →
    ∀ n, wives Catalog.persia n ∨ wives Catalog.media n → knows n Catalog.vashti → imitates n Catalog.vashti) := by
  obtain ⟨n,w,h,k⟩ := exception
  exact ⟨counsel,fun universal => k (universal order n w h)⟩

/-! Est.2.1 Est.2.2 Est.2.3 Est.2.4 Est.2.8 Est.2.9 Est.2.15 Est.2.16 Est.2.17 Est.2.18 | esther abihail mordecai hegai susa ahasuerus vashti | Can receiving a candidate into the custody of Egeus settle the choice of the next queen?
Esther, daughter of Abihail and ward of Mardochai, is brought to Egeus in Susan. Assuerus chooses her in place of Vasthi. Assuming a second candidate and only one replacement shows why admission alone cannot settle the choice. -/
theorem selection (guard : Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (daughter adopted : Talmud.Person → Talmud.Person → Prop)
    (chooses : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (line : daughter Catalog.esther Catalog.abihail ∧ adopted Catalog.esther Catalog.mordecai)
    (arrival : guard Catalog.hegai Catalog.susa Catalog.esther)
    (others : ∃ x, guard Catalog.hegai Catalog.susa x ∧ x ≠ Catalog.esther)
    (crown : chooses Catalog.ahasuerus Catalog.esther Catalog.vashti)
    (one : ∀ p q, chooses Catalog.ahasuerus p Catalog.vashti → chooses Catalog.ahasuerus q Catalog.vashti → p = q) :
    daughter Catalog.esther Catalog.abihail ∧ adopted Catalog.esther Catalog.mordecai ∧ guard Catalog.hegai Catalog.susa Catalog.esther ∧
    ¬ ∀ p, guard Catalog.hegai Catalog.susa p → chooses Catalog.ahasuerus p Catalog.vashti := by
  obtain ⟨x,h,d⟩ := others
  exact ⟨line.1,line.2,arrival,fun all => d (one _ _ (all x h) crown)⟩

/-! Est.2.5 Est.2.6 Est.2.7 Est.2.15 Est.11.2 Est.11.3 Est.11.4 | jehoiachin judah mordecai susa benjamin tribe-benjamin esther nebuchadnezzar jerusalem babylon jair-h2971j shimei-h8096u kish-h7027j | Which three successive fathers agree in the two introductions of Mardochai?
The introduction at the gate and the dream both give Jair, Semei and Cis in the same order. The two forms of Benjamin connect the man with the tribe. Both introductions recall the deportation of Jechonias by Nabuchodonosor. The proof leaves open which antecedent the relative clause describes. -/
theorem kin (origin : Talmud.Person → Catalog.Entry)
    (adopts : Talmud.Person → Talmud.Person → Prop)
    (exile : Talmud.Person → Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (reign : Talmud.Person → Talmud.Person → Prop)
    (jerusalemKing : reign Catalog.jehoiachin Catalog.judah)
    (linked : Talmud.Person → Catalog.Entry → Prop)
    (resident : origin Catalog.mordecai = Catalog.susa)
    (tribe : linked Catalog.benjamin Catalog.«tribe-benjamin»)
    (home : adopts Catalog.mordecai Catalog.esther)
    (carried : exile Catalog.nebuchadnezzar Catalog.jehoiachin Catalog.jerusalem Catalog.babylon) :
    let gate := [Catalog.mordecai,Catalog.«jair-h2971j»,Catalog.«shimei-h8096u»,Catalog.«kish-h7027j»]
    let dream := [("Mardochai",Catalog.mordecai),("Jair",Catalog.«jair-h2971j»),("Semei",Catalog.«shimei-h8096u»),("Cis",Catalog.«kish-h7027j»)]
    gate = dream.map Prod.snd ∧ gate.Nodup ∧ (gate.zip gate.tail).length = 3 ∧
    origin gate[0] = Catalog.susa ∧ adopts gate[0] Catalog.esther ∧ linked Catalog.benjamin Catalog.«tribe-benjamin» ∧
    reign Catalog.jehoiachin Catalog.judah ∧
    exile Catalog.nebuchadnezzar Catalog.jehoiachin Catalog.jerusalem Catalog.babylon := by
  exact ⟨by decide,by decide,by decide,resident,home,tribe,jerusalemKing,carried⟩

/-! Est.2.10 Est.2.11 Est.2.19 Est.2.20 Est.7.3 Est.7.4 | mordecai esther | Does Esther’s obedience to the order of silence mean that her people are never identified?
Mardochai orders silence at the beginning. In the petition she speaks for her people and herself together. Her obedience on the earlier occasion therefore cannot be extended to permanent concealment. -/
theorem silence (asks : Talmud.Person → Talmud.Person → Prop)
    (told : Talmud.Person → Nat → Prop)
    (earlier later : Nat)
    (advice : asks Catalog.mordecai Catalog.esther)
    (hidden : ¬ told Catalog.esther earlier)
    (plea : told Catalog.esther later) :
    asks Catalog.mordecai Catalog.esther ∧ earlier ≠ later ∧ ¬ (asks Catalog.mordecai Catalog.esther → ∀ t, ¬ told Catalog.esther t) := by
  exact ⟨advice,fun h => hidden (h.symm ▸ plea),fun rule => rule advice _ plea⟩

/-! Est.2.12 Est.2.13 Est.2.14 | shaashgaz ahasuerus | What has to happen after the year of preparation before a woman can return to the king?
Six months with oil of myrrh and six with perfumes make the twelve. After the first audience the second house is under Susagaz. Admission for the first visit does not itself count as a fresh summons by name. -/
theorem preparation (oil spices : Nat)
    (myrrh : oil = 6)
    (scent : spices = 6)
    (held calls returns : Talmud.Person → Nat → Prop)
    (rule : ∀ p, held Catalog.shaashgaz p → returns Catalog.ahasuerus p → calls Catalog.ahasuerus p) :
    oil + spices = 12 ∧ oil = spices ∧ ∀ p, held Catalog.shaashgaz p → ¬ calls Catalog.ahasuerus p → ¬ returns Catalog.ahasuerus p := by
  exact ⟨by omega,by omega,fun p h no back => no (rule p h back)⟩

/-! Est.3.1 Est.3.2 Est.3.3 Est.3.4 Est.3.5 Est.3.6 Est.3.8 Est.3.9 Est.3.10 Est.3.11 | ahasuerus haman hammedatha agag mordecai judah | How does the accusation against Mardochai grow into a plan against a people?
Assuerus promotes Aman, son of Amadathi of the race of Agag. On learning that Mardochai is Jewish, Aman extends his purpose from the one man who declined to bow to all the Jews. A second member of that people makes the enlargement strict. -/
theorem scope (promotes father race : Talmud.Person → Talmud.Person → Prop)
    (belongs attacks : Talmud.Person → Talmud.Person → Prop)
    (rank : promotes Catalog.ahasuerus Catalog.haman)
    (line : father Catalog.haman Catalog.hammedatha ∧ race Catalog.haman Catalog.agag)
    (first : belongs Catalog.mordecai Catalog.judah)
    (other : ∃ x, belongs x Catalog.judah ∧ x ≠ Catalog.mordecai)
    (plan : ∀ x, belongs x Catalog.judah → attacks Catalog.haman x) :
    promotes Catalog.ahasuerus Catalog.haman ∧ father Catalog.haman Catalog.hammedatha ∧ race Catalog.haman Catalog.agag ∧
    attacks Catalog.haman Catalog.mordecai ∧ ¬ (∀ x, attacks Catalog.haman x → x = Catalog.mordecai) := by
  obtain ⟨x,h,d⟩ := other
  exact ⟨rank,line.1,line.2,plan _ first,fun alone => d (alone _ (plan x h))⟩

/-! Est.3.7 Est.3.12 Est.3.13 Est.3.14 Est.3.15 Est.8.9 Est.8.12 | abib sivan adar ahasuerus haman judah mordecai india cush susa | Which interval ends in the twelfth month, and which begins with the second dispatch?
The lot in Nisan names Adar. The first dispatch is written under Aman and the second under Mardochai in Sivan. Both use the king’s authority and address a matter concerning the Jews. Compare month numbers within the same year without converting them to a count of days. -/
theorem interval (month : Catalog.Entry → Nat)
    (orders : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (bounds : Catalog.Entry → Catalog.Entry → Prop)
    (issued : Talmud.Person → Catalog.Entry → Prop)
    (n : month Catalog.abib = 1)
    (s : month Catalog.sivan = 3)
    (a : month Catalog.adar = 12)
    (first : orders Catalog.ahasuerus Catalog.haman Catalog.judah Catalog.abib)
    (second : orders Catalog.ahasuerus Catalog.mordecai Catalog.judah Catalog.sivan)
    (lands : bounds Catalog.india Catalog.cush)
    (city : issued Catalog.haman Catalog.susa) :
    bounds Catalog.india Catalog.cush ∧ issued Catalog.haman Catalog.susa ∧ orders Catalog.ahasuerus Catalog.haman Catalog.judah Catalog.abib ∧
    orders Catalog.ahasuerus Catalog.mordecai Catalog.judah Catalog.sivan ∧ month Catalog.adar - month Catalog.abib = 11 ∧
    month Catalog.adar - month Catalog.sivan = 9 ∧ month Catalog.sivan - month Catalog.abib = 2 := by
  exact ⟨lands,city,first,second,by omega,by omega,by omega⟩

/-! Est.4.1 Est.4.2 Est.4.3 Est.4.4 Est.4.5 Est.4.6 Est.4.7 Est.4.8 Est.4.9 Est.4.10 Est.4.12 | haman judah susa hathach esther mordecai | Who carries the message in each direction, and what is being reported?
Esther sends Athach to Mardochai. He returns to her with the explanation about Aman’s plan against the Jews and a copy of the edict posted in Susan. Reverse the two journeys to see why their endpoints alone cannot identify the messenger. -/
theorem news (plan : Talmud.Person → Talmud.Person → Prop)
    (posted : Catalog.Entry → Prop)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (threat : plan Catalog.haman Catalog.judah)
    (copy : posted Catalog.susa)
    (office : serves Catalog.hathach Catalog.esther) :
    let trips := [(Catalog.esther,Catalog.hathach,Catalog.mordecai),(Catalog.mordecai,Catalog.hathach,Catalog.esther)]
    plan Catalog.haman Catalog.judah ∧ posted Catalog.susa ∧ serves Catalog.hathach Catalog.esther ∧
    (trips.map (fun t => t.2.1)).eraseDups = [Catalog.hathach] ∧
    trips.map (fun t => (t.2.2,t.2.1,t.1)) = trips.reverse := by
  exact ⟨threat,copy,office,by decide,by decide⟩

/-! Est.4.11 Est.4.12 Est.4.13 Est.4.14 Est.4.15 Est.4.16 Est.4.17 | esther judah mordecai susa | Does the prospect of deliverance from elsewhere make silence safe for Esther?
Mardochai warns that if she keeps silence there can be relief for the Jews but danger for her own house. Esther instead asks him to gather the Jews in Susan. The warning yields a necessary condition for her safety without promising safety in return. -/
theorem alternative (silent safe helped : Talmud.Person → Prop)
    (asks : Talmud.Person → Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (warning : silent Catalog.esther → helped Catalog.judah ∧ ¬ safe Catalog.esther)
    (fast : asks Catalog.esther Catalog.mordecai Catalog.judah Catalog.susa) :
    asks Catalog.esther Catalog.mordecai Catalog.judah Catalog.susa ∧ (safe Catalog.esther → ¬ silent Catalog.esther) ∧
    (silent Catalog.esther → helped Catalog.judah) := by
  exact ⟨fast,fun lives quiet => (warning quiet).2 lives,fun quiet => (warning quiet).1⟩

/-! Est.5.1 Est.5.2 Est.5.3 Est.5.4 Est.5.5 Est.5.6 Est.5.7 Est.5.8 Est.7.1 Est.7.2 Est.7.3 | esther ahasuerus haman | Does repeating the invitation mean there was only one banquet?
Esther invites the king and Aman today and again for the following day. The two occasions have the same pair of guests even when their day numbers differ. The request for her life belongs to the second occasion. -/
theorem banquets (invites : Talmud.Person → Nat → List Talmud.Person)
    (day : Nat)
    (today : invites Catalog.esther day = [Catalog.ahasuerus,Catalog.haman])
    (tomorrow : invites Catalog.esther (day+1) = [Catalog.ahasuerus,Catalog.haman]) :
    invites Catalog.esther day = invites Catalog.esther (day+1) ∧
    ¬ ∀ a b, invites Catalog.esther a = invites Catalog.esther b → a = b := by
  have h := today.trans tomorrow.symm
  exact ⟨h,fun rule => Nat.ne_of_lt (Nat.lt_succ_self day) (rule _ _ h)⟩

/-! Est.5.9 Est.5.10 Est.5.11 Est.5.12 Est.5.13 Est.5.14 | esther haman zeresh mordecai judah | What defeats the inference that the invitation has satisfied Aman?
The Queen’s invitation is a distinction Aman mentions in the presence of Zares. The sight of Mardochai the Jew at the gate still makes his honours seem worthless. Even that particular sign of royal favour fails to guarantee satisfaction. -/
theorem discontent (invites sees tells belongs : Talmud.Person → Talmud.Person → Prop)
    (satisfied : Talmud.Person → Prop)
    (honour : invites Catalog.esther Catalog.haman)
    (wife : tells Catalog.haman Catalog.zeresh)
    (gate : sees Catalog.haman Catalog.mordecai)
    (people : belongs Catalog.mordecai Catalog.judah)
    (claim : sees Catalog.haman Catalog.mordecai → ¬ satisfied Catalog.haman) :
    tells Catalog.haman Catalog.zeresh ∧ belongs Catalog.mordecai Catalog.judah ∧ ¬ ∀ p, invites Catalog.esther p → satisfied p := by
  exact ⟨wife,people,fun rule => claim gate (rule _ honour)⟩

/-! Est.6.1 Est.6.2 Est.6.3 Est.6.4 Est.6.5 Est.6.6 Est.6.7 Est.6.8 Est.6.9 Est.6.10 Est.6.11 | mordecai ahasuerus bigthan teresh judah haman | Who is to give the honour, and who is to receive it?
The chronicles identify the report on Bagathan and Thares that protected Assuerus. Aman imagines himself as the intended recipient. The king orders him to perform the honour for Mardochai the Jew. The report ties the beneficiary to the earlier event. -/
theorem recipient (reports : Talmud.Person → Talmud.Person → List Talmud.Person → Prop)
    (belongs : Talmud.Person → Talmud.Person → Prop)
    (order : Talmud.Person → Talmud.Person × Talmud.Person)
    (record : reports Catalog.mordecai Catalog.ahasuerus [Catalog.bigthan,Catalog.teresh])
    (people : belongs Catalog.mordecai Catalog.judah)
    (command : order Catalog.ahasuerus = (Catalog.haman,Catalog.mordecai)) :
    let pair := order Catalog.ahasuerus
    pair.1 ≠ pair.2 ∧ pair ≠ (Catalog.haman,Catalog.haman) ∧ belongs pair.2 Catalog.judah ∧
    reports pair.2 Catalog.ahasuerus [Catalog.bigthan,Catalog.teresh] := by
  rw [command]
  exact ⟨by decide,by decide,people,record⟩

/-! Est.6.12 Est.6.13 Est.6.14 Est.7.5 Est.7.6 Est.7.7 Est.7.8 Est.7.9 Est.7.10 | zeresh haman mordecai judah esther harbona ahasuerus | Could carrying out the sentence restore the purpose for which the gibbet was made?
Zares warns Aman of falling before Mardochai. After Esther’s petition, Harbona identifies a gibbet made for Mardochai. The king’s sentence names Aman. Even if the instrument is unchanged, its intended and actual victims differ. -/
theorem warning (warns names refers : Talmud.Person → Talmud.Person → Prop)
    (prepared sentence : Talmud.Person → Talmud.Person)
    (belongs : Talmud.Person → Talmud.Person → Prop)
    (fall : warns Catalog.zeresh Catalog.haman)
    (line : belongs Catalog.mordecai Catalog.judah)
    (enemy : names Catalog.esther Catalog.haman)
    (points : refers Catalog.harbona Catalog.mordecai)
    (beam : prepared Catalog.haman = Catalog.mordecai)
    (order : sentence Catalog.ahasuerus = Catalog.haman) :
    warns Catalog.zeresh Catalog.haman ∧ names Catalog.esther Catalog.haman ∧ refers Catalog.harbona (prepared Catalog.haman) ∧
    belongs (prepared Catalog.haman) Catalog.judah ∧ prepared Catalog.haman ≠ sentence Catalog.ahasuerus := by
  rw [beam,order]
  exact ⟨fall,enemy,points,line,by decide⟩

/-! Est.8.1 Est.8.2 Est.8.3 Est.8.4 Est.8.5 Est.8.6 Est.8.7 Est.8.8 Est.8.9 Est.8.10 Est.8.13 Est.8.14 Est.8.15 Est.8.16 Est.8.17 | esther mordecai ahasuerus | Which two features give the letters royal authority in the stated custom?
The king names his own authority and his seal together. Test the conjunction independently of the writer who carries it out. -/
theorem authority (royal sealed : Bool) : (royal && sealed) = true ↔ royal = true ∧ sealed = true := by
  simp

/-! Est.8.11 Est.8.12 Est.9.1 Est.9.2 Est.9.3 Est.9.4 Est.9.5 Est.9.10 Est.9.15 Est.9.16 | ahasuerus judah mordecai susa | Is permission to take spoil enough to conclude that the defenders took it?
The second decree grants the Jews the right of defence and mentions the goods of their enemies. The refrain about the goods is repeated in Susan and the provinces. The king’s authority and Mardochai’s promotion do not turn permission into a report of use. -/
theorem spoils (permits : Talmud.Person → Talmud.Person → Prop)
    (promoted : Talmud.Person → Talmud.Person → Prop)
    (took : Talmud.Person → Catalog.Entry → Prop)
    (decree : permits Catalog.ahasuerus Catalog.judah)
    (office : promoted Catalog.ahasuerus Catalog.mordecai)
    (no : ¬ took Catalog.judah Catalog.susa) :
    promoted Catalog.ahasuerus Catalog.mordecai ∧ ¬ (∀ people, permits Catalog.ahasuerus people → took people Catalog.susa) := by
  exact ⟨office,fun h => no (h _ decree)⟩

/-! Est.9.6 Est.9.7 Est.9.8 Est.9.9 Est.9.10 | haman agag hammedatha judah susa parshandatha dalphon aspatha poratha adalia aridatha parmashta arisai aridai vaizatha | Do the three lines of names account for the ten sons of Aman?
The list divides into three, three and four entries. In the Douay text the heading at verse six calls Aman an Agagite and names the Jews. The Hebrew account identifies him as the son of Amadathi at verse ten. The local list contains none of those parent names. -/
theorem sons (race father : Talmud.Person → Talmud.Person → Prop)
    (ancestry : race Catalog.haman Catalog.agag ∧ father Catalog.haman Catalog.hammedatha)
    (enemy : Talmud.Person → Talmud.Person → Prop)
    (hostile : enemy Catalog.haman Catalog.judah)
    (countAt : Catalog.Entry → Nat)
    (town : countAt Catalog.susa = 500) :
    let rows := [[Catalog.parshandatha,Catalog.dalphon,Catalog.aspatha],[Catalog.poratha,Catalog.adalia,Catalog.aridatha],[Catalog.parmashta,Catalog.arisai,Catalog.aridai,Catalog.vaizatha]]
    rows.map List.length = [3,3,4] ∧ rows.flatten.length = 10 ∧ rows.flatten.Nodup ∧
    rows.flatten.filter [Catalog.haman,Catalog.hammedatha,Catalog.agag].contains = [] ∧ race Catalog.haman Catalog.agag ∧
    father Catalog.haman Catalog.hammedatha ∧ enemy Catalog.haman Catalog.judah ∧ countAt Catalog.susa = 500 := by
  exact ⟨by decide,by decide,by decide,by decide,ancestry.1,ancestry.2,hostile,town⟩

/-! Est.9.11 Est.9.12 Est.9.13 Est.9.14 Est.9.15 Est.9.16 Est.9.17 Est.9.18 Est.9.19 | esther susa adar haman judah | Which day of rest follows the additional day granted in Susan?
The first report distinguishes five hundred from the ten sons of Aman. Count the three hundred on the following day only once. Hanging the ten who were already dead adds no new victims. The extra day in the city moves its day of rest one day past the rest in the towns. -/
theorem rest (city : Catalog.Entry → Catalog.Entry → Nat → Nat)
    (sons : Talmud.Person → Nat)
    (observes : Talmud.Person → Catalog.Entry → Nat → Prop)
    (granted : Talmud.Person → Catalog.Entry → Nat → Prop)
    (request : granted Catalog.esther Catalog.susa 14)
    (first : city Catalog.susa Catalog.adar 13 = 500)
    (family : sons Catalog.haman = 10)
    (second : city Catalog.susa Catalog.adar 14 = 300)
    (rural urban : Nat)
    (a : rural = 14)
    (b : urban = 15)
    (kept : observes Catalog.judah Catalog.adar rural ∧ observes Catalog.judah Catalog.adar urban) :
    city Catalog.susa Catalog.adar 13 + sons Catalog.haman + city Catalog.susa Catalog.adar rural = 810 ∧
    granted Catalog.esther Catalog.susa rural ∧ observes Catalog.judah Catalog.adar (rural+1) ∧ urban = rural + 1 := by
  rw [a]
  exact ⟨by omega,request,by simpa [b] using kept.2,by omega⟩

/-! Est.1.1 Est.9.20 Est.9.21 Est.9.22 Est.9.23 Est.9.24 Est.9.25 Est.9.26 Est.9.27 Est.9.28 Est.9.29 Est.9.30 Est.9.31 Est.9.32 Est.10.1 Est.10.2 Est.10.3 | esther abihail haman hammedatha agag purim ahasuerus india cush mordecai judah media persia | Who joins the writer of the first letter, and how far does the second reach?
Mardochai sends the account. Esther daughter of Abihail joins him in confirming the feast. The writer recalls the lot cast by Aman son of Amadathi, of the race of Agag. The number of provinces agrees with the extent of the opening kingdom, while the closing record names the Medes and Persians. -/
theorem cycle (region : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat)
    (toPeople : List Talmud.Person → Talmud.Person → Nat)
    (records : Catalog.Entry → Talmud.Person → Prop)
    (child race : Talmud.Person → Talmud.Person → Prop)
    (cast : Talmud.Person → Catalog.Entry → Prop)
    (parent : child Catalog.esther Catalog.abihail)
    (line : child Catalog.haman Catalog.hammedatha ∧ race Catalog.haman Catalog.agag)
    (lot : cast Catalog.haman Catalog.purim)
    (span : region Catalog.ahasuerus Catalog.india Catalog.cush = 127)
    (letters : toPeople [Catalog.esther,Catalog.mordecai] Catalog.judah = 127)
    (chronicles : records Catalog.media Catalog.mordecai ∧ records Catalog.persia Catalog.mordecai) :
    let solo := [Catalog.mordecai]
    let joint := Catalog.esther :: solo
    joint.erase Catalog.esther = solo ∧ joint.length = 2 ∧ Catalog.haman ∉ joint ∧ child Catalog.esther Catalog.abihail ∧
    child Catalog.haman Catalog.hammedatha ∧ race Catalog.haman Catalog.agag ∧ cast Catalog.haman Catalog.purim ∧
    toPeople joint Catalog.judah = region Catalog.ahasuerus Catalog.india Catalog.cush ∧
    ∀ p ∈ [Catalog.media,Catalog.persia], records p Catalog.mordecai := by
  refine ⟨by decide,by decide,by decide,parent,line.1,line.2,lot,letters.trans span.symm,?_⟩
  simpa using chronicles

end Bible.EstherCourt
