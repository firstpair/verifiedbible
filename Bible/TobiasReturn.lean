import Bible.Catalog

namespace Bible.TobiasReturn

-- The elder Tobias’ ages: blind at fifty-six, healed at sixty, then forty-two years (14:1–3).
def blindAt : Nat := 56
def healedAt : Nat := 60
def livedAfter : Nat := 42

/-! Tob.7.1 Tob.7.2 Tob.7.3 Tob.7.4 Tob.7.5 Tob.7.6 Tob.7.7 Tob.7.8 | raguel-tob anna-raguel sara-raguel tobias-younger tribe-naphtali nineveh tobias-elder tobias | How does Raphael resolve the resemblance between the two men called Tobias?
Raguel mentions the resemblance to Anna. The visitor from the captivity at Ninive is the son of the elder Tobias. This Anna is the mother of Sara. -/
theorem like (father mother : Talmud.Person → Talmud.Person)
    (tribe home : Talmud.Person → Catalog.Entry)
    (reports : Talmud.Person → Talmud.Person → Prop)
    (remark : reports Catalog.«raguel-tob» Catalog.«anna-raguel»)
    (parent : mother Catalog.«sara-raguel» = Catalog.«anna-raguel»)
    (origin : tribe Catalog.«tobias-younger» = Catalog.«tribe-naphtali»)
    (exile : home Catalog.«tobias-younger» = Catalog.nineveh)
    (answer : father Catalog.«tobias-younger» = Catalog.«tobias-elder») :
    reports Catalog.«raguel-tob» (mother Catalog.«sara-raguel») ∧
    ∃ p, tribe p = Catalog.«tribe-naphtali» ∧ home p = Catalog.nineveh ∧ father p = Catalog.«tobias-elder» ∧ p ≠ father p := by
  rw [parent]
  refine ⟨remark,_,origin,exile,answer,?_⟩
  rw [answer]
  decide

/-! Tob.7.9 Tob.7.10 Tob.7.11 Tob.7.12 Tob.7.13 Tob.7.14 Tob.7.15 | tobias-younger raguel-tob sara-raguel moses abraham isaac israel tobias | What must precede the young man’s participation in Raguel’s feast?
He requires a promise concerning Sara. Raguel appeals to the law of Moses and invokes the God of Abraham, Isaac and Jacob as he joins the pair. -/
theorem due (promises : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (eats : Talmud.Person → Prop)
    (appeal : Talmud.Person → Talmud.Person)
    (blessing : Talmud.Person → List Talmud.Person)
    (terms : eats Catalog.«tobias-younger» → promises Catalog.«raguel-tob» Catalog.«sara-raguel» Catalog.«tobias-younger»)
    (law : appeal Catalog.«raguel-tob» = Catalog.moses)
    (names : blessing Catalog.«raguel-tob» = [Catalog.abraham,Catalog.isaac,Catalog.israel]) :
    (¬ promises Catalog.«raguel-tob» Catalog.«sara-raguel» Catalog.«tobias-younger» → ¬ eats Catalog.«tobias-younger») ∧
    appeal Catalog.«raguel-tob» ∉ blessing Catalog.«raguel-tob» ∧ (blessing Catalog.«raguel-tob»).length = 3 := by
  rw [law,names]
  exact ⟨fun no h => no (terms h),by decide,rfl⟩

/-! Tob.7.16 Tob.7.17 Tob.7.18 Tob.7.19 Tob.7.20 | raguel-tob anna-raguel sara-raguel | Does the marriage writing come before Sara enters the chamber?
The written agreement precedes the celebration, then Raguel calls Anna and she takes her daughter to the chamber. The order rules out identifying the signing with the entry. -/
theorem writing (writing feast : Nat)
    (calls leads : Talmud.Person → Talmud.Person → Nat)
    (document : writing < feast)
    (later : feast < calls Catalog.«raguel-tob» Catalog.«anna-raguel»)
    (entry : calls Catalog.«raguel-tob» Catalog.«anna-raguel» < leads Catalog.«anna-raguel» Catalog.«sara-raguel») :
    writing + 3 ≤ leads Catalog.«anna-raguel» Catalog.«sara-raguel» := by
  omega

/-! Tob.6.9 Tob.6.19 Tob.8.1 Tob.8.2 Tob.8.3 | tobias-younger raphael egypt tobias | Which part is placed on the coals in the chamber?
Tobias uses part of the liver. Raphael’s binding of the enemy in upper Egypt follows. This use is distinct from the gall kept for his father’s eyes. -/
theorem bound (burned : Talmud.Person → String)
    (boundAt : Talmud.Person → Catalog.Entry)
    (fire bind : Nat)
    (portion : burned Catalog.«tobias-younger» = "liver")
    (place : boundAt Catalog.raphael = Catalog.egypt)
    (order : fire < bind) :
    burned Catalog.«tobias-younger» ≠ "gall" ∧ ∃ p, boundAt p = Catalog.egypt ∧ bind ≠ fire := by
  rw [portion]
  exact ⟨by decide, _, place, by omega⟩

/-! Tob.8.4 Tob.8.5 Tob.8.6 Tob.8.7 Tob.8.8 Tob.8.9 Tob.8.10 | adam eve tobias-younger sara-raguel tobias | Which two couples occur in the prayer, and when is the waiting period complete?
Tobias recalls Adam and Eve and calls Sara to prayer on three successive days. Counting today as the first, the first day after all three lies three days from the start. -/
theorem posterity (pair : Talmud.Person → Talmud.Person)
    (creation : pair Catalog.adam = Catalog.eve)
    (marriage : pair Catalog.«tobias-younger» = Catalog.«sara-raguel»)
    (first last next : Nat)
    (nights : last = first + 2)
    (after : next = last + 1) :
    pair Catalog.adam ≠ pair Catalog.«tobias-younger» ∧ next = first + 3 := by
  rw [creation,marriage]
  exact ⟨by decide,by omega⟩

/-! Tob.8.11 Tob.8.12 Tob.8.13 Tob.8.14 Tob.8.15 Tob.8.16 Tob.8.17 Tob.8.18 Tob.8.19 Tob.8.20 | raguel-tob anna-raguel israel | Does the prepared grave establish a death?
Raguel has a grave dug. The maid sent by Anna finds the couple safe. The parents bless the God of Israel and Raguel orders the pit filled before daybreak. -/
theorem filled (dug filled : Talmud.Person → Prop)
    (report : Talmud.Person → Prop)
    (blesses : Talmud.Person → Talmud.Person → Prop)
    (dead : Prop)
    (fear : dug Catalog.«raguel-tob»)
    (news : report Catalog.«anna-raguel»)
    (safe : report Catalog.«anna-raguel» → ¬ dead)
    (thanks : blesses Catalog.«raguel-tob» Catalog.israel)
    (order : ¬ dead → filled Catalog.«raguel-tob») :
    ¬ (dug Catalog.«raguel-tob» → dead) ∧ filled Catalog.«raguel-tob» ∧ blesses Catalog.«raguel-tob» Catalog.israel := by
  exact ⟨fun h => safe news (h fear),order (safe news),thanks⟩

/-! Tob.8.21 Tob.8.22 Tob.8.23 Tob.8.24 | raguel-tob tobias-younger tobias | How do the immediate gift and written remainder fit together?
Raguel gives half at once and assigns the remaining half to Tobias after the parents’ deaths. In units that allow an equal split the two grants exhaust the estate. The fortnight is the requested stay. -/
theorem half (estate now later : Talmud.Person → Nat)
    (split : estate Catalog.«raguel-tob» = 2 * now Catalog.«tobias-younger»)
    (writing : later Catalog.«tobias-younger» = estate Catalog.«raguel-tob» - now Catalog.«tobias-younger») :
    now Catalog.«tobias-younger» = later Catalog.«tobias-younger» ∧ now Catalog.«tobias-younger» + later Catalog.«tobias-younger» = estate Catalog.«raguel-tob» := by
  omega

/-! Tob.9.1 Tob.9.2 Tob.9.3 Tob.9.4 Tob.9.5 | tobias-younger raguel-tob raphael gabelus-tob rages-media tobias | How can Tobias honour the requested stay without postponing collection?
Raguel has asked Tobias to stay. Sending Raphael to Gabelus at Rages separates the wedding guest who must remain from the traveller entrusted with collection. -/
theorem counting (remains : Talmud.Person → Talmud.Person → Prop)
    (delegates : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (home : Talmud.Person → Catalog.Entry)
    (stay : remains Catalog.«tobias-younger» Catalog.«raguel-tob»)
    (mission : delegates Catalog.«tobias-younger» Catalog.raphael Catalog.«gabelus-tob»)
    (city : home Catalog.«gabelus-tob» = Catalog.«rages-media») :
    ∃ guest guide debtor, guest ≠ guide ∧ remains guest Catalog.«raguel-tob» ∧ delegates guest guide debtor ∧ home debtor = Catalog.«rages-media» := by
  exact ⟨Catalog.«tobias-younger»,Catalog.raphael,_,by decide,stay,mission,city⟩

/-! Tob.9.6 Tob.9.7 Tob.9.8 Tob.9.9 Tob.9.10 Tob.9.11 Tob.9.12 | raphael gabelus-tob rages-media raguel-tob tobias-younger israel tobias-elder tobias | Who comes back from Rages and blesses the lender’s family?
Raphael brings Gabelus to Raguel’s house after the exchange. Gabelus invokes the God of Israel for the younger Tobias, explicitly referring to the father of the same name. -/
theorem errand (escorts : Talmud.Person → Talmud.Person → Catalog.Entry → Talmud.Person → Prop)
    (blesses : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (father : Talmud.Person → Talmud.Person)
    (arrival : escorts Catalog.raphael Catalog.«gabelus-tob» Catalog.«rages-media» Catalog.«raguel-tob»)
    (prayer : blesses Catalog.«gabelus-tob» Catalog.«tobias-younger» Catalog.israel)
    (line : father Catalog.«tobias-younger» = Catalog.«tobias-elder») :
    ∃ visitor son, escorts Catalog.raphael visitor Catalog.«rages-media» Catalog.«raguel-tob» ∧ blesses visitor son Catalog.israel ∧ father son = Catalog.«tobias-elder» := by
  exact ⟨_,_,arrival,prayer,line⟩

/-! Tob.9.8 Tob.10.1 Tob.10.2 Tob.10.3 Tob.10.4 Tob.10.5 Tob.10.6 Tob.10.7 | tobias-elder tobias-younger anna-tobias gabelus-tob tobias | Does the missed return date establish that Gabelus has died?
The father voices that possibility as he and Anna wait. Gabelus is in fact present at the wedding. This gives a case of delay despite the survival of the debtor at the gathering. -/
theorem waiting (waits : Talmud.Person → Talmud.Person → Prop)
    (delayed attends alive : Talmud.Person → Prop)
    (father : waits Catalog.«tobias-elder» Catalog.«tobias-younger»)
    (mother : waits Catalog.«anna-tobias» Catalog.«tobias-younger»)
    (wedding : delayed Catalog.«tobias-younger»)
    (guest : attends Catalog.«gabelus-tob»)
    (presence : ∀ p, attends p → alive p) :
    waits Catalog.«tobias-elder» Catalog.«tobias-younger» ∧ waits Catalog.«anna-tobias» Catalog.«tobias-younger» ∧
    ¬ (delayed Catalog.«tobias-younger» → ¬ alive Catalog.«gabelus-tob») := by
  exact ⟨father,mother,fun h => h wedding (presence _ guest)⟩

/-! Tob.10.8 Tob.10.9 Tob.10.10 Tob.10.11 Tob.10.12 Tob.10.13 | sara-raguel raguel-tob tobias-younger tobias-elder tobias | Which family relationship gives Sara her new obligation?
Raguel releases the couple when his son-in-law declines to stay. The charge to honour her husband’s parents includes the elder Tobias through the father of the younger. -/
theorem charge (husband father : Talmud.Person → Talmud.Person)
    (honours : Talmud.Person → Talmud.Person → Prop)
    (daughter : father Catalog.«sara-raguel» = Catalog.«raguel-tob»)
    (marriage : husband Catalog.«sara-raguel» = Catalog.«tobias-younger»)
    (line : father Catalog.«tobias-younger» = Catalog.«tobias-elder»)
    (rule : honours Catalog.«sara-raguel» (father (husband Catalog.«sara-raguel»))) :
    honours Catalog.«sara-raguel» Catalog.«tobias-elder» ∧ father Catalog.«sara-raguel» ≠ father (husband Catalog.«sara-raguel») := by
  rw [marriage,line] at rule
  rw [daughter,marriage,line]
  exact ⟨rule,by decide⟩

/-! Tob.11.1 Tob.11.2 Tob.11.3 Tob.11.4 Tob.11.5 Tob.11.6 Tob.11.7 Tob.11.8 | nineveh raphael tobias-younger anna-tobias sara-raguel tobias | Which travellers go ahead on the road to Ninive?
On day eleven Raphael and Tobias go ahead with the gall. Anna recognises her son from a distance. Sara and the household follow separately. -/
theorem midway (front : Catalog.Entry → List Talmud.Person)
    (pair : front Catalog.nineveh = [Catalog.raphael,Catalog.«tobias-younger»])
    (recognises : Talmud.Person → Talmud.Person → Prop)
    (sight : recognises Catalog.«anna-tobias» Catalog.«tobias-younger») :
    Catalog.«sara-raguel» ∉ front Catalog.nineveh ∧ ∃ p ∈ front Catalog.nineveh, recognises Catalog.«anna-tobias» p ∧ p ≠ Catalog.raphael := by
  rw [pair]
  exact ⟨by decide,Catalog.«tobias-younger»,by decide,sight,by decide⟩

/-! Tob.11.9 Tob.11.10 Tob.11.11 Tob.11.12 Tob.11.13 Tob.11.14 Tob.11.15 Tob.11.16 | tobias-younger tobias-elder tobias | Which Tobias applies the gall, and who recovers his sight?
The son applies the gall to his father’s eyes. The account places the appearance and removal of the film after that action and before the father sees again. -/
theorem healed (applies : Talmud.Person → Talmud.Person → Nat)
    (film : Nat)
    (sight : Talmud.Person → Nat)
    (wait : applies Catalog.«tobias-younger» Catalog.«tobias-elder» < film)
    (recovery : film < sight Catalog.«tobias-elder») :
    applies Catalog.«tobias-younger» Catalog.«tobias-elder» < sight Catalog.«tobias-elder» ∧ Catalog.«tobias-younger» ≠ Catalog.«tobias-elder» := by
  exact ⟨Nat.lt_trans wait recovery,by decide⟩

/-! Tob.11.17 Tob.11.18 Tob.11.19 Tob.11.20 Tob.11.21 | tobias-elder israel sara-raguel gabelus-tob achior-tob nabath-tob tobias | Which two seven-day intervals surround the family reunion?
The elder Tobias blesses the God of Israel. Sara’s party arrives seven days later with the money collected from Gabelus. Achior and Nabath join the celebration, which lasts a further week. The two durations add to a fortnight without dating the start of the feast. -/
theorem sevenDays (blesses : Talmud.Person → Talmud.Person → Prop)
    (arrival : Talmud.Person → Nat)
    (thanks feast : Nat)
    (funds : Talmud.Person → Talmud.Person → Prop)
    (guests : List Talmud.Person)
    (praise : blesses Catalog.«tobias-elder» Catalog.israel)
    (lag : arrival Catalog.«sara-raguel» = thanks + 7)
    (money : funds Catalog.«sara-raguel» Catalog.«gabelus-tob»)
    (kinsmen : guests = [Catalog.«achior-tob»,Catalog.«nabath-tob»])
    (week : feast = 7) :
    blesses Catalog.«tobias-elder» Catalog.israel ∧ funds Catalog.«sara-raguel» Catalog.«gabelus-tob» ∧ guests.Nodup ∧ (arrival Catalog.«sara-raguel» - thanks) + feast = 14 := by
  rw [kinsmen]
  exact ⟨praise,money,by decide,by omega⟩

/-! Tob.12.1 Tob.12.2 Tob.12.3 Tob.12.4 Tob.12.5 | tobias-younger gabelus-tob tobias-elder tobias | Does the proposed wage cover half of the loan repayment alone?
The son suggests and both offer half of all that was brought. With any positive contribution besides the money of Gabelus, twice the proposed wage exceeds the repayment alone. -/
theorem wage (money offer : Talmud.Person → Nat)
    (other : Nat)
    (proposal : 2 * offer Catalog.«tobias-younger» = money Catalog.«gabelus-tob» + other)
    (agreement : offer Catalog.«tobias-elder» = offer Catalog.«tobias-younger») :
    money Catalog.«gabelus-tob» < 2 * offer Catalog.«tobias-elder» ↔ 0 < other := by
  omega

/-! Tob.12.6 Tob.12.7 Tob.12.8 Tob.12.9 Tob.12.10 Tob.12.11 |  | Can one rule of silence cover both subjects in Raphael’s counsel?
The king’s secret is to be kept while God’s works are to be made known. Treating those two subjects identically is incompatible with the stated advice. -/
theorem better (Matter : Type)
    (secret works : Matter)
    (publish : Matter → Prop)
    (hide : ¬ publish secret)
    (declare : publish works) :
    secret ≠ works ∧ ¬ ∀ x, ¬ publish x := by
  exact ⟨fun h => hide (h.symm ▸ declare),fun h => h _ declare⟩

/-! Tob.12.12 Tob.12.13 Tob.12.14 Tob.12.15 | raphael tobias-elder sara-raguel | What joins the prayer at the interrupted meal to Sara’s deliverance?
Raphael identifies himself as the same messenger who presented the father’s prayer and was sent both to heal him and to deliver Sara. He is one of seven. -/
theorem raphael (offers heals delivers : Talmud.Person → Talmud.Person → Prop)
    (company : List Talmud.Person)
    (prayer : offers Catalog.raphael Catalog.«tobias-elder»)
    (father : heals Catalog.raphael Catalog.«tobias-elder»)
    (daughter : delivers Catalog.raphael Catalog.«sara-raguel»)
    (number : company.length = 7)
    (member : Catalog.raphael ∈ company) :
    ∃ p ∈ company, offers p Catalog.«tobias-elder» ∧ heals p Catalog.«tobias-elder» ∧ delivers p Catalog.«sara-raguel» ∧ company.length > 1 := by
  exact ⟨_,member,prayer,father,daughter,by omega⟩

/-! Tob.12.16 Tob.12.17 Tob.12.18 Tob.12.19 Tob.12.20 Tob.12.21 Tob.12.22 |  | Can the public report coincide with the angel’s disappearance?
The account places three hours of prostration after Raphael disappears. The telling follows their rising, so at least three hours separate disappearance and report. -/
theorem threeHours (gone prone rise report : Nat)
    (after : gone ≤ prone)
    (duration : rise = prone + 3)
    (publish : rise ≤ report) :
    gone + 3 ≤ report ∧ report ≠ gone := by
  omega

/-! Tob.13.1 Tob.13.2 Tob.13.3 Tob.13.4 Tob.13.5 Tob.13.6 Tob.13.7 Tob.13.8 Tob.13.9 Tob.13.10 | tobias-elder israel tobias | What purpose does Tobias assign to the dispersion?
The elder Tobias addresses Israel. The canticle presents dispersion among nations unfamiliar with God as an occasion to declare his works to them. -/
theorem scattered (addresses : Talmud.Person → Talmud.Person → Prop)
    (scattered called : Talmud.Person → Catalog.Entry → Prop)
    (invitation : addresses Catalog.«tobias-elder» Catalog.israel)
    (purpose : ∀ p n, addresses Catalog.«tobias-elder» p → scattered p n → called p n) :
    ∀ n, ¬ called Catalog.israel n → ¬ scattered Catalog.israel n := by
  exact fun n no abroad => no (purpose _ _ invitation abroad)

/-! Tob.13.11 Tob.13.12 Tob.13.13 Tob.13.14 Tob.13.15 Tob.13.16 Tob.13.17 Tob.13.18 | jerusalem | How does the hymn describe the visitors to Jerusalem?
Visitors from afar bring gifts and worship there. Given such visitors, the promised gathering cannot be restricted to those already nearby. -/
theorem nations (Nation : Type)
    (far : Nation → Prop)
    (comes brings :  Nation → Catalog.Entry → Prop)
    (pilgrims : ∃ p, far p ∧ comes p Catalog.jerusalem)
    (gifts : ∀ p, far p → comes p Catalog.jerusalem → brings p Catalog.jerusalem) :
    ∃ p, far p ∧ brings p Catalog.jerusalem := by
  obtain ⟨p,h,c⟩ := pilgrims
  exact ⟨p,h,gifts p h c⟩

/-! Tob.13.19 Tob.13.20 Tob.13.21 Tob.13.22 Tob.13.23 | jerusalem | Where are the two named stones placed in the vision?
The gates of Jerusalem receive sapphire and emerald. The streets are described separately as paved with white, clean stones. The descriptions occupy distinct entries. -/
theorem gates (gates streets : Catalog.Entry → List String)
    (gate : gates Catalog.jerusalem = ["sapphire","emerald"])
    (paving : streets Catalog.jerusalem = ["white and clean stones"]) :
    (gates Catalog.jerusalem).Nodup ∧ (gates Catalog.jerusalem).length = 2 ∧ ∀ s ∈ gates Catalog.jerusalem, s ∉ streets Catalog.jerusalem := by
  rw [gate,paving]
  simp

/-! Tob.14.1 Tob.14.2 Tob.14.3 Tob.14.4 | tobias-elder nineveh tobias | Do the two accounts of the elder Tobias’s lifetime agree?
He is fifty-six at the loss of sight, sixty at its recovery and lives forty-two more years. These periods account for the 102 years reported at his burial in Ninive. -/
theorem age (age : Talmud.Person → Nat)
    (buried : Talmud.Person → Catalog.Entry)
    (years : age Catalog.«tobias-elder» = 102)
    (city : buried Catalog.«tobias-elder» = Catalog.nineveh) :
    healedAt - blindAt = 4 ∧ age Catalog.«tobias-elder» = blindAt + 4 + livedAfter ∧
    ∃ p, buried p = Catalog.nineveh ∧ age p = healedAt + livedAfter := by
  exact ⟨rfl,years,_,city,years⟩

/-! Tob.14.2 Tob.14.5 Tob.14.6 Tob.14.7 Tob.14.8 Tob.14.9 Tob.14.10 Tob.14.11 Tob.14.12 Tob.14.13 | tobias-elder anna-tobias tobias-younger nineveh israel jerusalem tobias | Does the family leave Ninive before or after the mother’s burial under the father’s instructions?
The father distinguishes a general return of Israel and settlement in Jerusalem from a particular instruction to his son. His own burial comes first, followed by the mother’s and then departure from Ninive. -/
theorem leave (burial : Talmud.Person → Nat)
    (leaves : Talmud.Person → Catalog.Entry → Nat)
    (returns : Talmud.Person → Prop)
    (settled : Catalog.Entry → Prop)
    (earlier : burial Catalog.«tobias-elder» < burial Catalog.«anna-tobias»)
    (charge : burial Catalog.«anna-tobias» < leaves Catalog.«tobias-younger» Catalog.nineveh)
    (hope : returns Catalog.israel)
    (future : settled Catalog.jerusalem) :
    returns Catalog.israel ∧ settled Catalog.jerusalem ∧ burial Catalog.«tobias-elder» < leaves Catalog.«tobias-younger» Catalog.nineveh := by
  exact ⟨hope,future,Nat.lt_trans earlier charge⟩

/-! Tob.14.1 Tob.14.2 Tob.14.3 Tob.14.14 Tob.14.15 Tob.14.16 Tob.14.17 | raguel-tob tobias-younger nineveh tobias-elder tobias | Who inherits Raguel’s estate, and how do the two lifetimes compare?
The younger Tobias leaves Ninive and returns to his wife’s parents. He inherits Raguel’s estate and lives ninety-nine years, three fewer than his father’s 102. -/
theorem younger (heir : Talmud.Person → Talmud.Person)
    (leaves : Talmud.Person → Catalog.Entry → Prop)
    (age : Talmud.Person → Nat)
    (inherit : heir Catalog.«raguel-tob» = Catalog.«tobias-younger»)
    (departure : leaves Catalog.«tobias-younger» Catalog.nineveh)
    (life : age Catalog.«tobias-younger» = 99)
    (father : age Catalog.«tobias-elder» = healedAt + livedAfter) :
    leaves (heir Catalog.«raguel-tob») Catalog.nineveh ∧ age (heir Catalog.«raguel-tob») + 3 = age Catalog.«tobias-elder» := by
  rw [inherit,life,father]
  exact ⟨departure,rfl⟩

end Bible.TobiasReturn
