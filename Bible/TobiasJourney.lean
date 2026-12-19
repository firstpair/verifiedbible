import Bible.Catalog

namespace Bible.TobiasJourney

-- The three nights Raphael prescribed (6:18–22).
def nights : List String := ["the devil driven away", "the society of the patriarchs", "the blessing of children"]

/-! Tob.1.1 Tob.1.2 Tob.1.3 Tob.1.4 Tob.1.5 Tob.1.6 Tob.1.7 Tob.1.8 | tobias-elder tribe-naphtali galilee shalmaneser israel jeroboam jerusalem tobias | Who breaks the pattern of worship in the tribe of Nephtali?
The elder Tobias comes from Galilee and is taken captive in Salmanasar’s time. As a boy he goes to Jerusalem and abstains from the worship of the calves made by Israel’s king Jeroboam. His membership makes him a counterexample to an unrestricted claim about his tribe. -/
theorem alone (tribe origin visits : Talmud.Person → Catalog.Entry)
    (captor king : Talmud.Person → Talmud.Person)
    (follows : Talmud.Person → Talmud.Person → Prop)
    (member : tribe Catalog.«tobias-elder» = Catalog.«tribe-naphtali»)
    (home : origin Catalog.«tobias-elder» = Catalog.galilee)
    (exile : captor Catalog.«tobias-elder» = Catalog.shalmaneser)
    (ruler : king Catalog.israel = Catalog.jeroboam)
    (temple : visits Catalog.«tobias-elder» = Catalog.jerusalem)
    (apart : ¬ follows Catalog.«tobias-elder» Catalog.jeroboam) :
    (∃ p, origin p = Catalog.galilee ∧ captor p = Catalog.shalmaneser ∧ visits p = Catalog.jerusalem) ∧
    ¬ ∀ p, tribe p = Catalog.«tribe-naphtali» → follows p (king Catalog.israel) := by
  rw [ruler]
  exact ⟨⟨_,home,exile,temple⟩,fun h => apart (h _ member)⟩

/-! Tob.1.9 Tob.1.10 Tob.1.11 Tob.1.12 Tob.1.13 Tob.1.14 Tob.1.15 | anna-tobias tobias-elder nineveh shalmaneser | Does membership of the family taken to Ninive imply eating the local food?
Anna’s husband comes to Ninive, refrains from the food and obtains permission from Salmanasar to travel. This is enough to disprove a rule that every arrival shared the diet. -/
theorem undefiled (husband : Talmud.Person → Talmud.Person)
    (comes : Talmud.Person → Catalog.Entry → Prop)
    (ate : Talmud.Person → Prop)
    (permits : Talmud.Person → Talmud.Person → Prop)
    (family : husband Catalog.«anna-tobias» = Catalog.«tobias-elder»)
    (arrives : comes Catalog.«tobias-elder» Catalog.nineveh)
    (refuses : ¬ ate Catalog.«tobias-elder»)
    (favour : permits Catalog.shalmaneser Catalog.«tobias-elder») :
    permits Catalog.shalmaneser (husband Catalog.«anna-tobias») ∧ ¬ (∀ p, comes p Catalog.nineveh → ate p) := by
  rw [family]
  exact ⟨favour,fun h => refuses (h _ arrives)⟩

/-! Tob.1.16 Tob.1.17 | tobias-elder gabelus-tob rages-media | What does the note of hand represent at Rages?
The elder Tobias advances ten talents to Gabelus. Before any repayment, the accounting identity leaves all ten due. A later balance of zero would require repayment in full under that identity. -/
theorem lent (loan : Talmud.Person → Talmud.Person → Catalog.Entry → Nat)
    (amount : loan Catalog.«tobias-elder» Catalog.«gabelus-tob» Catalog.«rages-media» = 10)
    (paid balance : Nat)
    (account : paid + balance = loan Catalog.«tobias-elder» Catalog.«gabelus-tob» Catalog.«rages-media») :
    (paid = 0 ↔ balance = 10) ∧ (balance = 0 ↔ paid = 10) := by
  omega

/-! Tob.1.18 Tob.1.19 Tob.1.20 Tob.1.21 Tob.1.22 Tob.1.23 Tob.1.24 Tob.1.25 | shalmaneser sennacherib judea israel tobias-elder tobias | Which reign contains the flight from Judea and the period in hiding?
Sennacherib succeeds Salmanasar and attacks Israel. The elder Tobias hides after the burials. The king dies forty-five days later, so six full weeks have passed before Tobias returns. -/
theorem fortyFive (successor : Talmud.Person → Talmud.Person)
    (flees : Talmud.Person → Catalog.Entry → Prop)
    (hostile : Talmud.Person → Talmud.Person → Prop)
    (died hidden returned : Talmud.Person → Nat)
    (succession : successor Catalog.shalmaneser = Catalog.sennacherib)
    (retreat : flees Catalog.sennacherib Catalog.judea)
    (victims : hostile Catalog.sennacherib Catalog.israel)
    (interval : died Catalog.sennacherib = hidden Catalog.«tobias-elder» + 45)
    (home : died Catalog.sennacherib ≤ returned Catalog.«tobias-elder») :
    flees (successor Catalog.shalmaneser) Catalog.judea ∧ hostile (successor Catalog.shalmaneser) Catalog.israel ∧
    hidden Catalog.«tobias-elder» + 6 * 7 < returned Catalog.«tobias-elder» := by
  rw [succession]
  exact ⟨retreat,victims,by omega⟩

/-! Tob.2.1 Tob.2.2 Tob.2.3 Tob.2.4 Tob.2.5 Tob.2.6 Tob.2.7 Tob.2.8 Tob.2.9 | tobias-elder amos israel tobias | Does the earlier sentence prevent the next burial?
Tobias recalls the prophecy of Amos when a member of Israel is found dead on the feast. His decision to bury despite the earlier danger shows that a threat did not invariably deter him. -/
theorem fearedGod (remembers buriesFor : Talmud.Person → Talmud.Person → Prop)
    (threatened : Talmud.Person → Prop)
    (prophecy : remembers Catalog.«tobias-elder» Catalog.amos)
    (danger : threatened Catalog.«tobias-elder»)
    (night : buriesFor Catalog.«tobias-elder» Catalog.israel) :
    ¬ ∀ p, remembers p Catalog.amos → threatened p → ¬ buriesFor p Catalog.israel := by
  exact fun law => law _ prophecy danger night

/-! Tob.2.10 Tob.2.11 Tob.2.12 Tob.2.13 Tob.2.14 | tobias-elder job | Whose conduct can be used as an example of patience?
The narrator pairs Tobias under blindness with Job in trial. Distinct catalog identities give two examples of patience under affliction. -/
theorem patience (tried patient : Talmud.Person → Prop)
    (blindness : tried Catalog.«tobias-elder» ∧ patient Catalog.«tobias-elder»)
    (precedent : tried Catalog.job ∧ patient Catalog.job) :
    ∃ p q, p ≠ q ∧ (tried p ∧ patient p) ∧ (tried q ∧ patient q) := by
  exact ⟨Catalog.«tobias-elder»,Catalog.job,by decide,blindness,precedent⟩

/-! Tob.2.15 Tob.2.16 Tob.2.17 Tob.2.18 Tob.2.19 Tob.2.20 Tob.2.21 Tob.2.22 Tob.2.23 | job tobias-elder anna-tobias tobias | Does the warning about the kid amount to an accusation of theft?
Like Job, Tobias meets reproach. When Anna brings the kid he requires restitution if it was stolen. The conditional leaves open a case in which it was honestly acquired. -/
theorem hope (mocked : Talmud.Person → Prop)
    (brings : Talmud.Person → Prop)
    (parallel : mocked Catalog.job ∧ mocked Catalog.«tobias-elder»)
    (gift : brings Catalog.«anna-tobias») :
    mocked Catalog.«tobias-elder» ∧ brings Catalog.«anna-tobias» ∧ ¬ (∀ stolen restore : Prop, (stolen → restore) → stolen) := by
  exact ⟨parallel.2,gift,fun h => h False False id⟩

/-! Tob.3.1 Tob.3.2 Tob.3.3 Tob.3.4 Tob.3.5 Tob.3.6 Tob.3.24 Tob.3.25 Tob.12.14 | tobias-elder raphael tobias | How does the answer to Tobias’s prayer differ from the death he requests?
He asks for death in distress. The messenger sent in response comes to heal him. Thus a prayer can be heard even when its requested outcome is absent at the time of that response. -/
theorem better (asksDeath heard living : Talmud.Person → Prop)
    (sentToHeal : Talmud.Person → Talmud.Person → Prop)
    (supplication : asksDeath Catalog.«tobias-elder»)
    (answer : heard Catalog.«tobias-elder»)
    (mission : sentToHeal Catalog.raphael Catalog.«tobias-elder»)
    (patient : ∀ p, sentToHeal Catalog.raphael p → living p) :
    ¬ ∀ p, heard p → asksDeath p → ¬ living p := by
  exact fun rule => rule _ answer supplication (patient _ mission)

/-! Tob.3.7 Tob.3.8 Tob.3.9 Tob.3.10 | sara-raguel raguel-tob rages-media asmodeus-tob | How does the narrative assignment of responsibility differ from the maid’s accusation?
At Rages the maid accuses Sara, daughter of Raguel, of seven deaths. The narrator ascribes them to Asmodeus. Even if both cite the same count, this leaves the proposed agents distinct. -/
theorem seven (father : Talmud.Person → Talmud.Person)
    (home : Talmud.Person → Catalog.Entry)
    (accused : Talmud.Person → Nat)
    (ascribed : Catalog.Entry → Nat)
    (family : father Catalog.«sara-raguel» = Catalog.«raguel-tob»)
    (city : home Catalog.«sara-raguel» = Catalog.«rages-media»)
    (charge : accused Catalog.«sara-raguel» = 7)
    (account : ascribed Catalog.«asmodeus-tob» = 7) :
    ∃ p, father p = Catalog.«raguel-tob» ∧ home p = Catalog.«rages-media» ∧ accused p = ascribed Catalog.«asmodeus-tob» ∧ p.slug ≠ Catalog.«asmodeus-tob».slug := by
  exact ⟨_,family,city,charge.trans account.symm,by decide⟩

/-! Tob.3.11 Tob.3.12 Tob.3.13 Tob.3.14 Tob.3.15 Tob.3.16 Tob.3.17 Tob.3.18 Tob.3.19 Tob.3.20 Tob.3.21 Tob.3.22 Tob.3.23 | sara-raguel israel | What order does Sara’s prayer give to storm and calm, tears and joy?
In the prayer to the God of Israel each pair has a direction. If storm and tears coincide, both of the consolations named in the prayer come later. -/
theorem calm (praysToGodOf : Talmud.Person → Talmud.Person → Prop)
    (address : praysToGodOf Catalog.«sara-raguel» Catalog.israel)
    (storm calm tears joy : Nat)
    (first : storm < calm)
    (second : tears < joy) :
    praysToGodOf Catalog.«sara-raguel» Catalog.israel ∧ (storm = tears → tears < calm ∧ storm < joy) := by
  exact ⟨address,by omega⟩

/-! Tob.3.1 Tob.3.7 Tob.3.24 Tob.3.25 | tobias-elder sara-raguel raphael | How many separate petitions does one mission answer?
The elder Tobias and Sara pray at the same time. Raphael is sent in response to both. The common time and messenger do not identify the petitioners with one another. -/
theorem both (time : Talmud.Person → Nat)
    (sent : Talmud.Person → Talmud.Person → Prop)
    (heard : time Catalog.«tobias-elder» = time Catalog.«sara-raguel»)
    (first : sent Catalog.raphael Catalog.«tobias-elder»)
    (second : sent Catalog.raphael Catalog.«sara-raguel») :
    ∃ p q, p ≠ q ∧ time p = time q ∧ sent Catalog.raphael p ∧ sent Catalog.raphael q := by
  exact ⟨Catalog.«tobias-elder»,Catalog.«sara-raguel»,by decide,heard,first,second⟩

/-! Tob.4.1 Tob.4.2 Tob.4.3 Tob.4.4 Tob.4.5 Tob.4.6 | tobias-elder tobias-younger anna-tobias tobias | Who receives the charge to bury both parents?
The two men have the same name. The younger takes the charge to bury his father and later his mother beside him. Fulfilling both instructions requires a common burial place. -/
theorem charge (son : Talmud.Person → Talmud.Person)
    (buries : Talmud.Person → Talmud.Person → Catalog.Entry)
    (family : son Catalog.«tobias-elder» = Catalog.«tobias-younger»)
    (together : buries (son Catalog.«tobias-elder») Catalog.«anna-tobias» = buries (son Catalog.«tobias-elder») Catalog.«tobias-elder») :
    Catalog.«tobias-younger» ≠ Catalog.«tobias-elder» ∧ buries Catalog.«tobias-younger» Catalog.«anna-tobias» = buries Catalog.«tobias-younger» Catalog.«tobias-elder» := by
  rw [family] at together
  exact ⟨by decide,together⟩

/-! Tob.4.7 Tob.4.8 Tob.4.9 Tob.4.10 Tob.4.11 Tob.4.12 |  | Does the lesser ability to give excuse giving nothing?
The advice varies the amount with means. If the donor has a little and follows the rule to give a positive amount within those means, the only possible gift from a single unit is that unit. -/
theorem alms (means gift : Nat)
    (within : gift ≤ means)
    (willing : 0 < means → 0 < gift) :
    (means = 1 → gift = 1) ∧ (gift = 0 ↔ means = 0) := by
  omega

/-! Tob.4.13 Tob.4.14 Tob.4.15 Tob.4.16 Tob.4.17 Tob.4.18 Tob.4.19 Tob.4.20 |  | How does the rule of reciprocity apply to withholding wages?
Apply the prohibition on doing what one would hate to receive to the case of delayed pay. A person averse to delay cannot consistently impose it on a worker. -/
theorem golden (Action : Type)
    (hates does : Action → Prop)
    (delay : Action)
    (rule : ∀ a, hates a → ¬ does a)
    (prompt : hates delay) :
    ¬ does delay ∧ ¬ ∃ a, does a ∧ hates a := by
  exact ⟨rule delay prompt,fun ⟨a,d,h⟩ => rule a h d⟩

/-! Tob.4.21 Tob.4.22 Tob.4.23 | gabelus-tob rages-media | What exchange is to close the loan at Rages?
The note is to return to Gabelus upon collection. Given the ten-talent balance and the instruction, retaining the note is inconsistent with receipt in full. -/
theorem goodThings (amount : Talmud.Person → Catalog.Entry → Nat)
    (noteReturned : Talmud.Person → Prop)
    (paid unpaid : Nat)
    (debt : amount Catalog.«gabelus-tob» Catalog.«rages-media» = 10)
    (account : paid + unpaid = amount Catalog.«gabelus-tob» Catalog.«rages-media»)
    (exchange : unpaid = 0 → noteReturned Catalog.«gabelus-tob») :
    ¬ noteReturned Catalog.«gabelus-tob» → paid < 10 := by
  intro h
  have openDebt : unpaid ≠ 0 := fun eq => h (exchange eq)
  omega

/-! Tob.5.1 Tob.5.2 Tob.5.3 Tob.5.4 Tob.5.5 Tob.5.6 Tob.5.7 Tob.5.8 Tob.5.9 | raphael tobias-younger israel gabelus-tob rages-media tobias | Why does the stranger’s earlier lodging matter for the journey?
The stranger identifies himself with Israel and tells Tobias that he lodged with Gabelus at Rages. These claims identify a guide who reports having already stayed at the borrower’s home. -/
theorem guide (home : Talmud.Person → Catalog.Entry)
    (answers : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (stayed : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (origin : answers Catalog.raphael Catalog.«tobias-younger» Catalog.israel)
    (residence : home Catalog.«gabelus-tob» = Catalog.«rages-media»)
    (visit : stayed Catalog.raphael Catalog.«gabelus-tob» Catalog.«rages-media») :
    ∃ p, answers p Catalog.«tobias-younger» Catalog.israel ∧ stayed p Catalog.«gabelus-tob» (home Catalog.«gabelus-tob») := by
  rw [residence]
  exact ⟨_,origin,visit⟩

/-! Tob.5.10 Tob.5.11 Tob.5.12 Tob.5.13 Tob.5.14 Tob.5.15 Tob.5.16 Tob.5.17 Tob.5.18 Tob.5.19 Tob.5.20 Tob.5.21 | raphael gabelus-tob rages-media tobias-younger tobias-elder tobias | Who promises to conduct the son in both directions?
The narrator names Raphael. The guide presents himself as Azarias to the father and undertakes both the outward journey to Gabelus and the safe return. -/
theorem azarias (name : Talmud.Person → String)
    (home : Talmud.Person → Catalog.Entry)
    (outward : Talmud.Person → Talmud.Person → Catalog.Entry → Prop)
    (back : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (reply : name Catalog.raphael = "Azarias")
    (city : home Catalog.«gabelus-tob» = Catalog.«rages-media»)
    (go : outward Catalog.raphael Catalog.«tobias-younger» Catalog.«rages-media»)
    (returning : back Catalog.raphael Catalog.«tobias-younger» Catalog.«tobias-elder») :
    ∃ guide, name guide = "Azarias" ∧ outward guide Catalog.«tobias-younger» (home Catalog.«gabelus-tob») ∧ back guide Catalog.«tobias-younger» Catalog.«tobias-elder» := by
  rw [city]
  exact ⟨_,reply,go,returning⟩

/-! Tob.5.22 Tob.5.23 Tob.5.24 Tob.5.25 Tob.5.26 Tob.5.27 Tob.5.28 Tob.11.5 Tob.11.6 Tob.11.18 | tobias-elder tobias-younger anna-tobias tobias | What would answer Anna’s objection even if the loan were never recovered?
Anna values seeing her son above receiving the money. His father assures her that she will see him return. The account places her sight of her son before the arrival of the money. -/
theorem riches (assures : Talmud.Person → Talmud.Person → Prop)
    (sees : Talmud.Person → Talmud.Person → Nat)
    (home : Talmud.Person → Nat)
    (payment : Nat)
    (promise : assures Catalog.«tobias-elder» Catalog.«tobias-younger»)
    (hill : sees Catalog.«anna-tobias» Catalog.«tobias-younger» ≤ home Catalog.«tobias-younger»)
    (lag : payment = home Catalog.«tobias-younger» + 7) :
    ∃ p, assures Catalog.«tobias-elder» p ∧ sees Catalog.«anna-tobias» p + 7 ≤ payment := by
  exact ⟨_,promise,by omega⟩

/-! Tob.6.1 Tob.6.2 Tob.6.3 Tob.6.4 Tob.6.5 Tob.6.6 Tob.6.7 Tob.6.8 Tob.6.9 | tobias-younger tigris rages-media media raphael tobias | Which parts of the Tigris fish are set aside and which is named for the eyes?
At the Tigris, Raphael tells the younger Tobias to keep the heart, gall and liver. The journey continues toward Rages in Media. The narrative singles out the middle item for the father’s eyes. -/
theorem kept (stops : Talmud.Person → List Catalog.Entry)
    (region : Catalog.Entry → Catalog.Entry)
    (keep : Talmud.Person → Talmud.Person → List String)
    (eyes : String)
    (river : stops Catalog.«tobias-younger» = [Catalog.tigris,Catalog.«rages-media»])
    (land : region Catalog.«rages-media» = Catalog.media)
    (order : keep Catalog.raphael Catalog.«tobias-younger» = ["heart","gall","liver"])
    (use : eyes = "gall") :
    (stops Catalog.«tobias-younger»).map region = [region Catalog.tigris,Catalog.media] ∧
    (keep Catalog.raphael Catalog.«tobias-younger»)[1]? = some eyes ∧ eyes ≠ "liver" ∧ (keep Catalog.raphael Catalog.«tobias-younger»).Nodup := by
  rw [river,order,use]
  simp only [List.map_cons,List.map_nil,land]
  decide

/-! Tob.1.9 Tob.6.10 Tob.6.11 Tob.6.12 Tob.6.13 Tob.6.14 Tob.6.15 | raguel-tob sara-raguel tobias-elder tobias-younger tobias | Why does the description of Raguel’s children single out Sara?
Raphael says that Raguel has a single daughter and no son. Tobias also describes himself as the only child of his parents. Each household has exactly one child in the account, and the children are distinct. -/
theorem kinsman (children : Talmud.Person → List Talmud.Person)
    (host : children Catalog.«raguel-tob» = [Catalog.«sara-raguel»])
    (visitor : children Catalog.«tobias-elder» = [Catalog.«tobias-younger»]) :
    (children Catalog.«raguel-tob»).length = (children Catalog.«tobias-elder»).length ∧
    (∀ p ∈ children Catalog.«raguel-tob», p = Catalog.«sara-raguel») ∧ Catalog.«tobias-younger» ∉ children Catalog.«raguel-tob» := by
  rw [host,visitor]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide

/-! Tob.6.16 Tob.6.17 Tob.6.18 Tob.6.19 Tob.6.20 Tob.6.21 Tob.6.22 | raphael abraham | What lies between the first night’s fire and the blessing of children?
Raphael orders three nights of prayer. The patriarchs occupy the second position. The blessing connected with Abraham’s seed closes the sequence. -/
theorem threeNights (instruction : Talmud.Person → List String)
    (promise : Talmud.Person → String)
    (sequence : instruction Catalog.raphael = nights)
    (children : promise Catalog.abraham = "the blessing of children") :
    (instruction Catalog.raphael).length = 3 ∧ (instruction Catalog.raphael)[1]? = some "the society of the patriarchs" ∧
    (instruction Catalog.raphael).getLast? = some (promise Catalog.abraham) := by
  rw [sequence,children]
  decide

end Bible.TobiasJourney
