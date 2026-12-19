import Bible.Catalog

namespace Bible.ActsGate

/-! Act.3.1 Act.3.2 Act.3.3 Act.3.4 Act.3.5 | peter john-g2491h man-beautiful-gate beautiful-gate | What does the request for alms tell us about the man’s expectation?
At the ninth hour Peter and John meet the man carried daily to the Beautiful gate. He asks both for alms and attends when they ask him to look. The account of what he expected precedes any mention of walking. It identifies the two people asked and the habitual place without naming the man. -/
theorem expectation (go : Talmud.Person → Nat)
    (placed : Talmud.Person → Catalog.Entry)
    (asks : Talmud.Person → Talmud.Person → Prop)
    (hour : go Catalog.peter = 9 ∧ go Catalog.«john-g2491h» = 9)
    (gate : placed Catalog.«man-beautiful-gate» = Catalog.«beautiful-gate»)
    (request : asks Catalog.«man-beautiful-gate» Catalog.peter ∧ asks Catalog.«man-beautiful-gate» Catalog.«john-g2491h») :
    go Catalog.peter = go Catalog.«john-g2491h» ∧ ∃ m, placed m = Catalog.«beautiful-gate» ∧ asks m Catalog.peter ∧ asks m Catalog.«john-g2491h» := by
  exact ⟨hour.1.trans hour.2.symm,_,gate,request⟩

/-! Act.3.5 Act.3.6 Act.3.7 Act.3.8 | peter jesus nazareth man-beautiful-gate | Does the lack of silver and gold preclude giving what the man receives?
Peter denies possession of money. He speaks in the name of Jesus of Nazareth and takes the man’s right hand. The man stands and walks. Assistance by someone without money supplies a counterexample to a test that would restrict help to those who have money. -/
theorem gift (money walks : Talmud.Person → Prop)
    (invokes assists : Talmud.Person → Talmud.Person → Prop)
    (town : Talmud.Person → Catalog.Entry)
    (statement : ¬ money Catalog.peter)
    (name : invokes Catalog.peter Catalog.jesus ∧ town Catalog.jesus = Catalog.nazareth)
    (act : assists Catalog.peter Catalog.«man-beautiful-gate» ∧ walks Catalog.«man-beautiful-gate») :
    invokes Catalog.peter Catalog.jesus ∧ town Catalog.jesus = Catalog.nazareth ∧ ¬ ∀ p q, assists p q ∧ walks q → money p := by
  exact ⟨name.1,name.2,fun h => statement (h _ _ act)⟩

/-! Act.3.8 Act.3.9 Act.3.10 Act.3.11 Act.3.12 | man-beautiful-gate beautiful-gate solomon-s-portico peter john-g2491h israel | How does the person at the gate become the link to Solomon’s porch?
The crowd recognizes the walking man as the one who sat at the Beautiful gate. He holds Peter and John when the people gather at Solomon’s porch. Peter answers the men of Israel. The identity is continuous while the locations have two different keys. -/
theorem porch (sat stands : Talmud.Person → Catalog.Entry)
    (holds speaksTo : Talmud.Person → Talmud.Person → Prop)
    (history : sat Catalog.«man-beautiful-gate» = Catalog.«beautiful-gate»)
    (now : stands Catalog.«man-beautiful-gate» = Catalog.«solomon-s-portico»)
    (pair : holds Catalog.«man-beautiful-gate» Catalog.peter ∧ holds Catalog.«man-beautiful-gate» Catalog.«john-g2491h»)
    (reply : speaksTo Catalog.peter Catalog.israel) :
    speaksTo Catalog.peter Catalog.israel ∧ ∃ p, holds p Catalog.peter ∧ holds p Catalog.«john-g2491h» ∧ sat p ≠ stands p := by
  exact ⟨reply,_,pair.1,pair.2,by rw [history,now]; decide⟩

/-! Act.3.12 Act.3.13 Act.3.14 Act.3.15 Act.3.16 Exo.3.6 | peter abraham isaac israel pilate jesus man-beautiful-gate | Which Jacob is invoked when Peter redirects the attention of the crowd?
Peter denies that his own power or holiness made the man walk. He uses the ancestral formula of Abraham, Isaac and Jacob, then names Jesus and recalls Pilate’s judgment in favour of release. The Jacob in this formula bears the patriarch’s key Israel. The man made strong is the one in public view. -/
theorem fathers (names : Talmud.Person → List Talmud.Person)
    (release : Talmud.Person → Talmud.Person → Prop)
    (strengthened : Talmud.Person → Prop)
    (formula : names Catalog.peter = [Catalog.abraham,Catalog.isaac,Catalog.israel])
    (judgment : release Catalog.pilate Catalog.jesus)
    (sight : strengthened Catalog.«man-beautiful-gate») :
    (names Catalog.peter).getLast? = some Catalog.israel ∧ (names Catalog.peter).Nodup ∧ release Catalog.pilate Catalog.jesus ∧ strengthened Catalog.«man-beautiful-gate» := by
  rw [formula]
  exact ⟨rfl,by decide,judgment,sight⟩

/-! Act.3.17 Act.3.18 Act.3.19 Act.3.20 Act.3.21 | jesus | Does acknowledgment of ignorance remove the appeal to turn?
Peter extends the acknowledgment of ignorance to the rulers and speaks of fulfillment through Christ’s suffering. He still calls for repentance and turning, then speaks of the reception of Jesus in heaven until restoration. On this account the claim of ignorance does not by itself exempt the listeners from the appeal. -/
theorem ignorance (suffers received : Talmud.Person → Prop)
    (ignorant calledToTurn : Prop)
    (account : suffers Catalog.jesus ∧ received Catalog.jesus)
    (address : ignorant ∧ calledToTurn) :
    suffers Catalog.jesus ∧ received Catalog.jesus ∧ ¬ (ignorant → ¬ calledToTurn) := by
  grind

/-! Act.3.22 Act.3.23 Act.3.24 Deu.18.15 Deu.18.19 | moses samuel | How does the command to listen enter the warning about exclusion?
The speech cites Moses concerning a prophet raised among the brethren and a duty to listen. It adds a warning to every person refusing to hear and names Samuel at the head of the later witnesses. Under the warning, one who escapes the stated exclusion cannot have refused to listen in that sense. -/
theorem prophet (cited : Talmud.Person → Prop)
    (hears excluded : Nat → Prop)
    (witnesses : cited Catalog.moses ∧ cited Catalog.samuel)
    (warning : ∀ p, ¬ hears p → excluded p) :
    cited Catalog.moses ∧ cited Catalog.samuel ∧ ∀ p, ¬ excluded p → hears p := by
  grind

/-! Act.3.25 Act.3.26 Gen.22.18 | abraham | Does addressing one audience first restrict the blessing to one family?
The saying to Abraham extends to all kindreds. The closing application gives priority to the immediate audience and explains the blessing in terms of turning. If another family exists, the universal formulation reaches it too. Priority of address alone does not imply exclusivity. -/
theorem first (promiseTo : Talmud.Person → Prop)
    (family blessed : Nat → Prop)
    (first : Nat)
    (word : promiseTo Catalog.abraham ∧ ∀ f, family f → blessed f)
    (other : ∃ f, family f ∧ f ≠ first) :
    promiseTo Catalog.abraham ∧ ¬ ∀ f, blessed f → f = first := by
  grind

end Bible.ActsGate
