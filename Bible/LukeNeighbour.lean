import Bible.Catalog

namespace Bible.LukeNeighbour

/-! Luk.10.1 Luk.10.2 Luk.10.3 Luk.10.4 Luk.10.17 |  | How many pairs go ahead in the account that numbers the returning party at seventy-two?
The English reading gives seventy-two both at appointment and on return. They go in twos, with few provisions, to places on the intended route. This yields thirty-six pairs under a complete partition. The number of places cannot be read off from the number of pairs without a rule assigning places. -/
theorem labourers (appointed pairs returned : Nat)
    (commission : appointed = 72 ∧ appointed = 2 * pairs)
    (home : returned = 72) : pairs = 36 ∧ 2 * pairs = returned := by
  omega

/-! Luk.10.5 Luk.10.6 Luk.10.7 Luk.10.8 Luk.10.9 Luk.10.10 Luk.10.11 |  | Which message survives rejection by a household or town?
Peace can rest on a receptive household or return to the speakers. They are to remain with their hosts and take what is offered. In a rejecting town they shake off dust. In either city response the proclamation still concerns the nearness of the kingdom. -/
theorem peace (receive announce dust : Prop)
    (welcome : receive → announce)
    (refusal : ¬ receive → dust ∧ announce) : announce ∧ (¬ dust → receive) := by
  grind

/-! Luk.10.10 Luk.10.11 Luk.10.12 Luk.10.13 Luk.10.14 Luk.10.15 | sodom tyre sidon chorazin bethsaida capernaum | What comparisons of towns can be combined without ranking every town against every other?
Sodom is contrasted with the city refusing the messengers. Tyre and Sidon are compared with Corozain and Bethsaida under the counterfactual of equivalent works. Capharnaum receives a warning about its own fall. The two comparisons give distinct pairs of endpoints, with no need for a total ordering of all six towns. -/
theorem towns (burden : Catalog.Entry → Nat)
    (refusing : Catalog.Entry)
    (fall : Catalog.Entry → Prop)
    (rejection : burden Catalog.sodom < burden refusing)
    (cities : ∀ a ∈ [Catalog.tyre,Catalog.sidon], ∀ b ∈ [Catalog.chorazin,Catalog.bethsaida], burden a < burden b)
    (warning : fall Catalog.capernaum) :
    burden Catalog.sodom < burden refusing ∧ max (burden Catalog.tyre) (burden Catalog.sidon) < min (burden Catalog.chorazin) (burden Catalog.bethsaida) ∧ fall Catalog.capernaum := by
  have h := cities Catalog.tyre (by simp)
  have k := cities Catalog.sidon (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h k
  exact ⟨rejection,by grind,warning⟩

/-! Luk.10.16 Luk.10.17 Luk.10.18 Luk.10.19 Luk.10.20 | satan | Which distinction survives the disciples’ report that spirits obey them?
The messengers represent their sender. They return delighted with authority exercised in his name. The answer mentions the fall of Satan and the power given to them, then redirects joy to names written in heaven. The existence of a power and the chosen ground for rejoicing are separate claims. -/
theorem joy (falls : Catalog.Entry → Prop)
    (authority enrolled joyInPower joyInNames : Prop)
    (vision : falls Catalog.satan)
    (report : authority)
    (answer : ¬ joyInPower ∧ (enrolled → joyInNames)) :
    falls Catalog.satan ∧ ¬ (authority → joyInPower) ∧ (enrolled → joyInNames) := by
  grind

/-! Luk.10.21 Luk.10.22 Luk.10.23 Luk.10.24 | jesus | Is longing to see what the disciples see sufficient for seeing it?
Jesus rejoices in what is revealed to little ones and describes the Son’s role in revealing the Father. He then turns to the disciples. The prophets and kings who desired to see and did not see provide a counterexample to taking desire alone as a sufficient condition. -/
theorem disclosure (tells : Talmud.Person → Prop)
    (longs sees : Nat → Prop)
    (address : tells Catalog.jesus)
    (earlier : ∃ i, longs i ∧ ¬ sees i) : tells Catalog.jesus ∧ ¬ ∀ i, longs i → sees i := by
  grind

/-! Luk.10.25 Luk.10.26 Luk.10.27 Luk.10.28 Luk.10.29 Deu.6.5 Lev.19.18 | lawyer-neighbour jesus | What condition does Jesus give after judging the lawyer’s double answer correct?
The lawyer joins love of God to love of neighbour in answering the question about the law. Jesus affirms the reading and directs the questioner to do it. The promise attaches to doing both. Correct recitation can be represented separately from performance. -/
theorem lawyer (asks approves : Talmud.Person → Talmud.Person → Prop)
    (loveGod loveNeighbour life : Talmud.Person → Prop)
    (trial : asks Catalog.«lawyer-neighbour» Catalog.jesus)
    (reply : approves Catalog.jesus Catalog.«lawyer-neighbour»)
    (promise : ∀ p, loveGod p ∧ loveNeighbour p → life p) :
    ∃ p, asks p Catalog.jesus ∧ approves Catalog.jesus p ∧ (¬ life p → ¬ loveGod p ∨ ¬ loveNeighbour p) := by
  exact ⟨_,trial,reply,by grind⟩

def passers : List Talmud.Person := [Catalog.«priest-jericho»,Catalog.«levite-jericho»,Catalog.«good-samaritan»]

/-! Luk.10.29 Luk.10.30 Luk.10.31 Luk.10.32 Luk.10.33 Luk.10.34 | jesus lawyer-neighbour traveller-jericho jerusalem jericho good-samaritan samaria priest-jericho levite-jericho levi | Which three passers belong to the lawyer’s comparison, and who is the fourth person on the road?
Jesus gives the victim’s route from Jerusalem to Jericho. A priest and a Levite see him and pass by. The Samaritan approaches and tends the wounds. The victim is distinct from all three candidates. The directory distinguishes the anonymous Levite from Levi in the ancestral lists. -/
theorem road (answers : Talmud.Person → Talmud.Person → Prop)
    (route : Talmud.Person → Catalog.Entry × Catalog.Entry)
    (associatedRegion : Talmud.Person → Catalog.Entry)
    (story : answers Catalog.jesus Catalog.«lawyer-neighbour»)
    (robbed : route Catalog.«traveller-jericho» = (Catalog.jerusalem,Catalog.jericho))
    (fromSamaria : associatedRegion Catalog.«good-samaritan» = Catalog.samaria) :
    answers Catalog.jesus Catalog.«lawyer-neighbour» ∧ passers = [Catalog.«priest-jericho»,Catalog.«levite-jericho»,Catalog.«good-samaritan»] ∧ (Catalog.«traveller-jericho» :: passers).Nodup ∧ Catalog.«levite-jericho» ≠ Catalog.levi ∧ route Catalog.«traveller-jericho» = (Catalog.jerusalem,Catalog.jericho) ∧ associatedRegion Catalog.«good-samaritan» = Catalog.samaria := by
  exact ⟨story,rfl,by decide,by decide,robbed,fromSamaria⟩

/-! Luk.10.33 Luk.10.34 Luk.10.35 | good-samaritan traveller-jericho innkeeper-jericho | What amount has the innkeeper already received when further repayment is promised?
The Samaritan binds the traveller’s wounds with oil and wine, gives him a mount and cares for him at the inn. On departure he gives the host two pence and undertakes to pay any excess on returning. For any charge at least two pence the later payment is exactly the difference. -/
theorem inn (cares : Talmud.Person → Talmud.Person → Prop)
    (paid : Talmud.Person → Talmud.Person → Nat)
    (help : cares Catalog.«good-samaritan» Catalog.«traveller-jericho»)
    (deposit : paid Catalog.«good-samaritan» Catalog.«innkeeper-jericho» = 2)
    (charge extra : Nat)
    (cost : 2 ≤ charge)
    (promise : extra = charge - paid Catalog.«good-samaritan» Catalog.«innkeeper-jericho») :
    cares Catalog.«good-samaritan» Catalog.«traveller-jericho» ∧ 2 + extra = charge ∧ (extra = 0 ↔ charge = 2) := by
  exact ⟨help,by omega,by omega⟩

/-! Luk.10.29 Luk.10.30 Luk.10.31 Luk.10.32 Luk.10.33 Luk.10.34 Luk.10.35 Luk.10.36 Luk.10.37 | priest-jericho traveller-jericho levite-jericho good-samaritan jesus lawyer-neighbour | How does the last question change the direction of the lawyer’s original question?
The lawyer asks who qualifies as his neighbour. Jesus asks which of the three became neighbour to the victim. The lawyer points to the one showing mercy. Within the three named roles, passing by twice and giving aid once determine a unique answer. The final instruction asks him to imitate it. -/
theorem mercy (mercy : Talmud.Person → Talmud.Person → Prop)
    (imitate : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (priest : ¬ mercy Catalog.«priest-jericho» Catalog.«traveller-jericho»)
    (levite : ¬ mercy Catalog.«levite-jericho» Catalog.«traveller-jericho»)
    (help : mercy Catalog.«good-samaritan» Catalog.«traveller-jericho»)
    (instruction : imitate Catalog.jesus Catalog.«lawyer-neighbour» Catalog.«good-samaritan») :
    imitate Catalog.jesus Catalog.«lawyer-neighbour» Catalog.«good-samaritan» ∧ ∀ p ∈ passers, mercy p Catalog.«traveller-jericho» ↔ p = Catalog.«good-samaritan» := by
  refine ⟨instruction,?_⟩
  simp only [passers,List.mem_cons,List.not_mem_nil]
  grind

/-! Luk.10.38 Luk.10.39 Luk.10.40 Luk.10.41 Luk.10.42 | martha jesus mary-g3137j | Whom does Martha receive and whom does she want as a helper?
Martha welcomes Jesus. Her sister Mary listens at his feet. Martha wants Mary directed to help with the serving, but the reply protects Mary’s choice. The person asked for help is the very person whose listening the reply preserves. -/
theorem sisters (hosts asksHelp hears : Talmud.Person → Talmud.Person → Prop)
    (keeps : Talmud.Person → Prop)
    (welcome : hosts Catalog.martha Catalog.jesus)
    (appeal : asksHelp Catalog.martha Catalog.«mary-g3137j»)
    (seat : hears Catalog.«mary-g3137j» Catalog.jesus)
    (reply : keeps Catalog.«mary-g3137j») :
    ∃ host listener, hosts host Catalog.jesus ∧ asksHelp host listener ∧ hears listener Catalog.jesus ∧ keeps listener ∧ host ≠ listener := by
  exact ⟨_,_,welcome,appeal,seat,reply,by decide⟩

end Bible.LukeNeighbour
