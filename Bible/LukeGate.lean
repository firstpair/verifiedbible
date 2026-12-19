import Bible.Catalog

namespace Bible.LukeGate

/-! Luk.13.1 Luk.13.2 Luk.13.3 Luk.13.4 Luk.13.5 | pilate galilee shelah-h7975a jerusalem | Which inference about comparative guilt is rejected twice?
The first report concerns Pilate and the Galileans. The second concerns eighteen who died in the fall of the tower at Siloe. Each reply rejects treating that event as a sign of worse guilt than that of the comparison population. Both replies direct the warning about penance to the hearers. -/
theorem tower (violence : Talmud.Person → Catalog.Entry → Prop)
    (killed : Catalog.Entry → Nat)
    (worse : Catalog.Entry → Prop)
    (first : violence Catalog.pilate Catalog.galilee)
    (second : killed Catalog.«shelah-h7975a» = 18)
    (reply : ¬ worse Catalog.galilee ∧ ¬ worse Catalog.jerusalem) :
    ¬ (violence Catalog.pilate Catalog.galilee → worse Catalog.galilee) ∧ ¬ (killed Catalog.«shelah-h7975a» = 18 → worse Catalog.jerusalem) := by
  grind

/-! Luk.13.6 Luk.13.7 Luk.13.8 Luk.13.9 |  | How long an extension does the keeper seek for the fig tree?
The owner reports three years of fruitless visits. The keeper asks for one more year to dig and fertilize before the proposed cutting. Granting the request would bring the trial through a fourth year. The parable leaves the actual harvest open. -/
theorem fruit (past extra : Nat)
    (history : past = 3)
    (request : extra = 1) :
    past + extra = 4 ∧ ∃ cut : Bool → Bool, cut true = false ∧ cut false = true := by
  exact ⟨by omega,Bool.not,rfl,rfl⟩

/-! Luk.13.4 Luk.13.10 Luk.13.11 Luk.13.12 Luk.13.13 Luk.13.16 | shelah-h7975a daughter-of-abraham jesus | Does eighteen measure the same thing at Siloe and in the synagogue?
The tower episode numbers the dead. The account of the woman whom Jesus calls forward measures the duration of an infirmity. The two readings agree numerically. Converting only the duration into months yields 216 months. The figure eighteen gives no count of patients in the synagogue. -/
theorem eighteen (victims : Catalog.Entry → Nat)
    (boundYears : Talmud.Person → Nat)
    (heals : Talmud.Person → Talmud.Person → Prop)
    (fall : victims Catalog.«shelah-h7975a» = 18)
    (bond : boundYears Catalog.«daughter-of-abraham» = 18)
    (release : heals Catalog.jesus Catalog.«daughter-of-abraham») :
    heals Catalog.jesus Catalog.«daughter-of-abraham» ∧ victims Catalog.«shelah-h7975a» = boundYears Catalog.«daughter-of-abraham» ∧ boundYears Catalog.«daughter-of-abraham» * 12 = 216 := by
  exact ⟨release,by omega,by omega⟩

/-! Luk.13.10 Luk.13.11 Luk.13.12 Luk.13.13 Luk.13.14 Luk.13.15 Luk.13.16 Luk.13.17 | jesus daughter-of-abraham abraham satan | Which ordinary Sabbath act supports the reply to the ruler of the synagogue?
The ruler objects to healing when there are six other days. Jesus points to loosing an animal and leading it to water. The comparison argues from that permitted release to the case of a daughter of Abraham bound by Satan. The stronger premise about the human case is explicit in the proof. -/
theorem watering (heals daughter : Talmud.Person → Talmud.Person → Prop)
    (binds : Catalog.Entry → Talmud.Person → Prop)
    (permitted : Talmud.Person → Prop)
    (water : Prop)
    (day : heals Catalog.jesus Catalog.«daughter-of-abraham»)
    (kin : daughter Catalog.«daughter-of-abraham» Catalog.abraham)
    (bond : binds Catalog.satan Catalog.«daughter-of-abraham»)
    (custom : water)
    (comparison : ∀ p, daughter p Catalog.abraham → binds Catalog.satan p → water → permitted p) :
    ∃ p, heals Catalog.jesus p ∧ permitted p := by
  exact ⟨_,day,comparison _ kin bond custom⟩

/-! Luk.13.18 Luk.13.19 Luk.13.20 Luk.13.21 |  | Which image gives the extent of the change as a specified quantity?
Mustard grows from a seed to a tree that shelters birds. The second image names three measures of meal and carries the process through the whole mixture. Taken as three indexed measures, any one left unchanged would disprove completion. -/
theorem leaven (changed : Fin 3 → Prop)
    (whole : ∀ i, changed i) : changed 0 ∧ changed 1 ∧ changed 2 := by
  exact ⟨whole _,whole _,whole _⟩

/-! Luk.13.22 Luk.13.23 Luk.13.24 Luk.13.25 Luk.13.26 Luk.13.27 | jerusalem | Does having eaten with the master entitle someone to admission after the door is shut?
On the way to Jerusalem a question about numbers receives an instruction to strive to enter. Eating together and hearing teaching in the street are later pleaded outside a closed door. The rejected plea provides an instance of familiarity without admission. -/
theorem gate (toward : Catalog.Entry → Prop)
    (ate heard admitted : Nat → Prop)
    (road : toward Catalog.jerusalem)
    (plea : ∃ i, ate i ∧ heard i ∧ ¬ admitted i) :
    toward Catalog.jerusalem ∧ ¬ ∀ i, ate i ∧ heard i → admitted i := by
  grind

/-! Luk.13.28 Luk.13.29 Luk.13.30 | abraham isaac israel | What is the difference between seeing the patriarchs at table and sitting with them?
Abraham, Isaac and Jacob are named. Guests arrive from four directions, while some who see the patriarchs remain outside. The contrast of first and last permits reversal. The three named patriarchs do not exhaust the company at table if even one arriving guest is distinct from them. -/
theorem places (inside : Talmud.Person → Prop)
    (guest : Talmud.Person)
    (fathers : inside Catalog.abraham ∧ inside Catalog.isaac ∧ inside Catalog.israel)
    (arrival : inside guest ∧ guest ∉ [Catalog.abraham,Catalog.isaac,Catalog.israel]) :
    (guest :: [Catalog.abraham,Catalog.isaac,Catalog.israel]).Nodup ∧ (∀ p ∈ [guest,Catalog.abraham,Catalog.isaac,Catalog.israel], inside p) := by
  exact ⟨List.nodup_cons.mpr ⟨arrival.2,by decide⟩,by simp [arrival.1,fathers.1,fathers.2.1,fathers.2.2]⟩

/-! Luk.13.31 Luk.13.32 Luk.13.33 Luk.13.34 Luk.13.35 | pharisee herod jerusalem | Does the warning about Herod cancel the journey?
Pharisees report Herod’s intent. The response speaks of work today and tomorrow and a third day, insisting on the journey associated with Jerusalem. The lament then separates the wish to gather the city’s children from their willingness to be gathered. -/
theorem jerusalem (warn : Catalog.Entry → Talmud.Person → Prop)
    (boundFor wants willing : Catalog.Entry → Prop)
    (message : warn Catalog.pharisee Catalog.herod)
    (route : boundFor Catalog.jerusalem)
    (lament : wants Catalog.jerusalem ∧ ¬ willing Catalog.jerusalem) :
    ¬ (warn Catalog.pharisee Catalog.herod → ¬ boundFor Catalog.jerusalem) ∧ ¬ (∀ c, wants c → willing c) := by
  grind

/-! Luk.14.1 Luk.14.2 Luk.14.3 Luk.14.4 Luk.14.5 Luk.14.6 Luk.13.15 | jesus pharisee man-dropsy | How does the second Sabbath comparison change the example of animal care?
At the Pharisee’s house Jesus asks about healing, cures the man with dropsy and sends him away. Here the animal has fallen into a pit. The earlier appeal concerns leading it to water. A practice allowing immediate rescue on the Sabbath rules out a blanket prohibition on every such act. -/
theorem pit (watchedBy : Talmud.Person → Catalog.Entry → Prop)
    (heals : Talmud.Person → Talmud.Person → Prop)
    (allowed : Nat → Prop)
    (rescue : Nat)
    (meal : watchedBy Catalog.jesus Catalog.pharisee)
    (action : heals Catalog.jesus Catalog.«man-dropsy»)
    (custom : allowed rescue) :
    (∃ p, watchedBy p Catalog.pharisee ∧ heals p Catalog.«man-dropsy») ∧ ¬ ∀ a, ¬ allowed a := by
  exact ⟨⟨_,meal,action⟩,fun h => h _ custom⟩

/-! Luk.14.7 Luk.14.8 Luk.14.9 Luk.14.10 Luk.14.11 |  | Who can change a guest’s place once the guests are seated?
Choosing a high place can bring a move down when a more honoured guest arrives. Choosing the lowest leaves the host room to move the guest up. With larger numbers denoting greater honour, the first outcome is a loss and the second a gain, without assuming that every guest is moved. -/
theorem seats (chosenHigh chosenLow afterHigh afterLow : Nat)
    (down : afterHigh < chosenHigh)
    (up : chosenLow < afterLow) : 0 < chosenHigh - afterHigh ∧ 0 < afterLow - chosenLow := by
  omega

/-! Luk.14.12 Luk.14.13 Luk.14.14 Luk.14.15 |  | What sort of return remains possible from a meal given to those who cannot repay?
Friends and wealthy neighbours may return an invitation. The poor, disabled and blind lack the means to do so in the contrast. The promised recompense is assigned to the resurrection of the just. Inability of the guests to return the meal therefore need not exclude recompense. -/
theorem hospitality (repaidHere repaidLater : Prop)
    (guests : ¬ repaidHere)
    (promise : repaidLater) : ¬ (repaidLater → repaidHere) := by
  grind

/-! Luk.14.15 Luk.14.16 Luk.14.17 Luk.14.18 Luk.14.19 Luk.14.20 Luk.14.24 |  | Can the readiness of the supper settle attendance by the first guests?
The servant announces that all is ready. One guest cites a farm, another five yoke of oxen and the third a marriage. The closing exclusion concerns those originally invited. Any of the three excuses suffices to distinguish invitation from actually tasting the supper. -/
theorem excuses (invited tastes : Fin 3 → Prop)
    (first : ∀ i, invited i)
    (refusal : ∀ i, ¬ tastes i) :
    ¬ (∀ i, invited i → tastes i) ∧ (∀ i, invited i ∧ ¬ tastes i) := by
  exact ⟨fun h => refusal 0 (h _ (first _)),fun i => ⟨first _,refusal _⟩⟩

/-! Luk.14.21 Luk.14.22 Luk.14.23 Luk.14.24 |  | Why does the servant receive another order after bringing in guests from the city?
The poor and infirm are brought from streets and lanes. Room remains. The instruction reaches roads and hedges so that the house may be filled. Filling the house at that stage requires at least one further place to be taken. -/
theorem room (places city road : Nat)
    (room : city < places)
    (full : city + road = places) : 0 < road ∧ road = places - city := by
  omega

/-! Luk.14.25 Luk.14.26 Luk.14.27 Luk.14.28 Luk.14.29 Luk.14.30 Luk.14.33 |  | Why does a foundation fail as evidence of means to complete the tower?
Amid a great following Jesus sets costly conditions for discipleship. The builder first reckons whether his resources reach completion. When the foundation is affordable but the remaining work exceeds the balance, possession of enough to begin leaves the whole cost uncovered. -/
theorem towerCost (funds base rest : Nat)
    (began : base ≤ funds)
    (shortfall : funds - base < rest) : funds < base + rest ∧ 0 < rest := by
  omega

/-! Luk.14.31 Luk.14.32 Luk.14.33 |  | What can the king conclude from the count before he decides to send an embassy?
The king has ten thousand against twenty thousand. The approaching force is double his and exceeds it by his entire force. The question about ability remains to be decided. Negotiations while the other is far off are proposed on the condition of inability. -/
theorem embassy (own other : Nat)
    (forces : own = 10000 ∧ other = 20000)
    (able sends : Prop)
    (choice : ¬ able → sends) : other = 2 * own ∧ other - own = own ∧ (¬ sends → able) := by
  exact ⟨by omega,by omega,by grind⟩

/-! Luk.14.33 Luk.14.34 Luk.14.35 |  | Which of the two possible uses of salt survives the final comparison?
The conclusion about renunciation is followed by the question of salt that has lost its savour. Land and dunghill are both excluded as uses in that condition. If either use remains, the condition described by that double exclusion cannot hold. -/
theorem salt (lost land heap : Prop)
    (condition : lost → ¬ land ∧ ¬ heap) : land ∨ heap → ¬ lost := by
  grind

end Bible.LukeGate
