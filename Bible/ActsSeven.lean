import Bible.Catalog

namespace Bible.ActsSeven

/-! Act.6.1 Act.6.2 Act.6.3 Act.6.4 | greeks-nt hebrews widows-jerusalem | What task prompts the proposal for seven additional workers?
As numbers increase the Greeks complain against the Hebrews about the daily distribution to their widows. The twelve propose an appointment for this task while they continue in prayer and the word. Under this division of work attention to the daily service can increase without giving up either existing task. -/
theorem distribution (complains : Catalog.Entry → Catalog.Entry → Catalog.Entry → Prop)
    (appointed served prayer word : Prop)
    (issue : complains Catalog.«greeks-nt» Catalog.hebrews Catalog.«widows-jerusalem»)
    (plan : appointed → served ∧ prayer ∧ word) :
    complains Catalog.«greeks-nt» Catalog.hebrews Catalog.«widows-jerusalem» ∧ (¬ served ∨ ¬ prayer ∨ ¬ word → ¬ appointed) := by
  grind

def seven : List Talmud.Person :=
  [Catalog.stephen,Catalog.philip,Catalog.prochorus,Catalog.nicanor,Catalog.timon,Catalog.parmenas,Catalog.nicolaus]

/-! Act.6.3 Act.6.4 Act.6.5 Act.6.6 Act.1.13 Act.21.8 | nicolaus antioch stephen philip prochorus nicanor timon parmenas philip-g5376g | Which Philip belongs to the seven and how is the other Philip distinguished?
The community chooses seven men, presents them to the apostles and the apostles lay hands on them. Nicolas is described as a proselyte of Antioch. The later visit to Caesarea identifies Philip the evangelist as one of this group. The Philip in the earlier upper room list has a separate key. The two names therefore do not cause a repetition within the seven. -/
theorem list (fromTown : Talmud.Person → Catalog.Entry)
    (origin : fromTown Catalog.nicolaus = Catalog.antioch) :
    seven = [Catalog.stephen,Catalog.philip,Catalog.prochorus,Catalog.nicanor,Catalog.timon,Catalog.parmenas,Catalog.nicolaus] ∧ seven.length = 7 ∧ seven.Nodup ∧ Catalog.philip ∈ seven ∧ Catalog.«philip-g5376g» ∉ seven ∧ seven.getLast?.map fromTown = some Catalog.antioch := by
  exact ⟨rfl,rfl,by decide,by decide,by decide,congrArg some origin⟩

/-! Act.6.6 Act.6.7 Act.6.8 Act.6.9 Act.6.10 | jerusalem stephen | Is selection for the distribution inconsistent with speaking in public?
The word spreads in Jerusalem. Stephen does signs and enters a dispute. The account says his opponents cannot resist the wisdom with which he speaks. His selection among the seven gives a counterexample to a claim that this appointment excluded anyone from speaking. -/
theorem service (growth : Catalog.Entry → Prop)
    (speaks : Talmud.Person → Prop)
    (city : growth Catalog.jerusalem)
    (activity : speaks Catalog.stephen) :
    growth Catalog.jerusalem ∧ ¬ ∀ p, p ∈ seven → ¬ speaks p := by
  exact ⟨city,fun h => h _ (by decide : Catalog.stephen ∈ seven) activity⟩

/-! Act.6.9 Act.6.10 Act.6.11 Act.6.12 | freedmen stephen moses cyrene alexandria cilicia asia | Does the list of disputants determine the number of synagogues?
The Libertines are mentioned with people from Cyrene, Alexandria, Cilicia and Asia. The four geographical designations are distinct. The text reports a dispute with Stephen and the subsequent allegation about Moses. One can record all four places without counting a separate synagogue for each place. -/
theorem disputants (disputes mentions : Catalog.Entry → Talmud.Person → Prop)
    (challenge : disputes Catalog.freedmen Catalog.stephen)
    (charge : mentions Catalog.freedmen Catalog.moses) :
    let places := [Catalog.cyrene,Catalog.alexandria,Catalog.cilicia,Catalog.asia]
  disputes Catalog.freedmen Catalog.stephen ∧ mentions Catalog.freedmen Catalog.moses ∧ places.length = 4 ∧ places.Nodup := by
  exact ⟨challenge,charge,rfl,by decide⟩

/-! Act.6.11 Act.6.12 Act.6.13 Act.6.14 Act.6.15 | jesus nazareth moses | What belongs to the witnesses’ charge about Jesus of Nazareth?
The accusation about Moses is followed by two predictions attributed to Stephen concerning the place and the traditions. The narrator calls the witnesses false and describes how the council looks at Stephen. Reporting a two-part charge does not establish both parts. If the combined charge is false at least one component fails. -/
theorem allegation (town : Talmud.Person → Catalog.Entry)
    (changedTraditionOf destroys : Talmud.Person → Prop)
    (name : town Catalog.jesus = Catalog.nazareth)
    (assumption : ¬ (destroys Catalog.jesus ∧ changedTraditionOf Catalog.moses)) :
    town Catalog.jesus = Catalog.nazareth ∧ (¬ destroys Catalog.jesus ∨ ¬ changedTraditionOf Catalog.moses) := by
  grind

end Bible.ActsSeven
