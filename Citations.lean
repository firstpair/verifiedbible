import Citations.Directory

/-! Follow either address of a verified excerpt to the readings that use
a proof from its Talmud discussion. The address correspondence is editorial. -/
namespace Bible.Citations
open Canon Register

def atHebrew (r : Ref) := directory.filter fun c => decide (c.text.hebrew = r)
def atDouay (r : Ref) := directory.filter fun c => decide (r ∈ c.refs)
def companions (c : Citation) := paired table c

theorem mem_atHebrew (c : Citation) (r : Ref) :
    c ∈ atHebrew r ↔ c ∈ directory ∧ c.text.hebrew = r := by
  simp [atHebrew]

theorem mem_atDouay (c : Citation) (r : Ref) :
    c ∈ atDouay r ↔ c ∈ directory ∧ r ∈ c.refs := by
  simp [atDouay]

theorem checked (c : Citation) (hc : c ∈ directory) : verified table c = true := by
  obtain ⟨b, _, h⟩ := List.mem_flatMap.mp hc
  exact List.all_eq_true.mp (complete b) c h

/-- The excerpt comes with both the textual result and a reading. The same
imported theorem is used by that reading at every mapped English address. -/
theorem shared_proof (c : Citation) (hc : c ∈ directory) :
    c.text.sourceWords = c.text.words ∧ c.text.checks ∧ 3 ≤ c.text.words.length ∧
    ∃ a ∈ companions c, ∃ link ∈ c.text.imports,
      ∀ r ∈ c.refs, ∃ b ∈ arguments r, b.name = a.name ∧ link ∈ b.imports ∧ b.claim := by
  obtain ⟨size, len, a, ha, proof⟩ := (verified_iff ..).mp (checked c hc)
  obtain ⟨h, link, use, imported, other⟩ := (paired_iff ..).mp ha
  refine ⟨c.text.agreement.1, c.text.agreement.2, len.symm ▸ size, a, ha, link, use, ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl | rest
  · exact ⟨a, h, rfl, imported, proof⟩
  · obtain ⟨b, hb, hn, hu⟩ := other r rest
    exact ⟨b, hb, hn, hu, b.proof⟩

def pairs : List (Citation × Reading) :=
  directory.flatMap fun c => (companions c).map fun a => (c, a)

/-- A reverse lookup requires the specified theorem in both proofs. -/
def fromTalmud (link : Lean.Name) :=
  pairs.filter fun (c, a) => decide (link ∈ c.text.imports ∧ link ∈ a.imports)

theorem mem_fromTalmud (link : Lean.Name) (c : Citation) (a : Reading) :
    (c, a) ∈ fromTalmud link ↔
    c ∈ directory ∧ a ∈ companions c ∧ link ∈ c.text.imports ∧ link ∈ a.imports := by
  simp [fromTalmud, pairs, and_assoc]

def addresses : List (Citation × Ref) :=
  directory.flatMap fun c => c.refs.map (fun r => (c, r))

def selected (test : Verse → Bool) :=
  addresses.filter fun hit => (lookup library hit.2).any test

theorem mem_selected (test : Verse → Bool) (c : Citation) (r : Ref) :
    (c, r) ∈ selected test ↔ c ∈ atDouay r ∧ r ∈ select library test := by
  rw [selected, List.mem_filter, mem_atDouay, mem_select]
  simp [addresses, Option.any_eq_true]

def forName (key : Key) := selected fun line => decide (key ∈ line.names)
def forWater (topic : Topic) := selected fun line => decide (topic ∈ line.waters)
def atWater (key : Key) (topic : Topic) :=
  selected fun line => decide (key ∈ line.names ∧ topic ∈ line.waters)

theorem name_and_water (key : Key) (topic : Topic) (c : Citation) (r : Ref) :
    (c, r) ∈ atWater key topic ↔ (c, r) ∈ forName key ∧ (c, r) ∈ forWater topic := by
  rw [atWater, forName, forWater, mem_selected, mem_selected, mem_selected]
  change (_ ∧ r ∈ Canon.atWater library key topic) ↔
    (_ ∧ r ∈ byName library key) ∧ (_ ∧ r ∈ byWater library topic)
  rw [same_verse]
  exact ⟨fun ⟨h, a, b⟩ => ⟨⟨h, a⟩, h, b⟩, fun ⟨⟨h, a⟩, _, b⟩ => ⟨h, a, b⟩⟩

end Bible.Citations
