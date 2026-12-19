import Bible.Catalog

namespace Bible.RomansHearing

/-! Rom.10.1 Rom.10.2 Rom.10.3 Rom.10.4 | israel jesus | What prevents zeal from settling the question of submission?
Paul prays for salvation for those just described as Israel. He credits them with zeal and says that their pursuit of their own justice went with failure to submit. This supplies a case against treating zeal as sufficient. His next claim locates justice for the believer in Jesus. -/
theorem zeal (praysFor zealous submits : Talmud.Person → Prop)
    (justiceIn : Talmud.Person → Prop)
    (concern : praysFor Catalog.israel)
    (testimony : zealous Catalog.israel ∧ ¬ submits Catalog.israel)
    (goal : justiceIn Catalog.jesus) :
    praysFor Catalog.israel ∧ justiceIn Catalog.jesus ∧ ¬ (∀ p, zealous p → submits p) := by
  exact ⟨concern,goal,fun h => testimony.2 (h _ testimony.1)⟩

/-! Rom.10.5 Rom.10.6 Rom.10.7 Rom.10.8 Lev.18.5 Deu.30.11 Deu.30.12 Deu.30.13 Deu.30.14 | moses jesus | How does the location of the word change the need for a journey?
Paul recalls Moses on doing and living, then asks about ascent and descent. Deuteronomy speaks of going to heaven or crossing the sea. Paul speaks of bringing Jesus down or up from the dead. The shared claim is nearness in mouth and heart. Under that claim neither a sea crossing in Deuteronomy nor a retrieval of Jesus in Romans is required. -/
theorem crossing (cites bringDown bringUp : Talmud.Person → Prop)
    (near needCrossing : Prop)
    (source : cites Catalog.moses)
    (word : near)
    (torah : near → ¬ needCrossing)
    (reading : near → ¬ bringDown Catalog.jesus ∧ ¬ bringUp Catalog.jesus) :
    cites Catalog.moses ∧ ¬ (needCrossing ∨ bringDown Catalog.jesus ∨ bringUp Catalog.jesus) := by
  grind

/-! Rom.10.8 Rom.10.9 Rom.10.10 Deu.30.14 | jesus | How does Paul apply the two locations given for the near word?
The commandment in Deuteronomy is close in mouth and heart for doing. Paul names the preached word of faith, then places confession of Jesus in the mouth and belief in his resurrection in the heart. On his joint condition, failure of the promised outcome excludes the conjunction. It need not tell which part is absent. -/
theorem twoPlaces (confesses believesRaised : Talmud.Person → Prop)
    (saved : Prop)
    (promise : confesses Catalog.jesus ∧ believesRaised Catalog.jesus → saved) :
    ¬ saved → (confesses Catalog.jesus → ¬ believesRaised Catalog.jesus) ∧ (believesRaised Catalog.jesus → ¬ confesses Catalog.jesus) := by
  grind

/-! Rom.10.11 Rom.10.12 Rom.10.13 Jol.2.32 | judah greeks-nt | How does the unrestricted call apply to two different groups?
Paul follows the promise to believers with the same Lord over Jew and Greek and a promise to everyone who calls. Joel’s wording supplies the universal form. Instantiating the rule for a caller from each group rules out an exception for either on grounds of origin. -/
theorem whoever (line : Nat → Talmud.Person → Prop)
    (among : Nat → Catalog.Entry → Prop)
    (calls saved : Nat → Prop)
    (j g : Nat)
    (pair : line j Catalog.judah ∧ among g Catalog.«greeks-nt»)
    (promise : ∀ n, calls n → saved n) :
    line j Catalog.judah ∧ among g Catalog.«greeks-nt» ∧ (calls j ∧ calls g → saved j ∧ saved g) := by
  exact ⟨pair.1,pair.2,fun h => ⟨promise _ h.1,promise _ h.2⟩⟩

/-! Rom.10.13 Rom.10.14 Rom.10.15 Isa.52.7 |  | Does a caller imply a mission somewhere in the chain?
Paul works backwards from calling to belief, hearing, a preacher and sending. Isaiah describes the bearer of good news. Keeping hearer and preacher distinct as roles yields a sent preacher for each caller. The argument leaves room for one preacher to serve several hearers. -/
theorem sending (calls believes hears sent : Nat → Prop)
    (preachesTo : Nat → Nat → Prop)
    (faith : ∀ n, calls n → believes n)
    (ear : ∀ n, believes n → hears n)
    (voice : ∀ n, hears n → ∃ p, preachesTo p n)
    (mission : ∀ p n, preachesTo p n → sent p) :
    ∀ n, calls n → ∃ p, sent p ∧ preachesTo p n := by
  intro n h
  obtain ⟨p,preach⟩ := voice n (ear n (faith n h))
  exact ⟨p,mission p n preach,preach⟩

/-! Rom.10.16 Rom.10.17 Rom.10.18 Isa.53.1 Psa.18.5 | isaiah jesus | Does the wide reach of the sound guarantee obedience?
Paul puts Isaiah’s question about belief alongside the psalm’s words about sound reaching the ends of the world. His own statement that some did not obey precludes a universal inference from hearing to obedience in the audience said to have heard. Here the English edition names the word of Christ. -/
theorem report (cites wordOf : Talmud.Person → Prop)
    (heard obeyed : Nat → Prop)
    (source : cites Catalog.isaiah ∧ wordOf Catalog.jesus)
    (reach : ∀ n, heard n)
    (gap : ∃ n, ¬ obeyed n) :
    cites Catalog.isaiah ∧ wordOf Catalog.jesus ∧ ¬ (∀ n, heard n → obeyed n) := by
  obtain ⟨n,no⟩ := gap
  exact ⟨source.1,source.2,fun h => no (h n (reach n))⟩

/-! Rom.10.19 Rom.10.20 Rom.10.21 Deu.32.21 Isa.65.1 Isa.65.2 | moses isaiah israel | Which two witnesses close the argument about Israel’s response?
Paul names Moses first on provocation by a people and then Isaiah on being found by those who had not sought. The same Isaiah passage speaks of hands stretched out to the unresponsive. The order of the witnesses and the contrast between finding and seeking make different points. -/
theorem voices (addresses : Talmud.Person → Talmud.Person → Prop)
    (position : Talmud.Person → Nat)
    (sought found : Nat → Prop)
    (order : position Catalog.moses < position Catalog.isaiah)
    (voices : addresses Catalog.moses Catalog.israel ∧ addresses Catalog.isaiah Catalog.israel)
    (unexpected : ∃ n, found n ∧ ¬ sought n) :
    position Catalog.moses ≠ position Catalog.isaiah ∧ addresses Catalog.isaiah Catalog.israel ∧ addresses Catalog.moses Catalog.israel ∧ ¬ (∀ n, found n → sought n) := by
  obtain ⟨n,h,miss⟩ := unexpected
  exact ⟨Nat.ne_of_lt order,voices.2,voices.1,fun all => miss (all _ h)⟩

end Bible.RomansHearing
