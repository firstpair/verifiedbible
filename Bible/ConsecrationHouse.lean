import Bible.Catalog
import VerifiedTalmud.SilenceRewardedAaronDavidSolomon
import VerifiedTalmud.MosesThreeGoats

namespace Bible.ConsecrationHouse

open Talmud

/-! Lev.8.1 Lev.8.2 Lev.8.3 Lev.8.4 Lev.8.5 Lev.8.6 Lev.8.7 Lev.8.8 Lev.8.9 Lev.8.10 Lev.8.11 Lev.8.12 Lev.8.13 | moses aaron | Where does the washing fall in the order that Moses follows?
The people assemble, then Moses washes Aaron before dressing him. The pouring of oil on Aaron follows the placing of the mitre. A washing at the start cannot be the anointing at the end of this sequence. -/
theorem washing (gather : Talmud.Person → Nat)
    (wash vest pour : Talmud.Person → Talmud.Person → Nat)
    (a : gather Catalog.moses ≤ wash Catalog.moses Catalog.aaron)
    (b : wash Catalog.moses Catalog.aaron < vest Catalog.moses Catalog.aaron)
    (c : vest Catalog.moses Catalog.aaron < pour Catalog.moses Catalog.aaron) :
    gather Catalog.moses + 2 ≤ pour Catalog.moses Catalog.aaron ∧ wash Catalog.moses Catalog.aaron ≠ pour Catalog.moses Catalog.aaron := by
  omega

/-! Lev.8.14 Lev.8.15 Lev.8.16 Lev.8.17 Lev.8.18 Lev.8.19 Lev.8.20 Lev.8.21 Lev.8.22 Lev.8.23 Lev.8.24 | moses aaron | Does the washing in the first ram’s offering take place before the blood is put on Aaron’s ear?
The calf precedes the ram for a burnt offering. The entrails and feet of that ram are washed before burning. Moses then offers the second ram of consecration, whose blood is applied to Aaron and his sons. -/
theorem twoRams (calf wash burn second : Talmud.Person → Nat)
    (ear : Talmud.Person → Talmud.Person → Nat)
    (a : calf Catalog.moses < wash Catalog.moses)
    (b : wash Catalog.moses ≤ burn Catalog.moses)
    (c : burn Catalog.moses < second Catalog.moses)
    (d : second Catalog.moses < ear Catalog.moses Catalog.aaron) :
    wash Catalog.moses < ear Catalog.moses Catalog.aaron ∧ calf Catalog.moses + 3 ≤ ear Catalog.moses Catalog.aaron := by
  omega

/-! Lev.8.25 Lev.8.26 Lev.8.27 Lev.8.28 Lev.8.29 Lev.8.30 Lev.8.31 | aaron moses | Do the items in Aaron’s hands all become his share?
Moses takes back the portions placed in the hands of Aaron and his sons to burn them. The breast is distinguished as Moses’ own share. In a partition between burning and keeping, the breast is outside the earlier set. -/
theorem hands (lift keep : Talmud.Person → String → Prop)
    (burn : String → Prop)
    (returned : ∀ x, lift Catalog.aaron x → burn x)
    (share : keep Catalog.moses "breast")
    (separate : ∀ x, burn x → ¬ keep Catalog.moses x) :
    ¬ lift Catalog.aaron "breast" ∧ ∀ x, lift Catalog.aaron x → x ≠ "breast" := by
  have h : ¬ lift Catalog.aaron "breast" := fun l => separate _ (returned _ l) share
  exact ⟨h,fun x l e => h (e ▸ l)⟩

/-! Lev.8.31 Lev.8.32 Lev.8.33 Lev.8.34 Lev.8.35 Lev.8.36 Lev.9.1 Lev.9.2 Lev.9.3 Lev.9.4 Lev.9.5 Lev.9.6 | aaron moses israel | Can the call of the elders coincide with one of the seven days of confinement?
Aaron and his sons keep the seven days Moses orders. Counting the starting day as day one puts the eighth-day summons of Aaron and the elders of Israel one day beyond the last day of confinement. -/
theorem eighth (start finish : Talmud.Person → Nat)
    (summon : Talmud.Person → Talmud.Person → Talmud.Person → Nat)
    (week : finish Catalog.aaron + 1 = start Catalog.aaron + 7)
    (call : summon Catalog.moses Catalog.aaron Catalog.israel = start Catalog.aaron + 7) :
    summon Catalog.moses Catalog.aaron Catalog.israel = finish Catalog.aaron + 1 ∧ ¬ summon Catalog.moses Catalog.aaron Catalog.israel ≤ finish Catalog.aaron := by
  omega

/-! Lev.9.7 Lev.9.8 Lev.9.9 Lev.9.10 Lev.9.11 Lev.9.12 Lev.9.13 Lev.9.14 Lev.9.15 Lev.9.16 Lev.9.17 Lev.9.18 | moses aaron israel | Whose offering comes before the people’s offering?
Moses instructs Aaron to approach the altar. The first sin offering is for Aaron. The offering for Israel follows. Reversing the two would also reverse the order of the intervening burnt offering. -/
theorem twoOfferings (direct : Talmud.Person → Talmud.Person → Nat)
    (sin : Talmud.Person → Talmud.Person → Nat)
    (burnt : Talmud.Person → Nat)
    (a : direct Catalog.moses Catalog.aaron ≤ sin Catalog.aaron Catalog.aaron)
    (b : sin Catalog.aaron Catalog.aaron < burnt Catalog.aaron)
    (c : burnt Catalog.aaron < sin Catalog.aaron Catalog.israel) :
    sin Catalog.aaron Catalog.aaron < sin Catalog.aaron Catalog.israel ∧ direct Catalog.moses Catalog.aaron + 2 ≤ sin Catalog.aaron Catalog.israel := by
  omega

/-! Lev.9.18 Lev.9.19 Lev.9.20 Lev.9.21 Lev.9.22 Lev.9.23 Lev.9.24 | aaron moses | Is Aaron’s blessing with raised hands the same event as the joint blessing?
The entrance of Moses and Aaron intervenes between the first blessing by Aaron and the blessing after they come out together. This separates the two even though Aaron participates in both. -/
theorem blessings (alone : Talmud.Person → Nat)
    (enter together : Talmud.Person → Talmud.Person → Nat)
    (a : alone Catalog.aaron < enter Catalog.moses Catalog.aaron)
    (b : enter Catalog.moses Catalog.aaron < together Catalog.moses Catalog.aaron) :
    alone Catalog.aaron ≠ together Catalog.moses Catalog.aaron ∧ together Catalog.moses Catalog.aaron - alone Catalog.aaron ≥ 2 := by
  omega

/-! Lev.10.1 Lev.10.2 Lev.10.3 | aaron nadab abihu moses | What does the discussion add to the account of Aaron’s silence?
After the deaths of Nadab and Abiu, Moses addresses Aaron and Aaron is silent. In the reading in Zevahim the remaining condition for reward is acceptance of the judgment. The narrative observation of silence alone does not settle that condition. -/
theorem silence (lostSons : Talmud.Person → List Talmud.Person)
    (dead : lostSons Catalog.aaron = [Catalog.nadab,Catalog.abihu])
    (address : Talmud.Person → Talmud.Person → Prop)
    (says : address Catalog.moses Catalog.aaron)
    (accepts : Talmud.Person → Bool) :
    (lostSons Catalog.aaron).Nodup ∧ address Catalog.moses Catalog.aaron ∧ SilenceRewardedAaronDavidSolomon.rewardedForSilence true (accepts Catalog.aaron) = true ↔ accepts Catalog.aaron = true := by
  rw [dead,(SilenceRewardedAaronDavidSolomon.textualCase _).2]
  exact ⟨fun h => h.2.2,fun h => ⟨by decide,says,h⟩⟩

/-! Lev.10.4 Lev.10.5 Lev.10.6 Lev.10.7 | moses uzziel mishael-h4332g elizaphan aaron eleazar ithamar israel | Are those called to carry the bodies the same as those told to stay?
Moses calls Misael and Elisaphan, sons of Oziel, to take the bodies outside. Aaron and his two surviving sons remain while the house of Israel may mourn. The two lists of named people are disjoint. -/
theorem kinsmen (calls : Talmud.Person → Talmud.Person → List Talmud.Person)
    (go : calls Catalog.moses Catalog.uzziel = [Catalog.«mishael-h4332g»,Catalog.elizaphan])
    (stay : Talmud.Person → List Talmud.Person)
    (remain : stay Catalog.moses = [Catalog.aaron,Catalog.eleazar,Catalog.ithamar])
    (mourn : Talmud.Person → Prop)
    (others : mourn Catalog.israel) :
    mourn Catalog.israel ∧ (∀ x ∈ calls Catalog.moses Catalog.uzziel, x ∉ stay Catalog.moses) ∧ (calls Catalog.moses Catalog.uzziel ++ stay Catalog.moses).length = 5 := by
  rw [go,remain]
  exact ⟨others,by decide⟩

/-! Lev.10.8 Lev.10.9 Lev.10.10 Lev.10.11 Lev.10.12 Lev.10.13 Lev.10.14 Lev.10.15 | aaron israel moses eleazar ithamar | Is the prohibition before entry the only instruction given directly to Aaron?
The instruction includes distinguishing and teaching. The recipient is Aaron, while Israel learns the rules transmitted through Moses. The following food instructions also name Eleazar and Ithamar. -/
theorem teach (teaches : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (duty : teaches Catalog.aaron Catalog.israel Catalog.moses)
    (addresses : Talmud.Person → List Talmud.Person)
    (meal : addresses Catalog.moses = [Catalog.aaron,Catalog.eleazar,Catalog.ithamar]) :
    ∃ x ∈ addresses Catalog.moses, teaches x Catalog.israel Catalog.moses ∧ x ≠ Catalog.eleazar ∧ x ≠ Catalog.ithamar := by
  rw [meal]
  exact ⟨Catalog.aaron,by decide,duty,by decide⟩

/-! Lev.10.16 Lev.10.17 Lev.10.18 Lev.10.19 Lev.10.20 | moses aaron eleazar ithamar nahshon | If the new moon goat alone was burnt, which offerings remain outside that count?
Moses questions Eleazar and Ithamar, and accepts Aaron’s answer. The discussion in Zevahim considers three goats. Under its identification of the new moon goat as the one burnt, the single count excludes both Nahason’s goat and the eighth-day goat. -/
theorem threeGoats (asks : Talmud.Person → Talmud.Person → Prop)
    (accepted : Talmud.Person → Talmud.Person → Prop)
    (hears : accepted Catalog.moses Catalog.aaron)
    (both : asks Catalog.moses Catalog.eleazar ∧ asks Catalog.moses Catalog.ithamar)
    (burnt : Talmud.Person → Bool)
    (eighth moon : Bool) :
    accepted Catalog.moses Catalog.aaron ∧ asks Catalog.moses Catalog.eleazar ∧ asks Catalog.moses Catalog.ithamar ∧
    MosesThreeGoats.countBurnt (burnt Catalog.nahshon) eighth moon = 1 ∧ moon = true ↔ burnt Catalog.nahshon = false ∧ eighth = false ∧ moon = true := by
  rw [(MosesThreeGoats.textualCase _ _ _).2]
  simp [hears,both]

end Bible.ConsecrationHouse
