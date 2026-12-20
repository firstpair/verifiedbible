import Bible.Catalog

namespace Bible.LambAndBeasts

/-! Rev.6.1 Rev.6.3 Rev.6.5 Rev.6.7 Rev.6.9 Rev.6.12 Rev.8.1 | the-lamb | Does each seal opened by the Lamb have a corresponding command to come and see?
In the first four notices a living creature calls out. The fifth turns to the souls under the altar, the sixth to the earthquake and the seventh to silence. The assigned speaker for the first seal is simply one of the four. -/
theorem calls (n : Nat) :
    let calls := [(Catalog.«the-lamb»,1),(Catalog.«the-lamb»,2),(Catalog.«the-lamb»,3),(Catalog.«the-lamb»,4)]
    (1 ≤ n ∧ n ≤ 7 ∧ (Catalog.«the-lamb»,n) ∉ calls) ↔ n = 5 ∨ n = 6 ∨ n = 7 := by
  simp
  omega

def genitive (k : Catalog.Entry) := if k = Catalog.«the-lamb» then ["του","αρνιου"] else []

/-! Rev.7.9 Rev.7.10 Rev.14.10 | the-lamb | Which two scenes share the same clause about being in the sight of the Lamb?
The great multitude stands before the throne and the Lamb. In the warning it is torment that happens before the angels and the Lamb. The acclamation between them addresses the Lamb with a different case. -/
theorem inSight :
    let multitude := ["ενωπιον","του","θρονου","και","ενωπιον","του","αρνιου"]
    let warning := ["ενωπιον","των","αγιων","αγγελων","και","ενωπιον","του","αρνιου"]
    let cry := ["και","τω","αρνιω"]
    multitude.drop 4 = "ενωπιον" :: genitive Catalog.«the-lamb» ∧
      warning.drop 5 = multitude.drop 4 ∧ cry.drop 1 ≠ genitive Catalog.«the-lamb» := by
  decide

/-! Rev.7.14 Rev.12.11 Rev.22.14 | the-lamb | Can washing and overcoming be interchanged because both passages speak of the blood of the Lamb?
The vision of the white robes speaks of washing. The account of overcoming also names the word of testimony. If overcoming in this reading requires that testimony, washing without testimony cannot suffice for overcoming. -/
theorem blood (washing blood victory : Catalog.Entry → Prop)
    (witness : Prop)
    (wash : washing Catalog.«the-lamb»)
    (uses : washing Catalog.«the-lamb» → blood Catalog.«the-lamb»)
    (needs : victory Catalog.«the-lamb» → blood Catalog.«the-lamb» ∧ witness)
    (absent : ¬ witness) : blood Catalog.«the-lamb» ∧ ¬ victory Catalog.«the-lamb» := by
  exact ⟨uses wash, fun won => absent (needs won).2⟩

/-! Rev.7.14 Rev.22.1 Rev.22.2 Rev.22.14 | the-lamb | Which part of the last blessing can be compared across the two wordings?
Douay speaks of washing robes in the blood of the Lamb. The supplied Greek has “doing his commandments”. Both speak of access to the tree and entry into the city. With neither condition assumed stronger than the other, the two rules together are equivalent to requiring access whenever either applies. -/
theorem tree (washed : Catalog.Entry → Prop)
    (obeys tree city : Prop) :
    (washed Catalog.«the-lamb» → tree ∧ city) ∧ (obeys → tree ∧ city) ↔
      (washed Catalog.«the-lamb» ∨ obeys → tree ∧ city) := by
  exact ⟨fun h a => a.elim h.1 h.2, fun h => ⟨fun a => h (.inl a),fun b => h (.inr b)⟩⟩

/-! Rev.19.7 Rev.19.9 Rev.21.9 Rev.21.10 | the-lamb bride-city | How is the angel’s promised sight connected with the marriage supper?
The wife has prepared herself and the invited guests are called blessed. The angel promises a sight of the Lamb’s bride and shows the city. Taking the sight to fulfill the promise identifies the bride in the vision. The blessing then applies to every invited guest. -/
theorem bride (wife : Catalog.Entry → Talmud.Person)
    (shown : Talmud.Person)
    (promise : shown = wife Catalog.«the-lamb»)
    (vision : shown = Catalog.«bride-city»)
    (invited : Catalog.Entry → Talmud.Person → Prop)
    (blessed : Talmud.Person → Prop)
    (supper : ∀ p, invited Catalog.«the-lamb» p → blessed p) :
    wife Catalog.«the-lamb» = Catalog.«bride-city» ∧ ∀ p, ¬ blessed p → ¬ invited Catalog.«the-lamb» p := by
  exact ⟨promise.symm.trans vision,fun p h invite => h (supper p invite)⟩

/-! Rev.13.11 Rev.13.12 Rev.13.14 Rev.13.15 | earth-beast sea-beast | Is the one giving the image a voice the beast represented in the image?
The second beast exercises the authority of the first. It directs the making of an image of the first and is allowed to give it life. Equality of the two roles would collapse the two beasts. -/
theorem image (acts depicts : Nat → Catalog.Entry)
    (image : Nat)
    (actor : acts image = Catalog.«earth-beast»)
    (model : depicts image = Catalog.«sea-beast») : acts image ≠ depicts image := by
  rw [actor,model]
  decide

/-! Rev.13.16 Rev.13.17 | earth-beast sea-beast | What follows when a person trades without either mark of the second beast?
Reading the right hand and forehead as the two locations for the mark, any sale or purchase without either requires one of the other two qualifications. The alternatives concern the name or the number of the first beast. -/
theorem trading (right forehead name number : Catalog.Entry → Prop)
    (trade : Prop)
    (rule : trade → right Catalog.«earth-beast» ∨ forehead Catalog.«earth-beast» ∨ name Catalog.«sea-beast» ∨ number Catalog.«sea-beast»)
    (buys : trade)
    (hand : ¬ right Catalog.«earth-beast»)
    (head : ¬ forehead Catalog.«earth-beast») :
    name Catalog.«sea-beast» ∨ number Catalog.«sea-beast» := by
  exact ((rule buys).resolve_left hand).resolve_left head

/-! Rev.13.17 Rev.13.18 | sea-beast | What is required for the numerical qualification when the other two alternatives are missing?
The digits of the printed value are six hundreds, six tens and six units. Replacing the number of the beast by this value fixes the number that would be required. This calculation supplies no personal identification. -/
theorem number (number : Catalog.Entry → Nat)
    (presented : Nat)
    (trade mark name : Prop)
    (rule : trade → mark ∨ name ∨ presented = number Catalog.«sea-beast»)
    (givenValue : number Catalog.«sea-beast» = 600 + 60 + 6)
    (buys : trade)
    (noneGiven : ¬ mark ∧ ¬ name) : presented = 666 := by
  exact (((rule buys).resolve_left noneGiven.1).resolve_left noneGiven.2).trans givenValue

def refrain (k : Catalog.Entry) := if k = Catalog.alleluia then "αλληλουια" else ""

/-! Rev.19.1 Rev.19.3 Rev.19.4 Rev.19.6 Tob.13.22 | alleluia | How many refrains accompany the sound like many waters?
Tobias looks forward to a song in the streets. In the four Greek passages in the Apocalypse one refrain follows Amen and one follows the three comparisons to a multitude, waters and thunder. The three comparisons introduce just one Alleluia. -/
theorem waters :
    let first := ["λεγοντος","αλληλουια","η","σωτηρια"]
    let next := ["δευτερον","ειρηκαν","αλληλουια","και"]
    let reply := ["λεγοντες","αμην","αλληλουια"]
    let waters := ["ως","φωνην","οχλου","πολλου","και","ως","φωνην","υδατων","πολλων","και",
        "ως","φωνην","βροντων","ισχυρων","λεγοντας","αλληλουια"]
    [first,next,reply,waters].map (fun l => l.count (refrain Catalog.alleluia)) = [1,1,1,1] ∧
      waters.count "φωνην" = 3 ∧ reply.drop 1 = ["αμην",refrain Catalog.alleluia] := by
  decide

end Bible.LambAndBeasts
