import Bible.Catalog


namespace Bible.EstherLetters

/-! Est.13.1 Est.16.1 | artaxerxes-esther india cush | Does either letter address more provinces than the other?
Measure the jurisdictions stated in the letters headed by Artaxerxes. Both use the same endpoints and the same number of provinces. Neither a comparison of individual officials nor an identification with a different reign is needed. -/
theorem reach (size : Talmud.Person → Catalog.Entry → Catalog.Entry → Nat → Nat)
    (a : size Catalog.«artaxerxes-esther» Catalog.india Catalog.cush 1 = 127)
    (b : size Catalog.«artaxerxes-esther» Catalog.india Catalog.cush 2 = 127) :
    let reach := size Catalog.«artaxerxes-esther» Catalog.india Catalog.cush
    reach 1 = reach 2 ∧ ¬ reach 1 < reach 2 := by
  dsimp
  omega

/-! Est.13.2 Est.13.3 Est.13.4 Est.13.5 Est.13.6 Est.13.7 Est.16.2 Est.16.3 Est.16.4 Est.16.5 Est.16.6 Est.16.7 Est.16.8 Est.16.10 Est.16.11 Est.16.12 Est.16.13 Est.16.14 Est.16.15 Est.16.16 | haman hammedatha persia macedonia mordecai esther judah | Which premise of the first letter does the second undermine?
Aman son of Amadathi appears as a trusted adviser in the first letter. The second presents him as a Macedonian who would transfer Persian rule and attack Mardochai and Esther. On the later account that the Jews keep just laws, either named member defeats the charge that they all act unlawfully. -/
theorem advice (father target member : Talmud.Person → Talmud.Person → Prop)
    (transfer : Talmud.Person → Catalog.Entry → Catalog.Entry → Prop)
    (lawful : Talmud.Person → Prop)
    (line : father Catalog.haman Catalog.hammedatha)
    (plot : transfer Catalog.haman Catalog.persia Catalog.macedonia)
    (targets : target Catalog.haman Catalog.mordecai ∧ target Catalog.haman Catalog.esther)
    (people : member Catalog.mordecai Catalog.judah ∧ member Catalog.esther Catalog.judah)
    (finding : ∀ p, member p Catalog.judah → lawful p) :
    father Catalog.haman Catalog.hammedatha ∧ transfer Catalog.haman Catalog.persia Catalog.macedonia ∧
    (∃ p q, p ≠ q ∧ target Catalog.haman p ∧ target Catalog.haman q ∧ lawful p ∧ lawful q) ∧
    ¬ (∀ p, member p Catalog.judah → ¬ lawful p) := by
  exact ⟨line,plot,⟨Catalog.mordecai,Catalog.esther,by decide,targets.1,targets.2,finding _ people.1,finding _ people.2⟩,fun charge => charge _ people.1 (finding _ people.1)⟩

/-! Est.16.7 Est.16.8 Est.16.9 Est.16.17 Est.16.18 Est.16.19 | susa judah haman | How does the new letter direct its readers to handle the old one?
The second letter pronounces the former letters of Aman void and orders the publication of the new decree in each city. Apply both instructions to Susan, where the sentence is recalled. Restrict the conclusion about revocation to the second letter’s wording. -/
theorem change (city : Catalog.Entry → Prop)
    (publish : Catalog.Entry → Talmud.Person → Prop)
    (issued revoked : Talmud.Person → Prop)
    (place : city Catalog.susa)
    (order : ∀ p, city p → publish p Catalog.judah)
    (voided : revoked Catalog.haman) :
    publish Catalog.susa Catalog.judah ∧ ¬ (issued Catalog.haman ∧ ¬ revoked Catalog.haman) := by
  exact ⟨order _ place,fun old => old.2 voided⟩

/-! Est.13.6 Est.16.20 Est.10.13 | haman adar judah israel | Do the two letters give identical dates?
In Douay the first letter names the fourteenth of Adar for the action against those Aman will identify. The second letter orders assistance on the thirteenth. Israel’s first day of celebration in the interpretation coincides with the former date. Keep both dates visible. -/
theorem dates (marked help festival : Talmud.Person → Catalog.Entry → Nat)
    (a : marked Catalog.haman Catalog.adar = 14)
    (b : help Catalog.judah Catalog.adar = 13)
    (c : festival Catalog.israel Catalog.adar = 14) :
    marked Catalog.haman Catalog.adar ≠ help Catalog.judah Catalog.adar ∧
    help Catalog.judah Catalog.adar + 1 = festival Catalog.israel Catalog.adar ∧ festival Catalog.israel Catalog.adar = marked Catalog.haman Catalog.adar := by
  omega

/-! Est.16.21 Est.16.22 Est.16.23 Est.16.24 Est.9.26 Est.9.27 Est.9.28 | persia judah purim | Does one observance satisfy the command to remember every year?
The letter appeals to fidelity to Persian rule. The Jewish undertaking extends the days of lots to later generations. If a later year were missed, observing the first year alone would fail the latter undertaking. -/
theorem annual (kept : Talmud.Person → Catalog.Entry → Nat → Prop)
    (allegiance : Catalog.Entry → Prop)
    (kingdom : allegiance Catalog.persia)
    (first : kept Catalog.judah Catalog.purim 0)
    (later : Nat)
    (miss : ¬ kept Catalog.judah Catalog.purim later) :
    allegiance Catalog.persia ∧ later ≠ 0 ∧ ¬ (∀ year, kept Catalog.judah Catalog.purim year) := by
  exact ⟨kingdom,fun eq => miss (eq.symm ▸ first),fun all => miss (all later)⟩

/-! Est.13.8 Est.13.9 Est.13.10 Est.13.11 Est.13.15 Est.13.16 Est.13.17 Est.13.18 | mordecai abraham israel egypt | Which part of the prayer distinguishes power from intention?
Mardochai appeals to the God of Abraham and recalls the redemption from Egypt. Israel cries out with him. His conditional claim about saving power rules out effective resistance if deliverance is willed. It leaves room to petition for that very intention. -/
theorem appeal (appeal : Talmud.Person → Talmud.Person → Prop)
    (freed : Talmud.Person → Catalog.Entry → Prop)
    (wills opposed cries : Talmud.Person → Prop)
    (prayer : appeal Catalog.mordecai Catalog.abraham)
    (past : freed Catalog.israel Catalog.egypt)
    (response : cries Catalog.israel)
    (power : wills Catalog.israel → ¬ opposed Catalog.israel) :
    appeal Catalog.mordecai Catalog.abraham ∧ ∃ p, freed p Catalog.egypt ∧ cries p ∧ ¬ (wills p ∧ opposed p) := by
  exact ⟨prayer,Catalog.israel,past,response,fun h => power h.1 h.2⟩

/-! Est.13.12 Est.13.13 Est.13.14 | mordecai haman israel | Does Mardochai’s refusal to worship Aman exclude every form of service?
Mardochai says that for Israel’s safety he would willingly have kissed even the steps of Aman’s feet. In the prayer that willingness accompanies his refusal of worship. -/
theorem refusal (serve : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (worship : Talmud.Person → Talmud.Person → Prop)
    (willing : serve Catalog.mordecai Catalog.haman Catalog.israel)
    (refused : ¬ worship Catalog.mordecai Catalog.haman) :
    ¬ (∀ p, ¬ worship p Catalog.haman → ¬ serve p Catalog.haman Catalog.israel) := by
  exact fun rule => rule _ refused willing

/-! Est.14.1 Est.14.2 Est.14.3 Est.14.4 Est.14.5 Est.14.6 Est.14.7 Est.14.15 Est.14.16 Est.14.17 Est.14.18 Est.14.19 | esther israel abraham haman | Can Esther’s public appearance settle what she delights in?
The queen prays to the God of Israel, whom she calls the God of Abraham. She disclaims pleasure in the royal banquet and denies eating at Aman’s table. Her appearance in the insignia of office cannot suffice as evidence of delight. -/
theorem distress (appears delights : Talmud.Person → Prop)
    (invokesGodOf ate : Talmud.Person → Talmud.Person → Prop)
    (opening : invokesGodOf Catalog.esther Catalog.israel)
    (closing : invokesGodOf Catalog.esther Catalog.abraham)
    (banquet : ¬ ate Catalog.esther Catalog.haman)
    (publicRole : appears Catalog.esther)
    (distress : ¬ delights Catalog.esther) :
    invokesGodOf Catalog.esther Catalog.abraham ∧ invokesGodOf Catalog.esther Catalog.israel ∧ ¬ ate Catalog.esther Catalog.haman ∧
    ¬ (∀ p, appears p → delights p) := by
  exact ⟨closing,opening,banquet,fun rule => distress (rule _ publicRole)⟩

/-! Est.14.8 Est.14.9 Est.14.10 Est.14.11 Est.14.12 Est.14.13 Est.14.14 Est.15.1 Est.15.2 Est.15.3 | gentile mordecai esther haman | Which parts of the instruction remain after Esther has prayed?
The prayer describes the threat of praise for idols among the Gentiles. Mardochai’s instruction names Aman and asks Esther both to call on God and to address the king. Her request for speech fulfills one part and prepares the other. -/
theorem petition (threat : Catalog.Entry → Prop)
    (warn : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (prays speaks : Talmud.Person → Prop)
    (idols : threat Catalog.gentile)
    (asks : warn Catalog.mordecai Catalog.esther Catalog.haman)
    (appeal : prays Catalog.esther) :
    threat Catalog.gentile ∧ warn Catalog.mordecai Catalog.esther Catalog.haman ∧
    ((prays Catalog.esther ∧ speaks Catalog.esther) ↔ speaks Catalog.esther) := by
  exact ⟨idols,asks,And.right,fun h => ⟨appeal,h⟩⟩

/-! Est.15.4 Est.15.5 Est.15.6 Est.15.7 Est.15.8 Est.15.9 Est.15.10 Est.15.16 Est.15.17 Est.15.18 Est.15.19 | esther | What can the two maids tell a reader about Esther’s approach?
One supports Esther as she walks. The other carries the train. The narrator places a bright countenance beside fear. Even with both attendants the outward appearance need not disclose the distress. -/
theorem appearance (supports follows : Nat → Talmud.Person → Prop)
    (calm bright : Talmud.Person → Prop)
    (one other : Nat)
    (different : one ≠ other)
    (leaned : supports one Catalog.esther)
    (train : follows other Catalog.esther)
    (face : bright Catalog.esther)
    (fear : ¬ calm Catalog.esther) :
    (∃ a b, a ≠ b ∧ supports a Catalog.esther ∧ follows b Catalog.esther) ∧ ¬ ∀ p, bright p → calm p := by
  exact ⟨⟨one,other,different,leaned,train⟩,fun h => fear (h _ face)⟩

/-! Est.15.11 Est.15.12 Est.15.13 Est.15.14 Est.15.15 Est.4.11 Est.5.2 | esther | What changes when the king exempts Esther?
In the expanded audience the king calls Esther by name and says the law is for others. Read her exemption together with the extension of the sceptre. The unrestricted assertion fails even if it holds of everyone else. -/
theorem exception (applies sceptre : Talmud.Person → Prop)
    (exempt : ¬ applies Catalog.esther)
    (others : ∀ p, p ≠ Catalog.esther → applies p)
    (gesture : sceptre Catalog.esther) :
    sceptre Catalog.esther ∧ (∀ p, ¬ applies p ↔ p = Catalog.esther) ∧ ¬ ∀ p, applies p := by
  refine ⟨gesture,?_,fun all => exempt (all _)⟩
  intro p
  constructor
  · intro no
    exact Classical.byContradiction (fun diff => no (others _ diff))
  · rintro rfl
    exact exempt

end Bible.EstherLetters
