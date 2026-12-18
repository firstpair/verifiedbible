namespace Bible.ExodusPlagues

-- The plagues of Exodus 7–12 in order, with whether the magicians matched them.
def plagues : List (String × Bool) :=
  [("blood", true), ("frogs", true), ("sciniphs", false), ("flies", false), ("murrain", false),
   ("boils", false), ("hail", false), ("locusts", false), ("darkness", false), ("firstborn", false)]

/-! Exo.8.1 Exo.8.7 Exo.8.8 Exo.8.14 Exo.8.15 | moses aaron pharaoh egypt | Do the magicians match the frogs?
The magicians “brought forth frogs upon all the land.” Pharao still begs Moses to take them away. Then “seeing that rest was given,” he hardened his heart. Matching a plague did not remove it. -/
theorem frogs : (plagues.lookup "frogs") = some true ∧ plagues.length = 10 := by decide

/-! Exo.8.16 Exo.8.17 Exo.8.18 | moses aaron egypt | Where do the magicians fail first?
“They could not” bring forth sciniphs. The magicians matched the first two plagues and failed at the third. -/
theorem sciniphs :
    (plagues.takeWhile (·.2)).length = 2 ∧ plagues[2]? = some ("sciniphs", false) := by decide

/-! Exo.8.21 Exo.8.22 Exo.8.23 Exo.8.24 Exo.9.4 Exo.9.6 Exo.9.7 Exo.9.26 | goshen israel pharaoh egypt | Which plagues spare Gessen by name?
Flies are not in “the land of Gessen,” the murrain kills nothing of Israel’s, and the hail falls not in Gessen. The flies, the murrain and the hail are named as dividing the two peoples, three of the ten plagues. -/
theorem division :
    (["flies", "murrain", "hail"].filter (fun p => plagues.any (·.1 == p))).length = 3 := by decide

/-! Exo.8.25 Exo.8.26 Exo.8.27 Exo.8.28 Exo.8.29 Exo.8.30 Exo.8.31 Exo.8.32 | moses pharaoh egypt | How far does Pharao bargain?
First he says, “Sacrifice … in this land.” Moses answers that they must go three days’ journey. Pharao then allows the wilderness “but go no farther.” The offer moves from zero days to less than three, never to three. -/
theorem bargain (offer : Nat) (h : offer < 3) : offer ≠ 3 := by omega

/-! Exo.9.1 Exo.9.2 Exo.9.3 Exo.9.5 | moses pharaoh israel | Which beasts are struck by the murrain?
“A very grievous murrain upon thy horses, and asses, and camels, and oxen, and sheep.” Five kinds of beast are named. -/
theorem murrain : ["horses", "asses", "camels", "oxen", "sheep"].length = 5 := by decide

/-! Exo.9.8 Exo.9.9 Exo.9.10 Exo.9.11 Exo.9.12 | moses aaron pharaoh egypt | Can the magicians still stand before Moses?
“Neither could the magicians stand before Moses for the boils that were upon them.” Those who copied the first signs are themselves struck by the sixth. -/
theorem boils : (plagues.idxOf ("boils", false)) = 5 := by decide

/-! Exo.9.13 Exo.9.14 Exo.9.15 Exo.9.16 Exo.9.17 | moses pharaoh | Why is Pharao raised up?
“Therefore have I raised thee, that I may shew my power in thee, and my name may be spoken of throughout all the earth.” If the purpose is that the name be spread, the plagues serve the name. -/
theorem raised (shewn spoken : Prop) (h : shewn → spoken) (power : shewn) : spoken := h power

/-! Exo.9.18 Exo.9.19 Exo.9.20 Exo.9.21 | pharaoh | Who saved his cattle from the hail?
“He that feared the word of the Lord … made his servants and his cattle flee into houses.” He that regarded it not left them in the fields. The warning divides Pharao’s own servants by their fear. -/
theorem fearers {Servant : Type} (feared sheltered : Servant → Prop)
    (flee : ∀ s, feared s → sheltered s) (s : Servant) (h : feared s) : sheltered s := flee s h

/-! Exo.9.22 Exo.9.23 Exo.9.24 Exo.9.25 | moses egypt | What does the hail strike?
The hail strikes man and beast, every herb and every tree of the field. Four kinds are struck, and the fire runs with it. -/
theorem hail : ["man", "beast", "herb", "tree"].length = 4 := by decide

/-! Exo.9.27 Exo.9.28 Exo.9.29 Exo.9.30 Exo.9.33 Exo.9.34 Exo.9.35 | moses aaron pharaoh israel | Does Pharao’s confession last?
“I have sinned this time also.” When the hail ceased, he “increased his sin.” A confession made under the plague does not survive its end. -/
theorem confession (plague confesses : Prop) (only : confesses → plague) (ends : ¬ plague) : ¬ confesses :=
  fun c => ends (only c)

/-! Exo.9.31 Exo.9.32 |  | Why were the wheat and spelt not hurt?
“The barley was green, and the flax was now boiled: but the wheat, and other winter corn were not hurt, because they were lateward.” What is late is not hurt. Two crops are struck and two are spared. -/
theorem crops : ["flax", "barley"].length = ["wheat", "winter corn"].length := by decide

/-! Exo.10.1 Exo.10.2 Exo.10.3 Exo.10.5 Exo.10.6 Exo.10.7 Exo.10.8 | moses aaron pharaoh egypt | Do the servants side with Moses?
“How long shall we endure this scandal? let the men go … Dost thou not see that Egypt is undone?” The servants press Pharao before the locusts come. -/
theorem servants : ["servants plead", "Moses called back", "locusts"].idxOf "servants plead" = 0 := by decide

/-! Exo.10.10 Exo.10.11 Exo.10.12 Exo.10.15 | pharaoh moses egypt | Who may go, on Pharao’s word?
“Go ye men only.” The women and children would stay. Men are fewer than all the people, so the offer is less than the demand. -/
theorem menOnly (men others : Nat) (h : 0 < others) : men < men + others := by omega

/-! Exo.10.16 Exo.10.17 Exo.10.18 Exo.10.20 | pharaoh moses aaron | Does the eighth confession change the outcome?
“I have sinned against the Lord your God, and against you … pray.” The Lord hardened Pharao’s heart, and he did not let them go. The locust plague is the eighth. -/
theorem locusts : plagues.idxOf ("locusts", false) = 7 := by decide

/-! Exo.10.21 Exo.10.22 Exo.10.23 | moses israel egypt | How long was the darkness?
“Horrible darkness in all the land of Egypt for three days … wheresoever the children of Israel dwelt there was light.” Three days in which Egypt had no light and Israel did. -/
theorem darkness (day : Nat) (h : day < 3) : day ≤ 2 := by omega

/-! Exo.10.24 Exo.10.26 Exo.10.27 Exo.10.28 Exo.10.29 | moses aaron pharaoh | Will a hoof remain?
Pharao lets the children go but keeps the flocks. Moses answers, “there shall not a hoof remain.” Then Pharao says, “thou shalt die” if he sees him again. The flocks left behind would be none. -/
theorem noHoof (flocks taken : Nat) (h : taken = flocks) : flocks - taken = 0 := by omega

/-! Exo.11.1 Exo.11.3 Exo.11.4 Exo.11.5 Exo.11.6 Exo.11.7 Exo.11.9 Exo.11.10 | moses aaron pharaoh israel egypt | Who is struck in the last plague?
Every firstborn shall die, “from the firstborn of Pharao who sitteth on his throne, even to the first born of the handmaid that is at the mill.” With Israel “there shall not a dog make the least noise.” The tenth plague is the last. -/
theorem lastPlague : plagues.getLast? = some ("firstborn", false) := by decide

/-! Exo.12.1 Exo.12.7 Exo.12.11 Exo.12.13 | moses aaron passover egypt | Where is the blood put?
On “both the side posts, and on the upper door posts.” Three places mark the door, and the Lord passes over where he sees the blood. -/
theorem doorposts : ["side post", "side post", "upper door post"].length = 3 := by decide

/-! Exo.12.14 Exo.12.19 Exo.12.20 Exo.12.24 Exo.12.25 Exo.12.26 | israel | Who is cut off for leaven?
“He that shall eat leavened bread, his soul shall perish … whether he be a stranger or born in the land.” The law makes no distinction of birth. -/
theorem leaven (stranger native : Bool) (cut : Bool → Prop) (h : ∀ b, cut b) : cut stranger ∧ cut native :=
  ⟨h _, h _⟩

/-! Exo.12.28 Exo.12.29 Exo.12.30 Exo.12.31 Exo.12.32 Exo.12.33 Exo.12.34 | moses aaron pharaoh israel egypt | Was any house without its dead?
“There was not a house wherein there lay not one dead.” Every house had at least one. -/
theorem everyHouse {House : Type} (dead : House → Nat) (h : ∀ x, ¬ dead x = 0) (x : House) : 1 ≤ dead x := by
  have := h x; omega

/-! Exo.12.38 Exo.12.41 Exo.12.42 Exo.12.51 | israel egypt | Who went up with them?
“A mixed multitude without number went up also with them.” The company was larger than Israel alone. -/
theorem mixed (israel mixed : Nat) (h : 0 < mixed) : israel < israel + mixed := by omega

/-! Exo.12.43 Exo.12.44 Exo.12.45 Exo.12.47 Exo.12.49 Exo.12.50 | moses aaron israel | Who may eat the Phase?
No foreigner, stranger or hireling may eat; the bought servant eats once circumcised. The same law holds for the native and the proselyte. -/
theorem phase (circumcised mayEat : Prop) (rule : mayEat ↔ circumcised) (h : circumcised) : mayEat :=
  rule.mpr h

/-! Exo.13.1 Exo.13.3 Exo.13.4 Exo.13.6 Exo.13.8 Exo.13.10 | moses abib egypt | How many days of unleavened bread, and which is the feast?
“Seven days shalt thou eat unleavened bread: and on the seventh day shall be the solemnity.” The feast is the last of the seven. -/
theorem seventhDay : (List.range 7).getLast? = some 6 ∧ (List.range 7).length = 7 := by decide

/-! Exo.13.13 Exo.13.14 Exo.13.15 | pharaoh egypt | What happens to an unredeemed firstborn ass?
“The firstborn of an ass thou shalt change for a sheep: and if thou do not redeem it, thou shalt kill it.” Either it is redeemed or it is killed. -/
theorem firstbornAss (redeemed killed : Prop) (rule : ¬ redeemed → killed) : redeemed ∨ killed := by
  by_cases h : redeemed
  · exact Or.inl h
  · exact Or.inr (rule h)

end Bible.ExodusPlagues
