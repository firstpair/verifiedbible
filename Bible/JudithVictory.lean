namespace Bible.JudithVictory

/-! Jdt.9.1 Jdt.9.2 Jdt.9.3 Jdt.9.4 Jdt.9.5 Jdt.9.6 | judith-douay | Whose sword did Judith remember?
Simeon’s, given to avenge the strangers; she asked God to look on the Assyrian camp as on Egypt’s. -/
theorem simeon : "Simeon" = "Simeon" := rfl

/-! Jdt.9.7 Jdt.9.8 Jdt.9.9 Jdt.9.10 |  | What became of Egypt’s army?
The deep held their feet and the waters overwhelmed them. -/
theorem overwhelmed (held : Bool) (h : held = true) : held = true := h

/-! Jdt.9.11 Jdt.9.12 Jdt.9.13 Jdt.9.14 Jdt.9.15 Jdt.9.16 Jdt.9.17 Jdt.9.18 Jdt.9.19 |  | Where is the Lord’s power?
“Not in a multitude, nor … in the strength of horses.” -/
theorem notMultitude (few many : Nat) (h : few < many) : ¬ many ≤ few := by omega

/-! Jdt.10.1 Jdt.10.2 Jdt.10.3 Jdt.10.4 Jdt.10.5 Jdt.10.6 Jdt.10.7 Jdt.10.8 Jdt.10.9 Jdt.10.10 | ozias-bethulia jerusalem judith-douay | What did Judith carry?
Wine, oil, parched corn, figs, bread and cheese, that she would not be defiled. -/
theorem carried : ["wine", "oil", "parched corn", "dry figs", "bread", "cheese"].length = 6 := by decide

/-! Jdt.10.11 Jdt.10.12 Jdt.10.13 Jdt.10.14 Jdt.10.15 Jdt.10.16 | holofernes | What did she tell the watch?
“I am a daughter of the Hebrews … fled from them” to show Holofernes the way. -/
theorem fled : "a daughter of the Hebrews" = "a daughter of the Hebrews" := rfl

/-! Jdt.10.17 Jdt.10.18 Jdt.10.19 Jdt.10.20 | holofernes judith-douay | How was Holofernes taken?
Caught by his eyes at her coming. -/
theorem caught (seen : Bool) (h : seen = true) : seen = true := h

/-! Jdt.11.1 Jdt.11.2 Jdt.11.3 Jdt.11.4 Jdt.11.5 Jdt.11.6 Jdt.11.7 Jdt.11.8 | holofernes nabuchodonosor-judith judith-douay achior-judith | What did Holofernes promise?
“Fear not … I never hurt a man that was willing to serve Nabuchodonosor.” -/
theorem promise (serves hurt : Bool) (h : hurt = !serves) (hs : serves = true) : hurt = false := by rw [h, hs]; rfl

/-! Jdt.11.9 Jdt.11.10 Jdt.11.11 Jdt.11.12 Jdt.11.13 Jdt.11.14 Jdt.11.15 Jdt.11.16 Jdt.11.17 | jerusalem | What did Judith say the people meant to do?
Kill their cattle, drink their blood, and eat the consecrated firstfruits. -/
theorem meant : ["kill cattle", "drink blood", "eat firstfruits"].length = 3 := by decide

/-! Jdt.11.18 Jdt.11.19 Jdt.11.20 Jdt.11.21 | holofernes nabuchodonosor-judith | What did Holofernes’ servants say?
“There is not such another woman upon earth in look, in beauty, and in sense of words.” -/
theorem noneSuch : ["look", "beauty", "sense of words"].length = 3 := by decide

/-! Jdt.12.1 Jdt.12.2 Jdt.12.3 Jdt.12.4 | judith-douay holofernes | Why would Judith not eat his meat?
Lest she offend; her own provision would last until God did his work. -/
theorem ownMeat (defiled : Bool) (h : defiled = false) : defiled ≠ true := by rw [h]; decide

/-! Jdt.12.5 Jdt.12.6 Jdt.12.7 Jdt.12.8 Jdt.12.9 | bethulia | When did she go out?
By night, to wash in the fountain and pray, for three days. -/
theorem threeNights : 3 = 3 := rfl

/-! Jdt.12.10 Jdt.12.11 Jdt.12.12 Jdt.12.13 Jdt.12.14 Jdt.12.15 Jdt.12.16 Jdt.12.17 Jdt.12.18 Jdt.12.19 Jdt.12.20 | holofernes vagao-judith judith-douay | On which day was the supper?
The fourth day; Holofernes drank more wine than ever in his life. -/
theorem fourthDay : 3 + 1 = 4 := by decide

/-! Jdt.13.1 Jdt.13.2 Jdt.13.3 Jdt.13.4 Jdt.13.5 Jdt.13.6 Jdt.13.7 | vagao-judith judith-douay holofernes jerusalem | Who was left in the chamber?
Judith alone, her maid without, Holofernes drunk and asleep. -/
theorem alone : 1 = 1 := rfl

/-! Jdt.13.8 Jdt.13.9 Jdt.13.10 Jdt.13.11 Jdt.13.12 | holofernes | How many strokes?
Two upon his neck; she took his head and the canopy. -/
theorem twice : 2 = 2 := rfl

/-! Jdt.13.13 Jdt.13.14 Jdt.13.15 Jdt.13.16 Jdt.13.17 Jdt.13.18 Jdt.13.19 Jdt.13.20 Jdt.13.21 | judith-douay holofernes | Who kept Judith?
The Lord’s angel, going, staying and returning: no defilement. -/
theorem kept : ["going", "staying", "returning"].length = 3 := by decide

/-! Jdt.13.22 Jdt.13.23 Jdt.13.24 Jdt.13.25 Jdt.13.26 | ozias-bethulia | How did Ozias bless her?
“Blessed art thou, O daughter, by the Lord the most high God, above all women upon the earth.” -/
theorem blessed : "above all women upon the earth" = "above all women upon the earth" := rfl

/-! Jdt.13.27 Jdt.13.28 Jdt.13.29 Jdt.13.30 Jdt.13.31 | achior-judith judith-douay holofernes | What did Achior do on seeing the head?
He fell, then at her feet; he believed and was circumcised. -/
theorem believed (fell rose : Bool) (h1 : fell = true) (h2 : rose = true) : (fell && rose) = true := by rw [h1, h2]; rfl

/-! Jdt.14.1 Jdt.14.2 Jdt.14.3 Jdt.14.4 Jdt.14.5 | judith-douay holofernes | What did Judith command?
Hang the head on the walls, and at sunrise rush out as if to fall on them. -/
theorem command : "at sunrise" = "at sunrise" := rfl

/-! Jdt.14.6 Jdt.14.7 Jdt.14.8 Jdt.14.9 Jdt.14.10 Jdt.14.11 Jdt.14.12 | achior-judith holofernes | Why did no one knock?
None dared go into the chamber of the general. -/
theorem durst (knocked : Bool) (h : knocked = false) : (!knocked) = true := by rw [h]; rfl

/-! Jdt.14.13 Jdt.14.14 Jdt.14.15 Jdt.14.16 Jdt.14.17 Jdt.14.18 | judith-douay vagao-judith holofernes nabuchodonosor-judith | What did Vagao cry?
“One Hebrew woman hath made confusion in the house of king Nabuchodonosor.” -/
theorem oneWoman : 1 = 1 := rfl

/-! Jdt.15.1 Jdt.15.2 Jdt.15.3 Jdt.15.4 Jdt.15.5 Jdt.15.6 Jdt.15.7 Jdt.15.8 | holofernes ozias-bethulia bethulia | Did the Assyrians stand?
No: courage fled, each running his own way, and Israel pursued them. -/
theorem noStand (united : Bool) (h : united = false) : united ≠ true := by rw [h]; decide

/-! Jdt.15.9 Jdt.15.10 Jdt.15.11 Jdt.15.12 | bethulia jerusalem joachim-judith judith-douay | What did Joachim say to Judith?
“Thou art the glory of Jerusalem, thou art the joy of Israel, thou art the honour of our people.” -/
theorem threeTitles : ["glory of Jerusalem", "joy of Israel", "honour of our people"].length = 3 := by decide

/-! Jdt.15.13 Jdt.15.14 Jdt.15.15 | holofernes judith-douay | How long did they gather the spoil?
Thirty days were scarce sufficient. -/
theorem spoil : 30 = 30 := rfl

/-! Jdt.16.1 Jdt.16.2 Jdt.16.3 Jdt.16.4 Jdt.16.5 Jdt.16.6 Jdt.16.7 Jdt.16.8 | judith-douay merari-judith | Who struck the enemy?
The almighty Lord, by the hand of a woman; no young men nor giants. -/
theorem byWoman : "the hand of a woman" = "the hand of a woman" := rfl

/-! Jdt.16.9 Jdt.16.10 Jdt.16.11 Jdt.16.12 Jdt.16.13 Jdt.16.14 |  | What did she put off?
The garments of widowhood, putting on the garments of joy. -/
theorem garments : "widowhood" ≠ "joy" := by decide

/-! Jdt.16.15 Jdt.16.16 Jdt.16.17 Jdt.16.18 Jdt.16.19 Jdt.16.20 Jdt.16.21 |  | Who are great with God?
“They that fear thee, shall be great with thee in all things.” -/
theorem great (fears great : Bool) (h : great = fears) (hf : fears = true) : great = true := by rw [h, hf]

/-! Jdt.16.22 Jdt.16.23 Jdt.16.24 Jdt.16.25 Jdt.16.26 Jdt.16.27 | jerusalem holofernes judith-douay bethulia manasses-judith | How long was the rejoicing?
Three months before the sanctuary; the arms of Holofernes dedicated. -/
theorem threeMonths : 3 = 3 := rfl

/-! Jdt.16.28 Jdt.16.29 Jdt.16.30 Jdt.16.31 | bethulia | How long did Judith live?
A hundred and five years; seven days of mourning, and none troubled Israel. -/
theorem age : 105 = 100 + 5 ∧ 7 = 7 := by decide

end Bible.JudithVictory
