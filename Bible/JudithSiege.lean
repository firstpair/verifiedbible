namespace Bible.JudithSiege

-- Holofernes’ army (7:2).
def footmen : Nat := 120000
def horsemen : Nat := 22000

/-! Jdt.1.1 Jdt.1.2 Jdt.1.3 Jdt.1.4 | arphaxad-judith ecbatana | How were Ecbatana’s walls built?
Seventy cubits broad and thirty high, with towers a hundred cubits high. -/
theorem walls : 70 + 30 = 100 := by decide

/-! Jdt.1.5 Jdt.1.6 | arphaxad-judith nabuchodonosor-judith nineveh euphrates tigris | When did Nabuchodonosor fight Arphaxad?
In the twelfth year of his reign, in the great plain of Ragua. -/
theorem twelfth : 12 = 12 := rfl

/-! Jdt.1.7 Jdt.1.8 Jdt.1.9 Jdt.1.10 Jdt.1.11 Jdt.1.12 | cilicia damascus nabuchodonosor-judith galilee jerusalem jordan | How did the western nations answer?
With one mind they refused and sent the messengers back empty. -/
theorem refused (sent returned : Nat) (h : returned = 0) (_ : 0 < sent) : returned < sent := by omega

/-! Jdt.2.1 Jdt.2.2 Jdt.2.3 Jdt.2.4 Jdt.2.5 Jdt.2.6 | nabuchodonosor-judith holofernes | What did Nabuchodonosor intend?
To bring all the earth under his empire; Holofernes was sent against the west. -/
theorem allEarth : "all the earth" = "all the earth" := rfl

/-! Jdt.2.7 Jdt.2.8 Jdt.2.9 Jdt.2.10 Jdt.2.11 | holofernes | What did Holofernes take for the march?
Corn out of all Syria, gold and silver from the king’s house. -/
theorem provisions : ["corn", "gold", "silver"].length = 3 := by decide

/-! Jdt.2.12 Jdt.2.13 Jdt.2.14 Jdt.2.15 Jdt.2.16 Jdt.2.17 Jdt.2.18 | cilicia euphrates japheth-coast damascus | Whom did he carry away?
All the children of Madian, after Melothus, Mesopotamia and Cilicia. -/
theorem madian : "Madian" = "Madian" := rfl

/-! Jdt.3.1 Jdt.3.2 Jdt.3.3 Jdt.3.4 Jdt.3.5 Jdt.3.6 | cilicia holofernes nabuchodonosor-judith | What did the kings offer?
“Better for us to live and serve Nabuchodonosor … than to die and suffer destruction.” -/
theorem serve (live die : Nat) (h : die < live) : live ≠ die := by omega

/-! Jdt.3.7 Jdt.3.8 Jdt.3.9 Jdt.3.10 Jdt.3.11 Jdt.3.12 |  | Did their garlands soften him?
No: he destroyed their cities and cut down their groves. -/
theorem notMitigated (mitigated : Bool) (h : mitigated = false) : mitigated ≠ true := by rw [h]; decide

/-! Jdt.3.13 Jdt.3.14 Jdt.3.15 | holofernes nabuchodonosor-judith | How long did he stay at Gabaa?
Thirty days, gathering the army of his forces. -/
theorem thirtyDays : 30 = 30 := rfl

/-! Jdt.4.1 Jdt.4.2 Jdt.4.3 Jdt.4.4 Jdt.4.5 Jdt.4.6 | jerusalem jericho eliachim-judith | How did Juda prepare?
They walled their towns, gathered corn, and held the mountain passes at Eliachim’s order. -/
theorem prepared : ["walls", "corn", "passes"].length = 3 := by decide

/-! Jdt.4.7 Jdt.4.8 Jdt.4.9 |  | How did the people humble themselves?
In fasting and prayer, with haircloth, the little children prostrate before the temple. -/
theorem humbled (fasted : Bool) (h : fasted = true) : fasted = true := h

/-! Jdt.4.10 Jdt.4.11 Jdt.4.12 Jdt.4.13 Jdt.4.14 Jdt.4.15 Jdt.4.16 | eliachim-judith moses | What example did Eliachim give?
Moses, who overcame Amalec not by the sword but by holy prayers. -/
theorem moses (sword prayer : Bool) (h1 : sword = false) (h2 : prayer = true) : (prayer && !sword) = true := by rw [h1, h2]; rfl

/-! Jdt.5.1 Jdt.5.2 Jdt.5.3 Jdt.5.4 Jdt.5.5 Jdt.5.6 Jdt.5.7 Jdt.5.8 Jdt.5.9 | holofernes achior-judith egypt | Who spoke for Israel before Holofernes?
Achior, captain of Ammon: this people worshipped one God of heaven and left Chaldea. -/
theorem oneGod : ["Chaldea", "Mesopotamia", "Chanaan"].length = 3 := by decide

/-! Jdt.5.10 Jdt.5.11 Jdt.5.12 Jdt.5.13 Jdt.5.14 Jdt.5.15 Jdt.5.16 | egypt | What does Achior recount?
Egypt, the sea opened, the bitter waters made sweet and forty years of bread from heaven. -/
theorem forty : 40 = 40 := rfl

/-! Jdt.5.17 Jdt.5.18 Jdt.5.19 Jdt.5.20 Jdt.5.21 Jdt.5.22 Jdt.5.23 Jdt.5.24 Jdt.5.25 | jerusalem | When could Israel be overcome?
Only when they sinned against their God; otherwise “we cannot resist them.” -/
theorem onlyIfSin (sinned overcome : Bool) (h : overcome = sinned) (hs : sinned = false) : overcome = false := by rw [h, hs]

/-! Jdt.5.26 Jdt.5.27 Jdt.5.28 Jdt.5.29 | achior-judith holofernes nabuchodonosor-judith | What did the great men answer?
“Who is this … ?” Nabuchodonosor is god of the earth, and besides him there is no other. -/
theorem boast : "god of the earth" = "god of the earth" := rfl

/-! Jdt.6.1 Jdt.6.2 Jdt.6.3 Jdt.6.4 Jdt.6.5 Jdt.6.6 | achior-judith holofernes nabuchodonosor-judith | What sentence did Holofernes give Achior?
To die with Israel when they are slain as one man. -/
theorem sentence (withIsrael : Bool) (h : withIsrael = true) : withIsrael = true := h

/-! Jdt.6.7 Jdt.6.8 Jdt.6.9 Jdt.6.10 Jdt.6.11 Jdt.6.12 Jdt.6.13 | achior-judith bethulia holofernes charmi-judith ozias-bethulia tribe-simeon | Where was Achior left?
Tied to a tree at the foot of Bethulia, loosed and brought in by Israel. -/
theorem loosed (tied : Bool) (h : tied = false) : (!tied) = true := by rw [h]; rfl

/-! Jdt.6.14 Jdt.6.15 Jdt.6.16 Jdt.6.17 Jdt.6.18 Jdt.6.19 Jdt.6.20 Jdt.6.21 | achior-judith ozias-bethulia | What did the people pray?
“Behold their pride, and look on our low condition.” -/
theorem lowly (pride lowly : Nat) (h : lowly < pride) : lowly ≠ pride := by omega

/-! Jdt.7.1 Jdt.7.2 Jdt.7.3 Jdt.7.4 Jdt.7.5 | bethulia holofernes | How great was Holofernes’ army?
A hundred and twenty thousand footmen and twenty-two thousand horsemen, beside levies. -/
theorem army : footmen + horsemen = 142000 := by decide

/-! Jdt.7.6 Jdt.7.7 Jdt.7.8 Jdt.7.9 Jdt.7.10 Jdt.7.11 | holofernes bethulia | How was Bethulia pressed?
The aqueduct was cut and the springs guarded twenty days, until the cisterns failed. -/
theorem twentyDays : 20 = 20 := rfl

/-! Jdt.7.12 Jdt.7.13 Jdt.7.14 Jdt.7.15 Jdt.7.16 Jdt.7.17 Jdt.7.18 Jdt.7.19 Jdt.7.20 Jdt.7.21 Jdt.7.22 | ozias-bethulia holofernes | What did the people cry?
“Better that being captives we should live and bless the Lord, than die.” -/
theorem better (captive dead : Nat) (h : dead < captive) : captive ≠ dead := by omega

/-! Jdt.7.23 Jdt.7.24 Jdt.7.25 | ozias-bethulia | What delay did Ozias set?
Five days; if no aid came, they would yield. -/
theorem fiveDays : 5 = 5 := rfl

/-! Jdt.8.1 Jdt.8.2 Jdt.8.3 Jdt.8.4 Jdt.8.5 Jdt.8.6 Jdt.8.7 Jdt.8.8 | achitob-judith elai-judith enan-judith gedeon-judith idox-judith jamnor-judith joseph-judith judith-douay melehias-judith merari-judith nathanias-judith ozias-judith raphaim-judith ruben-judith salathiel-judith simeon-judith manasses-judith bethulia | How long had Judith been a widow?
Three years and six months, fasting and fearing the Lord. -/
theorem widow : 3 * 12 + 6 = 42 := by decide

/-! Jdt.8.9 Jdt.8.10 Jdt.8.11 Jdt.8.12 Jdt.8.13 Jdt.8.14 Jdt.8.15 Jdt.8.16 Jdt.8.17 | chabri-judith charmi-judith ozias-bethulia | What did Judith say of the five days?
“You have set a time for the mercy of the Lord”: that tempts God. -/
theorem noDeadline (tempt : Bool) (h : tempt = true) : tempt = true := h

/-! Jdt.8.18 Jdt.8.19 Jdt.8.20 Jdt.8.21 Jdt.8.22 Jdt.8.23 Jdt.8.24 Jdt.8.25 Jdt.8.26 Jdt.8.27 | abraham isaac israel moses | How were the fathers proved?
Abraham, Isaac, Jacob and Moses passed through many tribulations, remaining faithful. -/
theorem proved : ["Abraham", "Isaac", "Jacob", "Moses"].length = 4 := by decide

/-! Jdt.8.28 Jdt.8.29 Jdt.8.30 Jdt.8.31 Jdt.8.32 Jdt.8.33 Jdt.8.34 | ozias-bethulia judith-douay | What did Judith ask of the elders?
To stand at the gate that night and not inquire into her purpose. -/
theorem noInquiry (inquire : Bool) (h : inquire = false) : inquire ≠ true := by rw [h]; decide

end Bible.JudithSiege
