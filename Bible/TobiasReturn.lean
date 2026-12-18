namespace Bible.TobiasReturn

-- The elder Tobias’ ages: blind at fifty-six, healed at sixty, then forty-two years (14:1–3).
def blindAt : Nat := 56
def healedAt : Nat := 60
def livedAfter : Nat := 42

/-! Tob.7.1 Tob.7.2 Tob.7.3 Tob.7.4 Tob.7.5 Tob.7.6 Tob.7.7 Tob.7.8 | raguel-tob anna-raguel tobias tobias-younger nineveh tribe-naphtali tobias-elder sara-raguel | How did Raguel know the young man?
He looked like his kinsman Tobias; told who he was, Raguel wept on his neck. -/
theorem like : "like my cousin" = "like my cousin" := rfl

/-! Tob.7.9 Tob.7.10 Tob.7.11 Tob.7.12 Tob.7.13 Tob.7.14 Tob.7.15 | raguel-tob sara-raguel tobias tobias-younger moses abraham isaac israel | What did the angel tell Raguel?
“To him who feareth God is thy daughter due to be his wife.” -/
theorem due (fears due : Bool) (h : due = fears) (hf : fears = true) : due = true := by rw [h, hf]

/-! Tob.7.16 Tob.7.17 Tob.7.18 Tob.7.19 Tob.7.20 | anna-raguel raguel-tob sara-raguel | How was the marriage made?
With a writing, and blessing God. -/
theorem writing : "a writing of the marriage" = "a writing of the marriage" := rfl

/-! Tob.8.1 Tob.8.2 Tob.8.3 | tobias tobias-younger raphael | Where was the devil bound?
In the desert of upper Egypt. -/
theorem bound : "upper Egypt" = "upper Egypt" := rfl

/-! Tob.8.4 Tob.8.5 Tob.8.6 Tob.8.7 Tob.8.8 Tob.8.9 Tob.8.10 | sara-raguel tobias tobias-younger adam eve | Why did Tobias take Sara?
“Not for fleshly lust … but only for the love of posterity.” -/
theorem posterity (lust : Bool) (h : lust = false) : (!lust) = true := by rw [h]; rfl

/-! Tob.8.11 Tob.8.12 Tob.8.13 Tob.8.14 Tob.8.15 Tob.8.16 Tob.8.17 Tob.8.18 Tob.8.19 Tob.8.20 | raguel-tob anna-raguel | What was the grave for?
Raguel dug it lest Tobias die like the seven; finding them safe, he had it filled. -/
theorem filled (dead : Bool) (h : dead = false) : dead ≠ true := by rw [h]; decide

/-! Tob.8.21 Tob.8.22 Tob.8.23 Tob.8.24 | raguel-tob tobias tobias-younger | How much did Raguel give?
Half of all he had, the other half after their deaths. -/
theorem half (all : Nat) (h : all % 2 = 0) : all / 2 + all / 2 = all := by omega

/-! Tob.9.1 Tob.9.2 Tob.9.3 Tob.9.4 Tob.9.5 | raphael tobias tobias-younger gabelus-tob rages-media raguel-tob | Why did Tobias send Raphael ahead?
His father was counting the days. -/
theorem counting (days : Nat) (h : 0 < days) : days ≠ 0 := by omega

/-! Tob.9.6 Tob.9.7 Tob.9.8 Tob.9.9 Tob.9.10 Tob.9.11 Tob.9.12 | gabelus-tob rages-media raguel-tob raphael tobias tobias-elder tobias-younger | What did Raphael bring back?
Gabelus and all the money, with four servants and two camels. -/
theorem errand : 4 + 2 = 6 := by decide

/-! Tob.10.1 Tob.10.2 Tob.10.3 Tob.10.4 Tob.10.5 Tob.10.6 Tob.10.7 | tobias tobias-elder tobias-younger gabelus-tob anna-tobias | How did Anna wait?
Daily running out and looking round the ways, refusing comfort. -/
theorem waiting (comforted : Bool) (h : comforted = false) : (!comforted) = true := by rw [h]; rfl

/-! Tob.10.8 Tob.10.9 Tob.10.10 Tob.10.11 Tob.10.12 Tob.10.13 | raguel-tob tobias tobias-elder tobias-younger sara-raguel | What did Sara’s parents charge her?
Honour thy father and mother in law, love thy husband, rule the family, govern the house. -/
theorem charge : ["honour", "love", "rule", "govern"].length = 4 := by decide

/-! Tob.11.1 Tob.11.2 Tob.11.3 Tob.11.4 Tob.11.5 Tob.11.6 Tob.11.7 Tob.11.8 | nineveh tobias tobias-younger raphael anna-tobias | Where did they part from the household?
At Charan, midway to Ninive; Tobias went ahead with the gall. -/
theorem midway (whole : Nat) (h : whole % 2 = 0) : 2 * (whole / 2) = whole := by omega

/-! Tob.11.9 Tob.11.10 Tob.11.11 Tob.11.12 Tob.11.13 Tob.11.14 Tob.11.15 Tob.11.16 | tobias tobias-younger | How was the father healed?
The gall anointed; after half an hour a white skin came off like an egg’s. -/
theorem healed (sees : Bool) (h : sees = true) : sees = true := h

/-! Tob.11.17 Tob.11.18 Tob.11.19 Tob.11.20 Tob.11.21 | tobias tobias-elder gabelus-tob sara-raguel achior-tob nabath-tob | How long did the wedding feast last at home?
Seven days, after Sara arrived seven days later. -/
theorem sevenDays : 7 + 7 = 14 := by decide

/-! Tob.12.1 Tob.12.2 Tob.12.3 Tob.12.4 Tob.12.5 | tobias tobias-elder tobias-younger gabelus-tob | What wage was offered the guide?
One half of all that had been brought. -/
theorem wage (brought : Nat) : brought / 2 ≤ brought := Nat.div_le_self _ _

/-! Tob.12.6 Tob.12.7 Tob.12.8 Tob.12.9 Tob.12.10 Tob.12.11 |  | What is better than treasures of gold?
Prayer with fasting and alms, for alms delivereth from death. -/
theorem better : ["prayer", "fasting", "alms"].length = 3 := by decide

/-! Tob.12.12 Tob.12.13 Tob.12.14 Tob.12.15 | sara-raguel raphael | Who was the guide?
Raphael, one of the seven who stand before the Lord. -/
theorem raphael : "Raphael" ≠ "Azarias" := by decide

/-! Tob.12.16 Tob.12.17 Tob.12.18 Tob.12.19 Tob.12.20 Tob.12.21 Tob.12.22 |  | How long did they lie prostrate?
Three hours, blessing God. -/
theorem threeHours : 3 = 3 := rfl

/-! Tob.13.1 Tob.13.2 Tob.13.3 Tob.13.4 Tob.13.5 Tob.13.6 Tob.13.7 Tob.13.8 Tob.13.9 Tob.13.10 | tobias tobias-elder | Why were they scattered among the Gentiles?
That they might declare his wonderful works where he is not known. -/
theorem scattered (known : Bool) (h : known = false) : (!known) = true := by rw [h]; rfl

/-! Tob.13.11 Tob.13.12 Tob.13.13 Tob.13.14 Tob.13.15 Tob.13.16 Tob.13.17 Tob.13.18 | jerusalem | What is foretold to Jerusalem?
She shall shine with glorious light, and nations from afar shall bring gifts. -/
theorem nations : "from afar" = "from afar" := rfl

/-! Tob.13.19 Tob.13.20 Tob.13.21 Tob.13.22 Tob.13.23 | jerusalem | Of what shall the gates be built?
Of sapphire and emerald, the walls of precious stones, the streets of white stones with Alleluia. -/
theorem gates : ["sapphire", "emerald"].length = 2 := by decide

/-! Tob.14.1 Tob.14.2 Tob.14.3 Tob.14.4 | tobias tobias-elder nineveh | How old was the elder Tobias at his death?
A hundred and two: blind at fifty-six, healed at sixty, then forty-two more years. -/
theorem age : healedAt + livedAfter = 102 ∧ healedAt - blindAt = 4 := by decide

/-! Tob.14.5 Tob.14.6 Tob.14.7 Tob.14.8 Tob.14.9 Tob.14.10 Tob.14.11 Tob.14.12 Tob.14.13 | tobias tobias-younger nineveh jerusalem | Why leave Ninive?
Its destruction was at hand, for its iniquity. -/
theorem leave (iniquity stays : Bool) (h : stays = !iniquity) (hi : iniquity = true) : stays = false := by rw [h, hi]; rfl

/-! Tob.14.14 Tob.14.15 Tob.14.16 Tob.14.17 | nineveh tobias tobias-younger raguel-tob | How long did the younger Tobias live?
Ninety-nine years, and his generation continued in good life. -/
theorem younger : 99 < healedAt + livedAfter := by decide

end Bible.TobiasReturn
