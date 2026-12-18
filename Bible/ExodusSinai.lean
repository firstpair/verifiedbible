namespace Bible.ExodusSinai

/-! Exo.16.1 Exo.16.2 Exo.16.3 | israel elim sin sinai moses aaron egypt | When do they reach the desert of Sin?
“The fifteenth day of the second month” after leaving Egypt. They left on the fifteenth of the first month, so a month has passed. They murmur that they ate bread to the full in Egypt. -/
theorem oneMonth : (2 - 1, 15 - 15) = (1, 0) := by decide

/-! Exo.16.6 Exo.16.7 Exo.16.8 Exo.16.9 Exo.16.10 Exo.16.11 Exo.16.12 | moses aaron israel egypt | Against whom do they murmur?
Moses says, “What are we, that you mutter against us? … your murmuring is not against us, but against the Lord.” If the murmuring is against God and Moses is only his messenger, it is not against Moses. -/
theorem murmuring (againstMoses againstGod : Prop) (h : againstGod) (only : againstGod → ¬ againstMoses) : ¬ againstMoses :=
  only h

/-! Exo.16.13 Exo.16.14 Exo.16.15 Exo.16.31 | moses israel | When do the quails and the manna come?
“In the evening … quails coming up, covered the camp: and in the morning, a dew lay round about.” Flesh in the evening and bread in the morning. They called it “Manhu,” “What is this.” -/
theorem eveningMorning : ["evening: quails", "morning: manna"].length = 2 := by decide

/-! Exo.16.16 Exo.16.17 Exo.16.18 | moses israel | Did anyone gather more than his gomor?
They gathered, “one more, another less,” and measured by the gomor: “neither had he more that had gathered more: nor did he find less that had provided less.” Whatever each gathered, each had one gomor. -/
theorem gomor {Man : Type} (gathered had : Man → Nat) (measure : ∀ m, had m = 1) (a b : Man) (_more : gathered b < gathered a) :
    had a = had b := by rw [measure a, measure b]

/-! Exo.16.19 Exo.16.20 Exo.16.23 Exo.16.24 Exo.16.25 Exo.16.27 Exo.16.28 Exo.16.30 | moses israel | When does the kept manna rot?
Manna kept until morning “began to be full of worms,” but kept for the sabbath “it did not putrify.” On the seventh day those who went out “found none.” Numbering the days from zero, kept manna rots except when kept from the sixth day into the sabbath. -/
theorem rots (rotted : Nat → Prop) (rule : ∀ d, rotted d ↔ d % 7 ≠ 6) : ¬ rotted 6 ∧ rotted 5 := by
  rw [rule, rule]; decide

/-! Exo.16.32 Exo.16.33 Exo.16.34 Exo.16.36 | moses aaron | How much manna is laid up?
“Fill a gomor of it … Now a gomor is the tenth part of an ephi.” Ten gomors make an ephi. -/
theorem ephi (ephi gomor : Nat) (h : ephi = 10 * gomor) : gomor * 10 = ephi := by omega

/-! Exo.17.8 Exo.17.9 Exo.17.10 Exo.17.13 Exo.17.15 | amalek rephidim moses joshua aaron hur israel | Who fights and who stands on the hill?
Josue chooses men and fights Amalec, while “Moses, and Aaron, and Hur went up upon the top of the hill.” One commands below and three stand above. Moses builds an altar, “The Lord my exaltation.” -/
theorem hill : ["Moses", "Aaron", "Hur"].length = 3 ∧ "Josue" ∉ ["Moses", "Aaron", "Hur"] := by decide

/-! Exo.18.1 Exo.18.2 Exo.18.3 Exo.18.4 Exo.18.5 Exo.18.6 Exo.18.7 | jethro moses zipporah gershom eliezer midian pharaoh israel | Whom does Jethro bring to Moses?
Jethro brings “Sephora the wife of Moses … And her two sons,” Gersam and Eliezer. Three come with him. -/
theorem family : ["Sephora", "Gersam", "Eliezer"].length = 3 := by decide

/-! Exo.18.8 Exo.18.9 Exo.18.10 | jethro moses pharaoh egypt israel | Why does Jethro bless the Lord?
Moses told him all that the Lord had done. “Jethro rejoiced … Blessed is the Lord, who hath delivered you.” His blessing follows Moses’ account. -/
theorem blessing : ["Moses tells", "Jethro rejoices", "Jethro blesses"].idxOf "Moses tells" = 0 := by decide

/-! Exo.18.13 Exo.18.14 Exo.18.15 Exo.18.16 Exo.18.17 Exo.18.19 Exo.18.24 Exo.18.25 Exo.18.27 | moses jethro israel | How many rulers does each thousand need?
Moses judged alone “from morning until night.” Jethro says, “The thing thou dost is not good.” Moses appoints rulers over thousands, hundreds, fifties and tens. For each thousand there are ten rulers of hundreds, twenty of fifties and a hundred of tens. -/
theorem rulers : 1000 / 100 = 10 ∧ 1000 / 50 = 20 ∧ 1000 / 10 = 100 ∧ 1 + 10 + 20 + 100 = 131 := by decide

/-! Exo.19.1 Exo.19.2 Exo.19.4 Exo.19.5 Exo.19.7 | israel moses sinai rephidim egypt | When do they come to Sinai?
“In the third month of the departure of Israel out of the land of Egypt.” They came from Raphidim. If they keep the covenant they shall be his peculiar possession. -/
theorem thirdMonth (keep possession : Prop) (promise : keep → possession) (h : keep) : possession := promise h

/-! Exo.19.11 Exo.19.12 Exo.19.14 Exo.19.15 Exo.19.16 Exo.19.18 | moses sinai | On which day does the Lord come down?
“Be ready against the third day: for on the third day the Lord will come down.” The people are sanctified for two days and the third is the day. -/
theorem thirdDay : (List.range 3).getLast? = some 2 := by decide

/-! Exo.19.20 Exo.19.21 Exo.19.22 Exo.19.23 Exo.19.24 Exo.19.25 | moses aaron sinai | Who may come up the mount?
“Thou shalt come up, thou and Aaron with thee: but let not the priests and the people pass the limits.” Two go up and the rest stay below. -/
theorem limits : ["Moses", "Aaron"].length = 2 ∧ "priests" ∉ ["Moses", "Aaron"] := by decide

-- The commandments of the second table, Exodus 20:13–17.
def secondTable : List String := ["kill", "adultery", "steal", "false witness", "covet"]

/-! Exo.20.1 Exo.20.2 Exo.20.3 Exo.20.6 Exo.20.7 Exo.20.13 Exo.20.14 Exo.20.15 Exo.20.16 Exo.20.17 | egypt | How many prohibitions close the decalogue?
“Thou shalt not kill … commit adultery … steal … bear false witness … covet.” Five short prohibitions in a row, all distinct. The coveting covers house, wife, servant, handmaid, ox, ass and any thing that is his, seven objects. -/
theorem decalogue :
    secondTable.length = 5 ∧ secondTable.Nodup ∧
      ["house", "wife", "servant", "handmaid", "ox", "ass", "any thing"].length = 7 := by decide

/-! Exo.20.18 Exo.20.19 Exo.20.20 Exo.20.21 Exo.20.22 | moses israel | Why do the people stand afar off?
“Let not the Lord speak to us, lest we die.” Moses says, “Fear not.” But “the people stood afar off” while Moses went to the dark cloud. -/
theorem afarOff (fear standsOff : Prop) (h : fear → standsOff) (f : fear) : standsOff := h f

/-! Exo.20.25 Exo.20.26 |  | What defiles an altar of stone?
“If thou lift up a tool upon it, it shall be defiled.” An altar built with a tool is defiled. One built without a tool is not defiled by that cause. -/
theorem altar (tool defiled : Prop) (rule : tool → defiled) (h : tool) : defiled := rule h

/-! Exo.21.9 Exo.21.15 Exo.21.16 Exo.21.17 Exo.21.20 |  | Which offences against parents bring death?
“He that striketh his father or mother … He that curseth his father, or mother, shall die.” Striking and cursing, of either parent, make four cases. The stealer of a man also dies. -/
theorem parents : (["strike", "curse"].flatMap (fun a => ["father", "mother"].map (a, ·))).length = 4 := by decide

/-! Exo.21.26 Exo.21.27 |  | Does a tooth free a servant as an eye does?
For an eye put out he shall let them go free, and for a tooth “in like manner.” The greater and the lesser injury free alike. -/
theorem eyeTooth (free : String → Prop) (eye : free "eye") (tooth : free "tooth") : free "eye" ∧ free "tooth" :=
  ⟨eye, tooth⟩

/-! Exo.22.6 |  | Who pays for the fire?
“He that kindled the fire shall make good the loss.” The loss is paid in full: what is owed equals what was lost. -/
theorem fire (loss paid : Nat) (h : paid = loss) : loss - paid = 0 := by omega

/-! Exo.22.10 Exo.22.12 Exo.22.13 Exo.22.14 Exo.22.15 |  | When does a borrower pay?
A borrower pays if the beast is hurt or dies “the owner not being present.” If the owner is present he does not. -/
theorem borrower (present pays : Prop) (r1 : ¬ present → pays) (r2 : present → ¬ pays) : pays ↔ ¬ present :=
  ⟨fun p h => r2 h p, r1⟩

/-! Exo.22.20 Exo.22.21 Exo.22.22 Exo.22.23 Exo.22.24 Exo.22.27 | egypt | Who will hear the widow’s cry?
“If you hurt them they will cry out to me, and I will hear their cry … your wives shall be widows.” The punishment matches the offence: who makes widows will have widows. -/
theorem widows (hurt cry heard : Prop) (c : hurt → cry) (h : cry → heard) (x : hurt) : heard := h (c x)

/-! Exo.22.30 |  | When is the firstborn given?
“Seven days let it be with its dam, the eighth day thou shalt give it to me.” The giving day comes after the seven. -/
theorem eighth : 7 < 8 ∧ 7 + 1 = 8 := by decide

/-! Exo.23.6 Exo.23.8 Exo.23.9 Exo.23.10 Exo.23.11 | egypt | How is the land’s seven-year cycle divided?
“Six years thou shalt sow … But the seventh year thou shalt let it alone.” Six sown and one rested make seven. -/
theorem sabbatical : 6 + 1 = 7 ∧ 6 / 1 = 6 := by decide

/-! Exo.23.14 Exo.23.16 |  | How many feasts each year?
“Three times every year you shall celebrate feasts”: unleavened bread, the harvest and the ingathering. -/
theorem threeFeasts : ["unleavened bread", "harvest", "ingathering"].length = 3 := by decide

/-! Exo.23.20 Exo.23.22 Exo.23.23 Exo.23.24 Exo.23.27 Exo.23.28 Exo.23.29 Exo.23.30 Exo.23.32 Exo.23.33 | amorites hethite perizzites canaan hivites jebusites | Why not drive them out in one year?
“Lest the land be brought into a wilderness … By little and little I will drive them out.” The hornets drive out three peoples by name, of the six. -/
theorem littleByLittle :
    ["Hevite", "Chanaanite", "Hethite"].all (fun p => ["Amorrhite", "Hethite", "Pherezite", "Chanaanite", "Hevite", "Jebusite"].contains p) = true := by
  decide

/-! Exo.24.2 Exo.24.3 Exo.24.4 Exo.24.6 Exo.24.7 | moses israel | How was the blood divided?
“Moses took half of the blood, and put it into bowls: and the rest he poured upon the altar.” Two equal halves. He built twelve titles for the twelve tribes. -/
theorem halfBlood (blood : Nat) (h : blood % 2 = 0) : blood / 2 + blood / 2 = blood := by omega

/-! Exo.24.9 Exo.24.12 Exo.24.13 Exo.24.15 Exo.24.16 Exo.24.17 Exo.24.18 | moses aaron nadab abihu joshua israel sinai | How long was Moses on the mount?
The cloud covered Sinai six days, “and the seventh day he called him.” He was there “forty days, and forty nights.” -/
theorem fortyDays : 6 + 1 = 7 ∧ 40 + 40 = 80 := by decide

end Bible.ExodusSinai
