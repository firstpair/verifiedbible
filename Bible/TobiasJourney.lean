namespace Bible.TobiasJourney

-- The three nights Raphael prescribed (6:18–22).
def nights : List String := ["the devil driven away", "the society of the patriarchs", "the blessing of children"]

/-! Tob.1.1 Tob.1.2 Tob.1.3 Tob.1.4 Tob.1.5 Tob.1.6 Tob.1.7 Tob.1.8 | galilee tobias tobias-elder shalmaneser tribe-naphtali jeroboam jerusalem | What did Tobias do as a boy?
He went alone to Jerusalem when all went to the golden calves, and gave his tithes, the third-year tithe to strangers. -/
theorem alone (Person : Type) (tobias : Person) (tribe follows : Person → Prop)
    (memberOfTribe : tribe tobias) (separation : ¬follows tobias) :
    ¬(∀ person, tribe person → follows person) := by
  exact fun everyone => separation (everyone tobias memberOfTribe)

/-! Tob.1.9 Tob.1.10 Tob.1.11 Tob.1.12 Tob.1.13 Tob.1.14 Tob.1.15 | anna-tobias nineveh shalmaneser | Why did Tobias find favour with Salmanasar?
He was mindful of the Lord and would not eat the meats of the Gentiles. -/
theorem undefiled (defiled : Bool) (h : defiled = false) : (!defiled) = true := by rw [h]; rfl

/-! Tob.1.16 Tob.1.17 | tobias-elder rages-media gabelus-tob | What was due before any repayment?
Ten talents of silver, on his note of hand. -/
theorem lent (returned balance : Nat) (account : returned + balance = 10)
    (unpaid : returned = 0) : balance = 10 := by
  rw [unpaid, Nat.zero_add] at account
  exact account

/-! Tob.1.18 Tob.1.19 Tob.1.20 Tob.1.21 Tob.1.22 Tob.1.23 Tob.1.24 Tob.1.25 | sennacherib shalmaneser tobias tobias-elder judea | How long was Tobias in hiding?
Forty-five days, until Sennacherib was killed by his own sons. -/
theorem fortyFive : 45 = 5 * 9 := by decide

/-! Tob.2.1 Tob.2.2 Tob.2.3 Tob.2.4 Tob.2.5 Tob.2.6 Tob.2.7 Tob.2.8 Tob.2.9 | tobias tobias-elder amos | What did Tobias fear more than the king?
God, and he buried the dead though once already condemned for it. -/
theorem fearedGod (king god : Nat) (h : king < god) : ¬ god ≤ king := by omega

/-! Tob.2.10 Tob.2.11 Tob.2.12 Tob.2.13 Tob.2.14 | job | Why was the blindness permitted?
That an example of patience might be given to posterity, as of holy Job. -/
theorem patience (blind thankful : Bool) (h1 : blind = true) (h2 : thankful = true) : (blind && thankful) = true := by rw [h1, h2]; rfl

/-! Tob.2.15 Tob.2.16 Tob.2.17 Tob.2.18 Tob.2.19 Tob.2.20 Tob.2.21 Tob.2.22 Tob.2.23 | job tobias tobias-elder anna-tobias | What hope did Tobias answer with?
“We are the children of saints, and look for that life which God will give to those that never change their faith.” -/
theorem hope : "the children of saints" = "the children of saints" := rfl

/-! Tob.3.1 Tob.3.2 Tob.3.3 Tob.3.4 Tob.3.5 Tob.3.6 | tobias tobias-elder | What did Tobias ask in his prayer?
That his spirit be received in peace: “it is better for me to die than to live.” -/
theorem better (die live : Nat) (h : live < die) : live ≠ die := by omega

/-! Tob.3.7 Tob.3.8 Tob.3.9 Tob.3.10 | rages-media raguel-tob sara-raguel asmodeus-tob | What reproach did Sara bear?
Seven husbands killed by the devil Asmodeus. -/
theorem seven : nights.length + 4 = 7 := by decide

/-! Tob.3.11 Tob.3.12 Tob.3.13 Tob.3.14 Tob.3.15 Tob.3.16 Tob.3.17 Tob.3.18 Tob.3.19 Tob.3.20 Tob.3.21 Tob.3.22 Tob.3.23 |  | What did Sara confess before God?
“A husband I consented to take, with thy fear, not with my lust”; after a storm thou makest a calm. -/
theorem calm (storm : Bool) (h : storm = true) : storm = true := h

/-! Tob.3.24 Tob.3.25 | raphael | How many prayers were heard together?
Both, and Raphael was sent to heal them both. -/
theorem both : 1 + 1 = 2 := by decide

/-! Tob.4.1 Tob.4.2 Tob.4.3 Tob.4.4 Tob.4.5 Tob.4.6 | tobias tobias-elder tobias-younger | What first did Tobias charge his son?
Bury me, honour thy mother, bury her by me, and have God in thy mind all thy days. -/
theorem charge : ["bury me", "honour thy mother", "bury her by me"].length = 3 := by decide

/-! Tob.4.7 Tob.4.8 Tob.4.9 Tob.4.10 Tob.4.11 Tob.4.12 |  | How much alms should one give?
“If thou have much give abundantly: if thou have a little, take care even so to bestow willingly a little.” -/
theorem alms (owned give : Nat) (h : give ≤ owned) : give ≤ owned := h

/-! Tob.4.13 Tob.4.14 Tob.4.15 Tob.4.16 Tob.4.17 Tob.4.18 Tob.4.19 Tob.4.20 |  | What is the rule never to break?
“See thou never do to another what thou wouldst hate to have done to thee by another.” -/
theorem golden (doneTo hateDone : Bool) (h : hateDone = true → doneTo = false) (hh : hateDone = true) : doneTo = false := h hh

/-! Tob.4.21 Tob.4.22 Tob.4.23 | gabelus-tob rages-media | What did poverty promise?
“We shall have many good things if we fear God.” -/
theorem goodThings (fear good : Bool) (h : good = fear) (hf : fear = true) : good = true := by rw [h, hf]

/-! Tob.5.1 Tob.5.2 Tob.5.3 Tob.5.4 Tob.5.5 Tob.5.6 Tob.5.7 Tob.5.8 Tob.5.9 | tobias tobias-younger gabelus-tob rages-media | Whom did the son find to guide him?
A beautiful young man standing girded, not knowing he was an angel. -/
theorem guide (known : Bool) (h : known = false) : known ≠ true := by rw [h]; decide

/-! Tob.5.10 Tob.5.11 Tob.5.12 Tob.5.13 Tob.5.14 Tob.5.15 Tob.5.16 Tob.5.17 Tob.5.18 Tob.5.19 Tob.5.20 Tob.5.21 | tobias tobias-younger tobias-elder gabelus-tob rages-media raphael | What name did the angel give?
Azarias son of the great Ananias, promising to bring the son back safe. -/
theorem azarias : "Azarias" ≠ "Raphael" := by decide

/-! Tob.5.22 Tob.5.23 Tob.5.24 Tob.5.25 Tob.5.26 Tob.5.27 Tob.5.28 | tobias tobias-younger tobias-elder | What did Anna say of the money?
“I wish the money had never been”: poverty was riches while they saw their son. -/
theorem riches (son money : Nat) (h : money < son) : money ≠ son := by omega

/-! Tob.6.1 Tob.6.2 Tob.6.3 Tob.6.4 Tob.6.5 Tob.6.6 Tob.6.7 Tob.6.8 Tob.6.9 | tigris tobias tobias-younger rages-media raphael | What was kept from the fish?
The heart, the gall and the liver, for medicine. -/
theorem kept : ["heart", "gall", "liver"].length = 3 := by decide

/-! Tob.6.10 Tob.6.11 Tob.6.12 Tob.6.13 Tob.6.14 Tob.6.15 | tobias tobias-younger raguel-tob sara-raguel | Whom must Tobias marry?
Sara, Raguel’s only daughter, though seven husbands had died. -/
theorem kinsman : "Raguel" = "Raguel" := rfl

/-! Tob.6.16 Tob.6.17 Tob.6.18 Tob.6.19 Tob.6.20 Tob.6.21 Tob.6.22 | raphael abraham | What were the three nights for?
The devil driven away, the society of the patriarchs, and the blessing of children. -/
theorem threeNights : nights.length = 3 := by decide

end Bible.TobiasJourney
