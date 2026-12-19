import Bible.Catalog

namespace Bible.MarkMountain

/-! Mrk.9.1 Mrk.9.2 Mrk.9.3 Mrk.9.4 Mrk.9.5 Mrk.9.6 Mrk.9.7 | peter james john-g2491h jesus moses elijah | How do the three companions differ from the three proposed recipients of tabernacles?
Six days later Jesus takes Peter, James and John up the mountain. His clothes shine like snow. Moses and Elias converse with him. Peter proposes three tabernacles before the voice from the cloud and the return to seeing Jesus alone. Both lists contain three people, but the proposer belongs only to the first. -/
theorem three :
    let climb := [Catalog.peter,Catalog.james,Catalog.«john-g2491h»]
  let tents := [Catalog.jesus,Catalog.moses,Catalog.elijah]
  climb.length = tents.length ∧ tents.Nodup ∧ climb.filter tents.contains = [] ∧ Catalog.peter ∈ climb ∧
  tents.filter (fun x => x != Catalog.moses && x != Catalog.elijah) = [Catalog.jesus] := by
  decide

/-! Mrk.9.8 Mrk.9.9 |  | What can the disciples do while keeping the command on the descent?
The instruction delays telling others until the resurrection. The disciples keep the matter among themselves and discuss the meaning of rising from the dead. Discussion among the witnesses and public disclosure have different audiences. -/
theorem silence (rising discussion : Nat)
    (tell : Nat → Prop)
    (embargo : ∀ t, t < rising → ¬ tell t)
    (early : discussion < rising) : ∃ t, t < rising ∧ ¬ tell t := by
  exact ⟨_,early,embargo _ early⟩

/-! Mrk.9.10 Mrk.9.11 Mrk.9.12 | pharisee elijah | Which part of the question about Elias concerns timing?
The Douay question attributes the teaching about Elias coming first to the Pharisees and scribes. The answer also speaks of him as having come and having suffered. A past arrival followed by mistreatment is compatible with priority over a later event. The order by itself gives no assurance of a welcome. -/
theorem first (teaches : Catalog.Entry → Talmud.Person → Prop)
    (arrives harmed : Talmud.Person → Nat)
    (now later : Nat)
    (reported : teaches Catalog.pharisee Catalog.elijah)
    (past : arrives Catalog.elijah ≤ harmed Catalog.elijah ∧ harmed Catalog.elijah < now)
    (coming : now ≤ later) :
    teaches Catalog.pharisee Catalog.elijah ∧ arrives Catalog.elijah < later ∧ harmed Catalog.elijah < later := by
  grind

/-! Mrk.9.13 Mrk.9.14 Mrk.9.15 Mrk.9.16 Mrk.9.17 Mrk.9.18 Mrk.9.19 | father-after-descent boy-after-descent jesus | What separates the failed request from the renewed approach to Jesus?
Jesus asks about the dispute and the father answers for the boy. The disciples’ inability to help was the outcome of an earlier request. A further command brings the same boy before Jesus. Failure on the first approach therefore does not entail that no further approach occurs. -/
theorem dispute (brought : Talmud.Person → Talmud.Person → Prop)
    (disciplesHelp : Talmud.Person → Prop)
    (before : Talmud.Person → Talmud.Person → Prop)
    (father : brought Catalog.«father-after-descent» Catalog.«boy-after-descent»)
    (failed : ¬ disciplesHelp Catalog.«boy-after-descent»)
    (next : before Catalog.«boy-after-descent» Catalog.jesus) :
    ∃ p, brought Catalog.«father-after-descent» p ∧ ¬ disciplesHelp p ∧ before p Catalog.jesus := by
  exact ⟨_,father,failed,next⟩

/-! Mrk.9.20 Mrk.9.21 Mrk.9.22 Mrk.9.23 | father-after-descent boy-after-descent jesus | Can the father profess belief while asking for help with unbelief?
The father reports danger from fire and water since infancy. After the reply of Jesus he cries out in tears. Model his profession as some trust and his request as a shortfall from a desired measure. The two statements can hold at once. The numbers witness consistency and assign no measured faith to the father. -/
theorem waters (reports : Talmud.Person → Talmud.Person → Prop)
    (asks : Talmud.Person → Talmud.Person → Prop)
    (danger : reports Catalog.«father-after-descent» Catalog.«boy-after-descent»)
    (tears : asks Catalog.«father-after-descent» Catalog.jesus) :
    ∃ p, reports p Catalog.«boy-after-descent» ∧ asks p Catalog.jesus ∧ ∃ trust goal : Nat, 0 < trust ∧ trust < goal := by
  exact ⟨_,danger,tears,1,2,by decide,by decide⟩

/-! Mrk.9.24 Mrk.9.25 Mrk.9.26 | boy-after-descent jesus | Does the crowd’s conclusion when the boy lies still close the account?
The command forbids the spirit to enter again. After the cry and departure many say the boy is dead. The hand of Jesus and the boy rising follow that report. Treating the report as proof he would never rise is inconsistent with the narrated sequence. -/
theorem lift (saidDead rises : Talmud.Person → Nat)
    (lifts : Talmud.Person → Talmud.Person → Nat)
    (reaches : saidDead Catalog.«boy-after-descent» < lifts Catalog.jesus Catalog.«boy-after-descent»)
    (next : lifts Catalog.jesus Catalog.«boy-after-descent» ≤ rises Catalog.«boy-after-descent») :
    ∃ t, saidDead Catalog.«boy-after-descent» < t ∧ t = rises Catalog.«boy-after-descent» := by
  exact ⟨_,Nat.lt_of_lt_of_le reaches next,rfl⟩

/-! Mrk.9.27 Mrk.9.28 |  | What does the answer to the private question require for this kind?
The wording makes prayer and fasting necessary for this kind of departure. Either missing condition rules it out in that model. The answer supplies no converse promising an outcome every time both are present. -/
theorem kind (leaves prayer fasting : Prop)
    (only : leaves → prayer ∧ fasting) : (¬ prayer ∨ ¬ fasting) → ¬ leaves := by
  grind

/-! Mrk.9.29 Mrk.9.30 Mrk.9.31 Mrk.9.32 Mrk.9.33 | galilee capernaum | Which two silences occur on the way and at Capharnaum?
Through Galilee the disciples hear the prediction of death and rising but fear to ask what it means. When asked in the house at Capharnaum, they do not disclose their argument on the road about rank. One silence is failure to ask and the other failure to answer. -/
theorem road (through : Catalog.Entry → Catalog.Entry → Prop)
    (fear dispute asks answers : Prop)
    (way : through Catalog.galilee Catalog.capernaum)
    (first : fear ∧ ¬ asks)
    (second : dispute ∧ ¬ answers) :
    through Catalog.galilee Catalog.capernaum ∧ fear ∧ dispute ∧ ¬ (asks ∨ answers) := by
  grind

/-! Mrk.9.34 Mrk.9.35 Mrk.9.36 |  | Where does receiving a child in the stated name lead?
In response to a contest about who is first, service is extended to all. Jesus embraces a child. Reception in his name counts as receiving him, which in turn counts as receiving the sender. The two steps carry the implication beyond the visible recipient. -/
theorem receive (wantsFirst servesAll receivesChild receivesJesus receivesSender : Prop)
    (rank : wantsFirst → servesAll)
    (child : receivesChild → receivesJesus)
    (sender : receivesJesus → receivesSender) :
    wantsFirst ∧ receivesChild → servesAll ∧ receivesSender := by
  grind

/-! Mrk.9.37 Mrk.9.38 Mrk.9.39 | john-g2491h jesus | Is following John’s group a required test for the man acting in Jesus’ name?
John reports forbidding a man because he does not follow them. Jesus tells the disciples to stop. Taking the man as a case of someone acting without opposition shows why membership in the travelling company is a stronger condition than the test in the reply. -/
theorem outside (forbids corrects : Talmud.Person → Prop)
    (follows against inFavour : Prop)
    (report : forbids Catalog.«john-g2491h» ∧ ¬ follows)
    (answer : corrects Catalog.jesus ∧ ¬ against)
    (test : ¬ against → inFavour) :
    forbids Catalog.«john-g2491h» ∧ corrects Catalog.jesus ∧ inFavour ∧ ¬ follows := by
  grind

/-! Mrk.9.40 Mrk.9.41 | jesus | What distinguishes the two uses of water in adjacent sayings?
A cup offered because the recipients belong to Christ carries a promise of reward. The sea enters a comparison about harming a little one. The first implication requires the stated reason. The second compares outcomes and supplies no permission to harm anyone. -/
theorem cup (becauseOf : Talmud.Person → Prop)
    (givesCup losesReward scandal : Prop)
    (sea harm : Nat)
    (promise : givesCup → becauseOf Catalog.jesus → ¬ losesReward)
    (worse : scandal → sea < harm) :
    (givesCup ∧ losesReward → ¬ becauseOf Catalog.jesus) ∧ (harm ≤ sea → ¬ scandal) := by
  grind

/-! Mrk.9.42 Mrk.9.43 Mrk.9.44 Mrk.9.45 Mrk.9.46 Mrk.9.47 Isa.66.24 |  | How often does the warning from Isaias recur after a different example?
The warnings concerning hand, foot and eye are each followed in this edition by the same line about the worm and fire. Pairing the verses exposes a regular alternation and makes the last repetition follow the eye. The comparison concerns the wording and order of the warnings. -/
theorem refrain :
    let warnings := [("hand",42),("foot",44),("eye",46)]
  let refrains := warnings.map (fun x => x.2 + 1)
  refrains = [43,45,47] ∧ (warnings.map Prod.snd).filter refrains.contains = [] ∧ warnings.getLast? = some ("eye",46) := by
  decide

/-! Mrk.9.48 Mrk.9.49 Lev.2.13 |  | What does the final question about salt leave to the hearers?
The offering is associated with salt. The question asks about restoration after loss of savour. The closing commands join salt in oneself to peace with others. Retaining one alone is insufficient to fulfil the pair of commands. -/
theorem salt (retained peace duty : Prop)
    (commands : duty ↔ retained ∧ peace) :
    (retained ∧ ¬ duty ↔ retained ∧ ¬ peace) ∧ (peace ∧ ¬ duty ↔ peace ∧ ¬ retained) := by
  grind

end Bible.MarkMountain
