namespace Bible.SeparationAndPriesthood

/-! Lev.20.1 Lev.20.2 | moses molech | Does the penalty for giving one’s seed to Moloch depend on being born in Israel?
The rule names any man of the children of Israel or of the strangers who dwell in Israel. A stranger who commits the act is therefore within the penalty without any appeal to descent. -/
theorem stranger (israelite strangerDwelling gives stoned : Prop)
    (rule : israelite ∨ strangerDwelling → gives → stoned)
    (resident : strangerDwelling) : gives → stoned :=
  rule (.inr resident)

/-! Lev.20.4 Lev.20.5 | molech | Does the people’s neglect let the offender escape?
The verse expects the people of the land to kill the man. If they neglect it and let him alone, the Lord sets his face against him and cuts him off. Under these premises their neglect changes who acts, not whether the offender is punished. -/
theorem neglect (peopleKill cutOff : Prop)
    (sanction : peopleKill ∨ cutOff) (letAlone : ¬ peopleKill) : cutOff :=
  sanction.resolve_left letAlone

/-! Lev.20.6 Lev.20.27 |  | Are the one who consults and the one who divines treated alike?
Verse 6 addresses the soul that goes after magicians and soothsayers and threatens destruction from among the people. Verse 27 addresses the man or woman with a divining spirit and commands stoning. Each role leads to its own stated consequence. -/
theorem diviners (consults divines destroyed stoned : Prop)
    (seeker : consults → destroyed) (medium : divines → stoned) :
    consults ∨ divines → destroyed ∨ stoned :=
  fun who => who.elim (fun c => .inl (seeker c)) (fun d => .inr (medium d))

/-! Lev.20.7 Lev.20.8 Lev.20.26 |  | Is holiness the people’s task or the Lord’s work?
The people are told to sanctify themselves, and the Lord says he sanctifies them. Given the Lord’s part, the joint description reduces to the people’s own sanctification. -/
theorem sanctify (themselves byTheLord : Prop) (lord : byTheLord) :
    (themselves ∧ byTheLord) ↔ themselves :=
  ⟨And.left, fun own => ⟨own, lord⟩⟩

/-! Lev.20.9 |  | Must he curse both parents?
Douay first says “his father, or mother” and then repeats “his father, and mother.” With the first wording as the rule, cursing either parent incurs the penalty. -/
theorem curse (father mother death : Prop) (rule : father ∨ mother → death) :
    (father → death) ∧ (mother → death) :=
  ⟨fun f => rule (.inl f), fun m => rule (.inr m)⟩

/-! Lev.20.11 Lev.20.12 Lev.20.13 Lev.20.14 |  | How many people does the penalty in verse 14 name?
Verses 11–13 say that both shall die. Verse 14 says he shall be burnt “with them,” the daughter and her mother. The list counts three people where the preceding verses name two. -/
theorem three : ["man", "daughter", "mother"].length = ["man", "woman"].length + 1 := rfl

/-! Lev.20.15 Lev.20.16 |  | Is the beast killed whether a man or a woman sinned?
Verse 15 orders the beast killed with the man and verse 16 the beast with the woman. Either case therefore requires killing the beast. -/
theorem beast (man woman beastKilled : Prop)
    (withMan : man → beastKilled) (withWoman : woman → beastKilled) :
    man ∨ woman → beastKilled :=
  fun who => who.elim withMan withWoman

/-! Lev.20.19 Lev.20.20 Lev.20.21 |  | Where does Leviticus 20 attach childlessness?
Verse 19 forbids both aunts and says that both shall bear their iniquity. The penalty of dying childless is attached to the uncle’s wife and the brother’s wife. These are ties through marriage. -/
theorem childless {Person : Type} (unclesWife brothersWife marriageTie dieChildless : Person → Prop)
    (uncle : ∀ p, unclesWife p → dieChildless p ∧ marriageTie p)
    (brother : ∀ p, brothersWife p → dieChildless p ∧ marriageTie p) :
    ∀ p, unclesWife p ∨ brothersWife p → dieChildless p ∧ marriageTie p :=
  fun p which => which.elim (uncle p) (brother p)

/-! Lev.20.22 Lev.20.23 |  | Why does Douay say the land will vomit “you also”?
The nations are cast out because they did these things. Israel is warned that failing to keep the laws amounts to the same conduct. The same consequence then follows for them. -/
theorem vomit (keep didThese castOut : Prop)
    (nations : didThese → castOut) (sameConduct : ¬ keep → didThese) : ¬ keep → castOut :=
  fun failed => nations (sameConduct failed)

/-! Lev.20.24 Lev.20.25 Lev.20.26 |  | What does “therefore” connect in verse 25?
The Lord has separated the people from others to be his own. Verse 25 draws the conclusion that they too shall separate clean from unclean. The premise of verse 24 supplies the conclusion of verse 25. -/
theorem separate (separatedByLord distinguish : Prop)
    (therefore : separatedByLord → distinguish) (given : separatedByLord) : distinguish :=
  therefore given

/-! Lev.21.1 Lev.21.2 Lev.21.3 Lev.21.4 | aaron moses | Does the permission for a sister extend to a married sister?
The priest may become unclean for near kin, and for a sister only when she is a maiden without a husband. Not even the prince of his people is included. A married sister outside the listed near kin therefore remains excluded. -/
theorem sister {Person : Type} (allowed near sister maiden : Person → Prop)
    (rule : ∀ p, allowed p ↔ near p ∨ (sister p ∧ maiden p))
    (s : Person) (notNear : ¬ near s) (married : ¬ maiden s) : ¬ allowed s :=
  fun ok => ((rule s).1 ok).elim notNear (fun h => married h.2)

/-! Lev.21.5 Lev.21.6 |  | What follows from the priests’ offering of the bread of their God?
Verse 6 gives the reason: because they offer, they shall be holy. Holiness here excludes shaving the head and the beard and cutting the flesh. All three prohibitions follow from the offering service. -/
theorem holyPriests (offer holy shaveHead shaveBeard cut : Prop)
    (therefore : offer → holy) (marks : holy → ¬ shaveHead ∧ ¬ shaveBeard ∧ ¬ cut)
    (serving : offer) : ¬ shaveHead ∧ ¬ shaveBeard ∧ ¬ cut :=
  marks (therefore serving)

/-! Lev.21.2 Lev.21.11 |  | Does the high priest inherit the ordinary priest’s permission for his father?
An ordinary priest may become unclean for his father. The high priest may not, even for his father or his mother. The ordinary permission does not carry over to the high priest. -/
theorem father (ordinary high : Prop) (forFather : ordinary) (notEven : ¬ high) :
    ¬ (ordinary → high) :=
  fun carry => notEven (carry forFather)

/-! Lev.21.13 Lev.21.14 Lev.21.15 |  | Which wife is allowed to the high priest?
He takes a virgin of his own people. A widow, a divorced woman, a defiled woman or a harlot is excluded, so that he does not profane his seed. The model takes the widow and the divorced woman, who each fail the virginity requirement. -/
theorem wife (virgin ownPeople widow divorced : Prop)
    (allowed : Prop) (rule : allowed ↔ virgin ∧ ownPeople)
    (widowed : widow → ¬ virgin) (putAway : divorced → ¬ virgin) :
    widow ∨ divorced → ¬ allowed :=
  fun case ok => case.elim (fun w => widowed w ((rule.1 ok).1)) (fun d => putAway d ((rule.1 ok).1))

/-! Lev.21.16 Lev.21.17 Lev.21.18 Lev.21.19 Lev.21.20 | aaron moses | Does a single listed defect suffice?
The list continues one condition at a time: blind, lame, nose, broken foot or hand, crookback and the rest. Any one listed defect counts as a blemish. A broken hand alone therefore bars him from offering bread. -/
theorem blemish (blind lame brokenHand other blemished offers : Prop)
    (list : blind ∨ lame ∨ brokenHand ∨ other → blemished)
    (bar : blemished → ¬ offers) (hand : brokenHand) : ¬ offers :=
  bar (list (.inr (.inr (.inl hand))))

/-! Lev.21.21 Lev.21.22 Lev.21.23 Lev.21.24 | aaron moses | Does a blemish remove a priest from his share?
The blemished priest may not approach the altar or go within the veil, yet he eats the bread of the sanctuary. Moses tells this to Aaron, his sons and all Israel. A blemished son of Aaron eats while still barred from approach, so eating does not imply permission to approach. -/
theorem share (seed blemished eats approaches : Prop)
    (priestly : seed → eats) (barred : blemished → ¬ approaches)
    (son : seed) (defect : blemished) :
    eats ∧ ¬ approaches ∧ ¬ (eats → approaches) :=
  ⟨priestly son, barred defect, fun h => barred defect (h (priestly son))⟩

end Bible.SeparationAndPriesthood
