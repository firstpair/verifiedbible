namespace Bible.FeastsAndVows

/-! Lev.23.1 Lev.23.3 Lev.26.2 | moses | Does the sabbath rest depend on being at the sanctuary?
The seventh day is “the sabbath of the Lord in all your habitations.” Chapter 26 again joins the sabbaths to reverence for the sanctuary. If the prohibition holds in every dwelling, it holds wherever a person lives. -/
theorem habitations {Place : Type} (sabbath : Prop) (work : Place → Prop)
    (rule : sabbath → ∀ p, ¬ work p) (day : sabbath) (home : Place) : ¬ work home :=
  rule day home

/-! Lev.23.4 Lev.23.5 Lev.23.6 Lev.23.7 Lev.23.8 |  | On which date is the seventh day of unleavened bread?
The phase is on the fourteenth at evening and the unleavened bread begins on the fifteenth for seven days. The first day and the seventh are solemn. Counting seven days from the fifteenth ends on the twenty-first. -/
theorem unleavened : ((List.range 7).map (· + 15)).getLast? = some 21 := rfl

/-! Lev.23.9 Lev.23.10 Lev.23.11 Lev.23.12 Lev.23.13 | moses | What accompanies the sheaf?
On the day the sheaf is consecrated a lamb is killed for a holocaust. The lamb comes with flour tempered with oil and with wine. Once the sheaf is offered, all three follow. -/
theorem sheaf (sheafOffered lamb flour wine : Prop)
    (sameDay : sheafOffered → lamb) (libations : lamb → flour ∧ wine) :
    sheafOffered → lamb ∧ flour ∧ wine :=
  fun s => ⟨sameDay s, libations (sameDay s)⟩

/-! Lev.23.15 Lev.23.16 |  | How do seven weeks become fifty days?
The count runs “unto the morrow after the seventh week be expired, that is to say, fifty days.” Seven full weeks and the following day give fifty. -/
theorem fifty : 7 * 7 + 1 = 50 := rfl

/-! Lev.23.17 Lev.23.20 Lev.2.11 |  | Are the firstfruit loaves an exception to unleavened offerings?
Leviticus 2 forbids leaven in offerings burnt to the Lord. The two loaves of the firstfruits are “of two tenths of flour leavened.” The priest lifts them up, and they fall to his use. The loaves show that not every offering brought to the Lord is unleavened. -/
theorem leavened {Offering : Type} (isLeavened : Offering → Prop) (loaves : Offering)
    (firstfruits : isLeavened loaves) : ¬ ∀ o, ¬ isLeavened o :=
  fun none => none loaves firstfruits

/-! Lev.23.18 Lev.23.19 |  | How many animals accompany the new loaves?
Seven lambs, a calf and two rams make the holocaust. A buck goat for sin and two lambs for peace offerings are added. -/
theorem animals : (7 + 1 + 2) + (1 + 2) = 13 := rfl

/-! Lev.23.21 Lev.23.25 Lev.23.28 Lev.23.31 Lev.23.35 Lev.23.36 |  | Does a ban on all work include the ban on servile work?
Most festival days forbid servile work. The day of atonement forbids any work. The wider prohibition contains the narrower one. -/
theorem servile {Work : Type} (servileWork allowed : Work → Prop)
    (atonement : ∀ w, ¬ allowed w) : ∀ w, servileWork w → ¬ allowed w :=
  fun w _ => atonement w

/-! Lev.23.23 Lev.23.26 Lev.23.29 Lev.23.30 Lev.23.31 | moses | Are fasting and resting separate duties on the day of atonement?
The soul not afflicted perishes and the soul that does any work is destroyed. Either failure carries its own threatened consequence. -/
theorem twoDuties (notAfflicted worked perish destroyed : Prop)
    (fast : notAfflicted → perish) (rest : worked → destroyed) :
    notAfflicted ∨ worked → perish ∨ destroyed :=
  fun f => f.elim (fun a => .inl (fast a)) (fun w => .inr (rest w))

/-! Lev.23.33 Lev.23.34 Lev.23.35 Lev.23.36 | moses | On which date does the eighth day of tabernacles fall?
The feast begins on the fifteenth of the seventh month for seven days, and the eighth day is also most solemn. Counting eight days from the fifteenth ends on the twenty-second. -/
theorem eighthDay : ((List.range 8).map (· + 15)).getLast? = some 22 := rfl

/-! Lev.23.37 Lev.23.38 |  | Do the festival offerings replace the other gifts?
The feasts’ oblations come “besides the sabbaths of the Lord, and your gifts” and vows and voluntary offerings. If the total adds these gifts to the festival offerings and they are not empty, the total exceeds the festival offerings. -/
theorem besides (total festival other : Nat) (sum : total = festival + other) (gifts : 0 < other) :
    festival < total := by omega

/-! Lev.23.40 Lev.23.41 Lev.23.42 Lev.23.43 | egypt israel | What does dwelling in bowers teach?
Every native Israelite dwells in tabernacles for seven days. The stated purpose is that later generations know the Lord made Israel dwell in tabernacles after Egypt. A native who keeps the command supplies that memory. -/
theorem bowers (native dwell know : Prop) (rule : native → dwell) (purpose : dwell → know)
    (born : native) : know :=
  purpose (rule born)

/-! Lev.24.1 Lev.24.2 Lev.24.3 Lev.24.4 | aaron moses | Does the lamp stand where the ark stands?
Aaron sets the lamps “without the veil of the testimony.” The ark is within it. The lamp therefore occupies a different place from the ark. -/
theorem veil {Thing : Type} (insideVeil : Thing → Prop) (lamp ark : Thing)
    (without : ¬ insideVeil lamp) (within : insideVeil ark) : lamp ≠ ark :=
  fun same => without (same ▸ within)

/-! Lev.24.5 Lev.24.6 Lev.24.8 |  | How are the twelve loaves arranged?
Douay commands twelve loaves set “six and six one against another,” changed every sabbath. Two rows of six give the twelve. -/
theorem rows : 6 + 6 = 12 := rfl

/-! Lev.24.10 Lev.24.11 Lev.24.12 Lev.24.13 Lev.24.14 Lev.24.23 | moses salumith dabri dan egypt | Why is the blasphemer held before sentence?
The son of Salumith, daughter of Dabri, and of an Egyptian father is put in prison “till they might know what the Lord would command.” Sentence waits for the command. Once it comes, those who heard lay hands on him and the people carry it out. -/
theorem prison (commanded sentenced : Prop) (onlyByCommand : sentenced → commanded) :
    ¬ commanded → ¬ sentenced :=
  fun waiting done => waiting (onlyByCommand done)

/-! Lev.24.17 Lev.24.18 Lev.24.21 |  | Does the penalty for killing a man apply to a beast?
He that kills a man shall die. He that strikes a beast shall render another. In the beast case restitution replaces death, so the rule for a man does not extend to a beast. -/
theorem beast (beastCase death : Prop) (restitution : beastCase → ¬ death) (struck : beastCase) :
    ¬ (beastCase → death) :=
  fun extend => restitution struck (extend struck)

/-! Lev.26.7 Lev.26.8 |  | Is the ratio of pursuers fixed?
Five pursue a hundred, and a hundred pursue ten thousand. The first ratio is twenty to one and the second one hundred to one. The ratio grows with the number of pursuers. -/
theorem pursuers : 100 / 5 = 20 ∧ 10000 / 100 = 100 ∧ 100 / 5 < 10000 / 100 := by decide

/-! Lev.26.9 Lev.26.10 |  | What does casting away the old store show?
The people eat the oldest of the old and cast away the old when the new comes in. If old grain still remains when the next harvest arrives, the harvest exceeded what was eaten. -/
theorem store (harvest eaten left : Nat) (remainder : left = harvest - eaten) (some : 0 < left) :
    eaten < harvest := by omega

/-! Lev.26.11 Lev.26.12 Lev.26.13 | egypt | What purpose does the exodus serve in the blessing?
The Lord brought the people out of Egypt “that you should not serve them” and broke the chains of their necks. Given the deliverance and its purpose, the people no longer serve Egypt. -/
theorem upright (delivered serveEgypt : Prop) (purpose : delivered → ¬ serveEgypt)
    (brought : delivered) : ¬ serveEgypt :=
  purpose brought

/-! Lev.26.14 Lev.26.15 Lev.26.17 Lev.26.18 Lev.26.21 Lev.26.24 Lev.26.27 Lev.26.28 |  | Does each sevenfold chastisement require a further refusal?
Each new chastisement begins with “if you will not yet for all this obey me.” The four sevenfold stages in verses 18, 21, 24 and 28 each follow a further refusal. -/
theorem sevenfold (refuse punish : Nat → Prop) (stage : ∀ n, refuse n → punish (n + 1))
    (r0 : refuse 0) (r1 : refuse 1) (r2 : refuse 2) (r3 : refuse 3) :
    punish 1 ∧ punish 2 ∧ punish 3 ∧ punish 4 :=
  ⟨stage 0 r0, stage 1 r1, stage 2 r2, stage 3 r3⟩

/-! Lev.26.19 Lev.26.20 Lev.26.22 |  | Why is the labour spent in vain?
The heaven becomes as iron and the earth as brass. If both grain and fruit need rain, a sky that gives none leaves the ground without increase and the trees without fruit. -/
theorem iron (rain grain fruit : Prop) (sky : ¬ rain) (needsGrain : grain → rain) (needsFruit : fruit → rain) :
    ¬ grain ∧ ¬ fruit :=
  ⟨fun g => sky (needsGrain g), fun f => sky (needsFruit f)⟩

/-! Lev.26.29 Lev.26.30 Lev.26.31 Lev.26.32 Lev.26.33 Lev.26.34 Lev.26.35 |  | Why does the land keep sabbaths during the desolation?
The land rests “because she did not rest in your sabbaths when you dwelt therein.” If the desolation repays the rest owed less what was kept, and none was kept, it repays the whole. -/
theorem landRest (required kept repaid : Nat) (debt : repaid = required - kept) (none : kept = 0) :
    repaid = required := by omega

/-! Lev.26.36 Lev.26.37 Lev.26.38 |  | Does flight prove that someone is pursuing?
The sound of a flying leaf terrifies them and they flee “when no man pursueth them.” Fear produces flight without a pursuer, so flight does not imply pursuit. -/
theorem flyingLeaf (fear flee pursued : Prop) (panic : fear → flee) (afraid : fear) (noOne : ¬ pursued) :
    ¬ (flee → pursued) :=
  fun proof => noOne (proof (panic afraid))

/-! Lev.26.39 Lev.26.40 Lev.26.41 Lev.26.42 Lev.26.45 | israel isaac abraham egypt sinai moses | In what order are the patriarchs remembered?
After they confess, the Lord remembers his covenant “with Jacob, and Isaac, and Abraham.” The list runs in the reverse order of the generations. The remembrance follows the confession. -/
theorem remember (confess remembered : Prop) (rule : confess → remembered) (c : confess) :
    remembered ∧ ["Jacob", "Isaac", "Abraham"].reverse = ["Abraham", "Isaac", "Jacob"] :=
  ⟨rule c, rfl⟩

/-! Lev.27.1 Lev.27.2 Lev.27.3 Lev.27.4 Lev.27.5 Lev.27.6 Lev.27.7 | moses | How does the valuation table compare men and women?
The four age bands give fifty and thirty, twenty and ten, five and three, and fifteen and ten. In every band the woman’s figure is lower. The man past sixty is valued below the man of twenty to sixty. -/
theorem valuations :
    [(50, 30), (20, 10), (5, 3), (15, 10)].all (fun p : Nat × Nat => p.2 < p.1) = true ∧ 15 < 50 := by decide

/-! Lev.27.11 Lev.27.12 Lev.27.13 Lev.27.14 |  | Does the owner pay more than the priest’s price?
The priest sets the price of an unclean beast or a house, good or bad. If the one who offered it redeems it, he adds a fifth above the estimation. However the fifth is reckoned, a positive addition makes the owner’s payment exceed the estimate. -/
theorem fifth (estimate addition : Nat) (positive : 0 < addition) : estimate < estimate + addition := by omega

/-! Lev.27.16 Lev.27.17 Lev.27.18 |  | Does vowing a field later in the jubilee cycle lower its price?
The price is reckoned by the seed and by the number of years remaining until the jubilee. With a positive rate, fewer remaining years give a smaller price. -/
theorem abated (rate fewer more : Nat) (positive : 0 < rate) (later : fewer < more) :
    rate * fewer < rate * more :=
  Nat.mul_lt_mul_of_pos_left later positive

/-! Lev.27.20 Lev.27.21 Lev.27.22 Lev.27.24 |  | Where does a bought field go at the jubilee?
An unredeemed ancestral field passes to the priests. A field that was bought returns at the jubilee to the one who sold it. If the two destinations exclude each other, the bought field does not pass to the priests. -/
theorem bought (toPriests toSeller : Prop) (exclusive : ¬ (toPriests ∧ toSeller)) (returns : toSeller) :
    ¬ toPriests :=
  fun p => exclusive ⟨p, returns⟩

/-! Lev.27.3 Lev.27.25 |  | How many obols are in a man’s valuation?
A sicle has twenty obols, and the man of twenty to sixty is valued at fifty sicles. -/
theorem obols : 50 * 20 = 1000 := rfl

/-! Lev.27.28 Lev.27.29 |  | Can a devoted thing be treated as an ordinary vow?
Ordinary vowed property may be redeemed. Anything devoted “shall not be sold, neither may it be redeemed.” A devoted thing therefore cannot belong to the redeemable class. -/
theorem devoted (isDevoted ordinary redeemable : Prop)
    (vow : ordinary → redeemable) (ban : isDevoted → ¬ redeemable) (h : isDevoted) : ¬ ordinary :=
  fun o => ban h (vow o)

/-! Lev.27.30 Lev.27.31 Lev.27.32 Lev.27.33 Lev.27.34 | moses sinai | Are all tithes redeemable?
The tithe of the land may be redeemed with a fifth added. The tithe of the herd and flock “shall not be redeemed.” One animal tithe is enough to refute redemption for every tithe. -/
theorem tithes {Tithe : Type} (redeemable animal : Tithe → Prop)
    (herd : ∀ t, animal t → ¬ redeemable t) (tenth : Tithe) (passes : animal tenth) :
    ¬ ∀ t, redeemable t :=
  fun all => herd tenth passes (all tenth)

end Bible.FeastsAndVows
