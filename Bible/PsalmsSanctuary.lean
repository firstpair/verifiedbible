import Bible.Catalog

namespace Bible.PsalmsSanctuary

/-! Psa.18.1 Psa.18.2 Psa.18.3 Psa.18.4 Psa.18.5 Psa.18.6 Psa.18.7 | david | Does any language fall outside the proclamation by day and night?
The psalm for David pairs day with day and night with night. Its double negative concerning languages gives every language a hearing. The course of the sun then supplies a second image of universal reach. -/
theorem languages (song : Talmud.Person → Nat → Prop)
    (language hears : Nat → Prop)
    (title : ∃ n, song Catalog.david n ∧ language n)
    (reach : ¬ ∃ n, language n ∧ ¬ hears n) :
    (∀ n, language n → hears n) ∧ ∃ n, song Catalog.david n ∧ hears n := by
  grind

/-! Psa.18.8 Psa.18.9 Psa.18.10 Psa.18.11 Psa.18.12 |  | Can the reward for keeping the law replace the praise of its qualities?
The law converts, the testimony instructs and the commandment gives light. The judgments are desired above gold and honey. Even with a reward for keeping them, an estimate placing gold first would reverse the announced preference. -/
theorem rewards (law gold honey : Nat)
    (keeps rewarded : Prop)
    (values : law > gold ∧ law > honey)
    (pay : keeps → rewarded) : keeps → rewarded ∧ max gold honey < law := by
  intro h
  exact ⟨pay h, by omega⟩

/-! Psa.18.12 Psa.18.13 Psa.18.14 Psa.18.15 |  | Why ask to be cleansed of sins one cannot enumerate?
The servant’s keeping of judgments leads into a question about knowing faults. A request that covers secret faults reaches further than one restricted to acknowledged faults. The closing prayer extends to thought as well as speech. -/
theorem secret (fault known sought : Nat → Prop)
    (secret : ∃ n, fault n ∧ ¬ known n)
    (cleanse : ∀ n, fault n → sought n) : ∃ n, sought n ∧ ¬ known n := by
  grind

/-! Psa.19.1 Psa.19.2 Psa.19.3 Psa.19.4 Psa.19.5 | israel david jerusalem | Which names specify the protection sought in the opening petition?
The psalm is for David. It invokes the God of Jacob and asks for help from Sion, then joins the offerings and the counsels of the same beneficiary. The petitions can be collected around a single recipient without equating Jacob and that recipient. -/
theorem sanctuary (guard : Talmud.Person → Talmud.Person → Prop)
    (help : Catalog.Entry → Talmud.Person → Prop)
    (offerings counsels : Talmud.Person → Prop)
    (nameOf : guard Catalog.israel Catalog.david)
    (place : help Catalog.jerusalem Catalog.david)
    (two : offerings Catalog.david ∧ counsels Catalog.david) :
    ∃ p, p ≠ Catalog.israel ∧ guard Catalog.israel p ∧ help Catalog.jerusalem p ∧ (offerings p ∧ counsels p) := by
  exact ⟨Catalog.david,by decide,nameOf,place,two⟩

/-! Psa.19.5 Psa.19.6 Psa.19.7 Psa.19.8 Psa.19.9 |  | Can the two parties be identified by a common desire for victory?
The company rejoices in the anointed one’s salvation. One party relies on chariots or horses and falls. The company calling on the name stands upright. Their contrasting positions suffice to distinguish the parties. -/
theorem chariots (standing mounted calls : Nat → Prop)
    (they we : Nat)
    (fall : mounted they ∧ ¬ standing they)
    (rise : calls we ∧ standing we) :
    we ≠ they ∧ ∃ p, calls p ∧ standing p ∧ ¬ standing they := by
  grind

/-! Psa.19.5 Psa.19.6 Psa.19.7 Psa.20.1 Psa.20.2 Psa.20.3 Psa.20.4 Psa.20.5 Psa.20.6 Psa.20.7 Psa.20.8 | david | Which answer to the petition for the king is named in the next song?
The prayer asks for the desire of the heart and the fulfillment of petitions. The following psalm for David reports the granting of desire, specifically the request for life, and adds a crown, joy and confidence. The request and the reported gift intersect in one named good. -/
theorem petitionAndThanks (asks receives : Talmud.Person → Nat → Prop)
    (life crown : Nat)
    (request : asks Catalog.david life)
    (answer : receives Catalog.david life)
    (honour : receives Catalog.david crown) :
    ∃ gift, asks Catalog.david gift ∧ receives Catalog.david gift ∧ receives Catalog.david crown := by
  exact ⟨_,request,answer,honour⟩

/-! Psa.20.8 Psa.20.9 Psa.20.10 Psa.20.11 Psa.20.12 Psa.20.13 Psa.20.14 |  | Where does the description of enemy plans break the link between intention and effect?
The king trusts and stands firm. The enemies are found, their fruit destroyed and their backs turned. Their evil purpose is explicitly distinguished from a plan they were able to establish. The final song celebrates the opposing power. -/
theorem failedCounsel (intend establish turnBack : Nat → Prop)
    (plot : ∃ p, intend p ∧ ¬ establish p)
    (defeat : ∀ p, intend p → turnBack p) : ∃ p, turnBack p ∧ intend p ∧ ¬ establish p := by
  grind

/-! Psa.21.1 Psa.21.2 Psa.21.3 Psa.21.4 Psa.21.5 Psa.21.6 | israel david | Does the present lament deny that earlier cries were heard?
In the psalm for David day and night bring a cry without an apparent answer. The fathers of Israel are remembered as trusting and being delivered. The contrast is between occasions and generations. A blanket denial of any answer is stronger than the lament. -/
theorem fathers (answered : Talmud.Person → Nat → Prop)
    (thenTime now : Nat)
    (before : thenTime < now)
    (fathers : answered Catalog.israel thenTime)
    (lament : ¬ answered Catalog.david now) :
    ∃ t, t < now ∧ answered Catalog.israel t ∧ ¬ answered Catalog.david now := by
  exact ⟨_,before,fathers,lament⟩

/-! Psa.21.7 Psa.21.8 Psa.21.9 Psa.21.10 Psa.21.11 Psa.21.12 |  | Does the mockers’ challenge give the beginning of the speaker’s hope?
The bystanders ridicule the sufferer and challenge the Lord to deliver him. In reply the speaker dates his hope from infancy, long before the present isolation. The taunt therefore cannot mark the first moment of trust. -/
theorem mockery (birth firstTrust scorn plea : Nat)
    (womb : firstTrust ≤ birth)
    (crowd : birth < scorn)
    (trouble : scorn ≤ plea) : firstTrust < scorn ∧ firstTrust < plea := by
  omega

/-! Psa.21.12 Psa.21.13 Psa.21.14 Psa.21.15 Psa.21.16 Psa.21.17 Psa.21.18 | bashan | What does the water image describe inside the ring of attackers?
Bulls, a lion and dogs surround the sufferer. Bashan belongs to the Hebrew description of the bulls. The pouring out like water, melting heart and parched tongue describe loss of strength, so a dry mouth can accompany the water comparison. -/
theorem ring (bulls : Catalog.Entry → Prop)
    (surrounded poured dry : Prop)
    (ring : bulls Catalog.bashan)
    (threat : bulls Catalog.bashan → surrounded)
    (body : poured ∧ dry) : surrounded ∧ ¬ (poured → ¬ dry) := by
  grind

/-! Psa.21.18 Psa.21.19 Psa.21.20 Psa.21.21 Psa.21.22 Psa.21.23 |  | What is the change of audience after the lots are cast?
The onlookers count bones, divide garments and cast lots. The speaker asks for rescue from sword and beasts, promising to proclaim the name among his brethren. Public speech by the one observed is the end of this sequence. -/
theorem clothes (watch lots plea praise : Nat)
    (onlookers : watch ≤ lots)
    (change : lots < plea)
    (vow : plea < praise) : watch < praise ∧ lots < praise := by
  omega

/-! Psa.21.23 Psa.21.24 Psa.21.25 Psa.21.26 Psa.21.27 | israel | Do the calls to the seed of Jacob and the seed of Israel require different audiences?
The speaker calls the descendants to glorify and fear the Lord because the poor man’s prayer was heard. Vows and the meal for the poor follow. With both ancestral names indexed together, each member of that house receives both calls. -/
theorem assembly (member : Nat → Talmud.Person → Prop)
    (glorify fear : Nat → Prop)
    (jacobCall : ∀ p, member p Catalog.israel → glorify p)
    (israelCall : ∀ p, member p Catalog.israel → fear p) :
    ∀ p, ¬ glorify p ∨ ¬ fear p → ¬ member p Catalog.israel := by
  grind

/-! Psa.21.27 Psa.21.28 Psa.21.29 Psa.21.30 Psa.21.31 Psa.21.32 |  | How does the final audience extend beyond those eating now?
The vision moves from the poor who eat to the nations and then to a generation still to come. Declaring justice to someone born later extends the audience beyond the present company. -/
theorem futurePeople (born hears : Nat → Nat)
    (meal : Nat)
    (future : ∃ p, meal < born p)
    (message : ∀ p, born p ≤ hears p) : ∃ p, meal < hears p := by
  grind

/-! Psa.22.1 Psa.22.2 Psa.22.3 Psa.22.4 Psa.22.5 Psa.22.6 | david | Must the path of refreshment avoid the shadow of death?
The psalm for David moves from pasture and refreshing water through the valley to a table in sight of enemies. Presence grounds fearlessness in the valley. Mercy is promised on all the days of the journey, including an adverse day. -/
theorem valley (mercy withGuide fears : Talmud.Person → Nat → Prop)
    (valley : Nat)
    (allDays : ∀ d, mercy Catalog.david d)
    (company : withGuide Catalog.david valley)
    (staff : ∀ d, withGuide Catalog.david d → ¬ fears Catalog.david d) :
    ∃ d, d = valley ∧ mercy Catalog.david d ∧ ¬ fears Catalog.david d := by
  exact ⟨_,rfl,allDays _,staff _ company⟩

/-! Psa.23.1 Psa.23.2 Psa.23.3 Psa.23.4 Psa.23.5 Psa.23.6 | israel david | Does belonging to the world founded upon the seas settle who may stand on the hill?
David’s psalm asserts ownership of the whole earth. The next question asks about innocent hands, a clean heart and an honest oath. Someone in the world can still fail the particular description of those seeking the God of Jacob. -/
theorem ascent (belongsToGodOf seeksGodOf : Talmud.Person → Talmud.Person → Prop)
    (honest : Talmud.Person → Prop)
    (earth : ∀ p, belongsToGodOf Catalog.israel p)
    (criterion : ∀ p, seeksGodOf Catalog.israel p → honest p) :
    ¬ honest Catalog.david → belongsToGodOf Catalog.israel Catalog.david ∧ ¬ seeksGodOf Catalog.israel Catalog.david := by
  grind

/-! Psa.23.7 Psa.23.8 Psa.23.9 Psa.23.10 |  | How many kings need the two exchanges at the gates introduce?
Each summons raises the question of the King of Glory. The first answer speaks of might in battle and the second of the Lord of hosts. If both answers identify the Lord, the differing descriptions attach to one entrant. -/
theorem gates (firstKing secondKing lord : Nat)
    (mighty hosts : Nat → Prop)
    (battle : firstKing = lord ∧ mighty firstKing)
    (army : secondKing = lord ∧ hosts secondKing) :
    firstKing = secondKing ∧ mighty lord ∧ hosts lord := by
  grind

/-! Psa.24.1 Psa.24.2 Psa.24.3 Psa.24.4 Psa.24.5 | david | How does the promise to all who wait answer the personal plea about shame?
David asks that his enemies have no occasion for laughter. He belongs to the class waiting on God throughout the day. The universal negative concerning that class applies to his own prayer as well. -/
theorem wait (waits shamed : Talmud.Person → Prop)
    (day : waits Catalog.david)
    (promise : ¬ ∃ p, waits p ∧ shamed p) : ¬ shamed Catalog.david := by
  exact fun h => promise ⟨_,day,h⟩

/-! Psa.24.6 Psa.24.7 Psa.24.8 Psa.24.9 Psa.24.10 Psa.24.11 |  | Is the request to remember and forget internally inconsistent?
Mercy is to be remembered and the sins of youth left out of account. The speaker still seeks pardon and instruction. A policy which remembers the petitioner under mercy and leaves out those faults distinguishes its objects. -/
theorem remember (petitioner faults : Nat)
    (different : petitioner ≠ faults) :
    ∃ remember : Nat → Prop, remember petitioner ∧ ¬ remember faults := by
  exact ⟨fun x => x = petitioner,rfl,Ne.symm different⟩

/-! Psa.24.12 Psa.24.13 Psa.24.14 Psa.24.15 |  | Who inherits the land in the answer about the God-fearing man?
The fearer is instructed and the covenant disclosed to him. The land is assigned to his seed. Even with one premise of reverence, the lines attach benefits to two generations. -/
theorem inherit (fears learns inherits : Nat → Prop)
    (child : Nat → Nat → Prop)
    (law : ∀ p, fears p → learns p)
    (land : ∀ p c, fears p → child c p → inherits c) :
    ∀ p c, fears p → child c p → learns p ∧ inherits c := by
  exact fun p c f h => ⟨law p f,land p c f h⟩

/-! Psa.24.15 Psa.24.16 Psa.24.17 Psa.24.18 Psa.24.19 Psa.24.20 Psa.24.21 Psa.24.22 | israel | What does the final appeal for Israel add to the plight of one petitioner?
The speaker is alone amid multiplying troubles, asks pardon and protection and looks for release from the snare. The closing line asks for Israel to be freed from every trouble. A single trouble of the house left unresolved would defeat the closing request. -/
theorem allTroubles (trouble relieved : Talmud.Person → Nat → Prop)
    (remaining : ∃ t, trouble Catalog.israel t ∧ ¬ relieved Catalog.israel t) :
    ¬ (∀ t, trouble Catalog.israel t → relieved Catalog.israel t) := by
  grind

/-! Psa.25.1 Psa.25.2 Psa.25.3 Psa.25.4 Psa.25.5 Psa.25.6 Psa.25.7 | david | Does the refusal to sit in an assembly exclude every gathering?
David welcomes examination, rejects the council of vanity and washes his hands among the innocent at the altar. A gathering in which he participates therefore falls outside the rejected class. -/
theorem companions (joins : Talmud.Person → Nat → Prop)
    (vain : Nat → Prop)
    (altar : Nat)
    (refusal : ∀ g, vain g → ¬ joins Catalog.david g)
    (worship : joins Catalog.david altar) : ¬ vain altar ∧ ∃ g, joins Catalog.david g := by
  exact ⟨fun h => refusal _ h worship,_,worship⟩

/-! Psa.25.6 Psa.25.7 Psa.25.8 Psa.25.9 Psa.25.10 Psa.25.11 Psa.25.12 |  | Which image in the appeal for mercy answers the hands full of gifts?
Hands washed among the innocent are contrasted with the hands of violent men carrying bribes. A request for redemption follows the profession of innocence. The profession and a need for mercy occur together. -/
theorem hands (washed bribed asksMercy : Prop)
    (altar : washed)
    (contrast : washed → ¬ bribed)
    (request : asksMercy) : ¬ bribed ∧ ¬ (washed → ¬ asksMercy) := by
  grind

/-! Psa.26.1 Psa.26.2 Psa.26.3 Psa.26.4 Psa.26.5 Psa.26.6 | david | How does the request for all days include a day of battle?
A camp of enemies fails to shake the confidence of the speaker in David’s psalm. The one request is to dwell in the house throughout life, including the day of evil when the tent gives shelter. -/
theorem oneRequest (alive dwells sheltered : Talmud.Person → Nat → Prop)
    (battle : Nat)
    (day : alive Catalog.david battle)
    (request : ∀ d, alive Catalog.david d → dwells Catalog.david d)
    (tent : dwells Catalog.david battle → sheltered Catalog.david battle) :
    ∃ d, d = battle ∧ dwells Catalog.david d ∧ sheltered Catalog.david d := by
  exact ⟨_,rfl,request _ day,tent (request _ day)⟩

/-! Psa.26.7 Psa.26.8 Psa.26.9 Psa.26.10 Psa.26.11 Psa.26.12 Psa.26.13 Psa.26.14 |  | Does the loss of both parents entail being left without help?
The search for a face and an answer continues after father and mother have left. The Lord takes the speaker up. Unjust witnesses still motivate a request for guidance and the closing call to courage. -/
theorem takenUp (parentsLeft received accused : Prop)
    (loss : parentsLeft)
    (help : received)
    (witnesses : accused) : ¬ (parentsLeft → ¬ received) ∧ ¬ (received → ¬ accused) := by
  grind

/-! Psa.27.1 Psa.27.2 Psa.27.3 Psa.27.4 Psa.27.5 | david | What makes the appeal for separation a question about more than speech?
David asks to be heard and kept apart from those who speak peace while concealing evil. Recompense is requested according to works. The described speakers refute a test that infers a peaceful heart from the greeting alone. -/
theorem peaceWords (asksApart : Talmud.Person → Prop)
    (saysPeace evil : Nat → Prop)
    (prayer : asksApart Catalog.david)
    (doubleHeart : ∃ p, saysPeace p ∧ evil p) :
    asksApart Catalog.david ∧ ¬ ∀ p, saysPeace p → ¬ evil p := by
  grind

/-! Psa.27.1 Psa.27.2 Psa.27.6 Psa.27.7 Psa.27.8 Psa.27.9 |  | Which part of the first supplication has an explicit answer before the final request?
Fear of silence yields to thanksgiving for a voice heard. Personal confidence is followed by the appeal to save, bless and govern the people. The first answer can be located before the last prayer. -/
theorem heard (firstCall hearing thanks lastCall : Nat)
    (response : firstCall < hearing)
    (blessing : hearing ≤ thanks)
    (people : thanks < lastCall) : firstCall < lastCall ∧ hearing < lastCall := by
  omega

/-! Psa.28.1 Psa.28.2 Psa.28.3 Psa.28.4 Psa.28.9 Psa.28.10 Psa.28.11 | david | How do the court and the waters frame a single summons to glory?
David’s psalm calls for honour in the court. The voice thunders over many waters and all in the temple speak glory. From the response of all, the call is met by every member of the worshipping company. Strength and peace close the song. -/
theorem court (summons : Talmud.Person → Nat → Prop)
    (inside responds : Nat → Prop)
    (court : ∀ p, summons Catalog.david p → inside p)
    (temple : ∀ p, inside p → responds p) : ¬ ∃ p, summons Catalog.david p ∧ ¬ responds p := by
  grind

/-! Psa.28.3 Psa.28.4 Psa.28.5 Psa.28.6 Psa.28.7 Psa.28.8 Psa.28.9 | lebanon hermon-mount kadesh | Are the effects of the voice confined to the water where the thunder begins?
Cedars break in Libanus and the desert of Cades shakes. The Hebrew parallel to Libanus supplies the Hermon heading. The places in the paired mountain lines are distinct from the desert, even though the same voice is heard throughout. -/
theorem stormCourse (breaks paired shakes : Catalog.Entry → Prop)
    (cedars : breaks Catalog.lebanon)
    (mountain : paired Catalog.«hermon-mount»)
    (desert : shakes Catalog.kadesh) :
    ∃ a b c, breaks a ∧ paired b ∧ shakes c ∧ [a,b,c].Nodup := by
  exact ⟨_,_,_,cedars,mountain,desert,by decide⟩

/-! Psa.29.1 Psa.29.2 Psa.29.3 Psa.29.4 Psa.29.5 Psa.29.6 | david | Why can the saints sing at the dedication after a night of weeping?
The dedication of David’s house looks back on healing and rescue from the pit. Evening and morning index different moments. The change in the singer’s state excludes a claim that joy never followed weeping. -/
theorem evening (weeps sings : Talmud.Person → Nat → Prop)
    (evening morning : Nat)
    (order : evening < morning)
    (night : weeps Catalog.david evening)
    (dawn : sings Catalog.david morning) :
    ¬ (∀ t u, weeps Catalog.david t → t < u → ¬ sings Catalog.david u) := by
  exact fun h => h _ _ night order dawn

/-! Psa.29.6 Psa.29.7 Psa.29.8 Psa.29.9 |  | What tests the confidence voiced in prosperity?
The singer thinks he can never be shaken. When the divine face turns away he is troubled and cries out again. One moment of trouble after abundance refutes the claim about every later moment. -/
theorem abundance (troubled : Nat → Prop)
    (plenty loss : Nat)
    (later : plenty < loss)
    (distress : troubled loss) : ¬ (∀ t, plenty ≤ t → ¬ troubled t) := by
  exact fun h => h _ (Nat.le_of_lt later) distress

/-! Psa.29.9 Psa.29.10 Psa.29.11 Psa.29.12 Psa.29.13 |  | Which answer is given to the question whether dust can sing?
The plea opposes corruption to the declaration of truth. The singer reports help, the removal of sackcloth and a vow of enduring praise. Under the premise that dust cannot praise, the vow fulfilled entails survival. -/
theorem dust (dust glad sings : Prop)
    (silence : dust → ¬ sings)
    (turn : glad)
    (vow : glad → sings) : sings ∧ ¬ dust := by
  grind

/-! Psa.30.1 Psa.30.2 Psa.30.3 Psa.30.4 Psa.30.5 Psa.30.6 Psa.30.7 Psa.30.8 Psa.30.9 | david | How are the two pairs of hands distinguished in the appeal for refuge?
David’s psalm moves from the hidden snare to an entrusting of the spirit. The singer is spared confinement in the hands of his enemy and given space. The entrusted and confining hands cannot be substituted if the first receives what the second does not. -/
theorem entrustedHands (receives : Nat → Talmud.Person → Prop)
    (refuge enemy : Nat)
    (trust : receives refuge Catalog.david)
    (spared : ¬ receives enemy Catalog.david) : refuge ≠ enemy := by
  grind

/-! Psa.30.9 Psa.30.10 Psa.30.11 Psa.30.12 Psa.30.13 Psa.30.14 Psa.30.15 Psa.30.16 |  | Who remains trusted when the neighbours draw back?
A spacious place is followed by grief, abandonment and a comparison to a broken vessel. Neighbours avoid the singer and others plot against him. In placing his lot in God’s hands he still affirms trust even when human company has failed. -/
theorem neighbours (alone threatened trusts : Prop)
    (loss : alone ∧ threatened)
    (reply : trusts) : ¬ ((alone ∨ threatened) → ¬ trusts) := by
  grind

/-! Psa.30.16 Psa.30.17 Psa.30.18 Psa.30.19 Psa.30.20 Psa.30.21 |  | Why are the requests about a shining face and a hidden place compatible?
The prayer asks the divine face to shine on the servant and later describes a hiding place in that same presence. The one sheltered is visible to the protector and concealed from the disturbance of men. Those are different relations. -/
theorem hidden (seenBy : Nat → Nat → Prop)
    (keeper crowd servant : Nat)
    (light : seenBy keeper servant)
    (shelter : ¬ seenBy crowd servant) :
    keeper ≠ crowd ∧ ∃ p, seenBy keeper p ∧ ¬ seenBy crowd p := by
  grind

/-! Psa.30.22 Psa.30.23 Psa.30.24 Psa.30.25 |  | What corrects the hasty judgment of being cast away?
The singer celebrates mercy in a fortified city and recalls thinking himself abandoned. The hearing of his petition supplies a counterexample to that inference. Courage is then urged on those who hope. -/
theorem haste (feltCastOff heard hopes : Prop)
    (alarm : feltCastOff)
    (answer : heard)
    (encouraged : heard → hopes) : hopes ∧ ¬ (feltCastOff → ¬ heard) := by
  grind

/-! Psa.31.1 Psa.31.2 Psa.31.3 Psa.31.4 Psa.31.5 | david | In what sense can the speaker be silent while crying all day?
The psalm for David describes continuous cries while a fault remains unacknowledged. Confession then replaces concealment and pardon follows. The change in acknowledgement distinguishes silence about the fault from a lack of sound. -/
theorem silence (cries confesses forgiven : Talmud.Person → Nat → Prop)
    (early late : Nat)
    (anguish : cries Catalog.david early ∧ ¬ confesses Catalog.david early)
    (change : confesses Catalog.david late)
    (mercy : ∀ t, confesses Catalog.david t → forgiven Catalog.david t) :
    early ≠ late ∧ forgiven Catalog.david late ∧ ¬ (∀ t, cries Catalog.david t → confesses Catalog.david t) := by
  grind

/-! Psa.31.5 Psa.31.6 Psa.31.7 Psa.31.8 Psa.31.9 Psa.31.10 Psa.31.11 |  | How does instruction differ from keeping a mule in place?
After confession and refuge from floods comes the offer of understanding. The bit and bridle govern an animal lacking it. A restrained animal with no understanding refutes the inference from outward control to learning the way. The closing appeal addresses those capable of hope. -/
theorem bridle (restrained understands : Nat → Prop)
    (mule : Nat)
    (bridle : restrained mule)
    (animal : ¬ understands mule) : ¬ (∀ x, restrained x → understands x) := by
  grind

/-! Psa.32.1 Psa.32.2 Psa.32.3 Psa.32.4 Psa.32.5 Psa.32.6 Psa.32.7 Psa.32.8 Psa.32.9 | david | What is counted in the invitation to sing a new song?
The psalm for David names harp and psaltery. Ten strings belong to the instrument. The summons to honour the maker of heaven and gatherer of the sea reaches all inhabitants, so the number of strings places no bound on those summoned. -/
theorem newSong (calls : Talmud.Person → Nat → Prop)
    (inhabitant : Nat → Prop)
    (strings : Nat)
    (psaltery : strings = 10)
    (earth : ∀ p, inhabitant p → calls Catalog.david p) :
    (∃ p, inhabitant p ∧ p > 10) → ∃ p, calls Catalog.david p ∧ p > strings := by
  grind

/-! Psa.32.9 Psa.32.10 Psa.32.11 Psa.32.12 Psa.32.13 Psa.32.14 Psa.32.15 |  | Can the counsel that stands for all generations be one of the frustrated devices?
Creation follows the command. While human plans fail, the Lord’s counsel stands through every generation. The maker of hearts sees every inhabitant, including those whose plans fail. One failed generation suffices to separate the two counsels. -/
theorem counsels (stands : Nat → Nat → Prop)
    (divine human : Nat)
    (lasting : ∀ g, stands divine g)
    (failure : ∃ g, ¬ stands human g) : divine ≠ human := by
  grind

/-! Psa.32.16 Psa.32.17 Psa.32.18 Psa.32.19 Psa.32.20 Psa.32.21 Psa.32.22 |  | What remains of the argument for security when military strength is set aside?
Army, giant and horse each fail as guarantees. The singer waits for help and the promise includes food in famine. The chain from hope through care to provision can be used without a premise about available horses. -/
theorem horse (hope watched famine fed : Prop)
    (care : hope → watched)
    (supply : watched → famine → fed) : famine ∧ ¬ fed → ¬ hope := by
  grind

end Bible.PsalmsSanctuary
