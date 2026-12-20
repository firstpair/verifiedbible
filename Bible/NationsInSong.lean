import Bible.Catalog

namespace Bible.NationsInSong

/-! Psa.2.1 Psa.2.8 Psa.21.28 | gentile | Is present defiance incompatible with the promise concerning the nations?
The opening question concerns rage. The offer of an inheritance is conditional on asking. Psalm 21 looks ahead to worship by the families of the nations. If those are different occasions, present opposition cannot by itself rule out the later change. -/
theorem inheritance (rage adore : Catalog.Entry → Nat → Prop)
    (give : Catalog.Entry → Prop)
    (ask : Prop)
    (now later : Nat)
    (resist : rage Catalog.gentile now)
    (promise : ask → give Catalog.gentile)
    (turning : adore Catalog.gentile later)
    (exclusive : ∀ k t, rage k t → ¬ adore k t) :
    now ≠ later ∧ (ask → give Catalog.gentile ∧ ∃ t, adore Catalog.gentile t) := by
  refine ⟨?_,fun h => ⟨promise h,later,turning⟩⟩
  intro eq
  exact exclusive _ _ (eq ▸ resist) turning

/-! Psa.9.6 Psa.9.12 Psa.9.16 | gentile | Does a rebuke separate its hearers from the nations caught in their own snare?
The song speaks of a rebuke and also calls for a declaration among the nations. The makers of the snare are its victims. Read the two reports at the level of the group, leaving the identity of individual hearers open. -/
theorem snare (rebuked addressed : Catalog.Entry → Prop)
    (sets caught : Catalog.Entry → Nat → Prop)
    (report : rebuked Catalog.gentile)
    (proclamation : addressed Catalog.gentile)
    (trap : Nat)
    (laid : sets Catalog.gentile trap)
    (reversal : caught Catalog.gentile trap) :
    ∃ k, rebuked k ∧ addressed k ∧ ∃ n, sets k n ∧ caught k n := by
  exact ⟨Catalog.gentile,report,proclamation,trap,laid,reversal⟩

/-! Psa.9.20 Psa.9.21 Psa.9.37 | gentile | Can the lawgiver’s purpose imply that the nations rule for ever?
Verses twenty and twenty one petition for judgment and for the nations to know themselves mortal. The later line contrasts their disappearance from the land with the Lord’s enduring rule. Any last day of tenure disproves a claim of unbroken possession. -/
theorem judgment (onLand : Catalog.Entry → Nat → Prop)
    (rule : Nat → Prop)
    (untilDay : Nat)
    (endOfTenure : ∀ t, untilDay ≤ t → ¬ onLand Catalog.gentile t)
    (enduring : ∀ t, rule t) :
    (∃ t, rule t ∧ ¬ onLand Catalog.gentile t) ∧ ¬ ∀ t, onLand Catalog.gentile t := by
  have gone := endOfTenure untilDay (Nat.le_refl _)
  exact ⟨⟨untilDay,enduring _,gone⟩,fun all => gone (all _)⟩

/-! Psa.17.44 2Sa.22.44 2Sa.22.50 | david gentile | Which part of the two descriptions of David’s rule agrees word for word?
The psalm says “make me” and the song in 2 Samuel says “keep me”. The office and its object agree. In the thanksgiving the same group is the audience. Treat the two verbs as distinct descriptions of the office. -/
theorem head :
    let songs := [("make me",Catalog.david,"head of the Gentiles",Catalog.gentile),("keep me",Catalog.david,"head of the Gentiles",Catalog.gentile)]
    (songs.map Prod.snd).eraseDups = [(Catalog.david,"head of the Gentiles",Catalog.gentile)] ∧
    (songs.map Prod.fst).Nodup := by
  decide

/-! Psa.43.3 Psa.43.15 Psa.77.54 Psa.79.9 | gentile egypt | What role in the earlier deliverance does the vine brought from Egypt occupy?
The older planting follows the expulsion of the nations. Psalm 77 speaks of land distributed by lot. Psalm 79 places the vine from Egypt on the receiving side. In Psalm 43 an earlier planting does not protect those planted from becoming a byword. -/
theorem vine (displaced planted ridiculed : Catalog.Entry → Prop)
    (fromEgypt : Catalog.Entry → Catalog.Entry)
    (before : displaced Catalog.gentile)
    (vine : planted (fromEgypt Catalog.egypt))
    (after : ridiculed (fromEgypt Catalog.egypt))
    (distinct : ∀ k, displaced k → ¬ planted k) :
    fromEgypt Catalog.egypt ≠ Catalog.gentile ∧ ¬ ∀ k, planted k → ¬ ridiculed k := by
  refine ⟨?_,fun protect => protect _ vine after⟩
  intro eq
  rw [eq] at vine
  exact distinct _ before vine

/-! Psa.64.8 Psa.65.8 | gentile | Who is addressed after the sound of the sea?
The first eighth verse moves from the sea and waves to the troubled nations. The next psalm calls on the nations to make praise heard. The same group occurs in both lines with different verbs. Neither statement requires the waves themselves to be speakers. -/
theorem twoEighthLines :
    let mentions : List (String × Option Catalog.Entry) := [("waves",none),("troubled",some Catalog.gentile),("bless",some Catalog.gentile)]
    (mentions.filter (fun m => m.2 == some Catalog.gentile)).map Prod.fst = ["troubled","bless"] ∧
    (mentions.filterMap Prod.snd).eraseDups = [Catalog.gentile] := by
  decide

/-! Psa.78.10 Psa.97.2 Psa.101.16 Psa.125.2 | gentile | Does a question about God’s whereabouts exclude a later acknowledgment?
One text anticipates a challenge among the nations. Others speak of salvation made known, fear of the name and a report about great deeds. If the challenge excluded acknowledgment at the same time, the two reports would have to describe different moments. -/
theorem question (challenge known praise : Catalog.Entry → Nat → Prop)
    (before after : Nat)
    (doubt : challenge Catalog.gentile before)
    (shown : known Catalog.gentile after)
    (report : praise Catalog.gentile after)
    (opposed : ∀ k t, challenge k t → ¬ praise k t) :
    before ≠ after ∧ ∃ t, known Catalog.gentile t ∧ praise Catalog.gentile t := by
  refine ⟨?_,after,shown,report⟩
  intro eq
  subst after
  exact opposed _ _ doubt report

/-! Psa.95.3 Psa.95.7 Psa.95.10 Psa.104.1 1Ch.16.24 | gentile | Where is the call to declare the glory repeated exactly?
The instruction in the first book of Chronicles recurs in Psalm 95. In that psalm the families of the nations also receive a command to bring glory and honour. Psalm 104 keeps the audience and speaks of deeds. Compare the verbs and their objects separately. -/
theorem glory :
    let calls := [("Declare his glory",Catalog.gentile),("bring",Catalog.gentile),("Say",Catalog.gentile),("declare his deeds",Catalog.gentile),("Declare his glory",Catalog.gentile)]
    calls.count ("Declare his glory",Catalog.gentile) = 2 ∧ (calls.map Prod.snd).eraseDups = [Catalog.gentile] ∧
    (calls.map Prod.fst).eraseDups.length = 4 := by
  decide

/-! Psa.95.5 Psa.134.15 Psa.134.16 Psa.134.17 Psa.134.18 Wis.14.11 | gentile | Can the value of the metal confer the power of speech on a crafted image?
One psalm contrasts the gods of the nations with the maker of the heavens. The other describes silver and gold idols with mouths that do not speak. Wisdom calls such an object a snare. A single speechless silver figure defeats an inference from valuable material to speech. -/
theorem idols (image : Nat)
    (idol : Catalog.Entry → Nat → Prop)
    (precious speaks snare : Nat → Prop)
    (object : idol Catalog.gentile image)
    (silver : precious image)
    (mute : ¬ speaks image)
    (danger : snare image) :
    (∃ i, idol Catalog.gentile i ∧ precious i ∧ snare i) ∧ ¬ ∀ i, idol Catalog.gentile i → precious i → speaks i := by
  exact ⟨⟨image,object,silver,danger⟩,fun claim => mute (claim image object silver)⟩

/-! Psa.104.44 Psa.110.7 Sir.10.19 Sir.35.23 | gentile | Do the four lines describe the nations as the recipients of the land?
Psalm 104 speaks of land formerly theirs, and Psalm 110 speaks of their inheritance as a gift to others. Ecclesiasticus speaks of the overthrow of lands and the breaking of unjust power. If the award transfers exclusive possession, the former holder cannot also be the new holder. -/
theorem land (lands : Catalog.Entry → Nat)
    (ownerAfter : Nat → Catalog.Entry)
    (receives : Catalog.Entry → Nat → Prop)
    (transfer : ∀ k, ownerAfter (lands k) ≠ k)
    (award : ∀ k n, receives k n → ownerAfter n = k) :
    ¬ receives Catalog.gentile (lands Catalog.gentile) ∧ ∀ k, receives k (lands Catalog.gentile) → k ≠ Catalog.gentile := by
  refine ⟨fun h => transfer _ (award _ _ h), ?_⟩
  intro k h eq
  exact transfer _ ((award _ _ h).trans eq)

end Bible.NationsInSong
