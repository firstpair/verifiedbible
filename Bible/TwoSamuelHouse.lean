namespace Bible.TwoSamuelHouse

-- Nathan's parable: the rich man's flocks and the poor man's lamb (12:2–4).
def richFlock : Nat := 1000
def poorFlock : Nat := 1

/-! 2Sa.11.1 2Sa.11.2 2Sa.11.3 2Sa.11.4 2Sa.11.5 | david joab ammon jerusalem bathsheba eliam uriah heth | What happened while Joab besieged Rabba?
David remained in Jerusalem; he saw Bethsabee daughter of Eliam, wife of Urias, took her, and she conceived. -/
theorem stayedHome (atWar inJerusalem : Bool) (h1 : atWar = false) (h2 : inJerusalem = true) : atWar ≠ inJerusalem := by
  rw [h1, h2]; decide

/-! 2Sa.11.6 2Sa.11.7 2Sa.11.8 2Sa.11.9 | david joab uriah heth | Did Urias go down to his house?
“Go into thy house, and wash thy feet.” Urias slept before the gate of the king’s house. -/
theorem atGate (home : Bool) (h : home = false) : home ≠ true := by rw [h]; decide

/-! 2Sa.11.10 2Sa.11.11 2Sa.11.12 2Sa.11.13 | uriah joab judah | Why would Urias not go home?
“The ark of God and Israel and Juda dwell in tents … and shall I go into my house?” Even drunk he did not go. -/
theorem notEvenDrunk (sober drunk : Bool) (h1 : sober = false) (h2 : drunk = false) : (sober || drunk) = false := by rw [h1, h2]; rfl

/-! 2Sa.11.14 2Sa.11.15 2Sa.11.16 2Sa.11.17 | david joab uriah | What did the letter say?
“Set ye Urias in the front of the battle … and leave ye him, that he may be wounded and die.” Urias carried his own sentence. -/
theorem ownLetter (carrier subject : String) (h1 : carrier = "Urias") (h2 : subject = "Urias") : carrier = subject := by rw [h1, h2]

/-! 2Sa.11.18 2Sa.11.19 2Sa.11.20 2Sa.11.21 | joab abimelech gideon thebez uriah | What precedent did Joab expect David to cite?
“Who killed Abimelech the son of Jerobaal? did not a woman cast a piece of a millstone upon him from the wall in Thebes?” -/
theorem thebes : ("Abimelech", "millstone") ≠ ("Urias", "arrows") := by decide

/-! 2Sa.11.22 2Sa.11.23 2Sa.11.24 2Sa.11.25 | joab david uriah | What did David answer the messenger?
“Let not this thing discourage thee: for various is the event of war.” -/
theorem variousEvent (b : Bool) : b = true ∨ b = false := by cases b <;> simp

/-! 2Sa.11.26 2Sa.11.27 | uriah bathsheba david | When did David take her?
After the mourning; she bore him a son, “and this thing which David had done, was displeasing to the Lord.” -/
theorem afterMourning (mourning taken : Nat) (h : mourning < taken) : mourning ≠ taken := by omega

/-! 2Sa.12.1 2Sa.12.2 2Sa.12.3 2Sa.12.4 | nathan david | What did the rich man take?
Sparing his own exceeding many sheep, he took the poor man’s one ewe lamb. -/
theorem oneLamb : poorFlock = 1 ∧ poorFlock < richFlock ∧ richFlock - 1 ≠ richFlock := by decide

/-! 2Sa.12.5 2Sa.12.7 | david nathan saul | What did David pronounce?
“The man that hath done this is a child of death … he shall restore the ewe fourfold.” “Thou art the man.” -/
theorem fourfold : 4 * poorFlock = 4 := by decide

/-! 2Sa.12.10 2Sa.12.11 2Sa.12.12 | david nathan | How is the judgment measured?
“Thou didst it secretly: but I will do this thing in the sight of all Israel.” The sword shall never depart from his house. -/
theorem openly (secretly openly : Bool) (h1 : secretly = true) (h2 : openly = true) : (secretly && openly) = true := by rw [h1, h2]; rfl

/-! 2Sa.12.13 2Sa.12.14 | david nathan | Did David die?
“I have sinned against the Lord.” “The Lord also hath taken away thy sin: thou shalt not die”; the child shall die. -/
theorem notDie (confessed dies : Bool) (h : dies = !confessed) (hc : confessed = true) : dies = false := by rw [h, hc]; rfl

/-! 2Sa.12.15 2Sa.12.16 2Sa.12.17 | nathan uriah david | How did David plead for the child?
He fasted and lay upon the ground and would not rise or eat. -/
theorem fasted (ate : Bool) (h : ate = false) : (!ate) = true := by rw [h]; rfl

/-! 2Sa.12.19 | david | How did David know the child was dead?
He saw his servants whispering. -/
theorem whispering (whispered : Bool) (h : whispered = true) : whispered = true := h

/-! 2Sa.12.25 | nathan solomon | What name did Nathan give?
Amiable to the Lord, “because the Lord loved him.” -/
theorem amiable : "Amiable to the Lord" ≠ "Salomon" := by decide

/-! 2Sa.12.26 2Sa.12.29 2Sa.12.30 2Sa.12.31 | joab ammon david | What was taken from Rabbath?
The king’s crown, a talent of gold with precious stones, and very much spoil. -/
theorem crown (talents : Nat) (h : talents = 1) : 0 < talents := by omega

/-! 2Sa.13.1 2Sa.13.2 2Sa.13.3 | amnon absalom tamar david jonadab-h3122g shimeah | Who counselled Amnon?
Jonadab the son of Semmaa, David’s brother, a very crafty man. -/
theorem jonadab : "Jonadab" ≠ "Amnon" := by decide

/-! 2Sa.13.5 2Sa.13.6 2Sa.13.7 2Sa.13.8 2Sa.13.9 2Sa.13.10 | jonadab-h3122g amnon david tamar | What was the pretext?
Amnon feigned sickness: let Thamar make two little messes in my sight. -/
theorem twoMesses : 2 = 1 + 1 := by decide

/-! 2Sa.13.11 2Sa.13.12 2Sa.13.13 2Sa.13.14 | amnon tamar | What did Thamar ask?
“Do not so, my brother … speak to the king, and he will not deny me to thee.” He would not hearken. -/
theorem notHeard (heard : Bool) (h : heard = false) : heard ≠ true := by rw [h]; decide

/-! 2Sa.13.16 2Sa.13.17 2Sa.13.18 | amnon tamar | What was the second wrong?
“This evil which now thou dost against me, in driving me away, is greater than that which thou didst before.” -/
theorem greaterEvil (first second : Nat) (h : first < second) : ¬ second ≤ first := by omega

/-! 2Sa.13.20 2Sa.13.21 2Sa.13.22 | absalom amnon tamar david | What did Absalom do?
He spoke to Amnon neither good nor evil, for he hated him. -/
theorem neither (good evil : Bool) (h1 : good = false) (h2 : evil = false) : (good || evil) = false := by rw [h1, h2]; rfl

/-! 2Sa.13.23 2Sa.13.24 2Sa.13.25 2Sa.13.26 2Sa.13.27 | absalom baal-hazor ephraim-h0669l david amnon | When did Absalom act?
After two years, at the sheep-shearing in Baalhasor; he pressed the king to send Amnon. -/
theorem twoYears : 2 * 12 = 24 := by decide

/-! 2Sa.13.28 2Sa.13.29 2Sa.13.30 | absalom amnon david | What rumour came to David?
“Absalom hath slain all the king’s sons, and there is not one of them left.” -/
theorem rumour (said actual : Nat) (h1 : said = 0) (h2 : actual = 1) : said ≠ actual := by omega

/-! 2Sa.13.32 2Sa.13.33 2Sa.13.34 2Sa.13.35 2Sa.13.36 | jonadab-h3122g shimeah amnon absalom david | What did Jonadab correct?
“Amnon only is dead”: Absalom had determined it since the day he defiled Thamar. -/
theorem onlyAmnon (dead : List String) (h : dead = ["Amnon"]) : dead.length = 1 := by rw [h]; rfl

/-! 2Sa.13.37 2Sa.13.38 2Sa.13.39 | absalom talmai ammihud-h5989j geshur david | How long was Absalom in Gessur?
Three years with Tholomai king of Gessur; David was comforted concerning Amnon. -/
theorem threeYears : 3 = 3 := rfl

/-! 2Sa.14.1 2Sa.14.2 2Sa.14.3 | joab zeruiah absalom tekoa | Whom did Joab send?
A wise woman of Thecua, feigning to be a mourner. -/
theorem wiseWoman : "Thecua" = "Thecua" := rfl

/-! 2Sa.14.4 2Sa.14.5 2Sa.14.6 2Sa.14.7 | tekoa david | What was the widow’s story?
Two sons quarrelled and one slew the other; the kindred would kill the survivor and quench her last spark. -/
theorem lastSpark (sons slain : Nat) (h1 : sons = 2) (h2 : slain = 1) : sons - slain = 1 := by omega

/-! 2Sa.14.8 2Sa.14.9 2Sa.14.10 2Sa.14.11 | tekoa david | What did the king swear?
“As the Lord liveth, there shall not one hair of thy son fall to the earth.” -/
theorem oneHair (fallen : Nat) (h : fallen = 0) : fallen = 0 := h

/-! 2Sa.14.12 2Sa.14.13 2Sa.14.15 2Sa.14.16 2Sa.14.17 | david absalom | How did she turn the case?
“Why hast thou thought such a thing against the people of God … that he will not bring home again his own exile?” -/
theorem turned (sonSpared absalomBanished : Bool) (h1 : sonSpared = true) (h2 : absalomBanished = true) :
    (sonSpared && absalomBanished) = true := by rw [h1, h2]; rfl

/-! 2Sa.14.18 2Sa.14.19 2Sa.14.20 | joab david | Who was behind it?
“Is not the hand of Joab with thee in all this?” “Thy servant Joab, commanded this.” -/
theorem joabsHand : "Joab" = "Joab" := rfl

/-! 2Sa.14.21 2Sa.14.22 2Sa.14.23 2Sa.14.24 | joab absalom geshur jerusalem | Did Absalom see the king?
Brought to Jerusalem, “let him not see my face.” -/
theorem notSeen (seen : Bool) (h : seen = false) : (!seen) = true := by rw [h]; rfl

/-! 2Sa.14.25 2Sa.14.26 2Sa.14.27 | absalom tamar-h8559i | How heavy was Absalom’s hair?
Two hundred sicles by the common weight when polled once a year; three sons and a daughter, Thamar. -/
theorem hair : 200 = 2 * 100 ∧ 3 + 1 = 4 := by decide

/-! 2Sa.14.28 2Sa.14.29 2Sa.14.30 2Sa.14.31 2Sa.14.32 2Sa.14.33 | absalom joab jerusalem | How did Absalom summon Joab?
After two years and two refusals, he set Joab’s barley on fire; then he saw the king. -/
theorem twoRefusals : 2 + 1 = 3 := by decide

end Bible.TwoSamuelHouse
