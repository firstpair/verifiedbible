import Bible.Catalog

namespace Bible.ActsCornelius

/-! Act.10.1 Act.10.2 Act.10.3 Act.10.4 | cornelius caesarea italy | Which actions does the vision recall about the centurion in Caesarea?
Cornelius belongs to the Italian band. The account describes his household’s reverence, his alms and his continual prayer. At about the ninth hour the messenger names both prayer and alms as remembered. The unit’s designation and the place where he is stationed are separate geographical references. -/
theorem memorial (station unit : Talmud.Person → Catalog.Entry)
    (prayer alms mentionedPrayer mentionedAlms : Talmud.Person → Prop)
    (army : station Catalog.cornelius = Catalog.caesarea ∧ unit Catalog.cornelius = Catalog.italy)
    (practice : prayer Catalog.cornelius ∧ alms Catalog.cornelius)
    (message : mentionedPrayer Catalog.cornelius ∧ mentionedAlms Catalog.cornelius) :
    station Catalog.cornelius ≠ unit Catalog.cornelius ∧ ∃ p, prayer p ∧ alms p ∧ mentionedPrayer p ∧ mentionedAlms p := by
  rw [army.1,army.2]
  exact ⟨by decide,Catalog.cornelius,practice.1,practice.2,message⟩

/-! Act.10.5 Act.10.6 Act.10.7 Act.10.8 Act.10.17 Act.10.18 Act.10.19 Act.10.20 Act.10.21 | cornelius joppa peter simon-g4613n | Does the size of the party at the seaside house agree with the dispatch?
Cornelius sends two household servants and one soldier to Joppe. They ask for Simon Peter at the house of Simon the tanner. While Peter considers his vision the Spirit tells him that three men seek him. The sum of the groups sent agrees with that announcement. -/
theorem delegation (sendsTo : Talmud.Person → Catalog.Entry)
    (host : Talmud.Person → Talmud.Person)
    (servants soldiers soughtBy : Talmud.Person → Nat)
    (destination : sendsTo Catalog.cornelius = Catalog.joppa)
    (address : host Catalog.peter = Catalog.«simon-g4613n»)
    (party : servants Catalog.cornelius = 2 ∧ soldiers Catalog.cornelius = 1)
    (message : soughtBy Catalog.peter = 3) :
    sendsTo Catalog.cornelius = Catalog.joppa ∧ host Catalog.peter = Catalog.«simon-g4613n» ∧ soughtBy Catalog.peter = servants Catalog.cornelius + soldiers Catalog.cornelius := by
  exact ⟨destination,address,by omega⟩

/-! Act.10.9 Act.10.10 Act.10.11 Act.10.12 Act.10.13 Act.10.14 Act.10.15 Act.10.16 | peter | Which two numbers describe different features of the vision?
While hungry at prayer about the sixth hour Peter sees what looks like a great linen sheet lowered by four corners, containing animals. He objects to eating what he has regarded as unclean and hears the reply about what God has cleansed. Three repetitions describe the event and four corners describe its vessel. -/
theorem sheet (prayerHour repetitions : Talmud.Person → Nat)
    (corners : Nat)
    (time : prayerHour Catalog.peter = 6)
    (form : corners = 4)
    (times : repetitions Catalog.peter = 3) :
    repetitions Catalog.peter < corners ∧ corners < prayerHour Catalog.peter := by
  omega

/-! Act.10.20 Act.10.21 Act.10.22 Act.10.23 Act.10.24 | cornelius judah peter joppa caesarea | Who receives whom on successive days?
Peter identifies himself to the men. They report the reputation of Cornelius among the Jews and the call for Peter to speak. He first gives them lodging, then travels with companions from Joppe. Cornelius waits at Caesarea with kinsmen and friends. Welcoming the messengers precedes arriving at the sender’s house. -/
theorem hospitality (reputedAmongPeopleOf : Talmud.Person → Talmud.Person → Prop)
    (starts waits : Talmud.Person → Catalog.Entry)
    (lodges leaves arrives : Talmud.Person → Nat)
    (report : reputedAmongPeopleOf Catalog.cornelius Catalog.judah)
    (places : starts Catalog.peter = Catalog.joppa ∧ waits Catalog.cornelius = Catalog.caesarea)
    (visit : lodges Catalog.peter < leaves Catalog.peter ∧ leaves Catalog.peter < arrives Catalog.peter) :
    reputedAmongPeopleOf Catalog.cornelius Catalog.judah ∧ starts Catalog.peter = Catalog.joppa ∧ waits Catalog.cornelius = Catalog.caesarea ∧ lodges Catalog.peter < arrives Catalog.peter := by
  exact ⟨report,places.1,places.2,by omega⟩

/-! Act.10.25 Act.10.26 Act.10.27 Act.10.28 Act.10.29 | peter cornelius judah | What does Peter apply the vision to when he enters?
Cornelius falls at Peter’s feet. Peter raises him and declares that he too is a man. Describing the difficulty of a Jew visiting another nation, Peter tells the assembly that he is to call no man common or unclean. That universal statement applies to the host he has just lifted up. -/
theorem threshold (raises belongsToPeopleOf : Talmud.Person → Talmud.Person → Prop)
    (human callCommon callUnclean : Talmud.Person → Prop)
    (gesture : raises Catalog.peter Catalog.cornelius)
    (shared : human Catalog.peter ∧ human Catalog.cornelius)
    (custom : belongsToPeopleOf Catalog.peter Catalog.judah)
    (lesson : ∀ p, human p → ¬ callCommon p ∧ ¬ callUnclean p) :
    raises Catalog.peter Catalog.cornelius ∧ belongsToPeopleOf Catalog.peter Catalog.judah ∧ ¬ callCommon Catalog.cornelius ∧ ¬ callUnclean Catalog.cornelius ∧ ¬ callCommon Catalog.peter := by
  exact ⟨gesture,custom,(lesson _ shared.2).1,(lesson _ shared.2).2,(lesson _ shared.1).1⟩

/-! Act.10.30 Act.10.31 Act.10.32 Act.10.33 Act.10.3 Act.10.4 Act.10.5 Act.10.6 | cornelius joppa peter simon-g4613n | Which identifying details recur in Cornelius’s own account?
Cornelius dates his vision to prayer at the ninth hour four days earlier. He repeats the message about prayer and alms and the instruction to send for Peter at the tanner’s house beside the sea. The place, guest and host in his report agree with the narrator’s directions. He has assembled those ready to hear. -/
theorem recollection (narration report : Talmud.Person → Catalog.Entry × Talmud.Person × Talmud.Person)
    (original : narration Catalog.cornelius = (Catalog.joppa,Catalog.peter,Catalog.«simon-g4613n»))
    (retold : report Catalog.cornelius = (Catalog.joppa,Catalog.peter,Catalog.«simon-g4613n»)) :
    report Catalog.cornelius = narration Catalog.cornelius := by
  exact retold.trans original.symm

/-! Act.10.34 Act.10.35 Act.10.36 | peter jesus israel | Does a message sent to Israel limit acceptance to one nation?
Peter states a rule for every nation concerning those who fear God and do justice. The word sent to Israel preaches peace by Jesus Christ, whom he calls Lord of all. Applying the rule to someone outside Israel does not require changing the first addressees of the message. -/
theorem anyNation (fear just accepted : Talmud.Person → Prop)
    (sentByToChildren : Talmud.Person → Talmud.Person → Prop)
    (teaches : Talmud.Person → Prop)
    (speech : teaches Catalog.peter)
    (message : sentByToChildren Catalog.jesus Catalog.israel)
    (rule : ∀ p, fear p → just p → accepted p) :
    teaches Catalog.peter ∧ sentByToChildren Catalog.jesus Catalog.israel ∧ ¬ ∃ p, fear p ∧ just p ∧ ¬ accepted p := by
  grind

/-! Act.10.37 Act.10.38 Act.10.39 | jesus nazareth john galilee judea judah jerusalem | Where does Peter put the beginning of the public report?
Peter dates the beginning in Galilee after the baptism preached by John. The word spreads through Judea. He names Jesus of Nazareth, describes healing and claims witness to his works in the land of the Jews and Jerusalem before the death on the tree. This chronology distinguishes the proclamation of baptism from the report of the works. -/
theorem witnessRange (baptism : Talmud.Person → Nat)
    (report : Catalog.Entry → Nat)
    (town : Talmud.Person → Catalog.Entry)
    (witnessIn : Catalog.Entry → Prop)
    (witnessAmong : Talmud.Person → Prop)
    (origin : town Catalog.jesus = Catalog.nazareth)
    (dates : baptism Catalog.john < report Catalog.galilee ∧ report Catalog.galilee ≤ report Catalog.judea)
    (scope : witnessAmong Catalog.judah ∧ witnessIn Catalog.jerusalem) :
    town Catalog.jesus = Catalog.nazareth ∧ witnessAmong Catalog.judah ∧ witnessIn Catalog.jerusalem ∧ baptism Catalog.john < report Catalog.judea := by
  exact ⟨origin,scope.1,scope.2,by omega⟩

/-! Act.10.39 Act.10.40 Act.10.41 Act.10.42 Act.10.43 |  | Are the appointed witnesses the whole audience of the proclamation?
Peter distinguishes the witnesses who ate and drank with Jesus after the third-day raising from the people to whom they must preach. The charge to announce the judge of living and dead and the promise of remission to everyone who believes reach beyond the witnesses. Given a hearer outside the first group, the promise still applies if that hearer believes. -/
theorem audiences (seen hears believes forgiven : Talmud.Person → Prop)
    (promise : ∀ p, believes p → forgiven p)
    (wider : ∃ p, hears p ∧ ¬ seen p) : ∃ p, hears p ∧ ¬ seen p ∧ (believes p → forgiven p) := by
  obtain ⟨p,h,s⟩ := wider
  exact ⟨p,h,s,promise p⟩

/-! Act.10.44 Act.10.45 Act.10.46 Act.10.47 Act.10.48 | peter gentile cornelius jesus | What evidence does Peter give against withholding water?
While Peter is speaking, the Spirit comes on those hearing him. His companions hear tongues and praise from Gentiles in Cornelius’s gathering. Peter appeals to their receiving the same gift and commands baptism in the name of Jesus Christ. His question is modelled as a rule against refusing water for those who received the Spirit. -/
theorem water (speaks : Talmud.Person → Prop)
    (astonishedAt : Catalog.Entry → Prop)
    (received refuseWater : Talmud.Person → Prop)
    (ordersInName : Talmud.Person → Talmud.Person → Prop)
    (time : speaks Catalog.peter)
    (audience : astonishedAt Catalog.gentile)
    (gift : received Catalog.cornelius)
    (question : ∀ p, received p → ¬ refuseWater p)
    (order : ordersInName Catalog.peter Catalog.jesus) :
    speaks Catalog.peter ∧ astonishedAt Catalog.gentile ∧ ¬ refuseWater Catalog.cornelius ∧ ordersInName Catalog.peter Catalog.jesus := by
  exact ⟨time,audience,question _ gift,order⟩

end Bible.ActsCornelius
