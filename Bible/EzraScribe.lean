namespace Bible.EzraScribe

-- The heads of families who came up with Esdras and the men with each (8:3–14).
def company : List (String × Nat) :=
  [("Pharos", 150), ("Phahath Moab", 200), ("Sechenias", 300), ("Adan", 50), ("Alam", 70), ("Saphatia", 80),
   ("Joab", 218), ("Selomith", 160), ("Bebai", 28), ("Azgad", 110), ("Adonicam", 60), ("Begui", 70)]

/-! Ezr.7.1 Ezr.7.2 Ezr.7.3 Ezr.7.4 Ezr.7.5 | artaxerxes azariah-h5838l ezra hilkiah persia seraiah ahitub-h0285i shallum zadok-h6659i amariah-h0568h azariah-h5838k meraioth bukki uzzi zerahiah aaron abishua eleazar phinehas | From whom did Esdras descend?
Through sixteen fathers from Saraias back to Aaron the chief priest. -/
theorem descent : ["Saraias", "Azarias", "Helcias", "Sellum", "Sadoc", "Achitob", "Amarias", "Azarias", "Maraioth", "Zarahias", "Ozi", "Bocci", "Abisue", "Phinees", "Eleazar", "Aaron"].length = 16 := by decide

/-! Ezr.7.6 Ezr.7.7 Ezr.7.8 Ezr.7.9 Ezr.7.10 | babylon ezra israel moses artaxerxes jerusalem levi | How long was the journey?
From the first day of the first month to the first day of the fifth: four months. -/
theorem fourMonths : 5 - 1 = 4 := by decide

/-! Ezr.7.11 Ezr.7.12 Ezr.7.13 Ezr.7.14 Ezr.7.15 Ezr.7.16 Ezr.7.17 Ezr.7.18 Ezr.7.19 Ezr.7.20 | artaxerxes ezra israel jerusalem levi judea babylon | Whom did Artaxerxes send with Esdras?
All of Israel, priests and Levites who wished to go, with the silver and gold freely offered. -/
theorem willing (wished goes : Bool) (h : goes = wished) (hw : wished = true) : goes = true := by rw [h, hw]

/-! Ezr.7.21 Ezr.7.22 Ezr.7.23 Ezr.7.24 | artaxerxes euphrates ezra levi | What limits did the king set?
A hundred talents of silver, a hundred cores of wheat, a hundred bates of wine and of oil, and salt without measure. -/
theorem limits : [100, 100, 100, 100].sum = 400 := by decide

/-! Ezr.7.25 Ezr.7.26 Ezr.7.27 Ezr.7.28 | euphrates ezra jerusalem israel | What was Esdras to do?
Appoint judges and teach the law; whoever will not do it, judgment shall be executed on him. -/
theorem judges (keeps judged : Bool) (h : judged = !keeps) (hk : keeps = false) : judged = true := by rw [h, hk]; rfl

/-! Ezr.8.1 Ezr.8.2 Ezr.8.3 Ezr.8.4 Ezr.8.5 Ezr.8.6 Ezr.8.7 Ezr.8.8 Ezr.8.9 Ezr.8.10 Ezr.8.11 Ezr.8.12 Ezr.8.13 Ezr.8.14 | artaxerxes babylon daniel-h1841g david gershom-h1647i hattush-h2407h ithamar phinehas parosh-h6551h shecaniah-h7935j zechariah-h2148q eliehoenai-h0454g pahath-moab zerahiah-h2228h jahaziel-h3166k shecaniah-h7935k zattu adin ebed-h5651h jonathan-h3129h athaliah-h6271i elam-h5867b jeshaiah-h3470i michael-h4317p shephatiah zebadiah-h2069n jehiel-h3171n joab-h3097j obadiah-h5662p bani-h1137q josiphiah shelomith-h8019h bebai bebai-h0893h zechariah-h2148r azgad hakkatan johanan-h3110k adonikam eliphelet-h0467k jeuel-h3273n shemaiah-h8098n bigvai uthai-h5793h zaccur-h2139k | How many men came up with Esdras?
A thousand four hundred and ninety-six, under twelve heads of families. -/
theorem men : (company.map (·.2)).sum = 1496 ∧ company.length = 12 := by decide

/-! Ezr.8.15 Ezr.8.16 Ezr.8.17 Ezr.8.18 Ezr.8.19 Ezr.8.20 | ahava levi ariel-h0740g eliezer-h0461m elnathan-h0494h elnathan-h0494i elnathan-h0494j jarib-h3402g joiarib-h3114h meshullam-h4918o nathan-h5416k shemaiah-h8098o zechariah-h2148s casiphia iddo-h0112 israel mahli sherebiah hashabiah jeshaiah-h3470j merari david | Whom did they find missing at the river Ahava?
The sons of Levi; Eddo sent Sarabias, Hasabias and two hundred and twenty Nathinites. -/
theorem levites : 0 < 220 := by decide

/-! Ezr.8.21 Ezr.8.22 Ezr.8.23 | ahava | Why did Esdras fast?
He was ashamed to ask the king for horsemen, having said: the hand of our God is upon all that seek him. -/
theorem ashamed (asked : Bool) (h : asked = false) : (!asked) = true := by rw [h]; rfl

/-! Ezr.8.24 Ezr.8.25 Ezr.8.26 Ezr.8.27 Ezr.8.28 Ezr.8.29 Ezr.8.30 | hashabiah sherebiah israel jerusalem levi | What was weighed to the twelve priests?
Six hundred and fifty talents of silver, a hundred talents of gold and twenty cups of a thousand solids. -/
theorem weighed : 650 + 100 = 750 ∧ 2 + 10 = 12 := by decide

/-! Ezr.8.31 Ezr.8.32 Ezr.8.33 Ezr.8.34 Ezr.8.35 Ezr.8.36 | ahava jerusalem binnui-h1131h eleazar-h0499k jeshua-h3442k jozabad-h3107m levi meremoth noadiah phinehas-h6372i uriah-h0223h israel euphrates | What did the returned exiles offer?
Twelve calves, ninety-six rams, seventy-seven lambs and twelve he goats: twelve for Israel and its multiples. -/
theorem offering : 96 = 12 * 8 ∧ 12 + 96 + 77 + 12 = 197 := by decide

/-! Ezr.9.1 Ezr.9.2 Ezr.9.3 Ezr.9.4 Ezr.9.5 | ammon amorites canaan egypt heth israel jebusites levi moab perizzites | What did Esdras do on hearing of the mingling?
Rent his mantle, plucked his hair and sat mourning until the evening sacrifice. -/
theorem mourning : ["rent his mantle", "plucked his hair", "sat mourning"].length = 3 := by decide

/-! Ezr.9.6 Ezr.9.7 Ezr.9.8 Ezr.9.9 | jerusalem judea persia | What had God left them?
A remnant and a pin in his holy place, and a little life in their bondage. -/
theorem remnant (left : Nat) (h : 0 < left) : left ≠ 0 := by omega

/-! Ezr.9.10 Ezr.9.11 Ezr.9.12 Ezr.9.13 Ezr.9.14 Ezr.9.15 | israel | What does Esdras confess?
“Thou art just: for we remain yet to be saved as at this day … none can stand before thee.” -/
theorem just (stands : Bool) (h : stands = false) : stands ≠ true := by rw [h]; decide

/-! Ezr.10.1 Ezr.10.2 Ezr.10.3 Ezr.10.4 Ezr.10.5 | ezra israel elam-h5867b jehiel-h3171o shecaniah-h7935l levi | What did Sechenias propose?
A covenant to put away the strange wives: “there is yet hope in Israel.” -/
theorem hope (hope : Bool) (h : hope = true) : hope = true := h

/-! Ezr.10.6 Ezr.10.7 Ezr.10.8 | eliashib-h0475i ezra jehohanan-h3076m jerusalem judah | What if one did not come in three days?
His substance forfeited and he cast out of the company of the captivity. -/
theorem threeDays (came forfeit : Bool) (h : forfeit = !came) (hc : came = false) : forfeit = true := by rw [h, hc]; rfl

/-! Ezr.10.9 Ezr.10.10 Ezr.10.11 Ezr.10.12 Ezr.10.13 Ezr.10.14 Ezr.10.15 | benjamin jerusalem judah ezra israel asahel-h6214j jahzeiah jonathan-h3129i levi meshullam-h4918p shabbethai tikvah-h8616h | Why was the matter delayed?
It was the ninth month, the twentieth day, in great rain; the people could not stand without. -/
theorem rain : 9 * 30 > 20 := by decide

/-! Ezr.10.16 Ezr.10.17 Ezr.10.18 Ezr.10.19 | ezra eliezer-h0461n gedaliah-h1436a jarib jeshua-h3442g jozadak maaseiah-h4641l | When did they finish?
From the first day of the tenth month to the first day of the first month: three months. -/
theorem threeMonths : 13 - 10 = 3 := by decide

/-! Ezr.10.20 Ezr.10.21 Ezr.10.22 Ezr.10.23 Ezr.10.24 Ezr.10.25 Ezr.10.26 Ezr.10.27 Ezr.10.28 Ezr.10.29 Ezr.10.30 Ezr.10.31 Ezr.10.32 Ezr.10.33 Ezr.10.34 Ezr.10.35 Ezr.10.36 Ezr.10.37 Ezr.10.38 Ezr.10.39 Ezr.10.40 Ezr.10.41 Ezr.10.42 Ezr.10.43 Ezr.10.44 | hanani-h2607i immer zebadiah-h2069o elijah-h0452i harim jehiel-h3171p maaseiah-h4641m shemaiah-h8098p uzziah-h5818j elasah elioenai-h0454j ishmael-h3458l jozabad-h3107n maaseiah-h4641n nethanel-h5417n pashhur eliezer-h0461o jozabad-h3107o judah-h3063h kelaiah levi pethahiah-h6611h shimei-h8096r eliashib-h0475j shallum-h7967o telem uri-h0221i benaiah-h1141n eleazar-h0499l israel izziah malchijah-h4441j malchijah-h4441k mijamin-h4326h parosh ramiah abdi-h5660i elam-h5867b elijah-h0452j jehiel-h3171q jeremoth-h3406p mattaniah-h4983k zechariah-h2148t aziza eliashib-h0475k elioenai-h0454k jeremoth-h3406q mattaniah-h4983l zabad-h2066j zattu athlai bebai hananiah-h2608r jehohanan-h3076n zabbai adaiah-h5718k bani-h1137q jashub-h3437g jeremoth-h3406r malluch-h4409h meshullam-h4918q sheal adna benaiah-h1141o bezalel-h1212h binnui chelal maaseiah-h4641o manasseh-h4519i mattaniah-h4983m pahath-moab eliezer-h0461p isshijah malchijah-h4441l shemaiah-h8098q shimeon benjamin-h1144i malluch-h4409i shemariah-h8114i eliphelet-h0467l hashum jeremai manasseh-h4519j mattattah mattenai shimei-h8096s zabad-h2066k amram-h6019h bani-h1137j maadai uel bedeiah benaiah-h1141p cheluhi eliashib-h0475l meremoth-h4822h vaniah jaasu mattaniah-h4983n mattenai-h4982h bani-h1137k binnui-h1131j shimei-h8096t adaiah-h5718l nathan-h5416l shelemiah-h8018g machnadebai sharai shashai azarel-h5832i shelemiah-h8018h shemariah-h8114j amariah-h0568l joseph-h3130j shallum-h7967p benaiah-h1141q jaddai jeiel-h3273o joel-h3100r mattithiah-h4993i nebo-h5015g zabad-h2066l zebina | Who were found with strange wives?
Priests, Levites, singers, porters and men of Israel, each named by family. -/
theorem named : ["priests", "Levites", "singers", "porters", "Israel"].length = 5 := by decide

end Bible.EzraScribe
