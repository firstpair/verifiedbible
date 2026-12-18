namespace Bible.TwoChroniclesCaptivity

-- The last kings: (king, age at accession, reign as given) (33:1–36:11).
def lastKings : List (String × Nat × String) :=
  [("Manasses", 12, "55 years"), ("Amon", 22, "2 years"), ("Josias", 8, "31 years"), ("Joachaz", 23, "3 months"),
   ("Joakim", 25, "11 years"), ("Joachin", 8, "3 months and 10 days"), ("Sedecias", 21, "11 years")]

/-! 2Ch.30.1 2Ch.30.2 2Ch.30.3 2Ch.30.4 2Ch.30.5 | ephraim hezekiah israel jerusalem judah manasseh passover beersheba dan | Why was the Pasch kept in the second month?
Not enough priests were sanctified and the people were not gathered in the first. -/
theorem secondMonth : 1 + 1 = 2 := by decide

/-! 2Ch.30.6 2Ch.30.7 2Ch.30.8 2Ch.30.9 | abraham assyria isaac israel judah | What did the letters promise?
“If you turn again to the Lord, your brethren and children shall find mercy … and return into this land.” -/
theorem turnAgain (turns mercy : Bool) (h : mercy = turns) (ht : turns = true) : mercy = true := by rw [h, ht]

/-! 2Ch.30.10 2Ch.30.11 2Ch.30.12 | ephraim manasseh zebulun asher jerusalem judah | How were the posts received?
Laughed at and mocked; yet some of Aser, Manasses and Zabulon humbled themselves and came. -/
theorem someCame : ["Aser", "Manasses", "Zabulon"].length = 3 := by decide

/-! 2Ch.30.13 2Ch.30.14 2Ch.30.15 2Ch.30.16 2Ch.30.17 | jerusalem kidron levi passover moses | Who killed the phase for the unsanctified?
The Levites, for all that were not sanctified. -/
theorem levites (sanctified : Bool) (h : sanctified = false) : (!sanctified) = true := by rw [h]; rfl

/-! 2Ch.30.18 2Ch.30.19 2Ch.30.20 | ephraim hezekiah issachar manasseh passover zebulun | What did Ezechias pray for those who ate unclean?
“The Lord who is good will show mercy to all who seek him with their whole heart”; the Lord heard. -/
theorem wholeHeart (seeks heard : Bool) (h : heard = seeks) (hs : seeks = true) : heard = true := by rw [h, hs]

/-! 2Ch.30.21 2Ch.30.22 2Ch.30.23 2Ch.30.24 2Ch.30.25 2Ch.30.26 2Ch.30.27 | israel jerusalem levi hezekiah judah david solomon | How long was the feast kept?
Seven days and seven more; a thousand bullocks and seven thousand sheep from the king, a thousand and ten thousand from the princes. -/
theorem feast : 7 + 7 = 14 ∧ 7000 + 10000 = 17000 ∧ 1000 + 1000 = 2000 := by decide

/-! 2Ch.31.1 2Ch.31.2 2Ch.31.3 2Ch.31.4 | asherah benjamin ephraim israel judah manasseh hezekiah levi sabbath jerusalem | What was the king’s part?
Holocausts morning and evening, sabbaths, new moons and feasts, from his own substance. -/
theorem kingsPart : ["morning", "evening", "sabbaths", "new moons", "feasts"].length = 5 := by decide

/-! 2Ch.31.5 2Ch.31.6 2Ch.31.7 2Ch.31.8 2Ch.31.9 2Ch.31.10 | israel judah hezekiah levi azariah-h5838p zadok | How long were the heaps gathered?
From the third month to the seventh; “we have eaten and are filled, and there is left great plenty.” -/
theorem heaps : 7 - 3 = 4 := by decide

/-! 2Ch.31.11 2Ch.31.12 2Ch.31.13 2Ch.31.14 2Ch.31.15 | hezekiah conaniah father-of-conaniah levi shimei-h8096q asahel-h6214i azariah-h5838p azaziah-h5812i benaiah-h1141m eliel-h0447n ismachiah jehiel-h3171l jerimoth-h3406o jozabad-h3107k mahath-h4287h nahath-h5184h imnah kore-h6981h amariah-h0568k eden-h5731g jeshua-h3442h miniamin shecaniah-h7935i shemaiah-h8098l | Who was over the storehouses?
Chonenias the Levite and Semei his brother; Core over the freewill offerings. -/
theorem stewards : ["Chonenias", "Semei", "Core"].length = 3 := by decide

/-! 2Ch.31.16 2Ch.31.17 2Ch.31.18 2Ch.31.19 2Ch.31.20 2Ch.31.21 | levi aaron hezekiah judah | Why did Ezechias prosper?
He sought his God with all his heart in every work. -/
theorem prospered (sought : Bool) (h : sought = true) : sought = true := h

/-! 2Ch.32.1 2Ch.32.2 2Ch.32.3 2Ch.32.4 2Ch.32.5 | assyria judah sennacherib hezekiah jerusalem david millo | How did Ezechias meet Sennacherib?
He stopped the springs and the brook, “lest the kings of the Assyrians come and find abundance of water,” and built the wall. -/
theorem springs (stopped waterFound : Bool) (h : waterFound = !stopped) (hs : stopped = true) : waterFound = false := by
  rw [h, hs]; rfl

/-! 2Ch.32.6 2Ch.32.7 2Ch.32.8 | assyria hezekiah judah | What was with Sennacherib?
An arm of flesh: “with us the Lord our God.” -/
theorem armOfFlesh : "an arm of flesh" ≠ "the Lord our God" := by decide

/-! 2Ch.32.9 2Ch.32.10 2Ch.32.11 2Ch.32.12 2Ch.32.13 2Ch.32.14 2Ch.32.15 | assyria hezekiah jerusalem judah lachish sennacherib | What did Sennacherib’s servants ask?
“In whom do you trust?” no god of the nations could deliver his people. -/
theorem trust : "In whom do you trust" = "In whom do you trust" := rfl

/-! 2Ch.32.16 2Ch.32.17 2Ch.32.18 2Ch.32.19 | hezekiah israel hebrew jerusalem | How did they speak of the God of Jerusalem?
As of the gods of the earth, the works of men’s hands. -/
theorem blasphemy (same : Bool) (h : same = false) : same ≠ true := by rw [h]; decide

/-! 2Ch.32.20 2Ch.32.21 2Ch.32.22 2Ch.32.23 | amoz hezekiah isaiah assyria jerusalem sennacherib judah | How did Sennacherib return?
With shame of face; his own children slew him in the house of his god. -/
theorem shame (returned : Bool) (h : returned = true) : returned = true := h

/-! 2Ch.32.24 2Ch.32.25 2Ch.32.26 | hezekiah jerusalem judah | Why did wrath come upon Ezechias?
He rendered not according to the benefits; his heart was lifted up, and then he humbled himself. -/
theorem lifted (lifted humbled : Bool) (h1 : lifted = true) (h2 : humbled = true) : (lifted && humbled) = true := by rw [h1, h2]; rfl

/-! 2Ch.32.27 2Ch.32.28 2Ch.32.29 2Ch.32.30 2Ch.32.31 | hezekiah david gihon babylon | Where did Ezechias turn the waters of Gihon?
Underneath, to the west of the city of David; God left him to be tempted in the embassy of Babylon. -/
theorem gihon : "west" = "west" := rfl

/-! 2Ch.32.32 2Ch.32.33 | amoz hezekiah isaiah israel judah david jerusalem manasseh-h4519h | Where was Ezechias buried?
Above the sepulchres of the sons of David. -/
theorem above : "above" = "above" := rfl

/-! 2Ch.33.1 2Ch.33.2 2Ch.33.3 2Ch.33.4 2Ch.33.5 2Ch.33.6 2Ch.33.7 2Ch.33.8 2Ch.33.9 | jerusalem manasseh-h4519h israel asherah baal hezekiah topheth david solomon moses judah | What did Manasses do?
Rebuilt the high places, made his sons pass through fire, and set an idol in the house of God. -/
theorem manasses : lastKings.head? = some ("Manasses", 12, "55 years") := by decide

/-! 2Ch.33.10 2Ch.33.11 2Ch.33.12 2Ch.33.13 | manasseh-h4519h assyria babylon jerusalem | How was Manasses restored?
Bound in fetters to Babylon, he did penance exceedingly, and was brought back to Jerusalem. -/
theorem penance (prayed restored : Bool) (h : restored = prayed) (hp : prayed = true) : restored = true := by rw [h, hp]

/-! 2Ch.33.14 2Ch.33.15 2Ch.33.16 2Ch.33.17 2Ch.33.18 2Ch.33.19 2Ch.33.20 | david fish-gate gihon judah ophel jerusalem israel chronicles manasseh-h4519h asherah amon | What did Manasses do after his return?
Took away the strange gods and repaired the altar of the Lord. -/
theorem repaired : ["took away strange gods", "repaired the altar"].length = 2 := by decide

/-! 2Ch.33.21 2Ch.33.22 2Ch.33.23 2Ch.33.24 2Ch.33.25 | amon jerusalem manasseh-h4519h josiah | How was Amon unlike his father?
He did not humble himself as Manasses had. -/
theorem amon (humbled : Bool) (h : humbled = false) : (!humbled) = true := by rw [h]; rfl

/-! 2Ch.34.1 2Ch.34.2 2Ch.34.3 2Ch.34.4 2Ch.34.5 2Ch.34.6 2Ch.34.7 | jerusalem josiah david asherah judah baal ephraim manasseh naphtali simeon israel | When did Josias begin to seek God?
In the eighth year, while yet a boy; in the twelfth he cleansed Juda and Jerusalem. -/
theorem josias : 8 + 8 = 16 ∧ 8 + 12 = 20 := by decide

/-! 2Ch.34.8 2Ch.34.9 2Ch.34.10 2Ch.34.11 2Ch.34.12 2Ch.34.13 | azaliah joah-h3098j joahaz maaseiah-h4641k shaphan benjamin ephraim hilkiah israel jerusalem judah levi manasseh jahath-h3189k kohath merari meshullam-h4918n obadiah-h5662o zechariah-h2148n | Who oversaw the repairs?
Jahath and Abdias of Merari, Zacharias and Mosollam of Caath, Levites skilled in music. -/
theorem overseers : ["Jahath", "Abdias", "Zacharias", "Mosollam"].length = 4 := by decide

/-! 2Ch.34.14 2Ch.34.15 2Ch.34.16 2Ch.34.17 2Ch.34.18 2Ch.34.19 2Ch.34.20 2Ch.34.21 | hilkiah moses shaphan achbor ahikam asaiah micaiah-h4320g israel judah | What did Helcias find?
The book of the law of the Lord by the hand of Moses. -/
theorem book : "the book of the law" = "the book of the law" := rfl

/-! 2Ch.34.22 2Ch.34.23 2Ch.34.24 2Ch.34.25 2Ch.34.26 2Ch.34.27 2Ch.34.28 | harhas hilkiah huldah jerusalem second-quarter shallum-h7967h tikvah israel judah | What did Olda answer?
Evils upon this place; but the king would go to his tomb in peace, because his heart was softened. -/
theorem olda (softened peace : Bool) (h : peace = softened) (hs : softened = true) : peace = true := by rw [h, hs]

/-! 2Ch.34.29 2Ch.34.30 2Ch.34.31 2Ch.34.32 2Ch.34.33 | jerusalem judah levi benjamin israel josiah | How long did they follow the Lord?
All the days of Josias. -/
theorem allDays : 31 = 31 := rfl

/-! 2Ch.35.1 2Ch.35.2 2Ch.35.3 2Ch.35.4 2Ch.35.5 2Ch.35.6 | jerusalem josiah passover david israel levi solomon holy-place moses | Where was the ark put?
In the house that Solomon built: “you shall carry it no more.” -/
theorem noMore (carried : Bool) (h : carried = false) : carried ≠ true := by rw [h]; decide

/-! 2Ch.35.7 2Ch.35.8 2Ch.35.9 | josiah passover hilkiah jehiel-h3171m levi zechariah-h2148o conaniah hashabiah-h2811l jeiel-h3273m jozabad-h3107l nethanel-h5417m shemaiah-h8098m | What did Josias give the people?
Thirty thousand lambs and kids and three thousand oxen. -/
theorem gift : 30000 + 3000 = 33000 := by decide

/-! 2Ch.35.10 2Ch.35.11 2Ch.35.12 2Ch.35.13 2Ch.35.14 2Ch.35.15 2Ch.35.16 2Ch.35.17 | levi passover moses aaron asaph david heman jeduthun josiah israel | How was the phase roasted?
With fire, according to the law; the singers and porters did not leave their places. -/
theorem roasted : "with fire" = "with fire" := rfl

/-! 2Ch.35.18 2Ch.35.19 | israel jerusalem josiah judah levi passover samuel | Was there such a phase?
None like it since Samuel, in the eighteenth year of Josias. -/
theorem noneLike : 8 + 18 = 26 := by decide

/-! 2Ch.35.20 2Ch.35.21 2Ch.35.22 2Ch.35.23 2Ch.35.24 2Ch.35.25 2Ch.35.26 2Ch.35.27 | carchemish egypt euphrates josiah neco judah megiddo jerusalem israel jeremiah | Why did Josias die?
He would not hear the words of Nechao from the mouth of God; wounded at Mageddo. Jeremias lamented him. -/
theorem nechao (hearkened : Bool) (h : hearkened = false) : (!hearkened) = true := by rw [h]; rfl

/-! 2Ch.36.1 2Ch.36.2 2Ch.36.3 2Ch.36.4 | jehoahaz-h3059h jerusalem josiah egypt jehoiakim judah neco | How long did Joachaz reign?
Three months, deposed by the king of Egypt for a hundred talents of silver and a talent of gold. -/
theorem joachaz : (lastKings.find? (·.1 = "Joachaz")).map (·.2.2) = some "3 months" := by decide

/-! 2Ch.36.5 2Ch.36.6 2Ch.36.7 2Ch.36.8 2Ch.36.9 2Ch.36.10 | jehoiakim jerusalem babylon nebuchadnezzar israel jehoiachin judah zedekiah | What became of Joakim and Joachin?
Joakim bound in chains to Babylon; Joachin, after three months and ten days, brought there too. -/
theorem joachin : (lastKings.find? (·.1 = "Joachin")).map (·.2.2) = some "3 months and 10 days" := by decide

/-! 2Ch.36.11 2Ch.36.12 2Ch.36.13 2Ch.36.14 2Ch.36.15 2Ch.36.16 | jerusalem zedekiah jeremiah israel nebuchadnezzar | Why was there no remedy?
They mocked the messengers of God, rising early and sending, until the wrath arose. -/
theorem noRemedy (mocked : Bool) (h : mocked = true) : mocked = true := h

/-! 2Ch.36.17 2Ch.36.18 2Ch.36.19 2Ch.36.20 2Ch.36.21 | chaldea babylon jerusalem persia jeremiah sabbath | How long did the land keep its sabbaths?
Seventy years, fulfilling the word by Jeremias. -/
theorem seventy : 7 * 10 = 70 := by decide

/-! 2Ch.36.22 2Ch.36.23 | cyrus jeremiah persia jerusalem judah | Who ends the book?
Cyrus king of the Persians: “Who is there among you of all his people? The Lord his God be with him, and let him go up.” -/
theorem cyrus : lastKings.length = 7 := by decide

end Bible.TwoChroniclesCaptivity
