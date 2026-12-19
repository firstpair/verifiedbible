import Bible.Catalog

namespace Bible.IsaiahReturn

/-! Isa.46.1 Isa.46.2 Isa.46.3 Isa.46.4 | bel nebo-h5015b israel nebo | Which way does the burden travel in the comparison with Bel and Nebo?
The images of Bel and Nebo are themselves loads on weary animals. The house of Jacob is addressed as a people carried from the womb to grey hairs. The two age bounds refer to the same recipient. Nebo here is the idol entry, distinct from the place in the burden of Moab. -/
theorem carriers (load : Catalog.Entry → Prop)
    (carried : Talmud.Person → Nat → Prop)
    (birth old : Nat)
    (idols : load Catalog.bel ∧ load Catalog.«nebo-h5015b»)
    (span : birth ≤ old)
    (promise : ∀ t, birth ≤ t → t ≤ old → carried Catalog.israel t) :
    load Catalog.bel ∧ load Catalog.«nebo-h5015b» ∧ Catalog.«nebo-h5015b» ≠ Catalog.nebo ∧ carried Catalog.israel birth ∧ carried Catalog.israel old := by
  exact ⟨idols.1,idols.2,by decide,promise _ (Nat.le_refl _) span,promise _ span (Nat.le_refl _)⟩

/-! Isa.46.5 Isa.46.6 Isa.46.7 Isa.46.8 |  | What does the stability of the goldsmith’s work fail to establish?
The image is carried on shoulders and set in place, where it stays. Its worshippers cry out and get no help. Remaining where it is set gives no sufficient test for hearing or deliverance. -/
theorem place (stays hears helps : Prop)
    (fixed : stays)
    (silence : ¬ hears ∧ ¬ helps) : ¬ (stays → hears ∨ helps) := by
  grind

/-! Isa.46.9 Isa.46.10 Isa.46.11 Isa.46.12 | jerusalem israel | Are those called far from justice outside the scope of the announcement?
The speaker recalls a purpose announced from the beginning and the calling of a distant agent. The hardhearted are told to hear that justice is near. Salvation is placed in Sion and glory in Israel. Remoteness of a hearer and nearness of the promised action concern different subjects. -/
theorem near (far hears : Nat → Prop)
    (salvation : Catalog.Entry → Prop)
    (glory : Talmud.Person → Prop)
    (summons : ∀ p, far p → hears p)
    (pledge : salvation Catalog.jerusalem ∧ glory Catalog.israel) :
    ∀ p, far p → hears p ∧ salvation Catalog.jerusalem ∧ glory Catalog.israel := by
  exact fun p h => ⟨summons p h,pledge⟩

/-! Isa.47.1 Isa.47.2 Isa.47.3 Isa.47.4 Isa.47.5 | babylon chaldea israel | Who is told to leave the throne and cross the rivers?
The opening calls the woman daughter of Babylon and daughter of the Chaldeans. Grinding grain and crossing rivers accompany loss of rank. The intervening identification of the Holy One of Israel as redeemer does not introduce a second woman to receive the order. -/
theorem mill (daughter : Nat → Catalog.Entry → Prop)
    (crosses silent : Nat → Prop)
    (redeemerOf : Talmud.Person → Prop)
    (woman : Nat)
    (titles : daughter woman Catalog.babylon ∧ daughter woman Catalog.chaldea)
    (orders : crosses woman ∧ silent woman)
    (name : redeemerOf Catalog.israel) :
    redeemerOf Catalog.israel ∧ ∃ p, daughter p Catalog.babylon ∧ daughter p Catalog.chaldea ∧ crosses p ∧ silent p := by
  exact ⟨name,_,titles.1,titles.2,orders⟩

/-! Isa.47.5 Isa.47.6 Isa.47.7 Isa.47.8 Isa.47.9 | chaldea | What single day would refute both assurances of the lady of kingdoms?
She put a heavy yoke on the aged and expected to retain her rank. She denies that she will be a widow or lose children. The two losses are assigned to one day. Each forecast therefore fails on the very same witness. -/
theorem oneDay (rulerOf : Catalog.Entry → Prop)
    (widow barren : Nat → Prop)
    (title : rulerOf Catalog.chaldea)
    (loss : ∃ d, widow d ∧ barren d) :
    rulerOf Catalog.chaldea ∧ ¬ (∀ d, ¬ widow d) ∧ ¬ (∀ d, ¬ barren d) := by
  grind

/-! Isa.47.10 Isa.47.11 Isa.47.12 Isa.47.13 Isa.47.14 Isa.47.15 |  | What would astrologers have to be able to do to satisfy the challenge?
Knowledge fails to anticipate disaster. The counsellors who count months are challenged to save the city but cannot even save themselves. Given the requirement that a rescuer withstand this fire, the merchants’ dispersal leaves no rescue by these advisers. -/
theorem counsellors (adviser survives saves : Nat → Prop)
    (fire : ∀ p, adviser p → ¬ survives p)
    (requirement : ∀ p, saves p → survives p) : ¬ ∃ p, adviser p ∧ saves p := by
  grind

/-! Isa.48.1 Isa.48.2 | israel judah | Do the waters of Juda and the name of Israel guarantee truthful speech?
Descent is pictured by the waters of Juda. The house of Jacob bears the name Israel, swears by the Lord and claims the holy city. The opening also denies truth and justice. Even all these credentials together cannot certify the oath. -/
theorem oaths (namedFrom : Talmud.Person → Talmud.Person → Prop)
    (swears truthful : Talmud.Person → Prop)
    (line : namedFrom Catalog.israel Catalog.judah)
    (oath : swears Catalog.israel)
    (charge : ¬ truthful Catalog.israel) : ¬ (∀ a b, namedFrom a b → swears a → truthful a) := by
  grind

/-! Isa.48.3 Isa.48.4 Isa.48.5 Isa.48.6 Isa.48.7 Isa.48.8 |  | How does the dating of the announcements address two different claims about knowledge?
The earlier announcement precedes fulfilment so that the result cannot be credited to an idol. Newly created things deny a claim to have known them earlier. If the earlier fulfilment precedes this disclosure, the prior announcement cannot itself be that disclosure. -/
theorem oldNew (old outcome now : Nat)
    (prior : old < outcome)
    (fresh : outcome ≤ now) : old < now ∧ old ≠ now := by
  omega

/-! Isa.48.9 Isa.48.10 Isa.48.11 Isa.48.12 Isa.48.13 | israel | Can choosing in the furnace and sparing from destruction apply to the same people?
Wrath is deferred for the sake of the name. The furnace is called poverty and the people are still addressed as Jacob and Israel by the one who laid the foundation of the earth. The choice in the furnace gives an instance of refining without destruction. -/
theorem refining (refined spared called : Talmud.Person → Prop)
    (furnace : refined Catalog.israel)
    (name : spared Catalog.israel ∧ called Catalog.israel) :
    called Catalog.israel ∧ ¬ (∀ p, refined p → ¬ spared p) := by
  grind

/-! Isa.48.14 Isa.48.15 Isa.48.16 Isa.48.17 | babylon chaldea israel | Which two places belong to the announced task before the address to Israel resumes?
The task is to carry out the purpose in Babylon and to act upon the Chaldeans. The caller says he has brought the agent and made his way prosper. The following instruction concerns Israel. The agent can have one commission with two objects. -/
theorem commission (actsIn : Nat → Catalog.Entry → Prop)
    (teaches : Talmud.Person → Prop)
    (task : ∃ p, actsIn p Catalog.babylon ∧ actsIn p Catalog.chaldea)
    (guide : teaches Catalog.israel) :
    teaches Catalog.israel ∧ ¬ (∀ p, actsIn p Catalog.babylon → ¬ actsIn p Catalog.chaldea) := by
  grind

/-! Isa.48.17 Isa.48.18 Isa.48.19 | israel | Does the wish for peace like a river report that the people obeyed?
The redeemer of Israel speaks of what would have followed attention to the commandments. Peace like a river, justice like waves and descendants like sand are described as consequences. A conditional with those three consequences can hold in the absence of obedience. -/
theorem river (redeemerOf : Talmud.Person → Prop)
    (name : redeemerOf Catalog.israel) :
    redeemerOf Catalog.israel ∧ ∃ heeded peace justice offspring : Prop, (heeded → peace ∧ justice ∧ offspring) ∧ ¬ heeded := by
  exact ⟨name,False,False,False,False,False.elim,id⟩

/-! Isa.48.20 Isa.48.21 Isa.48.22 | israel babylon chaldea | How can the people leave Babylon and still find water in the desert?
The call to come out from the Chaldeans is paired with a proclamation of Jacob’s redemption. The reason given for the travellers’ lack of thirst is water from the rock. This example rules out a universal inference from desert travel to thirst. -/
theorem rock (leaves : Talmud.Person → Catalog.Entry → Prop)
    (desert drinks thirsty : Talmud.Person → Prop)
    (departure : leaves Catalog.israel Catalog.babylon ∧ leaves Catalog.israel Catalog.chaldea)
    (rock : desert Catalog.israel ∧ drinks Catalog.israel ∧ ¬ thirsty Catalog.israel) :
    leaves Catalog.israel Catalog.babylon ∧ leaves Catalog.israel Catalog.chaldea ∧ drinks Catalog.israel ∧ ¬ (∀ p, desert p → thirsty p) := by
  grind

/-! Isa.49.1 Isa.49.2 Isa.49.3 Isa.49.4 Isa.49.5 Isa.49.6 | israel gentile | Why must the two roles associated with the name Israel be distinguished?
The servant calls the islands to listen and speaks of a hidden weapon and apparent failure. He is called Israel and also sent to restore Jacob’s tribes. The same name can describe a servant and the people to whom his task relates. The further commission reaches the Gentiles. -/
theorem servant (named restores : Nat → Talmud.Person → Prop)
    (lightTo : Nat → Catalog.Entry → Prop)
    (agent : Nat)
    (title : named agent Catalog.israel)
    (task : restores agent Catalog.israel ∧ lightTo agent Catalog.gentile) :
    ∃ p h, named p h ∧ restores p h ∧ lightTo p Catalog.gentile := by
  exact ⟨_,_,title,task⟩

/-! Isa.49.7 Isa.49.8 Isa.49.9 Isa.49.10 | israel | What does the release of the prisoners include besides leaving confinement?
The redeemer of Israel speaks of an acceptable time and a command to go out. The released are led to fountains. On a journey where being led to water prevents thirst, the provision continues beyond the prison gate. -/
theorem prisoners (wordTo : Talmud.Person → Prop)
    (freed led thirsty : Nat → Prop)
    (time : wordTo Catalog.israel)
    (way : ∀ p, freed p → led p)
    (fountains : ∀ p, led p → ¬ thirsty p) :
    wordTo Catalog.israel ∧ ∀ p, freed p → ¬ thirsty p := by
  exact ⟨time,fun _ h => fountains _ (way _ h)⟩

/-! Isa.49.10 Isa.49.11 Isa.49.12 Isa.49.13 | syene | Is the party coming from the sea the whole gathering?
Mountains become a way and people come from afar. North, sea and the southern country are named. The directory associates the southern reading with Syene. A distinct southern party prevents a restriction of all arrivals to the sea route. -/
theorem south (fromLand : Nat → Catalog.Entry → Prop)
    (sea arrives : Nat → Prop)
    (south : ∃ p, fromLand p Catalog.syene ∧ ¬ sea p)
    (journey : ∀ p, fromLand p Catalog.syene → arrives p) : ¬ (∀ p, arrives p → sea p) := by
  grind

/-! Isa.49.14 Isa.49.15 Isa.49.16 | jerusalem | Does the possibility of a mother forgetting weaken the reply to Sion?
Sion says she has been forgotten. The reply applies even on the supposition that a mother could forget, and describes the walls before the speaker’s eyes. A claim of a forgotten city would thus require the failure of the reply in either case. -/
theorem memory (motherForgets : Prop)
    (forgotten : Catalog.Entry → Prop)
    (evenIf : motherForgets → ¬ forgotten Catalog.jerusalem)
    (usual : ¬ motherForgets → ¬ forgotten Catalog.jerusalem) :
    ¬ forgotten Catalog.jerusalem := by
  grind

/-! Isa.49.17 Isa.49.18 Isa.49.19 Isa.49.20 Isa.49.21 |  | Why does the formerly desolate land need more room?
Builders arrive, destroyers depart and the children ask for room. The question of who reared them is prompted by their number. If each needs a separate place, the gap between their number and the available places is a lower bound on the necessary addition. -/
theorem room (children places extra : Nat)
    (crowded : places < children)
    (enough : children ≤ places + extra) :
    0 < children - places ∧ children - places ≤ extra := by
  omega

/-! Isa.49.22 Isa.49.23 Isa.49.24 Isa.49.25 Isa.49.26 | gentile israel | What answer does the promise to recover the children give to the question about the strong?
A signal to the Gentiles precedes the picture of sons and daughters being carried home. The answer promises recovery even from the mighty, identifying the Mighty One of Jacob as redeemer. Strength of the captor cannot guarantee retention. -/
theorem prey (signal : Catalog.Entry → Prop)
    (redeemerOf : Talmud.Person → Prop)
    (heldByStrong returned : Nat → Prop)
    (nations : signal Catalog.gentile)
    (name : redeemerOf Catalog.israel)
    (release : ∃ p, heldByStrong p ∧ returned p) :
    signal Catalog.gentile ∧ redeemerOf Catalog.israel ∧ ¬ (∀ p, heldByStrong p → ¬ returned p) := by
  grind

/-! Isa.50.1 Isa.50.2 Isa.50.3 |  | Can the absence of an answer to the call prove inability to deliver?
The questions about a bill of divorce and a creditor challenge the explanation for separation. No one answers the call. Power to dry the sea and rivers, leaving fish without water, is invoked in reply. Silence of the audience alone cannot establish incapacity of the caller. -/
theorem drySea (answered canDry powerless : Prop)
    (silence : ¬ answered)
    (rebuke : canDry)
    (test : canDry → ¬ powerless) : ¬ (¬ answered → powerless) := by
  grind

/-! Isa.50.4 Isa.50.5 Isa.50.6 Isa.50.7 |  | How is the learned tongue connected with the opened ear?
Morning instruction equips the speaker to answer the weary. He listens without turning back even when struck. Endurance in the face of abuse is consistent with confidence in help. The response to the weary is traced through learning and listening. -/
theorem ear (listens learns answers struck perseveres : Prop)
    (ear : listens)
    (teacher : listens → learns)
    (tongue : learns → answers)
    (back : struck ∧ perseveres) : answers ∧ ¬ (struck → ¬ perseveres) := by
  grind

/-! Isa.50.7 Isa.50.8 Isa.50.9 Isa.50.10 Isa.50.11 |  | Which two possible responses to darkness are separated at the close?
One who fears and listens yet walks in darkness is told to trust. Those who kindle a fire for themselves face sorrow. Possessing a light of one’s own therefore cannot be made a necessary condition for the command to trust. -/
theorem darkness (fears hears dark mustTrust : Nat → Prop)
    (call : ∀ p, fears p → hears p → dark p → mustTrust p)
    (hearer : ∃ p, fears p ∧ hears p ∧ dark p) : ¬ (∀ p, mustTrust p → ¬ dark p) := by
  grind

/-! Isa.51.1 Isa.51.2 Isa.51.3 | abraham sarah jerusalem eden | What transformation links the family of Abraham and Sara to the ruins of Sion?
The rock and quarry lead to a call to remember Abraham and Sara. One was called and multiplied. Sion’s wilderness is compared with the garden indexed as Eden. Each appeal uses a change from an earlier sparse condition. -/
theorem quarry (parents : Talmud.Person → Talmud.Person → Prop)
    (increased : Talmud.Person → Prop)
    (likeGarden : Catalog.Entry → Catalog.Entry → Prop)
    (line : parents Catalog.abraham Catalog.sarah)
    (many : increased Catalog.abraham)
    (comfort : likeGarden Catalog.jerusalem Catalog.eden) :
    likeGarden Catalog.jerusalem Catalog.eden ∧ ∃ a b, parents a b ∧ increased a ∧ a ≠ b := by
  exact ⟨comfort,_,_,line,many,by decide⟩

/-! Isa.51.4 Isa.51.5 Isa.51.6 Isa.51.7 Isa.51.8 |  | What lasts longer than the heavens and the human voices of reproach?
The islands wait while heaven vanishes like smoke and the earth wears out like clothing. The speakers of reproach also wear away. An enduring justice can still be present after both kinds of loss. -/
theorem garment (earth critics justice : Nat → Prop)
    (untilEarth untilCritics : Nat)
    (wear : ∀ t, untilEarth ≤ t → ¬ earth t)
    (moth : ∀ t, untilCritics ≤ t → ¬ critics t)
    (lasts : ∀ t, justice t) : ∃ t, justice t ∧ ¬ earth t ∧ ¬ critics t := by
  exact ⟨max untilEarth untilCritics,lasts _,wear _ (Nat.le_max_left _ _),moth _ (Nat.le_max_right _ _)⟩

/-! Isa.51.9 Isa.51.10 Isa.51.11 | jerusalem | How does the earlier crossing function in the appeal for return to Sion?
The plea calls the arm to act as in earlier days. The question recalls a dry road through the sea. The next line looks toward the return of the redeemed to Sion. The crossing supplies a precedent without making arrival in Sion the endpoint of that earlier journey. -/
theorem crossing (pathThroughSea : Nat → Prop)
    (returnTo : Catalog.Entry → Nat → Prop)
    (past hoped : Nat)
    (way : pathThroughSea past)
    (joy : returnTo Catalog.jerusalem hoped)
    (order : past < hoped) : ∃ a b, pathThroughSea a ∧ returnTo Catalog.jerusalem b ∧ a ≠ b := by
  exact ⟨_,_,way,joy,Nat.ne_of_lt order⟩

/-! Isa.51.12 Isa.51.13 Isa.51.14 Isa.51.15 Isa.51.16 | jerusalem | What contradiction is exposed by treating the oppressor’s fury as permanent?
Human beings are compared to grass, and the one who made heaven and earth is recalled as the one who makes the sea swell. The assurance to Sion includes an end to the oppressor’s fury. Any later moment of release disproves the assertion of perpetual fury. -/
theorem waves (wordsTo : Catalog.Entry → Prop)
    (rage free : Nat → Prop)
    (people : wordsTo Catalog.jerusalem)
    (release : ∃ t, free t)
    (ends : ∀ t, free t → ¬ rage t) : wordsTo Catalog.jerusalem ∧ ¬ ∀ t, rage t := by
  grind

/-! Isa.51.17 Isa.51.18 Isa.51.19 Isa.51.20 | jerusalem | What is counted in the statement that two things have happened to Jerusalem?
The city has drunk to the dregs and none of the children can support her. The text gives four nouns after saying two things. Reading desolation and destruction as one pair and famine and sword as another accounts for both counts. The grouping is an interpretation. -/
theorem dregs (bereft : Catalog.Entry → Prop)
    (alone : bereft Catalog.jerusalem) :
    let groups := [["desolation","destruction"],["famine","sword"]]
  bereft Catalog.jerusalem ∧ groups.length = 2 ∧ groups.flatten.length = 4 := by
  exact ⟨alone,rfl,rfl⟩

/-! Isa.51.21 Isa.51.22 Isa.51.23 |  | Does removal of the cup from the city mean that the cup disappears?
The city is described as drunk without wine. The cup of indignation is taken away and put in the hand of the oppressors. Transferring a single cup gives it another holder even while the first holder will drink no more. -/
theorem cup (holds drinksAgain : Nat → Prop)
    (city opponents : Nat)
    (taken : ¬ holds city ∧ ¬ drinksAgain city)
    (given : holds opponents) : city ≠ opponents ∧ (∃ p, holds p) ∧ ¬ drinksAgain city := by
  grind

/-! Isa.52.1 Isa.52.2 Isa.52.3 Isa.52.4 Isa.52.5 Isa.52.6 | jerusalem egypt assyria | What financial symmetry is asserted about sale and release?
Sion is told to remove her bonds. The account recalls sojourn in Egypt and oppression by Assyria. In the comparison both sale and redemption take place without money. The model equates the payments without equating either the parties or the circumstances. -/
theorem free (liberated dwelt oppressedBy : Catalog.Entry → Prop)
    (sale ransom : Nat)
    (city : liberated Catalog.jerusalem)
    (history : dwelt Catalog.egypt ∧ oppressedBy Catalog.assyria)
    (free : sale = 0 ∧ ransom = 0) :
    liberated Catalog.jerusalem ∧ dwelt Catalog.egypt ∧ oppressedBy Catalog.assyria ∧ sale = ransom := by
  grind

/-! Isa.52.7 Isa.52.8 Isa.52.9 Isa.52.10 | jerusalem gentile | Does the mountain messenger’s local address limit the extent of the news?
The messenger speaks to Sion. The watchmen and the waste places of Jerusalem rejoice. The arm revealed before the Gentiles and the salvation seen at the ends of the earth give the message a wider reach. -/
theorem watchmen (message revealed : Catalog.Entry → Prop)
    (mountain : message Catalog.jerusalem)
    (arm : revealed Catalog.gentile) :
    message Catalog.jerusalem ∧ ¬ (∀ audience, revealed audience → audience = Catalog.jerusalem) := by
  exact ⟨mountain,fun h => (by decide : Catalog.gentile ≠ Catalog.jerusalem) (h _ arm)⟩

/-! Isa.52.11 Isa.52.12 | israel | Is haste an unavoidable consequence of the order to depart?
The command to leave and to be clean is addressed to those carrying the vessels. The departure is to be orderly, with the God of Israel going ahead and gathering the people. The two instructions rule out treating the order to leave as itself an order to rush. -/
theorem departure (leaves hurries led : Talmud.Person → Prop)
    (way : leaves Catalog.israel ∧ ¬ hurries Catalog.israel ∧ led Catalog.israel) :
    led Catalog.israel ∧ ¬ (∀ p, leaves p → hurries p) := by
  grind

/-! Isa.52.13 Isa.52.14 Isa.52.15 Isa.53.1 Isa.53.2 Isa.53.3 |  | Can the servant’s rank be read off from his appearance in the report?
Exaltation and the astonishment of kings precede the question about belief. The speakers recall seeing no beauty in the shoot from dry ground and holding the servant in little esteem. Their assessment cannot be a necessary condition for exaltation. -/
theorem regard (exalted admired : Nat → Prop)
    (servant : Nat)
    (future : exalted servant)
    (account : ¬ admired servant) : ¬ (∀ p, exalted p → admired p) := by
  grind

/-! Isa.53.3 Isa.53.4 Isa.53.5 Isa.53.6 |  | Why distinguish the bearer of the wounds from the speakers describing their own faults?
The speakers confess that each has wandered. They describe one bearer of the burden and attribute healing to his wounds. Under this reading, responsibility for each wrong stays with the wanderer while the relation of bearing can point to the same servant for many wrongs. -/
theorem wounds (Speaker Servant : Type)
    (wanders : Speaker → Prop)
    (bears : Servant → Speaker → Prop)
    (servant : Servant)
    (allStray : ∀ p, wanders p)
    (burden : ∀ p, wanders p → bears servant p) : ∃ s, ∀ p, bears s p := by
  exact ⟨servant,fun p => burden p (allStray p)⟩

/-! Isa.53.7 Isa.53.8 Isa.53.9 |  | Can silence in the account of judgment be taken as evidence of deceit?
The comparison with the lamb emphasizes the unopened mouth. The burial saying expressly denies both iniquity and deceit. One case of silence with that denial rules out a necessary inference of guilt from silence. -/
theorem silence (silent guilty deceit : Prop)
    (sheep : silent)
    (verdict : ¬ guilty ∧ ¬ deceit) : ¬ (silent → guilty ∨ deceit) := by
  grind

/-! Isa.53.10 Isa.53.11 Isa.53.12 |  | Which consequences are joined to the voluntary offering in the closing lines?
The conditional concerns laying down life, seeing a long-lived seed and the prospering of the purpose. The final account also gives the voluntary surrender and prayer for transgressors. Taking that surrender as the offering activates the stated conditional. -/
theorem intercession (surrender offering seed prospers intercedes : Prop)
    (reading : surrender → offering)
    (word : offering → seed ∧ prospers)
    (closing : surrender ∧ intercedes) : seed ∧ prospers ∧ intercedes := by
  grind

/-! Isa.54.1 Isa.54.2 Isa.54.3 | gentile | Why does the instruction to enlarge the tent include both sides?
The barren woman is called to sing and extend the tent, lengthen cords and strengthen stakes. The descendants spread right and left into the lands of the Gentiles. Adding positive space on both sides yields more room than either one-sided extension. -/
theorem tent (inheritLandOf : Catalog.Entry → Prop)
    (reach : inheritLandOf Catalog.gentile)
    (room left right : Nat)
    (both : 0 < left ∧ 0 < right) :
    inheritLandOf Catalog.gentile ∧ max (room + left) (room + right) < room + left + right := by
  exact ⟨reach,by omega⟩

/-! Isa.54.4 Isa.54.5 Isa.54.6 Isa.54.7 Isa.54.8 | israel | What limit does the promise place on the forsaking of the wife?
The redeemer, the Holy One of Israel, recalls the grief of a wife cast off. The hidden face is for a moment and the gathering is in mercy. If mercy continues after the interval of anger, a later time bears witness against permanent forsaking. -/
theorem moment (redeemerOf : Talmud.Person → Prop)
    (anger mercy : Nat → Prop)
    (stop : Nat)
    (name : redeemerOf Catalog.israel)
    (little : ∀ t, anger t → t < stop)
    (lasting : ∀ t, stop ≤ t → mercy t) :
    redeemerOf Catalog.israel ∧ ∃ t, mercy t ∧ ¬ anger t := by
  exact ⟨name,stop,lasting _ (Nat.le_refl _),fun h => Nat.lt_irrefl _ (little _ h)⟩

/-! Isa.54.9 Isa.54.10 | noah | What remains firm in the comparison with the waters of Noe?
The oath about the waters supplies the precedent for the promise of peace. Mountains and hills may move while the covenant stands. Its continuance cannot be conditional on the immobility of the terrain. -/
theorem oath (oathTo : Talmud.Person → Prop)
    (mountainsMove peace : Prop)
    (waters : oathTo Catalog.noah)
    (promise : peace)
    (shaking : mountainsMove) : oathTo Catalog.noah ∧ ¬ (peace → ¬ mountainsMove) := by
  grind

/-! Isa.54.11 Isa.54.12 Isa.54.13 Isa.54.14 |  | Which promises to the storm-tossed city concern all its children?
Ornamented foundations, bulwarks and gates are followed by teaching and peace for all the children. The universal statement about the children remains testable independently of the choice of materials for the gates. -/
theorem stones (child instructed peace : Nat → Prop)
    (lesson : ∀ p, child p → instructed p)
    (rest : ∀ p, child p → peace p) : ¬ ∃ p, child p ∧ (¬ instructed p ∨ ¬ peace p) := by
  grind

/-! Isa.54.15 Isa.54.16 Isa.54.17 |  | Does the promise about weapons forbid their manufacture?
The smith making a weapon and the destroyer are mentioned before the promise that no weapon formed against the city will prosper. A weapon can be made and opposed to the city yet fail to achieve its purpose. -/
theorem weapons : ∃ formed prospers : Nat → Prop, formed 0 ∧ ∀ w, formed w → ¬ prospers w := by
  exact ⟨fun w => w = 0,fun _ => False,rfl,fun _ _ => id⟩

end Bible.IsaiahReturn
