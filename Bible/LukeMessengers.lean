import Bible.Catalog

namespace Bible.LukeMessengers

/-! Luk.7.1 Luk.7.2 Luk.7.3 Luk.7.4 Luk.7.5 Luk.7.6 | centurion-capernaum capernaum servant-capernaum judah jesus | Who requests the visit to the centurion’s house in Capharnaum?
The centurion is concerned for a servant near death. He sends elders of the Jews, who plead with Jesus on grounds of love for their nation and the synagogue he built. The request and the recommendation travel through intermediaries. The servant remains the intended beneficiary of the visit. -/
theorem advocates (town : Talmud.Person → Catalog.Entry)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (sent : Talmud.Person → Talmud.Person → Prop)
    (petition : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (house : town Catalog.«centurion-capernaum» = Catalog.capernaum)
    (patient : serves Catalog.«servant-capernaum» Catalog.«centurion-capernaum»)
    (elders : sent Catalog.«centurion-capernaum» Catalog.judah)
    (words : petition Catalog.judah Catalog.jesus Catalog.«servant-capernaum») :
    ∃ owner community, town owner = Catalog.capernaum ∧ sent owner community ∧ ∃ p, serves p owner ∧ petition community Catalog.jesus p := by
  exact ⟨_,_,house,elders,_,patient,words⟩

/-! Luk.7.4 Luk.7.5 Luk.7.6 Luk.7.7 Luk.7.8 | centurion-capernaum jesus | Are the two judgments about worth contradictory?
The elders call the benefactor worthy of help. Near the house friends relay his judgment that he is unworthy to receive Jesus under his roof or to come himself. A ranking of service to the community and a judgment about receiving a guest can assign opposite answers to the same person. -/
theorem worthy (deserves fitToHost : Talmud.Person → Prop)
    (friends : Talmud.Person → Talmud.Person → Prop)
    (advocates : deserves Catalog.«centurion-capernaum»)
    (message : friends Catalog.«centurion-capernaum» Catalog.jesus ∧ ¬ fitToHost Catalog.«centurion-capernaum») :
    (∃ p, friends p Catalog.jesus ∧ deserves p ∧ ¬ fitToHost p) ∧ deserves ≠ fitToHost := by
  exact ⟨⟨_,message.1,advocates,message.2⟩,fun h => message.2 (h ▸ advocates)⟩

/-! Luk.7.6 Luk.7.7 Luk.7.8 Luk.7.9 Luk.7.10 | jesus centurion-capernaum israel servant-capernaum | What does the argument from commands explain about the requested healing?
The centurion knows subjection as well as command. His example separates the effect of an order from the officer’s presence at its execution. Jesus commends the faith by comparison with Israel. The returning delegation finds the servant well, as the request for a word alone had anticipated. -/
theorem word (praises : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (serves : Talmud.Person → Talmud.Person → Prop)
    (well : Talmud.Person → Prop)
    (enters : Talmud.Person → Talmud.Person → Prop)
    (comparison : praises Catalog.jesus Catalog.«centurion-capernaum» Catalog.israel)
    (house : serves Catalog.«servant-capernaum» Catalog.«centurion-capernaum»)
    (report : well Catalog.«servant-capernaum»)
    (outside : ¬ enters Catalog.jesus Catalog.«centurion-capernaum») :
    praises Catalog.jesus Catalog.«centurion-capernaum» Catalog.israel ∧ ¬ ∀ p m, serves p m → well p → enters Catalog.jesus m := by
  exact ⟨comparison,fun h => outside (h _ _ house report)⟩

/-! Luk.7.11 Luk.7.12 Luk.7.13 Luk.7.14 Luk.7.15 | jesus nain widow-naim son-naim | Whose movements reverse at the gate of Naim?
Jesus and his company approach. The city crowd accompanies a widow’s only son out. The bearers stop, the young man sits up and speaks, and Jesus gives him back to his mother. Reading the two family descriptions together identifies the returned speaker as the widow’s only son. -/
theorem processions (atGate : Talmud.Person → Catalog.Entry → Prop)
    (onlySon : Talmud.Person → Talmud.Person)
    (returns : Talmud.Person → Talmud.Person → Talmud.Person → Prop)
    (speaks : Talmud.Person → Prop)
    (arrival : atGate Catalog.jesus Catalog.nain)
    (loss : onlySon Catalog.«widow-naim» = Catalog.«son-naim»)
    (voice : speaks Catalog.«son-naim»)
    (gift : returns Catalog.jesus Catalog.«son-naim» Catalog.«widow-naim») :
    atGate Catalog.jesus Catalog.nain ∧ speaks (onlySon Catalog.«widow-naim») ∧ returns Catalog.jesus (onlySon Catalog.«widow-naim») Catalog.«widow-naim» := by
  grind

/-! Luk.7.16 Luk.7.17 Luk.7.18 Luk.7.19 Luk.7.20 Luk.7.21 Luk.7.22 Luk.7.23 | judea john jesus | How does John receive a report that goes beyond what his own disciples first told him?
News spreads in Judea. John sends two disciples with a question about the one to come. During their visit Jesus performs the works that the men are to report. The outward and return commissions reverse the roles of sender and addressee. They do not require John to have been an eyewitness. -/
theorem delegation (news : Catalog.Entry → Prop)
    (outward answer : Talmud.Person → Talmud.Person → Nat)
    (heard : news Catalog.judea)
    (two : outward Catalog.john Catalog.jesus = 2)
    (both : answer Catalog.jesus Catalog.john = outward Catalog.john Catalog.jesus) :
    news Catalog.judea ∧ answer Catalog.jesus Catalog.john = 2 ∧ Catalog.john ≠ Catalog.jesus := by
  exact ⟨heard,both.trans two,by decide⟩

/-! Luk.7.24 Luk.7.25 Luk.7.26 Luk.7.27 Luk.7.28 Mal.3.1 | john | What would the two comparisons of John require if they used a single scale?
After the messengers leave, questions to the multitude reject a windblown reed and soft court clothing. The cited herald prepares the way. No prophet in the first comparison outranks John. If the lesser in the kingdom outranks him on that very scale, the latter cannot belong to the first comparison. The alternative of different scales remains open. -/
theorem herald (rank : Talmud.Person → Nat)
    (compared : Talmud.Person → Prop)
    (least : Talmud.Person)
    (first : ∀ p, compared p → rank p ≤ rank Catalog.john)
    (second : rank Catalog.john < rank least) : ¬ compared least := by
  intro h
  exact Nat.not_le_of_lt second (first least h)

/-! Luk.7.29 Luk.7.30 | john pharisee | Does hearing the account imply a shared response to John’s baptism?
The people and publicans acknowledge God’s justice after receiving John’s baptism. Pharisees and lawyers are described as refusing it and rejecting the counsel directed to them. The difference in response already distinguishes the two groups within this audience. -/
theorem baptism (baptized : Talmud.Person → Catalog.Entry → Prop)
    (publicans : Catalog.Entry)
    (yes : baptized Catalog.john publicans)
    (no : ¬ baptized Catalog.john Catalog.pharisee) :
    publicans ≠ Catalog.pharisee ∧ ¬ ∀ group, baptized Catalog.john group := by
  grind

/-! Luk.7.31 Luk.7.32 Luk.7.33 Luk.7.34 Luk.7.35 | john jesus | Can changing table practice alone satisfy the two complaints in the marketplace comparison?
Neither piping nor lament receives its expected answer. The critics attack John for abstaining and the Son of man for eating and drinking. Both contrasting practices occur under criticism. Neither practice can by itself imply immunity from criticism. -/
theorem children (eats accused : Talmud.Person → Prop)
    (fast : ¬ eats Catalog.john ∧ accused Catalog.john)
    (meal : eats Catalog.jesus ∧ accused Catalog.jesus) :
    ¬ (∀ p, eats p → ¬ accused p) ∧ ¬ (∀ p, ¬ eats p → ¬ accused p) := by
  grind

/-! Luk.7.36 Luk.7.37 Luk.7.38 Luk.7.39 Luk.7.40 | simon-pharisee pharisee woman-at-simons-table jesus | What unspoken judgment does the guest answer at Simon’s table?
The host is a Pharisee. A woman from the city approaches Jesus with ointment. Simon reasons internally about recognition of the woman and permission to touch. The reply addresses Simon by name. The host’s unvoiced inference is separate from the woman’s observed action. -/
theorem table (group : Talmud.Person → Catalog.Entry)
    (touch answers : Talmud.Person → Talmud.Person → Prop)
    (thinks : Talmud.Person → Talmud.Person → Prop)
    (host : group Catalog.«simon-pharisee» = Catalog.pharisee)
    (act : touch Catalog.«woman-at-simons-table» Catalog.jesus)
    (thought : thinks Catalog.«simon-pharisee» Catalog.«woman-at-simons-table»)
    (reply : answers Catalog.jesus Catalog.«simon-pharisee») :
    ∃ host guest visitor, group host = Catalog.pharisee ∧ thinks host visitor ∧ touch visitor guest ∧ answers guest host := by
  exact ⟨_,_,_,host,thought,act,reply⟩

/-! Luk.7.40 Luk.7.41 Luk.7.42 Luk.7.43 | simon-pharisee jesus | What numerical difference remains when both debts have been entirely forgiven?
Jesus describes one debt of five hundred pence and another of fifty. Neither debtor can pay. Simon judges that the greater remission prompts the greater love. The new balances agree at zero even though one remission is ten times the other and exceeds it by 450 pence. -/
theorem debtors (agrees : Talmud.Person → Talmud.Person → Prop)
    (answer : agrees Catalog.«simon-pharisee» Catalog.jesus)
    (a b remissionA remissionB : Nat)
    (owed : a = 500 ∧ b = 50)
    (cancelled : remissionA = a ∧ remissionB = b) :
    agrees Catalog.«simon-pharisee» Catalog.jesus ∧ remissionA = 10 * remissionB ∧ remissionA - remissionB = 450 ∧ a - remissionA = b - remissionB := by
  exact ⟨answer,by omega,by omega,by omega⟩

/-! Luk.7.44 Luk.7.45 Luk.7.46 Luk.7.47 | simon-pharisee jesus woman-at-simons-table | How does Jesus compare the welcome he received from his host with the woman’s acts?
The missing water for the feet corresponds to her tears and hair. A kiss and oil for the head have counterparts in the repeated kisses and ointment at the feet. Counting these three forms of welcome separately, the woman supplies a counterpart to each omission by the host. -/
theorem water (welcome : Talmud.Person → Talmud.Person → Fin 3 → Prop)
    (omissions : ∀ i, ¬ welcome Catalog.«simon-pharisee» Catalog.jesus i)
    (acts : ∀ i, welcome Catalog.«woman-at-simons-table» Catalog.jesus i) :
    ∀ i, ∃ p, welcome p Catalog.jesus i ∧ p ≠ Catalog.«simon-pharisee» := by
  intro i
  exact ⟨_,acts i,fun eq => omissions i (eq ▸ acts i)⟩

/-! Luk.7.47 Luk.7.48 Luk.7.49 Luk.7.50 | woman-at-simons-table | Which pronouncement closes the meal after the guests question forgiveness?
The woman first hears that her sins are forgiven. Others at table ask who can forgive sins. The final address speaks of her faith and sends her away in peace. The intervening question neither replaces the first statement nor becomes a condition of the second. -/
theorem peace (forgiven peace : Talmud.Person → Nat)
    (question : Nat)
    (order : forgiven Catalog.«woman-at-simons-table» < question ∧ question < peace Catalog.«woman-at-simons-table») :
    forgiven Catalog.«woman-at-simons-table» + 2 ≤ peace Catalog.«woman-at-simons-table» := by
  omega

end Bible.LukeMessengers
