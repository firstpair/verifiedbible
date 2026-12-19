import Bible.Catalog
import Bible.Corinth

namespace Bible.FirstCorinthOpening

/-! 1Co.1.1 1Co.1.2 1Co.1.3 | paul jesus sosthenes corinth | How does the greeting distinguish the two senders from the community they address?
Paul introduces himself as called to be an apostle of Jesus and Sosthenes as a brother. The address names the church at Corinth and extends to those elsewhere who invoke the same Lord. The two named senders can address one community in relation to the same person without the greeting assigning identical offices. -/
theorem address (apostleOf : Talmud.Person → Talmud.Person → Prop)
    (brother : Talmud.Person → Prop)
    (callsOn : Catalog.Entry → Talmud.Person → Prop)
    (first : apostleOf Catalog.paul Catalog.jesus)
    (second : brother Catalog.sosthenes)
    (church : callsOn Catalog.corinth Catalog.jesus) :
    Catalog.paul ≠ Catalog.sosthenes ∧ brother Catalog.sosthenes ∧ ∃ p, apostleOf Catalog.paul p ∧ callsOn Catalog.corinth p := by
  exact ⟨by decide,second,_,first,church⟩

/-! 1Co.1.4 1Co.1.5 1Co.1.6 1Co.1.7 | jesus | Does the abundance of gifts imply the end of waiting?
Paul gives thanks for grace in Jesus, especially utterance and knowledge, and describes the testimony as confirmed. He joins the lack of any missing gift with waiting for the manifestation of Jesus. The coexistence of both descriptions rules out inferring the end of waiting from present abundance. -/
theorem waiting (graceIn testimonyOf awaits : Talmud.Person → Prop)
    (lacksGift : Prop)
    (thanks : graceIn Catalog.jesus)
    (confirmed : testimonyOf Catalog.jesus)
    (result : testimonyOf Catalog.jesus → ¬ lacksGift)
    (expectation : awaits Catalog.jesus) :
    graceIn Catalog.jesus ∧ ¬ (¬ lacksGift → ¬ awaits Catalog.jesus) := by
  grind

/-! 1Co.1.6 1Co.1.7 1Co.1.8 1Co.1.9 | jesus | Does the earlier confirmation exhaust the promise?
The testimony has been confirmed. Paul then speaks of confirmation until the day of Jesus and grounds the call to fellowship in divine fidelity. Taking the day as still awaited gives a later horizon than the confirmation already reported. It does not date that day. -/
theorem confirmation (confirmed dayOf : Talmud.Person → Nat)
    (calledInto : Talmud.Person → Prop)
    (now : Nat)
    (past : confirmed Catalog.jesus ≤ now)
    (future : now < dayOf Catalog.jesus)
    (call : calledInto Catalog.jesus) :
    calledInto Catalog.jesus ∧ confirmed Catalog.jesus < dayOf Catalog.jesus := by
  exact ⟨call,Nat.lt_of_le_of_lt past future⟩

/-! 1Co.1.10 1Co.1.11 1Co.1.12 1Co.1.13 | chloe house-chloe paul apollos peter jesus | Why can a report from Chloe’s house defeat a claim to unanimity?
The report of contentions is associated with Chloe’s household. The four sayings name Paul, Apollo, Cephas and Christ. They use four distinct keys. Two rival exclusive claims suffice to refute a single shared answer, even before considering the other two. The report does not assign one of those claims to Chloe. -/
theorem parties (house : Talmud.Person → Catalog.Entry)
    (reports : Catalog.Entry → Prop)
    (claims : Nat → Talmud.Person)
    (a b : Nat)
    (source : house Catalog.chloe = Catalog.«house-chloe»)
    (message : reports Catalog.«house-chloe»)
    (first : claims a = Catalog.paul)
    (other : claims b = Catalog.apollos) :
    reports (house Catalog.chloe) ∧ [Catalog.paul,Catalog.apollos,Catalog.peter,Catalog.jesus].Nodup ∧ ¬ ∃ p, ∀ n, claims n = p := by
  exact ⟨source.symm ▸ message,by decide,Corinth.slogans claims a b _ _ (by decide) first other⟩

/-! 1Co.1.13 1Co.1.14 1Co.1.15 1Co.1.16 | paul crispus gaius house-stephanas stephanas | How are the baptizer, the recipients and the invoked name distinguished?
Paul denies that the Corinthians were baptized in his name while recalling Crispus and Caius and then the household of Stephanus. Having Paul perform the rite for either of the named men is compatible with that denial. The household entry is counted separately from the two individual entries. -/
theorem baptizer (baptizes invokedFor : Talmud.Person → Talmud.Person → Prop)
    (head : Catalog.Entry → Talmud.Person)
    (first : baptizes Catalog.paul Catalog.crispus ∧ baptizes Catalog.paul Catalog.gaius)
    (house : head Catalog.«house-stephanas» = Catalog.stephanas)
    (denial : ¬ invokedFor Catalog.paul Catalog.crispus) :
    Corinth.revised = [.individual Catalog.crispus,.individual Catalog.gaius,.household (head Catalog.«house-stephanas»)] ∧ baptizes Catalog.paul Catalog.gaius ∧ ¬ (∀ p, baptizes Catalog.paul p → invokedFor Catalog.paul p) := by
  refine ⟨?_,first.2,Corinth.agent (baptizes Catalog.paul) (invokedFor Catalog.paul) first.1 denial⟩
  rw [house]
  rfl

/-! 1Co.1.14 1Co.1.15 1Co.1.16 1Co.1.17 | jesus paul crispus | Can the stated purpose of the mission erase the baptisms Paul recalls?
Paul describes his commission from Jesus in terms of preaching and disclaims baptism as its purpose. The earlier account includes baptizing Crispus. One performance suffices to disprove an inference from absence of a commission to absence of any action of that kind. -/
theorem commission (sentToPreach sentToBaptize baptized : Talmud.Person → Talmud.Person → Prop)
    (task : sentToPreach Catalog.jesus Catalog.paul ∧ ¬ sentToBaptize Catalog.jesus Catalog.paul)
    (act : baptized Catalog.paul Catalog.crispus) :
    sentToPreach Catalog.jesus Catalog.paul ∧ ¬ (∀ p, baptized Catalog.paul p → sentToBaptize Catalog.jesus Catalog.paul) := by
  exact ⟨task.1,fun h => task.2 (h _ act)⟩

/-! 1Co.1.17 1Co.1.18 1Co.1.19 1Co.1.20 1Co.1.21 Isa.29.14 |  | How can the same proclamation be called foolishness and power?
Paul distinguishes two sets of hearers of the word of the cross. He follows the contrast with Isaiah’s words about wisdom perishing and the failure of the world’s wisdom to bring knowledge of God. Indexing the descriptions by audience leaves no need to assign one response to everyone. -/
theorem cross (foolishTo powerTo : Nat → Prop)
    (perishing saved : Nat)
    (first : foolishTo perishing)
    (second : powerTo saved)
    (contrast : ∀ n, foolishTo n → ¬ powerTo n) : perishing ≠ saved ∧ ¬ (∀ n, foolishTo n) := by
  exact ⟨fun eq => contrast _ (eq ▸ first) second,fun h => contrast _ (h saved) second⟩

/-! 1Co.1.22 1Co.1.23 1Co.1.24 1Co.1.25 | judah greeks-nt gentile jesus | Is the wisdom of the proclamation restricted to one audience?
Paul contrasts the demand for signs with the search for wisdom and describes how the crucified Christ is received. The next distinction cuts across both groups. If called hearers from each recognize Jesus as wisdom and power, recognition cannot be limited to either one. The two samples do not classify every hearer. -/
theorem called (fromPeople : Nat → Talmud.Person → Prop)
    (among : Nat → Catalog.Entry → Prop)
    (called : Nat → Prop)
    (recognizes : Nat → Talmud.Person → Prop)
    (j g : Nat)
    (first : fromPeople j Catalog.judah ∧ called j)
    (second : among g Catalog.«greeks-nt» ∧ among g Catalog.gentile ∧ called g)
    (contrast : ¬ fromPeople g Catalog.judah)
    (message : ∀ n, called n → recognizes n Catalog.jesus) :
    j ≠ g ∧ recognizes j Catalog.jesus ∧ recognizes g Catalog.jesus ∧ ¬ (∀ n, recognizes n Catalog.jesus → fromPeople n Catalog.judah) := by
  grind

/-! 1Co.1.26 1Co.1.27 1Co.1.28 1Co.1.29 |  | Does “not many” mean no one?
Paul recalls the small number of wise, powerful or noble among the called and the choice of the lowly to exclude boasting. Model “many” by any threshold greater than one. Both zero and a positive count can fall short of that threshold. The point of the low count does not depend on excluding every such person. -/
theorem vocation (threshold : Nat)
    (room : 1 < threshold) : ∃ a b : Nat, a < threshold ∧ b < threshold ∧ a = 0 ∧ b ≠ 0 := by
  exact ⟨0,1,by omega,room,rfl,by decide⟩

/-! 1Co.1.30 1Co.1.31 Jer.9.23 Jer.9.24 | jesus | What changes when wisdom itself is received?
Jesus is named as wisdom, justice, sanctification and redemption. Jeremiah contrasts boasting in one's wisdom with boasting in knowing the Lord. If the wisdom under discussion is received from another, a rule excluding gifts from grounds for self-glory applies even to wisdom. -/
theorem boast (wisdomFrom : Talmud.Person → Prop)
    (gift groundForBoasting : Prop)
    (source : wisdomFrom Catalog.jesus)
    (received : wisdomFrom Catalog.jesus → gift)
    (limit : gift → ¬ groundForBoasting) : ¬ groundForBoasting := by
  grind

end Bible.FirstCorinthOpening
