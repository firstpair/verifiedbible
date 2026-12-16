import Bible.Catalog

namespace Bible.EstherCourt

/-! Est.1.1 Est.1.2 Est.1.3 Est.1.4 Est.1.5 Est.1.6 Est.1.7 Est.1.9 | ahasuerus susa vashti | How many days are assigned to the two successive royal feasts?
The seven days in Susan follow the long display. Vasthi also gives a feast, but no third successive duration is stated. -/
theorem feasts (display city : Nat) (a : display = 180) (b : city = 7) : display + city = 187 := by
  omega

/-! Est.1.7 Est.1.8 | ahasuerus | Does serving a drink compel acceptance?
The narrative pairs generous provision with permission to decline. Model a guest who declines. The presence of the offer cannot force acceptance in that case. -/
theorem choice (offer accepts : Prop) (given : offer) (declined : ¬ accepts) : ¬ (offer → accepts) := by
  exact fun rule => declined (rule given)

/-! Est.1.13 Est.1.14 Est.1.15 | carshena shethar admatha tarshish-h8659j meres marsena memucan | How many advisers are named in the legal consultation?
Resolve the Douay spellings to individual catalog keys and check that the listed advisers are distinct. -/
theorem council  : [Catalog.«carshena», Catalog.«shethar», Catalog.«admatha», Catalog.«tarshish-h8659j», Catalog.«meres», Catalog.«marsena», Catalog.«memucan»].Nodup ∧ [Catalog.«carshena», Catalog.«shethar», Catalog.«admatha», Catalog.«tarshish-h8659j», Catalog.«meres», Catalog.«marsena», Catalog.«memucan»].length = 7 := by
  decide

/-! Est.1.10 Est.1.11 Est.1.12 Est.1.16 Est.1.17 Est.1.18 Est.1.19 Est.1.20 Est.1.21 Est.1.22 | vashti memucan | Does the queen’s refusal imply that all households will follow her example?
Memucan predicts imitation. If even one other household does not imitate the action, the universal prediction fails despite the initial refusal. -/
theorem generalization {Family : Type} (imitates : Family → Prop) (other : Family) (counter : ¬ imitates other) : ¬ (∀ f, imitates f) := by
  exact fun all => counter (all other)

/-! Est.2.1 Est.2.2 Est.2.3 Est.2.4 Est.2.8 Est.2.9 Est.2.15 Est.2.16 Est.2.17 Est.2.18 | esther ahasuerus | What separates admission to the court from selection as queen?
In the proposed process selection requires presentation. A candidate who was presented and passed over makes the reverse implication fail. -/
theorem selection {Candidate : Type} (presented chosen : Candidate → Prop) (p : Candidate)
    (seen : presented p) (passed : ¬ chosen p) : ¬ (∀ x, presented x → chosen x) := by
  exact fun all => passed (all p seen)

/-! Est.2.5 Est.2.6 Est.2.7 Est.11.2 Est.11.3 Est.11.4 | mordecai jair-h2971j shimei-h8096u kish-h7027j esther | How many parent links separate Mordecai from Cis in the genealogy?
Read the same sequence in the introduction and the dream. Four successive names yield three parent links. Esther’s upbringing is described separately. -/
theorem kin  : [Catalog.mordecai, Catalog.«jair-h2971j», Catalog.«shimei-h8096u», Catalog.«kish-h7027j»].length - 1 = 3 := by
  decide

/-! Est.2.10 Est.2.11 Est.2.19 Est.2.20 Est.7.3 Est.7.4 | esther mordecai | Is the later disclosure inconsistent with the earlier silence?
The court account places the initial concealment and later petition at different stages. A change in disclosure implies different stages for any single report history. -/
theorem silence (told : Nat → Bool) (early late : Nat) (a : told early = false) (b : told late = true) : early ≠ late := by
  intro h; rw [h,b] at a; contradiction

/-! Est.2.12 Est.2.13 Est.2.14 | esther | How long are the two stages of preparation together?
Six months with myrrh and six more with other perfumes complete the twelve months before presentation. -/
theorem preparation (a b : Nat) (x : a = 6) (y : b = 6) : a + b = 12 ∧ a = b := by
  omega

/-! Est.3.1 Est.3.2 Est.3.3 Est.3.4 Est.3.5 Est.3.6 Est.3.8 Est.3.9 Est.3.10 Est.3.11 | mordecai haman | Can an accusation against one court official establish guilt of a whole people?
The account moves from the action of one man to a charge against the group. A second person who did not perform that action suffices to show the scope change. -/
theorem scope {Person : Type} (refused : Person → Prop) (one other : Person) (x : refused one) (y : ¬ refused other) :
    (∃ p, refused p) ∧ ¬ (∀ p, refused p) := by
  exact ⟨⟨one,x⟩,fun all => y (all other)⟩

/-! Est.3.7 Est.3.12 Est.3.13 Est.3.14 Est.3.15 Est.8.9 Est.8.12 | adar abib haman | What is the difference in ordinal months between the two issues of letters and the appointed month?
Compare Nisan, the third month and Adar within the stated cycle. These differences of month numbers do not count elapsed days. -/
theorem interval (first next target : Nat) (a : first = 1) (b : next = 3) (c : target = 12) :
    target - first = 11 ∧ target - next = 9 ∧ next < target := by
  omega

/-! Est.4.1 Est.4.2 Est.4.3 Est.4.4 Est.4.5 Est.4.6 Est.4.7 Est.4.8 Est.4.9 Est.4.10 Est.4.12 | hathach mordecai esther | How many transmissions separate Mordecai’s message from Esther’s reply reaching him?
Hathach carries both messages. Counting the outbound and return legs of this exchange gives two transmissions despite the use of a single intermediary. -/
theorem news  : [Catalog.hathach, Catalog.hathach].length = 2 ∧ [Catalog.hathach, Catalog.hathach].eraseDups.length = 1 := by
  decide

/-! Est.4.11 Est.4.12 Est.4.13 Est.4.14 Est.4.15 Est.4.16 Est.4.17 | mordecai esther | Does confidence in relief elsewhere guarantee the safety of Esther’s household?
Mordecai’s conditional combines deliverance by another means with loss for her family. Under that conditional, silence and a guarantee for the family cannot both hold. -/
theorem alternative (silent relief safe : Prop) (warning : silent → relief ∧ ¬ safe) : safe → ¬ silent := by
  exact fun s h => (warning h).2 s

/-! Est.5.1 Est.5.2 Est.5.3 Est.5.4 Est.5.5 Est.5.6 Est.5.7 Est.5.8 Est.7.1 Est.7.2 | esther haman | When is the petition deferred to?
The queen requests another banquet for tomorrow. The following scene calls it the second day. Indexing the first day by one reconciles the two descriptions. -/
theorem banquets (first second : Nat) (h : first = 1) : second = first + 1 ↔ second = 2 := by
  omega

/-! Est.5.9 Est.5.10 Est.5.11 Est.5.12 Est.5.13 Est.5.14 | haman mordecai zeresh | What does Haman say defeats the satisfaction of all his honours?
He lists honours and still treats the sight of Mordecai at the gate as sufficient to spoil his satisfaction. Apply that condition while retaining the honours. -/
theorem discontent (honours sees satisfied : Prop) (h : honours) (s : sees) (claim : sees → ¬ satisfied) : ¬ (honours → satisfied) := by
  exact fun enough => claim s (enough h)

/-! Est.6.1 Est.6.2 Est.6.3 Est.6.4 Est.6.5 Est.6.6 Est.6.7 Est.6.8 Est.6.9 Est.6.10 Est.6.11 | haman mordecai | Which assumption fails when the king identifies the person to honour?
The proposed honours remain the same when the recipient is named. The adviser’s private expectation and the actual recipient have different catalog keys. -/
theorem recipient  : Catalog.haman ≠ Catalog.mordecai := by
  decide

/-! Est.6.12 Est.6.13 Est.6.14 Est.7.5 Est.7.6 Est.7.7 Est.7.8 Est.7.9 Est.7.10 | haman zeresh mordecai | Does the later reversal establish every conditional prediction made by Haman’s advisers?
An observed reversal is consistent with their prediction. It cannot establish that only one antecedent could lead to that result. A second possible cause would defeat that inference. -/
theorem warning (condition reversal : Prop) (outcome : reversal) (alternative : ¬ condition) :
    (condition → reversal) ∧ ¬ (reversal → condition) := by
  exact ⟨fun _ => outcome, fun h => alternative (h outcome)⟩

/-! Est.8.1 Est.8.2 Est.8.3 Est.8.4 Est.8.5 Est.8.6 Est.8.7 Est.8.8 Est.8.9 Est.8.10 Est.8.13 Est.8.14 Est.8.15 Est.8.16 Est.8.17 | esther mordecai ahasuerus | Which two features give the letters royal authority in the stated custom?
The king names his own authority and his seal together. Test the conjunction independently of the writer who carries it out. -/
theorem authority (royal sealed : Bool) : (royal && sealed) = true ↔ royal = true ∧ sealed = true := by
  simp

/-! Est.8.11 Est.8.12 Est.9.1 Est.9.2 Est.9.3 Est.9.4 Est.9.5 Est.9.10 Est.9.15 Est.9.16 | mordecai | Is permission to take goods equivalent to actually taking them?
The permission is described in the letter. The narrative repeatedly says goods were left alone. This supplies a counterexample to equating permission and exercise. -/
theorem spoils (allowed taken : Prop) (a : allowed) (t : ¬ taken) : ¬ (allowed ↔ taken) := by
  exact fun h => t (h.mp a)

/-! Est.9.6 Est.9.7 Est.9.8 Est.9.9 Est.9.10 | parshandatha dalphon aspatha poratha adalia aridatha parmashta arisai aridai vaizatha | How many names occur in the list after the report from Susan?
Resolve the three groups of three, three and four names to distinct catalog entries. -/
theorem sons  : [Catalog.«parshandatha», Catalog.«dalphon», Catalog.«aspatha», Catalog.«poratha», Catalog.«adalia», Catalog.«aridatha», Catalog.«parmashta», Catalog.«arisai», Catalog.«aridai», Catalog.«vaizatha»].Nodup ∧ [Catalog.«parshandatha», Catalog.«dalphon», Catalog.«aspatha», Catalog.«poratha», Catalog.«adalia», Catalog.«aridatha», Catalog.«parmashta», Catalog.«arisai», Catalog.«aridai», Catalog.«vaizatha»].length = 10 := by
  decide

/-! Est.9.11 Est.9.12 Est.9.13 Est.9.14 Est.9.15 Est.9.16 Est.9.17 Est.9.18 Est.9.19 | susa purim adar | Why do the provincial and Susan observances differ by one day?
The narrative distinguishes the last day of activity from the next day of rest in each place. Advancing both by one preserves the difference. -/
theorem rest (province city : Nat) (p : province = 13) (c : city = 14) :
    province + 1 = 14 ∧ city + 1 = 15 ∧ city + 1 = (province + 1) + 1 := by
  omega

/-! Est.1.1 Est.9.20 Est.9.21 Est.9.22 Est.9.23 Est.9.24 Est.9.25 Est.9.26 Est.9.27 Est.9.28 Est.9.29 Est.9.30 Est.9.31 Est.9.32 Est.10.1 Est.10.2 Est.10.3 | mordecai esther purim ahasuerus | Do the letters of remembrance have a smaller stated reach than the empire?
Compare the 127 provinces addressed by the second letter to the opening description of the realm. The closing account places Mordecai’s public service in that royal setting. The calculation concerns counts only. -/
theorem cycle (realm recipients : Nat) (a : realm = 127) (b : recipients = 127) : ¬ recipients < realm := by
  omega

end Bible.EstherCourt
