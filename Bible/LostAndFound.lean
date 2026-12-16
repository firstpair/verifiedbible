namespace Bible.LostAndFound

/-! Deu.22.1 Deu.22.2 Deu.22.3 |  | Does ignorance of the owner end the finder’s duty?
Immediate return can be impossible when the owner is unknown. The second verse supplies a duty of custody in precisely that case. Either branch leaves the finder with a responsibility. -/
theorem custody (known restore keep : Prop)
    (direct : known → restore) (waiting : ¬ known → keep) : restore ∨ keep := by
  by_cases k : known
  · exact .inl (direct k)
  · exact .inr (waiting k)

/-! Deu.22.8 |  | Why is the roof a concern before anyone has fallen?
The duty arises when a new house is built. A newly completed house with no injury yet recorded shows why a past injury cannot be a prerequisite for that duty. -/
theorem roof (newHouse injury duty : Prop)
    (building : newHouse) (safeSoFar : ¬ injury) (rule : newHouse → duty) :
    duty ∧ ¬ (duty → injury) := by
  have h := rule building
  exact ⟨h,fun condition => safeSoFar (condition h)⟩

/-! Deu.23.7 |  | Do the two commands about Edom and Egypt depend on the same reason?
Kinship grounds the first command. The memory of having lived as strangers grounds the second. Each premise supplies its own reason for withholding contempt. -/
theorem neighbors (kin guests despiseEdom despiseEgypt : Prop)
    (brother : kin) (memory : guests)
    (first : kin → ¬ despiseEdom) (second : guests → ¬ despiseEgypt) :
    ¬ (despiseEdom ∨ despiseEgypt) := by
  intro h
  exact h.elim (first brother) (second memory)

/-! Deu.23.21 Deu.23.22 Deu.23.23 |  | What changes when a promise is spoken?
Consider only the fault of delaying a promised gift. No promise means no fault of this kind. When delivery is overdue, the fault therefore tracks whether the promise was made. -/
theorem vow (promised overdue fault : Prop)
    (delay : promised → overdue → fault) (silence : ¬ promised → ¬ fault)
    (late : overdue) : fault ↔ promised := by
  constructor
  · intro h
    by_cases p : promised
    · exact p
    · exact False.elim (silence p h)
  · exact fun p => delay p late

/-! Deu.23.24 Deu.23.25 |  | What limits the permission to eat in another person’s field?
The vineyard and grain examples each allow a small immediate use while excluding a wider claim. Either case contradicts a general inference from permission to eat to permission to harvest. -/
theorem grain {Crop : Type} (eat gather : Crop → Prop) (grapes grain : Crop)
    (vineyard : eat grapes ∧ ¬ gather grapes) (field : eat grain ∧ ¬ gather grain) :
    ¬ (eat grapes → gather grapes) ∧ ¬ (eat grain → gather grain) :=
  ⟨fun h => vineyard.2 (h vineyard.1),fun h => field.2 (h field.1)⟩

/-! Deu.24.7 Deu.24.16 |  | Can a finding against the seller establish a charge against a relative?
Read the case of selling a fellow Israelite beside the rule of personal responsibility. The finding concerns the seller. If a relative had no part in the offense, the kinship relation cannot transfer liability. -/
theorem personal {P : Type} (offense liable : P → Prop) (seller relative : P)
    (finding : offense seller) (innocence : ¬ offense relative)
    (own : ∀ p, liable p → offense p) :
    seller ≠ relative ∧ ¬ liable relative := by
  exact ⟨fun equal => innocence (equal ▸ finding),fun h => innocence (own relative h)⟩

/-! Deu.24.12 Deu.24.13 Deu.24.14 Deu.24.15 |  | What must happen before the day ends?
The pledge protects the borrower’s sleep and the wage supports the worker’s life. When one person is both borrower and worker, meeting one deadline leaves the other obligation in force. -/
theorem sunset (poor owesWages hasPledge pay restore : Prop)
    (wages : poor → owesWages → pay) (pledge : poor → hasPledge → restore)
    (need : poor) (earned : owesWages) (held : hasPledge) :
    pay ∧ restore :=
  ⟨wages need earned,pledge need held⟩

/-! Deu.24.17 Deu.24.18 Deu.24.22 |  | Why does the command repeat the memory of bondage?
The two appeals to Egypt frame two duties. Applying the same memory to both commands joins protection in court to provision at harvest. -/
theorem memory (freed justice provision : Prop) (egypt : freed)
    (court : freed → justice) (harvest : freed → provision) :
    ¬ (¬ justice ∨ ¬ provision) := by
  intro h
  exact h.elim (fun deny => deny (court egypt)) (fun deny => deny (harvest egypt))

/-! Deu.22.3 Deu.24.19 Deu.24.20 Deu.24.21 |  | Is the forgotten sheaf ordinary lost property?
The finder ordinarily restores a neighbor’s lost property. The passage assigns the forgotten sheaf to gleaners instead. Treating it as ordinary lost property would give incompatible instructions if taking it back is excluded. -/
theorem sheaf (ordinary restore : Prop)
    (general : ordinary → restore) (leave : ¬ restore) : ¬ ordinary :=
  fun h => leave (general h)

end Bible.LostAndFound
