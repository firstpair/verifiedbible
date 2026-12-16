namespace Bible.Watering

/-! Psa.103.13 Psa.103.14 |  | How does watering the hills reach both cattle and people?
The psalm moves from the watered hills to grass for animals and plants for human use. Reading the sequence as provision, distinguish the two beneficiaries and trace each to the same source. -/
theorem hills (watered grass plants cattle people : Prop)
    (growth : watered → grass ∧ plants) (forCattle : grass → cattle)
    (forPeople : plants → people) (rain : watered) : cattle ∧ people := by
  obtain ⟨g,p⟩ := growth rain
  exact ⟨forCattle g,forPeople p⟩

/-! Jer.31.10 Jer.31.11 Jer.31.12 |  | What does the watered garden describe?
The promise joins the gathering of a scattered people to an image of their restored life. Given that promise, renewed hunger would contradict one of its claims even if the garden image were left uninterpreted. -/
theorem garden (gathered flourishing hungry : Prop)
    (promise : gathered → flourishing ∧ ¬ hungry) :
    (gathered → flourishing) ∧ (hungry → ¬ gathered) := by
  exact ⟨fun g => (promise g).1,fun h g => (promise g).2 h⟩

/-! 1Co.3.5 1Co.3.6 1Co.3.7 1Co.3.8 1Co.3.9 | paul apollos | Does sharing the work imply identical rewards?
Paul plants, Apollo waters, and God gives growth. Paul describes the workers as one while assigning reward according to each person’s labour. A single rule applied to different amounts can give distinct results. The numbers illustrate the logic and make no claim about either worker’s actual reward. -/
theorem workers : ∃ reward : Nat → Nat, ∃ planting watering : Nat,
    planting > 0 ∧ watering > 0 ∧ reward planting ≠ reward watering := by
  exact ⟨id,1,2,by decide,by decide,by decide⟩

end Bible.Watering
