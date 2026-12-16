namespace Bible.PsalmWashings

/-! Psa.50.4 Psa.50.5 Psa.50.9 | david | Does asking to be washed already assert that the washing took place?
The speaker acknowledges guilt and asks for cleansing. The later parallel lines connect sprinkling with cleansing and washing with becoming whiter than snow. Even when both connections are granted, the request alone leaves their fulfilment open. -/
theorem request : ∃ asks sprinkled cleansed washed white : Prop,
    asks ∧ (sprinkled → cleansed) ∧ (washed → white) ∧ ¬ washed ∧ ¬ white := by
  exact ⟨True,False,False,False,False,True.intro,id,id,id,id⟩

/-! Psa.57.11 Psa.57.12 |  | What does the observer conclude in the closing lines?
The poem moves from a stark washing image to a statement about the fruit of justice and judgment on earth. Treat the last line as a report of what an observer will say. The model does not turn the image into an instruction. -/
theorem observer (sees speaks fruit judgment : Prop)
    (reaction : sees → speaks) (contentOfSpeech : speaks → fruit ∧ judgment)
    (witness : sees) : speaks ∧ fruit ∧ judgment := by
  exact ⟨reaction witness,contentOfSpeech (reaction witness)⟩

/-! Psa.72.12 Psa.72.13 Psa.72.14 Psa.72.15 Psa.72.16 Psa.72.17 |  | Does present prosperity settle whether washing one’s hands was in vain?
The speaker sees the prosperity of wrongdoers and is tempted to call innocence futile. The sanctuary introduces their eventual end. A case in which prosperity ends badly shows why present success alone cannot guarantee lasting success. -/
theorem horizon (prosper finalSuccess : Prop) (now : prosper)
    (reversal : ¬ finalSuccess) : ¬ (prosper → finalSuccess) := by
  exact fun h => reversal (h now)

end Bible.PsalmWashings
