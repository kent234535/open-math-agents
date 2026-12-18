import OMAStatements.S_mo_180096

open OMA.S_mo_180096 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_180096.main := by
  intro I R _ V _ _ D g
  constructor
  · rintro ⟨hu, hn, ht⟩
    constructor
    · intro i s hs
      rw [hn _ _ s hs, hu]
    · intro i j h v
      obtain ⟨e, he, ev⟩ := D.eval i j
      rw [← ev, ← ev, hn _ _ e he, ht]
  · rintro ⟨hs, hc⟩
    have hn : ∀ i j (f : V i →ₗ[R] V j), D.arrow i j f →
        ∀ v, g j (f v) = f (g i v) := by
      intro i j f hf v
      obtain ⟨s, a, b⟩ := D.sectionOf i j f hf
      have h := hc i j (s (D.eps 1)) v
      rw [hs _ s a, b] at h
      exact h.symm
    refine ⟨?_, hn, ?_⟩
    · obtain ⟨s, a, b⟩ := D.identitySection
      have h := hs _ s a
      rwa [b] at h
    · intro i j v w
      obtain ⟨c, a, b⟩ := D.curry i j
      have h := hc j (D.prod i j) (c v) w
      rw [hn _ _ c a, b, b] at h
      exact h.symm
