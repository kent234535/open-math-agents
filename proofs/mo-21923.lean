import OMAStatements.S_mo_21923

namespace OMA.S_mo_21923

private theorem sub_eq_zero_iff (G : AbGroup) (x y : G.Carrier) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    calc x = G.add x G.zero := (G.add_zero x).symm
      _ = G.add x (G.add (G.neg y) y) := by rw [G.add_comm (G.neg y) y, G.add_neg_cancel]
      _ = G.add (G.add x (G.neg y)) y := (G.add_assoc x (G.neg y) y).symm
      _ = G.add G.zero y := by rw [h]
      _ = y := G.zero_add y
  · intro h
    rw [h, G.add_neg_cancel]

private theorem add_left_cancel (G : AbGroup) (z x y : G.Carrier)
    (h : G.add z x = G.add z y) : x = y := by
  have h1 : G.add (G.neg z) (G.add z x) = G.add (G.neg z) (G.add z y) :=
    congrArg (G.add (G.neg z)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_comm (G.neg z) z, G.add_neg_cancel,
      G.zero_add, G.zero_add] at h1
  exact h1

private theorem hom_eq_iff_sub_zero {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun x = f.toFun y ↔ f.toFun (A.add x (A.neg y)) = B.zero := by
  rw [f.map_add, f.map_neg, sub_eq_zero_iff]

private theorem I_comp_a_zero (E : DiffKExactSeq) (ω : E.Form.Carrier) :
    E.I.toFun (E.a.toFun ω) = E.K_top.zero :=
  (E.exact_at_Khat (E.a.toFun ω)).mpr ⟨ω, rfl⟩

private theorem a_eq_iff_diff_in_ch (E : DiffKExactSeq) (ω₁ ω₂ : E.Form.Carrier) :
    E.a.toFun ω₁ = E.a.toFun ω₂ ↔
      ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂) := by
  rw [hom_eq_iff_sub_zero E.a ω₁ ω₂, E.exact_at_Form]

private theorem section_decomp (E : DiffKExactSeq) (s : AbHom E.K_top E.K_hat)
    (hs : ∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y) (u : E.K_hat.Carrier) :
    ∃ (y : E.K_top.Carrier) (ω : E.Form.Carrier),
      E.K_hat.add (s.toFun y) (E.a.toFun ω) = u := by
  let y := E.I.toFun u
  have hker : E.I.toFun (E.K_hat.add u (E.K_hat.neg (s.toFun y))) = E.K_top.zero := by
    rw [E.I.map_add, E.I.map_neg, hs y, E.K_top.add_neg_cancel]
  obtain ⟨ω, hω⟩ := (E.exact_at_Khat _).mp hker
  refine ⟨y, ω, ?_⟩
  rw [hω, E.K_hat.add_comm (s.toFun y), E.K_hat.add_assoc,
      E.K_hat.add_comm (E.K_hat.neg (s.toFun y)) (s.toFun y),
      E.K_hat.add_neg_cancel, E.K_hat.add_zero]

private theorem part1_trivial_forms (E : DiffKExactSeq)
    (htriv : ∀ ω : E.Form.Carrier, ω = E.Form.zero) :
    (∀ u v : E.K_hat.Carrier, E.I.toFun u = E.I.toFun v → u = v) ∧
    (∀ y : E.K_top.Carrier, ∃ u : E.K_hat.Carrier, E.I.toFun u = y) := by
  refine ⟨?_, E.I_surj⟩
  intro u v huv
  have hsub : E.I.toFun (E.K_hat.add u (E.K_hat.neg v)) = E.K_top.zero :=
    (hom_eq_iff_sub_zero E.I u v).mp huv
  obtain ⟨ω, hω⟩ := (E.exact_at_Khat _).mp hsub
  have hz : E.K_hat.add u (E.K_hat.neg v) = E.K_hat.zero := by
    rw [← hω, htriv ω, E.a.map_zero]
  exact (sub_eq_zero_iff E.K_hat u v).mp hz

private theorem part2_trivial_top (E : DiffKExactSeq)
    (htriv : ∀ y : E.K_top.Carrier, y = E.K_top.zero) :
    (∀ u : E.K_hat.Carrier, ∃ ω : E.Form.Carrier, E.a.toFun ω = u) ∧
    (∀ ω₁ ω₂ : E.Form.Carrier,
      E.a.toFun ω₁ = E.a.toFun ω₂ ↔
        ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂)) := by
  refine ⟨?_, a_eq_iff_diff_in_ch E⟩
  intro u
  exact (E.exact_at_Khat u).mp (htriv (E.I.toFun u))

private theorem part3_split_even_sphere (E : DiffKExactSeq)
    (htriv : ∀ x : E.K_prev.Carrier, x = E.K_prev.zero)
    (s : AbHom E.K_top E.K_hat) (hs : ∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y) :
    (∀ ω₁ ω₂ : E.Form.Carrier, E.a.toFun ω₁ = E.a.toFun ω₂ → ω₁ = ω₂) ∧
    (∀ y₁ y₂ : E.K_top.Carrier, ∀ ω₁ ω₂ : E.Form.Carrier,
      E.K_hat.add (s.toFun y₁) (E.a.toFun ω₁) = E.K_hat.add (s.toFun y₂) (E.a.toFun ω₂) →
      y₁ = y₂ ∧ ω₁ = ω₂) ∧
    (∀ u : E.K_hat.Carrier, ∃ (y : E.K_top.Carrier) (ω : E.Form.Carrier),
      E.K_hat.add (s.toFun y) (E.a.toFun ω) = u) := by
  have ha_inj : ∀ ω₁ ω₂ : E.Form.Carrier, E.a.toFun ω₁ = E.a.toFun ω₂ → ω₁ = ω₂ := by
    intro ω₁ ω₂ ha
    obtain ⟨x, hx⟩ := (a_eq_iff_diff_in_ch E ω₁ ω₂).mp ha
    have hz : E.Form.add ω₁ (E.Form.neg ω₂) = E.Form.zero := by
      rw [← hx, htriv x, E.ch.map_zero]
    exact (sub_eq_zero_iff E.Form ω₁ ω₂).mp hz
  refine ⟨ha_inj, ?_, section_decomp E s hs⟩
  intro y₁ y₂ ω₁ ω₂ heq
  have hy : y₁ = y₂ := by
    have hI := congrArg E.I.toFun heq
    rw [E.I.map_add, E.I.map_add, hs y₁, hs y₂, I_comp_a_zero E ω₁, I_comp_a_zero E ω₂,
        E.K_top.add_zero, E.K_top.add_zero] at hI
    exact hI
  subst hy
  exact ⟨rfl, ha_inj ω₁ ω₂ (add_left_cancel E.K_hat (s.toFun y₁) (E.a.toFun ω₁) (E.a.toFun ω₂) heq)⟩

private theorem part4_gillet_soule (E : DiffKExactSeq) :
    ((∀ ω : E.Form.Carrier, ∃ x : E.K_prev.Carrier, E.ch.toFun x = ω) →
      (∀ ω : E.Form.Carrier, E.a.toFun ω = E.K_hat.zero) ∧
      (∀ u v : E.K_hat.Carrier, E.I.toFun u = E.I.toFun v → u = v) ∧
      (∀ y : E.K_top.Carrier, ∃ u : E.K_hat.Carrier, E.I.toFun u = y)) ∧
    (∀ s : AbHom E.K_top E.K_hat, (∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y) →
      (∀ u : E.K_hat.Carrier, ∃ (y : E.K_top.Carrier) (ω : E.Form.Carrier),
        E.K_hat.add (s.toFun y) (E.a.toFun ω) = u) ∧
      (∀ y₁ y₂ : E.K_top.Carrier, ∀ ω₁ ω₂ : E.Form.Carrier,
        E.K_hat.add (s.toFun y₁) (E.a.toFun ω₁) = E.K_hat.add (s.toFun y₂) (E.a.toFun ω₂) ↔
        y₁ = y₂ ∧ ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂))) := by
  constructor
  · intro hsurj
    have ha_zero : ∀ ω : E.Form.Carrier, E.a.toFun ω = E.K_hat.zero :=
      fun ω => (E.exact_at_Form ω).mpr (hsurj ω)
    refine ⟨ha_zero, ?_, E.I_surj⟩
    intro u v huv
    have hsub : E.I.toFun (E.K_hat.add u (E.K_hat.neg v)) = E.K_top.zero :=
      (hom_eq_iff_sub_zero E.I u v).mp huv
    obtain ⟨ω, hω⟩ := (E.exact_at_Khat _).mp hsub
    have hz : E.K_hat.add u (E.K_hat.neg v) = E.K_hat.zero := by
      rw [← hω, ha_zero ω]
    exact (sub_eq_zero_iff E.K_hat u v).mp hz
  · intro s hs
    refine ⟨section_decomp E s hs, ?_⟩
    intro y₁ y₂ ω₁ ω₂
    constructor
    · intro heq
      have hy : y₁ = y₂ := by
        have hI := congrArg E.I.toFun heq
        rw [E.I.map_add, E.I.map_add, hs y₁, hs y₂, I_comp_a_zero E ω₁, I_comp_a_zero E ω₂,
            E.K_top.add_zero, E.K_top.add_zero] at hI
        exact hI
      subst hy
      have ha : E.a.toFun ω₁ = E.a.toFun ω₂ :=
        add_left_cancel E.K_hat (s.toFun y₁) (E.a.toFun ω₁) (E.a.toFun ω₂) heq
      exact ⟨rfl, (a_eq_iff_diff_in_ch E ω₁ ω₂).mp ha⟩
    · intro ⟨hy, hch⟩
      subst hy
      have ha : E.a.toFun ω₁ = E.a.toFun ω₂ := (a_eq_iff_diff_in_ch E ω₁ ω₂).mpr hch
      rw [ha]

end OMA.S_mo_21923

theorem OMA.solution : type_of% @OMA.S_mo_21923.main :=
  ⟨OMA.S_mo_21923.part1_trivial_forms,
   OMA.S_mo_21923.part2_trivial_top,
   OMA.S_mo_21923.part3_split_even_sphere,
   OMA.S_mo_21923.part4_gillet_soule⟩
