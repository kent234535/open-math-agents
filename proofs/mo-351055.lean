import OMAStatements.S_mo_351055

open OMA.S_mo_351055

private lemma add_map_zero {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : ∀ u v : M, f (u + v) = f u + f v) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by
    rw [← hf 0 0, add_zero, add_zero]
  exact add_left_cancel h

private lemma add_map_neg {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : ∀ u v : M, f (u + v) = f u + f v) (u : M) : f (-u) = -f u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hf (-u) u, neg_add_cancel, add_map_zero hf]

private lemma add_map_sub {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {f : M → N} (hf : ∀ u v : M, f (u + v) = f u + f v) (u v : M) : f (u - v) = f u - f v := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hf, add_map_neg hf]

private lemma cohom_symm {M : Type} [AddCommGroup M] {m1 : M → M}
    (hm1 : ∀ u v : M, m1 (u + v) = m1 u + m1 v) {x y : M}
    (h : Cohomologous m1 x y) : Cohomologous m1 y x := by
  rcases h with ⟨z, hz⟩
  refine ⟨-z, ?_⟩
  rw [add_map_neg hm1, ← hz, neg_sub]

private lemma cohom_trans {M : Type} [AddCommGroup M] {m1 : M → M}
    (hm1 : ∀ u v : M, m1 (u + v) = m1 u + m1 v) {x y z : M}
    (h1 : Cohomologous m1 x y) (h2 : Cohomologous m1 y z) : Cohomologous m1 x z := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨u + v, ?_⟩
  rw [hm1 u v, ← hu, ← hv, sub_add_sub_cancel]

private lemma cohom_chain_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {m1M : M → M} {m1N : N → N} {φ : M → N}
    (hφ_add : ∀ u v : M, φ (u + v) = φ u + φ v)
    (hφ_chain : ∀ u : M, m1N (φ u) = φ (m1M u))
    {x y : M} (h : Cohomologous m1M x y) : Cohomologous m1N (φ x) (φ y) := by
  rcases h with ⟨z, hz⟩
  refine ⟨φ z, ?_⟩
  rw [← add_map_sub hφ_add, hz, hφ_chain]

theorem OMA.solution : type_of% @OMA.S_mo_351055.main := by
  intro R ObA ObB _ HomA HomB _ _ _ _ m1A m2A m3A σA eA m1B m2B m3B σB eB
    F0 F1 F2 G0 G1 G2 Φ Ψ hCatA hCatB hF hG hAdj
  rcases hCatA with ⟨hm1A_add, _hm1A_sq, hm2A_l, hm2A_r, hleibA, hσA_inv, hσA, hm3A_eq, hm3A_z1, hm3A_z2,
    hm3A_z3, heA_coc, heA_l, heA_r⟩
  rcases hCatB with ⟨hm1B_add, _, _, _, _, _, _, _, _, _, _, heB_coc, heB_l, heB_r⟩
  rcases hF with ⟨hF1_add, hF1_chain, hF2_eq, hF2_z1, hF2_z2⟩
  rcases hG with ⟨hG1_add, hG1_chain, _, _, _⟩
  rcases hAdj with ⟨hΦ_add, hΦ_chain, hΨ_add, hΨ_chain, hΨΦ, hΦΨ,
    hΦ_natX, hΦ_natY, hΨ_natX, hΨ_natY⟩
  have hF1_coc : ∀ X Y : ObA, ∀ f : HomA X Y,
      IsCocycle (m1A X Y) f → IsCocycle (m1B (F0 X) (F0 Y)) (F1 X Y f) := by
    intro X Y f hf
    dsimp only [IsCocycle] at hf ⊢
    rw [hF1_chain, hf, add_map_zero (hF1_add X Y)]
  have hG1_coc : ∀ X Y : ObB, ∀ g : HomB X Y,
      IsCocycle (m1B X Y) g → IsCocycle (m1A (G0 X) (G0 Y)) (G1 X Y g) := by
    intro X Y g hg
    dsimp only [IsCocycle] at hg ⊢
    rw [hG1_chain, hg, add_map_zero (hG1_add X Y)]
  refine ⟨?_, ?_, ?_⟩
  -- (1) Well-definedness & associativity of `H^•(A)`
  · refine ⟨?_, ?_, ?_⟩
    · intro X Y Z g f hg hf
      dsimp only [IsCocycle] at hg hf ⊢
      rw [hleibA, hg, hf, add_map_zero (f := fun u => m2A X Y Z u f) (fun u v => hm2A_l X Y Z u v f),
        add_map_zero (f := fun u => m2A X Y Z (σA Y Z g) u) (fun u v => hm2A_r X Y Z (σA Y Z g) u v), add_zero]
    · intro X Y Z g g' f f' hg hf' hgg' hff'
      rcases hgg' with ⟨u, hu⟩
      rcases hff' with ⟨v, hv⟩
      have h1 : Cohomologous (m1A X Z) (m2A X Y Z g f) (m2A X Y Z g f') := by
        refine ⟨m2A X Y Z (σA Y Z g) v, ?_⟩
        rw [← add_map_sub (f := fun x => m2A X Y Z g x) (fun x y => hm2A_r X Y Z g x y), hv, hleibA,
          hσA, hg, neg_zero, hσA_inv, add_map_zero (f := fun x => m2A X Y Z x v) (fun x y => hm2A_l X Y Z x y v), zero_add]
      have h2 : Cohomologous (m1A X Z) (m2A X Y Z g f') (m2A X Y Z g' f') := by
        refine ⟨m2A X Y Z u f', ?_⟩
        rw [← add_map_sub (f := fun x => m2A X Y Z x f') (fun x y => hm2A_l X Y Z x y f'), hu, hleibA,
          hf', add_map_zero (f := fun x => m2A X Y Z (σA Y Z u) x) (fun x y => hm2A_r X Y Z (σA Y Z u) x y), add_zero]
      exact cohom_trans (hm1A_add X Z) h1 h2
    · intro W X Y Z h g f hh hg hf
      refine ⟨m3A W X Y Z h g f, ?_⟩
      rw [hm3A_eq, hh, hg, hf, hm3A_z1, hm3A_z2, hm3A_z3, add_zero, add_zero, add_zero]
  -- (2) Cohomological functoriality of `F` via `F₂`
  · refine ⟨hF1_coc, ?_, ?_⟩
    · intro X Y f f' hff'
      exact cohom_chain_map (hF1_add X Y) (hF1_chain X Y) hff'
    · intro X Y Z g f hg hf
      refine ⟨F2 X Y Z g f, ?_⟩
      rw [hF2_eq, hg, hf, hF2_z1, hF2_z2, add_zero, add_zero]
  -- (3) Construction of unit `η` and counit `ε`
  · let η : ∀ X : ObA, HomA X (G0 (F0 X)) := fun X => Φ X (F0 X) (eB (F0 X))
    let ε : ∀ Y : ObB, HomB (F0 (G0 Y)) Y := fun Y => Ψ (G0 Y) Y (eA (G0 Y))
    have hη_coc : ∀ X : ObA, IsCocycle (m1A X (G0 (F0 X))) (η X) := by
      intro X
      dsimp only [IsCocycle, η]
      rw [hΦ_chain, heB_coc (F0 X), add_map_zero (hΦ_add X (F0 X))]
    have hε_coc : ∀ Y : ObB, IsCocycle (m1B (F0 (G0 Y)) Y) (ε Y) := by
      intro Y
      dsimp only [IsCocycle, ε]
      rw [hΨ_chain, heA_coc (G0 Y), add_map_zero (hΨ_add (G0 Y) Y)]
    have hΦ_rec : ∀ X : ObA, ∀ Y : ObB, ∀ u : HomB (F0 X) Y,
        IsCocycle (m1B (F0 X) Y) u →
        Cohomologous (m1A X (G0 Y))
          (Φ X Y u)
          (m2A X (G0 (F0 X)) (G0 Y) (G1 (F0 X) Y u) (η X)) := by
      intro X Y u hu
      have h1 : Cohomologous (m1A X (G0 Y))
          (Φ X Y (m2B (F0 X) (F0 X) Y u (eB (F0 X)))) (Φ X Y u) :=
        cohom_chain_map (hΦ_add X Y) (hΦ_chain X Y) (heB_r (F0 X) Y u hu)
      have h2 := hΦ_natY X (F0 X) Y u (eB (F0 X)) hu (heB_coc (F0 X))
      exact cohom_trans (hm1A_add X (G0 Y)) (cohom_symm (hm1A_add X (G0 Y)) h1) h2
    have hΨ_rec : ∀ X : ObA, ∀ Y : ObB, ∀ v : HomA X (G0 Y),
        IsCocycle (m1A X (G0 Y)) v →
        Cohomologous (m1B (F0 X) Y)
          (Ψ X Y v)
          (m2B (F0 X) (F0 (G0 Y)) Y (ε Y) (F1 X (G0 Y) v)) := by
      intro X Y v hv
      have h1 : Cohomologous (m1B (F0 X) Y)
          (Ψ X Y (m2A X (G0 Y) (G0 Y) (eA (G0 Y)) v)) (Ψ X Y v) :=
        cohom_chain_map (hΨ_add X Y) (hΨ_chain X Y) (heA_l X (G0 Y) v hv)
      have h2 := hΨ_natX X (G0 Y) Y v (eA (G0 Y)) hv (heA_coc (G0 Y))
      exact cohom_trans (hm1B_add (F0 X) Y) (cohom_symm (hm1B_add (F0 X) Y) h1) h2
    refine ⟨hη_coc, hε_coc, hΦ_rec, hΨ_rec, ?_, ?_, ?_, ?_⟩
    -- Homotopy naturality of `η`
    · intro X X' f hf
      have hFf : IsCocycle (m1B (F0 X) (F0 X')) (F1 X X' f) := hF1_coc X X' f hf
      have h1 := cohom_symm (hm1A_add X (G0 (F0 X'))) (hΦ_rec X (F0 X') (F1 X X' f) hFf)
      have h2 : Cohomologous (m1A X (G0 (F0 X')))
          (Φ X (F0 X') (m2B (F0 X) (F0 X') (F0 X') (eB (F0 X')) (F1 X X' f)))
          (Φ X (F0 X') (F1 X X' f)) :=
        cohom_chain_map (hΦ_add X (F0 X')) (hΦ_chain X (F0 X'))
          (heB_l (F0 X) (F0 X') (F1 X X' f) hFf)
      have h3 := hΦ_natX X X' (F0 X') f (eB (F0 X')) hf (heB_coc (F0 X'))
      exact cohom_trans (hm1A_add X (G0 (F0 X'))) h1
        (cohom_trans (hm1A_add X (G0 (F0 X'))) (cohom_symm (hm1A_add X (G0 (F0 X'))) h2) h3)
    -- Homotopy naturality of `ε`
    · intro Y Y' g hg
      have hGg : IsCocycle (m1A (G0 Y) (G0 Y')) (G1 Y Y' g) := hG1_coc Y Y' g hg
      have h1 := hΨ_natY (G0 Y) Y Y' g (eA (G0 Y)) hg (heA_coc (G0 Y))
      have h2 : Cohomologous (m1B (F0 (G0 Y)) Y')
          (Ψ (G0 Y) Y' (m2A (G0 Y) (G0 Y) (G0 Y') (G1 Y Y' g) (eA (G0 Y))))
          (Ψ (G0 Y) Y' (G1 Y Y' g)) :=
        cohom_chain_map (hΨ_add (G0 Y) Y') (hΨ_chain (G0 Y) Y')
          (heA_r (G0 Y) (G0 Y') (G1 Y Y' g) hGg)
      have h3 := hΨ_rec (G0 Y) Y' (G1 Y Y' g) hGg
      exact cohom_trans (hm1B_add (F0 (G0 Y)) Y')
        (cohom_symm (hm1B_add (F0 (G0 Y)) Y') h1)
        (cohom_trans (hm1B_add (F0 (G0 Y)) Y') h2 h3)
    -- Left homotopy triangle identity
    · intro X
      have h1 := cohom_symm (hm1B_add (F0 X) (F0 X)) (hΨ_rec X (F0 X) (η X) (hη_coc X))
      have h2 := hΨΦ X (F0 X) (eB (F0 X)) (heB_coc (F0 X))
      exact cohom_trans (hm1B_add (F0 X) (F0 X)) h1 h2
    -- Right homotopy triangle identity
    · intro Y
      have h1 := cohom_symm (hm1A_add (G0 Y) (G0 Y)) (hΦ_rec (G0 Y) Y (ε Y) (hε_coc Y))
      have h2 := hΦΨ (G0 Y) Y (eA (G0 Y)) (heA_coc (G0 Y))
      exact cohom_trans (hm1A_add (G0 Y) (G0 Y)) h1 h2
