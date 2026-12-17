import OMAStatements.S_mo_466907

/-!
# Proof of MathOverflow 466907: Nerve of a poset, coset poset `𝒞_G ℱ`, and `G`-invariant cohomology

Complete proof of `OMA.S_mo_466907.main`:
1. Simplicial face identities and `d ∘ d = 0` in all degrees via upper/lower triangle pairing.
2. `G`-equivariance of `coboundary` on the coset poset `𝒞_G ℱ`.
3. Conical contracting homotopy (`d ∘ h + h ∘ d = id`) for any poset with a top element, giving
   `H^(n+1)(N(P), M) = 0` for all `n : ℕ` and `H⁰(N(P), M) ≅ M`.
4. `G`-equivariant conical contraction on `𝒞_G ℱ` when `⊤ ∈ ℱ`, giving `H^(n+1)(𝒞_G ℱ, M)^G = 0`.
-/

namespace MO466907Proof

open OMA.S_mo_466907

/-!
## Section 1: Simplicial Identities and `d ∘ d = 0`
-/

section SimplicialComplex

private theorem zsmul_sum {ι : Type 0} {M : Type 0} [AddCommGroup M]
    (s : Finset ι) (c : ℤ) (f : ι → M) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • f i :=
  map_sum (zsmulAddGroupHom c) f s

private theorem succAbove_val {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  unfold Fin.succAbove
  by_cases h : k.val < i.val
  · have h' : k.castSucc < i := h
    simp only [h', h, ite_true, Fin.val_castSucc]
  · have h' : ¬ k.castSucc < i := h
    simp only [h', h, ite_false, Fin.val_succ]

private theorem succAbove_comm_of_le {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j)
    (k : Fin (n + 1)) :
    i.castSucc.succAbove (j.succAbove k) = j.succ.succAbove (i.succAbove k) := by
  apply Fin.ext
  rw [succAbove_val, succAbove_val, succAbove_val, succAbove_val]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have hij' : i.val ≤ j.val := hij
  split_ifs <;> omega

private theorem face_comp_face {P : Type 0} [Preorder P] {n : ℕ}
    (i j : Fin (n + 2)) (σ : Simplex P (n + 2)) (hij : i ≤ j) :
    face j (face i.castSucc σ) = face i (face j.succ σ) := by
  apply Subtype.ext
  funext k
  change σ.1 (i.castSucc.succAbove (j.succAbove k)) = σ.1 (j.succ.succAbove (i.succAbove k))
  rw [succAbove_comm_of_le hij k]

private theorem coboundary_coboundary {P : Type 0} [Preorder P] {M : Type 0} [AddCommGroup M]
    (n : ℕ) (f : Simplex P n → M) (σ : Simplex P (n + 2)) :
    coboundary (n + 1) (coboundary n f) σ = 0 := by
  unfold coboundary
  have h1 :
      (∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val •
        ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • f (face j (face i σ))) =
      ∑ p : Fin (n + 3) × Fin (n + 2),
        (-1 : ℤ) ^ (p.1.val + p.2.val) • f (face p.2 (face p.1 σ)) := by
    calc (∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val •
            ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • f (face j (face i σ)))
        = ∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
            (-1 : ℤ) ^ (i.val + j.val) • f (face j (face i σ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [zsmul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_zsmul, ← pow_add]
      _ = ∑ p : Fin (n + 3) × Fin (n + 2),
            (-1 : ℤ) ^ (p.1.val + p.2.val) • f (face p.2 (face p.1 σ)) := by
          rw [Fintype.sum_prod_type]
  rw [h1]
  let g : Fin (n + 3) × Fin (n + 2) → M :=
    fun p => (-1 : ℤ) ^ (p.1.val + p.2.val) • f (face p.2 (face p.1 σ))
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2))))
    (p := fun q => q.1.val ≤ q.2.val) g
  rw [← hsplit]
  have hneg :
      (∑ p ∈ Finset.univ.filter (fun q : Fin (n + 3) × Fin (n + 2) => ¬ q.1.val ≤ q.2.val), g p) =
      - (∑ p ∈ Finset.univ.filter (fun q : Fin (n + 3) × Fin (n + 2) => q.1.val ≤ q.2.val), g p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp =>
        let hlt : p.2.val < p.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
        (p.2.castSucc, ⟨p.1.val - 1, by omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.val < p.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Fin.val_castSucc]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.2.val < p₁.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.2.val < p₂.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hp₂).2
      have hfst : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.fst heq
      have hsnd : (⟨p₁.1.val - 1, by omega⟩ : Fin (n + 2)) = ⟨p₂.1.val - 1, by omega⟩ :=
        congrArg Prod.snd heq
      have h2 : p₁.2 = p₂.2 := Fin.castSucc_injective _ hfst
      have h1_val : p₁.1.val - 1 = p₂.1.val - 1 := congrArg Fin.val hsnd
      have h1_eq : p₁.1 = p₂.1 := Fin.ext (by omega)
      exact Prod.ext h1_eq h2
    · intro q hq
      have hle : q.1.val ≤ q.2.val := (Finset.mem_filter.mp hq).2
      let p : Fin (n + 3) × Fin (n + 2) := (q.2.succ, ⟨q.1.val, by omega⟩)
      refine ⟨p, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [p, Fin.val_succ]
        omega
      · apply Prod.ext
        · apply Fin.ext
          rfl
        · apply Fin.ext
          simp only [p, Fin.val_succ]
          omega
    · intro p hp
      have hlt : p.2.val < p.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      let i : Fin (n + 2) := p.2
      let j : Fin (n + 2) := ⟨p.1.val - 1, by omega⟩
      have hij : i ≤ j := by
        change p.2.val ≤ p.1.val - 1
        omega
      have hp1 : p.1 = j.succ := by
        apply Fin.ext
        change p.1.val = (p.1.val - 1) + 1
        omega
      have hface : face p.2 (face p.1 σ) = face j (face i.castSucc σ) := by
        rw [hp1]
        exact (face_comp_face i j σ hij).symm
      dsimp only [g]
      rw [hface]
      have hexp : p.1.val + p.2.val = (i.castSucc.val + j.val) + 1 := by
        change p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1
        omega
      rw [hexp, pow_succ, mul_neg_one, neg_zsmul]
  rw [hneg, add_neg_cancel]

end SimplicialComplex

/-!
## Section 2: `G`-Equivariance of `coboundary` on the Coset Poset `𝒞_G ℱ`
-/

section CosetPosetEquivariance

private theorem face_actSimplex {G : Type 0} [Group G] {ℱ : Set (Subgroup G)} {n : ℕ}
    (g : G) (i : Fin (n + 2)) (σ : Simplex { S : Set G // S ∈ CosetPoset G ℱ } (n + 1)) :
    face i (actSimplex g σ) = actSimplex g (face i σ) := by
  apply Subtype.ext
  funext k
  rfl

private theorem coboundary_isGInvariant {G : Type 0} [Group G] {ℱ : Set (Subgroup G)}
    {M : Type 0} [AddCommGroup M] (n : ℕ)
    (f : Simplex { S : Set G // S ∈ CosetPoset G ℱ } n → M)
    (hf : IsGInvariant f) : IsGInvariant (coboundary n f) := by
  intro g σ
  unfold coboundary
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [face_actSimplex, hf g (face i σ)]

end CosetPosetEquivariance

/-!
## Section 3: Conical Contraction (Quillen's Lemma) for Posets with a Top Element
-/

section ConicalContraction

private def cone {P : Type 0} [Preorder P] (t : P) (ht : ∀ p : P, p ≤ t)
    {n : ℕ} (σ : Simplex P n) : Simplex P (n + 1) :=
  ⟨fun k : Fin (n + 2) => if h : k.val < n + 1 then σ.1 ⟨k.val, h⟩ else t, by
    intro a b hab
    dsimp only
    split_ifs with ha hb
    · exact σ.2 (show (⟨a.val, ha⟩ : Fin (n + 1)) ≤ ⟨b.val, hb⟩ from hab)
    · exact ht _
    · exfalso
      have hab' : a.val ≤ b.val := hab
      omega
    · exact le_refl t⟩

private theorem face_last_cone {P : Type 0} [Preorder P] (t : P) (ht : ∀ p : P, p ≤ t)
    {n : ℕ} (σ : Simplex P n) :
    face (Fin.last (n + 1)) (cone t ht σ) = σ := by
  apply Subtype.ext
  funext k
  change (if h : ((Fin.last (n + 1)).succAbove k).val < n + 1 then
    σ.1 ⟨((Fin.last (n + 1)).succAbove k).val, h⟩ else t) = σ.1 k
  have hv : ((Fin.last (n + 1)).succAbove k).val = k.val := by
    rw [Fin.succAbove_last, Fin.val_castSucc]
  simp only [hv, k.isLt, dite_true, Fin.eta]

private theorem face_castSucc_cone {P : Type 0} [Preorder P] (t : P) (ht : ∀ p : P, p ≤ t)
    {n : ℕ} (j : Fin (n + 2)) (σ : Simplex P (n + 1)) :
    face j.castSucc (cone t ht σ) = cone t ht (face j σ) := by
  apply Subtype.ext
  funext k
  change (if h1 : (j.castSucc.succAbove k).val < n + 2 then
      σ.1 ⟨(j.castSucc.succAbove k).val, h1⟩ else t) =
    (if h2 : k.val < n + 1 then σ.1 (j.succAbove ⟨k.val, h2⟩) else t)
  have hv : (j.castSucc.succAbove k).val =
      if k.val < j.val then k.val else k.val + 1 := by
    rw [succAbove_val, Fin.val_castSucc]
  by_cases hk : k.val < n + 1
  · have h1 : (j.castSucc.succAbove k).val < n + 2 := by
      rw [hv]
      split_ifs <;> omega
    rw [dif_pos h1, dif_pos hk]
    exact congrArg σ.1 (Fin.ext (by rw [hv, succAbove_val]))
  · have h1 : ¬ (j.castSucc.succAbove k).val < n + 2 := by
      rw [hv]
      have hk_eq : k.val = n + 1 := by omega
      have hj_lt : j.val < n + 2 := j.isLt
      split_ifs <;> omega
    rw [dif_neg h1, dif_neg hk]

private def homotopy {P : Type 0} [Preorder P] {M : Type 0} [AddCommGroup M]
    (t : P) (ht : ∀ p : P, p ≤ t) (n : ℕ) (f : Simplex P (n + 1) → M)
    (σ : Simplex P n) : M :=
  (-1 : ℤ) ^ (n + 1) • f (cone t ht σ)

private theorem homotopy_identity {P : Type 0} [Preorder P] {M : Type 0} [AddCommGroup M]
    (t : P) (ht : ∀ p : P, p ≤ t) (n : ℕ) (f : Simplex P (n + 1) → M)
    (σ : Simplex P (n + 1)) :
    coboundary n (homotopy t ht n f) σ + homotopy t ht (n + 1) (coboundary (n + 1) f) σ = f σ := by
  unfold coboundary homotopy
  dsimp only
  conv_lhs =>
    arg 2
    rw [Fin.sum_univ_castSucc, Fin.val_last, face_last_cone]
  rw [zsmul_add, ← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul,
    zsmul_sum]
  have hcancel :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (-1 : ℤ) ^ (n + 1) • f (cone t ht (face i σ))) +
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (n + 2) • (-1 : ℤ) ^ i.castSucc.val •
        f (face i.castSucc (cone t ht σ))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [face_castSucc_cone, Fin.val_castSucc, ← mul_zsmul, ← mul_zsmul, ← add_zsmul]
    have hcoef : (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ (n + 1) +
        (-1 : ℤ) ^ (n + 2) * (-1 : ℤ) ^ i.val = 0 := by
      rw [pow_succ (-1 : ℤ) (n + 1), mul_neg_one, neg_mul, mul_comm ((-1 : ℤ) ^ (n + 1)),
        add_neg_cancel]
    rw [hcoef, zero_zsmul]
  rw [← add_assoc, hcancel, zero_add]

private theorem conical_vanishing {P : Type 0} [Preorder P] {M : Type 0} [AddCommGroup M]
    (t : P) (ht : ∀ p : P, p ≤ t) (n : ℕ) (f : Simplex P (n + 1) → M)
    (hf : ∀ σ : Simplex P (n + 2), coboundary (n + 1) f σ = 0) :
    ∃ g : Simplex P n → M, ∀ σ : Simplex P (n + 1), coboundary n g σ = f σ := by
  refine ⟨homotopy t ht n f, fun σ => ?_⟩
  have h := homotopy_identity t ht n f σ
  have hzero : homotopy t ht (n + 1) (coboundary (n + 1) f) σ = 0 := by
    unfold homotopy
    rw [hf (cone t ht σ), zsmul_zero]
  rw [hzero, add_zero] at h
  exact h

private theorem conical_h0_const {P : Type 0} [Preorder P] {M : Type 0} [AddCommGroup M]
    (t : P) (ht : ∀ p : P, p ≤ t) (f : Simplex P 0 → M)
    (hf : ∀ σ : Simplex P 1, coboundary 0 f σ = 0) (σ : Simplex P 0) :
    f σ = f ⟨fun _ => t, fun _ _ _ => le_refl t⟩ := by
  have h := hf (cone t ht σ)
  unfold coboundary at h
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul, one_zsmul] at h
  have hf0 : face (0 : Fin 2) (cone t ht σ) = ⟨fun _ => t, fun _ _ _ => le_refl t⟩ := by
    apply Subtype.ext
    funext k
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    rfl
  have hf1 : face (1 : Fin 2) (cone t ht σ) = σ := by
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    rw [h1]
    exact face_last_cone t ht σ
  rw [hf0, hf1] at h
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)).symm

end ConicalContraction

/-!
## Section 4: `G`-Equivariant Vanishing on `𝒞_G ℱ` when `⊤ ∈ ℱ`
-/

section EquivariantCosetVanishing

private theorem leftTranslate_univ {G : Type 0} [Group G] (g : G) :
    leftTranslate g (Set.univ : Set G) = Set.univ := by
  ext x
  simp only [leftTranslate, Set.mem_image, Set.mem_univ, true_and, iff_true]
  exact ⟨g⁻¹ * x, mul_inv_cancel_left g x⟩

private theorem coset_equivariant_vanishing {G : Type 0} [Group G] (ℱ : Set (Subgroup G))
    (M : Type 0) [AddCommGroup M] (htop : ∃ H ∈ ℱ, (H : Set G) = Set.univ)
    (n : ℕ) (f : Simplex { S : Set G // S ∈ CosetPoset G ℱ } (n + 1) → M)
    (hinv : IsGInvariant f)
    (hf : ∀ σ : Simplex { S : Set G // S ∈ CosetPoset G ℱ } (n + 2),
      coboundary (n + 1) f σ = 0) :
    ∃ g : Simplex { S : Set G // S ∈ CosetPoset G ℱ } n → M,
      IsGInvariant g ∧
      ∀ σ : Simplex { S : Set G // S ∈ CosetPoset G ℱ } (n + 1), coboundary n g σ = f σ := by
  rcases htop with ⟨H, hH, hHuniv⟩
  let topCoset : { S : Set G // S ∈ CosetPoset G ℱ } :=
    ⟨Set.univ, ⟨1, H, hH, by
      rw [hHuniv]
      exact (leftTranslate_univ (1 : G)).symm⟩⟩
  have hle_top : ∀ p : { S : Set G // S ∈ CosetPoset G ℱ }, p ≤ topCoset :=
    fun p _ _ => Set.mem_univ _
  refine ⟨homotopy topCoset hle_top n f, ?_, ?_⟩
  · intro g σ
    unfold homotopy
    have hcone : cone topCoset hle_top (actSimplex g σ) =
        actSimplex g (cone topCoset hle_top σ) := by
      apply Subtype.ext
      funext k
      apply Subtype.ext
      change (if h : k.val < n + 1 then (actSimplex g σ).1 ⟨k.val, h⟩ else topCoset).1 =
        leftTranslate g (if h : k.val < n + 1 then σ.1 ⟨k.val, h⟩ else topCoset).1
      by_cases hk : k.val < n + 1
      · simp only [hk, dite_true]
        rfl
      · simp only [hk, dite_false]
        exact (leftTranslate_univ g).symm
    rw [hcone, hinv g (cone topCoset hle_top σ)]
  · intro σ
    have h := homotopy_identity topCoset hle_top n f σ
    have hzero : homotopy topCoset hle_top (n + 1) (coboundary (n + 1) f) σ = 0 := by
      unfold homotopy
      rw [hf (cone topCoset hle_top σ), zsmul_zero]
    rw [hzero, add_zero] at h
    exact h

end EquivariantCosetVanishing

end MO466907Proof

/-- Complete proof of `OMA.S_mo_466907.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_466907.main :=
  ⟨fun _ _ _ _ n =>
     ⟨fun i j σ hij => MO466907Proof.face_comp_face i j σ hij,
      fun f σ => MO466907Proof.coboundary_coboundary n f σ⟩,
   fun _ _ _ _ _ n f hf => MO466907Proof.coboundary_isGInvariant n f hf,
   fun _ _ _ _ t ht =>
     ⟨fun n f hf => MO466907Proof.conical_vanishing t ht n f hf,
      fun f hf σ => MO466907Proof.conical_h0_const t ht f hf σ⟩,
   fun _ _ ℱ M _ htop n f hinv hf =>
     MO466907Proof.coset_equivariant_vanishing ℱ M htop n f hinv hf⟩
