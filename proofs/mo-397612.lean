import OMAStatements.S_mo_397612

/-!
# Proof of MathOverflow 397612

We prove:
1. Every Hadamard-invertible symmetric $k$-linear operad in $\mathrm{Vect}_k$ has trivial
   $\Sigma_n$-actions for all $n$ and is isomorphic as a symmetric operad to $\mathrm{Comm}$.
2. The graded operadic suspensions $\Lambda^d \mathrm{Comm}$ ($d \in \mathbb{Z}$) form a group
   under Hadamard tensor product with explicit inverse $\Lambda^{-d} \mathrm{Comm}$.
3. The Boardman–Vogt interchange law yields Eckmann–Hilton commutativity and associativity.
-/

open scoped TensorProduct

namespace OMA.P_mo_397612

open OMA.S_mo_397612

section TensorOneDim

private lemma exists_basis_of_tensor_equiv_field {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (Φ : V ⊗[k] W ≃ₗ[k] k) :
    (∃ e : V, e ≠ 0 ∧ ∀ x : V, ∃ c : k, x = c • e) ∧
    (∃ e' : W, e' ≠ 0 ∧ ∀ y : W, ∃ c : k, y = c • e') ∧
    (∀ (x : V) (y : W), x ≠ 0 → y ≠ 0 → x ⊗ₜ[k] y ≠ 0) := by
  classical
  let bV := Module.Basis.ofVectorSpace k V
  let bW := Module.Basis.ofVectorSpace k W
  have hneV : Nonempty (Module.Basis.ofVectorSpaceIndex k V) := by
    by_contra h
    have hV0 : ∀ x : V, x = 0 := fun x =>
      bV.repr.injective (by
        ext i
        exact False.elim (h ⟨i⟩))
    have hT0 : ∀ t : V ⊗[k] W, t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y => rw [hV0 x, TensorProduct.zero_tmul]
      | add t₁ t₂ h₁ h₂ => rw [h₁, h₂, add_zero]
    have h1 : (1 : k) = 0 := by
      calc (1 : k) = Φ (Φ.symm 1) := (Φ.apply_symm_apply 1).symm
        _ = Φ 0 := by rw [hT0 (Φ.symm 1)]
        _ = 0 := map_zero Φ
    exact one_ne_zero h1
  have hneW : Nonempty (Module.Basis.ofVectorSpaceIndex k W) := by
    by_contra h
    have hW0 : ∀ y : W, y = 0 := fun y =>
      bW.repr.injective (by
        ext j
        exact False.elim (h ⟨j⟩))
    have hT0 : ∀ t : V ⊗[k] W, t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y => rw [hW0 y, TensorProduct.tmul_zero]
      | add t₁ t₂ h₁ h₂ => rw [h₁, h₂, add_zero]
    have h1 : (1 : k) = 0 := by
      calc (1 : k) = Φ (Φ.symm 1) := (Φ.apply_symm_apply 1).symm
        _ = Φ 0 := by rw [hT0 (Φ.symm 1)]
        _ = 0 := map_zero Φ
    exact one_ne_zero h1
  obtain ⟨i₀⟩ := hneV
  obtain ⟨j₀⟩ := hneW
  let coord : Module.Basis.ofVectorSpaceIndex k V → Module.Basis.ofVectorSpaceIndex k W →
      V ⊗[k] W →ₗ[k] k := fun i j =>
    TensorProduct.lift (LinearMap.mk₂ k (fun x y => bV.repr x i * bW.repr y j)
      (fun x₁ x₂ y => by simp [add_mul])
      (fun c x y => by simp [mul_assoc])
      (fun x y₁ y₂ => by simp [mul_add])
      (fun c x y => by simp [mul_left_comm]))
  have hcoord_tmul : ∀ i j x y, coord i j (x ⊗ₜ[k] y) = bV.repr x i * bW.repr y j :=
    fun _ _ _ _ => rfl
  have hsubV : ∀ i : Module.Basis.ofVectorSpaceIndex k V, i = i₀ := by
    intro i
    by_contra hne
    have hne' : i₀ ≠ i := Ne.symm hne
    let v₁ : V ⊗[k] W := bV i₀ ⊗ₜ[k] bW j₀
    let v₂ : V ⊗[k] W := bV i ⊗ₜ[k] bW j₀
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0
      have h1 : coord i₀ j₀ v₁ = 1 := by simp [v₁, hcoord_tmul]
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hΦ₁ : Φ v₁ ≠ 0 := fun h0 => hv₁_ne (Φ.injective (by rw [h0, map_zero]))
    have hlin : Φ (Φ v₂ • v₁ - Φ v₁ • v₂) = 0 := by
      simp [map_sub, map_smul, mul_comm]
    have hzero : Φ v₂ • v₁ - Φ v₁ • v₂ = 0 := Φ.injective (by rw [hlin, map_zero])
    have hc := congrArg (coord i j₀) hzero
    simp only [map_sub, map_smul, map_zero, v₁, v₂, hcoord_tmul, bV.repr_self, bW.repr_self,
      Finsupp.single_eq_same, Finsupp.single_apply, hne', ↓reduceIte, mul_one,
      smul_eq_mul, mul_zero, zero_sub, neg_eq_zero] at hc
    exact hΦ₁ hc
  have hsubW : ∀ j : Module.Basis.ofVectorSpaceIndex k W, j = j₀ := by
    intro j
    by_contra hne
    have hne' : j₀ ≠ j := Ne.symm hne
    let v₁ : V ⊗[k] W := bV i₀ ⊗ₜ[k] bW j₀
    let v₂ : V ⊗[k] W := bV i₀ ⊗ₜ[k] bW j
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0
      have h1 : coord i₀ j₀ v₁ = 1 := by simp [v₁, hcoord_tmul]
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hΦ₁ : Φ v₁ ≠ 0 := fun h0 => hv₁_ne (Φ.injective (by rw [h0, map_zero]))
    have hlin : Φ (Φ v₂ • v₁ - Φ v₁ • v₂) = 0 := by
      simp [map_sub, map_smul, mul_comm]
    have hzero : Φ v₂ • v₁ - Φ v₁ • v₂ = 0 := Φ.injective (by rw [hlin, map_zero])
    have hc := congrArg (coord i₀ j) hzero
    simp only [map_sub, map_smul, map_zero, v₁, v₂, hcoord_tmul, bV.repr_self, bW.repr_self,
      Finsupp.single_eq_same, Finsupp.single_apply, hne', ↓reduceIte, mul_one, mul_zero,
      smul_eq_mul, zero_sub, neg_eq_zero] at hc
    exact hΦ₁ hc
  have hspanV : ∀ x : V, x = bV.repr x i₀ • bV i₀ := fun x =>
    bV.repr.injective (by
      ext i
      rw [hsubV i]
      simp)
  have hspanW : ∀ y : W, y = bW.repr y j₀ • bW j₀ := fun y =>
    bW.repr.injective (by
      ext j
      rw [hsubW j]
      simp)
  refine ⟨⟨bV i₀, bV.ne_zero i₀, fun x => ⟨bV.repr x i₀, hspanV x⟩⟩,
          ⟨bW j₀, bW.ne_zero j₀, fun y => ⟨bW.repr y j₀, hspanW y⟩⟩, ?_⟩
  intro x y hx hy h0
  have hcx : bV.repr x i₀ ≠ 0 := fun hc => hx (by rw [hspanV x, hc, zero_smul])
  have hcy : bW.repr y j₀ ≠ 0 := fun hc => hy (by rw [hspanW y, hc, zero_smul])
  have hc := congrArg (coord i₀ j₀) h0
  rw [hcoord_tmul, map_zero] at hc
  exact mul_ne_zero hcx hcy hc

end TensorOneDim

section OperadClassification

private lemma castArity_rfl {O : ℕ → Type*} {a : ℕ} (x : O a) :
    castArity (O := O) rfl x = x := rfl

private lemma castArity_trans {O : ℕ → Type*} {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : O a) :
    castArity h₂ (castArity h₁ x) = castArity (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private lemma castArity_ne_zero {k : Type*} [Field k] {O : ℕ → Type*}
    [∀ n, AddCommGroup (O n)] {a b : ℕ} (h : a = b) {x : O a} (hx : x ≠ 0) :
    castArity h x ≠ 0 := by
  subst h; exact hx

private lemma castArity_smul {k : Type*} [Field k] {O : ℕ → Type*}
    [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
    {a b : ℕ} (h : a = b) (c : k) (x : O a) :
    castArity h (c • x) = c • castArity h x := by
  subst h; rfl

private lemma castArity_circ_left {k : Type*} [Field k] {O : ℕ → Type*}
    [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
    (circ : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n))
    {m₁ m₂ n : ℕ} (hm : m₁ = m₂) (i : Fin (m₁ + 1)) (x : O (m₁ + 1)) (y : O n) :
    circ m₂ n ⟨i.1, by omega⟩ (castArity (congrArg (· + 1) hm) x) y =
      castArity (congrArg (· + n) hm) (circ m₁ n i x y) := by
  subst hm; rfl

private lemma swapBlock_two_two :
    swapBlock 2 2 = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by
  ext j
  fin_cases j <;> rfl

private lemma swap_one_three_conj :
    Equiv.swap (1 : Fin 4) 3 =
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * Equiv.swap 0 2 *
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)⁻¹ := by
  ext j
  fin_cases j <;> rfl

private lemma insertPerm_zero_swap (m : ℕ) :
    insertPerm m 2 0 (Equiv.swap (0 : Fin 2) 1) =
      Equiv.swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩ := by
  ext j
  rcases j with ⟨jv, hj⟩
  by_cases h0 : jv = 0
  · subst h0; simp [insertPerm]
  · by_cases h1 : jv = 1
    · subst h1; simp [insertPerm]
    · have hlt : ¬ (0 ≤ jv ∧ jv < 0 + 2) := by omega
      have hne0 : (⟨jv, hj⟩ : Fin (m + 2)) ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      have hne1 : (⟨jv, hj⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      simp only [insertPerm, Equiv.coe_fn_mk, Fin.val_zero, hlt, ↓reduceDIte]

private lemma hadamard_invertible_classification (k : Type) [Field k] (O : ℕ → Type)
    [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
    (actO : ∀ n, Equiv.Perm (Fin n) → O n ≃ₗ[k] O n)
    (uO : O 1)
    (circO : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n))
    (hop : IsSymmetricOperad O actO uO circO)
    (hinv : IsHadamardInvertible O actO uO circO) :
    (∀ n σ, actO n σ = LinearEquiv.refl k (O n)) ∧
    ∃ φ : ∀ n, O n ≃ₗ[k] k,
      φ 1 uO = 1 ∧
      (∀ n σ x, φ n (actO n σ x) = φ n x) ∧
      (∀ m n i x y, φ (m + n) (circO m n i x y) = φ (m + 1) x * φ n y) := by
  classical
  rcases hop with ⟨hact1, hact_mul, hunitL, hunitR, hassoc, hinner, houter⟩
  rcases hinv with ⟨P, _, _, actP, uP, circP, Φ, hΦ_u, _, hΦ_circ⟩
  have h1d : ∀ n, (∃ e : O n, e ≠ 0 ∧ ∀ x : O n, ∃ c : k, x = c • e) ∧
      (∃ e' : P n, e' ≠ 0 ∧ ∀ y : P n, ∃ c : k, y = c • e') ∧
      (∀ (x : O n) (y : P n), x ≠ 0 → y ≠ 0 → x ⊗ₜ[k] y ≠ 0) :=
    fun n => exists_basis_of_tensor_equiv_field (Φ n)
  let e : ∀ n, O n := fun n => (h1d n).1.choose
  have he_ne : ∀ n, e n ≠ 0 := fun n => (h1d n).1.choose_spec.1
  have he_span : ∀ n (x : O n), ∃ c : k, x = c • e n := fun n => (h1d n).1.choose_spec.2
  let e' : ∀ n, P n := fun n => (h1d n).2.1.choose
  have he'_ne : ∀ n, e' n ≠ 0 := fun n => (h1d n).2.1.choose_spec.1
  have hcirc_ne : ∀ m n i (x : O (m + 1)) (y : O n), x ≠ 0 → y ≠ 0 → circO m n i x y ≠ 0 := by
    intro m n i x y hx hy h0
    have ht1 : x ⊗ₜ[k] e' (m + 1) ≠ 0 := (h1d (m + 1)).2.2 x (e' (m + 1)) hx (he'_ne (m + 1))
    have ht2 : y ⊗ₜ[k] e' n ≠ 0 := (h1d n).2.2 y (e' n) hy (he'_ne n)
    have hφ1 : Φ (m + 1) (x ⊗ₜ[k] e' (m + 1)) ≠ 0 :=
      fun h => ht1 ((Φ (m + 1)).injective (by rw [h, map_zero]))
    have hφ2 : Φ n (y ⊗ₜ[k] e' n) ≠ 0 :=
      fun h => ht2 ((Φ n).injective (by rw [h, map_zero]))
    have hprod := hΦ_circ m n i x y (e' (m + 1)) (e' n)
    rw [h0, TensorProduct.zero_tmul, map_zero] at hprod
    exact mul_ne_zero hφ1 hφ2 hprod.symm
  have hu_ne : uO ≠ 0 := by
    intro h0
    rw [h0, TensorProduct.zero_tmul, map_zero] at hΦ_u
    exact zero_ne_one hΦ_u
  -- Extract the 1-dimensional character χ n : Perm (Fin n) → k
  let χ : ∀ n, Equiv.Perm (Fin n) → k := fun n σ => (he_span n (actO n σ (e n))).choose
  have hχ_e : ∀ n σ, actO n σ (e n) = χ n σ • e n :=
    fun n σ => (he_span n (actO n σ (e n))).choose_spec
  have hχ_act : ∀ n σ (x : O n), actO n σ x = χ n σ • x := by
    intro n σ x
    rcases he_span n x with ⟨c, rfl⟩
    rw [map_smul, hχ_e, smul_comm]
  have hχ_one : ∀ n, χ n 1 = 1 := by
    intro n
    have h1 : actO n 1 (e n) = e n := by rw [hact1]; rfl
    rw [hχ_e] at h1
    have h2 : (χ n 1 - 1) • e n = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (he_ne n))
  have hχ_mul : ∀ n σ τ, χ n (σ * τ) = χ n σ * χ n τ := by
    intro n σ τ
    have h1 : actO n (σ * τ) (e n) = actO n σ (actO n τ (e n)) := hact_mul n σ τ (e n)
    rw [hχ_e, hχ_e, map_smul, hχ_e, smul_smul] at h1
    have h2 : (χ n (σ * τ) - χ n σ * χ n τ) • e n = 0 := by rw [sub_smul, h1, mul_comm, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (he_ne n))
  have hχ_conj : ∀ n (σ g : Equiv.Perm (Fin n)), χ n (g * σ * g⁻¹) = χ n σ := by
    intro n σ g
    have hinvg : χ n g * χ n g⁻¹ = 1 := by rw [← hχ_mul, mul_inv_cancel, hχ_one]
    calc χ n (g * σ * g⁻¹) = χ n g * χ n σ * χ n g⁻¹ := by rw [hχ_mul, hχ_mul]
      _ = χ n σ * (χ n g * χ n g⁻¹) := by ring
      _ = χ n σ := by rw [hinvg, mul_one]
  -- Step 1: χ 4 (swapBlock 2 2) = 1 because swapBlock 2 2 = (0 2)(1 3) is a product of two conjugate swaps
  have hχ4_sb : χ 4 (swapBlock 2 2) = 1 := by
    rw [swapBlock_two_two, hχ_mul, swap_one_three_conj, hχ_conj, ← hχ_mul, Equiv.swap_mul_self,
      hχ_one]
  -- Step 2: χ 2 (swap 0 1) = 1 from binary outer equivariance on (2, 2)
  have hχ2_swap : χ 2 (Equiv.swap 0 1) = 1 := by
    have hbc_ne : binaryComp circO 2 2 (e 2) (e 2) (e 2) ≠ 0 := by
      unfold binaryComp
      exact hcirc_ne 2 2 ⟨2, by omega⟩ _ (e 2)
        (castArity_ne_zero (k := k) _ (hcirc_ne 1 2 0 (e 2) (e 2) (he_ne 2) (he_ne 2))) (he_ne 2)
    have hout := houter 2 2 (e 2) (e 2) (e 2)
    rw [castArity_rfl, hχ_act 2 (Equiv.swap 0 1) (e 2)] at hout
    have hbc_smul : binaryComp circO 2 2 (χ 2 (Equiv.swap 0 1) • e 2) (e 2) (e 2) =
        χ 2 (Equiv.swap 0 1) • binaryComp circO 2 2 (e 2) (e 2) (e 2) := by
      simp only [binaryComp, map_smul, LinearMap.smul_apply, castArity_smul]
    rw [hbc_smul, hχ_act 4 (swapBlock 2 2), hχ4_sb, one_smul] at hout
    have hsub : (χ 2 (Equiv.swap 0 1) - 1) • binaryComp circO 2 2 (e 2) (e 2) (e 2) = 0 := by
      rw [sub_smul, one_smul, hout, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hbc_ne)
  -- Step 3: χ n σ = 1 for ALL n and ALL σ : Perm (Fin n)
  have hχ_triv : ∀ n σ, χ n σ = 1 := by
    intro n σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact hχ_one n
    | swap_mul f a b hab ih =>
      rw [hχ_mul, ih, mul_one]
      have hn2 : 2 ≤ n := by
        have hlt : a.1 < b.1 ∨ b.1 < a.1 := lt_or_gt_of_ne (fun h => hab (Fin.ext h))
        omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hswap01 : χ (m + 2) (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) = 1 := by
        have hcomp_ne : circO m 2 0 (e (m + 1)) (e 2) ≠ 0 :=
          hcirc_ne m 2 0 (e (m + 1)) (e 2) (he_ne (m + 1)) (he_ne 2)
        have hin := hinner m 2 0 (Equiv.swap 0 1) (e (m + 1)) (e 2)
        rw [insertPerm_zero_swap, hχ_act (m + 2), hχ_act 2, hχ2_swap, one_smul] at hin
        have hsub : (χ (m + 2) (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) - 1) •
            circO m 2 0 (e (m + 1)) (e 2) = 0 := by
          rw [sub_smul, one_smul, hin, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hcomp_ne)
      have hconj : IsConj (Equiv.swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨1, by omega⟩) (Equiv.swap a b) :=
        Equiv.Perm.isConj_swap (by simp) hab
      rcases isConj_iff.mp hconj with ⟨g, hg⟩
      rw [← hg, hχ_conj, hswap01]
  have hact_triv : ∀ n σ, actO n σ = LinearEquiv.refl k (O n) := by
    intro n σ
    ext x
    simp [hχ_act, hχ_triv]
  -- Step 4: Construct canonical basis b : ∀ n, O n with b 1 = uO and circO m n i (b (m+1)) (b n) = b (m+n)
  have hb0_ex : ∃ b₀ : O 0, circO 1 0 0 (e 2) b₀ = uO := by
    have hc_ne : circO 1 0 0 (e 2) (e 0) ≠ 0 := hcirc_ne 1 0 0 (e 2) (e 0) (he_ne 2) (he_ne 0)
    rcases he_span 1 (circO 1 0 0 (e 2) (e 0)) with ⟨c₁, hc₁⟩
    rcases he_span 1 uO with ⟨c₂, hc₂⟩
    have hc₁_ne : c₁ ≠ 0 := fun h => hc_ne (by rw [hc₁, h, zero_smul])
    refine ⟨(c₂ * c₁⁻¹) • e 0, ?_⟩
    rw [map_smul, hc₁, hc₂, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one]
  let b₀ : O 0 := hb0_ex.choose
  have hb₀_spec : circO 1 0 0 (e 2) b₀ = uO := hb0_ex.choose_spec
  let b : ∀ n : ℕ, O n := fun n =>
    Nat.rec (motive := O) b₀
      (fun m prev =>
        match m with
        | 0 => uO
        | m + 1 => castArity (Nat.add_comm 1 (m + 1)) (circO 1 (m + 1) 0 (e 2) prev))
      n
  have hb_ne : ∀ n, b n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro h0
      change b₀ = 0 at h0
      rw [h0, map_zero] at hb₀_spec
      exact hu_ne hb₀_spec.symm
    | succ n ih =>
      cases n with
      | zero => exact hu_ne
      | succ n =>
        exact castArity_ne_zero (k := k) _ (hcirc_ne 1 (n + 1) 0 (e 2) (b (n + 1)) (he_ne 2) ih)
  have hb2_eq : b 2 = e 2 := by
    change castArity (Nat.add_comm 1 1) (circO 1 1 0 (e 2) uO) = e 2
    rw [hunitR 1 0 (e 2), castArity_rfl]
  have hb_step0 : ∀ n, castArity (Nat.add_comm 1 n) (circO 1 n 0 (e 2) (b n)) = b (n + 1) := by
    intro n
    cases n with
    | zero =>
      change castArity (Nat.add_comm 1 0) (circO 1 0 0 (e 2) b₀) = uO
      rw [hb₀_spec, castArity_rfl]
    | succ n =>
      cases n with
      | zero =>
        change castArity (Nat.add_comm 1 1) (circO 1 1 0 (e 2) uO) = b 2
        rw [hunitR 1 0 (e 2), castArity_rfl, hb2_eq]
      | succ n => rfl
  have hb_step1 : ∀ n, castArity (Nat.add_comm 1 n) (circO 1 n 1 (e 2) (b n)) = b (n + 1) := by
    intro n
    have hout := houter 1 n (e 2) uO (b n)
    rw [hact_triv, hact_triv] at hout
    simp only [LinearEquiv.refl_apply, binaryComp] at hout
    have hL : circO 1 n ⟨1, by omega⟩ (castArity (Nat.add_comm 1 1) (circO 1 1 0 (e 2) uO)) (b n) =
        circO 1 n 1 (e 2) (b n) := by
      rw [hunitR 1 0 (e 2), castArity_rfl]
      rfl
    have hR : circO n 1 ⟨n, Nat.lt_succ_self n⟩
        (castArity (Nat.add_comm 1 n) (circO 1 n 0 (e 2) (b n))) uO = b (n + 1) := by
      rw [hunitR, hb_step0 n]
    rw [hL, hR] at hout
    rw [hout, castArity_trans, castArity_rfl]
  have hb_circ : ∀ m n (i : Fin (m + 1)), circO m n i (b (m + 1)) (b n) = b (m + n) := by
    intro m
    induction m with
    | zero =>
      intro n i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      change circO 0 n 0 uO (b n) = b (0 + n)
      rw [hunitL n (b n)]
      generalize_proofs hp
      revert hp
      generalize 0 + n = s
      intro h; subst h; rfl
    | succ m ih =>
      intro n i
      by_cases hi : i.1 < m + 1
      · -- Slot i falls inside b (m + 1) in b (m + 2) = castArity _ (circO 1 (m + 1) 0 (e 2) (b (m + 1)))
        have hbm : b (m + 1 + 1) =
            castArity (congrArg (· + 1) (Nat.add_comm 1 m)) (circO 1 (m + 1) 0 (e 2) (b (m + 1))) :=
          (hb_step0 (m + 1)).symm
        have ha := hassoc 1 m n 0 ⟨i.1, hi⟩ (e 2) (b (m + 1)) (b n)
        simp only [Fin.val_zero, zero_add] at ha
        rw [ih n ⟨i.1, hi⟩] at ha
        rw [hbm]
        have hcl := castArity_circ_left circO (Nat.add_comm 1 m) ⟨i.1, by omega⟩
          (circO 1 (m + 1) 0 (e 2) (b (m + 1))) (b n)
        have hfi : (⟨(⟨i.1, by omega⟩ : Fin (1 + m + 1)).1, by omega⟩ : Fin (m + 1 + 1)) = i :=
          Fin.ext rfl
        rw [hfi] at hcl
        rw [hcl, ha, castArity_trans]
        have hs0 := hb_step0 (m + n)
        have heq_idx2 : m + n + 1 = m + 1 + n := by omega
        rw [← castArity_trans (Nat.add_comm 1 (m + n)) heq_idx2, hs0]
        revert heq_idx2
        generalize m + n + 1 = s
        intro h; subst h; rfl
      · -- Slot i is the last slot (i.1 = m + 1), use b (m + 2) = castArity _ (circO 1 (m + 1) 1 (e 2) (b (m + 1)))
        have hi_eq : i.1 = m + 1 := by omega
        have hbm : b (m + 1 + 1) =
            castArity (congrArg (· + 1) (Nat.add_comm 1 m)) (circO 1 (m + 1) 1 (e 2) (b (m + 1))) :=
          (hb_step1 (m + 1)).symm
        have ha := hassoc 1 m n 1 ⟨m, Nat.lt_succ_self m⟩ (e 2) (b (m + 1)) (b n)
        simp only [Fin.val_one] at ha
        rw [ih n ⟨m, Nat.lt_succ_self m⟩] at ha
        rw [hbm]
        have hcl := castArity_circ_left circO (Nat.add_comm 1 m) ⟨1 + m, by omega⟩
          (circO 1 (m + 1) 1 (e 2) (b (m + 1))) (b n)
        have hfi : (⟨(⟨1 + m, by omega⟩ : Fin (1 + m + 1)).1, by omega⟩ : Fin (m + 1 + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hfi] at hcl
        rw [hcl, ha, castArity_trans]
        have hs1 := hb_step1 (m + n)
        have heq_idx2 : m + n + 1 = m + 1 + n := by omega
        rw [← castArity_trans (Nat.add_comm 1 (m + n)) heq_idx2, hs1]
        revert heq_idx2
        generalize m + n + 1 = s
        intro h; subst h; rfl
  -- Step 5: Build the linear equivalences φ n : O n ≃ₗ[k] k from the canonical basis b n
  have hb_span : ∀ n (x : O n), ∃ c : k, x = c • b n := by
    intro n x
    rcases he_span n x with ⟨cx, hcx⟩
    rcases he_span n (b n) with ⟨cb, hcb⟩
    have hcb_ne : cb ≠ 0 := fun h => hb_ne n (by rw [hcb, h, zero_smul])
    refine ⟨cx * cb⁻¹, ?_⟩
    rw [hcx, hcb, smul_smul, mul_assoc, inv_mul_cancel₀ hcb_ne, mul_one]
  let coordB : ∀ n, O n → k := fun n x => (hb_span n x).choose
  have hcoordB : ∀ n (x : O n), x = coordB n x • b n := fun n x => (hb_span n x).choose_spec
  have hcoordB_unique : ∀ n (c : k) (x : O n), x = c • b n → coordB n x = c := by
    intro n c x hx
    have h1 : (coordB n x - c) • b n = 0 := by
      rw [sub_smul, ← hcoordB n x, ← hx, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right (hb_ne n))
  let φ : ∀ n, O n ≃ₗ[k] k := fun n =>
    { toFun := coordB n
      map_add' := fun x y => by
        apply hcoordB_unique
        rw [add_smul, ← hcoordB n x, ← hcoordB n y]
      map_smul' := fun c x => by
        apply hcoordB_unique
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul, ← hcoordB n x]
      invFun := fun c => c • b n
      left_inv := fun x => (hcoordB n x).symm
      right_inv := fun c => hcoordB_unique n c (c • b n) rfl }
  refine ⟨hact_triv, φ, ?_, ?_, ?_⟩
  · exact hcoordB_unique 1 1 uO (by change uO = (1 : k) • uO; rw [one_smul])
  · intro n σ x
    rw [hact_triv, LinearEquiv.refl_apply]
  · intro m n i x y
    apply hcoordB_unique
    conv_lhs => rw [hcoordB (m + 1) x, hcoordB n y]
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm, hb_circ m n i]
    rfl

end OperadClassification

section GradedSuspensionAndEckmannHilton

private lemma graded_susp_group (k : Type) [Field k] (d₁ d₂ : ℤ) (n : ℕ)
    (σ τ : Equiv.Perm (Fin n)) :
    suspDeg d₁ n + suspDeg d₂ n = suspDeg (d₁ + d₂) n ∧
    suspDeg d₁ n + suspDeg (-d₁) n = 0 ∧
    suspSign (k := k) d₁ n 1 = 1 ∧
    suspSign (k := k) d₁ n (σ * τ) = suspSign (k := k) d₁ n σ * suspSign (k := k) d₁ n τ ∧
    suspSign (k := k) d₁ n σ * suspSign (k := k) d₂ n σ = suspSign (k := k) (d₁ + d₂) n σ ∧
    suspSign (k := k) d₁ n σ * suspSign (k := k) (-d₁) n σ = 1 := by
  have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign σ : ℤ) : k) = 1 := by
    have h : ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [← Int.cast_mul, h, Int.cast_one]
  refine ⟨by simp [suspDeg, mul_add], by simp [suspDeg], ?_, ?_, ?_, ?_⟩
  · unfold suspSign
    split_ifs <;> simp
  · unfold suspSign
    split_ifs <;> simp [Equiv.Perm.sign.map_mul]
  · unfold suspSign
    by_cases h1 : Even d₁ <;> by_cases h2 : Even d₂
    · have h12 : Even (d₁ + d₂) := h1.add h2
      simp [h1, h2, h12]
    · have h12 : ¬ Even (d₁ + d₂) := fun h => h2 (by
        have := h.sub h1
        simpa using this)
      simp [h1, h2, h12]
    · have h12 : ¬ Even (d₁ + d₂) := fun h => h1 (by
        have := h.sub h2
        simpa using this)
      simp [h1, h2, h12]
    · have h12 : Even (d₁ + d₂) := by
        rw [Int.not_even_iff_odd] at h1 h2
        exact h1.add_odd h2
      simp [h1, h2, h12, hsign_sq]
  · unfold suspSign
    by_cases h1 : Even d₁
    · have hneg : Even (-d₁) := h1.neg
      simp [h1, hneg]
    · have hneg : ¬ Even (-d₁) := fun h => h1 (by simpa using h.neg)
      simp [h1, hneg, hsign_sq]

private lemma eckmann_hilton (X : Type) (μ₁ μ₂ : X → X → X) (e₁ e₂ : X)
    (h1 : ∀ x, μ₁ e₁ x = x ∧ μ₁ x e₁ = x)
    (h2 : ∀ x, μ₂ e₂ x = x ∧ μ₂ x e₂ = x)
    (hint : ∀ a b c d, μ₁ (μ₂ a b) (μ₂ c d) = μ₂ (μ₁ a c) (μ₁ b d)) :
    e₁ = e₂ ∧ μ₁ = μ₂ ∧
    (∀ a b, μ₁ a b = μ₁ b a) ∧
    (∀ a b c, μ₁ (μ₁ a b) c = μ₁ a (μ₁ b c)) := by
  have he : e₁ = e₂ := by
    calc e₁ = μ₁ e₁ e₁ := (h1 e₁).1.symm
      _ = μ₁ (μ₂ e₁ e₂) (μ₂ e₂ e₁) := by rw [(h2 e₁).2, (h2 e₁).1]
      _ = μ₂ (μ₁ e₁ e₂) (μ₁ e₂ e₁) := hint e₁ e₂ e₂ e₁
      _ = μ₂ e₂ e₂ := by rw [(h1 e₂).1, (h1 e₂).2]
      _ = e₂ := (h2 e₂).1
  have hμ : μ₁ = μ₂ := by
    funext a b
    calc μ₁ a b = μ₁ (μ₂ a e₂) (μ₂ e₂ b) := by rw [(h2 a).2, (h2 b).1]
      _ = μ₂ (μ₁ a e₂) (μ₁ e₂ b) := hint a e₂ e₂ b
      _ = μ₂ (μ₁ a e₁) (μ₁ e₁ b) := by rw [← he]
      _ = μ₂ a b := by rw [(h1 a).2, (h1 b).1]
  have hcomm : ∀ a b, μ₁ a b = μ₁ b a := by
    intro a b
    calc μ₁ a b = μ₁ (μ₂ e₂ a) (μ₂ b e₂) := by rw [(h2 a).1, (h2 b).2]
      _ = μ₂ (μ₁ e₂ b) (μ₁ a e₂) := hint e₂ a b e₂
      _ = μ₂ (μ₁ e₁ b) (μ₁ a e₁) := by rw [← he]
      _ = μ₂ b a := by rw [(h1 b).1, (h1 a).2]
      _ = μ₁ b a := by rw [← hμ]
  have hassoc : ∀ a b c, μ₁ (μ₁ a b) c = μ₁ a (μ₁ b c) := by
    intro a b c
    calc μ₁ (μ₁ a b) c = μ₁ (μ₂ a b) (μ₂ e₂ c) := by rw [(h2 c).1, ← hμ]
      _ = μ₂ (μ₁ a e₂) (μ₁ b c) := hint a b e₂ c
      _ = μ₁ (μ₁ a e₁) (μ₁ b c) := by rw [← hμ, ← he]
      _ = μ₁ a (μ₁ b c) := by rw [(h1 a).2]
  exact ⟨he, hμ, hcomm, hassoc⟩

end GradedSuspensionAndEckmannHilton

end OMA.P_mo_397612

open OMA.P_mo_397612 OMA.S_mo_397612 in
theorem OMA.solution : type_of% @OMA.S_mo_397612.main :=
  ⟨hadamard_invertible_classification, graded_susp_group, eckmann_hilton⟩
