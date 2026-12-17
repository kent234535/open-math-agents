import OMAStatements.S_mo_408548
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Proof of Higher-Dimensional Clifford-Algebraic Hopf Integral Formula (mo-408548)

We prove `OMA.S_mo_408548.main` in four stages:
1. Clifford algebra relations in `Cl_{0, n+1}(ℝ)` and explicit two-sided invertibility
   of the pseudoscalar `ω_n = e_0 e_1 ⋯ e_n`.
2. Expansion of the alternating Clifford product in terms of `Matrix.det` and splitting
   off the orthogonal normal factor `f(p)` via `Fin.cycleRange` to obtain the pointwise
   identity `-(1 / n!) • (ω_n⁻¹ * cliffordHopfForm n f p) = algebraMap (sphereVolPullback n f p)`.
3. Exact computation of the stereographic Jacobian determinant
   `sphereVolPullback n (stereoParam n) u = (2 / (1 + ∑ u_i²)) ^ n` via its Gram matrix
   and connectedness of `ℝⁿ`, followed by Schwinger-Gaussian integration (Tonelli +
   `integral_gaussian` + `Real.Gamma_mul_Gamma_add_half`) to show `∫ (2 / (1 + ∑ u_i²)) ^ n = Vol(Sⁿ)`.
4. Exact `n = 1` winding-number evaluation `(1 / 2π) ∫_0^1 (f_k* vol_{S¹}) = k`.
-/

namespace OMA.S_mo_408548

open MeasureTheory

/-! ### Section 1: Clifford Algebra Relations & Pseudoscalar Invertibility -/

private noncomputable def eGen (n : ℕ) (i : Fin (n + 1)) : CliffordAlgebra (negNormSq n) :=
  CliffordAlgebra.ι (negNormSq n) (Pi.single i 1)

private lemma negNormSq_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    negNormSq n x = - ∑ i : Fin (n + 1), (x i) ^ 2 := by
  unfold negNormSq
  rw [QuadraticMap.weightedSumSquares_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [neg_smul, one_smul, sq]

private lemma isOrtho_iff (n : ℕ) (x y : Fin (n + 1) → ℝ) :
    (negNormSq n).IsOrtho x y ↔ ∑ i : Fin (n + 1), x i * y i = 0 := by
  rw [QuadraticMap.isOrtho_def, negNormSq_apply, negNormSq_apply, negNormSq_apply]
  have hexp : ∑ i : Fin (n + 1), ((x + y) i) ^ 2 =
      ∑ i : Fin (n + 1), (x i) ^ 2 + ∑ i : Fin (n + 1), (y i) ^ 2 +
      2 * ∑ i : Fin (n + 1), x i * y i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [hexp]
  constructor <;> intro h <;> linarith

private lemma ι_mul_ι_neg (n : ℕ) {x y : Fin (n + 1) → ℝ} (h : ∑ i : Fin (n + 1), x i * y i = 0) :
    CliffordAlgebra.ι (negNormSq n) x * CliffordAlgebra.ι (negNormSq n) y =
      - (CliffordAlgebra.ι (negNormSq n) y * CliffordAlgebra.ι (negNormSq n) x) := by
  have hadd := CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho ((isOrtho_iff n x y).mpr h)
  exact eq_neg_of_add_eq_zero_left hadd

private lemma ι_sq_neg_one (n : ℕ) {x : Fin (n + 1) → ℝ} (hx : ∑ i : Fin (n + 1), (x i) ^ 2 = 1) :
    CliffordAlgebra.ι (negNormSq n) x * CliffordAlgebra.ι (negNormSq n) x = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, negNormSq_apply, hx, map_neg, map_one]

private lemma eGen_sq (n : ℕ) (i : Fin (n + 1)) : eGen n i * eGen n i = -1 := by
  apply ι_sq_neg_one
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma eGen_anticomm (n : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    eGen n i * eGen n j = - (eGen n j * eGen n i) := by
  apply ι_mul_ι_neg
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k = i
  · subst hki
    simp [Pi.single_eq_of_ne hij]
  · simp [Pi.single_eq_of_ne hki]

private lemma foldl_mul_eq_mul_prod {α : Type*} {R : Type*} [Monoid R]
    (f : α → R) (l : List α) (x : R) :
    l.foldl (fun acc a => acc * f a) x = x * (l.map f).prod := by
  induction l generalizing x with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]

private lemma cliffordPseudoscalar_eq_prod (n : ℕ) :
    cliffordPseudoscalar n = ((List.finRange (n + 1)).map (eGen n)).prod := by
  unfold cliffordPseudoscalar eGen
  rw [foldl_mul_eq_mul_prod, one_mul]

private noncomputable def pseudoscalarInv (n : ℕ) : CliffordAlgebra (negNormSq n) :=
  ((List.finRange (n + 1)).map (fun i => - eGen n i)).reverse.prod

private lemma list_inv_mul_prod (n : ℕ) (l : List (Fin (n + 1))) :
    (l.map (fun i => - eGen n i)).reverse.prod * (l.map (eGen n)).prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one]
    calc (t.map (fun i => - eGen n i)).reverse.prod * (- eGen n a) *
          (eGen n a * (t.map (eGen n)).prod)
        = (t.map (fun i => - eGen n i)).reverse.prod * ((- eGen n a) * eGen n a) *
            (t.map (eGen n)).prod := by simp only [mul_assoc]
      _ = (t.map (fun i => - eGen n i)).reverse.prod * (t.map (eGen n)).prod := by
          rw [neg_mul, eGen_sq, neg_neg, mul_one]
      _ = 1 := ih

private lemma list_prod_mul_inv (n : ℕ) (l : List (Fin (n + 1))) :
    (l.map (eGen n)).prod * (l.map (fun i => - eGen n i)).reverse.prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one]
    calc eGen n a * (t.map (eGen n)).prod *
          ((t.map (fun i => - eGen n i)).reverse.prod * (- eGen n a))
        = eGen n a * ((t.map (eGen n)).prod * (t.map (fun i => - eGen n i)).reverse.prod) *
            (- eGen n a) := by simp only [mul_assoc]
      _ = eGen n a * (- eGen n a) := by rw [ih, mul_one]
      _ = 1 := by rw [mul_neg, eGen_sq, neg_neg]

private lemma pseudoscalarInv_mul (n : ℕ) :
    pseudoscalarInv n * cliffordPseudoscalar n = 1 := by
  rw [pseudoscalarInv, cliffordPseudoscalar_eq_prod]
  exact list_inv_mul_prod n (List.finRange (n + 1))

private lemma mul_pseudoscalarInv (n : ℕ) :
    cliffordPseudoscalar n * pseudoscalarInv n = 1 := by
  rw [pseudoscalarInv, cliffordPseudoscalar_eq_prod]
  exact list_prod_mul_inv n (List.finRange (n + 1))

/-! ### Section 2: Alternating Clifford Product & Pointwise Hopf Identity -/

private lemma anticomm_prod_right {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] (x : R) (l : List R)
    (h : ∀ y ∈ l, x * y = - (y * x)) :
    x * l.prod = ((-1 : ℝ) ^ l.length) • (l.prod * x) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : x * a = - (a * x) := h a (by simp)
    have ht : ∀ y ∈ t, x * y = - (y * x) := fun y hy => h y (by simp [hy])
    simp only [List.prod_cons, List.length_cons, pow_succ]
    calc x * (a * t.prod) = (x * a) * t.prod := by rw [mul_assoc]
      _ = (- (a * x)) * t.prod := by rw [ha]
      _ = - (a * (x * t.prod)) := by rw [neg_mul, mul_assoc]
      _ = - (a * (((-1 : ℝ) ^ t.length) • (t.prod * x))) := by rw [ih ht]
      _ = ((-1 : ℝ) ^ t.length * -1) • (a * t.prod * x) := by
          rw [mul_smul_comm, mul_assoc]
          have : (-1 : ℝ) ^ t.length * -1 = - ((-1 : ℝ) ^ t.length) := by ring
          rw [this, neg_smul]

private lemma anticomm_prod_left {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] (x : R) (l : List R)
    (h : ∀ y ∈ l, y * x = - (x * y)) :
    l.prod * x = ((-1 : ℝ) ^ l.length) • (x * l.prod) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a * x = - (x * a) := h a (by simp)
    have ht : ∀ y ∈ t, y * x = - (x * y) := fun y hy => h y (by simp [hy])
    simp only [List.prod_cons, List.length_cons, pow_succ]
    calc a * t.prod * x = a * (t.prod * x) := by rw [mul_assoc]
      _ = a * (((-1 : ℝ) ^ t.length) • (x * t.prod)) := by rw [ih ht]
      _ = ((-1 : ℝ) ^ t.length) • ((a * x) * t.prod) := by rw [mul_smul_comm, mul_assoc]
      _ = ((-1 : ℝ) ^ t.length) • ((- (x * a)) * t.prod) := by rw [ha]
      _ = ((-1 : ℝ) ^ t.length * -1) • (x * (a * t.prod)) := by
          rw [neg_mul, smul_neg, mul_assoc]
          have : (-1 : ℝ) ^ t.length * -1 = - ((-1 : ℝ) ^ t.length) := by ring
          rw [this, neg_smul]

private lemma eGen_prod_swap_list (n : ℕ) (l₁ l₂ l₃ : List (Fin (n + 1)))
    (a b : Fin (n + 1)) (hab : a ≠ b)
    (h₁ : ∀ x ∈ l₂, x ≠ a) (h₂ : ∀ x ∈ l₂, x ≠ b) :
    ((l₁ ++ a :: l₂ ++ b :: l₃).map (eGen n)).prod =
      - ((l₁ ++ b :: l₂ ++ a :: l₃).map (eGen n)).prod := by
  have ha : ∀ y ∈ l₂.map (eGen n), eGen n a * y = - (y * eGen n a) := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact eGen_anticomm n (Ne.symm (h₁ x hx))
  have hb : ∀ y ∈ l₂.map (eGen n), y * eGen n b = - (eGen n b * y) := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact eGen_anticomm n (h₂ x hx)
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have hmid :
      eGen n a * (l₂.map (eGen n)).prod * eGen n b =
        - (eGen n b * (l₂.map (eGen n)).prod * eGen n a) := by
    calc eGen n a * (l₂.map (eGen n)).prod * eGen n b
        = eGen n a * ((l₂.map (eGen n)).prod * eGen n b) := by rw [mul_assoc]
      _ = eGen n a * (((-1 : ℝ) ^ (l₂.map (eGen n)).length) •
            (eGen n b * (l₂.map (eGen n)).prod)) := by rw [anticomm_prod_left _ _ hb]
      _ = ((-1 : ℝ) ^ l₂.length) • ((eGen n a * eGen n b) * (l₂.map (eGen n)).prod) := by
          rw [mul_smul_comm, List.length_map, mul_assoc]
      _ = ((-1 : ℝ) ^ l₂.length) • ((- (eGen n b * eGen n a)) * (l₂.map (eGen n)).prod) := by
          rw [eGen_anticomm n hab]
      _ = - (((-1 : ℝ) ^ l₂.length) • (eGen n b * (eGen n a * (l₂.map (eGen n)).prod))) := by
          rw [neg_mul, smul_neg, mul_assoc]
      _ = - (((-1 : ℝ) ^ l₂.length) • (eGen n b *
            (((-1 : ℝ) ^ l₂.length) • ((l₂.map (eGen n)).prod * eGen n a)))) := by
          rw [anticomm_prod_right _ _ ha, List.length_map]
      _ = - ((((-1 : ℝ) ^ l₂.length) * ((-1 : ℝ) ^ l₂.length)) •
            (eGen n b * (l₂.map (eGen n)).prod * eGen n a)) := by
          rw [mul_smul_comm, smul_smul, mul_assoc]
      _ = - (eGen n b * (l₂.map (eGen n)).prod * eGen n a) := by
          have hsq : (-1 : ℝ) ^ l₂.length * (-1 : ℝ) ^ l₂.length = 1 := by
            rw [← mul_pow]; norm_num
          rw [hsq, one_smul]
  calc (l₁.map (eGen n)).prod * (eGen n a * (l₂.map (eGen n)).prod) *
          (eGen n b * (l₃.map (eGen n)).prod)
      = (l₁.map (eGen n)).prod * (eGen n a * (l₂.map (eGen n)).prod * eGen n b) *
          (l₃.map (eGen n)).prod := by simp only [mul_assoc]
    _ = (l₁.map (eGen n)).prod * (- (eGen n b * (l₂.map (eGen n)).prod * eGen n a)) *
          (l₃.map (eGen n)).prod := by rw [hmid]
    _ = - ((l₁.map (eGen n)).prod * (eGen n b * (l₂.map (eGen n)).prod) *
          (eGen n a * (l₃.map (eGen n)).prod)) := by
        simp only [mul_neg, neg_mul, mul_assoc]

private lemma list_split_two_distinct {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    {a b : α} (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) :
    (∃ l₁ l₂ l₃, l = l₁ ++ a :: l₂ ++ b :: l₃ ∧ (∀ x ∈ l₁, x ≠ a ∧ x ≠ b) ∧
      (∀ x ∈ l₂, x ≠ a ∧ x ≠ b) ∧ (∀ x ∈ l₃, x ≠ a ∧ x ≠ b)) ∨
    (∃ l₁ l₂ l₃, l = l₁ ++ b :: l₂ ++ a :: l₃ ∧ (∀ x ∈ l₁, x ≠ a ∧ x ≠ b) ∧
      (∀ x ∈ l₂, x ≠ a ∧ x ≠ b) ∧ (∀ x ∈ l₃, x ≠ a ∧ x ≠ b)) := by
  rcases List.append_of_mem ha with ⟨u, v, rfl⟩
  rw [List.nodup_append] at hnd
  rcases hnd with ⟨hnd_u, hnd_av, hdisj_uv⟩
  rw [List.nodup_cons] at hnd_av
  rcases hnd_av with ⟨ha_notin_v, hnd_v⟩
  have ha_notin_u : a ∉ u := fun h => hdisj_uv a h a (by simp) rfl
  have hb_cases : b ∈ u ∨ b ∈ v := by
    rcases List.mem_append.mp hb with hbu | hbv
    · exact Or.inl hbu
    · rcases List.mem_cons.mp hbv with rfl | hbv'
      · exact absurd rfl hab
      · exact Or.inr hbv'
  rcases hb_cases with hbu | hbv
  · right
    rcases List.append_of_mem hbu with ⟨u₁, u₂, rfl⟩
    rw [List.nodup_append] at hnd_u
    rcases hnd_u with ⟨_, hnd_bu2, hdisj_u⟩
    rw [List.nodup_cons] at hnd_bu2
    rcases hnd_bu2 with ⟨hb_notin_u2, _⟩
    have hb_notin_u1 : b ∉ u₁ := fun h => hdisj_u b h b (by simp) rfl
    have hb_notin_v : b ∉ v := fun h => hdisj_uv b (by simp) b (by simp [h]) rfl
    refine ⟨u₁, u₂, v, by simp [List.append_assoc], ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨fun h => ha_notin_u (by simp [h ▸ hx]), fun h => hb_notin_u1 (h ▸ hx)⟩
    · intro x hx
      exact ⟨fun h => ha_notin_u (by simp [h ▸ hx]), fun h => hb_notin_u2 (h ▸ hx)⟩
    · intro x hx
      exact ⟨fun h => ha_notin_v (h ▸ hx), fun h => hb_notin_v (h ▸ hx)⟩
  · left
    rcases List.append_of_mem hbv with ⟨v₁, v₂, rfl⟩
    rw [List.nodup_append] at hnd_v
    rcases hnd_v with ⟨_, hnd_bv2, hdisj_v⟩
    rw [List.nodup_cons] at hnd_bv2
    rcases hnd_bv2 with ⟨hb_notin_v2, _⟩
    have hb_notin_v1 : b ∉ v₁ := fun h => hdisj_v b h b (by simp) rfl
    have hb_notin_u : b ∉ u := fun h => hdisj_uv b h b (by simp) rfl
    refine ⟨u, v₁, v₂, by simp [List.append_assoc], ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨fun h => ha_notin_u (h ▸ hx), fun h => hb_notin_u (h ▸ hx)⟩
    · intro x hx
      exact ⟨fun h => ha_notin_v (by simp [h ▸ hx]), fun h => hb_notin_v1 (h ▸ hx)⟩
    · intro x hx
      exact ⟨fun h => ha_notin_v (by simp [h ▸ hx]), fun h => hb_notin_v2 (h ▸ hx)⟩

private lemma eGen_prod_swap_perm (n : ℕ) (a b : Fin (n + 1)) (hab : a ≠ b)
    (τ : Equiv.Perm (Fin (n + 1))) :
    ((List.finRange (n + 1)).map (fun j => eGen n ((Equiv.swap a b * τ) j))).prod =
      - ((List.finRange (n + 1)).map (fun j => eGen n (τ j))).prod := by
  set L := (List.finRange (n + 1)).map τ
  have hnd : L.Nodup := (List.nodup_finRange (n + 1)).map τ.injective
  have ha : a ∈ L := List.mem_map.mpr ⟨τ.symm a, List.mem_finRange _, by simp⟩
  have hb : b ∈ L := List.mem_map.mpr ⟨τ.symm b, List.mem_finRange _, by simp⟩
  have hL_lhs : (List.finRange (n + 1)).map (fun j => eGen n ((Equiv.swap a b * τ) j)) =
      (L.map (Equiv.swap a b)).map (eGen n) := by
    simp [L, List.map_map, Function.comp_def]
  have hL_rhs : (List.finRange (n + 1)).map (fun j => eGen n (τ j)) = L.map (eGen n) := by
    simp [L, List.map_map, Function.comp_def]
  rw [hL_lhs, hL_rhs]
  have hmap_id : ∀ (l : List (Fin (n + 1))), (∀ x ∈ l, x ≠ a ∧ x ≠ b) →
      l.map (Equiv.swap a b) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp [Equiv.swap_apply_of_ne_of_ne (hl x (by simp)).1 (hl x (by simp)).2,
        ih fun y hy => hl y (by simp [hy])]
  rcases list_split_two_distinct L hnd hab ha hb with
    ⟨l₁, l₂, l₃, hL, h1, h2, h3⟩ | ⟨l₁, l₂, l₃, hL, h1, h2, h3⟩
  · rw [hL]
    simp only [List.map_append, List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hmap_id l₁ h1, hmap_id l₂ h2, hmap_id l₃ h3]
    simpa only [List.map_append, List.map_cons] using
      eGen_prod_swap_list n l₁ l₂ l₃ b a hab.symm (fun x hx => (h2 x hx).2)
        (fun x hx => (h2 x hx).1)
  · rw [hL]
    simp only [List.map_append, List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hmap_id l₁ h1, hmap_id l₂ h2, hmap_id l₃ h3]
    simpa only [List.map_append, List.map_cons] using
      eGen_prod_swap_list n l₁ l₂ l₃ a b hab (fun x hx => (h2 x hx).1)
        (fun x hx => (h2 x hx).2)

private lemma eGen_prod_perm (n : ℕ) (τ : Equiv.Perm (Fin (n + 1))) :
    ((List.finRange (n + 1)).map (fun j => eGen n (τ j))).prod =
      (Equiv.Perm.sign τ : ℝ) • cliffordPseudoscalar n := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    simp [cliffordPseudoscalar_eq_prod]
  | swap_mul f a b hab ih =>
    rw [eGen_prod_swap_perm n a b hab f, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    simp only [Units.val_neg, Int.cast_neg, neg_one_mul, neg_smul]

private lemma list_prod_ι_expand (n : ℕ) (l : List (Fin (n + 1)))
    (v : Fin (n + 1) → (Fin (n + 1) → ℝ)) :
    (l.map (fun j => CliffordAlgebra.ι (negNormSq n) (v j))).prod =
      ∑ c : Fin l.length → Fin (n + 1),
        (∏ k : Fin l.length, v (l.get k) (c k)) •
          ((List.finRange l.length).map (fun k => eGen n (c k))).prod := by
  induction l with
  | nil =>
    simp
  | cons a t ih =>
    have hva : CliffordAlgebra.ι (negNormSq n) (v a) =
        ∑ i : Fin (n + 1), v a i • eGen n i := by
      have hv : v a = ∑ i : Fin (n + 1), v a i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, eGen]
    simp only [List.map_cons, List.prod_cons, ih, hva, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin (n + 1))) _ _ fun p => ?_
    rcases p with ⟨i, c⟩
    simp only [List.length_cons, Fin.consEquiv_apply, Fin.prod_univ_succ, List.get_eq_getElem,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, Fin.cons_zero,
      Fin.cons_succ, List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
      List.prod_cons, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]

private noncomputable def cliffordAlt (n : ℕ) (w : Fin (n + 1) → (Fin (n + 1) → ℝ)) :
    CliffordAlgebra (negNormSq n) :=
  ∑ τ : Equiv.Perm (Fin (n + 1)),
    (Equiv.Perm.sign τ : ℝ) •
      ((List.finRange (n + 1)).map (fun j => CliffordAlgebra.ι (negNormSq n) (w (τ j)))).prod

private lemma sum_sign_prod_of_not_inj {n : ℕ} (w : Fin (n + 1) → (Fin (n + 1) → ℝ))
    (c : Fin (n + 1) → Fin (n + 1)) (hni : ¬ Function.Injective c) :
    ∑ τ : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin (n + 1), w (τ j) (c j) = 0 := by
  have hex : ∃ a b : Fin (n + 1), a ≠ b ∧ c a = c b := by
    by_contra h
    push Not at h
    exact hni fun a b hab => by_contra fun hne => h a b hne hab
  rcases hex with ⟨a, b, hab, hcab⟩
  set s := Equiv.swap a b
  have hneg :
      ∑ τ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin (n + 1), w (τ j) (c j) =
      - ∑ τ : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin (n + 1), w (τ j) (c j) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun τ => ?_
    simp only [Equiv.coe_mulRight, s, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab,
      Units.val_neg, Int.cast_neg, mul_neg, mul_one, neg_mul, neg_neg]
    congr 1
    refine Fintype.prod_equiv s (fun j => w (τ j) (c j)) (fun j => w ((τ * s) j) (c j)) fun j => ?_
    simp only [Equiv.Perm.mul_apply]
    have hcs : c (s j) = c j := by
      by_cases hja : j = a
      · subst hja; simp [s, hcab]
      · by_cases hjb : j = b
        · subst hjb; simp [s, hcab]
        · simp [s, Equiv.swap_apply_of_ne_of_ne hja hjb]
    rw [hcs]
    simp [s]
  linarith

private lemma cliffordAlt_eq_det (n : ℕ) (w : Fin (n + 1) → (Fin (n + 1) → ℝ)) :
    cliffordAlt n w =
      ((Nat.factorial (n + 1) : ℝ) * Matrix.det w) • cliffordPseudoscalar n := by
  unfold cliffordAlt
  have hexp : ∀ τ : Equiv.Perm (Fin (n + 1)),
      ((List.finRange (n + 1)).map (fun j => CliffordAlgebra.ι (negNormSq n) (w (τ j)))).prod =
        ∑ c : Fin (n + 1) → Fin (n + 1),
          (∏ j : Fin (n + 1), w (τ j) (c j)) •
            ((List.finRange (n + 1)).map (fun j => eGen n (c j))).prod := by
    intro τ
    have h := list_prod_ι_expand n (List.finRange (n + 1)) (fun j => w (τ j))
    rw [h]
    refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr (List.length_finRange)) (Equiv.refl _))
      _ _ fun c => ?_
    have hlen : (List.finRange (n + 1)).length = n + 1 := List.length_finRange
    have h1 : (∏ k : Fin (List.finRange (n + 1)).length,
        w (τ ((List.finRange (n + 1)).get k)) (c k)) =
        ∏ j : Fin (n + 1), w (τ j) (c (finCongr hlen.symm j)) := by
      refine Fintype.prod_equiv (finCongr hlen) _ _ fun k => ?_
      simp [List.get_eq_getElem]
    have h2 : ((List.finRange (List.finRange (n + 1)).length).map (fun k => eGen n (c k))) =
        (List.finRange (n + 1)).map (fun j => eGen n (c (finCongr hlen.symm j))) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [finCongr]
    rw [h1, h2]
    rfl
  simp_rw [hexp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hsplit :
      ∑ c : Fin (n + 1) → Fin (n + 1),
        (∑ τ : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin (n + 1), w (τ j) (c j)) •
          ((List.finRange (n + 1)).map (fun j => eGen n (c j))).prod =
      ∑ c ∈ Finset.univ.filter (fun c : Fin (n + 1) → Fin (n + 1) => Function.Injective c),
        (∑ τ : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin (n + 1), w (τ j) (c j)) •
          ((List.finRange (n + 1)).map (fun j => eGen n (c j))).prod := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [sum_sign_prod_of_not_inj w c hc, zero_smul]
  rw [hsplit]
  have hbij :
      ∑ c ∈ Finset.univ.filter (fun c : Fin (n + 1) → Fin (n + 1) => Function.Injective c),
        (∑ τ : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin (n + 1), w (τ j) (c j)) •
          ((List.finRange (n + 1)).map (fun j => eGen n (c j))).prod =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (∑ τ : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin (n + 1), w (τ j) (σ j)) •
          ((List.finRange (n + 1)).map (fun j => eGen n (σ j))).prod := by
    symm
    refine Finset.sum_bij (fun σ _ => (σ : Fin (n + 1) → Fin (n + 1)))
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
      (fun σ₁ _ σ₂ _ h => Equiv.coe_fn_injective h)
      (fun c hc => by
        have hinj : Function.Injective c := (Finset.mem_filter.mp hc).2
        have hbij_c : Function.Bijective c := (Finite.injective_iff_bijective).mp hinj
        exact ⟨Equiv.ofBijective c hbij_c, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (∑ τ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin (n + 1), w (τ j) (σ j)) •
        ((List.finRange (n + 1)).map (fun j => eGen n (σ j))).prod =
      Matrix.det w • cliffordPseudoscalar n := by
    intro σ
    rw [eGen_prod_perm n σ, smul_smul]
    congr 1
    have hsum :
        ∑ τ : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin (n + 1), w (τ j) (σ j) =
        (Equiv.Perm.sign σ : ℝ) * Matrix.det w := by
      rw [Matrix.det_apply (M := w), Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
      simp only [Equiv.coe_mulRight, Units.smul_def, zsmul_eq_mul]
      have hsign : (Equiv.Perm.sign τ : ℝ) =
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign (τ * σ⁻¹) : ℝ) := by
        have h1 : Equiv.Perm.sign (τ * σ⁻¹) = Equiv.Perm.sign τ * Equiv.Perm.sign σ := by
          rw [Equiv.Perm.sign_mul, map_inv, Int.units_inv_eq_self]
        have h2 : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [h1, Units.val_mul, Int.cast_mul]
        linear_combination (Equiv.Perm.sign τ : ℝ) * h2.symm
      have hprod : ∏ j : Fin (n + 1), w (τ j) (σ j) =
          ∏ i : Fin (n + 1), w ((τ * σ⁻¹) i) i := by
        refine Fintype.prod_equiv σ _ _ fun j => ?_
        simp [Equiv.Perm.mul_apply]
      rw [hsign, hprod, mul_assoc]
    rw [hsum]
    have hsq : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    linear_combination Matrix.det w * hsq
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

private def insPerm {n : ℕ} (m : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ) * Fin.cycleRange m

private lemma insPerm_apply_self {n : ℕ} (m : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    insPerm m σ m = 0 := by
  simp [insPerm, Fin.cycleRange_self, Equiv.Perm.decomposeFin_symm_apply_zero]

private lemma insPerm_apply_succAbove {n : ℕ} (m : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    insPerm m σ (m.succAbove k) = (σ k).succ := by
  simp only [insPerm, Equiv.Perm.mul_apply]
  have hcyc : Fin.cycleRange m (m.succAbove k) = k.succ := by
    by_cases h : k.castSucc < m
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      ext
      simp [Fin.coe_cycleRange_of_lt h]
    · have hle : m ≤ k.castSucc := not_lt.mp h
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      exact Fin.cycleRange_of_gt (Nat.lt_succ_of_le hle)
  rw [hcyc, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp

private lemma sign_decomposeFin_symm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, σ)) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    simp [Equiv.Perm.decomposeFin_symm_of_one]
  | swap_mul f a b hab ih =>
    have hmul : Equiv.Perm.decomposeFin.symm (0, Equiv.swap a b * f) =
        Equiv.swap a.succ b.succ * Equiv.Perm.decomposeFin.symm (0, f) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
      · intro k
        simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.mul_apply,
          Equiv.swap_self, Equiv.refl_apply]
        by_cases hka : f k = a
        · rw [hka, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hkb : f k = b
          · rw [hkb, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hka hkb,
              Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hka)
                ((Fin.succ_injective _).ne hkb)]
    rw [hmul, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap ((Fin.succ_injective _).ne hab), Equiv.Perm.sign_swap hab, ih]

private lemma insPerm_sign {n : ℕ} (m : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (insPerm m σ) : ℝ) = ((-1 : ℝ) ^ m.val) * (Equiv.Perm.sign σ : ℝ) := by
  unfold insPerm
  rw [Equiv.Perm.sign_mul, sign_decomposeFin_symm_zero, Fin.sign_cycleRange]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

private lemma finRange_split_at {n : ℕ} (m : Fin (n + 1)) :
    List.finRange (n + 1) =
      ((List.finRange n).take m.val).map m.succAbove ++
        m :: ((List.finRange n).drop m.val).map m.succAbove := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.le_of_lt_succ m.isLt)]
    omega
  · intro i hi1 hi2
    have hi : i < n + 1 := by simpa using hi1
    simp only [List.getElem_finRange]
    by_cases hlt : i < m.val
    · have hlen : (((List.finRange n).take m.val).map m.succAbove).length = m.val := by
        simp [Nat.min_eq_left (Nat.le_of_lt_succ m.isLt)]
      rw [List.getElem_append_left (by omega)]
      simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
      ext
      simp [Fin.succAbove_of_castSucc_lt m ⟨i, by omega⟩ (show (⟨i, by omega⟩ : Fin n).castSucc < m from hlt)]
    · by_cases heq : i = m.val
      · subst heq
        have hlen : (((List.finRange n).take m.val).map m.succAbove).length = m.val := by
          simp [Nat.min_eq_left (Nat.le_of_lt_succ m.isLt)]
        rw [List.getElem_append_right (by omega)]
        have hget : ∀ (L : List (Fin (n + 1))) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
            a = b → L[a]'ha = L[b]'hb := fun _ _ _ _ _ h => by subst h; rfl
        rw [hget _ _ 0 _ (by simp) (by omega)]
        rfl
      · have hgt : m.val < i := by omega
        have hlen : (((List.finRange n).take m.val).map m.succAbove).length = m.val := by
          simp [Nat.min_eq_left (Nat.le_of_lt_succ m.isLt)]
        rw [List.getElem_append_right (by omega)]
        have hget : ∀ (L : List (Fin (n + 1))) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
            a = b → L[a]'ha = L[b]'hb := fun _ _ _ _ _ h => by subst h; rfl
        have hb : (i - m.val - 1) + 1 < (m :: ((List.finRange n).drop m.val).map m.succAbove).length := by
          simp; omega
        rw [hget _ _ ((i - m.val - 1) + 1) _ hb (by omega)]
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_drop,
          List.getElem_finRange]
        ext
        have hle : m ≤ (⟨m.val + (i - m.val - 1), by omega⟩ : Fin n).castSucc := by
          change m.val ≤ m.val + (i - m.val - 1)
          omega
        simp [Fin.succAbove_of_le_castSucc m _ hle]
        omega

private lemma insPerm_bijective (n : ℕ) :
    Function.Bijective (fun p : Fin (n + 1) × Equiv.Perm (Fin n) => insPerm p.1 p.2) := by
  have hcard : Fintype.card (Fin (n + 1) × Equiv.Perm (Fin n)) =
      Fintype.card (Equiv.Perm (Fin (n + 1))) := by
    simp [Fintype.card_perm, Nat.factorial_succ]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  intro ⟨m₁, σ₁⟩ ⟨m₂, σ₂⟩ h
  dsimp only at h
  have hm : m₁ = m₂ := by
    have h1 : insPerm m₁ σ₁ m₁ = 0 := insPerm_apply_self m₁ σ₁
    have h2 : insPerm m₂ σ₂ m₂ = 0 := insPerm_apply_self m₂ σ₂
    rw [h] at h1
    exact (insPerm m₂ σ₂).injective (h1.trans h2.symm)
  subst hm
  have hσ : σ₁ = σ₂ := by
    ext k
    have hk := congrArg (fun π => π (m₁.succAbove k)) h
    simp only [insPerm_apply_succAbove] at hk
    exact congrArg Fin.val (Fin.succ_injective _ hk)
  subst hσ
  rfl

private lemma cliffordAlt_split_ortho (n : ℕ) (w : Fin (n + 1) → (Fin (n + 1) → ℝ))
    (hortho : ∀ k : Fin n, ∑ i : Fin (n + 1), w 0 i * w k.succ i = 0) :
    cliffordAlt n w =
      ((n + 1 : ℝ)) •
        (CliffordAlgebra.ι (negNormSq n) (w 0) *
          ∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : ℝ) •
              ((List.finRange n).map (fun k =>
                CliffordAlgebra.ι (negNormSq n) (w (σ k).succ))).prod) := by
  unfold cliffordAlt
  let e := Equiv.ofBijective _ (insPerm_bijective n)
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (m : Fin (n + 1)) (σ : Equiv.Perm (Fin n)),
      (Equiv.Perm.sign (insPerm m σ) : ℝ) •
        ((List.finRange (n + 1)).map (fun j =>
          CliffordAlgebra.ι (negNormSq n) (w (insPerm m σ j)))).prod =
      (Equiv.Perm.sign σ : ℝ) •
        (CliffordAlgebra.ι (negNormSq n) (w 0) *
          ((List.finRange n).map (fun k =>
            CliffordAlgebra.ι (negNormSq n) (w (σ k).succ))).prod) := by
    intro m σ
    rw [insPerm_sign]
    have hprod :
        ((List.finRange (n + 1)).map (fun j =>
          CliffordAlgebra.ι (negNormSq n) (w (insPerm m σ j)))).prod =
        ((-1 : ℝ) ^ m.val) •
          (CliffordAlgebra.ι (negNormSq n) (w 0) *
            ((List.finRange n).map (fun k =>
              CliffordAlgebra.ι (negNormSq n) (w (σ k).succ))).prod) := by
      conv_lhs => rw [finRange_split_at m]
      simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def,
        insPerm_apply_self, insPerm_apply_succAbove, List.prod_append, List.prod_cons]
      set L₁ := ((List.finRange n).take m.val).map (fun k =>
        CliffordAlgebra.ι (negNormSq n) (w (σ k).succ))
      set L₂ := ((List.finRange n).drop m.val).map (fun k =>
        CliffordAlgebra.ι (negNormSq n) (w (σ k).succ))
      have hlen : L₁.length = m.val := by
        simp [L₁, Nat.min_eq_left (Nat.le_of_lt_succ m.isLt)]
      have hanti : ∀ y ∈ L₁, y * CliffordAlgebra.ι (negNormSq n) (w 0) =
          - (CliffordAlgebra.ι (negNormSq n) (w 0) * y) := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
        have ho : ∑ i : Fin (n + 1), w (σ k).succ i * w 0 i = 0 := by
          rw [← hortho (σ k)]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        exact ι_mul_ι_neg n ho
      have hpull : L₁.prod * CliffordAlgebra.ι (negNormSq n) (w 0) =
          ((-1 : ℝ) ^ m.val) • (CliffordAlgebra.ι (negNormSq n) (w 0) * L₁.prod) := by
        rw [← hlen]
        exact anticomm_prod_left _ L₁ hanti
      have hjoin : L₁.prod * L₂.prod =
          ((List.finRange n).map (fun k =>
            CliffordAlgebra.ι (negNormSq n) (w (σ k).succ))).prod := by
        rw [← List.prod_append, ← List.map_append, List.take_append_drop]
      calc L₁.prod * (CliffordAlgebra.ι (negNormSq n) (w 0) * L₂.prod)
          = (L₁.prod * CliffordAlgebra.ι (negNormSq n) (w 0)) * L₂.prod := by rw [mul_assoc]
        _ = (((-1 : ℝ) ^ m.val) • (CliffordAlgebra.ι (negNormSq n) (w 0) * L₁.prod)) * L₂.prod := by
            rw [hpull]
        _ = ((-1 : ℝ) ^ m.val) • (CliffordAlgebra.ι (negNormSq n) (w 0) * (L₁.prod * L₂.prod)) := by
            rw [smul_mul_assoc, mul_assoc]
        _ = ((-1 : ℝ) ^ m.val) • (CliffordAlgebra.ι (negNormSq n) (w 0) *
              ((List.finRange n).map (fun k =>
                CliffordAlgebra.ι (negNormSq n) (w (σ k).succ))).prod) := by rw [hjoin]
    rw [hprod, smul_smul]
    congr 1
    have hsq : (-1 : ℝ) ^ m.val * (-1 : ℝ) ^ m.val = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (Equiv.Perm.sign σ : ℝ) * hsq
  simp_rw [e, Equiv.ofBijective_apply, hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_add, Nat.cast_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm]

private lemma ortho_of_sphere (n : ℕ) (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (p : Fin n → ℝ)
    (hsph : ∀ q, ∑ i : Fin (n + 1), (f q i) ^ 2 = 1) (hf : DifferentiableAt ℝ f p) (k : Fin n) :
    ∑ i : Fin (n + 1), f p i * fderiv ℝ f p (Pi.single k 1) i = 0 := by
  let projN := fun i : Fin (n + 1) =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i
  have hcomp : ∀ i : Fin (n + 1),
      HasFDerivAt (fun q => (f q i) ^ 2)
        ((2 * f p i) • ((projN i).comp (fderiv ℝ f p))) p := by
    intro i
    have hi : HasFDerivAt (fun q => f q i) ((projN i).comp (fderiv ℝ f p)) p := by
      simpa [Function.comp_def, projN] using (projN i).hasFDerivAt.comp p hf.hasFDerivAt
    have h2 : (2 * f p i) • ((projN i).comp (fderiv ℝ f p)) =
        f p i • ((projN i).comp (fderiv ℝ f p)) + f p i • ((projN i).comp (fderiv ℝ f p)) := by
      ext v; simp; ring
    rw [h2]
    simpa only [sq] using hi.fun_mul hi
  have hsum : HasFDerivAt (fun q => ∑ i : Fin (n + 1), (f q i) ^ 2)
      (∑ i : Fin (n + 1), (2 * f p i) • ((projN i).comp (fderiv ℝ f p))) p :=
    HasFDerivAt.fun_sum (𝕜 := ℝ) fun i _ => hcomp i
  have hconst : HasFDerivAt (fun q : Fin n → ℝ => ∑ i : Fin (n + 1), (f q i) ^ 2)
      (0 : (Fin n → ℝ) →L[ℝ] ℝ) p := by
    have h1 : (fun q : Fin n → ℝ => ∑ i : Fin (n + 1), (f q i) ^ 2) = fun _ => (1 : ℝ) :=
      funext hsph
    rw [h1]
    exact hasFDerivAt_const (1 : ℝ) p
  have heq := hsum.unique hconst
  have hv := congrArg (fun L => L (Pi.single k 1)) heq
  simp [projN, smul_eq_mul] at hv
  have h2 : 2 * ∑ i : Fin (n + 1), f p i * fderiv ℝ f p (Pi.single k 1) i = 0 := by
    rw [Finset.mul_sum]
    convert hv using 1
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

private lemma cliffordHopfForm_identity (n : ℕ) (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (p : Fin n → ℝ) (hsph : ∀ q, ∑ i : Fin (n + 1), (f q i) ^ 2 = 1)
    (hf : DifferentiableAt ℝ f p) :
    (-(1 / (Nat.factorial n : ℝ))) • (pseudoscalarInv n * cliffordHopfForm n f p) =
      algebraMap ℝ (CliffordAlgebra (negNormSq n)) (sphereVolPullback n f p) := by
  let w : Fin (n + 1) → (Fin (n + 1) → ℝ) :=
    Fin.cons (f p) (fun k : Fin n => fderiv ℝ f p (Pi.single k 1))
  have hortho : ∀ k : Fin n, ∑ i : Fin (n + 1), w 0 i * w k.succ i = 0 := by
    intro k
    simpa [w] using ortho_of_sphere n f p hsph hf k
  have hform : cliffordHopfForm n f p =
      - (CliffordAlgebra.ι (negNormSq n) (w 0) *
          ∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : ℝ) •
              ((List.finRange n).map (fun k =>
                CliffordAlgebra.ι (negNormSq n) (w (σ k).succ))).prod) := by
    unfold cliffordHopfForm
    rw [neg_mul]
    congr 1
    simp only [w, Fin.cons_zero, Fin.cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [foldl_mul_eq_mul_prod, one_mul]
  have hsplit := cliffordAlt_split_ortho n w hortho
  have hdet := cliffordAlt_eq_det n w
  have hfac : ((Nat.factorial (n + 1) : ℝ)) = ((n + 1 : ℝ)) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkey : cliffordHopfForm n f p =
      (- ((Nat.factorial n : ℝ) * Matrix.det w)) • cliffordPseudoscalar n := by
    have h1 : ((n + 1 : ℝ)) • (- cliffordHopfForm n f p) =
        ((n + 1 : ℝ)) • (((Nat.factorial n : ℝ) * Matrix.det w) • cliffordPseudoscalar n) := by
      rw [hform, neg_neg, ← hsplit, hdet, hfac, mul_assoc, mul_smul]
    have h2 : - cliffordHopfForm n f p =
        ((Nat.factorial n : ℝ) * Matrix.det w) • cliffordPseudoscalar n := by
      have h3 := congrArg (fun x => (n + 1 : ℝ)⁻¹ • x) h1
      simpa [smul_smul, hn1] using h3
    rw [← neg_neg (cliffordHopfForm n f p), h2, neg_smul]
  rw [hkey, mul_smul_comm, pseudoscalarInv_mul, smul_smul, Algebra.algebraMap_eq_smul_one]
  congr 1
  unfold sphereVolPullback
  change -(1 / (Nat.factorial n : ℝ)) * -((Nat.factorial n : ℝ) * Matrix.det w) = Matrix.det w
  field_simp [hfn]

/-! ### Section 3: Stereographic Jacobian Determinant & Schwinger-Gaussian Integral -/

private lemma stereoParam_denom_pos (n : ℕ) (u : Fin n → ℝ) :
    0 < 1 + ∑ i : Fin n, (u i) ^ 2 := by
  have h : 0 ≤ ∑ i : Fin n, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  linarith

private lemma stereoParam_fderiv_apply (n : ℕ) (u : Fin n → ℝ) (k : Fin n) :
    fderiv ℝ (stereoParam n) u (Pi.single k 1) =
      Fin.cons
        ((-4 * u k) / (1 + ∑ i : Fin n, (u i) ^ 2) ^ 2)
        (fun j : Fin n =>
          (if j = k then 2 / (1 + ∑ i : Fin n, (u i) ^ 2) else 0) -
            (4 * u j * u k) / (1 + ∑ i : Fin n, (u i) ^ 2) ^ 2) := by
  set r := 1 + ∑ i : Fin n, (u i) ^ 2
  have hr : r ≠ 0 := ne_of_gt (stereoParam_denom_pos n u)
  let projK := fun i : Fin n => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hsum_deriv : HasFDerivAt (fun x : Fin n → ℝ => ∑ i : Fin n, (x i) ^ 2)
      (∑ i : Fin n, (2 * u i) • projK i) u := by
    refine HasFDerivAt.fun_sum (𝕜 := ℝ) fun i _ => ?_
    have hi : HasFDerivAt (fun x : Fin n → ℝ => x i) (projK i) u := (projK i).hasFDerivAt
    have h2 : (2 * u i) • projK i = u i • projK i + u i • projK i := by
      ext v; simp; ring
    rw [h2]
    simpa only [sq] using hi.fun_mul hi
  have hden_deriv : HasFDerivAt (fun x : Fin n → ℝ => 1 + ∑ i : Fin n, (x i) ^ 2)
      (∑ i : Fin n, (2 * u i) • projK i) u := by
    simpa using (hasFDerivAt_const (1 : ℝ) u).fun_add hsum_deriv
  have hnum0_deriv : HasFDerivAt (fun x : Fin n → ℝ => 1 - ∑ i : Fin n, (x i) ^ 2)
      (- ∑ i : Fin n, (2 * u i) • projK i) u := by
    simpa using (hasFDerivAt_const (1 : ℝ) u).fun_sub hsum_deriv
  have hinv_deriv : HasFDerivAt (fun x : Fin n → ℝ => (1 + ∑ i : Fin n, (x i) ^ 2)⁻¹)
      ((-(r ^ 2)⁻¹) • (∑ i : Fin n, (2 * u i) • projK i)) u :=
    (hasDerivAt_inv hr).comp_hasFDerivAt u hden_deriv
  let L0 : (Fin n → ℝ) →L[ℝ] ℝ :=
    (1 - ∑ i : Fin n, (u i) ^ 2) • ((-(r ^ 2)⁻¹) • (∑ i : Fin n, (2 * u i) • projK i)) +
      r⁻¹ • (- ∑ i : Fin n, (2 * u i) • projK i)
  let Lj : Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) := fun j =>
    (2 * u j) • ((-(r ^ 2)⁻¹) • (∑ i : Fin n, (2 * u i) • projK i)) +
      r⁻¹ • ((2 : ℝ) • projK j)
  have hcoord : ∀ idx : Fin (n + 1),
      HasFDerivAt (fun x : Fin n → ℝ => stereoParam n x idx)
        (Fin.cases L0 Lj idx) u := by
    intro idx
    refine Fin.cases ?_ ?_ idx
    · simp only [Fin.cases_zero, stereoParam, Fin.cons_zero, div_eq_mul_inv]
      exact hnum0_deriv.fun_mul hinv_deriv
    · intro j
      simp only [Fin.cases_succ, stereoParam, Fin.cons_succ, div_eq_mul_inv]
      have hnumj : HasFDerivAt (fun x : Fin n → ℝ => 2 * x j) ((2 : ℝ) • projK j) u :=
        (projK j).hasFDerivAt.const_mul 2
      exact hnumj.fun_mul hinv_deriv
  have hf : HasFDerivAt (stereoParam n)
      (ContinuousLinearMap.pi fun idx => Fin.cases L0 Lj idx) u :=
    hasFDerivAt_pi.mpr hcoord
  have hsk : ∑ i : Fin n, 2 * u i * (Pi.single k (1 : ℝ) : Fin n → ℝ) i = 2 * u k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hf.fderiv]
  ext idx
  refine Fin.cases ?_ ?_ idx
  · simp only [ContinuousLinearMap.pi_apply, Fin.cases_zero, Fin.cons_zero]
    simp only [L0, projK, add_apply, FunLike.coe_smul,
      neg_apply, FunLike.coe_sum, Finset.sum_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [hsk]
    have hr_def : r = 1 + ∑ i : Fin n, (u i) ^ 2 := rfl
    field_simp [hr]
    linarith [hr_def]
  · intro j
    simp only [ContinuousLinearMap.pi_apply, Fin.cases_succ, Fin.cons_succ]
    simp only [Lj, projK, add_apply, FunLike.coe_smul,
      FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [hsk, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      field_simp [hr]
      ring
    · simp only [if_neg hjk, mul_zero, zero_sub]
      field_simp [hr]
      ring

private noncomputable def stereoMatrix (n : ℕ) (u : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Fin.cons (stereoParam n u) (fun k : Fin n => fderiv ℝ (stereoParam n) u (Pi.single k 1))

private lemma stereoMatrix_gram (n : ℕ) (u : Fin n → ℝ) :
    stereoMatrix n u * (stereoMatrix n u).transpose =
      Matrix.diagonal (Fin.cons (1 : ℝ) (fun _ : Fin n => (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ 2)) := by
  set S := ∑ i : Fin n, (u i) ^ 2
  set r := 1 + S
  have hr : r ≠ 0 := ne_of_gt (stereoParam_denom_pos n u)
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply]
  simp only [stereoMatrix]
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · simp only [Fin.cons_zero, ite_true, Fin.sum_univ_succ, stereoParam, Fin.cons_succ]
      have hsq : ∑ j : Fin n, (2 * u j / r) * (2 * u j / r) = 4 * S / r ^ 2 := by
        have h1 : ∀ j : Fin n, (2 * u j / r) * (2 * u j / r) = (4 / r ^ 2) * (u j) ^ 2 := fun j => by
          field_simp [hr]; ring
        simp_rw [h1, ← Finset.mul_sum]
        change 4 / r ^ 2 * S = 4 * S / r ^ 2
        ring
      rw [hsq]
      have hr_def : r = 1 + S := rfl
      field_simp [hr]
      linear_combination (2 * r) * hr_def
    · intro l
      simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero l).symm, ite_false,
        stereoParam_fderiv_apply, Fin.sum_univ_succ, stereoParam]
      have hsum : ∑ j : Fin n,
          (2 * u j / r) * ((if j = l then 2 / r else 0) - 4 * u j * u l / r ^ 2) =
          4 * u l / r ^ 2 - 8 * S * u l / r ^ 3 := by
        have h1 : ∀ j : Fin n,
            (2 * u j / r) * ((if j = l then 2 / r else 0) - 4 * u j * u l / r ^ 2) =
            (if j = l then 4 * u l / r ^ 2 else 0) - (8 * u l / r ^ 3) * (u j) ^ 2 := by
          intro j
          by_cases hjl : j = l
          · subst hjl; simp only [ite_true]; field_simp [hr]; ring
          · simp only [if_neg hjl, zero_sub]; field_simp [hr]; ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          ← Finset.mul_sum]
        change 4 * u l / r ^ 2 - 8 * u l / r ^ 3 * S = 4 * u l / r ^ 2 - 8 * S * u l / r ^ 3
        ring
      rw [hsum]
      have hr_def : r = 1 + S := rfl
      field_simp [hr]
      linear_combination (4 * u l) * hr_def
  · intro k
    refine Fin.cases ?_ ?_ b
    · simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false,
        stereoParam_fderiv_apply, Fin.sum_univ_succ, stereoParam]
      have hsum : ∑ j : Fin n,
          ((if j = k then 2 / r else 0) - 4 * u j * u k / r ^ 2) * (2 * u j / r) =
          4 * u k / r ^ 2 - 8 * S * u k / r ^ 3 := by
        have h1 : ∀ j : Fin n,
            ((if j = k then 2 / r else 0) - 4 * u j * u k / r ^ 2) * (2 * u j / r) =
            (if j = k then 4 * u k / r ^ 2 else 0) - (8 * u k / r ^ 3) * (u j) ^ 2 := by
          intro j
          by_cases hjk : j = k
          · subst hjk; simp only [ite_true]; field_simp [hr]; ring
          · simp only [if_neg hjk, zero_sub]; field_simp [hr]; ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          ← Finset.mul_sum]
        change 4 * u k / r ^ 2 - 8 * u k / r ^ 3 * S = 4 * u k / r ^ 2 - 8 * S * u k / r ^ 3
        ring
      rw [hsum]
      have hr_def : r = 1 + S := rfl
      field_simp [hr]
      linear_combination (4 * u k) * hr_def
    · intro l
      simp only [Fin.cons_succ, Fin.succ_inj, stereoParam_fderiv_apply, Fin.sum_univ_succ,
        Fin.cons_zero]
      have hsum : ∑ j : Fin n,
          ((if j = k then 2 / r else 0) - 4 * u j * u k / r ^ 2) *
          ((if j = l then 2 / r else 0) - 4 * u j * u l / r ^ 2) =
          (if k = l then (2 / r) ^ 2 else 0) - 16 * u k * u l / r ^ 3 +
            16 * S * u k * u l / r ^ 4 := by
        have h1 : ∀ j : Fin n,
            ((if j = k then 2 / r else 0) - 4 * u j * u k / r ^ 2) *
            ((if j = l then 2 / r else 0) - 4 * u j * u l / r ^ 2) =
            (if j = k then (if j = l then (2 / r) ^ 2 else 0) else 0) -
            (if j = k then 8 * u k * u l / r ^ 3 else 0) -
            (if j = l then 8 * u k * u l / r ^ 3 else 0) +
            (16 * u k * u l / r ^ 4) * (u j) ^ 2 := by
          intro j
          by_cases hjk : j = k <;> by_cases hjl : j = l
          · subst hjk; subst hjl; simp only [ite_true]; field_simp [hr]; ring
          · subst hjk; simp only [ite_true, if_neg hjl, zero_sub]; field_simp [hr]; ring
          · subst hjl; simp only [if_neg hjk, ite_true, zero_sub]; field_simp [hr]; ring
          · simp only [if_neg hjk, if_neg hjl, zero_sub]; field_simp [hr]; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, ← Finset.mul_sum]
        change (if k = l then (2 / r) ^ 2 else 0) - 8 * u k * u l / r ^ 3 -
            8 * u k * u l / r ^ 3 + 16 * u k * u l / r ^ 4 * S =
          (if k = l then (2 / r) ^ 2 else 0) - 16 * u k * u l / r ^ 3 +
            16 * S * u k * u l / r ^ 4
        ring
      rw [hsum]
      have hr_def : r = 1 + S := rfl
      by_cases hkl : k = l
      · subst hkl
        simp only [ite_true]
        field_simp [hr]
        linear_combination (-16 * u k ^ 2 * r) * hr_def
      · simp only [if_neg hkl]
        field_simp [hr]
        linear_combination (-16 * u k * u l * r) * hr_def

private lemma stereoMatrix_det_sq (n : ℕ) (u : Fin n → ℝ) :
    (Matrix.det (stereoMatrix n u)) ^ 2 = ((2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n) ^ 2 := by
  have h1 : Matrix.det (stereoMatrix n u * (stereoMatrix n u).transpose) =
      (Matrix.det (stereoMatrix n u)) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← h1, stereoMatrix_gram, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
  simp only [Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, mul_comm]

private lemma stereoMatrix_det_zero (n : ℕ) :
    Matrix.det (stereoMatrix n 0) = (2 : ℝ) ^ n := by
  have hM : stereoMatrix n 0 = Matrix.diagonal (Fin.cons (1 : ℝ) (fun _ : Fin n => (2 : ℝ))) := by
    ext a b
    rw [Matrix.diagonal_apply]
    simp only [stereoMatrix]
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · simp [stereoParam]
      · intro j; simp [stereoParam, (Fin.succ_ne_zero j).symm]
    · intro k
      refine Fin.cases ?_ ?_ b
      · simp [stereoParam_fderiv_apply]
      · intro j
        simp only [Fin.cons_succ, Fin.succ_inj, stereoParam_fderiv_apply, Pi.zero_apply,
          sq, mul_zero, Finset.sum_const_zero, add_zero, div_one]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, Ne.symm hjk]
  rw [hM, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
  simp

private lemma stereoMatrix_continuous (n : ℕ) : Continuous (fun u : Fin n → ℝ => stereoMatrix n u) := by
  refine continuous_matrix fun a b => ?_
  simp only [stereoMatrix]
  have hden_cont : Continuous (fun u : Fin n → ℝ => 1 + ∑ i : Fin n, (u i) ^ 2) :=
    continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
  have hden_ne : ∀ u : Fin n → ℝ, 1 + ∑ i : Fin n, (u i) ^ 2 ≠ 0 :=
    fun u => ne_of_gt (stereoParam_denom_pos n u)
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · simp only [Fin.cons_zero, stereoParam]
      exact (continuous_const.sub (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).pow 2)).div hden_cont hden_ne
    · intro j
      simp only [Fin.cons_zero, Fin.cons_succ, stereoParam]
      exact (continuous_const.mul (continuous_apply j)).div hden_cont hden_ne
  · intro k
    refine Fin.cases ?_ ?_ b
    · simp only [Fin.cons_succ, Fin.cons_zero, stereoParam_fderiv_apply]
      exact (continuous_const.mul (continuous_apply k)).div (hden_cont.pow 2)
        (fun u => pow_ne_zero 2 (hden_ne u))
    · intro j
      simp only [Fin.cons_succ, stereoParam_fderiv_apply]
      have h1 : Continuous (fun u : Fin n → ℝ =>
          if j = k then 2 / (1 + ∑ i : Fin n, (u i) ^ 2) else 0) := by
        by_cases hjk : j = k
        · simp only [if_pos hjk]; exact continuous_const.div hden_cont hden_ne
        · simp only [if_neg hjk]; exact continuous_const
      exact h1.sub (((continuous_const.mul (continuous_apply j)).mul
        (continuous_apply k)).div (hden_cont.pow 2) (fun u => pow_ne_zero 2 (hden_ne u)))

private lemma sphereVolPullback_stereoParam (n : ℕ) (u : Fin n → ℝ) :
    sphereVolPullback n (stereoParam n) u = (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n := by
  let g : (Fin n → ℝ) → ℝ := fun x =>
    Matrix.det (stereoMatrix n x) * ((1 + ∑ i : Fin n, (x i) ^ 2) / 2) ^ n
  have hg_cont : Continuous g := by
    have hdet_cont : Continuous (fun x : Fin n → ℝ => Matrix.det (stereoMatrix n x)) :=
      (continuous_id.matrix_det).comp (stereoMatrix_continuous n)
    have hfac_cont : Continuous (fun x : Fin n → ℝ => ((1 + ∑ i : Fin n, (x i) ^ 2) / 2) ^ n) :=
      ((continuous_const.add (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).pow 2)).div_const 2).pow n
    exact hdet_cont.mul hfac_cont
  have hg_pm : ∀ x : Fin n → ℝ, g x = 1 ∨ g x = -1 := by
    intro x
    have hsq : (g x) ^ 2 = 1 := by
      have hr : 1 + ∑ i : Fin n, (x i) ^ 2 ≠ 0 := ne_of_gt (stereoParam_denom_pos n x)
      have h1 : 2 / (1 + ∑ i : Fin n, (x i) ^ 2) *
          ((1 + ∑ i : Fin n, (x i) ^ 2) / 2) = 1 := by field_simp [hr]
      calc (g x) ^ 2
          = (Matrix.det (stereoMatrix n x)) ^ 2 *
              (((1 + ∑ i : Fin n, (x i) ^ 2) / 2) ^ n) ^ 2 := by rw [mul_pow]
        _ = ((2 / (1 + ∑ i : Fin n, (x i) ^ 2)) ^ n) ^ 2 *
              (((1 + ∑ i : Fin n, (x i) ^ 2) / 2) ^ n) ^ 2 := by rw [stereoMatrix_det_sq]
        _ = ((2 / (1 + ∑ i : Fin n, (x i) ^ 2) *
              ((1 + ∑ i : Fin n, (x i) ^ 2) / 2)) ^ n) ^ 2 := by rw [← mul_pow, ← mul_pow]
        _ = 1 := by rw [h1, one_pow, one_pow]
    exact sq_eq_one_iff.mp hsq
  have hg0 : g 0 = 1 := by
    simp only [g, stereoMatrix_det_zero, Pi.zero_apply, sq, mul_zero, Finset.sum_const_zero,
      add_zero]
    rw [div_pow, one_pow]
    field_simp
  have hgu : g u = 1 := by
    have hconn : IsPreconnected (Set.range g) := by
      simpa only [Set.image_univ] using isPreconnected_univ.image g hg_cont.continuousOn
    have hpos : ∀ y ∈ Set.range g, y = 1 := by
      intro y hy
      by_contra hne
      have hy_neg : y = -1 := by
        rcases hy with ⟨x, rfl⟩
        exact (hg_pm x).resolve_left hne
      have hsep : Set.range g ⊆ Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
        rintro _ ⟨x, rfl⟩
        rcases hg_pm x with h | h
        · exact Or.inr (Set.mem_Ioi.mpr (by linarith))
        · exact Or.inl (Set.mem_Iio.mpr (by linarith))
      have h0mem : (1 : ℝ) ∈ Set.range g := ⟨0, hg0⟩
      have hnegmem : (-1 : ℝ) ∈ Set.range g := hy_neg ▸ hy
      have hne_inter := hconn (Set.Iio 0) (Set.Ioi 0) isOpen_Iio isOpen_Ioi hsep
        ⟨-1, hnegmem, by norm_num⟩ ⟨1, h0mem, by norm_num⟩
      rcases hne_inter with ⟨z, _, hz1, hz2⟩
      linarith [Set.mem_Iio.mp hz1, Set.mem_Ioi.mp hz2]
    exact hpos (g u) ⟨u, rfl⟩
  have hr : 1 + ∑ i : Fin n, (u i) ^ 2 ≠ 0 := ne_of_gt (stereoParam_denom_pos n u)
  change Matrix.det (stereoMatrix n u) = (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n
  have h1 : Matrix.det (stereoMatrix n u) * ((1 + ∑ i : Fin n, (u i) ^ 2) / 2) ^ n = 1 := hgu
  have hfac_ne : ((1 + ∑ i : Fin n, (u i) ^ 2) / 2) ^ n ≠ 0 := by positivity
  calc Matrix.det (stereoMatrix n u)
      = (Matrix.det (stereoMatrix n u) * ((1 + ∑ i : Fin n, (u i) ^ 2) / 2) ^ n) *
          (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n := by
        rw [mul_assoc, ← mul_pow]
        have hcancel : ((1 + ∑ i : Fin n, (u i) ^ 2) / 2) *
            (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) = 1 := by field_simp [hr]
        rw [hcancel, one_pow, mul_one]
    _ = (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n := by rw [h1, one_mul]

private lemma schwinger_lintegral (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((n : ℝ) - 1) * Real.exp (-t * s)) =
      ENNReal.ofReal (Real.Gamma (n : ℝ) / s ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ : ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) - 1) * Real.exp (-t) = Real.Gamma (n : ℝ) := by
    rw [Real.Gamma_eq_integral hn_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
  have hch : ∫ t in Set.Ioi (0 : ℝ), (s * t) ^ ((n : ℝ) - 1) * Real.exp (-(s * t)) =
      s⁻¹ * Real.Gamma (n : ℝ) := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ => y ^ ((n : ℝ) - 1) * Real.exp (-y)) (0 : ℝ) hs
    simpa [mul_zero, smul_eq_mul, hγ] using h
  have hfactor : ∀ t ∈ Set.Ioi (0 : ℝ),
      (s * t) ^ ((n : ℝ) - 1) * Real.exp (-(s * t)) =
        s ^ ((n : ℝ) - 1) * (t ^ ((n : ℝ) - 1) * Real.exp (-t * s)) := by
    intro t ht
    rw [Real.mul_rpow (le_of_lt hs) (le_of_lt (Set.mem_Ioi.mp ht))]
    ring_nf
  have hscale : ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) - 1) * Real.exp (-t * s) =
      Real.Gamma (n : ℝ) / s ^ n := by
    have h1 : s ^ ((n : ℝ) - 1) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) - 1) * Real.exp (-t * s) =
        s⁻¹ * Real.Gamma (n : ℝ) := by
      rw [← integral_const_mul, ← hch]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (hfactor t ht).symm
    have hsp : s ^ ((n : ℝ) - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs _)
    have hpow : s ^ ((n : ℝ) - 1) * s = s ^ n := by
      rw [← Real.rpow_natCast s n]
      calc s ^ ((n : ℝ) - 1) * s = s ^ ((n : ℝ) - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ (((n : ℝ) - 1) + 1) := (Real.rpow_add hs _ _).symm
        _ = s ^ (n : ℝ) := by ring_nf
    calc ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) - 1) * Real.exp (-t * s)
        = (s ^ ((n : ℝ) - 1))⁻¹ * (s⁻¹ * Real.Gamma (n : ℝ)) := by
          rw [← h1, inv_mul_cancel_left₀ hsp]
      _ = Real.Gamma (n : ℝ) / (s ^ ((n : ℝ) - 1) * s) := by ring
      _ = Real.Gamma (n : ℝ) / s ^ n := by rw [hpow]
  have hint_γ : IntegrableOn (fun y : ℝ => y ^ ((n : ℝ) - 1) * Real.exp (-y)) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent hn_pos).congr_fun (fun y _ => mul_comm _ _) measurableSet_Ioi
  have hint_ch : IntegrableOn (fun t : ℝ => (s * t) ^ ((n : ℝ) - 1) * Real.exp (-(s * t)))
      (Set.Ioi 0) := by
    have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ => y ^ ((n : ℝ) - 1) * Real.exp (-y)) (0 : ℝ) hs).mpr
      (by simpa [mul_zero] using hint_γ)
    exact h
  have hint : IntegrableOn (fun t : ℝ => t ^ ((n : ℝ) - 1) * Real.exp (-t * s)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => (s ^ ((n : ℝ) - 1))⁻¹ *
        ((s * t) ^ ((n : ℝ) - 1) * Real.exp (-(s * t)))) (Set.Ioi 0) :=
      hint_ch.const_mul (s ^ ((n : ℝ) - 1))⁻¹
    have hsp : s ^ ((n : ℝ) - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs _)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [hfactor t ht, inv_mul_cancel_left₀ hsp]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => t ^ ((n : ℝ) - 1) * Real.exp (-t * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) _) (le_of_lt (Real.exp_pos _))
  rw [← hscale, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]

private lemma integral_stereoParam_eq_sphereSurfaceArea (n : ℕ) (hn : 1 ≤ n) :
    ∫ u : Fin n → ℝ, (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n = sphereSurfaceArea n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγn_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
  have hγn_ne : Real.Gamma (n : ℝ) ≠ 0 := ne_of_gt hγn_pos
  have hγhalf_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hstep1 :
      ∫⁻ u : Fin n → ℝ, ENNReal.ofReal ((1 + ∑ i : Fin n, (u i) ^ 2) ^ n)⁻¹ =
        ENNReal.ofReal ((Real.Gamma (n : ℝ))⁻¹) *
          ∫⁻ u : Fin n → ℝ, ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ ((n : ℝ) - 1) * Real.exp (-t * (1 + ∑ i : Fin n, (u i) ^ 2))) := by
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_congr fun u => ?_
    rw [schwinger_lintegral n hn (stereoParam_denom_pos n u),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hγn_pos))]
    congr 1
    field_simp [hγn_ne]
  have hmeas : AEMeasurable
      (fun p : (Fin n → ℝ) × ℝ =>
        ENNReal.ofReal (p.2 ^ ((n : ℝ) - 1) * Real.exp (-p.2 * (1 + ∑ i : Fin n, (p.1 i) ^ 2))))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine (Measurable.aemeasurable ?_)
    refine ENNReal.measurable_ofReal.comp ?_
    refine (measurable_snd.pow_const _).mul ?_
    refine Real.measurable_exp.comp ?_
    refine measurable_snd.neg.mul ?_
    exact measurable_const.add (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_fst).pow_const 2)
  have hswap :
      ∫⁻ u : Fin n → ℝ, ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ ((n : ℝ) - 1) * Real.exp (-t * (1 + ∑ i : Fin n, (u i) ^ 2))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u : Fin n → ℝ,
        ENNReal.ofReal (t ^ ((n : ℝ) - 1) * Real.exp (-t * (1 + ∑ i : Fin n, (u i) ^ 2))) :=
    MeasureTheory.lintegral_lintegral_swap hmeas
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫⁻ u : Fin n → ℝ,
        ENNReal.ofReal (t ^ ((n : ℝ) - 1) * Real.exp (-t * (1 + ∑ i : Fin n, (u i) ^ 2))) =
      ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * (t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t))) := by
    intro t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hsplit : ∀ u : Fin n → ℝ,
        ENNReal.ofReal (t ^ ((n : ℝ) - 1) * Real.exp (-t * (1 + ∑ i : Fin n, (u i) ^ 2))) =
        ENNReal.ofReal (t ^ ((n : ℝ) - 1) * Real.exp (-t)) *
          ENNReal.ofReal (∏ i : Fin n, Real.exp (-t * (u i) ^ 2)) := by
      intro u
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (le_of_lt ht_pos) _)
        (le_of_lt (Real.exp_pos _)))]
      congr 1
      rw [← Real.exp_sum, mul_assoc, ← Real.exp_add]
      congr 2
      rw [← Finset.mul_sum]
      ring
    simp_rw [hsplit]
    rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_prod : Integrable (fun u : Fin n → ℝ => ∏ i : Fin n, Real.exp (-t * (u i) ^ 2)) :=
      Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq ht_pos)
    have hnn_prod : 0 ≤ᵐ[volume] fun u : Fin n → ℝ => ∏ i : Fin n, Real.exp (-t * (u i) ^ 2) :=
      Filter.Eventually.of_forall fun u => Finset.prod_nonneg fun i _ => le_of_lt (Real.exp_pos _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_prod hnn_prod,
      MeasureTheory.integral_fintype_prod_volume_eq_pow (f := fun x : ℝ => Real.exp (-t * x ^ 2)),
      Fintype.card_fin, integral_gaussian]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (le_of_lt ht_pos) _)
      (le_of_lt (Real.exp_pos _)))]
    congr 1
    have hsqrt : (Real.sqrt (Real.pi / t)) ^ n = Real.pi ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (le_of_lt Real.pi_pos)
        (le_of_lt ht_pos)), Real.div_rpow (le_of_lt Real.pi_pos) (le_of_lt ht_pos),
        div_eq_mul_inv, ← Real.rpow_neg (le_of_lt ht_pos)]
      ring_nf
    rw [hsqrt]
    have htpow : t ^ ((n : ℝ) - 1) * t ^ (-((n : ℝ) / 2)) = t ^ ((n : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add ht_pos]
      ring_nf
    calc t ^ ((n : ℝ) - 1) * Real.exp (-t) * (Real.pi ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)))
        = Real.pi ^ ((n : ℝ) / 2) * ((t ^ ((n : ℝ) - 1) * t ^ (-((n : ℝ) / 2))) * Real.exp (-t)) := by
          ring
      _ = Real.pi ^ ((n : ℝ) / 2) * (t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t)) := by rw [htpow]
  have houter :
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * (t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t))) =
      ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) := by
    have hnn_pi : 0 ≤ Real.pi ^ ((n : ℝ) / 2) := Real.rpow_nonneg (le_of_lt Real.pi_pos) _
    have h1 : ∀ t : ℝ,
        ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * (t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t))) =
        ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) *
          ENNReal.ofReal (t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t)) := fun t =>
      ENNReal.ofReal_mul hnn_pi
    simp_rw [h1]
    rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_half : IntegrableOn (fun t : ℝ => t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t)) (Set.Ioi 0) :=
      (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (n : ℝ) / 2)).congr_fun
        (fun t _ => mul_comm _ _) measurableSet_Ioi
    have hnn_half : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t : ℝ => t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) _) (le_of_lt (Real.exp_pos _))
    have hγhalf_eq : ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t) =
        Real.Gamma ((n : ℝ) / 2) := by
      rw [Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (n : ℝ) / 2)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_half hnn_half,
      hγhalf_eq, ← ENNReal.ofReal_mul hnn_pi]
  have hlin_inv :
      ∫⁻ u : Fin n → ℝ, ENNReal.ofReal ((1 + ∑ i : Fin n, (u i) ^ 2) ^ n)⁻¹ =
      ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) / Real.Gamma (n : ℝ)) := by
    rw [hstep1, hswap, MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner, houter,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hγn_pos))]
    congr 1
    ring
  have hlin_full :
      ∫⁻ u : Fin n → ℝ, ENNReal.ofReal ((2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n) =
      ENNReal.ofReal (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) / Real.Gamma (n : ℝ)) := by
    have hrew : ∀ u : Fin n → ℝ,
        ENNReal.ofReal ((2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n) =
        ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal ((1 + ∑ i : Fin n, (u i) ^ 2) ^ n)⁻¹ := by
      intro u
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow, div_eq_mul_inv]
    simp_rw [hrew]
    rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlin_inv,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hmeas_g : AEStronglyMeasurable (fun u : Fin n → ℝ => (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n)
      volume := by
    refine Continuous.aestronglyMeasurable ?_
    exact (continuous_const.div
      (continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))
      (fun u => ne_of_gt (stereoParam_denom_pos n u))).pow n
  have hnn_g : 0 ≤ᵐ[volume] fun u : Fin n → ℝ => (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n :=
    Filter.Eventually.of_forall fun u =>
      pow_nonneg (div_nonneg (by norm_num) (le_of_lt (stereoParam_denom_pos n u))) n
  have hint_val :
      ∫ u : Fin n → ℝ, (2 / (1 + ∑ i : Fin n, (u i) ^ 2)) ^ n =
      2 ^ n * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) / Real.Gamma (n : ℝ) := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn_g hmeas_g, hlin_full,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hint_val]
  unfold sphereSurfaceArea
  have hdup := Real.Gamma_mul_Gamma_add_half ((n : ℝ) / 2)
  have h2s : 2 * ((n : ℝ) / 2) = (n : ℝ) := by ring
  have hhalf : (n : ℝ) / 2 + 1 / 2 = ((n : ℝ) + 1) / 2 := by ring
  rw [h2s, hhalf] at hdup
  have hγsucc_pos : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hγsucc_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := ne_of_gt hγsucc_pos
  have hpi_pow : Real.pi ^ (((n : ℝ) + 1) / 2) = Real.pi ^ ((n : ℝ) / 2) * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  have h2pow : (2 : ℝ) ^ n * (2 : ℝ) ^ (1 - (n : ℝ)) = 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
    exact Real.rpow_one 2
  rw [hpi_pow, div_eq_div_iff hγn_ne hγsucc_ne]
  calc 2 ^ n * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) + 1) / 2)
      = 2 ^ n * Real.pi ^ ((n : ℝ) / 2) *
          (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) := by ring
    _ = 2 ^ n * Real.pi ^ ((n : ℝ) / 2) *
          (Real.Gamma (n : ℝ) * (2 : ℝ) ^ (1 - (n : ℝ)) * Real.sqrt Real.pi) := by rw [hdup]
    _ = (2 ^ n * (2 : ℝ) ^ (1 - (n : ℝ))) *
          (Real.pi ^ ((n : ℝ) / 2) * Real.sqrt Real.pi) * Real.Gamma (n : ℝ) := by ring
    _ = 2 * (Real.pi ^ ((n : ℝ) / 2) * Real.sqrt Real.pi) * Real.Gamma (n : ℝ) := by rw [h2pow]

/-! ### Section 4: `n = 1` Winding-Number Specialization -/

private lemma winding_sphereVolPullback (k : ℤ) (t : ℝ) :
    sphereVolPullback 1
      (fun u : Fin 1 → ℝ =>
        ![Real.cos (2 * Real.pi * (k : ℝ) * u 0),
          Real.sin (2 * Real.pi * (k : ℝ) * u 0)])
      (fun _ => t) = 2 * Real.pi * (k : ℝ) := by
  set c := 2 * Real.pi * (k : ℝ)
  let f : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun u => ![Real.cos (c * u 0), Real.sin (c * u 0)]
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)
  have hproj : HasFDerivAt (fun u : Fin 1 → ℝ => u 0) p0 (fun _ => t) := p0.hasFDerivAt
  have hlin : HasFDerivAt (fun u : Fin 1 → ℝ => c * u 0) (c • p0) (fun _ => t) :=
    hproj.const_mul c
  have hcos : HasFDerivAt (fun u : Fin 1 → ℝ => Real.cos (c * u 0))
      ((- Real.sin (c * t)) • (c • p0)) (fun _ => t) := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_cos (c * t)).comp_hasFDerivAt (fun _ => t) hlin
  have hsin : HasFDerivAt (fun u : Fin 1 → ℝ => Real.sin (c * u 0))
      ((Real.cos (c * t)) • (c • p0)) (fun _ => t) := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sin (c * t)).comp_hasFDerivAt (fun _ => t) hlin
  have hf : HasFDerivAt f
      (ContinuousLinearMap.pi fun idx : Fin 2 =>
        Fin.cases ((- Real.sin (c * t)) • (c • p0))
          (fun j : Fin 1 =>
            Fin.cases ((Real.cos (c * t)) • (c • p0)) (fun x => x.elim0) j) idx) (fun _ => t) := by
    refine hasFDerivAt_pi.mpr fun idx => ?_
    refine Fin.cases hcos (fun j => Fin.cases hsin (fun x => x.elim0) j) idx
  have hfd : fderiv ℝ f (fun _ => t) (Pi.single 0 1) =
      ![- Real.sin (c * t) * c, Real.cos (c * t) * c] := by
    rw [hf.fderiv]
    ext idx
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun x => x.elim0) j) idx
    · simp only [ContinuousLinearMap.pi_apply, Fin.cases_zero]
      simp [p0, mul_comm]
    · simp only [ContinuousLinearMap.pi_apply, Fin.cases_succ, Fin.cases_zero]
      simp [p0, mul_comm]
  change Matrix.det (Fin.cons (f (fun _ => t)) (fun j : Fin 1 => fderiv ℝ f (fun _ => t) (Pi.single j 1))) = c
  have hM : Fin.cons (f (fun _ => t)) (fun j : Fin 1 => fderiv ℝ f (fun _ => t) (Pi.single j 1)) =
      !![Real.cos (c * t), Real.sin (c * t); - Real.sin (c * t) * c, Real.cos (c * t) * c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, hfd]
  rw [hM, Matrix.det_fin_two_of]
  have hpyth := Real.cos_sq_add_sin_sq (c * t)
  linear_combination c * hpyth

end OMA.S_mo_408548

theorem OMA.solution : type_of% @OMA.S_mo_408548.main := by
  constructor
  · intro n hn
    refine ⟨OMA.S_mo_408548.pseudoscalarInv n, OMA.S_mo_408548.pseudoscalarInv_mul n,
      OMA.S_mo_408548.mul_pseudoscalarInv n, ?_, ?_⟩
    · intro f p hsph hf
      refine ⟨?_, ?_, OMA.S_mo_408548.cliffordHopfForm_identity n f p hsph hf⟩
      · rw [neg_mul, OMA.S_mo_408548.ι_sq_neg_one n (hsph p), neg_neg]
      · rw [mul_neg, OMA.S_mo_408548.ι_sq_neg_one n (hsph p), neg_neg]
    · simp_rw [OMA.S_mo_408548.sphereVolPullback_stereoParam, MeasureTheory.integral_div,
        OMA.S_mo_408548.integral_stereoParam_eq_sphereSurfaceArea n hn]
      have hvol_pos : 0 < OMA.S_mo_408548.sphereSurfaceArea n := by
        unfold OMA.S_mo_408548.sphereSurfaceArea
        have hγ : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
        have hpi : 0 < Real.pi ^ (((n : ℝ) + 1) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
        positivity
      exact div_self (ne_of_gt hvol_pos)
  · intro k
    simp_rw [OMA.S_mo_408548.winding_sphereVolPullback]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
