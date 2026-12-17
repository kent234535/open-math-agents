import OMAStatements.S_mo_458630

open OMA.S_mo_458630

private local instance {K : Type*} [AddCommMonoid K] : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
private local instance {K : Type*} [AddCommMonoid K] : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
private local instance {K : Type*} [CommRing K] : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
private local instance {K : Type*} [CommRing K] : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

/-! ### Part 0: Elementary algebraic and `finSum` lemmas -/

private lemma g_neg_add {G : Type*} [AddCommGroup G] (a b : G) : -(a + b) = -a + -b := by
  have h : (-a + -b) + (a + b) = 0 := by
    have : (-a + -b) + (a + b) = (-a + a) + (-b + b) := by ac_rfl
    rw [this, neg_add_cancel, neg_add_cancel, add_zero]
  exact (eq_neg_of_add_eq_zero_left h).symm

private lemma g_sub_eq_iff {G : Type*} [AddCommGroup G] {a b c : G} :
    a - b = c ↔ a = c + b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    simpa only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] using this
  · intro h
    rw [h, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

private lemma g_sub_zero {G : Type*} [AddCommGroup G] (a : G) : a - 0 = a :=
  g_sub_eq_iff.mpr (add_zero a).symm

private lemma g_add_left_cancel {G : Type*} [AddCommGroup G] {a b c : G}
    (h : a + b = a + c) : b = c := by
  have := congrArg (-a + ·) h
  simpa only [← add_assoc, neg_add_cancel, zero_add] using this

private lemma k_inv_mul_cancel {K : Type*} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, Field.mul_inv_cancel a ha]

private lemma k_mul_eq_zero {K : Type*} [Field K] {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have := congrArg (a⁻¹ * ·) h
    simpa only [← mul_assoc, k_inv_mul_cancel ha, one_mul, mul_zero] using this

private lemma finSum_zero {K : Type*} [AddCommMonoid K] :
    ∀ {n : ℕ}, finSum (fun _ : Fin n => (0 : K)) = 0
  | 0 => rfl
  | _ + 1 => by simp [finSum, finSum_zero]

private lemma finSum_congr {K : Type*} [AddCommMonoid K] :
    ∀ {n : ℕ} {f g : Fin n → K}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [finSum]
    rw [finSum_congr (fun i => h i.castSucc), h (Fin.last _)]

private lemma finSum_eq_zero {K : Type*} [AddCommMonoid K] {n : ℕ} {f : Fin n → K}
    (h : ∀ i, f i = 0) : finSum f = 0 := by
  rw [finSum_congr h, finSum_zero]

private lemma finSum_add {K : Type*} [AddCommMonoid K] :
    ∀ {n : ℕ} (f g : Fin n → K),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => by simp [finSum]
  | _ + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ac_rfl

private lemma finSum_single {K : Type*} [AddCommMonoid K] :
    ∀ {n : ℕ} (j : Fin n) (f : Fin n → K),
      (∀ i, i ≠ j → f i = 0) → finSum f = f j
  | 0, j, _, _ => j.elim0
  | n + 1, j, f, hf => by
    induction j using Fin.lastCases with
    | last =>
      simp only [finSum]
      have h0 : finSum (fun i : Fin n => f i.castSucc) = 0 :=
        finSum_eq_zero fun i => hf i.castSucc (fun hc => by
          have hi := i.isLt
          have hv := congrArg Fin.val hc
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega)
      rw [h0, zero_add]
    | cast k =>
      simp only [finSum]
      have hlast : f (Fin.last n) = 0 := hf (Fin.last n) (fun hc => by
        have hk := k.isLt
        have hv := congrArg Fin.val hc
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega)
      rw [hlast, add_zero]
      exact finSum_single k (fun i => f i.castSucc) (fun i hik =>
        hf i.castSucc (fun hc => hik (Fin.ext (by
          have hv := congrArg Fin.val hc
          simpa only [Fin.val_castSucc] using hv))))

/-! ### Part 1: Casimir centrality in arbitrary `sl₂(K)`-representations -/

private lemma vs_smul_zero_right {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) (a : K) : smul a 0 = 0 := by
  have h : smul a 0 + smul a 0 = smul a 0 + 0 := by
    rw [← hvs.1, add_zero, add_zero]
  exact g_add_left_cancel h

private lemma vs_smul_zero_left {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) (x : V) : smul 0 x = 0 := by
  have h : smul 0 x + smul 0 x = smul 0 x + 0 := by
    rw [← hvs.2.1, add_zero, add_zero]
  exact g_add_left_cancel h

private lemma vs_smul_neg_left {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) (a : K) (x : V) : smul (-a) x = -smul a x := by
  have h : smul (-a) x + smul a x = 0 := by
    rw [← hvs.2.1, neg_add_cancel, vs_smul_zero_left hvs]
  exact eq_neg_of_add_eq_zero_left h

private lemma vs_smul_neg_right {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) (a : K) (x : V) : smul a (-x) = -smul a x := by
  have h : smul a (-x) + smul a x = 0 := by
    rw [← hvs.1, neg_add_cancel, vs_smul_zero_right hvs]
  exact eq_neg_of_add_eq_zero_left h

private lemma vs_smul_sub_right {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) (a : K) (x y : V) :
    smul a (x - y) = smul a x - smul a y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hvs.1, vs_smul_neg_right hvs]

private lemma lin_zero {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    {T : V → V} (hT : IsLinear smul T) : T 0 = 0 := by
  have h : T 0 + T 0 = T 0 + 0 := by rw [← hT.1, add_zero, add_zero]
  exact g_add_left_cancel h

private lemma lin_neg {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    {T : V → V} (hT : IsLinear smul T) (x : V) : T (-x) = -T x := by
  have h : T (-x) + T x = 0 := by rw [← hT.1, neg_add_cancel, lin_zero hT]
  exact eq_neg_of_add_eq_zero_left h

private lemma lin_sub {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    {T : V → V} (hT : IsLinear smul T) (x y : V) : T (x - y) = T x - T y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hT.1, lin_neg hT]

private lemma casimir_linear {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) {E F H : V → V} (hrep : IsSl2Rep smul E F H) :
    IsLinear smul (casimir smul E F H) := by
  rcases hrep with ⟨hE, hF, hH, _, _, _⟩
  refine ⟨fun x y => ?_, fun a x => ?_⟩
  · unfold casimir
    rw [hH.1, hH.1, hE.1, hF.1, hvs.1, hvs.1]
    ac_rfl
  · unfold casimir
    rw [hH.2, hH.2, hE.2, hF.2, hvs.1, hvs.1,
        ← hvs.2.2.1, ← hvs.2.2.1, mul_comm 2 a, mul_comm 4 a,
        hvs.2.2.1, hvs.2.2.1]

private lemma casimir_comm_E {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) {E F H : V → V} (hrep : IsSl2Rep smul E F H) (v : V) :
    casimir smul E F H (E v) = E (casimir smul E F H v) := by
  rcases hrep with ⟨hE, hF, hH, hHE, _, hEF⟩
  have hHE' : ∀ x, H (E x) = E (H x) + smul 2 (E x) := fun x => (g_sub_eq_iff.mp (hHE x)).trans (add_comm _ _)
  have hEF' : ∀ x, E (F x) = F (E x) + H x := fun x => (g_sub_eq_iff.mp (hEF x)).trans (add_comm _ _)
  have h22 : (2 : K) + 2 = 4 := by
    change ((2 : ℕ) : K) + ((2 : ℕ) : K) = ((4 : ℕ) : K)
    rw [← Nat.cast_add]
  have h44 : (4 : K) + 4 = 8 := by
    change ((4 : ℕ) : K) + ((4 : ℕ) : K) = ((8 : ℕ) : K)
    rw [← Nat.cast_add]
  have h2_2 : (2 : K) * 2 = 4 := by rw [two_mul, h22]
  have h4_2 : (4 : K) * 2 = 8 := by rw [mul_comm, two_mul, h44]
  have hH2E : H (H (E v)) = E (H (H v)) + smul 4 (E (H v)) + smul 4 (E v) := by
    rw [hHE' v, hH.1, hHE' (H v), hH.2, hHE' v, hvs.1, ← hvs.2.2.1, h2_2]
    have : (E (H (H v)) + smul 2 (E (H v))) + (smul 2 (E (H v)) + smul 4 (E v)) =
        E (H (H v)) + (smul 2 (E (H v)) + smul 2 (E (H v))) + smul 4 (E v) := by ac_rfl
    rw [this, ← hvs.2.1, h22]
  have h2HE : smul 2 (H (E v)) = smul 2 (E (H v)) + smul 4 (E v) := by
    rw [hHE' v, hvs.1, ← hvs.2.2.1, h2_2]
  have h4EFE : smul 4 (E (F (E v))) = smul 4 (F (E (E v))) + smul 4 (E (H v)) + smul 8 (E v) := by
    rw [hEF' (E v), hHE' v, hvs.1, hvs.1, ← hvs.2.2.1, h4_2, add_assoc]
  unfold casimir
  rw [hH2E, h2HE, hE.1, hE.1, hE.2, hE.2, h4EFE]
  have hL : (E (H (H v)) + smul 4 (E (H v)) + smul 4 (E v)) + (smul 2 (E (H v)) + smul 4 (E v)) +
      smul 4 (F (E (E v))) =
      E (H (H v)) + (smul 2 (E (H v)) + smul 4 (E (H v))) +
      (smul 4 (E v) + smul 4 (E v)) + smul 4 (F (E (E v))) := by ac_rfl
  have hR : E (H (H v)) + smul 2 (E (H v)) + (smul 4 (F (E (E v))) + smul 4 (E (H v)) + smul 8 (E v)) =
      E (H (H v)) + (smul 2 (E (H v)) + smul 4 (E (H v))) +
      smul 8 (E v) + smul 4 (F (E (E v))) := by ac_rfl
  rw [hL, hR, ← hvs.2.1, ← hvs.2.1, h44]

private lemma casimir_comm_F {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) {E F H : V → V} (hrep : IsSl2Rep smul E F H) (v : V) :
    casimir smul E F H (F v) = F (casimir smul E F H v) := by
  rcases hrep with ⟨hE, hF, hH, _, hHF, hEF⟩
  have hHF' : ∀ x, H (F x) = F (H x) + smul (-2) (F x) := fun x => (g_sub_eq_iff.mp (hHF x)).trans (add_comm _ _)
  have hEF' : ∀ x, E (F x) = F (E x) + H x := fun x => (g_sub_eq_iff.mp (hEF x)).trans (add_comm _ _)
  have h22 : (2 : K) + 2 = 4 := by
    change ((2 : ℕ) : K) + ((2 : ℕ) : K) = ((4 : ℕ) : K)
    rw [← Nat.cast_add]
  have hm2m2 : (-2 : K) + (-2) = -4 := by rw [← g_neg_add, h22]
  have hm2_m2 : (-2 : K) * (-2) = 4 := by rw [neg_mul, mul_neg, neg_neg, two_mul, h22]
  have h2_m2 : (2 : K) * (-2) = -4 := by rw [mul_neg, two_mul, h22]
  have hH2F : H (H (F v)) = F (H (H v)) + smul (-4) (F (H v)) + smul 4 (F v) := by
    rw [hHF' v, hH.1, hHF' (H v), hH.2, hHF' v, hvs.1, ← hvs.2.2.1, hm2_m2]
    have : (F (H (H v)) + smul (-2) (F (H v))) + (smul (-2) (F (H v)) + smul 4 (F v)) =
        F (H (H v)) + (smul (-2) (F (H v)) + smul (-2) (F (H v))) + smul 4 (F v) := by ac_rfl
    rw [this, ← hvs.2.1, hm2m2]
  have h2HF : smul 2 (H (F v)) = smul 2 (F (H v)) + smul (-4) (F v) := by
    rw [hHF' v, hvs.1, ← hvs.2.2.1, h2_m2]
  have h4FEF : smul 4 (F (E (F v))) = smul 4 (F (F (E v))) + smul 4 (F (H v)) := by
    rw [hEF' v, hF.1, hvs.1]
  unfold casimir
  rw [hH2F, h2HF, h4FEF, hF.1, hF.1, hF.2, hF.2]
  have hL : (F (H (H v)) + smul (-4) (F (H v)) + smul 4 (F v)) +
      (smul 2 (F (H v)) + smul (-4) (F v)) + (smul 4 (F (F (E v))) + smul 4 (F (H v))) =
      F (H (H v)) + smul 2 (F (H v)) + smul 4 (F (F (E v))) +
      (smul (-4) (F (H v)) + smul 4 (F (H v))) + (smul 4 (F v) + smul (-4) (F v)) := by ac_rfl
  rw [hL, ← hvs.2.1, ← hvs.2.1, neg_add_cancel, add_neg_cancel,
      vs_smul_zero_left hvs, vs_smul_zero_left hvs, add_zero, add_zero]

private lemma casimir_comm_H {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) {E F H : V → V} (hrep : IsSl2Rep smul E F H) (v : V) :
    casimir smul E F H (H v) = H (casimir smul E F H v) := by
  rcases hrep with ⟨hE, hF, hH, hHE, hHF, _⟩
  have hHE' : ∀ x, H (E x) = E (H x) + smul 2 (E x) := fun x => (g_sub_eq_iff.mp (hHE x)).trans (add_comm _ _)
  have hHF' : ∀ x, H (F x) = F (H x) + smul (-2) (F x) := fun x => (g_sub_eq_iff.mp (hHF x)).trans (add_comm _ _)
  have hHFE : H (F (E v)) = F (E (H v)) := by
    rw [hHF' (E v), hHE' v, hF.1, hF.2, add_assoc, ← hvs.2.1, add_neg_cancel,
        vs_smul_zero_left hvs, add_zero]
  unfold casimir
  rw [hH.1, hH.1, hH.2, hH.2, hHFE]

private lemma polyEvalOp_linear_comm {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) {T : V → V} (hT : IsLinear smul T)
    (P : List K) :
    IsLinear smul (polyEvalOp smul P T) ∧
    ∀ {S : V → V}, IsLinear smul S → (∀ v, T (S v) = S (T v)) →
      ∀ v, polyEvalOp smul P T (S v) = S (polyEvalOp smul P T v) := by
  induction P with
  | nil =>
    refine ⟨⟨fun _ _ => by simp [polyEvalOp], fun a _ => by simp [polyEvalOp, vs_smul_zero_right hvs]⟩,
      fun hS _ _ => by simp [polyEvalOp, lin_zero hS]⟩
  | cons a rest ih =>
    rcases ih with ⟨hlin, hcomm⟩
    refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, fun hS hTS v => ?_⟩
    · simp only [polyEvalOp]
      rw [hvs.1, hlin.1, hT.1]
      ac_rfl
    · simp only [polyEvalOp]
      rw [hlin.2, hT.2, hvs.1, ← hvs.2.2.1, mul_comm a c, hvs.2.2.1]
    · simp only [polyEvalOp]
      rw [hS.1, hS.2, hcomm hS hTS v, hTS]

/-! ### Part 2: Generalized central character direct sum decomposition -/

private lemma opPow_linear {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    {T : V → V} (hT : IsLinear smul T) : ∀ n, IsLinear smul (opPow T n)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | n + 1 =>
    let ih := opPow_linear hT n
    ⟨fun x y => by simp only [opPow, ih.1, hT.1],
     fun a x => by simp only [opPow, ih.2, hT.2]⟩

private lemma opPow_comm {V : Type*} {T S : V → V} (h : ∀ v, T (S v) = S (T v)) :
    ∀ n v, opPow T n (S v) = S (opPow T n v)
  | 0, _ => rfl
  | n + 1, v => by simp only [opPow, opPow_comm h n v, h]

private lemma bezout_left {K V : Type*} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hvs : IsVectorSpace smul) {U W A₀ B₀ : V → V}
    (hU : IsLinear smul U) (hW : IsLinear smul W)
    (hA₀ : IsLinear smul A₀) (hB₀ : IsLinear smul B₀)
    (hUW : ∀ v, U (W v) = W (U v))
    (hA₀U : ∀ v, A₀ (U v) = U (A₀ v)) (hA₀W : ∀ v, A₀ (W v) = W (A₀ v))
    (hB₀U : ∀ v, B₀ (U v) = U (B₀ v)) (hB₀W : ∀ v, B₀ (W v) = W (B₀ v))
    (hbez : ∀ v, A₀ (U v) + B₀ (W v) = v) :
    ∀ a : ℕ, ∃ A B : V → V,
      IsLinear smul A ∧ IsLinear smul B ∧
      (∀ v, A (U v) = U (A v)) ∧ (∀ v, A (W v) = W (A v)) ∧
      (∀ v, B (U v) = U (B v)) ∧ (∀ v, B (W v) = W (B v)) ∧
      (∀ v, A (opPow U a v) + B (W v) = v)
  | 0 =>
    ⟨id, fun _ => 0,
     ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
     ⟨fun _ _ => by simp, fun a _ => by simp [vs_smul_zero_right hvs]⟩,
     fun _ => rfl, fun _ => rfl,
     fun _ => (lin_zero hU).symm, fun _ => (lin_zero hW).symm,
     fun v => by simp [opPow]⟩
  | a + 1 => by
    rcases bezout_left hvs hU hW hA₀ hB₀ hUW hA₀U hA₀W hB₀U hB₀W hbez a with
      ⟨A, B, hA, hB, hAU, hAW, hBU, hBW, hAB⟩
    let A' : V → V := fun v => A (A₀ v)
    let B' : V → V := fun v => A (opPow U a (B₀ v)) + B v
    refine ⟨A', B',
      ⟨fun x y => by simp only [A', hA₀.1, hA.1], fun c x => by simp only [A', hA₀.2, hA.2]⟩,
      ⟨fun x y => by
          simp only [B', hB₀.1, (opPow_linear hU a).1, hA.1, hB.1]
          ac_rfl,
       fun c x => by
          simp only [B', hB₀.2, (opPow_linear hU a).2, hA.2, hB.2, hvs.1]⟩,
      fun v => by simp only [A', hA₀U, hAU],
      fun v => by simp only [A', hA₀W, hAW],
      fun v => by simp only [B', hU.1, hB₀U, opPow_comm (fun _ => rfl) a, hAU, hBU],
      fun v => by simp only [B', hW.1, hB₀W, opPow_comm hUW a, hAW, hBW],
      fun v => ?_⟩
    simp only [A', B', opPow]
    rw [← opPow_comm (T := U) (S := U) (fun _ => rfl) a, ← opPow_comm (fun x => (hA₀U x).symm) a,
        ← add_assoc, ← hA.1, ← (opPow_linear hU a).1, hbez v, hAB v]

private lemma generalized_central_decomp {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) {E F H : V → V} (hrep : IsSl2Rep smul E F H)
    (c₁ c₂ : K) (hc : c₁ ≠ c₂) (a b : ℕ)
    (hann : ∀ v, opPow (fun x => casimir smul E F H x - smul c₁ x) a
        (opPow (fun x => casimir smul E F H x - smul c₂ x) b v) = 0) :
    let T₁ := fun v => casimir smul E F H v - smul c₁ v
    let T₂ := fun v => casimir smul E F H v - smul c₂ v
    (∀ v, opPow T₁ a v = 0 →
      opPow T₁ a (E v) = 0 ∧ opPow T₁ a (F v) = 0 ∧ opPow T₁ a (H v) = 0) ∧
    (∀ v, opPow T₂ b v = 0 →
      opPow T₂ b (E v) = 0 ∧ opPow T₂ b (F v) = 0 ∧ opPow T₂ b (H v) = 0) ∧
    (∀ v, ∃ v₁ v₂, opPow T₁ a v₁ = 0 ∧ opPow T₂ b v₂ = 0 ∧ v = v₁ + v₂ ∧
      ∀ w₁ w₂, opPow T₁ a w₁ = 0 → opPow T₂ b w₂ = 0 → v = w₁ + w₂ →
        w₁ = v₁ ∧ w₂ = v₂) := by
  intro T₁ T₂
  have hΩ := casimir_linear hvs hrep
  have hΩE := casimir_comm_E hvs hrep
  have hΩF := casimir_comm_F hvs hrep
  have hΩH := casimir_comm_H hvs hrep
  have hTlin : ∀ c : K, IsLinear smul (fun v => casimir smul E F H v - smul c v) := fun c =>
    ⟨fun x y => by
      simp only [hΩ.1, hvs.1, sub_eq_add_neg, g_neg_add]
      ac_rfl,
     fun r x => by
      simp only [hΩ.2, vs_smul_sub_right hvs, ← hvs.2.2.1, mul_comm c r]⟩
  have hTcomm : ∀ (c : K) (S : V → V), IsLinear smul S →
      (∀ v, casimir smul E F H (S v) = S (casimir smul E F H v)) →
      ∀ v, (casimir smul E F H (S v) - smul c (S v)) = S (casimir smul E F H v - smul c v) := by
    intro c S hS hΩS v
    rw [lin_sub hS, hS.2, hΩS]
  have hT₁ := hTlin c₁
  have hT₂ := hTlin c₂
  have hT₁T₂ : ∀ v, T₁ (T₂ v) = T₂ (T₁ v) := fun v =>
    hTcomm c₁ T₂ hT₂ (fun x => (hTcomm c₂ (casimir smul E F H) hΩ (fun _ => rfl) x).symm) v
  have hinv1 : ∀ v, opPow T₁ a v = 0 →
      opPow T₁ a (E v) = 0 ∧ opPow T₁ a (F v) = 0 ∧ opPow T₁ a (H v) = 0 := by
    intro v hv
    refine ⟨?_, ?_, ?_⟩
    · rw [opPow_comm (hTcomm c₁ E hrep.1 hΩE), hv, lin_zero hrep.1]
    · rw [opPow_comm (hTcomm c₁ F hrep.2.1 hΩF), hv, lin_zero hrep.2.1]
    · rw [opPow_comm (hTcomm c₁ H hrep.2.2.1 hΩH), hv, lin_zero hrep.2.2.1]
  have hinv2 : ∀ v, opPow T₂ b v = 0 →
      opPow T₂ b (E v) = 0 ∧ opPow T₂ b (F v) = 0 ∧ opPow T₂ b (H v) = 0 := by
    intro v hv
    refine ⟨?_, ?_, ?_⟩
    · rw [opPow_comm (hTcomm c₂ E hrep.1 hΩE), hv, lin_zero hrep.1]
    · rw [opPow_comm (hTcomm c₂ F hrep.2.1 hΩF), hv, lin_zero hrep.2.1]
    · rw [opPow_comm (hTcomm c₂ H hrep.2.2.1 hΩH), hv, lin_zero hrep.2.2.1]
  refine ⟨hinv1, hinv2, fun v => ?_⟩
  have hdiff : c₁ - c₂ ≠ 0 := fun h => hc (by
    have := g_sub_eq_iff.mp h
    simpa only [zero_add] using this)
  let α : K := (c₁ - c₂)⁻¹
  let A₀ : V → V := fun x => smul (-α) x
  let B₀ : V → V := fun x => smul α x
  have hA₀ : IsLinear smul A₀ :=
    ⟨fun x y => hvs.1 (-α) x y, fun r x => by simp only [A₀, ← hvs.2.2.1, mul_comm (-α) r]⟩
  have hB₀ : IsLinear smul B₀ :=
    ⟨fun x y => hvs.1 α x y, fun r x => by simp only [B₀, ← hvs.2.2.1, mul_comm α r]⟩
  have hbez0 : ∀ x, A₀ (T₁ x) + B₀ (T₂ x) = x := by
    intro x
    dsimp only [A₀, B₀, T₁, T₂]
    rw [vs_smul_neg_left hvs, vs_smul_sub_right hvs, vs_smul_sub_right hvs,
        sub_eq_add_neg, sub_eq_add_neg, g_neg_add, neg_neg]
    have hrearr : -(smul α (casimir smul E F H x)) + smul α (smul c₁ x) +
        (smul α (casimir smul E F H x) + -(smul α (smul c₂ x))) =
        (-(smul α (casimir smul E F H x)) + smul α (casimir smul E F H x)) +
        (smul α (smul c₁ x) + -(smul α (smul c₂ x))) := by ac_rfl
    rw [hrearr, neg_add_cancel, zero_add, ← vs_smul_neg_left hvs, ← hvs.2.2.1, ← hvs.2.2.1,
        ← hvs.2.1, neg_mul, ← mul_neg, ← mul_add, ← sub_eq_add_neg, k_inv_mul_cancel hdiff,
        hvs.2.2.2]
  rcases bezout_left hvs hT₁ hT₂ hA₀ hB₀ hT₁T₂
      (fun x => (hT₁.2 (-α) x).symm) (fun x => (hT₂.2 (-α) x).symm)
      (fun x => (hT₁.2 α x).symm) (fun x => (hT₂.2 α x).symm)
      hbez0 a with ⟨A₁, B₁, hA₁, hB₁, hA₁T₁, hA₁T₂, hB₁T₁, hB₁T₂, hbez1⟩
  have hT₁a := opPow_linear hT₁ a
  have hT₂T₁a : ∀ x, T₂ (opPow T₁ a x) = opPow T₁ a (T₂ x) :=
    fun x => (opPow_comm hT₁T₂ a x).symm
  have hbez1' : ∀ x, B₁ (T₂ x) + A₁ (opPow T₁ a x) = x := fun x => by
    rw [add_comm]; exact hbez1 x
  rcases bezout_left hvs hT₂ hT₁a hB₁ hA₁ hT₂T₁a
      hB₁T₂ (fun x => (opPow_comm (fun y => (hB₁T₁ y).symm) a x).symm)
      hA₁T₂ (fun x => (opPow_comm (fun y => (hA₁T₁ y).symm) a x).symm)
      hbez1' b with ⟨B, A, hB, hA, hBT₂, hBT₁a, hAT₂, hAT₁a, hbez2⟩
  let v₁ := B (opPow T₂ b v)
  let v₂ := A (opPow T₁ a v)
  have hv₁ : opPow T₁ a v₁ = 0 := by
    change opPow T₁ a (B (opPow T₂ b v)) = 0
    rw [← hBT₁a, hann v, lin_zero hB]
  have hv₂ : opPow T₂ b v₂ = 0 := by
    change opPow T₂ b (A (opPow T₁ a v)) = 0
    rw [opPow_comm (fun x => (hAT₂ x).symm) b, opPow_comm hT₂T₁a b, hann v, lin_zero hA]
  have hvsum : v = v₁ + v₂ := (hbez2 v).symm
  refine ⟨v₁, v₂, hv₁, hv₂, hvsum, fun w₁ w₂ hw₁ hw₂ hwsum => ?_⟩
  have hw₁_eq : w₁ = v₁ := by
    have h1 : B (opPow T₂ b v) = B (opPow T₂ b w₁) + B (opPow T₂ b w₂) := by
      rw [hwsum, (opPow_linear hT₂ b).1, hB.1]
    have h2 : B (opPow T₂ b w₂) = 0 := by rw [hw₂, lin_zero hB]
    have h3 : B (opPow T₂ b w₁) = w₁ := by
      have := hbez2 w₁
      rw [hw₁, lin_zero hA, add_zero] at this
      exact this
    rw [h2, add_zero, h3] at h1
    exact h1.symm
  refine ⟨hw₁_eq, ?_⟩
  rw [hw₁_eq] at hwsum
  exact g_add_left_cancel (hwsum.symm.trans hvsum)

/-! ### Part 3: Universal Verma module `M_univ` over the positive-dimension fiber `𝔸¹` -/

private lemma polyMulT_succ {K : Type*} [Field K] (p : ℕ → K) (k : ℕ) :
    polyMulT p (k + 1) = p k := rfl

private lemma univF_succ {K : Type*} [Field K] (u : ℕ → ℕ → K) (n k : ℕ) :
    univF u (n + 1) k = u n k := rfl

private lemma univ_sl2_rep {K : Type*} [Field K] :
    IsUnivElem (K := K) univV0 ∧
    (∀ u : ℕ → ℕ → K, IsUnivElem u →
      IsUnivElem (univE u) ∧ IsUnivElem (univF u) ∧ IsUnivElem (univH u)) ∧
    (∀ (u : ℕ → ℕ → K) n k, univH (univE u) n k - univE (univH u) n k = (2 : K) * univE u n k) ∧
    (∀ (u : ℕ → ℕ → K) n k, univH (univF u) n k - univF (univH u) n k = (-2 : K) * univF u n k) ∧
    (∀ (u : ℕ → ℕ → K) n k, univE (univF u) n k - univF (univE u) n k = univH u n k) := by
  have hV0 : IsUnivElem (K := K) univV0 := by
    refine ⟨⟨1, fun n hn k => ?_⟩, fun _ => ⟨1, fun k hk => ?_⟩⟩
    · have : n ≠ 0 := by omega
      simp [univV0, this]
    · have : k ≠ 0 := by omega
      simp [univV0, this]
  have hpres : ∀ u : ℕ → ℕ → K, IsUnivElem u →
      IsUnivElem (univE u) ∧ IsUnivElem (univF u) ∧ IsUnivElem (univH u) := by
    rintro u ⟨⟨N, hN⟩, hD⟩
    refine ⟨⟨⟨N, fun n hn k => ?_⟩, fun n => ?_⟩,
            ⟨⟨N + 1, fun n hn k => ?_⟩, fun n => ?_⟩,
            ⟨⟨N, fun n hn k => ?_⟩, fun n => ?_⟩⟩
    · have h1 : u (n + 1) k = 0 := hN (n + 1) (by omega) k
      have h2 : polyMulT (u (n + 1)) k = 0 := by
        cases k with
        | zero => rfl
        | succ k' => exact hN (n + 1) (by omega) k'
      simp [univE, h1, h2]
    · rcases hD (n + 1) with ⟨d, hd⟩
      refine ⟨d + 1, fun k hk => ?_⟩
      cases k with
      | zero => omega
      | succ k' =>
        simp [univE, polyMulT, hd k' (by omega), hd (k' + 1) (by omega)]
    · cases n with
      | zero => rfl
      | succ n' => exact hN n' (by omega) k
    · cases n with
      | zero => exact ⟨0, fun _ _ => rfl⟩
      | succ n' => exact hD n'
    · have h1 : u n k = 0 := hN n hn k
      have h2 : polyMulT (u n) k = 0 := by
        cases k with
        | zero => rfl
        | succ k' => exact hN n hn k'
      simp [univH, h1, h2]
    · rcases hD n with ⟨d, hd⟩
      refine ⟨d + 1, fun k hk => ?_⟩
      cases k with
      | zero => omega
      | succ k' =>
        simp [univH, polyMulT, hd k' (by omega), hd (k' + 1) (by omega)]
  have hHE : ∀ (u : ℕ → ℕ → K) n k,
      univH (univE u) n k - univE (univH u) n k = (2 : K) * univE u n k := by
    intro u n k
    have hnat : ((n + 1 : ℕ) : K) = (n : K) + 1 := Nat.cast_succ n
    have h2 : ∀ (s t p0 p1 p2 : K),
        (s * (p2 - t * p1) - 2 * t * (s * (p1 - t * p0))) -
        s * ((p2 - 2 * (t + 1) * p1) - t * (p1 - 2 * (t + 1) * p0)) =
        2 * (s * (p1 - t * p0)) := by
      intro s t p0 p1 p2
      simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, g_neg_add, neg_neg, mul_one]
      have hmid :
          (s * p2 + -(s * (t * p1)) + (-(2 * t * (s * p1)) + 2 * t * (s * (t * p0)))) +
          (-(s * p2) + (s * (2 * t * p1) + s * (2 * p1)) +
           (s * (t * p1) + (-(s * (t * (2 * t * p0))) + -(s * (t * (2 * p0)))))) =
          (s * p2 + -(s * p2)) +
          (-(s * (t * p1)) + s * (t * p1)) +
          (-(2 * t * (s * p1)) + s * (2 * t * p1)) +
          (2 * t * (s * (t * p0)) + -(s * (t * (2 * t * p0)))) +
          (s * (2 * p1) + -(s * (t * (2 * p0)))) := by ac_rfl
      have hc3 : 2 * t * (s * p1) = s * (2 * t * p1) := by ac_rfl
      have hc4 : 2 * t * (s * (t * p0)) = s * (t * (2 * t * p0)) := by ac_rfl
      have hr1 : s * (2 * p1) = 2 * (s * p1) := by ac_rfl
      have hr2 : s * (t * (2 * p0)) = 2 * (s * (t * p0)) := by ac_rfl
      rw [hmid, hc3, hc4, add_neg_cancel, neg_add_cancel, neg_add_cancel, add_neg_cancel,
          add_zero, add_zero, add_zero, zero_add, hr1, hr2]
    cases k with
    | zero =>
      simp only [univH, univE, polyMulT, ↓reduceIte, hnat]
      have := h2 ((n : K) + 1) (n : K) (u (n + 1) 0) 0 0
      simpa only [mul_zero, g_sub_zero] using this
    | succ k' =>
      cases k' with
      | zero =>
        simp only [univH, univE, polyMulT, ↓reduceIte, hnat]
        exact h2 ((n : K) + 1) (n : K) (u (n + 1) 1) (u (n + 1) 0) 0
      | succ k'' =>
        simp only [univH, univE, polyMulT_succ, hnat]
        exact h2 ((n : K) + 1) (n : K) (u (n + 1) (k'' + 2)) (u (n + 1) (k'' + 1)) (u (n + 1) k'')
  have hHF : ∀ (u : ℕ → ℕ → K) n k,
      univH (univF u) n k - univF (univH u) n k = (-2 : K) * univF u n k := by
    intro u n k
    cases n with
    | zero =>
      simp [univH, univF, polyMulT]
    | succ n' =>
      have hnat : ((n' + 1 : ℕ) : K) = (n' : K) + 1 := Nat.cast_succ n'
      simp only [univH, univF_succ, hnat]
      have hcal : ∀ (t p0 p1 : K),
          (p1 - 2 * (t + 1) * p0) - (p1 - 2 * t * p0) = (-2 : K) * p0 := by
        intro t p0 p1
        simp only [sub_eq_add_neg, mul_add, add_mul, neg_mul, g_neg_add, neg_neg, mul_one]
        have : p1 + (-(2 * t * p0) + -(2 * p0)) + (-(p1) + 2 * t * p0) =
            (p1 + -p1) + (-(2 * t * p0) + 2 * t * p0) + -(2 * p0) := by ac_rfl
        rw [this, add_neg_cancel, neg_add_cancel, add_zero, zero_add]
      cases k with
      | zero =>
        simp only [polyMulT, ↓reduceIte]
        exact hcal (n' : K) (u n' 0) 0
      | succ k' =>
        simp only [polyMulT_succ]
        exact hcal (n' : K) (u n' (k' + 1)) (u n' k')
  have hEF : ∀ (u : ℕ → ℕ → K) n k,
      univE (univF u) n k - univF (univE u) n k = univH u n k := by
    intro u n k
    cases n with
    | zero =>
      have hfu1 : univF u 1 = u 0 := rfl
      simp [univE, univF, univH, hfu1, g_sub_zero]
    | succ n' =>
      have h1 : ((n' + 1 : ℕ) : K) = (n' : K) + 1 := Nat.cast_succ n'
      have h2 : ((n' + 2 : ℕ) : K) = (n' : K) + 1 + 1 := by
        rw [Nat.cast_succ, Nat.cast_succ]
      simp only [univE, univF_succ, univH, h1, h2]
      have hcal : ∀ (t p0 p1 : K),
          (t + 1 + 1) * (p1 - (t + 1) * p0) - (t + 1) * (p1 - t * p0) =
          p1 - 2 * (t + 1) * p0 := by
        intro t p0 p1
        have htwo : (2 : K) = 1 + 1 := one_add_one_eq_two.symm
        rw [htwo]
        simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, g_neg_add, neg_neg,
          one_mul, mul_one]
        have hre :
            t * p1 + p1 + p1 + (-(t * (t * p0)) + -(t * p0) + -(t * p0) + (-(t * p0) + -p0 + -p0)) +
            (-(t * p1) + -p1 + (t * (t * p0) + t * p0)) =
            (t * p1 + -(t * p1)) + (p1 + -p1) + (-(t * (t * p0)) + t * (t * p0)) +
            (-(t * p0) + t * p0) + (p1 + (-(t * p0) + -(t * p0) + (-p0 + -p0))) := by ac_rfl
        rw [hre, add_neg_cancel, add_neg_cancel, neg_add_cancel, neg_add_cancel,
            add_zero, add_zero, add_zero, zero_add]
      exact hcal (n' : K) (u (n' + 1) k) (polyMulT (u (n' + 1)) k)
  exact ⟨hV0, hpres, hHE, hHF, hEF⟩

private lemma univ_casimir_formula {K : Type*} [Field K] (u : ℕ → ℕ → K) (n k : ℕ) :
    univCasimir u n k = polyMulT (polyMulT (u n)) k + (2 : K) * polyMulT (u n) k := by
  have hmain : ∀ (t p0 p1 p2 : K),
      ((p2 - 2 * t * p1) - 2 * t * (p1 - 2 * t * p0)) +
      2 * (p1 - 2 * t * p0) + 4 * (t * (p1 - (t - 1) * p0)) =
      p2 + 2 * p1 := by
    intro t p0 p1 p2
    have h4 : (4 : K) = 2 + 2 := by
      change ((4 : ℕ) : K) = ((2 : ℕ) : K) + ((2 : ℕ) : K)
      rw [← Nat.cast_add]
    have h22 : (2 : K) * 2 = 4 := by rw [two_mul, ← h4]
    simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, g_neg_add, neg_neg, one_mul]
    have h4t : 4 * (t * p1) = 2 * t * p1 + 2 * t * p1 := by
      rw [h4, add_mul]; ac_rfl
    have h4t2 : 4 * (t * (t * p0)) = 2 * t * (2 * t * p0) := by
      rw [← h22]; ac_rfl
    have h4t0 : 4 * (t * p0) = 2 * (2 * t * p0) := by
      rw [← h22]; ac_rfl
    rw [h4t, h4t2, h4t0]
    have hre :
        (p2 + -(2 * t * p1) + (-(2 * t * p1) + 2 * t * (2 * t * p0))) +
        (2 * p1 + -(2 * (2 * t * p0))) +
        ((2 * t * p1 + 2 * t * p1) + (-(2 * t * (2 * t * p0)) + 2 * (2 * t * p0))) =
        (p2 + 2 * p1) +
        (-(2 * t * p1) + 2 * t * p1) +
        (-(2 * t * p1) + 2 * t * p1) +
        (2 * t * (2 * t * p0) + -(2 * t * (2 * t * p0))) +
        (-(2 * (2 * t * p0)) + 2 * (2 * t * p0)) := by ac_rfl
    rw [hre, neg_add_cancel, add_neg_cancel, neg_add_cancel,
        add_zero, add_zero, add_zero, add_zero]
  cases n with
  | zero =>
    unfold univCasimir univH univF
    cases k with
    | zero =>
      simp [polyMulT]
    | succ k' =>
      cases k' with
      | zero =>
        have hp0 : polyMulT (u 0) 0 = 0 := rfl
        simp only [polyMulT_succ, hp0, Nat.cast_zero, mul_zero, zero_mul, ↓reduceIte,
          g_sub_zero, add_zero, zero_add]
      | succ k'' =>
        simp only [polyMulT_succ, Nat.cast_zero, mul_zero, zero_mul, ↓reduceIte,
          g_sub_zero, add_zero]
  | succ n' =>
    have hcast : ((n' + 1 : ℕ) : K) = (n' : K) + 1 := Nat.cast_succ n'
    have hsub1 : ((n' : K) + 1) - 1 = (n' : K) := by
      rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    unfold univCasimir univH
    rw [univF_succ]
    unfold univE
    cases k with
    | zero =>
      have hp0 : polyMulT (u (n' + 1)) 0 = 0 := rfl
      have hp00 : polyMulT (polyMulT (u (n' + 1))) 0 = 0 := rfl
      have hH0 : polyMulT (fun k => polyMulT (u (n' + 1)) k - 2 * ((n' + 1 : ℕ) : K) * u (n' + 1) k) 0 = 0 := rfl
      rw [hp0, hp00, hH0]
      have := hmain ((n' + 1 : ℕ) : K) (u (n' + 1) 0) 0 0
      rw [hcast, hsub1, ← hcast] at this
      simpa only [mul_zero, g_sub_zero, add_zero] using this
    | succ k' =>
      cases k' with
      | zero =>
        have hp0 : polyMulT (u (n' + 1)) 0 = 0 := rfl
        simp only [polyMulT_succ, hp0]
        have := hmain ((n' + 1 : ℕ) : K) (u (n' + 1) 1) (u (n' + 1) 0) 0
        rw [hcast, hsub1, ← hcast] at this
        simpa only [zero_add] using this
      | succ k'' =>
        simp only [polyMulT_succ]
        have := hmain ((n' + 1 : ℕ) : K) (u (n' + 1) (k'' + 2)) (u (n' + 1) (k'' + 1)) (u (n' + 1) k'')
        rw [hcast, hsub1, ← hcast] at this
        exact this

private lemma univ_polyEval_deg {K : Type*} [Field K] :
    ∀ (P : List K) (hne : P ≠ []),
      univPolyEval P (univV0 (K := K)) 0 (2 * (P.length - 1)) = P.getLast hne ∧
      ∀ k, 2 * (P.length - 1) < k → univPolyEval P (univV0 (K := K)) 0 k = 0
  | [], hne => absurd rfl hne
  | [a], _ => by
    refine ⟨?_, fun k hk => ?_⟩
    · change univAdd (univSmul a univV0) (univCasimir univZero) 0 0 = a
      simp [univAdd, univSmul, univV0]
      rw [univ_casimir_formula]
      simp [polyMulT]
    · have hk0 : k ≠ 0 := by simp at hk; omega
      change univAdd (univSmul a univV0) (univCasimir univZero) 0 k = 0
      simp only [univAdd, univSmul, univV0, hk0, and_false, ↓reduceIte, mul_zero, zero_add]
      rw [univ_casimir_formula]
      cases k with
      | zero => exact absurd rfl hk0
      | succ k' =>
        cases k' with
        | zero => simp [polyMulT, univZero]
        | succ k'' => simp [polyMulT_succ, univZero]
  | a :: b :: rest, _ => by
    have ih := univ_polyEval_deg (b :: rest) (List.cons_ne_nil b rest)
    have hlen : 2 * ((a :: b :: rest).length - 1) = 2 * ((b :: rest).length - 1) + 2 := by
      simp; omega
    have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a _) =
        (b :: rest).getLast (List.cons_ne_nil b rest) := rfl
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hlen, hlast]
      change univAdd (univSmul a univV0) (univCasimir (univPolyEval (b :: rest) univV0))
        0 (2 * ((b :: rest).length - 1) + 2) = (b :: rest).getLast (List.cons_ne_nil b rest)
      have hne2 : 2 * ((b :: rest).length - 1) + 2 ≠ 0 := by omega
      simp only [univAdd, univSmul, univV0, hne2, and_false, ↓reduceIte, mul_zero, zero_add]
      rw [univ_casimir_formula]
      have hstep : 2 * ((b :: rest).length - 1) + 2 = (2 * ((b :: rest).length - 1) + 1) + 1 := rfl
      rw [hstep, polyMulT_succ, polyMulT_succ, polyMulT_succ, ih.1,
          ih.2 (2 * ((b :: rest).length - 1) + 1) (by omega), mul_zero, add_zero]
    · rw [hlen] at hk
      change univAdd (univSmul a univV0) (univCasimir (univPolyEval (b :: rest) univV0)) 0 k = 0
      have hk0 : k ≠ 0 := by omega
      simp only [univAdd, univSmul, univV0, hk0, and_false, ↓reduceIte, mul_zero, zero_add]
      rw [univ_casimir_formula]
      have hk1 : k - 1 ≠ 0 := by omega
      simp only [polyMulT, hk0, hk1, ↓reduceIte]
      rw [ih.2 (k - 1 - 1) (by omega), ih.2 (k - 1) (by omega), mul_zero, add_zero]

private lemma univ_polyEval_ne_zero {K : Type*} [Field K] (P : List K) (hne : P ≠ [])
    (hlast : P.getLast hne ≠ 0) : univPolyEval P (univV0 (K := K)) ≠ univZero := by
  intro heq
  have h := (univ_polyEval_deg P hne).1
  have hz : univPolyEval P (univV0 (K := K)) 0 (2 * (P.length - 1)) = 0 := by
    rw [heq]; rfl
  exact hlast (h.symm.trans hz)

private lemma univ_kerE {K : Type*} [Field K] (hchar : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0)
    {u : ℕ → ℕ → K} (hu : IsUnivElem u) (hE : univE u = univZero) :
    ∀ n k, u (n + 1) k = 0 := by
  intro n
  rcases hu.2 (n + 1) with ⟨d, hd⟩
  have hstep : ∀ k, u (n + 1) k = (n : K) * u (n + 1) (k + 1) := by
    intro k
    have h0 : univE u n (k + 1) = 0 := by rw [hE]; rfl
    simp only [univE, polyMulT_succ] at h0
    rcases k_mul_eq_zero h0 with hcn | hsub
    · exact absurd hcn (hchar n)
    · have := g_sub_eq_iff.mp hsub
      simpa only [zero_add] using this
  have hdown : ∀ m k, d ≤ k + m → u (n + 1) k = 0 := by
    intro m
    induction m with
    | zero => intro k hk; exact hd k (by omega)
    | succ m ih =>
      intro k hk
      rw [hstep k, ih (k + 1) (by omega), mul_zero]
  intro k
  exact hdown d k (by omega)

private def finUnivSum {K : Type*} [Field K] : {N : ℕ} → (Fin N → ℕ → ℕ → K) → ℕ → ℕ → K
  | 0, _ => univZero
  | _ + 1, f => univAdd (finUnivSum (fun i => f i.castSucc)) (f (Fin.last _))

private lemma finUnivSum_eval {K : Type*} [Field K] :
    ∀ {N : ℕ} (f : Fin N → ℕ → ℕ → K) (n k : ℕ),
      finUnivSum f n k = finSum (fun i => f i n k)
  | 0, _, _, _ => rfl
  | _ + 1, f, n, k => by
    simp only [finUnivSum, univAdd, finSum, finUnivSum_eval]

private lemma finUnivSum_isUniv {K : Type*} [Field K] :
    ∀ {N : ℕ} {f : Fin N → ℕ → ℕ → K}, (∀ i, IsUnivElem (f i)) → IsUnivElem (finUnivSum f)
  | 0, _, _ => ⟨⟨0, fun _ _ _ => rfl⟩, fun _ => ⟨0, fun _ _ => rfl⟩⟩
  | _ + 1, f, hf => by
    have ih := finUnivSum_isUniv (fun i => hf i.castSucc)
    have hl := hf (Fin.last _)
    rcases ih with ⟨⟨N1, hN1⟩, hD1⟩
    rcases hl with ⟨⟨N2, hN2⟩, hD2⟩
    refine ⟨⟨max N1 N2, fun n hn k => ?_⟩, fun n => ?_⟩
    · simp only [finUnivSum, univAdd, hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn) k,
        hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn) k, add_zero]
    · rcases hD1 n with ⟨d1, hd1⟩
      rcases hD2 n with ⟨d2, hd2⟩
      refine ⟨max d1 d2, fun k hk => ?_⟩
      simp only [finUnivSum, univAdd, hd1 k (Nat.le_trans (Nat.le_max_left _ _) hk),
        hd2 k (Nat.le_trans (Nat.le_max_right _ _) hk), add_zero]

private lemma phi_finUnivSum {K : Type*} [Field K]
    (Φ : (ℕ → ℕ → K) → (ℕ → ℕ → K))
    (hadd : ∀ u v, IsUnivElem u → IsUnivElem v → Φ (univAdd u v) = univAdd (Φ u) (Φ v))
    (hzero : Φ univZero = univZero) :
    ∀ {N : ℕ} (f : Fin N → ℕ → ℕ → K), (∀ i, IsUnivElem (f i)) →
      Φ (finUnivSum f) = finUnivSum (fun i => Φ (f i))
  | 0, _, _ => hzero
  | _ + 1, f, hf => by
    simp only [finUnivSum]
    rw [hadd _ _ (finUnivSum_isUniv (fun i => hf i.castSucc)) (hf (Fin.last _)),
        phi_finUnivSum Φ hadd hzero (fun i => f i.castSucc) (fun i => hf i.castSucc)]

private lemma opPow_univH_v0 {K : Type*} [Field K] :
    ∀ k : ℕ, opPow (univH (K := K)) k univV0 = fun n j => if n = 0 ∧ j = k then 1 else 0
  | 0 => rfl
  | k + 1 => by
    rw [opPow, opPow_univH_v0 k]
    funext n j
    cases n with
    | zero =>
      cases j with
      | zero => simp [univH, polyMulT]
      | succ j' => simp [univH, polyMulT_succ, g_sub_zero]
    | succ n' =>
      cases j with
      | zero => simp [univH, polyMulT]
      | succ j' => simp [univH, polyMulT_succ]

private lemma opPow_univF_H_v0 {K : Type*} [Field K] (k : ℕ) :
    ∀ n : ℕ, opPow (univF (K := K)) n (opPow univH k univV0) =
      fun m j => if m = n ∧ j = k then 1 else 0
  | 0 => opPow_univH_v0 k
  | n + 1 => by
    rw [opPow, opPow_univF_H_v0 k n]
    funext m j
    cases m with
    | zero => simp [univF]
    | succ m' => simp [univF]

private lemma opPow_univH_on_0 {K : Type*} [Field K] (q : ℕ → K) :
    ∀ k : ℕ, opPow (univH (K := K)) k (fun n j => if n = 0 then q j else 0) =
      fun n j => if n = 0 then (if j < k then 0 else q (j - k)) else 0
  | 0 => by
    funext n j
    simp [opPow]
  | k + 1 => by
    rw [opPow, opPow_univH_on_0 q k]
    funext n j
    cases n with
    | zero =>
      cases j with
      | zero => simp [univH, polyMulT]
      | succ j' =>
        simp only [univH, polyMulT_succ, Nat.cast_zero, mul_zero, ↓reduceIte]
        by_cases h : j' < k
        · have h1 : j' + 1 < k + 1 := by omega
          simp [h, h1]
        · have h1 : ¬ (j' + 1 < k + 1) := by omega
          have h2 : j' + 1 - (k + 1) = j' - k := by omega
          simp [h, h1, h2, g_sub_zero]
    | succ n' =>
      cases j with
      | zero => simp [univH, polyMulT]
      | succ j' => simp [univH, polyMulT_succ]

private lemma opPow_univF_on_0 {K : Type*} [Field K] (p : ℕ → K) :
    ∀ n : ℕ, opPow (univF (K := K)) n (fun m j => if m = 0 then p j else 0) =
      fun m j => if m = n then p j else 0
  | 0 => rfl
  | n + 1 => by
    rw [opPow, opPow_univF_on_0 p n]
    funext m j
    cases m with
    | zero => simp [univF]
    | succ m' => simp [univF]

private lemma isUniv_opPow_H_v0 {K : Type*} [Field K] (k : ℕ) :
    IsUnivElem (opPow (univH (K := K)) k univV0) := by
  induction k with
  | zero => exact univ_sl2_rep.1
  | succ k ih => exact (univ_sl2_rep.2.1 _ ih).2.2

private lemma isUniv_opPow_FH_v0 {K : Type*} [Field K] (n k : ℕ) :
    IsUnivElem (opPow (univF (K := K)) n (opPow univH k univV0)) := by
  induction n with
  | zero => exact isUniv_opPow_H_v0 k
  | succ n ih => exact (univ_sl2_rep.2.1 _ ih).2.1

private lemma isUniv_smul {K : Type*} [Field K] (a : K) {u : ℕ → ℕ → K} (hu : IsUnivElem u) :
    IsUnivElem (univSmul a u) := by
  rcases hu with ⟨⟨N, hN⟩, hD⟩
  refine ⟨⟨N, fun n hn k => by simp [univSmul, hN n hn k]⟩, fun n => ?_⟩
  rcases hD n with ⟨d, hd⟩
  exact ⟨d, fun k hk => by simp [univSmul, hd k hk]⟩

private lemma phi_opPow_comm {K : Type*} [Field K]
    (Φ T : (ℕ → ℕ → K) → (ℕ → ℕ → K))
    (hT : ∀ u, IsUnivElem u → IsUnivElem (T u))
    (hcomm : ∀ u, IsUnivElem u → Φ (T u) = T (Φ u)) :
    ∀ m u, IsUnivElem u → Φ (opPow T m u) = opPow T m (Φ u)
  | 0, _, _ => rfl
  | m + 1, u, hu => by
    have hm : IsUnivElem (opPow T m u) := by
      clear hcomm
      induction m with
      | zero => exact hu
      | succ m' ih => exact hT _ ih
    rw [opPow, hcomm _ hm, phi_opPow_comm Φ T hT hcomm m u hu, opPow]

private lemma exists_uniform_deg {K : Type*} [Field K] (u : ℕ → ℕ → K)
    (hD : ∀ n, ∃ d, ∀ k, d ≤ k → u n k = 0) :
    ∀ N : ℕ, ∃ D, ∀ n, n < N → ∀ k, D ≤ k → u n k = 0
  | 0 => ⟨0, fun _ hn => by omega⟩
  | N + 1 => by
    rcases exists_uniform_deg u hD N with ⟨D1, hD1⟩
    rcases hD N with ⟨D2, hD2⟩
    refine ⟨max D1 D2, fun n hn k hk => ?_⟩
    by_cases hlt : n < N
    · exact hD1 n hlt k (Nat.le_trans (Nat.le_max_left _ _) hk)
    · have heq : n = N := by omega
      subst heq
      exact hD2 k (Nat.le_trans (Nat.le_max_right _ _) hk)

private lemma poly_max_nonzero {K : Type*} [Field K] (p : ℕ → K) :
    ∀ d : ℕ, (∀ k, d ≤ k → p k = 0) → (∃ k, p k ≠ 0) →
      ∃ m, p m ≠ 0 ∧ ∀ k, m < k → p k = 0
  | 0, hd, ⟨k, hk⟩ => absurd (hd k (Nat.zero_le k)) hk
  | d + 1, hd, hex => by
    by_cases htop : p d = 0
    · exact poly_max_nonzero p d (fun k hk => by
        by_cases heq : k = d
        · subst heq; exact htop
        · exact hd k (by omega)) hex
    · exact ⟨d, htop, fun k hk => hd k (by omega)⟩

private lemma polyMul_domain {K : Type*} [Field K] {p r : ℕ → K}
    (hp : ∃ dp, ∀ k, dp ≤ k → p k = 0) (hr : ∃ dr, ∀ k, dr ≤ k → r k = 0)
    (hmul : ∀ k, finSum (n := k + 1) (fun i => p i.val * r (k - i.val)) = 0) :
    (∀ k, p k = 0) ∨ (∀ k, r k = 0) := by
  by_cases hp0 : ∀ k, p k = 0
  · exact Or.inl hp0
  · by_cases hr0 : ∀ k, r k = 0
    · exact Or.inr hr0
    · exfalso
      have hexp : ∃ k, p k ≠ 0 := Classical.byContradiction fun h =>
        hp0 fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩
      have hexr : ∃ k, r k ≠ 0 := Classical.byContradiction fun h =>
        hr0 fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩
      rcases hp with ⟨dp, hdp⟩
      rcases hr with ⟨dr, hdr⟩
      rcases poly_max_nonzero p dp hdp hexp with ⟨mp, hpmp, hpgt⟩
      rcases poly_max_nonzero r dr hdr hexr with ⟨mr, hrmr, hrgt⟩
      have hterm := hmul (mp + mr)
      have hsing : finSum (n := mp + mr + 1) (fun i => p i.val * r (mp + mr - i.val)) =
          p mp * r mr := by
        let j : Fin (mp + mr + 1) := ⟨mp, by omega⟩
        have h1 := finSum_single j (fun i : Fin (mp + mr + 1) => p i.val * r (mp + mr - i.val))
          (fun i hij => by
            have hne : i.val ≠ mp := fun h => hij (Fin.ext h)
            by_cases hgt : mp < i.val
            · rw [hpgt i.val hgt, zero_mul]
            · have hgt2 : mr < mp + mr - i.val := by omega
              rw [hrgt _ hgt2, mul_zero])
        simpa only [j, Nat.add_sub_cancel_left] using h1
      rw [hsing] at hterm
      rcases k_mul_eq_zero hterm with h1 | h2
      · exact hpmp h1
      · exact hrmr h2

private lemma univ_endo_and_indecomp {K : Type*} [Field K]
    (hchar : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0)
    (Φ : (ℕ → ℕ → K) → (ℕ → ℕ → K))
    (hpres : ∀ u, IsUnivElem u → IsUnivElem (Φ u))
    (hadd : ∀ u v, IsUnivElem u → IsUnivElem v → Φ (univAdd u v) = univAdd (Φ u) (Φ v))
    (hsmul : ∀ a u, IsUnivElem u → Φ (univSmul a u) = univSmul a (Φ u))
    (hE : ∀ u, IsUnivElem u → Φ (univE u) = univE (Φ u))
    (hF : ∀ u, IsUnivElem u → Φ (univF u) = univF (Φ u))
    (hH : ∀ u, IsUnivElem u → Φ (univH u) = univH (Φ u)) :
    (∃ q : ℕ → K, (∃ d, ∀ k, d ≤ k → q k = 0) ∧
      ∀ u, IsUnivElem u → Φ u = univPolyMul q u) ∧
    ((∀ u, IsUnivElem u → Φ (Φ u) = Φ u) →
      (∀ u, IsUnivElem u → Φ u = univZero) ∨
      (∀ u, IsUnivElem u → Φ u = u)) := by
  have hzero_isUniv : IsUnivElem (K := K) univZero :=
    ⟨⟨0, fun _ _ _ => rfl⟩, fun _ => ⟨0, fun _ _ => rfl⟩⟩
  have hPhi_zero : Φ univZero = univZero := by
    have h1 : univSmul (0 : K) univZero = univZero := by funext _ _; simp [univSmul, univZero]
    have := hsmul 0 univZero hzero_isUniv
    rw [h1] at this
    rw [this]
    funext _ _
    simp [univSmul, univZero]
  have hV0 := univ_sl2_rep (K := K) |>.1
  have hPhiV0_isUniv : IsUnivElem (Φ univV0) := hpres univV0 hV0
  have hEv0 : univE (K := K) univV0 = univZero := by
    funext n k
    cases k with
    | zero => simp [univE, polyMulT, univV0, univZero]
    | succ k' => simp [univE, polyMulT, univV0, univZero]
  have hEPhiV0 : univE (Φ univV0) = univZero := by
    rw [← hE univV0 hV0, hEv0, hPhi_zero]
  let q : ℕ → K := fun k => Φ univV0 0 k
  have hPhiV0_eq : Φ univV0 = fun n j => if n = 0 then q j else 0 := by
    funext n j
    cases n with
    | zero => rfl
    | succ n' =>
      have hne : n' + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact univ_kerE hchar hPhiV0_isUniv hEPhiV0 n' j
  have hq_poly : ∃ d, ∀ k, d ≤ k → q k = 0 := hPhiV0_isUniv.2 0
  have hPhi_basis : ∀ n k,
      Φ (opPow univF n (opPow univH k univV0)) =
        fun m j => if m = n then (if j < k then 0 else q (j - k)) else 0 := by
    intro n k
    rw [phi_opPow_comm Φ univF (fun u hu => (univ_sl2_rep.2.1 u hu).2.1) hF n _ (isUniv_opPow_H_v0 k),
        phi_opPow_comm Φ univH (fun u hu => (univ_sl2_rep.2.1 u hu).2.2) hH k _ hV0,
        hPhiV0_eq, opPow_univH_on_0 q k, opPow_univF_on_0]
  have hPhi_eq : ∀ u, IsUnivElem u → Φ u = univPolyMul q u := by
    intro u hu
    rcases hu with ⟨⟨N, hN⟩, hD⟩
    rcases exists_uniform_deg u hD N with ⟨D, hDu⟩
    let term : Fin N → Fin D → ℕ → ℕ → K :=
      fun i j => univSmul (u i.val j.val) (opPow univF i.val (opPow univH j.val univV0))
    have hterm_isUniv : ∀ i j, IsUnivElem (term i j) :=
      fun i j => isUniv_smul _ (isUniv_opPow_FH_v0 i.val j.val)
    have hu_decomp : u = finUnivSum (fun i : Fin N => finUnivSum (fun j : Fin D => term i j)) := by
      funext m k
      rw [finUnivSum_eval]
      by_cases hm : m < N
      · let i0 : Fin N := ⟨m, hm⟩
        have h1 := finSum_single i0 (fun i : Fin N => finUnivSum (fun j : Fin D => term i j) m k)
          (fun i hi => by
            rw [finUnivSum_eval]
            refine finSum_eq_zero fun j => ?_
            have hne : m ≠ i.val := fun h => hi (Fin.ext h.symm)
            simp [term, univSmul, opPow_univF_H_v0, hne])
        rw [h1, finUnivSum_eval]
        by_cases hk : k < D
        · let j0 : Fin D := ⟨k, hk⟩
          have h2 := finSum_single j0 (fun j : Fin D => term i0 j m k)
            (fun j hj => by
              have hne : k ≠ j.val := fun h => hj (Fin.ext h.symm)
              simp [term, univSmul, opPow_univF_H_v0, hne])
          rw [h2]
          simp [term, univSmul, opPow_univF_H_v0, i0, j0]
        · have hu0 : u m k = 0 := hDu m hm k (by omega)
          rw [hu0]
          symm
          refine finSum_eq_zero fun j => ?_
          have hne : k ≠ j.val := by omega
          simp [term, univSmul, opPow_univF_H_v0, hne]
      · have hu0 : u m k = 0 := hN m (by omega) k
        rw [hu0]
        symm
        refine finSum_eq_zero fun i => ?_
        rw [finUnivSum_eval]
        refine finSum_eq_zero fun j => ?_
        have hne : m ≠ i.val := by omega
        simp [term, univSmul, opPow_univF_H_v0, hne]
    have hΦu : Φ u = Φ (finUnivSum fun i => finUnivSum fun j => term i j) := congrArg Φ hu_decomp
    rw [hΦu, phi_finUnivSum Φ hadd hPhi_zero _ (fun i => finUnivSum_isUniv (fun j => hterm_isUniv i j))]
    funext m k
    rw [finUnivSum_eval]
    unfold univPolyMul
    by_cases hm : m < N
    · let i0 : Fin N := ⟨m, hm⟩
      have h1 := finSum_single i0
          (fun i : Fin N => Φ (finUnivSum (fun j : Fin D => term i j)) m k)
          (fun i hi => by
            rw [phi_finUnivSum Φ hadd hPhi_zero _ (fun j => hterm_isUniv i j), finUnivSum_eval]
            refine finSum_eq_zero fun j => ?_
            rw [hsmul _ _ (isUniv_opPow_FH_v0 i.val j.val), hPhi_basis]
            have hne : m ≠ i.val := fun h => hi (Fin.ext h.symm)
            simp [univSmul, hne])
      rw [h1, phi_finUnivSum Φ hadd hPhi_zero _ (fun j => hterm_isUniv i0 j), finUnivSum_eval]
      have hterm_eval : ∀ j : Fin D,
          Φ (term i0 j) m k = if j.val ≤ k then u m j.val * q (k - j.val) else 0 := by
        intro j
        rw [hsmul _ _ (isUniv_opPow_FH_v0 i0.val j.val), hPhi_basis]
        simp only [univSmul, i0, ↓reduceIte]
        by_cases hjk : j.val ≤ k
        · have hnot : ¬ (k < j.val) := by omega
          simp [hjk, hnot]
        · have hlt : k < j.val := by omega
          simp [hjk, hlt]
      rw [finSum_congr hterm_eval]
      have hrev : finSum (n := k + 1) (fun i => q i.val * u m (k - i.val)) =
          finSum (n := k + 1) (fun j => u m j.val * q (k - j.val)) := by
        have hrec : ∀ (n : ℕ) (f : ℕ → K),
            finSum (n := n) (fun i => f (n - 1 - i.val)) = finSum (n := n) (fun i => f i.val) := by
          intro n
          induction n with
          | zero => intro _; rfl
          | succ n' ih =>
            intro f
            have hshift : ∀ (m : ℕ) (g : ℕ → K),
                finSum (n := m + 1) (fun i => g i.val) =
                g 0 + finSum (n := m) (fun i => g (i.val + 1)) := by
              intro m
              induction m with
              | zero => intro g; simp [finSum]
              | succ m' ihm =>
                intro g
                change finSum (n := m' + 1) (fun i => g i.val) + g (m' + 1) =
                  g 0 + (finSum (n := m') (fun i => g (i.val + 1)) + g (m' + 1))
                rw [ihm g, add_assoc]
            simp only [Nat.add_sub_cancel]
            rw [hshift n' (fun t => f (n' - t))]
            simp only [Nat.sub_zero]
            have hsub : (fun i : Fin n' => f (n' - (i.val + 1))) =
                (fun i : Fin n' => f (n' - 1 - i.val)) := by
              funext i
              have : n' - (i.val + 1) = n' - 1 - i.val := by omega
              rw [this]
            rw [hsub, ih f, add_comm]
            rfl
        have h := hrec (k + 1) (fun t => u m t * q (k - t))
        rw [← h]
        refine finSum_congr fun i => ?_
        have h1 : k + 1 - 1 - i.val = k - i.val := by omega
        have h2 : k - (k - i.val) = i.val := by omega
        rw [h1, h2, mul_comm]
      rw [hrev]
      let g : ℕ → K := fun t => if t ≤ k then u m t * q (k - t) else 0
      have hpref : ∀ {L M : ℕ}, L ≤ M → (∀ t, L ≤ t → g t = 0) →
          finSum (n := M) (fun j => g j.val) = finSum (n := L) (fun j => g j.val) := by
        intro L M hLM hzero
        induction M with
        | zero =>
          have : L = 0 := by omega
          subst this; rfl
        | succ M' ih =>
          by_cases h : L = M' + 1
          · subst h; rfl
          · simp only [finSum, Fin.val_castSucc, Fin.val_last]
            rw [hzero M' (by omega), add_zero]
            exact ih (by omega)
      have hD_eq : finSum (n := max D (k + 1)) (fun j => g j.val) =
          finSum (n := D) (fun j => g j.val) :=
        hpref (Nat.le_max_left D (k + 1)) (fun t ht => by simp [g, hDu m hm t ht])
      have hk_eq : finSum (n := max D (k + 1)) (fun j => g j.val) =
          finSum (n := k + 1) (fun j => g j.val) :=
        hpref (Nat.le_max_right D (k + 1)) (fun t ht => by
          have : ¬ (t ≤ k) := by omega
          simp [g, this])
      have hk_simpl : finSum (n := k + 1) (fun j => g j.val) =
          finSum (n := k + 1) (fun j => u m j.val * q (k - j.val)) :=
        finSum_congr fun j => by
          have : j.val ≤ k := by omega
          simp [g, this]
      exact (hD_eq.symm.trans hk_eq).trans hk_simpl
    · have hL : finSum (fun i : Fin N => Φ (finUnivSum (fun j : Fin D => term i j)) m k) = 0 := by
        refine finSum_eq_zero fun i => ?_
        rw [phi_finUnivSum Φ hadd hPhi_zero _ (fun j => hterm_isUniv i j), finUnivSum_eval]
        refine finSum_eq_zero fun j => ?_
        rw [hsmul _ _ (isUniv_opPow_FH_v0 i.val j.val), hPhi_basis]
        have hne : m ≠ i.val := by omega
        simp [univSmul, hne]
      have hR : finSum (n := k + 1) (fun i => q i.val * u m (k - i.val)) = 0 :=
        finSum_eq_zero fun i => by simp [hN m (by omega)]
      rw [hL, hR]
  refine ⟨⟨q, hq_poly, hPhi_eq⟩, fun hidem => ?_⟩
  have hqq : ∀ k, finSum (n := k + 1) (fun i => q i.val * q (k - i.val)) = q k := by
    intro k
    have h1 := congrFun (congrFun (hidem univV0 hV0) 0) k
    rw [hPhi_eq (Φ univV0) hPhiV0_isUniv] at h1
    simpa only [univPolyMul, q] using h1
  let r : ℕ → K := fun k => q k - (if k = 0 then 1 else 0)
  have hr_poly : ∃ dr, ∀ k, dr ≤ k → r k = 0 := by
    rcases hq_poly with ⟨d, hd⟩
    refine ⟨max d 1, fun k hk => ?_⟩
    have hk0 : k ≠ 0 := by omega
    simp [r, hk0, hd k (Nat.le_trans (Nat.le_max_left _ _) hk)]
  have hqr : ∀ k, finSum (n := k + 1) (fun i => q i.val * r (k - i.val)) = 0 := by
    intro k
    have hexp : (fun i : Fin (k + 1) => q i.val * r (k - i.val)) =
        (fun i : Fin (k + 1) => q i.val * q (k - i.val) + -(q i.val * (if k - i.val = 0 then 1 else 0))) := by
      funext i
      simp only [r, sub_eq_add_neg, mul_add, mul_neg]
    have hneg_sum : ∀ {n : ℕ} (f : Fin n → K), finSum (fun i => -f i) = -finSum f := by
      intro n
      induction n with
      | zero => intro _; simp [finSum]
      | succ n' ih =>
        intro f
        simp only [finSum, ih, g_neg_add]
    rw [hexp, finSum_add, hneg_sum, hqq k]
    have hlast : finSum (n := k + 1) (fun i => q i.val * (if k - i.val = 0 then (1 : K) else 0)) = q k := by
      let j : Fin (k + 1) := ⟨k, by omega⟩
      have h1 := finSum_single j (fun i : Fin (k + 1) => q i.val * (if k - i.val = 0 then (1 : K) else 0))
        (fun i hij => by
          have hne : k - i.val ≠ 0 := by
            have : i.val ≠ k := fun h => hij (Fin.ext h)
            omega
          simp [hne])
      simpa only [j, Nat.sub_self, ↓reduceIte, mul_one] using h1
    rw [hlast, add_neg_cancel]
  rcases polyMul_domain hq_poly hr_poly hqr with hq0 | hr0
  · left
    intro u hu
    rw [hPhi_eq u hu]
    funext n k
    exact finSum_eq_zero fun i => by simp [hq0 i.val]
  · right
    intro u hu
    have hq1 : ∀ k, q k = if k = 0 then 1 else 0 := fun k => by
      have := g_sub_eq_iff.mp (hr0 k)
      simpa only [zero_add] using this
    rw [hPhi_eq u hu]
    funext n k
    unfold univPolyMul
    let j0 : Fin (k + 1) := ⟨0, by omega⟩
    have h1 := finSum_single j0 (fun i : Fin (k + 1) => q i.val * u n (k - i.val))
      (fun i hi => by
        have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hq1 i.val, hne])
    simpa only [j0, hq1 0, ↓reduceIte, Nat.sub_zero, one_mul] using h1

theorem OMA.solution : type_of% @OMA.S_mo_458630.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ smul hvs E F H hrep
    have hlin := casimir_linear hvs hrep
    have hE := casimir_comm_E hvs hrep
    have hF := casimir_comm_F hvs hrep
    have hH := casimir_comm_H hvs hrep
    refine ⟨hlin, hE, hF, hH, fun P => ?_⟩
    have hP := polyEvalOp_linear_comm hvs hlin P
    exact ⟨hP.1, hP.2 hrep.1 hE, hP.2 hrep.2.1 hF, hP.2 hrep.2.2.1 hH⟩
  · intro K V _ _ smul hvs E F H hrep c₁ c₂ hc a b
    exact fun hann => generalized_central_decomp hvs hrep c₁ c₂ hc a b hann
  · intro K _ hchar
    refine ⟨univ_sl2_rep,
      ⟨univ_casimir_formula, fun P hne hlast => univ_polyEval_ne_zero P hne hlast⟩,
      fun Φ hpres hadd hsmul hE hF hH =>
        univ_endo_and_indecomp hchar Φ hpres hadd hsmul hE hF hH⟩
