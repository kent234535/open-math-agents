import OMAStatements.S_mo_256073

open OMA.S_mo_256073

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by ring
    rw [heq]
    exact Int.mul_nonneg hnx hnx

private theorem sl2_relations (lam : Int) (u : Nat → Int) (k : Nat) :
    (hAct lam (eAct lam u) k - eAct lam (hAct lam u) k = 2 * eAct lam u k) ∧
    (hAct lam (fAct u) k - fAct (hAct lam u) k = -2 * fAct u k) ∧
    (eAct lam (fAct u) k - fAct (eAct lam u) k = hAct lam u k) ∧
    (casimirAct lam u k = lam * (lam + 2) * u k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hAct eAct
    simp only [Nat.cast_succ]
    ring
  · cases k with
    | zero =>
      unfold hAct fAct
      ring
    | succ k =>
      unfold hAct fAct
      simp only [Nat.cast_succ]
      ring
  · cases k with
    | zero =>
      unfold eAct fAct hAct
      simp only [Nat.cast_zero, Nat.cast_succ]
      ring
    | succ k =>
      unfold eAct fAct hAct
      simp only [Nat.cast_succ]
      ring
  · cases k with
    | zero =>
      unfold casimirAct fAct eAct hAct
      simp only [Nat.cast_zero]
      ring
    | succ k =>
      unfold casimirAct fAct eAct hAct
      simp only [Nat.cast_succ]
      ring

private theorem dot_action_and_casimir_min :
    (∀ lam : Int, (-lam - 2 = lam ↔ lam = -1)) ∧
    (∀ lam : Int, (-lam - 2) * ((-lam - 2) + 2) = lam * (lam + 2)) ∧
    (∀ lam : Int, -1 ≤ lam * (lam + 2)) ∧
    (∀ lam : Int, lam * (lam + 2) = -1 ↔ lam = -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam
    omega
  · intro lam
    ring
  · intro lam
    have hsq : 0 ≤ (lam + 1) * (lam + 1) := int_mul_self_nonneg (lam + 1)
    have hid : lam * (lam + 2) = (lam + 1) * (lam + 1) - 1 := by ring
    omega
  · intro lam
    constructor
    · intro h
      have hsq : (lam + 1) * (lam + 1) = 0 := by
        have hid : (lam + 1) * (lam + 1) = lam * (lam + 2) + 1 := by ring
        omega
      rcases Int.mul_eq_zero.mp hsq with h0 | h0 <;> omega
    · intro h
      rw [h]
      ring

private theorem foldl_range_succ_int (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc k => acc + f k) 0 =
      (List.range n).foldl (fun acc k => acc + f k) 0 + f n := by
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem foldl_range_congr_int (n : Nat) (f g : Nat → Int)
    (hfg : ∀ k, k < n → f k = g k) :
    (List.range n).foldl (fun acc k => acc + f k) 0 =
      (List.range n).foldl (fun acc k => acc + g k) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldl_range_succ_int, foldl_range_succ_int,
        ih (fun k hk => hfg k (Nat.lt_succ_of_lt hk)), hfg n (Nat.lt_succ_self n)]

private theorem foldl_range_neg_int (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc k => acc + (-f k)) 0 =
      -(List.range n).foldl (fun acc k => acc + f k) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldl_range_succ_int, foldl_range_succ_int, ih]
    ring

private theorem foldl_range_shift_zero_int (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl
        (fun acc k => acc + (match k with | 0 => 0 | j + 1 => f j)) 0 =
      (List.range n).foldl (fun acc k => acc + f k) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldl_range_succ_int (n + 1), ih, foldl_range_succ_int n]

private theorem contravariance_part (lam : Int) (N : Nat) (u w : Nat → Int)
    (_hu : ∀ k, N ≤ k → u k = 0) (hw : ∀ k, N ≤ k → w k = 0) :
    diagForm (N + 1) (shapDiag lam) (eAct lam u) w =
      diagForm (N + 1) (shapDiag lam) u (fAct w) ∧
    diagForm (N + 1) (unitaryDiag lam) (eAct lam u) w =
      -diagForm (N + 1) (unitaryDiag lam) u (fAct w) ∧
    diagForm N (shapDiag lam) (hAct lam u) w =
      diagForm N (shapDiag lam) u (hAct lam w) ∧
    diagForm N (unitaryDiag lam) (hAct lam u) w =
      diagForm N (unitaryDiag lam) u (hAct lam w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold diagForm
    rw [foldl_range_succ_int]
    have hwN : w N = 0 := hw N (Nat.le_refl N)
    rw [hwN, Int.mul_zero, Int.add_zero]
    have hlhs : (List.range N).foldl (fun acc k => acc + shapDiag lam k * eAct lam u k * w k) 0 =
        (List.range N).foldl (fun acc k => acc + shapDiag lam (k + 1) * u (k + 1) * w k) 0 := by
      refine foldl_range_congr_int N _ _ (fun k _ => ?_)
      change shapDiag lam k * (((k + 1 : Nat) : Int) * (lam - (k : Int)) * u (k + 1)) * w k =
        (((k + 1 : Nat) : Int) * (lam - (k : Int)) * shapDiag lam k) * u (k + 1) * w k
      ring
    rw [hlhs]
    have hshift := foldl_range_shift_zero_int N (fun k => shapDiag lam (k + 1) * u (k + 1) * w k)
    rw [← hshift]
    refine foldl_range_congr_int (N + 1) _ _ (fun k _ => ?_)
    cases k with
    | zero =>
      unfold fAct
      ring
    | succ k =>
      unfold fAct
      rfl
  · unfold diagForm
    rw [foldl_range_succ_int]
    have hwN : w N = 0 := hw N (Nat.le_refl N)
    rw [hwN, Int.mul_zero, Int.add_zero]
    have hlhs : (List.range N).foldl (fun acc k => acc + unitaryDiag lam k * eAct lam u k * w k) 0 =
        (List.range N).foldl (fun acc k => acc + (-(unitaryDiag lam (k + 1) * u (k + 1) * w k))) 0 := by
      refine foldl_range_congr_int N _ _ (fun k _ => ?_)
      change unitaryDiag lam k * (((k + 1 : Nat) : Int) * (lam - (k : Int)) * u (k + 1)) * w k =
        -((((k + 1 : Nat) : Int) * ((k : Int) - lam) * unitaryDiag lam k) * u (k + 1) * w k)
      ring
    rw [hlhs, foldl_range_neg_int]
    apply congrArg Neg.neg
    have hshift := foldl_range_shift_zero_int N (fun k => unitaryDiag lam (k + 1) * u (k + 1) * w k)
    rw [← hshift]
    refine foldl_range_congr_int (N + 1) _ _ (fun k _ => ?_)
    cases k with
    | zero =>
      unfold fAct
      ring
    | succ k =>
      unfold fAct
      rfl
  · unfold diagForm
    refine foldl_range_congr_int N _ _ (fun k _ => ?_)
    unfold hAct
    ring
  · unfold diagForm
    refine foldl_range_congr_int N _ _ (fun k _ => ?_)
    unfold hAct
    ring

private theorem dominant_shap_part :
    (∀ n k : Nat, k ≤ n → 0 < shapDiag (n : Int) k) ∧
    (∀ n k : Nat, n < k → shapDiag (n : Int) k = 0) := by
  refine ⟨?_, ?_⟩
  · intro n k hkn
    induction k with
    | zero =>
      unfold shapDiag
      omega
    | succ k ih =>
      unfold shapDiag
      have ih' := ih (by omega)
      have h1 : (0 : Int) < ((k + 1 : Nat) : Int) := by omega
      have h2 : (0 : Int) < (n : Int) - (k : Int) := by omega
      exact Int.mul_pos (Int.mul_pos h1 h2) ih'
  · intro n k hnk
    induction k with
    | zero => omega
    | succ k ih =>
      unfold shapDiag
      by_cases hEq : k = n
      · subst hEq
        ring
      · rw [ih (by omega)]
        ring

private theorem intFact_pos (k : Nat) : 0 < intFact k := by
  induction k with
  | zero =>
    unfold intFact
    omega
  | succ k ih =>
    unfold intFact
    have h1 : (0 : Int) < ((k + 1 : Nat) : Int) := by omega
    exact Int.mul_pos h1 ih

private theorem foldl_nonneg_int (n : Nat) (f : Nat → Int)
    (hf : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ (List.range n).foldl (fun acc k => acc + f k) 0 := by
  induction n with
  | zero =>
    change (0 : Int) ≤ 0
    omega
  | succ n ih =>
    rw [foldl_range_succ_int]
    have h1 := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have h2 := hf n (Nat.lt_succ_self n)
    omega

private theorem foldl_pos_int (n : Nat) (f : Nat → Int)
    (hf : ∀ k, k < n → 0 ≤ f k) (i : Nat) (hi : i < n) (hpos : 0 < f i) :
    0 < (List.range n).foldl (fun acc k => acc + f k) 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [foldl_range_succ_int]
    by_cases hEq : i = n
    · subst hEq
      have h1 := foldl_nonneg_int i f (fun k hk => hf k (Nat.lt_succ_of_lt hk))
      omega
    · have h1 := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)) (by omega)
      have h2 := hf n (Nat.lt_succ_self n)
      omega

private theorem minus_rho_part :
    (∀ k : Nat, shapDiag (-1) k = (-1) ^ k * (intFact k) ^ 2) ∧
    (∀ k : Nat, shapDiag (-1) k ≠ 0) ∧
    (∀ k : Nat, unitaryDiag (-1) k = (intFact k) ^ 2) ∧
    (∀ k : Nat, 0 < unitaryDiag (-1) k) ∧
    (∀ (N : Nat) (u : Nat → Int),
      (∃ k, k < N ∧ u k ≠ 0) → 0 < diagForm N (unitaryDiag (-1)) u u) := by
  have hshap : ∀ k : Nat, shapDiag (-1) k = (-1) ^ k * (intFact k) ^ 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold shapDiag intFact
      rw [ih]
      simp only [Nat.cast_succ, pow_succ]
      ring
  have hunit : ∀ k : Nat, unitaryDiag (-1) k = (intFact k) ^ 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold unitaryDiag intFact
      rw [ih]
      simp only [Nat.cast_succ]
      ring
  have hunit_pos : ∀ k : Nat, 0 < unitaryDiag (-1) k := by
    intro k
    rw [hunit k]
    have hf := intFact_pos k
    have hsq : (intFact k) ^ 2 = intFact k * intFact k := by ring
    rw [hsq]
    exact Int.mul_pos hf hf
  refine ⟨hshap, ?_, hunit, hunit_pos, ?_⟩
  · intro k
    rw [hshap k]
    have hpow : ((-1 : Int) ^ k) ≠ 0 := by
      induction k with
      | zero => decide
      | succ k ihk =>
        rw [pow_succ]
        omega
    have hf := intFact_pos k
    have hsq : (intFact k) ^ 2 = intFact k * intFact k := by ring
    have hfsq : (intFact k) ^ 2 ≠ 0 := by
      rw [hsq]
      exact ne_of_gt (Int.mul_pos hf hf)
    exact Int.mul_ne_zero hpow hfsq
  · intro N u ⟨i, hi, hne⟩
    unfold diagForm
    refine foldl_pos_int N _ (fun k _ => ?_) i hi ?_
    · have hd := hunit_pos k
      have hsq : 0 ≤ u k * u k := int_mul_self_nonneg (u k)
      have hrew : unitaryDiag (-1) k * u k * u k = unitaryDiag (-1) k * (u k * u k) := by ring
      rw [hrew]
      exact Int.mul_nonneg (Int.le_of_lt hd) hsq
    · have hd := hunit_pos i
      have hsq : 0 < u i * u i := by
        have h1 : 0 ≤ u i * u i := int_mul_self_nonneg (u i)
        have h2 : u i * u i ≠ 0 := Int.mul_ne_zero hne hne
        omega
      have hrew : unitaryDiag (-1) i * u i * u i = unitaryDiag (-1) i * (u i * u i) := by ring
      rw [hrew]
      exact Int.mul_pos hd hsq

theorem OMA.solution : type_of% @OMA.S_mo_256073.main :=
  ⟨sl2_relations, dot_action_and_casimir_min, contravariance_part,
    dominant_shap_part, minus_rho_part⟩
