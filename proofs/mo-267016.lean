import OMAStatements.S_mo_267016

/-!
# Proof of MO-267016: Tangent Vectors Defined by Smooth Curves
-/

namespace OMA.P_mo_267016

open OMA.S_mo_267016

/-! ## Basic Helpers for `sumRange`, `sumFin`, `linEval`, and `Rat` -/

private theorem rat_one_ne_zero : (1 : Rat) ≠ 0 := by
  intro h; have hn := congrArg Rat.num h; cases hn

private theorem rat_lt_of_le_of_ne {x y : Rat} (hle : x ≤ y) (hne : x ≠ y) : x < y := by
  by_cases h : x < y
  · exact h
  · have hge : y ≤ x := Rat.not_lt.mp h
    exact False.elim (hne (Rat.le_antisymm hle hge))

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hlt : x < 0 := Rat.not_le.mp h
    have h1 : x + (-x) ≤ 0 + (-x) := Rat.add_le_add_right.mpr (Rat.le_of_lt hlt)
    rw [Rat.add_neg_cancel, Rat.zero_add] at h1
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg h1 h1
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul
    exact hmul

private theorem rat_mul_eq_zero_iff {x y : Rat} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have h1 := congrArg (fun z => x⁻¹ * z) h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel x hx, Rat.one_mul, Rat.mul_zero] at h1
    exact h1

private theorem rat_sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  apply rat_lt_of_le_of_ne (rat_sq_nonneg x)
  intro h
  rcases rat_mul_eq_zero_iff (Eq.symm h) with h0 | h0 <;> exact hx h0

private theorem rat_add_pos_of_pos_of_nonneg {x y : Rat} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  have h1 : x + 0 ≤ x + y := Rat.add_le_add_left.mpr hy
  rw [Rat.add_zero] at h1
  apply rat_lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hx) h1)
  intro h0
  rw [← h0] at h1
  exact Rat.not_le.mpr hx h1

private theorem rat_add_pos_of_nonneg_of_pos {x y : Rat} (hx : 0 ≤ x) (hy : 0 < y) : 0 < x + y := by
  rw [Rat.add_comm]
  exact rat_add_pos_of_pos_of_nonneg hy hx

private theorem rat_add_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have h1 : 0 + 0 ≤ x + 0 := Rat.add_le_add_right.mpr hx
  have h2 : x + 0 ≤ x + y := Rat.add_le_add_left.mpr hy
  have h3 := Rat.le_trans h1 h2
  rw [Rat.add_zero] at h3
  exact h3

private theorem sumRange_zero_of (k : Nat) (f : Nat → Rat) (h : ∀ i, i ≤ k → f i = 0) :
    sumRange k f = 0 := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    dsimp only [sumRange]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _), Rat.add_zero]

private theorem sumRange_eq_single (k j : Nat) (f : Nat → Rat)
    (hj : j ≤ k) (h : ∀ i, i ≤ k → i ≠ j → f i = 0) :
    sumRange k f = f j := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    rw [hj0]; rfl
  | succ k ih =>
    dsimp only [sumRange]
    by_cases hjk : j = k + 1
    · rw [hjk, sumRange_zero_of k f (fun i hi => h i (Nat.le_succ_of_le hi) (by omega)),
          Rat.zero_add]
    · have hjle : j ≤ k := by omega
      rw [ih hjle (fun i hi hne => h i (Nat.le_succ_of_le hi) hne),
          h (k + 1) (Nat.le_refl _) (by omega), Rat.add_zero]

private theorem sumFin_zero_of (k : Nat) (f : Fin k → Rat) (h : ∀ j : Fin k, f j = 0) :
    sumFin k f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun j => f ⟨j.1, by omega⟩) (fun j => h ⟨j.1, by omega⟩), h ⟨k, by omega⟩, Rat.add_zero]

private theorem sumFin_add (k : Nat) (f g : Fin k → Rat) :
    sumFin k (fun j => f j + g j) = sumFin k f + sumFin k g := by
  induction k with
  | zero => dsimp only [sumFin]; rw [Rat.add_zero]
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun j => f ⟨j.1, by omega⟩) (fun j => g ⟨j.1, by omega⟩)]
    rw [Rat.add_assoc, Rat.add_assoc, Rat.add_left_comm (sumFin k (fun j => g ⟨j.1, by omega⟩))]

private theorem sumFin_mul_left (k : Nat) (c : Rat) (f : Fin k → Rat) :
    sumFin k (fun j => c * f j) = c * sumFin k f := by
  induction k with
  | zero => dsimp only [sumFin]; rw [Rat.mul_zero]
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun j => f ⟨j.1, by omega⟩), Rat.mul_add]

private theorem sumFin_congr (k : Nat) {f g : Fin k → Rat} (h : ∀ j : Fin k, f j = g j) :
    sumFin k f = sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun j => h ⟨j.1, by omega⟩), h ⟨k, by omega⟩]

private theorem sumFin_swap (n k : Nat) (F : Fin n → Fin k → Rat) :
    sumFin n (fun i => sumFin k (fun j => F i j)) =
    sumFin k (fun j => sumFin n (fun i => F i j)) := by
  induction k with
  | zero =>
    dsimp only [sumFin]
    exact sumFin_zero_of n (fun _ => 0) (fun _ => rfl)
  | succ k ih =>
    dsimp only [sumFin]
    rw [sumFin_add, ih (fun i j => F i ⟨j.1, by omega⟩)]

private theorem linEval_self_nonneg (n : Nat) (a : Fin n → Rat) : 0 ≤ linEval a a := by
  induction n with
  | zero => dsimp only [linEval, sumFin]; exact Rat.le_refl
  | succ n ih =>
    dsimp only [linEval, sumFin]
    have h1 := ih (fun i => a ⟨i.1, by omega⟩)
    dsimp only [linEval] at h1
    exact rat_add_nonneg h1 (rat_sq_nonneg (a ⟨n, by omega⟩))

private theorem linEval_self_pos (n : Nat) (a : Fin n → Rat) (h : ∃ i : Fin n, a i ≠ 0) :
    0 < linEval a a := by
  induction n with
  | zero => rcases h with ⟨i, _⟩; exact False.elim (Nat.not_lt_zero i.1 i.2)
  | succ n ih =>
    dsimp only [linEval, sumFin]
    rcases h with ⟨i, hi⟩
    by_cases hlt : i.1 < n
    · have h1 := ih (fun j => a ⟨j.1, by omega⟩) ⟨⟨i.1, hlt⟩, hi⟩
      dsimp only [linEval] at h1
      exact rat_add_pos_of_pos_of_nonneg h1 (rat_sq_nonneg (a ⟨n, by omega⟩))
    · have heq : i = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hi
      have h1 := linEval_self_nonneg n (fun j => a ⟨j.1, by omega⟩)
      dsimp only [linEval] at h1
      exact rat_add_pos_of_nonneg_of_pos h1 (rat_sq_pos hi)

private theorem linEval_inSpan {n : Nat} (a : Fin n → Rat) (S : (Fin n → Rat) → Prop)
    (u : Fin n → Rat) (hS : ∀ v, S v → linEval a v = 0) (hu : InSpan S u) :
    linEval a u = 0 := by
  rcases hu with ⟨k, c, vs, hvs, hcoord⟩
  dsimp only [linEval]
  have h1 : sumFin n (fun i => a i * u i) =
      sumFin n (fun i => sumFin k (fun j => c j * (a i * vs j i))) := by
    apply sumFin_congr
    intro i
    rw [hcoord i, ← sumFin_mul_left]
    apply sumFin_congr
    intro j
    rw [← Rat.mul_assoc, Rat.mul_comm (a i) (c j), Rat.mul_assoc]
  rw [h1, sumFin_swap]
  apply sumFin_zero_of
  intro j
  rw [sumFin_mul_left]
  have hj := hS (vs j) (hvs j)
  dsimp only [linEval] at hj
  rw [hj, Rat.mul_zero]

private theorem rat_pow_eq_zero (x : Rat) (m : Nat) (hm : m ≥ 1) (h : x ^ m = 0) : x = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] at h; exact h
    | succ m =>
      rw [Rat.pow_succ] at h
      rcases rat_mul_eq_zero_iff h with hprev | hx
      · exact ih (by omega) hprev
      · exact hx

/-! ## Part 1: General Leading-Term Theorem & Linear-Power Obstruction -/

private theorem fpsPow_leading (f : FPS) (hf0 : f 0 = 0) (m : Nat) :
    (∀ k : Nat, k < m → fpsPow f m k = 0) ∧ fpsPow f m m = (f 1) ^ m := by
  induction m with
  | zero =>
    refine ⟨fun k hk => False.elim (Nat.not_lt_zero k hk), ?_⟩
    dsimp only [fpsPow]; rw [Rat.pow_zero]; rfl
  | succ m ih =>
    rcases ih with ⟨ih_lt, ih_eq⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      dsimp only [fpsPow, fpsMul]
      apply sumRange_zero_of
      intro i hi
      by_cases hi0 : i = 0
      · rw [hi0, hf0, Rat.zero_mul]
      · have hsub : k - i < m := by omega
        rw [ih_lt (k - i) hsub, Rat.mul_zero]
    · dsimp only [fpsPow, fpsMul]
      have h1 : sumRange (m + 1) (fun i => f i * fpsPow f m (m + 1 - i)) =
          f 1 * fpsPow f m (m + 1 - 1) := by
        apply sumRange_eq_single (m + 1) 1 _ (by omega)
        intro i hi hne
        by_cases hi0 : i = 0
        · rw [hi0, hf0, Rat.zero_mul]
        · have hsub : m + 1 - i < m := by omega
          rw [ih_lt (m + 1 - i) hsub, Rat.mul_zero]
      rw [h1, Nat.add_sub_cancel, ih_eq]
      rw [Rat.pow_succ, Rat.mul_comm]

private theorem part1_leading (n m : Nat) (a : Fin n → Rat) (γ : Arc n)
    (hγ0 : ∀ i : Fin n, γ i 0 = 0) :
    (∀ k : Nat, k < m → fpsPow (fpsLin a γ) m k = 0) ∧
    fpsPow (fpsLin a γ) m m = (linEval a (arcTangent γ)) ^ m := by
  have hf0 : fpsLin a γ 0 = 0 := by
    dsimp only [fpsLin, linEval]
    apply sumFin_zero_of
    intro i; rw [hγ0 i, Rat.mul_zero]
  exact fpsPow_leading (fpsLin a γ) hf0 m

private theorem part1_obstruction (n m : Nat) (hm : m ≥ 2) (a : Fin n → Rat)
    (hRem : Arc n → FPS)
    (ha : ∃ i : Fin n, a i ≠ 0)
    (hRem0 : ∀ (γ : Arc n) (k : Nat), (∀ i, γ i 0 = 0) → k ≤ m → hRem γ k = 0) :
    ¬ InSpan
        (fun v => ∃ γ : Arc n, IsSmoothArcAtOrigin γ ∧
          (∀ k : Nat, fpsAdd (fpsPow (fpsLin a γ) m) (hRem γ) k = 0) ∧
          arcTangent γ = v)
        a := by
  intro hspan
  have hzero : linEval a a = 0 := by
    apply linEval_inSpan a _ a _ hspan
    rintro v ⟨γ, hsm, hvan, rfl⟩
    have hm_eq := hvan m
    dsimp only [fpsAdd] at hm_eq
    rw [hRem0 γ m hsm.1 (Nat.le_refl m), (part1_leading n m a γ hsm.1).2, Rat.add_zero] at hm_eq
    exact rat_pow_eq_zero (linEval a (arcTangent γ)) m (by omega) hm_eq
  have hpos := linEval_self_pos n a ha
  rw [hzero] at hpos
  exact Rat.lt_irrefl hpos

/-! ## Part 2: Smoothness Sufficiency (Local Graph Model) -/

private theorem part2_smooth_sufficiency (d : Nat) (a : Fin d → Rat)
    (R : (Fin d → Rat) → FPS)
    (hR : ∀ v : Fin d → Rat, R v 0 = 0 ∧ R v 1 = 0)
    (v : Fin d → Rat) :
    InSpan
      (fun w => ∃ (γ : Arc (d + 1)) (u : Fin d → Rat),
        IsSmoothArcAtOrigin γ ∧
        (∀ k : Nat, γ ⟨d, by omega⟩ k =
          fpsAdd (fpsLin a (fun i => γ ⟨i.1, by omega⟩)) (R u) k) ∧
        arcTangent γ = w)
      (fun i => if h : i.1 < d then v ⟨i.1, h⟩ else linEval a v) := by
  by_cases hv : ∃ i : Fin d, v i ≠ 0
  · let γ : Arc (d + 1) := fun i k =>
      if h : i.1 < d then (if k = 1 then v ⟨i.1, h⟩ else 0)
      else (if k = 1 then linEval a v else 0) + R v k
    have hsm : IsSmoothArcAtOrigin γ := by
      refine ⟨?_, ?_⟩
      · intro i
        dsimp only [γ]
        by_cases h : i.1 < d
        · rw [dif_pos h]; rfl
        · rw [dif_neg h, (hR v).1, if_neg (by omega), Rat.add_zero]
      · rcases hv with ⟨i, hi⟩
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        dsimp only [γ]
        rw [dif_pos i.2]; exact hi
    have hgraph : ∀ k : Nat, γ ⟨d, by omega⟩ k =
        fpsAdd (fpsLin a (fun i => γ ⟨i.1, by omega⟩)) (R v) k := by
      intro k
      dsimp only [γ, fpsAdd, fpsLin]
      rw [dif_neg (by omega)]
      congr 1
      by_cases hk : k = 1
      · rw [if_pos hk]
        dsimp only [linEval]
        apply sumFin_congr
        intro i; rw [dif_pos i.2, if_pos hk]
      · rw [if_neg hk]
        dsimp only [linEval]
        symm
        apply sumFin_zero_of
        intro i; rw [dif_pos i.2, if_neg hk, Rat.mul_zero]
    have htan : arcTangent γ = (fun i => if h : i.1 < d then v ⟨i.1, h⟩ else linEval a v) := by
      funext i
      dsimp only [arcTangent, γ]
      by_cases h : i.1 < d
      · rw [dif_pos h, dif_pos h]; rfl
      · rw [dif_neg h, dif_neg h, (hR v).2, if_pos rfl, Rat.add_zero]
    refine ⟨1, fun _ => 1, fun _ => arcTangent γ, ?_, ?_⟩
    · intro _; exact ⟨γ, v, hsm, hgraph, rfl⟩
    · intro i
      dsimp only [sumFin]
      rw [htan, Rat.zero_add, Rat.one_mul]
  · have hv0 : ∀ i : Fin d, v i = 0 := by
      intro i
      by_cases h : v i = 0
      · exact h
      · exact False.elim (hv ⟨i, h⟩)
    have hlin0 : linEval a v = 0 := by
      dsimp only [linEval]
      apply sumFin_zero_of
      intro i; rw [hv0 i, Rat.mul_zero]
    refine ⟨0, fun j => False.elim (Nat.not_lt_zero j.1 j.2),
            fun j => False.elim (Nat.not_lt_zero j.1 j.2),
            fun j => False.elim (Nat.not_lt_zero j.1 j.2), ?_⟩
    intro i
    dsimp only [sumFin]
    by_cases h : i.1 < d
    · rw [dif_pos h, hv0 ⟨i.1, h⟩]
    · rw [dif_neg h, hlin0]

/-! ## Part 3: Singular Sufficiency on the Quadric Cone `V(xy - z²) ⊂ ℚ³` -/

private def linFPS (c : Rat) : FPS :=
  fun k => if k = 1 then c else 0

private theorem fpsMul_linFPS_zero_left (f : FPS) (k : Nat) :
    fpsMul (linFPS 0) f k = 0 := by
  dsimp only [fpsMul, linFPS]
  apply sumRange_zero_of
  intro i _
  by_cases hi : i = 1
  · rw [if_pos hi, Rat.zero_mul]
  · rw [if_neg hi, Rat.zero_mul]

private theorem fpsMul_linFPS_zero_right (f : FPS) (k : Nat) :
    fpsMul f (linFPS 0) k = 0 := by
  dsimp only [fpsMul, linFPS]
  apply sumRange_zero_of
  intro i _
  by_cases hi : k - i = 1
  · rw [if_pos hi, Rat.mul_zero]
  · rw [if_neg hi, Rat.mul_zero]

private theorem part3_quadric_cone (u : Fin 3 → Rat) :
    InSpan (fun v => ∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onQuadricCone γ ∧ arcTangent γ = v) u := by
  let γ1 : Arc 3 := fun i => if i = 0 then linFPS 1 else linFPS 0
  let γ2 : Arc 3 := fun i => if i = 1 then linFPS 1 else linFPS 0
  let γ3 : Arc 3 := fun _ => linFPS 1
  have h1 : IsSmoothArcAtOrigin γ1 ∧ onQuadricCone γ1 := by
    refine ⟨⟨?_, ⟨0, rat_one_ne_zero⟩⟩, ?_⟩
    · intro ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · intro k
      change fpsMul (linFPS 1) (linFPS 0) k = fpsMul (linFPS 0) (linFPS 0) k
      rw [fpsMul_linFPS_zero_right, fpsMul_linFPS_zero_left]
  have h2 : IsSmoothArcAtOrigin γ2 ∧ onQuadricCone γ2 := by
    refine ⟨⟨?_, ⟨1, rat_one_ne_zero⟩⟩, ?_⟩
    · intro ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · intro k
      change fpsMul (linFPS 0) (linFPS 1) k = fpsMul (linFPS 0) (linFPS 0) k
      rw [fpsMul_linFPS_zero_left, fpsMul_linFPS_zero_left]
  have h3 : IsSmoothArcAtOrigin γ3 ∧ onQuadricCone γ3 := by
    refine ⟨⟨fun _ => rfl, ⟨0, rat_one_ne_zero⟩⟩, fun _ => rfl⟩
  let c : Fin 3 → Rat := fun j =>
    if j.1 = 0 then u 0 - u 2 else if j.1 = 1 then u 1 - u 2 else u 2
  let vs : Fin 3 → Fin 3 → Rat := fun j =>
    if j.1 = 0 then arcTangent γ1 else if j.1 = 1 then arcTangent γ2 else arcTangent γ3
  refine ⟨3, c, vs, ?_, ?_⟩
  · intro ⟨j, hj⟩
    match j, hj with
    | 0, _ => exact ⟨γ1, h1.1, h1.2, rfl⟩
    | 1, _ => exact ⟨γ2, h2.1, h2.2, rfl⟩
    | 2, _ => exact ⟨γ3, h3.1, h3.2, rfl⟩
  · intro ⟨i, hi⟩
    dsimp only [sumFin, c, vs, arcTangent, γ1, γ2, γ3, linFPS]
    match i, hi with
    | 0, _ =>
      change u 0 = (((0 + (u 0 - u 2) * 1) + (u 1 - u 2) * 0) + u 2 * 1)
      rw [Rat.zero_add, Rat.mul_one, Rat.mul_zero, Rat.add_zero, Rat.mul_one, Rat.sub_add_cancel]
    | 1, _ =>
      change u 1 = (((0 + (u 0 - u 2) * 0) + (u 1 - u 2) * 1) + u 2 * 1)
      rw [Rat.mul_zero, Rat.add_zero, Rat.zero_add, Rat.mul_one, Rat.mul_one, Rat.sub_add_cancel]
    | 2, _ =>
      change u 2 = (((0 + (u 0 - u 2) * 0) + (u 1 - u 2) * 0) + u 2 * 1)
      rw [Rat.mul_zero, Rat.add_zero, Rat.mul_zero, Rat.add_zero, Rat.zero_add, Rat.mul_one]

/-! ## Parts 4 & 5: Plane Cusp and Cuspidal Cylinder `V(y² - x³)` -/

private theorem fpsMul_order2 (f g : FPS) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    fpsMul f g 2 = f 1 * g 1 := by
  dsimp only [fpsMul, sumRange]
  rw [hf0, hg0, Rat.zero_mul, Rat.zero_add, Rat.mul_zero, Rat.add_zero]

private theorem fpsMul_order3 (f g : FPS) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    fpsMul f g 3 = f 1 * g 2 + f 2 * g 1 := by
  dsimp only [fpsMul, sumRange]
  rw [hf0, hg0, Rat.zero_mul, Rat.zero_add, Rat.mul_zero, Rat.add_zero]

private theorem fpsMul_at2 (a b : FPS) :
    fpsMul a b 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 := rfl

private theorem fpsMul_at3 (a b : FPS) :
    fpsMul a b 3 = a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 := rfl

private theorem fpsCube_order2 (f : FPS) (hf0 : f 0 = 0) :
    fpsMul f (fpsMul f f) 2 = 0 := by
  have h0 : fpsMul f f 0 = 0 := by dsimp only [fpsMul, sumRange]; rw [hf0, Rat.zero_mul]
  have h1 : fpsMul f f 1 = 0 := by
    dsimp only [fpsMul, sumRange]; rw [hf0, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  rw [fpsMul_at2, hf0, h0, h1, Rat.zero_mul, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero]

private theorem fpsCube_order3 (f : FPS) (hf0 : f 0 = 0) :
    fpsMul f (fpsMul f f) 3 = f 1 * (f 1 * f 1) := by
  have h0 : fpsMul f f 0 = 0 := by dsimp only [fpsMul, sumRange]; rw [hf0, Rat.zero_mul]
  have h1 : fpsMul f f 1 = 0 := by
    dsimp only [fpsMul, sumRange]; rw [hf0, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  have h2 : fpsMul f f 2 = f 1 * f 1 := fpsMul_order2 f f hf0 hf0
  rw [fpsMul_at3, hf0, h0, h1, h2, Rat.zero_mul, Rat.zero_add, Rat.mul_zero, Rat.add_zero, Rat.mul_zero, Rat.add_zero]

private theorem cusp_tangents_zero (fx fy : FPS)
    (hx0 : fx 0 = 0) (hy0 : fy 0 = 0)
    (heq : ∀ k : Nat, fpsMul fy fy k = fpsMul fx (fpsMul fx fx) k) :
    fx 1 = 0 ∧ fy 1 = 0 := by
  have h2 := heq 2
  rw [fpsMul_order2 fy fy hy0 hy0, fpsCube_order2 fx hx0] at h2
  have hy1 : fy 1 = 0 := by
    rcases rat_mul_eq_zero_iff h2 with h | h <;> exact h
  have h3 := heq 3
  rw [fpsMul_order3 fy fy hy0 hy0, fpsCube_order3 fx hx0, hy1,
      Rat.zero_mul, Rat.mul_zero, Rat.add_zero] at h3
  have hx1 : fx 1 = 0 := by
    rcases rat_mul_eq_zero_iff (Eq.symm h3) with h | h
    · exact h
    · rcases rat_mul_eq_zero_iff h with h' | h' <;> exact h'
  exact ⟨hx1, hy1⟩

private theorem part4_plane_cusp :
    ¬ ∃ γ : Arc 2, IsSmoothArcAtOrigin γ ∧ onCusp2 γ := by
  rintro ⟨γ, hsm, hcusp⟩
  have ⟨hx1, hy1⟩ := cusp_tangents_zero (γ 0) (γ 1) (hsm.1 0) (hsm.1 1) hcusp
  rcases hsm.2 with ⟨⟨i, hi⟩, hne⟩
  match i, hi with
  | 0, _ => exact hne hx1
  | 1, _ => exact hne hy1

private theorem part5_cusp_cyl :
    (∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onCuspCyl γ ∧
      arcTangent γ 0 = 0 ∧ arcTangent γ 1 = 0 ∧ arcTangent γ 2 = 1) ∧
    (∀ γ : Arc 3, IsSmoothArcAtOrigin γ → onCuspCyl γ →
      arcTangent γ 0 = 0 ∧ arcTangent γ 1 = 0) ∧
    ¬ InSpan (fun v => ∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onCuspCyl γ ∧ arcTangent γ = v)
        (fun i => if i = 0 then 1 else 0) := by
  have hall : ∀ γ : Arc 3, IsSmoothArcAtOrigin γ → onCuspCyl γ →
      arcTangent γ 0 = 0 ∧ arcTangent γ 1 = 0 :=
    fun γ hsm hcusp => cusp_tangents_zero (γ 0) (γ 1) (hsm.1 0) (hsm.1 1) hcusp
  refine ⟨?_, hall, ?_⟩
  · let γ : Arc 3 := fun i => if i = 2 then linFPS 1 else linFPS 0
    refine ⟨γ, ⟨?_, ⟨2, rat_one_ne_zero⟩⟩, ?_, rfl, rfl, rfl⟩
    · intro ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · intro k
      change fpsMul (linFPS 0) (linFPS 0) k = fpsMul (linFPS 0) (fpsMul (linFPS 0) (linFPS 0)) k
      rw [fpsMul_linFPS_zero_left, fpsMul_linFPS_zero_left]
  · intro hspan
    rcases hspan with ⟨k, c, vs, hvs, hcoord⟩
    have h0 := hcoord 0
    have hsum0 : sumFin k (fun j => c j * vs j 0) = 0 := by
      apply sumFin_zero_of
      intro j
      rcases hvs j with ⟨γ, hsm, hcusp, htan⟩
      have htan0 : vs j 0 = 0 := by rw [← htan]; exact (hall γ hsm hcusp).1
      rw [htan0, Rat.mul_zero]
    rw [hsum0] at h0
    exact rat_one_ne_zero h0

/-! ## Part 6: Whitney's Umbrella `V(x² - y² z) ⊂ ℚ³` -/

private theorem part6_whitney (u : Fin 3 → Rat) :
    InSpan (fun v => ∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onWhitney γ ∧ arcTangent γ = v) u ↔
      u 0 = 0 := by
  constructor
  · rintro ⟨k, c, vs, hvs, hcoord⟩
    rw [hcoord 0]
    apply sumFin_zero_of
    intro j
    rcases hvs j with ⟨γ, hsm, hw, htan⟩
    have h2 := hw 2
    rw [fpsMul_order2 (γ 0) (γ 0) (hsm.1 0) (hsm.1 0)] at h2
    have hyy0 : fpsMul (γ 1) (γ 1) 0 = 0 := by
      dsimp only [fpsMul, sumRange]; rw [hsm.1 1, Rat.zero_mul]
    have hyy1 : fpsMul (γ 1) (γ 1) 1 = 0 := by
      dsimp only [fpsMul, sumRange]; rw [hsm.1 1, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    have hrhs : fpsMul (fpsMul (γ 1) (γ 1)) (γ 2) 2 = 0 := by
      rw [fpsMul_at2, hyy0, hyy1, hsm.1 2, Rat.zero_mul, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
    rw [hrhs] at h2
    have hx1 : γ 0 1 = 0 := by
      rcases rat_mul_eq_zero_iff h2 with h | h <;> exact h
    rw [← htan]; dsimp only [arcTangent]; rw [hx1, Rat.mul_zero]
  · intro hu0
    let γy : Arc 3 := fun i => if i = 1 then linFPS 1 else linFPS 0
    let γz : Arc 3 := fun i => if i = 2 then linFPS 1 else linFPS 0
    have hy : IsSmoothArcAtOrigin γy ∧ onWhitney γy := by
      refine ⟨⟨?_, ⟨1, rat_one_ne_zero⟩⟩, ?_⟩
      · intro ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      · intro k
        change fpsMul (linFPS 0) (linFPS 0) k = fpsMul (fpsMul (linFPS 1) (linFPS 1)) (linFPS 0) k
        rw [fpsMul_linFPS_zero_left, fpsMul_linFPS_zero_right]
    have hz : IsSmoothArcAtOrigin γz ∧ onWhitney γz := by
      refine ⟨⟨?_, ⟨2, rat_one_ne_zero⟩⟩, ?_⟩
      · intro ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      · intro k
        change fpsMul (linFPS 0) (linFPS 0) k = fpsMul (fpsMul (linFPS 0) (linFPS 0)) (linFPS 1) k
        have hzz : fpsMul (linFPS 0) (linFPS 0) = linFPS 0 := by
          funext m; rw [fpsMul_linFPS_zero_left]; dsimp only [linFPS]; split <;> rfl
        rw [hzz, fpsMul_linFPS_zero_left]; dsimp only [linFPS]; split <;> rfl
    let c : Fin 2 → Rat := fun j => if j.1 = 0 then u 1 else u 2
    let vs : Fin 2 → Fin 3 → Rat := fun j => if j.1 = 0 then arcTangent γy else arcTangent γz
    refine ⟨2, c, vs, ?_, ?_⟩
    · intro ⟨j, hj⟩
      match j, hj with
      | 0, _ => exact ⟨γy, hy.1, hy.2, rfl⟩
      | 1, _ => exact ⟨γz, hz.1, hz.2, rfl⟩
    · intro ⟨i, hi⟩
      dsimp only [sumFin, c, vs, arcTangent, γy, γz, linFPS]
      match i, hi with
      | 0, _ =>
        change u 0 = ((0 + u 1 * 0) + u 2 * 0)
        rw [hu0, Rat.mul_zero, Rat.add_zero, Rat.mul_zero, Rat.add_zero]
      | 1, _ =>
        change u 1 = ((0 + u 1 * 1) + u 2 * 0)
        rw [Rat.zero_add, Rat.mul_one, Rat.mul_zero, Rat.add_zero]
      | 2, _ =>
        change u 2 = ((0 + u 1 * 0) + u 2 * 1)
        rw [Rat.mul_zero, Rat.add_zero, Rat.zero_add, Rat.mul_one]

end OMA.P_mo_267016

theorem OMA.solution : type_of% @OMA.S_mo_267016.main :=
  ⟨⟨OMA.P_mo_267016.part1_leading, OMA.P_mo_267016.part1_obstruction⟩,
   OMA.P_mo_267016.part2_smooth_sufficiency,
   OMA.P_mo_267016.part3_quadric_cone,
   OMA.P_mo_267016.part4_plane_cusp,
   OMA.P_mo_267016.part5_cusp_cyl,
   OMA.P_mo_267016.part6_whitney⟩
