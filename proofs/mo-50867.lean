import OMAStatements.S_mo_50867

/-!
# Proof of MO-50867: Embedding Quantum SL(2) into the Quantum Matrices

We prove all four parts of `OMA.S_mo_50867.main` purely constructively (zero `Classical.choice`):
1. Algebraic obstruction for `q ≠ 1` in any connected `ℕ`-graded domain over an integral domain `R`.
2. Sharpness at `q = 1` via the explicit non-scalar unital algebra map into `ℤ[b]`.
3. Canonical PBW linear splitting `ℕ × B_SL ≃ ℕ⁴` and the explicit `(ad, bc)`-leak in `Δ(bc)`.
4. Exact `10`-dimensional degree-`2` coalgebra decomposition `O_q(M_2)_2 = C_2 ⊕ R · det_q`,
   canonical coalgebra section `σ_coalg(bc)`, non-existence of a complementary subcoalgebra
   when `1 + q² = 0`, and the all-degree Peter–Weyl dimension identity.
-/

open OMA.S_mo_50867

namespace OMA.P_mo_50867

/-! ### Basic Ring Lemmas from `IsCommRing` -/

private theorem radd_zero {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x : R) : radd x rzero = x := by
  rw [hR.2.1, hR.2.2.1]

private theorem radd_neg {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x : R) : radd x (rneg x) = rzero := by
  rw [hR.2.1, hR.2.2.2.1]

private theorem rmul_one {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x : R) : rmul x rone = x := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1]

private theorem radd_right_mul {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x y z : R) :
    rmul (radd x y) z = radd (rmul x z) (rmul y z) := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.1 z x, hR.2.2.2.2.2.1 z y]

private theorem radd_left_cancel {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) {a x y : R} (h : radd a x = radd a y) : x = y := by
  have h1 : radd (rneg a) (radd a x) = radd (rneg a) (radd a y) := congrArg (radd (rneg a)) h
  rw [← hR.1, ← hR.1, hR.2.2.2.1, hR.2.2.1, hR.2.2.1] at h1
  exact h1

private theorem rmul_zero {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x : R) : rmul x rzero = rzero := by
  have h : radd (rmul x rzero) (rmul x rzero) = radd (rmul x rzero) rzero := by
    rw [← hR.2.2.2.2.2.2.2, hR.2.2.1, radd_zero hR]
  exact radd_left_cancel hR h

private theorem rzero_mul {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x : R) : rmul rzero x = rzero := by
  rw [hR.2.2.2.2.2.1, rmul_zero hR]

private theorem rneg_unique {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) {x y : R} (h : radd x y = rzero) : y = rneg x := by
  have h1 : radd x y = radd x (rneg x) := h.trans (radd_neg hR x).symm
  exact radd_left_cancel hR h1

private theorem rmul_neg {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x y : R) :
    rmul x (rneg y) = rneg (rmul x y) := by
  refine rneg_unique hR ?_
  rw [← hR.2.2.2.2.2.2.2, radd_neg hR, rmul_zero hR]

private theorem rneg_mul {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x y : R) :
    rmul (rneg x) y = rneg (rmul x y) := by
  rw [hR.2.2.2.2.2.1, rmul_neg hR, hR.2.2.2.2.2.1]

private theorem rneg_neg {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x : R) : rneg (rneg x) = x :=
  (rneg_unique hR (hR.2.2.2.1 x)).symm

private theorem rneg_zero {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) : rneg rzero = rzero :=
  (rneg_unique hR (hR.2.2.1 rzero)).symm

private theorem rneg_add {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x y : R) :
    rneg (radd x y) = radd (rneg x) (rneg y) := by
  symm
  refine rneg_unique hR ?_
  rw [hR.1, ← hR.1 y (rneg x) (rneg y), hR.2.1 y (rneg x), hR.1 (rneg x) y (rneg y),
      radd_neg hR y, radd_zero hR, radd_neg hR x]

private theorem rsub_eq_zero {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) {x y : R} (h : rsub radd rneg x y = rzero) :
    x = y := by
  have h1 : radd (rsub radd rneg x y) y = radd rzero y := congrArg (fun z => radd z y) h
  unfold rsub at h1
  rw [hR.1, hR.2.2.2.1, radd_zero hR, hR.2.2.1] at h1
  exact h1

private theorem rsub_add_cancel {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x y : R) :
    radd (rsub radd rneg x y) y = x := by
  unfold rsub
  rw [hR.1, hR.2.2.2.1, radd_zero hR]

private theorem rsub_self {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone : R}
    (hR : IsCommRing R radd rmul rneg rzero rone) (x : R) :
    rsub radd rneg x x = rzero := radd_neg hR x

/-! ### Part 1: Algebraic Obstruction for `q ≠ 1` -/

private theorem scalar_q_comm_vanish {R : Type} {radd rmul : R → R → R} {rneg : R → R} {rzero rone q : R}
    (hDom : IsIntegralDomain R radd rmul rneg rzero rone) (hq : q ≠ rone)
    {x y : R} (h : rmul x y = rmul q (rmul y x)) : rmul x y = rzero := by
  have hR := hDom.1
  have h' : rmul x y = rmul q (rmul x y) :=
    h.trans (congrArg (rmul q) (hR.2.2.2.2.2.1 y x))
  have h1 : rmul (rsub radd rneg rone q) (rmul x y) = rzero := by
    unfold rsub
    rw [radd_right_mul hR, hR.2.2.2.2.2.2.1, rneg_mul hR, ← h']
    exact radd_neg hR _
  rcases hDom.2.2 _ _ h1 with hsub | hxy
  · exfalso
    exact hq (rsub_eq_zero hR hsub).symm
  · exact hxy

private theorem part1_obstruction
    {R V : Type}
    (radd rmul : R → R → R) (rneg : R → R) (rzero rone q : R)
    (vzero : V) (vadd : V → V → V) (vneg : V → V) (smul : R → V → V)
    (gmul : (Nat → V) → (Nat → V) → (Nat → V))
    (gone : Nat → V) (c0 : (Nat → V) → R)
    (hDom : IsIntegralDomain R radd rmul rneg rzero rone)
    (decR : ∀ x y : R, x = y ∨ x ≠ y)
    (decV : ∀ u v : V, u = v ∨ u ≠ v)
    (hq : q ≠ rone)
    (hG : IsConnectedGradedDomain radd rmul rneg rzero rone vzero vadd vneg smul gmul gone c0)
    (A B C D : Nat → V)
    (hFA : HasFiniteSupport vzero A) (hFB : HasFiniteSupport vzero B)
    (hFC : HasFiniteSupport vzero C) (hFD : HasFiniteSupport vzero D)
    (hAB : ∀ m, gmul A B m = smul q (gmul B A m))
    (hAC : ∀ m, gmul A C m = smul q (gmul C A m))
    (hBD : ∀ m, gmul B D m = smul q (gmul D B m))
    (hCD : ∀ m, gmul C D m = smul q (gmul D C m))
    (hDet : ∀ m, vadd (gmul A D m) (vneg (smul q (gmul B C m))) = gone m) :
    (∀ m, 1 ≤ m → A m = vzero ∧ B m = vzero ∧ C m = vzero ∧ D m = vzero) ∧
    (((∀ m, B m = vzero) ∧ (∀ m, C m = vzero) ∧ rmul (c0 A) (c0 D) = rone) ∨
     ((∀ m, A m = vzero) ∧ (∀ m, D m = vzero) ∧ rneg (rmul q (rmul (c0 B) (c0 C))) = rone)) := by
  have hR := hDom.1
  rcases hG with ⟨hVadd0, hVneg, hVassoc, hSmulAdd, hSmulMul, hSmul1, hSmulNeg, hTorsion,
    hC0One, hOneHi, hC0Zero, hC0Mul, hC0Smul, hC0Add, hC0Neg,
    hLowL, hLowR, hMulZeroR, hMulZeroL, hTopDom⟩
  have hSmul0 : ∀ v : V, smul rzero v = vzero := fun v => by
    have hs := hSmulAdd rzero rzero v
    rw [hR.2.2.1] at hs
    have h3 := congrArg (vadd (vneg (smul rzero v))) hs
    rw [hVneg, ← hVassoc, hVneg, hVadd0] at h3
    exact h3.symm
  have hVadd_neg : ∀ v : V, vadd v (vneg v) = vzero := fun v => by
    have := hSmulAdd rone (rneg rone) v
    rw [radd_neg hR, hSmul1, hSmulNeg, hSmul1, hSmul0] at this
    exact this.symm
  have hVadd_zero : ∀ v : V, vadd v vzero = v := fun v => by
    have := hSmulAdd rone rzero v
    rw [radd_zero hR, hSmul1, hSmul0] at this
    exact this.symm
  -- Helper: if smul a v = smul q (smul a v) with a ≠ 0, then v = vzero
  have hKill : ∀ (a : R) (v : V), a ≠ rzero → smul a v = smul q (smul a v) → v = vzero := by
    intro a v ha hqeq
    have h1 : smul (rmul (rsub radd rneg rone q) a) v = vzero := by
      rw [hSmulMul]
      unfold rsub
      rw [hSmulAdd, hSmul1, hSmulNeg, ← hqeq, hVadd_neg]
    rcases hTorsion _ _ h1 with hqa | hv
    · exfalso
      rcases hDom.2.2 _ _ hqa with hsub | ha0
      · exact hq (rsub_eq_zero hR hsub).symm
      · exact ha ha0
    · exact hv
  -- Helper: strong induction showing Y vanishes in all degrees when c0 X ≠ 0 and c0 Y = 0
  have hVanishRight : ∀ (X Y : Nat → V),
      c0 X ≠ rzero → c0 Y = rzero →
      (∀ m, gmul X Y m = smul q (gmul Y X m)) → ∀ m, Y m = vzero := by
    intro X Y hX0 hY0 hXY
    have hStr : ∀ n, ∀ k, k ≤ n → Y k = vzero := by
      intro n
      induction n with
      | zero =>
        intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        exact (hC0Zero Y).1 hY0
      | succ n ih =>
        intro k hk
        cases Nat.lt_or_eq_of_le hk with
        | inl hlt => exact ih k (by omega)
        | inr heq =>
          subst heq
          have hlt0 : ∀ j, j < n + 1 → Y j = vzero := fun j hj => ih j (by omega)
          have h1 := hXY (n + 1)
          rw [hLowL X Y (n + 1) hlt0, hLowR X Y (n + 1) hlt0] at h1
          exact hKill (c0 X) (Y (n + 1)) hX0 h1
    exact fun m => hStr m m (Nat.le_refl m)
  have hVanishLeft : ∀ (X Y : Nat → V),
      c0 Y ≠ rzero → c0 X = rzero →
      (∀ m, gmul X Y m = smul q (gmul Y X m)) → ∀ m, X m = vzero := by
    intro X Y hY0 hX0 hXY
    have hStr : ∀ n, ∀ k, k ≤ n → X k = vzero := by
      intro n
      induction n with
      | zero =>
        intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        exact (hC0Zero X).1 hX0
      | succ n ih =>
        intro k hk
        cases Nat.lt_or_eq_of_le hk with
        | inl hlt => exact ih k (by omega)
        | inr heq =>
          subst heq
          have hlt0 : ∀ j, j < n + 1 → X j = vzero := fun j hj => ih j (by omega)
          have h1 := hXY (n + 1)
          rw [hLowR Y X (n + 1) hlt0, hLowL Y X (n + 1) hlt0] at h1
          exact hKill (c0 Y) (X (n + 1)) hY0 h1
    exact fun m => hStr m m (Nat.le_refl m)
  -- Helper: top-degree induction showing X, Y have no positive-degree terms when X 0 ≠ 0, Y 0 ≠ 0,
  -- and ∀ m ≥ 1, gmul X Y m = vzero
  have hScalarPair : ∀ (X Y : Nat → V),
      HasFiniteSupport vzero X → HasFiniteSupport vzero Y →
      X 0 ≠ vzero → Y 0 ≠ vzero →
      (∀ m, 1 ≤ m → gmul X Y m = vzero) →
      (∀ m, 1 ≤ m → X m = vzero ∧ Y m = vzero) := by
    intro X Y ⟨NX, hNX⟩ ⟨NY, hNY⟩ hX0 hY0 hProd0
    have hInd : ∀ M NX' NY', NX' + NY' = M →
        (∀ k, NX' < k → X k = vzero) → (∀ k, NY' < k → Y k = vzero) →
        (∀ m, 1 ≤ m → X m = vzero ∧ Y m = vzero) := by
      intro M
      induction M with
      | zero =>
        intro NX' NY' hsum hNX' hNY' m hm
        exact ⟨hNX' m (by omega), hNY' m (by omega)⟩
      | succ M ih =>
        intro NX' NY' hsum hNX' hNY'
        cases NX' with
        | zero =>
          cases NY' with
          | zero => omega
          | succ NY'' =>
            rcases decV (Y (NY'' + 1)) vzero with hYz | hYnz
            · exact ih 0 NY'' (by omega) hNX' (fun k hk => by
                cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with
                | inl hlt => exact hNY' k hlt
                | inr heq => rw [← heq]; exact hYz)
            · exfalso
              have hne := hTopDom X Y 0 (NY'' + 1) hX0 hNX' hYnz hNY'
              exact hne (hProd0 (0 + (NY'' + 1)) (by omega))
        | succ NX'' =>
          rcases decV (X (NX'' + 1)) vzero with hXz | hXnz
          · exact ih NX'' NY' (by omega) (fun k hk => by
              cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with
              | inl hlt => exact hNX' k hlt
              | inr heq => rw [← heq]; exact hXz) hNY'
          · cases NY' with
            | zero =>
              exfalso
              have hne := hTopDom X Y (NX'' + 1) 0 hXnz hNX' hY0 hNY'
              exact hne (hProd0 ((NX'' + 1) + 0) (by omega))
            | succ NY'' =>
              rcases decV (Y (NY'' + 1)) vzero with hYz | hYnz
              · exact ih (NX'' + 1) NY'' (by omega) hNX' (fun k hk => by
                  cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with
                  | inl hlt => exact hNY' k hlt
                  | inr heq => rw [← heq]; exact hYz)
              · exfalso
                have hne := hTopDom X Y (NX'' + 1) (NY'' + 1) hXnz hNX' hYnz hNY'
                exact hne (hProd0 ((NX'' + 1) + (NY'' + 1)) (by omega))
    exact hInd (NX + NY) NX NY rfl hNX hNY
  -- Degree-0 equations
  have h0AB : rmul (c0 A) (c0 B) = rzero := by
    have h := congrArg c0 (funext hAB)
    rw [hC0Mul, hC0Smul, hC0Mul] at h
    exact scalar_q_comm_vanish hDom hq h
  have h0AC : rmul (c0 A) (c0 C) = rzero := by
    have h := congrArg c0 (funext hAC)
    rw [hC0Mul, hC0Smul, hC0Mul] at h
    exact scalar_q_comm_vanish hDom hq h
  have h0BD : rmul (c0 B) (c0 D) = rzero := by
    have h := congrArg c0 (funext hBD)
    rw [hC0Mul, hC0Smul, hC0Mul] at h
    exact scalar_q_comm_vanish hDom hq h
  have h0CD : rmul (c0 C) (c0 D) = rzero := by
    have h := congrArg c0 (funext hCD)
    rw [hC0Mul, hC0Smul, hC0Mul] at h
    exact scalar_q_comm_vanish hDom hq h
  have h0Det : radd (rmul (c0 A) (c0 D)) (rneg (rmul q (rmul (c0 B) (c0 C)))) = rone := by
    have h := congrArg c0 (funext hDet)
    rw [hC0Add, hC0Neg, hC0Smul, hC0Mul, hC0Mul, hC0One] at h
    exact h
  -- Case split on c0 A = 0 vs c0 A ≠ 0
  rcases decR (c0 A) rzero with hA0 | hAnz
  · -- Case 2: c0 A = 0 => -q b0 c0 = 1 => b0 ≠ 0, c0' ≠ 0, d0 = 0
    have hBC1 : rneg (rmul q (rmul (c0 B) (c0 C))) = rone := by
      rw [hA0, rzero_mul hR, hR.2.2.1] at h0Det
      exact h0Det
    have hBnz : c0 B ≠ rzero := fun hB0 => by
      rw [hB0, rzero_mul hR, rmul_zero hR, rneg_zero hR] at hBC1
      exact hDom.2.1 hBC1.symm
    have hCnz : c0 C ≠ rzero := fun hC0 => by
      rw [hC0, rmul_zero hR, rmul_zero hR, rneg_zero hR] at hBC1
      exact hDom.2.1 hBC1.symm
    have hqnz : q ≠ rzero := fun hq0 => by
      rw [hq0, rzero_mul hR, rneg_zero hR] at hBC1
      exact hDom.2.1 hBC1.symm
    have hD0 : c0 D = rzero := by
      rcases hDom.2.2 _ _ h0BD with hB0 | hD0
      · exact False.elim (hBnz hB0)
      · exact hD0
    have hAall : ∀ m, A m = vzero := hVanishLeft A B hBnz hA0 hAB
    have hDall : ∀ m, D m = vzero := hVanishRight B D hBnz hD0 hBD
    have hBCzero : ∀ m, 1 ≤ m → gmul B C m = vzero := by
      intro m hm
      have h := hDet m
      rw [hMulZeroL A D hAall m, hVadd0, hOneHi m hm] at h
      have hneg : smul (rneg q) (gmul B C m) = vzero := by
        rw [hSmulNeg]; exact h
      rcases hTorsion _ _ hneg with hnq | hbc
      · exfalso
        have hq0 : q = rzero := by
          have := congrArg rneg hnq
          rw [rneg_neg hR, rneg_zero hR] at this
          exact this
        exact hqnz hq0
      · exact hbc
    have hB0nz : B 0 ≠ vzero := fun h => hBnz ((hC0Zero B).2 h)
    have hC0nz : C 0 ≠ vzero := fun h => hCnz ((hC0Zero C).2 h)
    have hBCsc := hScalarPair B C hFB hFC hB0nz hC0nz hBCzero
    refine ⟨fun m hm => ⟨hAall m, (hBCsc m hm).1, (hBCsc m hm).2, hDall m⟩,
            Or.inr ⟨hAall, hDall, hBC1⟩⟩
  · -- Case 1: c0 A ≠ 0 => b0 = 0, c0' = 0, a0 d0 = 1 => d0 ≠ 0
    have hB0 : c0 B = rzero := by
      rcases hDom.2.2 _ _ h0AB with hA0 | hB0
      · exact False.elim (hAnz hA0)
      · exact hB0
    have hC0 : c0 C = rzero := by
      rcases hDom.2.2 _ _ h0AC with hA0 | hC0
      · exact False.elim (hAnz hA0)
      · exact hC0
    have hAD1 : rmul (c0 A) (c0 D) = rone := by
      rw [hB0, rzero_mul hR, rmul_zero hR, rneg_zero hR, radd_zero hR] at h0Det
      exact h0Det
    have hDnz : c0 D ≠ rzero := fun hD0 => by
      rw [hD0, rmul_zero hR] at hAD1
      exact hDom.2.1 hAD1.symm
    have hBall : ∀ m, B m = vzero := hVanishRight A B hAnz hB0 hAB
    have hCall : ∀ m, C m = vzero := hVanishRight A C hAnz hC0 hAC
    have hADzero : ∀ m, 1 ≤ m → gmul A D m = vzero := by
      intro m hm
      have h := hDet m
      rw [hMulZeroL B C hBall m, hOneHi m hm] at h
      have hsq0 : smul q vzero = vzero := by
        rw [← hSmul0 vzero, ← hSmulMul, rmul_zero hR, hSmul0]
      have hnv0 : vneg vzero = vzero := by
        have := hVadd_neg vzero
        rw [hVadd0] at this
        exact this
      rw [hsq0, hnv0, hVadd_zero] at h
      exact h
    have hA0nz : A 0 ≠ vzero := fun h => hAnz ((hC0Zero A).2 h)
    have hD0nz : D 0 ≠ vzero := fun h => hDnz ((hC0Zero D).2 h)
    have hADsc := hScalarPair A D hFA hFD hA0nz hD0nz hADzero
    refine ⟨fun m hm => ⟨(hADsc m hm).1, hBall m, hCall m, (hADsc m hm).2⟩,
            Or.inl ⟨hBall, hCall, hAD1⟩⟩

/-! ### Part 2: Sharpness at `q = 1` -/

private theorem polyMulAux_zero_right (f : Nat → Int) (n : Nat) :
    ∀ k, polyMulAux f polyZero n k = 0 := by
  intro k
  induction k with
  | zero => simp [polyMulAux, polyZero]
  | succ k ih => simp [polyMulAux, polyZero, ih]

private theorem polyMulAux_zero_left (g : Nat → Int) (n : Nat) :
    ∀ k, polyMulAux polyZero g n k = 0 := by
  intro k
  induction k with
  | zero => simp [polyMulAux, polyZero]
  | succ k ih => simp [polyMulAux, polyZero, ih]

private theorem polyMulAux_one_left (g : Nat → Int) (n : Nat) :
    ∀ k, polyMulAux polyOne g n k = g n := by
  intro k
  induction k with
  | zero => simp [polyMulAux, polyOne]
  | succ k ih => simp [polyMulAux, polyOne, ih]

private theorem polyMulAux_one_right (f : Nat → Int) (n : Nat) :
    ∀ k, k ≤ n → polyMulAux f polyOne n k = if k = n then f n else 0 := by
  intro k hk
  induction k with
  | zero =>
    cases n with
    | zero => simp [polyMulAux, polyOne]
    | succ n => simp [polyMulAux, polyOne]
  | succ k ih =>
    have hih := ih (by omega)
    have hne : k ≠ n := by omega
    simp only [hne, ↓reduceIte] at hih
    simp only [polyMulAux, hih, Int.zero_add]
    cases Nat.lt_or_eq_of_le hk with
    | inl hlt =>
      have hpos : n - (k + 1) = (n - (k + 2)) + 1 := by omega
      have hne2 : k + 1 ≠ n := by omega
      rw [hpos]
      simp [polyOne, hne2]
    | inr heq =>
      subst heq
      simp [polyOne]

private theorem part2_q1_sharp :
    (∀ m, polyMul polyOne polyB m = 1 * polyMul polyB polyOne m) ∧
    (∀ m, polyMul polyOne polyZero m = 1 * polyMul polyZero polyOne m) ∧
    (∀ m, polyMul polyB polyOne m = 1 * polyMul polyOne polyB m) ∧
    (∀ m, polyMul polyZero polyOne m = 1 * polyMul polyOne polyZero m) ∧
    (∀ m, polyMul polyOne polyOne m - 1 * polyMul polyB polyZero m = polyOne m) ∧
    polyB 1 ≠ 0 := by
  have h1B : ∀ m, polyMul polyOne polyB m = polyB m := fun m => polyMulAux_one_left polyB m m
  have hB1 : ∀ m, polyMul polyB polyOne m = polyB m := fun m => by
    have h := polyMulAux_one_right polyB m m (Nat.le_refl m)
    simp only [↓reduceIte] at h
    exact h
  have h1Z : ∀ m, polyMul polyOne polyZero m = 0 := fun m => polyMulAux_zero_right polyOne m m
  have hZ1 : ∀ m, polyMul polyZero polyOne m = 0 := fun m => polyMulAux_zero_left polyOne m m
  have hBZ : ∀ m, polyMul polyB polyZero m = 0 := fun m => polyMulAux_zero_right polyB m m
  have h11 : ∀ m, polyMul polyOne polyOne m = polyOne m := fun m => polyMulAux_one_left polyOne m m
  refine ⟨fun m => by rw [h1B, hB1, Int.one_mul],
          fun m => by rw [h1Z, hZ1, Int.one_mul],
          fun m => by rw [hB1, h1B, Int.one_mul],
          fun m => by rw [hZ1, h1Z, Int.one_mul],
          fun m => by rw [h11, hBZ]; omega,
          by decide⟩

/-! ### Part 3: Canonical PBW Splitting & Non-Subcoalgebra Failure -/

private theorem part3_pbw :
    (∀ m p, (p.1 = 0 ∨ p.2.2.2 = 0) → pbwSplit (pbwCombine m p) = (m, p)) ∧
    (∀ q, pbwCombine (pbwSplit q).1 (pbwSplit q).2 = q ∧
          ((pbwSplit q).2.1 = 0 ∨ (pbwSplit q).2.2.2.2 = 0)) ∧
    (∀ {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone q qInv : R),
      rone ≠ rzero →
      delta2 radd rmul rneg rzero rone q qInv (basis10 rzero rone ⟨5, by decide⟩)
        ⟨3, by decide⟩ ⟨5, by decide⟩ ≠ rzero) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m ⟨i, j, k, l⟩ hp
    simp only [pbwSplit, pbwCombine]
    rcases hp with hi | hl
    · simp only at hi; subst hi
      have hm : min (0 + m) (l + m) = m := by omega
      rw [hm]
      have h1 : 0 + m - m = 0 := by omega
      have h2 : l + m - m = l := by omega
      rw [h1, h2]
    · simp only at hl; subst hl
      have hm : min (i + m) (0 + m) = m := by omega
      rw [hm]
      have h1 : i + m - m = i := by omega
      have h2 : 0 + m - m = 0 := by omega
      rw [h1, h2]
  · intro ⟨i, j, k, l⟩
    simp only [pbwSplit, pbwCombine]
    constructor
    · have h1 : i - min i l + min i l = i := by omega
      have h2 : l - min i l + min i l = l := by omega
      rw [h1, h2]
    · omega
  · intro R radd rmul rneg rzero rone q qInv h10
    change basis10 rzero rone ⟨5, by decide⟩ ⟨5, by decide⟩ ≠ rzero
    simp only [basis10, ↓reduceIte]
    exact h10

/-! ### Part 4: Canonical Coalgebra / Peter–Weyl Decomposition & Exact `1 + q² ≠ 0` Threshold -/

private theorem part4a_det_grouplike {R : Type} (radd rmul : R → R → R) (rneg : R → R)
    (rzero rone q qInv : R)
    (hR : IsCommRing R radd rmul rneg rzero rone) (hqInv : rmul q qInv = rone) :
    (∀ i j : Fin 10,
      delta2 radd rmul rneg rzero rone q qInv (det2Vec rneg rzero rone q) i j =
        rmul (det2Vec rneg rzero rone q i) (det2Vec rneg rzero rone q j)) ∧
    eps2 radd (det2Vec rneg rzero rone q) = rone := by
  have hqInvq : rmul qInv q = rone := by rw [hR.2.2.2.2.2.1, hqInv]
  have hDet55 : radd rone (rmul (rsub radd rneg qInv q) (rneg q)) = rmul (rneg q) (rneg q) := by
    unfold rsub
    rw [radd_right_mul hR, rmul_neg hR qInv q, hqInvq, ← hR.1, radd_neg hR, hR.2.2.1]
  have hDet21 : radd rone (rmul qInv (rneg q)) = rzero := by
    rw [rmul_neg hR, hqInvq, radd_neg hR]
  have hz0 : rmul rzero rzero = rzero := rmul_zero hR rzero
  have hzc2 : rmul (radd rone (rmul qInv qInv)) rzero = rzero := rmul_zero hR _
  have hzq0 : rmul qInv rzero = rzero := rmul_zero hR qInv
  have h1q : rneg q = rmul rone (rneg q) := (hR.2.2.2.2.2.2.1 (rneg q)).symm
  have hq1 : rneg q = rmul (rneg q) rone := (rmul_one hR (rneg q)).symm
  have h11 : rone = rmul rone rone := (rmul_one hR rone).symm
  constructor
  · intro ⟨iv, hiv⟩ ⟨jv, hjv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7 ∨ iv = 8 ∨ iv = 9 := by omega
    have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7 ∨ jv = 8 ∨ jv = 9 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [delta2, det2Vec] <;>
    first
      | exact hz0.symm
      | exact (rmul_zero hR _).symm
      | exact (rzero_mul hR _).symm
      | exact hzc2.trans hz0.symm
      | exact hzc2.trans (rmul_zero hR _).symm
      | exact hzc2.trans (rzero_mul hR _).symm
      | exact hzq0.trans hz0.symm
      | exact hzq0.trans (rmul_zero hR _).symm
      | exact hzq0.trans (rzero_mul hR _).symm
      | exact hDet21.trans hz0.symm
      | exact h11
      | exact h1q
      | exact hq1
      | exact hDet55
  · simp only [eps2, det2Vec]
    rw [hR.2.2.1, radd_zero hR]

private theorem part4b_c2_subcoalgebra {R : Type} (radd rmul : R → R → R) (rneg : R → R)
    (rzero rone q qInv : R)
    (hR : IsCommRing R radd rmul rneg rzero rone) (hqInv : rmul q qInv = rone) :
    ∀ v : Fin 10 → R, harmonicFunctional radd rmul rneg q v = rzero →
      (∀ j : Fin 10,
        harmonicFunctional radd rmul rneg q
          (fun i => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero) ∧
      (∀ i : Fin 10,
        harmonicFunctional radd rmul rneg q
          (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero) := by
  have hKey55 : ∀ a b : R,
      rsub radd rneg b (rmul q (radd a (rmul (rsub radd rneg qInv q) b))) =
        rmul (rneg q) (rsub radd rneg a (rmul q b)) := by
    intro a b
    unfold rsub
    rw [radd_right_mul hR, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.2.2,
        ← hR.2.2.2.2.1 q qInv b, hqInv, hR.2.2.2.2.2.2.1,
        rneg_mul hR q b, rmul_neg hR q (rmul q b),
        rneg_add hR, rneg_add hR, rneg_neg hR,
        ← hR.1 b (rneg (rmul q a)) (radd (rneg b) (rmul q (rmul q b))),
        hR.2.1 b (rneg (rmul q a)), hR.1 (rneg (rmul q a)) b (radd (rneg b) (rmul q (rmul q b))),
        ← hR.1 b (rneg b) (rmul q (rmul q b)), radd_neg hR b, hR.2.2.1,
        hR.2.2.2.2.2.2.2, rneg_mul hR q a, rneg_mul hR q (rneg (rmul q b)),
        rmul_neg hR q (rmul q b), rneg_neg hR]
  have hZeroF : rsub radd rneg rzero (rmul q rzero) = rzero := by
    unfold rsub; rw [rmul_zero hR, rneg_zero hR, hR.2.2.1]
  have hCancelF : ∀ x : R, rsub radd rneg x (rmul q (rmul qInv x)) = rzero := fun x => by
    rw [← hR.2.2.2.2.1 q qInv x, hqInv, hR.2.2.2.2.2.2.1]; exact rsub_self hR x
  intro v hv
  constructor
  · intro ⟨jv, hjv⟩
    have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7 ∨ jv = 8 ∨ jv = 9 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [harmonicFunctional, delta2]
    · exact hZeroF
    · exact hZeroF
    · exact hCancelF _
    · exact hv
    · exact hZeroF
    · rw [hKey55]; change rmul (rneg q) (harmonicFunctional radd rmul rneg q v) = rzero
      rw [hv, rmul_zero hR]
    · exact hCancelF _
    · exact hZeroF
    · exact hZeroF
    · exact hZeroF
  · intro ⟨iv, hiv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7 ∨ iv = 8 ∨ iv = 9 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [harmonicFunctional, delta2]
    · exact hZeroF
    · exact hCancelF _
    · exact hZeroF
    · exact hv
    · exact hZeroF
    · rw [hKey55]; change rmul (rneg q) (harmonicFunctional radd rmul rneg q v) = rzero
      rw [hv, rmul_zero hR]
    · exact hZeroF
    · exact hZeroF
    · exact hCancelF _
    · exact hZeroF

private theorem part4c_direct_sum {R : Type} (radd rmul : R → R → R) (rneg : R → R)
    (rzero rone q : R) (hR : IsCommRing R radd rmul rneg rzero rone) :
    ∀ inv1q2 : R, rmul inv1q2 (radd rone (rmul q q)) = rone →
      (∀ v : Fin 10 → R,
        let lam := rmul inv1q2 (harmonicFunctional radd rmul rneg q v)
        let w : Fin 10 → R := fun i => rsub radd rneg (v i) (rmul lam (det2Vec rneg rzero rone q i))
        harmonicFunctional radd rmul rneg q w = rzero ∧
        (∀ i : Fin 10, radd (w i) (rmul lam (det2Vec rneg rzero rone q i)) = v i)) ∧
      (let s_ad := rmul inv1q2 q
       let s_bc := inv1q2
       let s_1 := rneg (rmul inv1q2 q)
       let s_vec : Fin 10 → R := fun i =>
         if i = ⟨3, by decide⟩ then s_ad else if i = ⟨5, by decide⟩ then s_bc else rzero
       harmonicFunctional radd rmul rneg q s_vec = rzero ∧
       radd s_1 (eps2 radd s_vec) = rzero ∧
       radd s_1 s_ad = rzero ∧
       radd (rmul q s_ad) s_bc = rone) := by
  intro inv1q2 hinv
  constructor
  · intro v
    dsimp only
    constructor
    · simp only [harmonicFunctional, det2Vec]
      unfold rsub
      let a := v ⟨3, by decide⟩
      let b := v ⟨5, by decide⟩
      let fv := radd a (rneg (rmul q b))
      let lam := rmul inv1q2 fv
      change radd (radd a (rneg (rmul lam rone))) (rneg (rmul q (radd b (rneg (rmul lam (rneg q)))))) = rzero
      have h1 : radd (radd a (rneg (rmul lam rone))) (rneg (rmul q (radd b (rneg (rmul lam (rneg q)))))) =
          radd fv (rneg (radd lam (rmul q (rmul lam q)))) := by
        rw [rmul_one hR, rmul_neg hR, rneg_neg hR, hR.2.2.2.2.2.2.2, rneg_add hR,
            hR.1 a (rneg lam) (radd (rneg (rmul q b)) (rneg (rmul q (rmul lam q)))),
            ← hR.1 (rneg lam) (rneg (rmul q b)) (rneg (rmul q (rmul lam q))),
            hR.2.1 (rneg lam) (rneg (rmul q b)),
            hR.1 (rneg (rmul q b)) (rneg lam) (rneg (rmul q (rmul lam q))),
            ← hR.1 a (rneg (rmul q b)), ← rneg_add hR]
      have h2 : radd lam (rmul q (rmul lam q)) = fv := by
        calc radd lam (rmul q (rmul lam q))
            = radd (rmul lam rone) (rmul lam (rmul q q)) := by
              rw [rmul_one hR, hR.2.2.2.2.2.1 q (rmul lam q), hR.2.2.2.2.1]
          _ = rmul lam (radd rone (rmul q q)) := (hR.2.2.2.2.2.2.2 _ _ _).symm
          _ = rmul (rmul inv1q2 (radd rone (rmul q q))) fv := by
              change rmul (rmul inv1q2 fv) (radd rone (rmul q q)) = _
              rw [hR.2.2.2.2.1, hR.2.2.2.2.2.1 fv, ← hR.2.2.2.2.1]
          _ = fv := by rw [hinv, hR.2.2.2.2.2.2.1]
      rw [h1, h2, radd_neg hR]
    · intro i
      exact rsub_add_cancel hR _ _
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [harmonicFunctional]
      have h53 : (⟨5, by decide⟩ : Fin 10) ≠ ⟨3, by decide⟩ := by decide
      simp only [↓reduceIte, h53, hR.2.2.2.2.2.1 q inv1q2]
      exact rsub_self hR _
    · simp only [eps2]
      have h03 : (⟨0, by decide⟩ : Fin 10) ≠ ⟨3, by decide⟩ := by decide
      have h05 : (⟨0, by decide⟩ : Fin 10) ≠ ⟨5, by decide⟩ := by decide
      have h93 : (⟨9, by decide⟩ : Fin 10) ≠ ⟨3, by decide⟩ := by decide
      have h95 : (⟨9, by decide⟩ : Fin 10) ≠ ⟨5, by decide⟩ := by decide
      simp only [h03, h05, h93, h95, ↓reduceIte, hR.2.2.1, radd_zero hR, hR.2.2.2.1]
    · exact hR.2.2.2.1 _
    · calc radd (rmul q (rmul inv1q2 q)) inv1q2
          = radd (rmul inv1q2 rone) (rmul inv1q2 (rmul q q)) := by
            rw [hR.2.1, rmul_one hR, hR.2.2.2.2.2.1 q (rmul inv1q2 q), hR.2.2.2.2.1]
        _ = rmul inv1q2 (radd rone (rmul q q)) := (hR.2.2.2.2.2.2.2 _ _ _).symm
        _ = rone := hinv

private theorem part4d_degenerate {R : Type} (radd rmul : R → R → R) (rneg : R → R)
    (rzero rone q qInv : R)
    (hR : IsCommRing R radd rmul rneg rzero rone) (hqInv : rmul q qInv = rone) :
    radd rone (rmul q q) = rzero → rone ≠ rzero →
    ¬ ∃ ψ : (Fin 10 → R) → R,
        (∀ u v, ψ (fun i => radd (u i) (v i)) = radd (ψ u) (ψ v)) ∧
        (∀ c u, ψ (fun i => rmul c (u i)) = rmul c (ψ u)) ∧
        ψ (det2Vec rneg rzero rone q) = rone ∧
        (∀ v, ψ v = rzero →
          ∀ i : Fin 10, ψ (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero) := by
  have hqInvq : rmul qInv q = rone := by rw [hR.2.2.2.2.2.1, hqInv]
  intro hq2 h10
  rintro ⟨ψ, hψAdd, hψSmul, hψDet, hψSub⟩
  have hqInvNeg : qInv = rneg q := by
    have h1 : rmul qInv (radd rone (rmul q q)) = rmul qInv rzero := congrArg (rmul qInv) hq2
    rw [hR.2.2.2.2.2.2.2, rmul_one hR, ← hR.2.2.2.2.1, hqInvq, hR.2.2.2.2.2.2.1, rmul_zero hR] at h1
    exact rneg_unique hR (hR.2.1 qInv q ▸ h1)
  let e1 : Fin 10 → R := basis10 rzero rone ⟨1, by decide⟩
  let c : R := rneg (ψ e1)
  let v : Fin 10 → R := fun i => radd (e1 i) (rmul c (det2Vec rneg rzero rone q i))
  have hψv : ψ v = rzero := by
    rw [hψAdd, hψSmul, hψDet, rmul_one hR]
    exact radd_neg hR (ψ e1)
  have h0 := hψSub v hψv ⟨1, by decide⟩
  have hrow : (fun j => delta2 radd rmul rneg rzero rone q qInv v ⟨1, by decide⟩ j) =
      det2Vec rneg rzero rone q := by
    funext ⟨jv, hjv⟩
    have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7 ∨ jv = 8 ∨ jv = 9 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [delta2, v, e1, basis10, det2Vec]
    · simp only [show (⟨0, by decide⟩ : Fin 10) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte]
      rw [rmul_zero hR, hR.2.2.1, rmul_zero hR]
    · simp only [↓reduceIte]; rw [rmul_zero hR, radd_zero hR]
    · simp only [↓reduceIte]; rw [rmul_zero hR, radd_zero hR, rmul_one hR, hqInvNeg]
    · simp only [show (⟨4, by decide⟩ : Fin 10) ≠ ⟨1, by decide⟩ by decide, ↓reduceIte]
      rw [rmul_zero hR, hR.2.2.1, rmul_zero hR]
  rw [hrow, hψDet] at h0
  exact h10 h0

private theorem part4_coalgebra {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone q qInv : R)
    (hR : IsCommRing R radd rmul rneg rzero rone) (hqInv : rmul q qInv = rone) :
    ((∀ i j : Fin 10,
        delta2 radd rmul rneg rzero rone q qInv (det2Vec rneg rzero rone q) i j =
          rmul (det2Vec rneg rzero rone q i) (det2Vec rneg rzero rone q j)) ∧
     eps2 radd (det2Vec rneg rzero rone q) = rone) ∧
    (∀ v : Fin 10 → R, harmonicFunctional radd rmul rneg q v = rzero →
      (∀ j : Fin 10,
        harmonicFunctional radd rmul rneg q
          (fun i => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero) ∧
      (∀ i : Fin 10,
        harmonicFunctional radd rmul rneg q
          (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero)) ∧
    (∀ inv1q2 : R, rmul inv1q2 (radd rone (rmul q q)) = rone →
      (∀ v : Fin 10 → R,
        let lam := rmul inv1q2 (harmonicFunctional radd rmul rneg q v)
        let w : Fin 10 → R := fun i => rsub radd rneg (v i) (rmul lam (det2Vec rneg rzero rone q i))
        harmonicFunctional radd rmul rneg q w = rzero ∧
        (∀ i : Fin 10, radd (w i) (rmul lam (det2Vec rneg rzero rone q i)) = v i)) ∧
      (let s_ad := rmul inv1q2 q
       let s_bc := inv1q2
       let s_1 := rneg (rmul inv1q2 q)
       let s_vec : Fin 10 → R := fun i =>
         if i = ⟨3, by decide⟩ then s_ad else if i = ⟨5, by decide⟩ then s_bc else rzero
       harmonicFunctional radd rmul rneg q s_vec = rzero ∧
       radd s_1 (eps2 radd s_vec) = rzero ∧
       radd s_1 s_ad = rzero ∧
       radd (rmul q s_ad) s_bc = rone)) ∧
    (radd rone (rmul q q) = rzero → rone ≠ rzero →
      ¬ ∃ ψ : (Fin 10 → R) → R,
          (∀ u v, ψ (fun i => radd (u i) (v i)) = radd (ψ u) (ψ v)) ∧
          (∀ c u, ψ (fun i => rmul c (u i)) = rmul c (ψ u)) ∧
          ψ (det2Vec rneg rzero rone q) = rone ∧
          (∀ v, ψ v = rzero →
            ∀ i : Fin 10, ψ (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero)) :=
  ⟨part4a_det_grouplike radd rmul rneg rzero rone q qInv hR hqInv,
   part4b_c2_subcoalgebra radd rmul rneg rzero rone q qInv hR hqInv,
   part4c_direct_sum radd rmul rneg rzero rone q hR,
   part4d_degenerate radd rmul rneg rzero rone q qInv hR hqInv⟩

private theorem part4_peter_weyl_dim :
    ∀ n : Nat, 6 * peterWeylDimSum n = (n + 3) * (n + 2) * (n + 1) := by
  intro n
  have hPair : ∀ k : Nat,
      6 * peterWeylDimSum k = (k + 3) * (k + 2) * (k + 1) ∧
      6 * peterWeylDimSum (k + 1) = (k + 4) * (k + 3) * (k + 2) := by
    intro k
    induction k with
    | zero => exact ⟨by decide, by decide⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [peterWeylDimSum]
      have h1 := ih.1
      have h2 : (k + 1 + 4) * (k + 1 + 3) * (k + 1 + 2) =
          6 * ((k + 3) * (k + 3)) + (k + 3) * (k + 2) * (k + 1) := by
        have hq : (k + 5) * (k + 4) = 6 * (k + 3) + (k + 2) * (k + 1) := by
          have h1' : (k + 5) * (k + 4) = k * k + 9 * k + 20 := by
            simp only [Nat.add_mul, Nat.mul_add]
            have hm4 : k * 4 = 4 * k := Nat.mul_comm k 4
            omega
          have h2' : (k + 2) * (k + 1) = k * k + 3 * k + 2 := by
            simp only [Nat.add_mul, Nat.mul_add]
            have hm1 : k * 1 = k := Nat.mul_one k
            omega
          omega
        have hc : k + 1 + 4 = k + 5 := by omega
        have hd : k + 1 + 3 = k + 4 := by omega
        have he : k + 1 + 2 = k + 3 := by omega
        rw [hc, hd, he, hq, Nat.add_mul, Nat.mul_assoc 6 (k + 3) (k + 3),
            Nat.mul_comm ((k + 2) * (k + 1)) (k + 3), ← Nat.mul_assoc (k + 3) (k + 2) (k + 1)]
      rw [Nat.mul_add, h1]
      exact h2.symm
  exact (hPair n).1

end OMA.P_mo_50867

theorem OMA.solution : type_of% @OMA.S_mo_50867.main := by
  exact ⟨
    fun radd rmul rneg rzero rone q vzero vadd vneg smul gmul gone c0
      hDom decR decV hq hG A B C D hFA hFB hFC hFD hAB hAC hBD hCD hDet =>
      OMA.P_mo_50867.part1_obstruction radd rmul rneg rzero rone q vzero vadd vneg smul gmul gone c0
        hDom decR decV hq hG A B C D hFA hFB hFC hFD hAB hAC hBD hCD hDet,
    OMA.P_mo_50867.part2_q1_sharp,
    OMA.P_mo_50867.part3_pbw,
    ⟨fun radd rmul rneg rzero rone q qInv hR hqInv =>
      OMA.P_mo_50867.part4_coalgebra radd rmul rneg rzero rone q qInv hR hqInv,
     OMA.P_mo_50867.part4_peter_weyl_dim⟩⟩
