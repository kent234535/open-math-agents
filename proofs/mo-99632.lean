import OMAStatements.S_mo_99632

namespace OMA.P_mo_99632

open OMA.S_mo_99632

/-! ### Part 1: General finite-sum identities and Jacobian functoriality -/

private theorem finSum_congr : {n : Nat} → {f g : Fin n → Int} →
    (∀ i : Fin n, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [finSum]
      rw [finSum_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
          h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_add : {n : Nat} → (f g : Fin n → Int) →
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_add]
      omega

private theorem finSum_sub : {n : Nat} → (f g : Fin n → Int) →
    finSum (fun i => f i - g i) = finSum f - finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_sub]
      omega

private theorem finSum_const_mul : {n : Nat} → (c : Int) → (f : Fin n → Int) →
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => by simp only [finSum, Int.mul_zero]
  | n + 1, c, f => by
      simp only [finSum]
      rw [finSum_const_mul, Int.mul_add]

private theorem finSum_mul_const : {n : Nat} → (f : Fin n → Int) → (c : Int) →
    finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => by simp only [finSum, Int.zero_mul]
  | n + 1, f, c => by
      simp only [finSum]
      rw [finSum_mul_const, Int.add_mul]

private theorem finSum_swap : {n₁ n₂ : Nat} → (h : Fin n₁ → Fin n₂ → Int) →
    finSum (fun Q : Fin n₂ => finSum (fun P : Fin n₁ => h P Q)) =
    finSum (fun P : Fin n₁ => finSum (fun Q : Fin n₂ => h P Q))
  | n₁, 0, h => by
      simp only [finSum]
      induction n₁ with
      | zero => rfl
      | succ k ih =>
          simp only [finSum]
          rw [← ih (fun P Q => h ⟨P.val, Nat.lt_succ_of_lt P.isLt⟩ Q)]
          rfl
  | n₁, n₂ + 1, h => by
      simp only [finSum]
      rw [finSum_swap (fun P : Fin n₁ => fun Q : Fin n₂ => h P ⟨Q.val, Nat.lt_succ_of_lt Q.isLt⟩)]
      rw [← finSum_add]

private theorem finSum_delta_left {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum (fun i : Fin n => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      simp only [finSum]
      by_cases ha : a.val = m
      · have heq : a = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext ha
        rw [if_pos heq.symm]
        have hsub : finSum (fun i : Fin m =>
            if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a then
              f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else 0) = 0 := by
          have h0 : ∀ k : Nat, finSum (fun _ : Fin k => (0 : Int)) = 0 := by
            intro k
            induction k with
            | zero => rfl
            | succ j ihj => simp only [finSum]; rw [ihj]; omega
          refine Eq.trans (finSum_congr (fun i => ?_)) (h0 m)
          rw [if_neg]
          intro hc
          have hv := congrArg Fin.val hc
          dsimp only at hv
          omega
        rw [hsub, Int.zero_add, heq]
      · have hlt : a.val < m := by omega
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a := by
          intro hc
          exact ha (congrArg Fin.val hc).symm
        rw [if_neg hne, Int.add_zero]
        have ih' := ih ⟨a.val, hlt⟩ (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        have hcongr : finSum (fun i : Fin m =>
            if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a then
              f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else 0) =
            finSum (fun i : Fin m =>
              if i = ⟨a.val, hlt⟩ then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) := by
          apply finSum_congr
          intro i
          by_cases hi : i.val = a.val
          · have hi' : i = ⟨a.val, hlt⟩ := Fin.ext hi
            have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a := Fin.ext hi
            rw [if_pos hi', if_pos h1]
          · have hi' : i ≠ ⟨a.val, hlt⟩ := fun hc => hi (congrArg Fin.val hc)
            have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ a :=
              fun hc => hi (congrArg Fin.val hc)
            rw [if_neg hi', if_neg h1]
        rw [hcongr, ih']

private theorem finSum_indicator_fiber {n₁ n₂ : Nat} (φ : Fin n₁ → Fin n₂) (P : Fin n₁) (c : Int) :
    finSum (fun Q : Fin n₂ => if φ P = Q then c else 0) = c := by
  have hcongr : finSum (fun Q : Fin n₂ => if φ P = Q then c else 0) =
      finSum (fun Q : Fin n₂ => if Q = φ P then c else 0) := by
    apply finSum_congr
    intro Q
    by_cases h : Q = φ P
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hs => h hs.symm)]
  rw [hcongr]
  exact finSum_delta_left (φ P) (fun _ => c)

private theorem pushDiv_deg {n₁ n₂ : Nat} (φ : Fin n₁ → Fin n₂) (D₁ : Fin n₁ → Int) :
    divDeg (pushDiv φ D₁) = divDeg D₁ := by
  unfold divDeg pushDiv
  rw [finSum_swap]
  apply finSum_congr
  intro P
  exact finSum_indicator_fiber φ P (D₁ P)

private theorem pushDiv_abel_jacobi {n₁ n₂ : Nat} (φ : Fin n₁ → Fin n₂) (P P₀ : Fin n₁) (Q : Fin n₂) :
    pushDiv φ (fun i => deltaDiv P i - deltaDiv P₀ i) Q = deltaDiv (φ P) Q - deltaDiv (φ P₀) Q := by
  unfold pushDiv
  have hsplit : finSum (fun i : Fin n₁ =>
      if φ i = Q then deltaDiv P i - deltaDiv P₀ i else 0) =
      finSum (fun i : Fin n₁ =>
        (if φ i = Q then deltaDiv P i else 0) -
        (if φ i = Q then deltaDiv P₀ i else 0)) := by
    apply finSum_congr
    intro i
    split <;> omega
  rw [hsplit, finSum_sub]
  have hpt : ∀ R : Fin n₁,
      finSum (fun i : Fin n₁ => if φ i = Q then deltaDiv R i else 0) = deltaDiv (φ R) Q := by
    intro R
    have hcongr : finSum (fun i : Fin n₁ => if φ i = Q then deltaDiv R i else 0) =
        finSum (fun i : Fin n₁ => if i = R then (if φ R = Q then (1 : Int) else 0) else 0) := by
      apply finSum_congr
      intro i
      unfold deltaDiv
      by_cases hi : i = R
      · subst hi
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hi, if_neg hi]
        split <;> rfl
    rw [hcongr, finSum_delta_left]
    unfold deltaDiv
    by_cases hQ : Q = φ R
    · rw [if_pos hQ, if_pos hQ.symm]
    · rw [if_neg hQ, if_neg (fun hs => hQ hs.symm)]
  rw [hpt P, hpt P₀]

private theorem pullDiv_deg {n₁ n₂ : Nat} (M : FiniteCurveMap n₁ n₂) (D₂ : Fin n₂ → Int) :
    divDeg (pullDiv M.toFun M.ram D₂) = (M.deg : Int) * divDeg D₂ := by
  unfold divDeg pullDiv
  have h1 : finSum (fun P : Fin n₁ => (M.ram P : Int) * D₂ (M.toFun P)) =
      finSum (fun P : Fin n₁ =>
        finSum (fun Q : Fin n₂ => if M.toFun P = Q then (M.ram P : Int) * D₂ Q else 0)) := by
    apply finSum_congr
    intro P
    have hcongr : finSum (fun Q : Fin n₂ =>
        if M.toFun P = Q then (M.ram P : Int) * D₂ Q else 0) =
        finSum (fun Q : Fin n₂ =>
          if Q = M.toFun P then (M.ram P : Int) * D₂ Q else 0) := by
      apply finSum_congr
      intro Q
      by_cases h : Q = M.toFun P
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun hs => h hs.symm)]
    rw [hcongr, finSum_delta_left]
  rw [h1, ← finSum_swap]
  have h2 : finSum (fun Q : Fin n₂ =>
      finSum (fun P : Fin n₁ => if M.toFun P = Q then (M.ram P : Int) * D₂ Q else 0)) =
      finSum (fun Q : Fin n₂ => (M.deg : Int) * D₂ Q) := by
    apply finSum_congr
    intro Q
    have hmul : finSum (fun P : Fin n₁ => if M.toFun P = Q then (M.ram P : Int) * D₂ Q else 0) =
        finSum (fun P : Fin n₁ => (if M.toFun P = Q then (M.ram P : Int) else 0) * D₂ Q) := by
      apply finSum_congr
      intro P
      split <;> simp only [Int.zero_mul]
    rw [hmul, finSum_mul_const, M.fiber_deg Q]
  rw [h2, finSum_const_mul]

private theorem push_pull_id {n₁ n₂ : Nat} (M : FiniteCurveMap n₁ n₂)
    (D₂ : Fin n₂ → Int) (Q : Fin n₂) :
    pushDiv M.toFun (pullDiv M.toFun M.ram D₂) Q = (M.deg : Int) * D₂ Q := by
  unfold pushDiv pullDiv
  have hcongr : finSum (fun P : Fin n₁ =>
      if M.toFun P = Q then (M.ram P : Int) * D₂ (M.toFun P) else 0) =
      finSum (fun P : Fin n₁ => (if M.toFun P = Q then (M.ram P : Int) else 0) * D₂ Q) := by
    apply finSum_congr
    intro P
    by_cases h : M.toFun P = Q
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h, Int.zero_mul]
  rw [hcongr, finSum_mul_const, M.fiber_deg Q]

private theorem divPair_push_adj {n₁ n₂ : Nat} (φ : Fin n₁ → Fin n₂)
    (D₁ : Fin n₁ → Int) (f : Fin n₂ → Int) :
    divPair (pushDiv φ D₁) f = divPair D₁ (fun P => f (φ P)) := by
  unfold divPair pushDiv
  have h1 : finSum (fun Q : Fin n₂ => finSum (fun P : Fin n₁ => if φ P = Q then D₁ P else 0) * f Q) =
      finSum (fun Q : Fin n₂ => finSum (fun P : Fin n₁ => if φ P = Q then D₁ P * f Q else 0)) := by
    apply finSum_congr
    intro Q
    rw [← finSum_mul_const]
    apply finSum_congr
    intro P
    split <;> simp only [Int.zero_mul]
  rw [h1, finSum_swap]
  apply finSum_congr
  intro P
  have hcongr : finSum (fun Q : Fin n₂ => if φ P = Q then D₁ P * f Q else 0) =
      finSum (fun Q : Fin n₂ => if φ P = Q then D₁ P * f (φ P) else 0) := by
    apply finSum_congr; intro Q; by_cases h : φ P = Q
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h]
  rw [hcongr]
  exact finSum_indicator_fiber φ P (D₁ P * f (φ P))

private theorem divPair_pull_adj {n₁ n₂ : Nat} (φ : Fin n₁ → Fin n₂) (e : Fin n₁ → Nat)
    (D₂ : Fin n₂ → Int) (g : Fin n₁ → Int) :
    divPair (pullDiv φ e D₂) g = divPair D₂ (traceFun φ e g) := by
  unfold divPair pullDiv traceFun
  have h1 : finSum (fun Q : Fin n₂ =>
      D₂ Q * finSum (fun P : Fin n₁ => if φ P = Q then (e P : Int) * g P else 0)) =
      finSum (fun Q : Fin n₂ =>
        finSum (fun P : Fin n₁ => if φ P = Q then D₂ Q * ((e P : Int) * g P) else 0)) := by
    apply finSum_congr
    intro Q
    rw [← finSum_const_mul]
    apply finSum_congr
    intro P
    split <;> simp only [Int.mul_zero]
  rw [h1, finSum_swap]
  apply finSum_congr
  intro P
  have hcongr : finSum (fun Q : Fin n₂ => if φ P = Q then D₂ Q * ((e P : Int) * g P) else 0) =
      finSum (fun Q : Fin n₂ => if φ P = Q then (e P : Int) * D₂ (φ P) * g P else 0) := by
    apply finSum_congr
    intro Q
    by_cases h : φ P = Q
    · rw [if_pos h, if_pos h, h, Int.mul_comm (D₂ Q) ((e P : Int) * g P), Int.mul_assoc]
      rw [Int.mul_assoc, Int.mul_comm (g P) (D₂ Q), ← Int.mul_assoc]
    · rw [if_neg h, if_neg h]
  rw [hcongr]
  exact (finSum_indicator_fiber φ P ((e P : Int) * D₂ (φ P) * g P)).symm

/-! ### Part 2: Automorphisms and explicit distinction on `C_3` -/

private theorem pullDiv_aut_eq_pushDiv_inv {n : Nat} (σ σInv : Fin n → Fin n)
    (hL : ∀ i, σInv (σ i) = i) (hR : ∀ j, σ (σInv j) = j)
    (D : Fin n → Int) (i : Fin n) :
    pullDiv σ (fun _ => 1) D i = pushDiv σInv D i := by
  unfold pullDiv pushDiv
  have h1 : ((1 : Nat) : Int) * D (σ i) = D (σ i) := Int.one_mul _
  rw [h1]
  have hcongr : finSum (fun P : Fin n => if σInv P = i then D P else 0) =
      finSum (fun P : Fin n => if P = σ i then D P else 0) := by
    apply finSum_congr
    intro P
    by_cases h : P = σ i
    · rw [if_pos h, if_pos (by rw [h, hL i])]
    · rw [if_neg h, if_neg]
      intro hinv
      exact h (by rw [← hinv, hR P])
  rw [hcongr, finSum_delta_left]

private theorem c5_push_ne_pull_pic :
    ∃ D₀ : Fin 5 → Int,
      divDeg D₀ = 0 ∧
      ¬ C5LinEq (pushDiv c5Mul2 D₀) (pullDiv c5Mul2 (fun _ => 1) D₀) := by
  let D₀ : Fin 5 → Int := fun i => deltaDiv ⟨0, by decide⟩ i - deltaDiv ⟨1, by decide⟩ i
  refine ⟨D₀, by decide, ?_⟩
  rintro ⟨_, q, hq⟩
  have hmom : c5Moment (pullDiv c5Mul2 (fun _ => 1) D₀) - c5Moment (pushDiv c5Mul2 D₀) = -1 := by
    decide
  rw [hmom] at hq
  omega

/-! ### Part 3: Degree-5 endomorphism on `ℤ × ℤ` -/

private theorem part3_endomorphism :
    (∀ v : Int × Int, phiShear (phiDual v) = (5 * v.1, 5 * v.2)) ∧
    (∀ v : Int × Int, phiDual (phiShear v) = (5 * v.1, 5 * v.2)) ∧
    (∃ v : Int × Int, phiShear v ≠ phiDual v) := by
  refine ⟨?_, ?_, ⟨(1, 0), by decide⟩⟩
  · rintro ⟨x, y⟩
    unfold phiShear phiDual
    dsimp only
    ext <;> omega
  · rintro ⟨x, y⟩
    unfold phiShear phiDual
    dsimp only
    ext <;> omega

end OMA.P_mo_99632

theorem OMA.solution : type_of% @OMA.S_mo_99632.main := by
  refine ⟨?_, ?_, OMA.P_mo_99632.part3_endomorphism⟩
  · intro n₁ n₂ M
    exact ⟨OMA.P_mo_99632.pushDiv_deg M.toFun,
      OMA.P_mo_99632.pushDiv_abel_jacobi M.toFun,
      OMA.P_mo_99632.pullDiv_deg M,
      OMA.P_mo_99632.push_pull_id M,
      OMA.P_mo_99632.divPair_push_adj M.toFun,
      OMA.P_mo_99632.divPair_pull_adj M.toFun M.ram⟩
  · exact ⟨fun n σ σInv hL hR D i =>
        OMA.P_mo_99632.pullDiv_aut_eq_pushDiv_inv σ σInv hL hR D i,
      OMA.P_mo_99632.c5_push_ne_pull_pic⟩
