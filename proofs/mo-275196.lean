import OMAStatements.S_mo_275196

open OMA.S_mo_275196

private lemma finSum_zero {k : Type*} [Field k] :
    ∀ {m : ℕ} (f : Fin m → k), (∀ i, f i = 0) → finSum f = 0
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
    unfold finSum
    rw [finSum_zero (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last _), add_zero]

private lemma finSum_congr {k : Type*} [Field k] :
    ∀ {m : ℕ} {f g : Fin m → k}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    unfold finSum
    rw [finSum_congr (fun i => h i.castSucc), h (Fin.last _)]

private lemma finSum_add {k : Type*} [Field k] :
    ∀ {m : ℕ} (f g : Fin m → k),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (add_zero 0).symm
  | _ + 1, f, g => by
    unfold finSum
    rw [finSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc, add_assoc, ← add_assoc (finSum (fun i => g i.castSucc)), add_comm (finSum (fun i => g i.castSucc)) (f (Fin.last _)), add_assoc (f (Fin.last _))]

private lemma finSum_single {k : Type*} [Field k] :
    ∀ {m : ℕ} (c : Fin m) (v : k),
      finSum (fun i : Fin m => if i = c then v else 0) = v
  | 0, c, _ => Fin.elim0 c
  | m + 1, c, v => by
    unfold finSum
    by_cases hc : c = Fin.last m
    · subst hc
      have h0 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then v else 0) = 0 := by
        apply finSum_zero
        intro i
        have hne : i.castSucc ≠ Fin.last m := by
          intro h
          have hv := congrArg Fin.val h
          have hlt := i.isLt
          change i.val = m at hv
          omega
        simp [hne]
      rw [h0, zero_add]
      simp
    · have hlt : c.val < m := by
        have h1 := c.isLt
        have h2 : c.val ≠ m := by
          intro h
          exact hc (Fin.ext h)
        omega
      let c' : Fin m := ⟨c.val, hlt⟩
      have hcc' : c'.castSucc = c := Fin.ext rfl
      have h1 : finSum (fun i : Fin m => if i.castSucc = c then v else 0) = v := by
        rw [← hcc']
        have hcongr : ∀ i : Fin m,
            (if i.castSucc = c'.castSucc then v else 0) = (if i = c' then v else 0) := by
          intro i
          by_cases hi : i = c'
          · subst hi; simp
          · have hne : i.castSucc ≠ c'.castSucc := by
              intro h
              exact hi (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) h))
            simp [hi, hne]
        rw [finSum_congr hcongr, finSum_single c' v]
      have hne_last : Fin.last m ≠ c := fun h => hc h.symm
      rw [h1]
      simp [hne_last]

private lemma finSum_const {k : Type*} [Field k] :
    ∀ {m : ℕ} (c : k), finSum (fun _ : Fin m => c) = (m : k) * c
  | 0, c => by
    unfold finSum
    rw [Nat.cast_zero, zero_mul]
  | m + 1, c => by
    unfold finSum
    rw [finSum_const c, Nat.cast_succ, add_mul, one_mul]

private lemma finSum_succ_eq_head_add {k : Type*} [Field k] :
    ∀ {m : ℕ} (f : Fin (m + 1) → k),
      finSum f = f 0 + finSum (fun i : Fin m => f i.succ)
  | 0, f => by
    unfold finSum
    unfold finSum
    rw [zero_add, add_zero]
    rfl
  | m + 1, f => by
    change finSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) =
      f 0 + (finSum (fun i : Fin m => f i.castSucc.succ) + f (Fin.last m).succ)
    rw [finSum_succ_eq_head_add (fun i : Fin (m + 1) => f i.castSucc), add_assoc]
    have h0 : (Fin.castSucc (0 : Fin (m + 1))) = 0 := Fin.ext rfl
    have hlast : (Fin.last (m + 1)) = (Fin.last m).succ := Fin.ext rfl
    have hmid : (fun i : Fin m => f i.succ.castSucc) = (fun i : Fin m => f i.castSucc.succ) := by
      funext i; congr 1
    rw [h0, hlast, hmid]

private lemma finSum_shift {k : Type*} [Field k] {m : ℕ} (f g : Fin (m + 1) → k)
    (hf : f (Fin.last m) = 0) (hg : g 0 = 0)
    (hfg : ∀ i : Fin m, f i.castSucc = g i.succ) :
    finSum f = finSum g := by
  have h1 : finSum f = finSum (fun i : Fin m => f i.castSucc) := by
    change finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m) = _
    rw [hf, add_zero]
  have h2 : finSum g = finSum (fun i : Fin m => g i.succ) := by
    rw [finSum_succ_eq_head_add, hg, zero_add]
  rw [h1, h2]
  exact finSum_congr hfg

private lemma inParabolic_mul {k : Type*} [Field k] {n : ℕ} (μ : Fin n → ℤ)
    (A B : Fin n → Fin n → k) (hA : inParabolic μ A) (hB : inParabolic μ B) :
    inParabolic μ (matMul A B) := by
  intro i j hij
  unfold matMul
  apply finSum_zero
  intro r
  by_cases hir : μ i < μ r
  · rw [hA i r hir, zero_mul]
  · have hrj : μ r < μ j := by omega
    rw [hB r j hrj, mul_zero]

private lemma inUnipRad_mul {k : Type*} [Field k] {n : ℕ} (μ : Fin n → ℤ)
    (A B : Fin n → Fin n → k) (hA : inUnipRad μ A) (hB : inUnipRad μ B) :
    inUnipRad μ (matMul A B) := by
  intro i j hij
  unfold matMul
  apply finSum_zero
  intro r
  by_cases hir : μ i ≤ μ r
  · rw [hA i r hir, zero_mul]
  · have hrj : μ r ≤ μ j := by omega
    rw [hB r j hrj, mul_zero]

private lemma inBorel_mul {k : Type*} [Field k] {n : ℕ} (σ : Fin n → Fin n)
    (hsurj : Function.Surjective σ)
    (A B : Fin n → Fin n → k) (hA : inBorel σ A) (hB : inBorel σ B) :
    inBorel σ (matMul A B) := by
  intro i j hji
  unfold matMul
  apply finSum_zero
  intro r
  rcases hsurj r with ⟨t, rfl⟩
  by_cases hti : t.val < i.val
  · rw [hA i t hti, zero_mul]
  · have hjt : j.val < t.val := by omega
    rw [hB t j hjt, mul_zero]

private lemma part1_clarke_premet {k : Type*} [Field k] (n : ℕ) (μ : Fin n → ℤ)
    (σ : Fin n → Fin n) (hsurj : Function.Surjective σ)
    (hcompat : ∀ i j : Fin n, i.val ≤ j.val → μ (σ j) ≤ μ (σ i)) :
    (∀ A B : Fin n → Fin n → k, inParabolic μ A → inParabolic μ B →
      inParabolic μ (matMul A B) ∧ inParabolic μ (matBracket A B)) ∧
    (∀ A B : Fin n → Fin n → k, inUnipRad μ A → inUnipRad μ B →
      inUnipRad μ (matMul A B) ∧ inUnipRad μ (matBracket A B)) ∧
    (∀ A B : Fin n → Fin n → k, inBorel σ A → inBorel σ B →
      inBorel σ (matMul A B) ∧ inBorel σ (matBracket A B)) ∧
    (∀ A : Fin n → Fin n → k, inUnipRad μ A → inBorel σ A) ∧
    (∀ A : Fin n → Fin n → k, inBorel σ A → inParabolic μ A) ∧
    (inUnipRad (fun i : Fin n => -(2 * (i.val : ℤ))) (regNilp (k := k) (n := n)) ∧
      ∀ A : Fin n → Fin n → k,
        inParabolic (fun i : Fin n => -(2 * (i.val : ℤ))) A ↔ inBorel id A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hA hB
    have hAB := inParabolic_mul μ A B hA hB
    have hBA := inParabolic_mul μ B A hB hA
    refine ⟨hAB, fun i j hij => ?_⟩
    unfold matBracket
    rw [hAB i j hij, hBA i j hij, sub_self]
  · intro A B hA hB
    have hAB := inUnipRad_mul μ A B hA hB
    have hBA := inUnipRad_mul μ B A hB hA
    refine ⟨hAB, fun i j hij => ?_⟩
    unfold matBracket
    rw [hAB i j hij, hBA i j hij, sub_self]
  · intro A B hA hB
    have hAB := inBorel_mul σ hsurj A B hA hB
    have hBA := inBorel_mul σ hsurj B A hB hA
    refine ⟨hAB, fun i j hji => ?_⟩
    unfold matBracket
    rw [hAB i j hji, hBA i j hji, sub_self]
  · intro A hA i j hji
    exact hA (σ i) (σ j) (hcompat j i (Nat.le_of_lt hji))
  · intro A hA u v huv
    rcases hsurj u with ⟨i, rfl⟩
    rcases hsurj v with ⟨j, rfl⟩
    have hji : j.val < i.val := by
      by_cases hle : i.val ≤ j.val
      · exfalso
        have hge := hcompat i j hle
        omega
      · omega
    exact hA i j hji
  · constructor
    · intro i j hij
      dsimp only at hij
      unfold regNilp
      have hne : i.val + 1 ≠ j.val := by omega
      simp [hne]
    · intro A
      constructor
      · intro hA i j hji
        exact hA i j (by dsimp only; omega)
      · intro hA i j hij
        dsimp only at hij
        exact hA i j (by omega)

private lemma matMul_scalar_right {k : Type*} [Field k] {n : ℕ}
    (A : Fin n → Fin n → k) (c : k) (i j : Fin n) :
    matMul A (matScalar c) i j = A i j * c := by
  unfold matMul matScalar
  have hcongr : ∀ r : Fin n, A i r * (if r = j then c else 0) = if r = j then A i j * c else 0 := by
    intro r
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr]
  rw [finSum_congr hcongr, finSum_single]

private lemma matMul_scalar_left {k : Type*} [Field k] {n : ℕ}
    (A : Fin n → Fin n → k) (c : k) (i j : Fin n) :
    matMul (matScalar c) A i j = c * A i j := by
  unfold matMul matScalar
  have hcongr : ∀ r : Fin n, (if i = r then c else 0) * A r j = if r = i then c * A i j else 0 := by
    intro r
    by_cases hr : r = i
    · subst hr; simp
    · have hne : i ≠ r := fun h => hr h.symm
      simp [hr, hne]
  rw [finSum_congr hcongr, finSum_single]

private lemma matBracket_add_scalar {k : Type*} [Field k] {n : ℕ}
    (A B : Fin n → Fin n → k) (c : k) (i j : Fin n) :
    matBracket A (fun u v => matScalar c u v + B u v) i j = matBracket A B i j := by
  unfold matBracket matMul
  have h1 : finSum (fun r => A i r * (matScalar c r j + B r j)) =
      matMul A (matScalar c) i j + matMul A B i j := by
    unfold matMul
    rw [← finSum_add]
    exact finSum_congr (fun r => mul_add (A i r) (matScalar c r j) (B r j))
  have h2 : finSum (fun r => (matScalar c i r + B i r) * A r j) =
      matMul (matScalar c) A i j + matMul B A i j := by
    unfold matMul
    rw [← finSum_add]
    exact finSum_congr (fun r => add_mul (matScalar c i r) (B i r) (A r j))
  rw [h1, h2, matMul_scalar_right, matMul_scalar_left, mul_comm (A i j) c]
  rw [sub_eq_add_neg, neg_add_rev, add_comm (-(matMul B A i j)) (-(c * A i j))]
  rw [← add_assoc, add_comm (c * A i j) (matMul A B i j), add_assoc (matMul A B i j),
    add_neg_cancel, add_zero, ← sub_eq_add_neg]
  rfl

private lemma matMul_regNilp_right_zero {k : Type*} [Field k] {n : ℕ}
    (A : Fin n → Fin n → k) (i j : Fin n) (hj : j.val = 0) :
    matMul A regNilp i j = 0 := by
  unfold matMul regNilp
  apply finSum_zero
  intro r
  have hne : r.val + 1 ≠ j.val := by omega
  simp [hne]

private lemma matMul_regNilp_right_pos {k : Type*} [Field k] {n : ℕ}
    (A : Fin n → Fin n → k) (i j : Fin n) (hj : 0 < j.val) :
    matMul A regNilp i j = A i ⟨j.val - 1, by omega⟩ := by
  unfold matMul regNilp
  let r0 : Fin n := ⟨j.val - 1, by omega⟩
  have hcongr : ∀ r : Fin n,
      A i r * (if r.val + 1 = j.val then 1 else 0) = if r = r0 then A i r0 else 0 := by
    intro r
    by_cases hr : r = r0
    · subst hr
      have heq : r0.val + 1 = j.val := by dsimp only [r0]; omega
      simp [heq]
    · have hne : r.val + 1 ≠ j.val := by
        intro h
        apply hr
        apply Fin.ext
        change r.val = j.val - 1
        omega
      simp [hr, hne]
  rw [finSum_congr hcongr, finSum_single]

private lemma matMul_regNilp_left_lt {k : Type*} [Field k] {n : ℕ}
    (A : Fin n → Fin n → k) (i j : Fin n) (hi : i.val + 1 < n) :
    matMul regNilp A i j = A ⟨i.val + 1, hi⟩ j := by
  unfold matMul regNilp
  let r1 : Fin n := ⟨i.val + 1, hi⟩
  have hcongr : ∀ r : Fin n,
      (if i.val + 1 = r.val then 1 else 0) * A r j = if r = r1 then A r1 j else 0 := by
    intro r
    by_cases hr : r = r1
    · subst hr
      have heq : i.val + 1 = r1.val := rfl
      simp [heq]
    · have hne : i.val + 1 ≠ r.val := by
        intro h
        apply hr
        apply Fin.ext
        exact h.symm
      simp [hr, hne]
  rw [finSum_congr hcongr, finSum_single]

private lemma matMul_regNilp_left_last {k : Type*} [Field k] {n : ℕ}
    (A : Fin n → Fin n → k) (i j : Fin n) (hi : ¬ i.val + 1 < n) :
    matMul regNilp A i j = 0 := by
  unfold matMul regNilp
  apply finSum_zero
  intro r
  have hne : i.val + 1 ≠ r.val := by
    have hr := r.isLt
    omega
  simp [hne]

private lemma bracket_regNilp_iff_toeplitz {k : Type*} [Field k] {n : ℕ}
    (A : Fin n → Fin n → k) :
    matBracket A regNilp = (fun _ _ => 0) ↔ isUpperToeplitz A := by
  constructor
  · intro hbr
    have heq : ∀ i j : Fin n, matMul A regNilp i j = matMul regNilp A i j := by
      intro i j
      have h := congrFun (congrFun hbr i) j
      unfold matBracket at h
      have h' := congrArg (· + matMul regNilp A i j) h
      simpa [sub_eq_add_neg, add_assoc] using h'
    have hshift : ∀ (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
        A i j = A ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩ := by
      intro i j hi hj
      have h := heq i ⟨j.val + 1, hj⟩
      rw [matMul_regNilp_right_pos A i ⟨j.val + 1, hj⟩ (Nat.succ_pos j.val),
        matMul_regNilp_left_lt A i ⟨j.val + 1, hj⟩ hi] at h
      have hj' : (⟨(⟨j.val + 1, hj⟩ : Fin n).val - 1, by omega⟩ : Fin n) = j :=
        Fin.ext (Nat.add_sub_cancel j.val 1)
      rw [hj'] at h
      exact h
    have hupper : ∀ (m : ℕ) (i j : Fin n), j.val = m → j.val < i.val → A i j = 0 := by
      intro m
      induction m with
      | zero =>
        intro i j hj0 hji
        let i' : Fin n := ⟨i.val - 1, by omega⟩
        have hi' : i'.val + 1 < n := by dsimp only [i']; have := i.isLt; omega
        have h := heq i' j
        rw [matMul_regNilp_right_zero A i' j hj0, matMul_regNilp_left_lt A i' j hi'] at h
        have hi_eq : (⟨i'.val + 1, hi'⟩ : Fin n) = i := Fin.ext (by dsimp only [i']; omega)
        rw [hi_eq] at h
        exact h.symm
      | succ m ih =>
        intro i j hjm hji
        let i' : Fin n := ⟨i.val - 1, by omega⟩
        let j' : Fin n := ⟨j.val - 1, by omega⟩
        have hi' : i'.val + 1 < n := by dsimp only [i']; have := i.isLt; omega
        have hj' : j'.val + 1 < n := by dsimp only [j']; have := j.isLt; omega
        have h1 := hshift i' j' hi' hj'
        have hi_eq : (⟨i'.val + 1, hi'⟩ : Fin n) = i := Fin.ext (by dsimp only [i']; omega)
        have hj_eq : (⟨j'.val + 1, hj'⟩ : Fin n) = j := Fin.ext (by dsimp only [j']; omega)
        rw [hi_eq, hj_eq] at h1
        rw [← h1]
        exact ih i' j' (by dsimp only [j']; omega) (by dsimp only [i', j']; omega)
    exact ⟨fun i j hji => hupper j.val i j rfl hji, hshift⟩
  · intro ⟨hupper, hshift⟩
    funext i j
    unfold matBracket
    have heq : matMul A regNilp i j = matMul regNilp A i j := by
      by_cases hj : j.val = 0
      · rw [matMul_regNilp_right_zero A i j hj]
        by_cases hi : i.val + 1 < n
        · rw [matMul_regNilp_left_lt A i j hi]
          exact (hupper ⟨i.val + 1, hi⟩ j (by dsimp only; omega)).symm
        · rw [matMul_regNilp_left_last A i j hi]
      · have hjpos : 0 < j.val := by omega
        rw [matMul_regNilp_right_pos A i j hjpos]
        by_cases hi : i.val + 1 < n
        · rw [matMul_regNilp_left_lt A i j hi]
          let j' : Fin n := ⟨j.val - 1, by omega⟩
          have hj' : j'.val + 1 < n := by dsimp only [j']; have := j.isLt; omega
          have h1 := hshift i j' hi hj'
          have hj_eq : (⟨j'.val + 1, hj'⟩ : Fin n) = j := Fin.ext (by dsimp only [j']; omega)
          rw [hj_eq] at h1
          exact h1
        · rw [matMul_regNilp_left_last A i j hi]
          have hlt : (⟨j.val - 1, by omega⟩ : Fin n).val < i.val := by
            change j.val - 1 < i.val
            have := i.isLt
            have := j.isLt
            omega
          exact hupper i ⟨j.val - 1, by omega⟩ hlt
    rw [heq, sub_self]

private lemma upperToeplitz_diag_eq {k : Type*} [Field k] {n : ℕ}
    (A : Fin n → Fin n → k) (hA : isUpperToeplitz A) :
    ∀ (m : ℕ) (i : Fin n), i.val = m → ∀ (h0 : 0 < n), A i i = A ⟨0, h0⟩ ⟨0, h0⟩ := by
  intro m
  induction m with
  | zero =>
    intro i hi h0
    have heq : i = ⟨0, h0⟩ := Fin.ext hi
    rw [heq]
  | succ m ih =>
    intro i hi h0
    let i' : Fin n := ⟨m, by have := i.isLt; omega⟩
    have hi' : i'.val + 1 < n := by dsimp only [i']; have := i.isLt; omega
    have hstep := hA.2 i' i' hi' hi'
    have heq : (⟨i'.val + 1, hi'⟩ : Fin n) = i := Fin.ext (by dsimp only [i']; omega)
    rw [heq] at hstep
    rw [← hstep]
    exact ih i' rfl h0

private lemma upperToeplitz_mul_unitri {k : Type*} [Field k] {n : ℕ}
    (g h : Fin n → Fin n → k)
    (hg : isUpperToeplitz g ∧ ∀ i : Fin n, g i i = 1)
    (hh : isUpperToeplitz h ∧ ∀ i : Fin n, h i i = 1) :
    isUpperToeplitz (matMul g h) ∧ ∀ i : Fin n, matMul g h i i = 1 := by
  have hup : ∀ i j : Fin n, j.val < i.val → matMul g h i j = 0 :=
    inBorel_mul id (fun x => ⟨x, rfl⟩) g h hg.1.1 hh.1.1
  have hdiag : ∀ i : Fin n, matMul g h i i = 1 := by
    intro i
    unfold matMul
    have hcongr : ∀ r : Fin n, g i r * h r i = if r = i then 1 else 0 := by
      intro r
      by_cases hr : r = i
      · subst hr; simp [hg.2 r, hh.2 r]
      · simp only [hr, ite_false]
        by_cases hlt : r.val < i.val
        · rw [hg.1.1 i r hlt, zero_mul]
        · have hgt : i.val < r.val := by
            have hne : r.val ≠ i.val := fun hv => hr (Fin.ext hv)
            omega
          rw [hh.1.1 r i hgt, mul_zero]
    rw [finSum_congr hcongr, finSum_single]
  have hshift : ∀ (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
      matMul g h i j = matMul g h ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩ := by
    intro i j hi hj
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      unfold matMul
      apply finSum_shift (m := m)
        (fun r => g i r * h r j)
        (fun r => g ⟨i.val + 1, hi⟩ r * h r ⟨j.val + 1, hj⟩)
      · have hlt : j.val < (Fin.last m).val := by change j.val < m; omega
        rw [hh.1.1 (Fin.last m) j hlt, mul_zero]
      · have hlt : (0 : Fin (m + 1)).val < (⟨i.val + 1, hi⟩ : Fin (m + 1)).val := by
          change 0 < i.val + 1; omega
        rw [hg.1.1 ⟨i.val + 1, hi⟩ 0 hlt, zero_mul]
      · intro r
        have hr1 : r.castSucc.val + 1 < m + 1 := by
          change r.val + 1 < m + 1; exact Nat.succ_lt_succ r.isLt
        have h1 := hg.1.2 i r.castSucc hi hr1
        have h2 := hh.1.2 r.castSucc j hr1 hj
        have hr_eq : (⟨r.castSucc.val + 1, hr1⟩ : Fin (m + 1)) = r.succ := Fin.ext rfl
        rw [hr_eq] at h1 h2
        rw [h1, h2]
  exact ⟨⟨hup, hshift⟩, hdiag⟩

private lemma part2_bad_char_sln {k : Type*} [Field k] (n : ℕ) (hn : 2 ≤ n) (hchar : (n : k) = 0)
    (lam : k) (hlam : lam ≠ 0) :
    let X : Fin n → Fin n → k := fun i j => matScalar lam i j + regNilp i j
    matTrace X = 0 ∧
    (∀ A : Fin n → Fin n → k, matBracket A X = (fun _ _ => 0) ↔ isUpperToeplitz A) ∧
    (∀ A : Fin n → Fin n → k, isUpperToeplitz A →
      ∃ c : k, ∃ N : Fin n → Fin n → k,
        isUpperToeplitz N ∧ (∀ i : Fin n, N i i = 0) ∧
        (∀ i j : Fin n, A i j = N i j + matScalar c i j)) ∧
    ¬ (isUpperToeplitz X ∧ ∀ i : Fin n, X i i = 0) ∧
    (∀ g h : Fin n → Fin n → k,
      (isUpperToeplitz g ∧ ∀ i : Fin n, g i i = 1) →
      (isUpperToeplitz h ∧ ∀ i : Fin n, h i i = 1) →
      isUpperToeplitz (matMul g h) ∧ ∀ i : Fin n, matMul g h i i = 1) ∧
    (∀ g : Fin n → Fin n → k, (isUpperToeplitz g ∧ ∀ i : Fin n, g i i = 1) → inBorel id g) ∧
    inBorel id X := by
  intro X
  have h0 : 0 < n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold matTrace
    have hdiag : ∀ i : Fin n, X i i = lam := by
      intro i
      dsimp only [X]
      unfold matScalar regNilp
      simp
    rw [finSum_congr hdiag, finSum_const, hchar, zero_mul]
  · intro A
    have hbr : matBracket A X = matBracket A regNilp := by
      funext i j
      exact matBracket_add_scalar A regNilp lam i j
    rw [hbr]
    exact bracket_regNilp_iff_toeplitz A
  · intro A hA
    let c : k := A ⟨0, h0⟩ ⟨0, h0⟩
    let N : Fin n → Fin n → k := fun i j => A i j - matScalar c i j
    refine ⟨c, N, ?_, ?_, ?_⟩
    · constructor
      · intro i j hji
        dsimp only [N]
        have hne : i ≠ j := fun h => by rw [h] at hji; exact Nat.lt_irrefl _ hji
        unfold matScalar
        rw [hA.1 i j hji]
        simp [hne]
      · intro i j hi hj
        dsimp only [N]
        rw [hA.2 i j hi hj]
        unfold matScalar
        by_cases hij : i = j
        · subst hij
          have heq : (⟨i.val + 1, hi⟩ : Fin n) = ⟨i.val + 1, hj⟩ := rfl
          simp [heq]
        · have hne : (⟨i.val + 1, hi⟩ : Fin n) ≠ ⟨j.val + 1, hj⟩ := by
            intro h
            have hv := congrArg Fin.val h
            change i.val + 1 = j.val + 1 at hv
            exact hij (Fin.ext (by omega))
          simp [hij, hne]
    · intro i
      dsimp only [N, c]
      unfold matScalar
      simp only [ite_true]
      rw [upperToeplitz_diag_eq A hA i.val i rfl h0, sub_self]
    · intro i j
      dsimp only [N]
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  · intro ⟨_, hdiag⟩
    have hx0 := hdiag ⟨0, h0⟩
    dsimp only [X] at hx0
    unfold matScalar regNilp at hx0
    simp at hx0
    exact hlam hx0
  · exact upperToeplitz_mul_unitri
  · intro g ⟨hg, _⟩
    exact hg.1
  · intro i j hji
    dsimp only [X]
    unfold matScalar regNilp
    have hne1 : i ≠ j := fun h => by rw [h] at hji; exact Nat.lt_irrefl _ hji
    have hne2 : i.val + 1 ≠ j.val := by omega
    simp [hne1, hne2]

private lemma part3_sl2_char2 {k : Type*} [Field k] (h2 : (1 : k) + 1 = 0) (lam : k) :
    let X : Fin 2 → Fin 2 → k := fun i j => matScalar lam i j + regNilp i j
    ∀ g : Fin 2 → Fin 2 → k,
      (g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 ∧ matBracket g X = (fun _ _ => 0)) ↔
      (g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 1 0 = 0) := by
  intro X g
  have hbr_iff : matBracket g X = (fun _ _ => 0) ↔ isUpperToeplitz g := by
    have hbr : matBracket g X = matBracket g regNilp := by
      funext i j
      exact matBracket_add_scalar g regNilp lam i j
    rw [hbr]
    exact bracket_regNilp_iff_toeplitz g
  constructor
  · intro ⟨hdet, hbr⟩
    have htoep := hbr_iff.mp hbr
    have hg10 : g 1 0 = 0 := htoep.1 1 0 (by decide)
    have hdiag : g 0 0 = g 1 1 := htoep.2 0 0 (by decide) (by decide)
    rw [hg10, mul_zero, sub_eq_add_neg, neg_zero, add_zero, ← hdiag] at hdet
    have hsq : (g 0 0 - 1) * (g 0 0 - 1) = 0 := by
      rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one, hdet]
      have hneg : ∀ x : k, -x = x := by
        intro x
        have hxx : x + x = 0 := by
          calc
            x + x = (1 + 1) * x := by rw [add_mul, one_mul]
            _ = 0 := by rw [h2, zero_mul]
        exact add_left_cancel (by rw [add_neg_cancel, hxx])
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, hneg]
      rw [← add_assoc, add_assoc (1 : k) (g 0 0) (g 0 0)]
      have hgg : g 0 0 + g 0 0 = 0 := by
        calc
          g 0 0 + g 0 0 = (1 + 1) * g 0 0 := by rw [add_mul, one_mul]
          _ = 0 := by rw [h2, zero_mul]
      rw [hgg, add_zero, h2]
    have hg00_sub : g 0 0 - 1 = 0 := by
      by_cases hz : g 0 0 - 1 = 0
      · exact hz
      · exfalso
        have h1 : (g 0 0 - 1)⁻¹ * ((g 0 0 - 1) * (g 0 0 - 1)) = 0 := by
          rw [hsq, mul_zero]
        rw [← mul_assoc, mul_comm (g 0 0 - 1)⁻¹, mul_inv_cancel₀ hz, one_mul] at h1
        exact hz h1
    have hg00 : g 0 0 = 1 := by
      have h := congrArg (· + (1 : k)) hg00_sub
      simpa [sub_eq_add_neg, add_assoc] using h
    exact ⟨hg00, hdiag.symm.trans hg00, hg10⟩
  · intro ⟨h00, h11, h10⟩
    constructor
    · rw [h00, h11, h10, mul_one, mul_zero, sub_eq_add_neg, neg_zero, add_zero]
    · apply hbr_iff.mpr
      constructor
      · intro i j hji
        rcases i with ⟨iv, hiv⟩
        rcases j with ⟨jv, hjv⟩
        dsimp only at hji
        have hiv1 : iv = 1 := by omega
        have hjv0 : jv = 0 := by omega
        subst hiv1; subst hjv0
        exact h10
      · intro i j hi hj
        rcases i with ⟨iv, hiv⟩
        rcases j with ⟨jv, hjv⟩
        dsimp only at hi hj
        have hiv0 : iv = 0 := by omega
        have hjv0 : jv = 0 := by omega
        subst hiv0; subst hjv0
        exact h00.trans h11.symm

theorem OMA.solution : type_of% @OMA.S_mo_275196.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ n μ σ hsurj hcompat
    exact part1_clarke_premet n μ σ hsurj hcompat
  · intro k _ n hn hchar lam hlam
    exact part2_bad_char_sln n hn hchar lam hlam
  · intro k _ h2 lam
    exact part3_sl2_char2 h2 lam
