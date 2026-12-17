import OMAStatements.S_mo_162710

namespace OMA.P_mo_162710

open OMA.S_mo_162710

/-! ### Section 1: Part 1 - Kostant's 1976 Theorem for Type `A_{n-1}` -/

private theorem pow_mod_eq_of_pow_eq_one {R : Type*} [CommRing R] {n : ℕ} {ζ : R}
    (hζ : ζ ^ n = 1) (m : ℕ) : ζ ^ m = ζ ^ (m % n) := by
  have hdiv : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]

private theorem pow_inj_of_primitive {K : Type*} [Field K] {n : ℕ} {ζ : K}
    (hn : 1 ≤ n) (hprim : IsPrimitiveNthRoot n ζ) {a b : ℕ} (ha : a < n) (hb : b < n)
    (heq : ζ ^ a = ζ ^ b) : a = b := by
  have hζ0 : ζ ≠ 0 := by
    intro h0
    have h1 : (0 : K) ^ n = 1 := by rw [← h0]; exact hprim.1
    have h2 : (0 : K) ^ n = 0 := zero_pow (by omega)
    exact zero_ne_one (h2.symm.trans h1)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : ζ ^ (b - a) = 1 := by
      have h1 : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, heq]
      exact mul_left_cancel₀ (pow_ne_zero a hζ0) h1
    exact hprim.2 (b - a) (by omega) (by omega) hpow
  · have hpow : ζ ^ (a - b) = 1 := by
      have h1 : ζ ^ b * ζ ^ (a - b) = ζ ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, ← heq]
      exact mul_left_cancel₀ (pow_ne_zero b hζ0) h1
    exact hprim.2 (a - b) (by omega) (by omega) hpow

private theorem weylCoxeterMat_eq_vandermonde {R : Type*} [CommRing R] (n : ℕ) (ζ : R)
    (μ : Fin n → ℕ) :
    weylCoxeterMat n ζ μ = Matrix.vandermonde (fun i => ζ ^ μ i) := by
  ext i j
  dsimp [weylCoxeterMat, Matrix.vandermonde]
  rw [← pow_mul, mul_comm]

private theorem part1a_denom_ne_zero (n : ℕ) (K : Type) [Field K] (ζ : K)
    (hn : 1 ≤ n) (hprim : IsPrimitiveNthRoot n ζ) :
    weylCoxeterDenom n ζ ≠ 0 := by
  dsimp [weylCoxeterDenom]
  rw [weylCoxeterMat_eq_vandermonde, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
  refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
  rw [Finset.mem_Ioi] at hj
  intro hsub
  have heq : ζ ^ rhoWeight n j = ζ ^ rhoWeight n i := sub_eq_zero.mp hsub
  have hlti : rhoWeight n i < n := by dsimp [rhoWeight]; omega
  have hltj : rhoWeight n j < n := by dsimp [rhoWeight]; omega
  have hrw := pow_inj_of_primitive hn hprim hltj hlti heq
  dsimp [rhoWeight] at hrw
  have : i.val < j.val := hj
  omega

private theorem part1b_kostant (n : ℕ) (K : Type) [Field K] (ζ : K) (μ : Fin n → ℕ)
    (hn : 1 ≤ n) (hprim : IsPrimitiveNthRoot n ζ) :
    (¬ Function.Injective (fun i => μ i % n) → weylCoxeterChar n ζ μ = 0) ∧
    (Function.Injective (fun i => μ i % n) →
      ∃ π : Equiv.Perm (Fin n),
        (∀ i : Fin n, rhoWeight n (π i) = μ i % n) ∧
        weylCoxeterChar n ζ μ = ((Equiv.Perm.sign π : ℤ) : K)) ∧
    (weylCoxeterChar n ζ μ = 0 ∨ weylCoxeterChar n ζ μ = 1 ∨ weylCoxeterChar n ζ μ = -1) := by
  have hdenom : weylCoxeterDenom n ζ ≠ 0 := part1a_denom_ne_zero n K ζ hn hprim
  have hzero : ¬ Function.Injective (fun i => μ i % n) → weylCoxeterChar n ζ μ = 0 := by
    intro hnotinj
    have hex : ∃ i k : Fin n, i ≠ k ∧ μ i % n = μ k % n := by
      by_contra hall
      apply hnotinj
      intro i k hik
      by_contra hne
      exact hall ⟨i, k, hne, hik⟩
    rcases hex with ⟨i, k, hik, hmod⟩
    have hrow : weylCoxeterMat n ζ μ i = weylCoxeterMat n ζ μ k := by
      funext j
      dsimp [weylCoxeterMat]
      rw [mul_comm j.val (μ i), mul_comm j.val (μ k), pow_mul, pow_mul,
          pow_mod_eq_of_pow_eq_one hprim.1 (μ i),
          pow_mod_eq_of_pow_eq_one hprim.1 (μ k), hmod]
    dsimp [weylCoxeterChar]
    rw [Matrix.det_zero_of_row_eq hik hrow, zero_div]
  have hperm : Function.Injective (fun i => μ i % n) →
      ∃ π : Equiv.Perm (Fin n),
        (∀ i : Fin n, rhoWeight n (π i) = μ i % n) ∧
        weylCoxeterChar n ζ μ = ((Equiv.Perm.sign π : ℤ) : K) := by
    intro hinj
    let f : Fin n → Fin n := fun i =>
      ⟨n - 1 - μ i % n, by
        have hlt : μ i % n < n := Nat.mod_lt _ (by omega)
        omega⟩
    have hf_inj : Function.Injective f := by
      intro i k hik
      have hval : n - 1 - μ i % n = n - 1 - μ k % n := congrArg Fin.val hik
      have hlti : μ i % n < n := Nat.mod_lt _ (by omega)
      have hltk : μ k % n < n := Nat.mod_lt _ (by omega)
      exact hinj (show μ i % n = μ k % n by omega)
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
    refine ⟨π, ?_, ?_⟩
    · intro i
      dsimp [π, f, rhoWeight]
      have hlt : μ i % n < n := Nat.mod_lt _ (by omega)
      omega
    · have hmat : weylCoxeterMat n ζ μ = (weylCoxeterMat n ζ (rhoWeight n)).submatrix π id := by
        ext i j
        dsimp [weylCoxeterMat, Matrix.submatrix]
        rw [mul_comm j.val (μ i), mul_comm j.val (rhoWeight n (π i)), pow_mul, pow_mul,
            pow_mod_eq_of_pow_eq_one hprim.1 (μ i)]
        have hlt : μ i % n < n := Nat.mod_lt _ (by omega)
        have hrho : rhoWeight n (π i) = μ i % n := by dsimp [π, f, rhoWeight]; omega
        rw [hrho]
      dsimp [weylCoxeterChar]
      rw [hmat, Matrix.det_permute]
      change ((Equiv.Perm.sign π : ℤ) : K) * weylCoxeterDenom n ζ / weylCoxeterDenom n ζ =
        ((Equiv.Perm.sign π : ℤ) : K)
      exact mul_div_cancel_right₀ _ hdenom
  refine ⟨hzero, hperm, ?_⟩
  by_cases hinj : Function.Injective (fun i => μ i % n)
  · rcases hperm hinj with ⟨π, _, hval⟩
    rw [hval]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · right; left; rw [hs]; simp
    · right; right; rw [hs]; simp
  · left; exact hzero hinj

private theorem part1c_coxeter_eigen (n : ℕ) (R : Type) [CommRing R] (ζ : R) (k : Fin n)
    (hn : 1 ≤ n) (hζ : ζ ^ n = 1) :
    (coxeterShiftMat R n).mulVec (fourierVec n ζ k) = (ζ ^ k.val) • (fourierVec n ζ k) := by
  funext i
  dsimp [Matrix.mulVec, dotProduct, coxeterShiftMat, fourierVec, Pi.smul_apply, smul_eq_mul]
  let j₀ : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [j₀, ↓reduceIte, one_mul]
    rw [← pow_add, pow_mod_eq_of_pow_eq_one hζ (((i.val + 1) % n) * k.val),
        pow_mod_eq_of_pow_eq_one hζ (k.val + i.val * k.val)]
    congr 1
    have h1 : k.val + i.val * k.val = (i.val + 1) * k.val := by ring
    rw [h1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  · intro j _ hne
    have hval : (i.val + 1) % n ≠ j.val := fun h => hne (Fin.ext h.symm)
    simp [hval]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

/-! ### Section 2: Part 2 - Regular Unipotent Conjugacy in `GL_2(F)` vs. `SL_2(F_3)` -/

private theorem part2a_gl2_conj (F : Type) [Field F] (a : F) (ha : a ≠ 0) :
    ∃ g g_inv : Matrix (Fin 2) (Fin 2) F,
      g * g_inv = 1 ∧ g_inv * g = 1 ∧ g * unip2 (1 : F) * g_inv = unip2 a := by
  refine ⟨!![a, 0; 0, 1], !![a⁻¹, 0; 0, 1], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [unip2, Matrix.mul_apply, Fin.sum_univ_two, ha]

private theorem part2b_sl2_f3_split :
    ¬ ∃ g : Matrix (Fin 2) (Fin 2) (ZMod 3),
        g.det = 1 ∧ g * unip2 (1 : ZMod 3) = unip2 (2 : ZMod 3) * g := by
  rintro ⟨g, hdet, hconj⟩
  have h11 := congrFun (congrFun hconj 1) 1
  have h01 := congrFun (congrFun hconj 0) 1
  simp [unip2, Matrix.mul_apply, Fin.sum_univ_two] at h11 h01
  have h10 : g 1 0 = 0 := h11
  have h00 : g 0 0 = 2 * g 1 1 := add_right_cancel (h01.trans (add_comm _ _))
  rw [Matrix.det_fin_two, h10, h00] at hdet
  simp only [mul_zero, sub_zero] at hdet
  have hno : ∀ x : ZMod 3, 2 * x * x ≠ 1 := by decide
  exact hno (g 1 1) hdet

/-! ### Section 3: Part 3 - Green–Lehrer–Lusztig on `GL_2(F_2)` & `PGL_2(F_3)` -/

private def rep2 (p : Fin 3) : Fin 2 → ZMod 2 :=
  match p.val with
  | 0 => ![0, 1]
  | 1 => ![1, 1]
  | _ => ![1, 0]

private def proj2 (v : Fin 2 → ZMod 2) : Fin 3 :=
  if v 1 = 0 then 2 else if v 0 = 0 then 0 else 1

private theorem p1ActionF2_eq (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (p : Fin 3) :
    p1ActionF2 M p = proj2 (M.mulVec (rep2 p)) := by
  dsimp [p1ActionF2, proj2, rep2, Matrix.mulVec, dotProduct]
  simp only [Fin.sum_univ_two]
  split_ifs <;> first | rfl | contradiction

private theorem p1ActionF2_mul (A B : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hB : B.det ≠ 0) (p : Fin 3) :
    p1ActionF2 (A * B) p = p1ActionF2 A (p1ActionF2 B p) := by
  rw [p1ActionF2_eq, p1ActionF2_eq, p1ActionF2_eq, ← Matrix.mulVec_mulVec]
  have hv0 : rep2 p ≠ 0 := by fin_cases p <;> decide
  have hBv : B.mulVec (rep2 p) ≠ 0 := by
    intro h0
    have h1 : B.adjugate.mulVec (B.mulVec (rep2 p)) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h1
    have hdet1 : B.det = 1 := by
      have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact this B.det hB
    rw [hdet1, one_smul] at h1
    exact hv0 h1
  have hrep : ∀ v : Fin 2 → ZMod 2, v ≠ 0 → rep2 (proj2 v) = v := by decide
  rw [hrep (B.mulVec (rep2 p)) hBv]

private def matOfPerm3 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  let v0 := rep2 (σ 0)
  let v2 := rep2 (σ 2)
  !![v2 0, v0 0; v2 1, v0 1]

private theorem part3a_gl2_f2 :
    (∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 → B.det ≠ 0 →
      ∀ p : Fin 3, p1ActionF2 (A * B) p = p1ActionF2 A (p1ActionF2 B p)) ∧
    (∀ σ : Equiv.Perm (Fin 3),
      ∃! A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 ∧ ∀ p : Fin 3, p1ActionF2 A p = σ p) ∧
    (∀ i j : Fin 3, charInner (irrepGL2F2 i) (irrepGL2F2 j) = if i = j then 6 else 0) ∧
    (∑ i : Fin 3, (irrepGL2F2 i 1) ^ 2 = 6) ∧
    (∀ σ : Equiv.Perm (Fin 3), (∀ p : Fin 3, σ p = p1ActionF2 (unip2 (1 : ZMod 2)) p) →
      ∀ i : Fin 3, irrepGL2F2 i σ = 0 ∨ irrepGL2F2 i σ = 1 ∨ irrepGL2F2 i σ = -1) := by
  refine ⟨fun A B _ hB p => p1ActionF2_mul A B hB p, ?_, ?_, ?_, ?_⟩
  · intro σ
    refine ⟨matOfPerm3 σ, ?_, ?_⟩
    · revert σ; decide
    · intro A ⟨hdet, hact⟩
      have huniq : ∀ (σ : Equiv.Perm (Fin 3)) (A : Matrix (Fin 2) (Fin 2) (ZMod 2)),
          A.det ≠ 0 → (∀ p : Fin 3, p1ActionF2 A p = σ p) → A = matOfPerm3 σ := by decide
      exact huniq σ A hdet hact
  · intro i j; revert i j; decide
  · decide
  · intro σ hσ i
    have hcheck : ∀ (σ : Equiv.Perm (Fin 3)),
        (∀ p : Fin 3, σ p = p1ActionF2 (unip2 (1 : ZMod 2)) p) →
        ∀ i : Fin 3, irrepGL2F2 i σ = 0 ∨ irrepGL2F2 i σ = 1 ∨ irrepGL2F2 i σ = -1 := by decide
    exact hcheck σ hσ i

private def rep3 (p : Fin 4) : Fin 2 → ZMod 3 :=
  match p.val with
  | 0 => ![0, 1]
  | 1 => ![1, 1]
  | 2 => ![2, 1]
  | _ => ![1, 0]

private def proj3 (v : Fin 2 → ZMod 3) : Fin 4 :=
  if v 1 = 0 then 3
  else
    let q := v 0 * v 1
    if q = 0 then 0 else if q = 1 then 1 else 2

private theorem p1ActionF3_eq (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (p : Fin 4) :
    p1ActionF3 M p = proj3 (M.mulVec (rep3 p)) := by
  dsimp [p1ActionF3, proj3, rep3, Matrix.mulVec, dotProduct]
  simp only [Fin.sum_univ_two]
  split_ifs <;> first | rfl | contradiction

private theorem p1ActionF3_mul (A B : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hB : B.det ≠ 0) (p : Fin 4) :
    p1ActionF3 (A * B) p = p1ActionF3 A (p1ActionF3 B p) := by
  rw [p1ActionF3_eq, p1ActionF3_eq, p1ActionF3_eq, ← Matrix.mulVec_mulVec]
  have hv0 : rep3 p ≠ 0 := by fin_cases p <;> decide
  have hBv : B.mulVec (rep3 p) ≠ 0 := by
    intro h0
    have h1 : B.adjugate.mulVec (B.mulVec (rep3 p)) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h1
    have hdet_sq : B.det * B.det = 1 := by
      have : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide
      exact this B.det hB
    have h2 : B.det • (B.det • rep3 p) = 0 := by rw [h1, smul_zero]
    rw [smul_smul, hdet_sq, one_smul] at h2
    exact hv0 h2
  have hrep : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ c : ZMod 3, c ≠ 0 ∧ rep3 (proj3 v) = c • v := by
    decide
  have hscale : ∀ (c : ZMod 3) (v : Fin 2 → ZMod 3), c ≠ 0 → proj3 (c • v) = proj3 v := by
    decide
  rcases hrep (B.mulVec (rep3 p)) hBv with ⟨c, hc0, hceq⟩
  rw [hceq, Matrix.mulVec_smul, hscale c _ hc0]

private def swap0F3 (k : Fin 4) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  match k.val with
  | 0 => 1
  | 1 => !![2, 1; 0, 1]
  | 2 => !![2, 2; 0, 1]
  | _ => !![0, 1; 1, 0]

private def swapF3 (i j : Fin 4) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  if i = j then 1
  else if i = 0 then swap0F3 j
  else if j = 0 then swap0F3 i
  else swap0F3 i * swap0F3 j * swap0F3 i

private theorem swapF3_spec (i j : Fin 4) :
    (swapF3 i j).det ≠ 0 ∧ ∀ p : Fin 4, p1ActionF3 (swapF3 i j) p = Equiv.swap i j p := by
  revert i j; decide

private theorem part3b_pgl2_f3 :
    (∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 → B.det ≠ 0 →
      ∀ p : Fin 4, p1ActionF3 (A * B) p = p1ActionF3 A (p1ActionF3 B p)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 →
      ((∀ p : Fin 4, p1ActionF3 A p = p) ↔ A = 1 ∨ A = -1)) ∧
    (∀ σ : Equiv.Perm (Fin 4),
      ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 ∧ ∀ p : Fin 4, p1ActionF3 A p = σ p) ∧
    (∀ i j : Fin 5, charInner (irrepPGL2F3 i) (irrepPGL2F3 j) = if i = j then 24 else 0) ∧
    (∑ i : Fin 5, (irrepPGL2F3 i 1) ^ 2 = 24) ∧
    (∀ σ : Equiv.Perm (Fin 4), (∀ p : Fin 4, σ p = p1ActionF3 (unip2 (1 : ZMod 3)) p) →
      ∀ i : Fin 5, irrepPGL2F3 i σ = 0 ∨ irrepPGL2F3 i σ = 1 ∨ irrepPGL2F3 i σ = -1) := by
  refine ⟨fun A B _ hB p => p1ActionF3_mul A B hB p, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hdet
    revert A hdet; decide
  · intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      refine ⟨1, by decide, by decide⟩
    | swap_mul τ i j hne ih =>
      rcases ih with ⟨B, hBdet, hBact⟩
      rcases swapF3_spec i j with ⟨hSdet, hSact⟩
      refine ⟨swapF3 i j * B, ?_, ?_⟩
      · rw [Matrix.det_mul]
        have hnz : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
        exact hnz _ _ hSdet hBdet
      · intro p
        rw [p1ActionF3_mul _ _ hBdet, hBact, hSact]
        rfl
  · intro i j; revert i j; decide
  · decide
  · intro σ hσ i
    have hcheck : ∀ (σ : Equiv.Perm (Fin 4)),
        (∀ p : Fin 4, σ p = p1ActionF3 (unip2 (1 : ZMod 3)) p) →
        ∀ i : Fin 5, irrepPGL2F3 i σ = 0 ∨ irrepPGL2F3 i σ = 1 ∨ irrepPGL2F3 i σ = -1 := by decide
    exact hcheck σ hσ i

/-! ### Section 4: Part 4 - Type `A_1` Kostant Parity Law & `PSL_2(F_5) ≅ A_5` Counterexample -/

private theorem part4a_sl2_parity (K : Type) [Field K] (hchar : (-1 : K) ≠ 1) (d : ℕ) :
    weylCoxeterChar 2 (-1 : K) (fun i => if i.val = 0 then d + 1 else 0) =
      if d % 2 = 0 then 1 else 0 := by
  have hprim : IsPrimitiveNthRoot 2 (-1 : K) := by
    refine ⟨by ring, fun k hk1 hk2 => ?_⟩
    have hk : k = 1 := by omega
    subst hk
    simpa using hchar
  have hkost := part1b_kostant 2 K (-1 : K) (fun i => if i.val = 0 then d + 1 else 0) (by omega) hprim
  by_cases heven : d % 2 = 0
  · rw [if_pos heven]
    have hinj : Function.Injective (fun i : Fin 2 => (if i.val = 0 then d + 1 else 0) % 2) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    rcases hkost.2.1 hinj with ⟨π, hπ, hval⟩
    have hπ1 : π = 1 := by
      ext i
      fin_cases i
      · have h0 := hπ 0
        dsimp [rhoWeight] at h0
        have hlt : (π 0).val < 2 := (π 0).isLt
        have : (π 0).val = 0 := by omega
        exact this
      · have h1 := hπ 1
        dsimp [rhoWeight] at h1
        have hlt : (π 1).val < 2 := (π 1).isLt
        have : (π 1).val = 1 := by omega
        exact this
    rw [hval, hπ1, map_one]
    simp
  · rw [if_neg heven]
    apply hkost.1
    intro hinj
    have h01 : ((if (0 : Fin 2).val = 0 then d + 1 else 0) % 2) =
               ((if (1 : Fin 2).val = 0 then d + 1 else 0) % 2) := by
      simp; omega
    have := hinj h01
    exact absurd this (by decide)

private def a5g2 : alt5 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩

private def a5g2b : alt5 :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩

private def a5g2c : alt5 :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide⟩

private def a5g3 : alt5 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩

private def a5g5a : alt5 :=
  ⟨cycle5, by decide⟩

private def a5g5b : alt5 :=
  ⟨cycle5 * cycle5, by decide⟩

private def conjClassA5 (r : alt5) : Finset alt5 :=
  Finset.univ.image (fun g : alt5 => g * r * g⁻¹)

private theorem card_alt5 : Fintype.card alt5 = 60 := by
  have h120 : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hpart :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1)).card +
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ¬ Equiv.Perm.sign σ = 1)).card = 120 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    have hu : Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1) ∪
              Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ¬ Equiv.Perm.sign σ = 1) =
              Finset.univ := by
      ext σ; simp [em]
    rw [hu, Finset.card_univ, h120]
  have heq_card :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ¬ Equiv.Perm.sign σ = 1)).card := by
    refine Finset.card_bij (fun σ _ => Equiv.swap 0 1 * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, hσ, mul_one]
      decide
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨Equiv.swap 0 1 * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_mul]
        have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 5) 1) = -1 := by decide
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
        · exact absurd h hτ
        · rw [hsw, h]; decide
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hcard_coe : Fintype.card alt5 =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1)).card := by
    rw [Fintype.card_subtype]
    rfl
  omega

private theorem card_conjClassA5_mul_cent (r : alt5) :
    (conjClassA5 r).card * (Finset.univ.filter (fun g : alt5 => g * r * g⁻¹ = r)).card = 60 := by
  have hfib : ∀ x ∈ conjClassA5 r,
      (Finset.univ.filter (fun g : alt5 => g * r * g⁻¹ = x)).card =
      (Finset.univ.filter (fun g : alt5 => g * r * g⁻¹ = r)).card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨h, _, rfl⟩
    refine Finset.card_bij (fun g _ => h⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have h1 : h⁻¹ * (g * r * g⁻¹) * h = h⁻¹ * (h * r * h⁻¹) * h := by rw [hg]
      simpa [mul_assoc] using h1
    · intro g₁ _ g₂ _ heq
      exact mul_left_cancel heq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨h * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      calc (h * k) * r * (h * k)⁻¹ = h * (k * r * k⁻¹) * h⁻¹ := by simp [mul_assoc]
        _ = h * r * h⁻¹ := by rw [hk]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun g : alt5 => g * r * g⁻¹)
    (s := Finset.univ) (t := conjClassA5 r)
    (fun g _ => Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
  rw [Finset.card_univ, card_alt5] at hsum
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum.symm

private theorem cycle5_not_conj_sq :
    ¬ ∃ g : Equiv.Perm (Fin 5), g ∈ alt5 ∧ g * cycle5 * g⁻¹ = cycle5 * cycle5 := by
  rintro ⟨g, hg, hconj⟩
  have hcomm : g * cycle5 = cycle5 * cycle5 * g := by
    calc g * cycle5 = (g * cycle5 * g⁻¹) * g := by simp [mul_assoc]
      _ = cycle5 * cycle5 * g := by rw [hconj]
  have hstep : ∀ i : Fin 5, g (cycle5 i) = (cycle5 * cycle5) (g i) := fun i => by
    have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ i) hcomm
    simpa [Equiv.Perm.mul_apply] using this
  let τ : Equiv.Perm (Fin 5) :=
    { toFun := fun i => ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
      invFun := fun i => ⟨(3 * i.val) % 5, Nat.mod_lt _ (by decide)⟩
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hpow : ∀ k : ℕ, ∀ i : Fin 5, (cycle5 ^ k) i = ⟨(i.val + k) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro k
    induction k with
    | zero => intro i; fin_cases i <;> rfl
    | succ m ih =>
      intro i
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      apply Fin.ext
      dsimp [cycle5]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  have hgeq : g = cycle5 ^ (g 0).val * τ := by
    have hg1 : g 1 = (cycle5 * cycle5) (g 0) := by simpa [cycle5] using hstep 0
    have hg2 : g 2 = (cycle5 * cycle5) (g 1) := by simpa [cycle5] using hstep 1
    have hg3 : g 3 = (cycle5 * cycle5) (g 2) := by simpa [cycle5] using hstep 2
    have hg4 : g 4 = (cycle5 * cycle5) (g 3) := by simpa [cycle5] using hstep 3
    ext i
    rw [Equiv.Perm.mul_apply, hpow]
    fin_cases i
    · change (g 0).val = _
      dsimp [τ]; omega
    · change (g 1).val = _
      rw [hg1]; dsimp [cycle5, τ]; omega
    · change (g 2).val = _
      rw [hg2, hg1]; dsimp [cycle5, τ]; omega
    · change (g 3).val = _
      rw [hg3, hg2, hg1]; dsimp [cycle5, τ]; omega
    · change (g 4).val = _
      rw [hg4, hg3, hg2, hg1]; dsimp [cycle5, τ]; omega
  have hsign_g : Equiv.Perm.sign g = 1 := hg
  have hsign_c : Equiv.Perm.sign cycle5 = 1 := by decide
  have hsign_t : Equiv.Perm.sign τ = -1 := by decide
  rw [hgeq, map_mul, map_pow, hsign_c, one_pow, one_mul, hsign_t] at hsign_g
  exact absurd hsign_g (by decide)

private theorem cent_a5g5a_card :
    (Finset.univ.filter (fun g : alt5 => g * a5g5a * g⁻¹ = a5g5a)).card = 5 := by
  let S : Finset alt5 := {1, a5g5a, a5g5a ^ 2, a5g5a ^ 3, a5g5a ^ 4}
  have hScard : S.card = 5 := by decide
  have heq : Finset.univ.filter (fun g : alt5 => g * a5g5a * g⁻¹ = a5g5a) = S := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hconj
      have hcomm : g.1 * cycle5 = cycle5 * g.1 := by
        have h1 : g.1 * cycle5 * g.1⁻¹ = cycle5 := congrArg Subtype.val hconj
        calc g.1 * cycle5 = (g.1 * cycle5 * g.1⁻¹) * g.1 := by simp [mul_assoc]
          _ = cycle5 * g.1 := by rw [h1]
      have hstep : ∀ i : Fin 5, g.1 (cycle5 i) = cycle5 (g.1 i) := fun i => by
        have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ i) hcomm
        simpa [Equiv.Perm.mul_apply] using this
      have hpow : ∀ k : ℕ, ∀ i : Fin 5, (cycle5 ^ k) i = ⟨(i.val + k) % 5, Nat.mod_lt _ (by decide)⟩ := by
        intro k
        induction k with
        | zero => intro i; fin_cases i <;> rfl
        | succ m ih =>
          intro i
          rw [pow_succ, Equiv.Perm.mul_apply, ih]
          apply Fin.ext
          dsimp [cycle5]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have hgeq : g = a5g5a ^ (g.1 0).val := by
        apply Subtype.ext
        have hg1 : g.1 1 = cycle5 (g.1 0) := by simpa [cycle5] using hstep 0
        have hg2 : g.1 2 = cycle5 (g.1 1) := by simpa [cycle5] using hstep 1
        have hg3 : g.1 3 = cycle5 (g.1 2) := by simpa [cycle5] using hstep 2
        have hg4 : g.1 4 = cycle5 (g.1 3) := by simpa [cycle5] using hstep 3
        ext i
        change (g.1 i).val = ((cycle5 ^ (g.1 0).val) i).val
        rw [hpow]
        fin_cases i
        · change (g.1 0).val = _; dsimp; omega
        · change (g.1 1).val = _; rw [hg1]; dsimp [cycle5]; omega
        · change (g.1 2).val = _; rw [hg2, hg1]; dsimp [cycle5]; omega
        · change (g.1 3).val = _; rw [hg3, hg2, hg1]; dsimp [cycle5]; omega
        · change (g.1 4).val = _; rw [hg4, hg3, hg2, hg1]; dsimp [cycle5]; omega
      rw [hgeq]
      have hlt : (g.1 0).val < 5 := (g.1 0).isLt
      rcases h0 : (g.1 0).val with _ | _ | _ | _ | _ | k
      · simp [S]
      · simp [S]
      · simp [S]
      · simp [S]
      · simp [S]
      · omega
    · intro hmem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [heq, hScard]

private theorem cent_a5g5b_card :
    (Finset.univ.filter (fun g : alt5 => g * a5g5b * g⁻¹ = a5g5b)).card = 5 := by
  have heq : Finset.univ.filter (fun g : alt5 => g * a5g5b * g⁻¹ = a5g5b) =
             Finset.univ.filter (fun g : alt5 => g * a5g5a * g⁻¹ = a5g5a) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hcube : a5g5b ^ 3 = a5g5a := by decide
      rw [← hcube]
      calc g * a5g5b ^ 3 * g⁻¹ = (g * a5g5b * g⁻¹) ^ 3 := by simp [pow_succ, mul_assoc]
        _ = a5g5b ^ 3 := by rw [h]
    · intro h
      have hsq : a5g5a * a5g5a = a5g5b := by decide
      rw [← hsq]
      calc g * (a5g5a * a5g5a) * g⁻¹ = (g * a5g5a * g⁻¹) * (g * a5g5a * g⁻¹) := by simp [mul_assoc]
        _ = a5g5a * a5g5a := by rw [h]
  rw [heq, cent_a5g5a_card]

private theorem cent_a5g3_card :
    (Finset.univ.filter (fun g : alt5 => g * a5g3 * g⁻¹ = a5g3)).card = 3 := by
  let S : Finset alt5 := {1, a5g3, a5g3 * a5g3}
  have hScard : S.card = 3 := by decide
  have heq : Finset.univ.filter (fun g : alt5 => g * a5g3 * g⁻¹ = a5g3) = S := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hconj
      have hcomm : g.1 * a5g3.1 = a5g3.1 * g.1 := by
        have h1 : g.1 * a5g3.1 * g.1⁻¹ = a5g3.1 := congrArg Subtype.val hconj
        calc g.1 * a5g3.1 = (g.1 * a5g3.1 * g.1⁻¹) * g.1 := by simp [mul_assoc]
          _ = a5g3.1 * g.1 := by rw [h1]
      have hstep : ∀ i : Fin 5, g.1 (a5g3.1 i) = a5g3.1 (g.1 i) := fun i => by
        have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ i) hcomm
        simpa [Equiv.Perm.mul_apply] using this
      have ha3_0 : a5g3.1 0 = 1 := by decide
      have ha3_1 : a5g3.1 1 = 2 := by decide
      have ha3_2 : a5g3.1 2 = 0 := by decide
      have ha3_3 : a5g3.1 3 = 3 := by decide
      have ha3_4 : a5g3.1 4 = 4 := by decide
      have hfix3 : a5g3.1 (g.1 3) = g.1 3 := by rw [← hstep 3, ha3_3]
      have hfix4 : a5g3.1 (g.1 4) = g.1 4 := by rw [← hstep 4, ha3_4]
      have hfix_mem : ∀ x : Fin 5, a5g3.1 x = x → x = 3 ∨ x = 4 := by decide
      have hg3_mem := hfix_mem (g.1 3) hfix3
      have hg4_mem := hfix_mem (g.1 4) hfix4
      have hg34_ne : g.1 3 ≠ g.1 4 := fun h => absurd (g.1.injective h) (by decide)
      have hg0_not : g.1 0 ≠ 3 ∧ g.1 0 ≠ 4 := by
        constructor <;> intro h0
        · rcases hg3_mem with h3 | h3
          · exact absurd (g.1.injective (h0.trans h3.symm)) (by decide)
          · rcases hg4_mem with h4 | h4
            · exact absurd (g.1.injective (h0.trans h4.symm)) (by decide)
            · exact hg34_ne (h3.trans h4.symm)
        · rcases hg3_mem with h3 | h3
          · rcases hg4_mem with h4 | h4
            · exact hg34_ne (h3.trans h4.symm)
            · exact absurd (g.1.injective (h0.trans h4.symm)) (by decide)
          · exact absurd (g.1.injective (h0.trans h3.symm)) (by decide)
      have hg1 : g.1 1 = a5g3.1 (g.1 0) := by rw [← ha3_0]; exact hstep 0
      have hg2 : g.1 2 = a5g3.1 (g.1 1) := by rw [← ha3_1]; exact hstep 1
      have hpeq : ∀ σ : Equiv.Perm (Fin 5),
          g.1 0 = σ 0 → g.1 1 = σ 1 → g.1 2 = σ 2 → g.1 3 = σ 3 → g.1 4 = σ 4 →
          g.1 = σ := fun σ s0 s1 s2 s3 s4 => by
        ext i; fin_cases i
        · exact congrArg Fin.val s0
        · exact congrArg Fin.val s1
        · exact congrArg Fin.val s2
        · exact congrArg Fin.val s3
        · exact congrArg Fin.val s4
      have hnot_swap34 : ¬ (g.1 3 = 4 ∧ g.1 4 = 3) := by
        rintro ⟨h3, h4⟩
        have hcase : g.1 0 = 0 ∨ g.1 0 = 1 ∨ g.1 0 = 2 := by
          generalize h0 : g.1 0 = x0; fin_cases x0 <;> simp_all
        rcases hcase with h0 | h0 | h0
        · have hg_eq : g.1 = Equiv.swap 3 4 := hpeq _
            (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [hg2, hg1, h0]; decide)
            (by rw [h3]; decide) (by rw [h4]; decide)
          have hs : Equiv.Perm.sign g.1 = 1 := g.2
          rw [hg_eq] at hs; exact absurd hs (by decide)
        · have hg_eq : g.1 = a5g3.1 * Equiv.swap 3 4 := hpeq _
            (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [hg2, hg1, h0]; decide)
            (by rw [h3]; decide) (by rw [h4]; decide)
          have hs : Equiv.Perm.sign g.1 = 1 := g.2
          rw [hg_eq] at hs; exact absurd hs (by decide)
        · have hg_eq : g.1 = a5g3.1 * a5g3.1 * Equiv.swap 3 4 := hpeq _
            (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [hg2, hg1, h0]; decide)
            (by rw [h3]; decide) (by rw [h4]; decide)
          have hs : Equiv.Perm.sign g.1 = 1 := g.2
          rw [hg_eq] at hs; exact absurd hs (by decide)
      have h34 : g.1 3 = 3 ∧ g.1 4 = 4 := by
        rcases hg3_mem with h3 | h3 <;> rcases hg4_mem with h4 | h4
        · exact absurd (h3.trans h4.symm) hg34_ne
        · exact ⟨h3, h4⟩
        · exact absurd ⟨h3, h4⟩ hnot_swap34
        · exact absurd (h3.trans h4.symm) hg34_ne
      have hcase : g.1 0 = 0 ∨ g.1 0 = 1 ∨ g.1 0 = 2 := by
        generalize h0 : g.1 0 = x0; fin_cases x0 <;> simp_all
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases hcase with h0 | h0 | h0
      · left; exact Subtype.ext (hpeq _
          (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [hg2, hg1, h0]; decide)
          (by rw [h34.1]; decide) (by rw [h34.2]; decide))
      · right; left; exact Subtype.ext (hpeq _
          (by rw [h0]; decide) (by rw [hg1, h0]) (by rw [hg2, hg1, h0]; decide)
          (by rw [h34.1]; decide) (by rw [h34.2]; decide))
      · right; right; exact Subtype.ext (hpeq _
          (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [hg2, hg1, h0]; decide)
          (by rw [h34.1]; decide) (by rw [h34.2]; decide))
    · intro hmem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> decide
  rw [heq, hScard]

private theorem cent_a5g2_card :
    (Finset.univ.filter (fun g : alt5 => g * a5g2 * g⁻¹ = a5g2)).card = 4 := by
  let S : Finset alt5 := {1, a5g2, a5g2b, a5g2c}
  have hScard : S.card = 4 := by decide
  have heq : Finset.univ.filter (fun g : alt5 => g * a5g2 * g⁻¹ = a5g2) = S := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hconj
      have hcomm : g.1 * a5g2.1 = a5g2.1 * g.1 := by
        have h1 : g.1 * a5g2.1 * g.1⁻¹ = a5g2.1 := congrArg Subtype.val hconj
        calc g.1 * a5g2.1 = (g.1 * a5g2.1 * g.1⁻¹) * g.1 := by simp [mul_assoc]
          _ = a5g2.1 * g.1 := by rw [h1]
      have hstep : ∀ i : Fin 5, g.1 (a5g2.1 i) = a5g2.1 (g.1 i) := fun i => by
        have := congrArg (fun σ : Equiv.Perm (Fin 5) => σ i) hcomm
        simpa [Equiv.Perm.mul_apply] using this
      have ha2_0 : a5g2.1 0 = 1 := by decide
      have ha2_1 : a5g2.1 1 = 0 := by decide
      have ha2_2 : a5g2.1 2 = 3 := by decide
      have ha2_3 : a5g2.1 3 = 2 := by decide
      have ha2_4 : a5g2.1 4 = 4 := by decide
      have hfix4 : a5g2.1 (g.1 4) = g.1 4 := by rw [← hstep 4, ha2_4]
      have hfix_only : ∀ x : Fin 5, a5g2.1 x = x → x = 4 := by decide
      have hg4 : g.1 4 = 4 := hfix_only (g.1 4) hfix4
      have hg1 : g.1 1 = a5g2.1 (g.1 0) := by rw [← ha2_0]; exact hstep 0
      have hg3 : g.1 3 = a5g2.1 (g.1 2) := by rw [← ha2_2]; exact hstep 2
      have hg0_ne4 : g.1 0 ≠ 4 := fun h => absurd (g.1.injective (h.trans hg4.symm)) (by decide)
      have hg2_ne4 : g.1 2 ≠ 4 := fun h => absurd (g.1.injective (h.trans hg4.symm)) (by decide)
      have hg2_ne0 : g.1 2 ≠ g.1 0 := fun h => absurd (g.1.injective h) (by decide)
      have hg2_ne1 : g.1 2 ≠ g.1 1 := fun h => absurd (g.1.injective h) (by decide)
      have hpeq : ∀ σ : Equiv.Perm (Fin 5),
          g.1 0 = σ 0 → g.1 1 = σ 1 → g.1 2 = σ 2 → g.1 3 = σ 3 → g.1 4 = σ 4 →
          g.1 = σ := fun σ s0 s1 s2 s3 s4 => by
        ext i; fin_cases i
        · exact congrArg Fin.val s0
        · exact congrArg Fin.val s1
        · exact congrArg Fin.val s2
        · exact congrArg Fin.val s3
        · exact congrArg Fin.val s4
      have hfin : g.1 = 1 ∨ g.1 = a5g2.1 ∨ g.1 = a5g2b.1 ∨ g.1 = a5g2c.1 := by
        generalize h0 : g.1 0 = x0; generalize h2 : g.1 2 = x2; fin_cases x0 <;> fin_cases x2
        all_goals
          first
          | exact absurd h0 hg0_ne4
          | exact absurd h2 hg2_ne4
          | exact absurd (h2.trans h0.symm) hg2_ne0
          | (have h1e : g.1 1 = a5g2.1 (g.1 0) := hg1
             rw [h0] at h1e
             exact absurd (h2.trans (by rw [h1e]; decide : _ = g.1 1)) hg2_ne1)
          | (left; exact hpeq _ (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [h2]; decide) (by rw [hg3, h2]; decide) (by rw [hg4]; decide))
          | (right; left; exact hpeq _ (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [h2]; decide) (by rw [hg3, h2]; decide) (by rw [hg4]; decide))
          | (right; right; left; exact hpeq _ (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [h2]; decide) (by rw [hg3, h2]; decide) (by rw [hg4]; decide))
          | (right; right; right; exact hpeq _ (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [h2]; decide) (by rw [hg3, h2]; decide) (by rw [hg4]; decide))
          | (exfalso
             have hsign : Equiv.Perm.sign g.1 = 1 := g.2
             first
             | (have hg_eq : g.1 = Equiv.swap 2 3 := hpeq _ (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [h2]; decide) (by rw [hg3, h2]; decide) (by rw [hg4]; decide)
                rw [hg_eq] at hsign; exact absurd hsign (by decide))
             | (have hg_eq : g.1 = Equiv.swap 0 1 := hpeq _ (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [h2]; decide) (by rw [hg3, h2]; decide) (by rw [hg4]; decide)
                rw [hg_eq] at hsign; exact absurd hsign (by decide))
             | (have hg_eq : g.1 = Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2 := hpeq _ (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [h2]; decide) (by rw [hg3, h2]; decide) (by rw [hg4]; decide)
                rw [hg_eq] at hsign; exact absurd hsign (by decide))
             | (have hg_eq : g.1 = Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 0 3 := hpeq _ (by rw [h0]; decide) (by rw [hg1, h0]; decide) (by rw [h2]; decide) (by rw [hg3, h2]; decide) (by rw [hg4]; decide)
                rw [hg_eq] at hsign; exact absurd hsign (by decide)))
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases hfin with h | h | h | h
      · left; exact Subtype.ext h
      · right; left; exact Subtype.ext h
      · right; right; left; exact Subtype.ext h
      · right; right; right; exact Subtype.ext h
    · intro hmem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> decide
  rw [heq, hScard]

private theorem part4b_a5_counterexample :
    (cycle5 ∈ alt5 ∧ cycle5 * cycle5 ∈ alt5) ∧
    (¬ ∃ g : Equiv.Perm (Fin 5), g ∈ alt5 ∧ g * cycle5 * g⁻¹ = cycle5 * cycle5) ∧
    (¬ ∃ χ : alt5 → ℤ, IsClassFun alt5 χ ∧ χ 1 = 3 ∧ charInner χ χ = 60) := by
  refine ⟨⟨by decide, by decide⟩, cycle5_not_conj_sq, ?_⟩
  rintro ⟨χ, hcf, hdeg, hnorm⟩
  let C1 : Finset alt5 := conjClassA5 1
  let C2 : Finset alt5 := conjClassA5 a5g2
  let C3 : Finset alt5 := conjClassA5 a5g3
  let C5a : Finset alt5 := conjClassA5 a5g5a
  let C5b : Finset alt5 := conjClassA5 a5g5b
  have hcard1 : C1.card = 1 := by
    have h1 : C1 = {1} := by
      ext x; simp [C1, conjClassA5, eq_comm]
    rw [h1, Finset.card_singleton]
  have hcard2 : C2.card = 15 := by
    have h := card_conjClassA5_mul_cent a5g2
    rw [cent_a5g2_card] at h; change C2.card * 4 = 60 at h; omega
  have hcard3 : C3.card = 20 := by
    have h := card_conjClassA5_mul_cent a5g3
    rw [cent_a5g3_card] at h; change C3.card * 3 = 60 at h; omega
  have hcard5a : C5a.card = 12 := by
    have h := card_conjClassA5_mul_cent a5g5a
    rw [cent_a5g5a_card] at h; change C5a.card * 5 = 60 at h; omega
  have hcard5b : C5b.card = 12 := by
    have h := card_conjClassA5_mul_cent a5g5b
    rw [cent_a5g5b_card] at h; change C5b.card * 5 = 60 at h; omega
  have hconj_pow : ∀ (r x : alt5) (k : ℕ), x ∈ conjClassA5 r → (x ^ k = 1 ↔ r ^ k = 1) := by
    intro r x k hx
    rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
    have hp : (g * r * g⁻¹) ^ k = g * r ^ k * g⁻¹ := by
      induction k with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, ih]; simp [mul_assoc]
    rw [hp]
    constructor
    · intro h
      have h1 : g⁻¹ * (g * r ^ k * g⁻¹) * g = g⁻¹ * 1 * g := by rw [h]
      simpa [mul_assoc] using h1
    · intro h; rw [h]; simp
  have hd12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx1 : x ^ 1 = 1 := (hconj_pow 1 x 1 h1).mpr (by decide)
    have hr2 : a5g2 ^ 1 = 1 := (hconj_pow a5g2 x 1 h2).mp hx1
    exact absurd hr2 (by decide)
  have hd13 : Disjoint (C1 ∪ C2) C3 := by
    rw [Finset.disjoint_left]
    intro x h12 h3
    have hx2 : x ^ 2 = 1 := by
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact (hconj_pow 1 x 2 h1).mpr (by decide)
      · exact (hconj_pow a5g2 x 2 h2).mpr (by decide)
    have hr3 : a5g3 ^ 2 = 1 := (hconj_pow a5g3 x 2 h3).mp hx2
    exact absurd hr3 (by decide)
  have hd15a : Disjoint (C1 ∪ C2 ∪ C3) C5a := by
    rw [Finset.disjoint_left]
    intro x h123 h5
    have hx6 : x ^ 6 = 1 := by
      rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (hconj_pow 1 x 6 h1).mpr (by decide)
        · exact (hconj_pow a5g2 x 6 h2).mpr (by decide)
      · exact (hconj_pow a5g3 x 6 h3).mpr (by decide)
    have hr5 : a5g5a ^ 6 = 1 := (hconj_pow a5g5a x 6 h5).mp hx6
    exact absurd hr5 (by decide)
  have hd15b : Disjoint (C1 ∪ C2 ∪ C3 ∪ C5a) C5b := by
    rw [Finset.disjoint_left]
    intro x h1235 h5b
    rcases Finset.mem_union.mp h1235 with h123 | h5a
    · have hx6 : x ^ 6 = 1 := by
        rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (hconj_pow 1 x 6 h1).mpr (by decide)
          · exact (hconj_pow a5g2 x 6 h2).mpr (by decide)
        · exact (hconj_pow a5g3 x 6 h3).mpr (by decide)
      have hr5 : a5g5b ^ 6 = 1 := (hconj_pow a5g5b x 6 h5b).mp hx6
      exact absurd hr5 (by decide)
    · rcases Finset.mem_image.mp h5a with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp h5b with ⟨g₂, _, hg⟩
      apply cycle5_not_conj_sq
      refine ⟨(g₂⁻¹ * g₁).1, (g₂⁻¹ * g₁).2, ?_⟩
      have hsub : (g₂⁻¹ * g₁) * a5g5a * (g₂⁻¹ * g₁)⁻¹ = a5g5b := by
        calc (g₂⁻¹ * g₁) * a5g5a * (g₂⁻¹ * g₁)⁻¹ = g₂⁻¹ * (g₁ * a5g5a * g₁⁻¹) * g₂ := by
              simp [mul_assoc]
          _ = g₂⁻¹ * (g₂ * a5g5b * g₂⁻¹) * g₂ := by rw [← hg]
          _ = a5g5b := by simp [mul_assoc]
      exact congrArg Subtype.val hsub
  have huniv : (Finset.univ : Finset alt5) = C1 ∪ C2 ∪ C3 ∪ C5a ∪ C5b := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd15b, Finset.card_union_of_disjoint hd15a,
        Finset.card_union_of_disjoint hd13, Finset.card_union_of_disjoint hd12,
        hcard1, hcard2, hcard3, hcard5a, hcard5b, card_alt5]
  have hclass_sum : ∀ (r : alt5) (w : alt5), w * r * w⁻¹ = r⁻¹ →
      (∑ x ∈ conjClassA5 r, χ x * χ x⁻¹) = ((conjClassA5 r).card : ℤ) * (χ r * χ r) := by
    intro r w hw
    have hri : χ r⁻¹ = χ r := by rw [← hw, hcf w r]
    have hconst : ∀ x ∈ conjClassA5 r, χ x * χ x⁻¹ = χ r * χ r := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
      have hinv_eq : (g * r * g⁻¹)⁻¹ = g * r⁻¹ * g⁻¹ := by group
      rw [hinv_eq, hcf g r, hcf g r⁻¹, hri]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  let w3 : alt5 := ⟨Equiv.swap 0 1 * Equiv.swap 3 4, by decide⟩
  let w5 : alt5 := ⟨Equiv.swap 1 4 * Equiv.swap 2 3, by decide⟩
  dsimp [charInner] at hnorm
  rw [huniv, Finset.sum_union hd15b, Finset.sum_union hd15a,
      Finset.sum_union hd13, Finset.sum_union hd12] at hnorm
  rw [hclass_sum 1 1 (by decide),
      hclass_sum a5g2 1 (by decide),
      hclass_sum a5g3 w3 (by decide),
      hclass_sum a5g5a w5 (by decide),
      hclass_sum a5g5b w5 (by decide)] at hnorm
  change (C1.card : ℤ) * (χ 1 * χ 1) + (C2.card : ℤ) * (χ a5g2 * χ a5g2) +
      (C3.card : ℤ) * (χ a5g3 * χ a5g3) + (C5a.card : ℤ) * (χ a5g5a * χ a5g5a) +
      (C5b.card : ℤ) * (χ a5g5b * χ a5g5b) = 60 at hnorm
  rw [hcard1, hcard2, hcard3, hcard5a, hcard5b, hdeg] at hnorm
  set a := χ a5g2
  set b := χ a5g3
  set c := χ a5g5a
  set d := χ a5g5b
  have heq : 15 * (a * a) + 20 * (b * b) + 12 * (c * c) + 12 * (d * d) = 51 := by omega
  have ha_sq : a * a ≥ 0 := mul_self_nonneg a
  have hb_sq : b * b ≥ 0 := mul_self_nonneg b
  have hc_sq : c * c ≥ 0 := mul_self_nonneg c
  have hd_sq : d * d ≥ 0 := mul_self_nonneg d
  have ha_le : a * a ≤ 3 := by omega
  have ha_odd : a * a = 1 := by
    have hmod4 : (15 * (a * a)) % 4 = 3 := by omega
    omega
  have hrest : 5 * (b * b) + 3 * (c * c) + 3 * (d * d) = 9 := by omega
  have hb_le : b * b ≤ 1 := by omega
  have hb0 : b * b = 0 := by
    have hmod3 : (5 * (b * b)) % 3 = 0 := by omega
    omega
  have hcd : c * c + d * d = 3 := by omega
  have hc_bound : -2 ≤ c ∧ c ≤ 2 := by
    constructor <;> by_contra h <;> nlinarith
  have hd_bound : -2 ≤ d ∧ d ≤ 2 := by
    constructor <;> by_contra h <;> nlinarith
  have hno_sum3 : ∀ x y : ℤ, -2 ≤ x → x ≤ 2 → -2 ≤ y → y ≤ 2 → x * x + y * y ≠ 3 := by
    intro x y hx1 hx2 hy1 hy2
    have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
  exact hno_sum3 c d hc_bound.1 hc_bound.2 hd_bound.1 hd_bound.2 hcd

end OMA.P_mo_162710

open OMA.S_mo_162710
open OMA.P_mo_162710

theorem OMA.solution : type_of% @OMA.S_mo_162710.main :=
  ⟨part1a_denom_ne_zero, part1b_kostant, part1c_coxeter_eigen,
   part2a_gl2_conj, part2b_sl2_f3_split,
   part3a_gl2_f2, part3b_pgl2_f3,
   part4a_sl2_parity, part4b_a5_counterexample⟩
