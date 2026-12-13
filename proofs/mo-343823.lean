import OMAStatements.S_mo_343823

open OMA.S_mo_343823

namespace MO343823Proof

section BezoutInK0

private lemma fin_prod_univ_succ {R : Type*} [CommMonoid R] {r : ℕ} (f : Fin (r + 1) → R) :
    (∏ i : Fin (r + 1), f i) = f 0 * ∏ i : Fin r, f i.succ := by
  have huniv : (Finset.univ : Finset (Fin (r + 1))) =
      insert 0 ((Finset.univ : Finset (Fin r)).map ⟨Fin.succ, Fin.succ_injective r⟩) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, true_iff]
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  have hnotmem : (0 : Fin (r + 1)) ∉
      (Finset.univ : Finset (Fin r)).map ⟨Fin.succ, Fin.succ_injective r⟩ := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, not_exists]
    intro j
    exact Fin.succ_ne_zero j
  rw [huniv, Finset.prod_insert hnotmem, Finset.prod_map]
  rfl

private lemma hypClass_sub_linear {R : Type*} [CommRing R] (d : ℕ) :
    codimFiltration 2 (hypClass (R := R) d - (d : R) • Polynomial.X) := by
  unfold codimFiltration hypClass
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have hX_dvd_sq : (Polynomial.X : Polynomial R) ∣ Polynomial.X ^ 2 := by
        refine ⟨Polynomial.X, ?_⟩
        rw [sq]
      have hX_dvd_hyp : (Polynomial.X : Polynomial R) ∣ ((1 : Polynomial R) - (1 - Polynomial.X) ^ d) := by
        have h1 : (Polynomial.X : Polynomial R) ∣
            ((1 : Polynomial R) - (1 - Polynomial.X) ^ d - (d : R) • Polynomial.X) :=
          dvd_trans hX_dvd_sq ih
        have h2 : (Polynomial.X : Polynomial R) ∣ (d : R) • Polynomial.X := by
          refine ⟨Polynomial.C (d : R), ?_⟩
          rw [Polynomial.smul_eq_C_mul, mul_comm]
        have hsum := dvd_add h1 h2
        rwa [sub_add_cancel] at hsum
      have hX2_dvd_prod : (Polynomial.X : Polynomial R) ^ 2 ∣
          ((1 : Polynomial R) - (1 - Polynomial.X) ^ d) * Polynomial.X := by
        rcases hX_dvd_hyp with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [hq, sq, mul_assoc, mul_comm q Polynomial.X, ← mul_assoc]
      have hident :
          ((1 : Polynomial R) - (1 - Polynomial.X) ^ (d + 1) - ((d + 1 : ℕ) : R) • Polynomial.X) =
          ((1 : Polynomial R) - (1 - Polynomial.X) ^ d - (d : R) • Polynomial.X) -
            ((1 : Polynomial R) - (1 - Polynomial.X) ^ d) * Polynomial.X := by
        rw [pow_succ, mul_sub, mul_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
          sub_mul, one_mul]
        simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]
      rw [hident]
      exact dvd_sub ih hX2_dvd_prod

private lemma prod_hypClass_k0Eq {R : Type*} [CommRing R] (r : ℕ) (d : Fin r → ℕ) :
    k0Eq r (∏ i : Fin r, hypClass (R := R) (d i))
      ((∏ i : Fin r, (d i : R)) • Polynomial.X ^ r) := by
  unfold k0Eq
  induction r with
  | zero =>
      simp
  | succ r ih =>
      rw [fin_prod_univ_succ, fin_prod_univ_succ]
      rcases hypClass_sub_linear (R := R) (d 0) with ⟨q₀, hq₀⟩
      rcases ih (fun i : Fin r => d i.succ) with ⟨q₁, hq₁⟩
      have h0 : hypClass (R := R) (d 0) = (d 0 : R) • Polynomial.X + Polynomial.X ^ 2 * q₀ :=
        eq_add_of_sub_eq' hq₀
      have h1 : (∏ i : Fin r, hypClass (R := R) (d i.succ)) =
          (∏ i : Fin r, (d i.succ : R)) • Polynomial.X ^ r + Polynomial.X ^ (r + 1) * q₁ :=
        eq_add_of_sub_eq' hq₁
      set D : R := ∏ i : Fin r, (d i.succ : R)
      set a : R := (d 0 : R)
      refine ⟨a • q₁ + D • q₀ + (Polynomial.X : Polynomial R) * q₀ * q₁, ?_⟩
      rw [h0, h1]
      have hterm1 : (a • (Polynomial.X : Polynomial R)) * (D • (Polynomial.X : Polynomial R) ^ r) =
          (a * D) • Polynomial.X ^ (r + 1) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ']
      have hterm2 : (a • (Polynomial.X : Polynomial R)) * (Polynomial.X ^ (r + 1) * q₁) =
          Polynomial.X ^ (r + 2) * (a • q₁) := by
        rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← pow_succ']
      have hterm3 : (Polynomial.X ^ 2 * q₀) * (D • (Polynomial.X : Polynomial R) ^ r) =
          Polynomial.X ^ (r + 2) * (D • q₀) := by
        rw [mul_smul_comm, mul_smul_comm, mul_right_comm, ← pow_add, add_comm 2 r]
      have hterm4 : (Polynomial.X ^ 2 * q₀) * (Polynomial.X ^ (r + 1) * q₁) =
          Polynomial.X ^ (r + 2) * (Polynomial.X * q₀ * q₁) := by
        calc
          (Polynomial.X ^ 2 * q₀) * (Polynomial.X ^ (r + 1) * q₁)
              = (Polynomial.X ^ 2 * Polynomial.X ^ (r + 1)) * (q₀ * q₁) := by
                rw [mul_mul_mul_comm]
          _ = Polynomial.X ^ (r + 3) * (q₀ * q₁) := by
                rw [← pow_add, show 2 + (r + 1) = r + 3 by omega]
          _ = Polynomial.X ^ (r + 2) * (Polynomial.X * q₀ * q₁) := by
                rw [pow_succ, mul_assoc, mul_assoc]
      rw [add_mul, mul_add, mul_add, hterm1, hterm2, hterm3, hterm4,
        mul_add, mul_add, add_assoc, add_sub_cancel_left, ← add_assoc]

private lemma codim_filtration_bezout {R : Type*} [CommRing R] (n p q : ℕ) (hpq : p + q = n)
    (y z rY rZ : Polynomial R) (degY degZ : R)
    (hy : y = degY • Polynomial.X ^ p + rY) (hrY : codimFiltration (p + 1) rY)
    (hz : z = degZ • Polynomial.X ^ q + rZ) (hrZ : codimFiltration (q + 1) rZ) :
    k0Eq n (y * z) ((degY * degZ) • Polynomial.X ^ n) := by
  unfold k0Eq
  rcases hrY with ⟨a, ha⟩
  rcases hrZ with ⟨b, hb⟩
  refine ⟨degY • b + degZ • a + (Polynomial.X : Polynomial R) * a * b, ?_⟩
  rw [hy, hz, ha, hb]
  have h1 : (degY • (Polynomial.X : Polynomial R) ^ p) * (degZ • (Polynomial.X : Polynomial R) ^ q) =
      (degY * degZ) • (Polynomial.X : Polynomial R) ^ n := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hpq]
  have h2 : (degY • (Polynomial.X : Polynomial R) ^ p) * (Polynomial.X ^ (q + 1) * b) =
      Polynomial.X ^ (n + 1) * (degY • b) := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← pow_add,
      show p + (q + 1) = n + 1 by omega]
  have h3 : (Polynomial.X ^ (p + 1) * a) * (degZ • (Polynomial.X : Polynomial R) ^ q) =
      Polynomial.X ^ (n + 1) * (degZ • a) := by
    rw [mul_smul_comm, mul_smul_comm, mul_right_comm, ← pow_add,
      show p + 1 + q = n + 1 by omega]
  have h4 : (Polynomial.X ^ (p + 1) * a) * (Polynomial.X ^ (q + 1) * b) =
      Polynomial.X ^ (n + 1) * (Polynomial.X * a * b) := by
    calc
      (Polynomial.X ^ (p + 1) * a) * (Polynomial.X ^ (q + 1) * b)
          = (Polynomial.X ^ (p + 1) * Polynomial.X ^ (q + 1)) * (a * b) := by
            rw [mul_mul_mul_comm]
      _ = Polynomial.X ^ (n + 2) * (a * b) := by
            rw [← pow_add, show p + 1 + (q + 1) = n + 2 by omega]
      _ = Polynomial.X ^ (n + 1) * (Polynomial.X * a * b) := by
            rw [pow_succ, mul_assoc, mul_assoc]
  rw [add_mul, mul_add, mul_add, h1, h2, h3, h4,
    mul_add, mul_add, add_assoc, add_sub_cancel_left, ← add_assoc]

end BezoutInK0

section EulerCharacteristic

private lemma eulerChar_eq_of_k0Eq (n : ℕ) (p q : Polynomial ℤ) (h : k0Eq n p q) :
    eulerChar n p = eulerChar n q := by
  rcases h with ⟨r, hr⟩
  unfold eulerChar
  refine Finset.sum_congr rfl fun k hk => ?_
  have hlt : k < n + 1 := Finset.mem_range.mp hk
  have hc : (p - q).coeff k = 0 := by
    rw [hr, Polynomial.coeff_X_pow_mul']
    exact if_neg (not_le.mpr hlt)
  rw [Polynomial.coeff_sub] at hc
  exact sub_eq_zero.mp hc

private lemma eulerChar_smul_X_pow (n : ℕ) (c : ℤ) :
    eulerChar n (c • (Polynomial.X : Polynomial ℤ) ^ n) = c := by
  unfold eulerChar
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (c • (Polynomial.X : Polynomial ℤ) ^ n).coeff k = if k = n then c else 0 := by
    intro k _
    rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

private lemma eulerChar_prod_hypClass (n : ℕ) (d : Fin n → ℕ) :
    eulerChar n (∏ i : Fin n, hypClass (R := ℤ) (d i)) = ∏ i : Fin n, (d i : ℤ) := by
  rw [eulerChar_eq_of_k0Eq n _ _ (prod_hypClass_k0Eq n d)]
  exact eulerChar_smul_X_pow n (∏ i : Fin n, (d i : ℤ))

private lemma coeff_mul_one_sub_X (f : Polynomial ℤ) :
    ∀ k : ℕ, (f * (1 - Polynomial.X)).coeff k =
      if k = 0 then f.coeff 0 else f.coeff k - f.coeff (k - 1) := by
  intro k
  rw [mul_sub, mul_one, Polynomial.coeff_sub]
  cases k with
  | zero =>
      simp
  | succ k =>
      simp [Polynomial.coeff_mul_X]

private lemma eulerChar_mul_one_sub_X (n : ℕ) (f : Polynomial ℤ) :
    eulerChar n (f * (1 - Polynomial.X)) = f.coeff n := by
  unfold eulerChar
  induction n with
  | zero =>
      simp [coeff_mul_one_sub_X]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, coeff_mul_one_sub_X]
      simp

private lemma coeff_one_sub_X_pow (k : ℕ) :
    ∀ n : ℕ, ((1 - Polynomial.X : Polynomial ℤ) ^ k).coeff n =
      (-1 : ℤ) ^ n * (k.choose n : ℤ) := by
  induction k with
  | zero =>
      intro n
      cases n with
      | zero => simp
      | succ n => simp [Polynomial.coeff_one]
  | succ k ih =>
      intro n
      rw [pow_succ, coeff_mul_one_sub_X]
      cases n with
      | zero =>
          simp [ih 0]
      | succ n =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [ih (n + 1), ih n, Nat.choose_succ_succ, Nat.cast_add, pow_succ, mul_neg_one]
          ring

private lemma eulerChar_one_sub_X_pow (n m : ℕ) (hm : 1 ≤ m) :
    eulerChar n ((1 - Polynomial.X : Polynomial ℤ) ^ m) =
      (-1 : ℤ) ^ n * ((m - 1).choose n : ℤ) := by
  have hm' : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm']
  rw [pow_succ, eulerChar_mul_one_sub_X, coeff_one_sub_X_pow]

private lemma eulerChar_one_sub_X_vanish (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    eulerChar n ((1 - Polynomial.X : Polynomial ℤ) ^ m) = 0 := by
  rw [eulerChar_one_sub_X_pow n m hm1, Nat.choose_eq_zero_of_lt (by omega)]
  simp

private lemma eulerChar_one_sub_X_top (n : ℕ) :
    eulerChar n ((1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)) = (-1 : ℤ) ^ n := by
  rw [eulerChar_one_sub_X_pow n (n + 1) (by omega)]
  simp

private lemma eulerChar_hypClass (n d : ℕ) (hd : 1 ≤ d) :
    eulerChar n (hypClass (R := ℤ) d) = 1 - (-1 : ℤ) ^ n * ((d - 1).choose n : ℤ) := by
  unfold hypClass eulerChar
  have hsub : (∑ k ∈ Finset.range (n + 1), (1 - (1 - Polynomial.X : Polynomial ℤ) ^ d).coeff k) =
      (∑ k ∈ Finset.range (n + 1), (1 : Polynomial ℤ).coeff k) -
      (∑ k ∈ Finset.range (n + 1), ((1 - Polynomial.X : Polynomial ℤ) ^ d).coeff k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Polynomial.coeff_sub _ _ k
  rw [hsub]
  have h1 : (∑ k ∈ Finset.range (n + 1), (1 : Polynomial ℤ).coeff k) = 1 := by
    have hterm : ∀ k ∈ Finset.range (n + 1), (1 : Polynomial ℤ).coeff k = if k = 0 then 1 else 0 := by
      intro k _; exact Polynomial.coeff_one
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  rw [h1]
  exact congrArg (1 - ·) (eulerChar_one_sub_X_pow n d hd)

end EulerCharacteristic

section SpecZObstruction

private lemma prod_hypClass_not_k0Eq_zero (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    ¬ k0Eq n (∏ i : Fin n, hypClass (R := ℤ) (d i)) 0 := by
  intro h
  have he := eulerChar_eq_of_k0Eq n _ _ h
  rw [eulerChar_prod_hypClass] at he
  have h0 : eulerChar n 0 = 0 := by unfold eulerChar; simp
  rw [h0] at he
  have hne : (∏ i : Fin n, (d i : ℤ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hd i))
  exact hne he

private lemma isShortExactZMod_of_pos (m : ℕ) (hm : 0 < m) : isShortExactZMod m := by
  cases m with
  | zero => omega
  | succ k =>
      have hnat : ∀ n : ℕ, (n : ZMod (k + 1)) = 0 ↔ (k + 1) ∣ n := by
        intro n
        constructor
        · intro h
          have hv := congrArg (fun z : ZMod (k + 1) => (z : Fin (k + 1)).val) h
          change n % (k + 1) = 0 at hv
          exact Nat.dvd_of_mod_eq_zero hv
        · rintro ⟨q, rfl⟩
          apply Fin.ext
          change ((k + 1) * q) % (k + 1) = 0
          exact Nat.mul_mod_right (k + 1) q
      refine ⟨?_, ?_, ?_⟩
      · intro x y h
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero k)) h
      · intro a
        refine ⟨((a : Fin (k + 1)).val : ℤ), ?_⟩
        rw [Int.cast_natCast]
        exact Fin.ext (Nat.mod_eq_of_lt (a : Fin (k + 1)).isLt)
      · intro x
        cases x with
        | ofNat n =>
            change ((n : ℤ) : ZMod (k + 1)) = 0 ↔ ∃ y : ℤ, ((k + 1 : ℕ) : ℤ) * y = (n : ℤ)
            rw [Int.cast_natCast, hnat]
            constructor
            · rintro ⟨q, rfl⟩
              exact ⟨(q : ℤ), by push_cast; rfl⟩
            · rintro ⟨y, hy⟩
              have hy0 : 0 ≤ y := by
                have hpos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
                nlinarith
              refine ⟨y.toNat, ?_⟩
              have htoNat : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
              exact Int.ofNat.inj (show (n : ℤ) = (((k + 1) * y.toNat : ℕ) : ℤ) by rw [Int.natCast_mul, htoNat, hy])
        | negSucc n =>
            have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
            rw [hneg, Int.cast_neg, Int.cast_natCast, neg_eq_zero, hnat]
            constructor
            · rintro ⟨q, hq⟩
              refine ⟨-(q : ℤ), ?_⟩
              rw [mul_neg, ← Int.natCast_mul, ← hq]
            · rintro ⟨y, hy⟩
              have hy0 : 0 ≤ -y := by
                have hpos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
                nlinarith
              refine ⟨(-y).toNat, ?_⟩
              have htoNat : (((-y).toNat : ℕ) : ℤ) = -y := Int.toNat_of_nonneg hy0
              exact Int.ofNat.inj (show ((n + 1 : ℕ) : ℤ) = (((k + 1) * (-y).toNat : ℕ) : ℤ) by rw [Int.natCast_mul, htoNat, mul_neg, hy, neg_neg])

private lemma zero_ne_one_zmod (m : ℕ) (hm : 2 ≤ m) : (0 : ZMod m) ≠ 1 := by
  cases m with
  | zero => omega
  | succ k =>
      intro h
      have hv := congrArg (fun z : ZMod (k + 1) => (z : Fin (k + 1)).val) h
      change 0 = 1 % (k + 1) at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega

private lemma additive_invariant_vanishes_on_torsion {G : Type} [AddCommGroup G]
    (φ : ℕ × List ℕ → G)
    (hadd : ∀ r₁ r₂ ms₁ ms₂, φ (r₁ + r₂, ms₁ ++ ms₂) = φ (r₁, ms₁) + φ (r₂, ms₂))
    (hseq : ∀ m : ℕ, 0 < m → φ (1, []) = φ (1, []) + φ (0, [m]))
    (r : ℕ) (ms : List ℕ) (hms : ∀ m ∈ ms, 0 < m) :
    φ (r, ms) = φ (r, []) := by
  have hsingle : ∀ m : ℕ, 0 < m → φ (0, [m]) = 0 := by
    intro m hm
    have h := hseq m hm
    exact add_left_cancel (h.symm.trans (add_zero (φ (1, []))).symm)
  induction ms with
  | nil => rfl
  | cons m t ih =>
      have hm : 0 < m := hms m (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, 0 < x := fun x hx => hms x (List.mem_cons_of_mem m hx)
      have hsplit : φ (r, m :: t) = φ (0, [m]) + φ (r, t) := by
        simpa using hadd 0 r [m] t
      rw [hsplit, hsingle m hm, zero_add, ih ht]

end SpecZObstruction

end MO343823Proof

theorem OMA.solution : type_of% @OMA.S_mo_343823.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro R _ d
    exact MO343823Proof.hypClass_sub_linear d
  · intro R _ r d
    exact MO343823Proof.prod_hypClass_k0Eq r d
  · intro R _ n p q hpq y z rY rZ degY degZ hy hrY hz hrZ
    exact MO343823Proof.codim_filtration_bezout n p q hpq y z rY rZ degY degZ hy hrY hz hrZ
  · exact MO343823Proof.eulerChar_eq_of_k0Eq
  · exact MO343823Proof.eulerChar_prod_hypClass
  · exact MO343823Proof.eulerChar_one_sub_X_vanish
  · exact MO343823Proof.eulerChar_one_sub_X_top
  · exact MO343823Proof.eulerChar_hypClass
  · exact MO343823Proof.prod_hypClass_not_k0Eq_zero
  · exact MO343823Proof.isShortExactZMod_of_pos
  · exact MO343823Proof.zero_ne_one_zmod
  · intro G _ φ hadd hseq r ms hms
    exact MO343823Proof.additive_invariant_vanishes_on_torsion φ hadd hseq r ms hms
