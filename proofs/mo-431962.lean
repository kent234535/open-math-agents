import OMAStatements.S_mo_431962

open OMA.S_mo_431962

private theorem σInv_add {R : Type} [CommRing R] (W : WittFrobData R) (x y : R) :
    W.σInv (x + y) = W.σInv x + W.σInv y := by
  have h : W.σ (W.σInv x + W.σInv y) = x + y := by
    rw [W.σ_add, W.σ_right, W.σ_right]
  rw [← h, W.σ_left]

private theorem σInv_mul {R : Type} [CommRing R] (W : WittFrobData R) (x y : R) :
    W.σInv (x * y) = W.σInv x * W.σInv y := by
  have h : W.σ (W.σInv x * W.σInv y) = x * y := by
    rw [W.σ_mul, W.σ_right, W.σ_right]
  rw [← h, W.σ_left]

private theorem σInv_p {R : Type} [CommRing R] (W : WittFrobData R) :
    W.σInv W.p = W.p := by
  have h := congrArg W.σInv W.σ_p
  rw [W.σ_left] at h
  exact h.symm

private theorem σ_sub {R : Type} [CommRing R] (W : WittFrobData R) (x y : R) :
    W.σ (x - y) = W.σ x - W.σ y := by
  rw [sub_eq_add_neg, W.σ_add, W.σ_neg, ← sub_eq_add_neg]

private theorem m11_dieudonne_and_autoduality (R : Type) [CommRing R]
    (W : WittFrobData R) (v a b : R × R) :
    frob11 W (versch11 W v) = (W.p * v.1, W.p * v.2) ∧
    versch11 W (frob11 W v) = (W.p * v.1, W.p * v.2) ∧
    sympPairing (frob11 W a) b + W.σ (sympPairing a (versch11 W b)) = 0 ∧
    sympPairing (frob11 W a) (frob11 W b) = -(W.p * W.σ (sympPairing a b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold frob11 versch11
    dsimp only
    rw [W.σ_right, W.σ_mul, W.σ_p, W.σ_right]
  · unfold frob11 versch11
    dsimp only
    rw [W.σ_left, σInv_mul, σInv_p, W.σ_left]
  · unfold sympPairing frob11 versch11
    dsimp only
    rw [σ_sub, W.σ_mul, W.σ_mul, W.σ_mul, W.σ_p, W.σ_right, W.σ_right]
    ring
  · unfold sympPairing frob11
    dsimp only
    rw [σ_sub, W.σ_mul, W.σ_mul]
    ring

private theorem quatEnd_commutes (R : Type) [CommRing R] (W : WittFrobData R)
    (a c : R) (ha : W.σ (W.σ a) = a) (hc : W.σ (W.σ c) = c) (v : R × R) :
    quatEnd W a c (frob11 W v) = frob11 W (quatEnd W a c v) ∧
    quatEnd W a c (versch11 W v) = versch11 W (quatEnd W a c v) := by
  have haInv : W.σInv a = W.σ a := by
    have h := congrArg W.σInv ha
    rw [W.σ_left] at h
    exact h.symm
  have hcInv : W.σInv c = W.σ c := by
    have h := congrArg W.σInv hc
    rw [W.σ_left] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · unfold quatEnd frob11
    dsimp only
    rw [W.σ_add, W.σ_add, W.σ_mul, W.σ_mul, W.σ_mul, W.σ_mul, W.σ_mul, W.σ_p, ha, hc]
    congr 1 <;> ring
  · unfold quatEnd versch11
    dsimp only
    rw [σInv_add, σInv_add, σInv_mul, σInv_mul, σInv_mul, σInv_mul, σInv_mul,
        σInv_p, W.σ_left, W.σ_left, haInv, hcInv]
    congr 1 <;> ring

private theorem m11_uniqueness_criterion (M : Type) (F V pmul : M → M) (e1 : M)
    (hFV : ∀ x, F (V x) = pmul x) (hVF : ∀ x, V (F x) = pmul x) (hEq : F e1 = V e1) :
    let e2 := F e1
    F e1 = e2 ∧ F e2 = pmul e1 ∧ V e1 = e2 ∧ V e2 = pmul e1 := by
  refine ⟨rfl, ?_, hEq.symm, hVF e1⟩
  rw [hEq, hFV e1]

private theorem intFrobPow_closed (p : Int) (m : Nat) (v : Int × Int) :
    intFrobPow p (2 * m) v = (p ^ m * v.1, p ^ m * v.2) ∧
    intFrobPow p (2 * m + 1) v = (p ^ (m + 1) * v.2, p ^ m * v.1) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · cases v
      unfold intFrobPow
      congr 1 <;> ring
    · rcases v with ⟨x, y⟩
      change (p * y, x) = (p ^ 1 * y, p ^ 0 * x)
      congr 1 <;> ring
  | succ m ih =>
    rcases ih with ⟨_, hodd⟩
    have heven : intFrobPow p (2 * (m + 1)) v = (p ^ (m + 1) * v.1, p ^ (m + 1) * v.2) := by
      have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hidx]
      change (p * (intFrobPow p (2 * m + 1) v).2, (intFrobPow p (2 * m + 1) v).1) = _
      rw [hodd]
      dsimp only
      rw [pow_succ]
      congr 1 ; ring
    refine ⟨heven, ?_⟩
    change (p * (intFrobPow p (2 * (m + 1)) v).2, (intFrobPow p (2 * (m + 1)) v).1) = _
    rw [heven]
    dsimp only
    rw [pow_succ]
    congr 1 ; ring

private theorem int_pow_pos (p : Int) (hp : 2 ≤ p) (k : Nat) : 0 < p ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    omega
  | succ k ih =>
    rw [pow_succ]
    exact Int.mul_pos ih (by omega)

private theorem not_pow_dvd_pred (p : Int) (hp : 2 ≤ p) (m : Nat) :
    ¬ (p ^ (m + 1) ∣ p ^ m) := by
  rintro ⟨k, hk⟩
  have hpos : 0 < p ^ m := int_pow_pos p hp m
  rw [pow_succ] at hk
  have hfac : p ^ m * (p * k - 1) = 0 := by
    have : p ^ m * (p * k - 1) = p ^ m * p * k - p ^ m := by ring
    omega
  rcases Int.mul_eq_zero.mp hfac with hz | hpk
  · omega
  · have hpk1 : p * k = 1 := by omega
    have hk_cases : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases hk_cases with hkle | hkge
    · have : p * k ≤ 0 := by
        have hnk : 0 ≤ -k := by omega
        have hnn : 0 ≤ p * (-k) := Int.mul_nonneg (by omega) hnk
        have : p * (-k) = -(p * k) := by ring
        omega
      omega
    · have hge2 : 2 ≤ p * k := by
        have : 0 ≤ (p - 2) * (k - 1) := Int.mul_nonneg (by omega) (by omega)
        have : p * k = (p - 2) * (k - 1) + p + 2 * k - 2 := by ring
        omega
      omega

private theorem nilpotency_index_2n (p : Int) (n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (∀ v : Int × Int, zeroModPair (p ^ n) (intFrobPow p (2 * n) v)) ∧
    ¬ zeroModPair (p ^ n) (intFrobPow p (2 * n - 1) (1, 0)) := by
  refine ⟨?_, ?_⟩
  · intro v
    rw [(intFrobPow_closed p n v).1]
    exact ⟨⟨v.1, rfl⟩, ⟨v.2, rfl⟩⟩
  · rintro ⟨_, hdvd2⟩
    have hm : n = (n - 1) + 1 := by omega
    have hidx : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    rw [hidx, (intFrobPow_closed p (n - 1) (1, 0)).2] at hdvd2
    dsimp only at hdvd2
    rw [Int.mul_one, hm] at hdvd2
    exact not_pow_dvd_pred p hp (n - 1) hdvd2

private theorem ep_and_ep2_part (p : Int) (hp : 2 ≤ p) :
    (∀ v : Int × Int, zeroModPair p (intFrobPow p 1 v) ↔ p ∣ v.1) ∧
    (∀ v : Int × Int, zeroModPair (p ^ 2) (intFrobPow p 4 v)) ∧
    ¬ zeroModPair (p ^ 2) (intFrobPow p 3 (1, 0)) ∧
    ¬ zeroModPair (p ^ 2) (p, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    unfold zeroModPair intFrobPow
    dsimp only
    constructor
    · intro h
      exact h.2
    · intro h1
      exact ⟨⟨v.2, rfl⟩, h1⟩
  · exact (nilpotency_index_2n p 2 hp (by omega)).1
  · exact (nilpotency_index_2n p 2 hp (by omega)).2
  · rintro ⟨⟨k, hk⟩, _⟩
    dsimp only at hk
    exact not_pow_dvd_pred p hp 1 ⟨k, by rw [pow_one]; exact hk⟩

theorem OMA.solution : type_of% @OMA.S_mo_431962.main :=
  ⟨m11_dieudonne_and_autoduality, quatEnd_commutes, m11_uniqueness_criterion,
    intFrobPow_closed, nilpotency_index_2n, ep_and_ep2_part⟩
