import OMAStatements.S_mo_127351

namespace OMA.P_mo_127351

open OMA.S_mo_127351

/-! ### 1. Basic Witt ring and Dieudonné module algebra -/

private theorem w_add_zero (W : WittRing) (a : W.R) : W.add a W.zero = a := by
  rw [W.add_comm, W.zero_add]

private theorem w_frob_zero (W : WittRing) : W.frob W.zero = W.zero := by
  have h : W.frob W.zero = W.add (W.frob W.zero) (W.frob W.zero) := by
    rw [← W.frob_add, W.zero_add]
  have h2 := congrArg (fun t => W.add t (W.neg (W.frob W.zero))) h
  rw [W.add_neg, W.add_assoc, W.add_neg, w_add_zero] at h2
  exact h2.symm

private theorem w_frob_ofNat (W : WittRing) (n : Nat) : W.frob (W.ofNat n) = W.ofNat n := by
  induction n with
  | zero => exact w_frob_zero W
  | succ n ih =>
    unfold WittRing.ofNat
    rw [W.frob_add, ih, W.frob_one]

private theorem w_frobInv_ofNat (W : WittRing) (n : Nat) : W.frobInv (W.ofNat n) = W.ofNat n := by
  have h := congrArg W.frobInv (w_frob_ofNat W n)
  rw [W.frob_inv_left] at h
  exact h.symm

private theorem w_frobInv_add (W : WittRing) (a b : W.R) :
    W.frobInv (W.add a b) = W.add (W.frobInv a) (W.frobInv b) := by
  have h : W.frob (W.add (W.frobInv a) (W.frobInv b)) = W.add a b := by
    rw [W.frob_add, W.frob_inv_right, W.frob_inv_right]
  have h2 := congrArg W.frobInv h
  rw [W.frob_inv_left] at h2
  exact h2.symm

private theorem w_frobInv_mul (W : WittRing) (a b : W.R) :
    W.frobInv (W.mul a b) = W.mul (W.frobInv a) (W.frobInv b) := by
  have h : W.frob (W.mul (W.frobInv a) (W.frobInv b)) = W.mul a b := by
    rw [W.frob_mul, W.frob_inv_right, W.frob_inv_right]
  have h2 := congrArg W.frobInv h
  rw [W.frob_inv_left] at h2
  exact h2.symm

private theorem w_pow_one (W : WittRing) (a : W.R) : W.pow a 1 = a := by
  unfold WittRing.pow
  exact W.one_mul a

private theorem d_add_zero {W : WittRing} {p : Nat} (D : DieudonneMod W p) (x : D.M) :
    D.add x D.zero = x := by
  rw [D.add_comm, D.zero_add]

private theorem d_neg_add {W : WittRing} {p : Nat} (D : DieudonneMod W p) (x : D.M) :
    D.add (D.neg x) x = D.zero := by
  rw [D.add_comm, D.add_neg]

private theorem d_eq_of_sub_zero {W : WittRing} {p : Nat} (D : DieudonneMod W p) {x y : D.M}
    (h : D.add x (D.neg y) = D.zero) : x = y := by
  calc
    x = D.add x D.zero := (d_add_zero D x).symm
    _ = D.add x (D.add (D.neg y) y) := by rw [d_neg_add]
    _ = D.add (D.add x (D.neg y)) y := (D.add_assoc x (D.neg y) y).symm
    _ = D.add D.zero y := by rw [h]
    _ = y := D.zero_add y

private theorem d_add_map_zero {W : WittRing} {p : Nat} (D1 D2 : DieudonneMod W p)
    (f : D1.M → D2.M) (hf : ∀ x y, f (D1.add x y) = D2.add (f x) (f y)) :
    f D1.zero = D2.zero := by
  have h : f D1.zero = D2.add (f D1.zero) (f D1.zero) := by
    rw [← hf, D1.zero_add]
  have h2 := congrArg (fun t => D2.add t (D2.neg (f D1.zero))) h
  rw [D2.add_neg, D2.add_assoc, D2.add_neg, d_add_zero] at h2
  exact h2.symm

private theorem d_add_map_neg {W : WittRing} {p : Nat} (D1 D2 : DieudonneMod W p)
    (f : D1.M → D2.M) (hf : ∀ x y, f (D1.add x y) = D2.add (f x) (f y)) (x : D1.M) :
    f (D1.neg x) = D2.neg (f x) := by
  have hsum : D2.add (f x) (f (D1.neg x)) = D2.zero := by
    rw [← hf, D1.add_neg, d_add_map_zero D1 D2 f hf]
  calc
    f (D1.neg x) = D2.add D2.zero (f (D1.neg x)) := (D2.zero_add _).symm
    _ = D2.add (D2.add (D2.neg (f x)) (f x)) (f (D1.neg x)) := by rw [d_neg_add]
    _ = D2.add (D2.neg (f x)) (D2.add (f x) (f (D1.neg x))) := D2.add_assoc _ _ _
    _ = D2.add (D2.neg (f x)) D2.zero := by rw [hsum]
    _ = D2.neg (f x) := d_add_zero D2 _

private theorem d_smul_zero {W : WittRing} {p : Nat} (D : DieudonneMod W p) (a : W.R) :
    D.smul a D.zero = D.zero :=
  d_add_map_zero D D (D.smul a) (D.smul_add a)

private theorem d_smul_neg {W : WittRing} {p : Nat} (D : DieudonneMod W p) (a : W.R) (x : D.M) :
    D.smul a (D.neg x) = D.neg (D.smul a x) :=
  d_add_map_neg D D (D.smul a) (D.smul_add a) x

private theorem d_neg_add_distrib {W : WittRing} {p : Nat} (D : DieudonneMod W p) (x y : D.M) :
    D.neg (D.add x y) = D.add (D.neg x) (D.neg y) := by
  have h : D.add (D.add x y) (D.add (D.neg x) (D.neg y)) = D.zero := by
    calc
      D.add (D.add x y) (D.add (D.neg x) (D.neg y))
        = D.add (D.add (D.add x y) (D.neg x)) (D.neg y) := (D.add_assoc _ _ _).symm
      _ = D.add (D.add (D.add y x) (D.neg x)) (D.neg y) := by rw [D.add_comm x y]
      _ = D.add (D.add y (D.add x (D.neg x))) (D.neg y) := by rw [D.add_assoc y x (D.neg x)]
      _ = D.add (D.add y D.zero) (D.neg y) := by rw [D.add_neg]
      _ = D.add y (D.neg y) := by rw [d_add_zero]
      _ = D.zero := D.add_neg y
  calc
    D.neg (D.add x y) = D.add (D.neg (D.add x y)) D.zero := (d_add_zero D _).symm
    _ = D.add (D.neg (D.add x y)) (D.add (D.add x y) (D.add (D.neg x) (D.neg y))) := by rw [h]
    _ = D.add (D.add (D.neg (D.add x y)) (D.add x y)) (D.add (D.neg x) (D.neg y)) := (D.add_assoc _ _ _).symm
    _ = D.add D.zero (D.add (D.neg x) (D.neg y)) := by rw [d_neg_add]
    _ = D.add (D.neg x) (D.neg y) := D.zero_add _

private theorem d_neg_neg {W : WittRing} {p : Nat} (D : DieudonneMod W p) (x : D.M) :
    D.neg (D.neg x) = x := by
  apply d_eq_of_sub_zero D
  rw [D.add_comm, D.add_neg]

private theorem d_sub_cancel_mid {W : WittRing} {p : Nat} (D : DieudonneMod W p) (y u s : D.M) :
    D.add (D.add y (D.neg u)) (D.neg (D.add s (D.neg u))) = D.add y (D.neg s) := by
  rw [d_neg_add_distrib, d_neg_neg]
  calc
    D.add (D.add y (D.neg u)) (D.add (D.neg s) u)
      = D.add (D.add (D.add y (D.neg u)) u) (D.neg s) := by
        rw [D.add_comm (D.neg s) u, ← D.add_assoc]
    _ = D.add (D.add y (D.add (D.neg u) u)) (D.neg s) := by rw [D.add_assoc y (D.neg u) u]
    _ = D.add (D.add y D.zero) (D.neg s) := by rw [d_neg_add]
    _ = D.add y (D.neg s) := by rw [d_add_zero]

private theorem d_p_smul_inj {W : WittRing} {p : Nat} (D : DieudonneMod W p)
    (htf : IsPTorsionFree D) {x y : D.M}
    (h : D.smul (W.ofNat p) x = D.smul (W.ofNat p) y) : x = y := by
  apply d_eq_of_sub_zero D
  apply htf
  rw [D.smul_add, d_smul_neg, h, D.add_neg]

private theorem iterEnd_comm {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterEnd f n (f x) = f (iterEnd f n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold iterEnd
    rw [ih]

private theorem iterEnd_F_smul_p {W : WittRing} {p : Nat} (D : DieudonneMod W p) (n : Nat) (x : D.M) :
    iterEnd D.F n (D.smul (W.ofNat p) x) = D.smul (W.ofNat p) (iterEnd D.F n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold iterEnd
    rw [ih, D.F_smul, w_frob_ofNat]

private theorem iterEnd_V_smul_p {W : WittRing} {p : Nat} (D : DieudonneMod W p) (n : Nat) (x : D.M) :
    iterEnd D.V n (D.smul (W.ofNat p) x) = D.smul (W.ofNat p) (iterEnd D.V n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold iterEnd
    rw [ih, D.V_smul, w_frobInv_ofNat]

/-! ### 2. Part 1: Injectivity, `F^n V^n = p^n`, and exactness of mod-`p` filtrations -/

private theorem dieudonne_exactness (W : WittRing) (p : Nat) (D : DieudonneMod W p)
    (htf : IsPTorsionFree D) :
    (∀ x y : D.M, D.F x = D.F y → x = y) ∧
    (∀ x y : D.M, D.V x = D.V y → x = y) ∧
    (∀ (n : Nat) (x : D.M),
      iterEnd D.F n (iterEnd D.V n x) = D.smul (W.pow (W.ofNat p) n) x ∧
      iterEnd D.V n (iterEnd D.F n x) = D.smul (W.pow (W.ofNat p) n) x) ∧
    (∀ x : D.M,
      (DivByPow D 1 (D.F x) ↔ ∃ y : D.M, x = D.V y) ∧
      (DivByPow D 1 (D.V x) ↔ ∃ y : D.M, x = D.F y)) := by
  have hFinj : ∀ x y : D.M, D.F x = D.F y → x = y := by
    intro x y h
    apply d_p_smul_inj D htf
    rw [← D.VF, ← D.VF, h]
  have hVinj : ∀ x y : D.M, D.V x = D.V y → x = y := by
    intro x y h
    apply d_p_smul_inj D htf
    rw [← D.FV, ← D.FV, h]
  refine ⟨hFinj, hVinj, ?_, ?_⟩
  · intro n
    induction n with
    | zero =>
      intro x
      unfold iterEnd WittRing.pow
      exact ⟨(D.one_smul x).symm, (D.one_smul x).symm⟩
    | succ n ih =>
      intro x
      rcases ih x with ⟨hFV, hVF⟩
      constructor
      · change D.F (iterEnd D.F n (D.V (iterEnd D.V n x))) = D.smul (W.pow (W.ofNat p) (n + 1)) x
        rw [← iterEnd_comm D.F n, D.FV, iterEnd_F_smul_p, hFV, ← D.mul_smul, W.mul_comm]
        rfl
      · change D.V (iterEnd D.V n (D.F (iterEnd D.F n x))) = D.smul (W.pow (W.ofNat p) (n + 1)) x
        rw [← iterEnd_comm D.V n, D.VF, iterEnd_V_smul_p, hVF, ← D.mul_smul, W.mul_comm]
        rfl
  · intro x
    constructor
    · constructor
      · rintro ⟨z, hz⟩
        rw [w_pow_one] at hz
        refine ⟨z, ?_⟩
        apply hFinj
        rw [hz, D.FV]
      · rintro ⟨y, rfl⟩
        exact ⟨y, by rw [w_pow_one, D.FV]⟩
    · constructor
      · rintro ⟨z, hz⟩
        rw [w_pow_one] at hz
        refine ⟨z, ?_⟩
        apply hVinj
        rw [hz, D.VF]
      · rintro ⟨y, rfl⟩
        exact ⟨y, by rw [w_pow_one, D.VF]⟩

/-! ### 3. Part 2: Automatic `V`-compatibility and `p`-adic comparison lifting -/

private theorem comparison_lifting (W : WittRing) (p : Nat)
    (D1 D2 : DieudonneMod W p) (Φ : WLinearMap D1 D2)
    (htf2 : IsPTorsionFree D2) :
    ((∀ x : D1.M, Φ.toFun (D1.F x) = D2.F (Φ.toFun x)) ↔
      (∀ x : D1.M, Φ.toFun (D1.V x) = D2.V (Φ.toFun x))) ∧
    (IsPAdicSeparated D1 →
      (∀ x : D1.M, DivByPow D2 1 (Φ.toFun x) → DivByPow D1 1 x) →
      (∀ (n : Nat) (x : D1.M), DivByPow D2 n (Φ.toFun x) → DivByPow D1 n x) ∧
      (∀ x y : D1.M, Φ.toFun x = Φ.toFun y → x = y)) ∧
    (IsPAdicComplete D1 → IsPAdicSeparated D2 →
      (∀ y : D2.M, ∃ x : D1.M, DivByPow D2 1 (D2.add y (D2.neg (Φ.toFun x)))) →
      ∀ y : D2.M, ∃ x : D1.M, Φ.toFun x = y) := by
  have hFinj2 := (dieudonne_exactness W p D2 htf2).1
  have hVinj2 := (dieudonne_exactness W p D2 htf2).2.1
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hF x
      apply hFinj2
      rw [← hF, D1.FV, Φ.map_smul, D2.FV]
    · intro hV x
      apply hVinj2
      rw [← hV, D1.VF, Φ.map_smul, D2.VF]
  · intro hsep1 hinj1
    have hrefl : ∀ (n : Nat) (x : D1.M), DivByPow D2 n (Φ.toFun x) → DivByPow D1 n x := by
      intro n
      induction n with
      | zero =>
        intro x _
        exact ⟨x, (D1.one_smul x).symm⟩
      | succ n ih =>
        intro x ⟨z, hz⟩
        have h1 : DivByPow D2 1 (Φ.toFun x) := by
          refine ⟨D2.smul (W.pow (W.ofNat p) n) z, ?_⟩
          rw [w_pow_one, ← D2.mul_smul, W.mul_comm]
          exact hz
        rcases hinj1 x h1 with ⟨x1, hx1⟩
        rw [w_pow_one] at hx1
        have hΦx1 : DivByPow D2 n (Φ.toFun x1) := by
          refine ⟨z, ?_⟩
          apply d_p_smul_inj D2 htf2
          rw [← Φ.map_smul, ← hx1, hz]
          change D2.smul (W.mul (W.pow (W.ofNat p) n) (W.ofNat p)) z =
            D2.smul (W.ofNat p) (D2.smul (W.pow (W.ofNat p) n) z)
          rw [W.mul_comm, D2.mul_smul]
        rcases ih x1 hΦx1 with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [hx1, hw, ← D1.mul_smul, W.mul_comm]
        rfl
    refine ⟨hrefl, ?_⟩
    intro x y hxy
    apply d_eq_of_sub_zero D1
    apply hsep1
    intro n
    apply hrefl n
    have h0 : Φ.toFun (D1.add x (D1.neg y)) = D2.zero := by
      rw [Φ.map_add, d_add_map_neg D1 D2 Φ.toFun Φ.map_add, hxy, D2.add_neg]
    exact ⟨D2.zero, by rw [h0, d_smul_zero]⟩
  · intro hcomp1 hsep2 hsurj y
    let stepX : D2.M → D1.M := fun u => Classical.choose (hsurj u)
    have hstepX : ∀ u : D2.M, DivByPow D2 1 (D2.add u (D2.neg (Φ.toFun (stepX u)))) :=
      fun u => Classical.choose_spec (hsurj u)
    let stepR : D2.M → D2.M := fun u => Classical.choose (hstepX u)
    have hstepR : ∀ u : D2.M,
        D2.add u (D2.neg (Φ.toFun (stepX u))) = D2.smul (W.ofNat p) (stepR u) := by
      intro u
      exact Eq.trans (Classical.choose_spec (hstepX u))
        (congrArg (fun a => D2.smul a (stepR u)) (w_pow_one W (W.ofNat p)))
    let rem : Nat → D2.M := Nat.rec y (fun _ prev => stepR prev)
    let c : Nat → D1.M := fun k => stepX (rem k)
    have hrem : ∀ n : Nat,
        D2.add y (D2.neg (Φ.toFun (pPartialSum D1 c n))) =
          D2.smul (W.pow (W.ofNat p) n) (rem n) := by
      intro n
      induction n with
      | zero =>
        unfold pPartialSum WittRing.pow
        rw [d_add_map_zero D1 D2 Φ.toFun Φ.map_add]
        have hneg0 : D2.neg D2.zero = D2.zero := by
          have h0 : D2.add D2.zero (D2.neg D2.zero) = D2.zero := D2.add_neg D2.zero
          rwa [D2.zero_add] at h0
        rw [hneg0, d_add_zero, D2.one_smul]
        rfl
      | succ n ih =>
        unfold pPartialSum
        rw [Φ.map_add, Φ.map_smul, d_neg_add_distrib, ← D2.add_assoc, ih]
        have hrn : D2.add (rem n) (D2.neg (Φ.toFun (c n))) = D2.smul (W.ofNat p) (rem (n + 1)) :=
          hstepR (rem n)
        calc
          D2.add (D2.smul (W.pow (W.ofNat p) n) (rem n))
              (D2.neg (D2.smul (W.pow (W.ofNat p) n) (Φ.toFun (c n))))
            = D2.add (D2.smul (W.pow (W.ofNat p) n) (rem n))
                (D2.smul (W.pow (W.ofNat p) n) (D2.neg (Φ.toFun (c n)))) := by rw [d_smul_neg]
          _ = D2.smul (W.pow (W.ofNat p) n) (D2.add (rem n) (D2.neg (Φ.toFun (c n)))) :=
                (D2.smul_add _ _ _).symm
          _ = D2.smul (W.pow (W.ofNat p) n) (D2.smul (W.ofNat p) (rem (n + 1))) := by rw [hrn]
          _ = D2.smul (W.pow (W.ofNat p) (n + 1)) (rem (n + 1)) := by
                rw [← D2.mul_smul]; rfl
    rcases hcomp1 c with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    symm
    apply d_eq_of_sub_zero D2
    apply hsep2
    intro n
    rcases hs n with ⟨zn, hzn⟩
    have hΦdiff : D2.add (Φ.toFun s) (D2.neg (Φ.toFun (pPartialSum D1 c n))) =
        D2.smul (W.pow (W.ofNat p) n) (Φ.toFun zn) := by
      rw [← d_add_map_neg D1 D2 Φ.toFun Φ.map_add, ← Φ.map_add, hzn, Φ.map_smul]
    refine ⟨D2.add (rem n) (D2.neg (Φ.toFun zn)), ?_⟩
    rw [← d_sub_cancel_mid D2 y (Φ.toFun (pPartialSum D1 c n)) (Φ.toFun s),
      hrem n, hΦdiff, D2.smul_add, d_smul_neg]

/-! ### 4. Part 3: Cartier duality on Dieudonné modules -/

private theorem cartier_duality (W : WittRing) (p : Nat) (D : DieudonneMod W p)
    (φ : WDualElem D) :
    (∀ x y : D.M, dualF D φ (D.add x y) = W.add (dualF D φ x) (dualF D φ y)) ∧
    (∀ (a : W.R) (x : D.M), dualF D φ (D.smul a x) = W.mul a (dualF D φ x)) ∧
    (∀ x y : D.M, dualV D φ (D.add x y) = W.add (dualV D φ x) (dualV D φ y)) ∧
    (∀ (a : W.R) (x : D.M), dualV D φ (D.smul a x) = W.mul a (dualV D φ x)) ∧
    (∀ x : D.M,
      W.frob (W.frobInv (φ.toFun (D.F (D.V x)))) = W.mul (W.ofNat p) (φ.toFun x) ∧
      W.frobInv (W.frob (φ.toFun (D.V (D.F x)))) = W.mul (W.ofNat p) (φ.toFun x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold dualF
    rw [D.V_add, φ.map_add, W.frob_add]
  · intro a x
    unfold dualF
    rw [D.V_smul, φ.map_smul, W.frob_mul, W.frob_inv_right]
  · intro x y
    unfold dualV
    rw [D.F_add, φ.map_add, w_frobInv_add]
  · intro a x
    unfold dualV
    rw [D.F_smul, φ.map_smul, w_frobInv_mul, W.frob_inv_left]
  · intro x
    constructor
    · rw [W.frob_inv_right, D.FV, φ.map_smul]
    · rw [W.frob_inv_left, D.VF, φ.map_smul]

/-! ### 5. Part 4: Ordinary vs. supersingular rank-2 Dieudonné modules -/

private theorem rank2_ord_ss (p : Int) (_hp : 2 ≤ p) (v : Int × Int) :
    ordF p (ordV p v) = (p * v.1, p * v.2) ∧
    ordV p (ordF p v) = (p * v.1, p * v.2) ∧
    (((p ∣ (ordF p v).1 ∧ p ∣ (ordF p v).2) ∧
      ∃ w : Int × Int, p ∣ (v.1 - (ordF p w).1) ∧ p ∣ (v.2 - (ordF p w).2)) ↔
      (p ∣ v.1 ∧ p ∣ v.2)) ∧
    ssF p (ssV p v) = (p * v.1, p * v.2) ∧
    ssF p (ssF p v) = (p * v.1, p * v.2) ∧
    ((p ∣ (ssF p v).1 ∧ p ∣ (ssF p v).2) ↔
      ∃ w : Int × Int, p ∣ (v.1 - (ssF p w).1) ∧ p ∣ (v.2 - (ssF p w).2)) := by
  rcases v with ⟨x, y⟩
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
  · constructor
    · rintro ⟨⟨hx, _⟩, ⟨⟨a, b⟩, _, hy⟩⟩
      refine ⟨hx, ?_⟩
      rcases hy with ⟨k, hk⟩
      refine ⟨b + k, ?_⟩
      unfold ordF at hk
      dsimp only at hk
      have : y = p * b + p * k := by omega
      rw [this, Int.mul_add]
    · rintro ⟨hx, hy⟩
      refine ⟨⟨hx, Int.dvd_mul_right p y⟩, ⟨(0, 0), ?_, ?_⟩⟩
      · unfold ordF; simpa using hx
      · unfold ordF; simpa using hy
  · constructor
    · rintro ⟨_, hx⟩
      unfold ssF at hx
      dsimp only at hx
      refine ⟨(y, 0), ?_, ?_⟩
      · unfold ssF; simpa using hx
      · unfold ssF; simp
    · rintro ⟨⟨a, b⟩, hx, _⟩
      unfold ssF at hx ⊢
      dsimp only at hx ⊢
      refine ⟨Int.dvd_mul_right p y, ?_⟩
      rcases hx with ⟨k, hk⟩
      refine ⟨b + k, ?_⟩
      have : x = p * b + p * k := by omega
      rw [this, Int.mul_add]

end OMA.P_mo_127351

theorem OMA.solution : type_of% @OMA.S_mo_127351.main :=
  ⟨OMA.P_mo_127351.dieudonne_exactness,
   OMA.P_mo_127351.comparison_lifting,
   OMA.P_mo_127351.cartier_duality,
   OMA.P_mo_127351.rank2_ord_ss⟩
