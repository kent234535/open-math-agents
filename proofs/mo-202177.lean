import OMAStatements.S_mo_202177

namespace OMA.P_mo_202177

open OMA.S_mo_202177

/-! ### 1. Basic `CommRingData` and `finSumR` algebra -/

private theorem r_add_zero (C : CommRingData) (a : C.R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private theorem r_add_right_neg (C : CommRingData) (a : C.R) : C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

private theorem r_mul_one (C : CommRingData) (a : C.R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

private theorem r_right_distrib (C : CommRingData) (a b c : C.R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

private theorem r_mul_zero (C : CommRingData) (a : C.R) : C.mul a C.zero = C.zero := by
  have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero := by
    rw [← C.left_distrib, C.zero_add]
  calc
    C.mul a C.zero
        = C.add (C.neg (C.mul a C.zero)) (C.add (C.mul a C.zero) (C.mul a C.zero)) := by
          rw [← C.add_assoc, C.add_left_neg, C.zero_add]
    _ = C.add (C.neg (C.mul a C.zero)) (C.mul a C.zero) := by rw [h1]
    _ = C.zero := C.add_left_neg _

private theorem r_zero_mul (C : CommRingData) (a : C.R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, r_mul_zero]

private theorem r_mul_neg (C : CommRingData) (a b : C.R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have h1 : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by
    rw [← C.left_distrib, r_add_right_neg, r_mul_zero]
  calc
    C.mul a (C.neg b)
        = C.add C.zero (C.mul a (C.neg b)) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.mul a b)) (C.mul a b)) (C.mul a (C.neg b)) := by
          rw [C.add_left_neg]
    _ = C.add (C.neg (C.mul a b)) (C.add (C.mul a b) (C.mul a (C.neg b))) := C.add_assoc _ _ _
    _ = C.add (C.neg (C.mul a b)) C.zero := by rw [h1]
    _ = C.neg (C.mul a b) := r_add_zero C _

private theorem r_neg_mul (C : CommRingData) (a b : C.R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, r_mul_neg, C.mul_comm]

private theorem r_mul_sub (C : CommRingData) (a b c : C.R) :
    C.mul a (rSub C b c) = rSub C (C.mul a b) (C.mul a c) := by
  dsimp [rSub]
  rw [C.left_distrib, r_mul_neg]

private theorem r_sub_eq_add_neg (C : CommRingData) (a b : C.R) :
    rSub C a b = C.add a (C.neg b) := rfl

private theorem finSumR_congr (C : CommRingData) {k : Nat} {f g : Fin k → C.R}
    (h : ∀ i, f i = g i) : finSumR C f = finSumR C g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumR]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem finSumR_divides (C : CommRingData) (f : C.R) {k : Nat} (u : Fin k → C.R)
    (h : ∀ i, Divides C f (u i)) : Divides C f (finSumR C u) := by
  induction k with
  | zero =>
    exact ⟨C.zero, (r_mul_zero C f).symm⟩
  | succ k ih =>
    rcases ih (fun i => u i.castSucc) (fun i => h i.castSucc) with ⟨q1, hq1⟩
    rcases h (Fin.last k) with ⟨q2, hq2⟩
    refine ⟨C.add q1 q2, ?_⟩
    dsimp [finSumR]
    rw [hq1, hq2, C.left_distrib]

private theorem finSumR_split_zero (C : CommRingData) {r : Nat} (hr : 0 < r) (u : Fin r → C.R) :
    ∃ tail : C.R,
      finSumR C u = C.add (u ⟨0, hr⟩) tail ∧
      (∀ f : C.R, (∀ i : Fin r, i.val ≠ 0 → Divides C f (u i)) → Divides C f tail) := by
  induction r with
  | zero => exact absurd hr (Nat.lt_irrefl 0)
  | succ r ih =>
    cases r with
    | zero =>
      refine ⟨C.zero, ?_, fun f _ => ⟨C.zero, (r_mul_zero C f).symm⟩⟩
      dsimp [finSumR]
      rw [C.zero_add, r_add_zero]
    | succ r' =>
      have hr' : 0 < r' + 1 := Nat.zero_lt_succ r'
      rcases ih hr' (fun i => u i.castSucc) with ⟨tail0, hsum0, hdiv0⟩
      refine ⟨C.add tail0 (u (Fin.last (r' + 1))), ?_, ?_⟩
      · change C.add (finSumR C (fun i => u i.castSucc)) (u (Fin.last (r' + 1))) = _
        rw [hsum0, C.add_assoc]
        rfl
      · intro f hf
        rcases hdiv0 f (fun i hi => hf i.castSucc hi) with ⟨q1, hq1⟩
        rcases hf (Fin.last (r' + 1)) (Nat.succ_ne_zero r') with ⟨q2, hq2⟩
        refine ⟨C.add q1 q2, ?_⟩
        rw [hq1, hq2, C.left_distrib]

/-! ### 2. Part 1: Local torsion dual vanishing & exactness of dualized elementary modification -/

private theorem part1_local (C : CommRingData) (f : C.R) (hf : IsRegular C f) :
    (∀ (φ : C.R → C.R),
      (∀ a x, φ (C.mul a x) = C.mul a (φ x)) →
      (∀ x, φ (C.mul f x) = C.zero) →
      ∀ x, φ x = C.zero) ∧
    (∀ (r : Nat) (hr : 0 < r),
      (∀ φ1 φ2 : Fin r → C.R, elemModDual C f φ1 = elemModDual C f φ2 → φ1 = φ2) ∧
      (∀ u : C.R, ∃ ψ : Fin r → C.R, ψ ⟨0, hr⟩ = u) ∧
      (∀ ψ : Fin r → C.R,
        (∃ φ : Fin r → C.R, elemModDual C f φ = ψ) ↔ Divides C f (ψ ⟨0, hr⟩)) ∧
      (∀ (φ w : Fin r → C.R),
        finSumR C (fun k => C.mul (φ k) (elemModIncl C f w k)) =
        finSumR C (fun k => C.mul (elemModDual C f φ k) (w k)))) := by
  refine ⟨?_, ?_⟩
  · intro φ hlin hvan x
    have h1 : C.mul f (φ x) = C.mul f C.zero := by
      rw [← hlin f x, hvan x, r_mul_zero]
    exact hf (φ x) C.zero h1
  · intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro φ1 φ2 heq
      funext k
      have hk := congrFun heq k
      dsimp [elemModDual] at hk
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0, if_pos hk0] at hk
        exact hf (φ1 k) (φ2 k) hk
      · rw [if_neg hk0, if_neg hk0] at hk
        exact hk
    · intro u
      exact ⟨fun _ => u, rfl⟩
    · intro ψ
      constructor
      · rintro ⟨φ, rfl⟩
        exact ⟨φ ⟨0, hr⟩, rfl⟩
      · rintro ⟨q, hq⟩
        refine ⟨fun k => if k.val = 0 then q else ψ k, ?_⟩
        funext k
        dsimp [elemModDual]
        by_cases hk0 : k.val = 0
        · rw [if_pos hk0, if_pos hk0]
          have hkeq : k = ⟨0, hr⟩ := Fin.ext hk0
          rw [hkeq]
          exact hq.symm
        · rw [if_neg hk0, if_neg hk0]
    · intro φ w
      apply finSumR_congr
      intro k
      dsimp [elemModIncl, elemModDual]
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0, if_pos hk0]
        rw [← C.mul_assoc, C.mul_comm (φ k) f]
      · rw [if_neg hk0, if_neg hk0]

/-! ### 3. Part 2: Canonical `Ext^1` cocycle law on overlaps -/

private theorem part2_overlap (C : CommRingData) (fα fβ h hinv a ainv : C.R)
    (hfβ : IsRegular C fβ) (hh : C.mul h hinv = C.one) (ha : C.mul a ainv = C.one)
    (hdiv : fα = C.mul h fβ) :
    (∀ wα wβ : C.R, C.mul fα wα = C.mul a (C.mul fβ wβ) → wα = C.mul (C.mul hinv a) wβ) ∧
    (∀ ψα ψβ : C.R,
      (∀ wβ : C.R, C.mul ψα (C.mul (C.mul hinv a) wβ) = C.mul ψβ wβ) →
      ψα = C.mul (C.mul h ainv) ψβ) ∧
    (∀ x : C.R, Divides C fα x ↔ Divides C fβ x) ∧
    (∀ x y : C.R, ModEq C fβ x y →
      ModEq C fα (C.mul (C.mul h ainv) x) (C.mul (C.mul h ainv) y)) := by
  have hh_l : C.mul hinv h = C.one := by rw [C.mul_comm, hh]
  have ha_l : C.mul ainv a = C.one := by rw [C.mul_comm, ha]
  have hdiv_iff : ∀ x : C.R, Divides C fα x ↔ Divides C fβ x := by
    intro x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨C.mul h q, ?_⟩
      rw [hdiv, C.mul_assoc h fβ q, C.mul_comm fβ q, ← C.mul_assoc h q fβ, C.mul_comm]
    · rintro ⟨q, rfl⟩
      refine ⟨C.mul hinv q, ?_⟩
      rw [hdiv, C.mul_assoc, C.mul_comm fβ (C.mul hinv q), ← C.mul_assoc, ← C.mul_assoc,
          hh, C.one_mul, C.mul_comm]
  refine ⟨?_, ?_, hdiv_iff, ?_⟩
  · intro wα wβ heq
    have hmul : C.mul fβ (C.mul h wα) = C.mul fβ (C.mul a wβ) := by
      calc
        C.mul fβ (C.mul h wα) = C.mul (C.mul h fβ) wα := by
            rw [← C.mul_assoc, C.mul_comm fβ h]
        _ = C.mul fα wα := by rw [← hdiv]
        _ = C.mul a (C.mul fβ wβ) := heq
        _ = C.mul fβ (C.mul a wβ) := by
            rw [← C.mul_assoc, C.mul_comm a fβ, C.mul_assoc]
    have hcancel : C.mul h wα = C.mul a wβ := hfβ _ _ hmul
    calc
      wα = C.mul C.one wα := (C.one_mul wα).symm
      _ = C.mul (C.mul hinv h) wα := by rw [hh_l]
      _ = C.mul hinv (C.mul h wα) := C.mul_assoc _ _ _
      _ = C.mul hinv (C.mul a wβ) := by rw [hcancel]
      _ = C.mul (C.mul hinv a) wβ := (C.mul_assoc _ _ _).symm
  · intro ψα ψβ hpair
    have h1 := hpair (C.mul h ainv)
    have hunit : C.mul (C.mul hinv a) (C.mul h ainv) = C.one := by
      calc
        C.mul (C.mul hinv a) (C.mul h ainv)
            = C.mul (C.mul hinv h) (C.mul a ainv) := by
              rw [C.mul_assoc, ← C.mul_assoc a h ainv, C.mul_comm a h, C.mul_assoc h a ainv,
                  ← C.mul_assoc]
        _ = C.mul C.one C.one := by rw [hh_l, ha]
        _ = C.one := C.one_mul C.one
    rw [hunit, r_mul_one] at h1
    rw [h1, C.mul_comm]
  · intro x y ⟨q, hq⟩
    apply (hdiv_iff _).mpr
    refine ⟨C.mul (C.mul h ainv) q, ?_⟩
    rw [← r_mul_sub, hq, ← C.mul_assoc, C.mul_comm (C.mul h ainv) fβ, C.mul_assoc]

/-! ### 4. Part 3: Rank-`r` elementary modification regularity & cokernel cocycle -/

private theorem part3_rank_r (C : CommRingData) (fα fβ h hinv a ainv q0 : C.R)
    (r : Nat) (hr : 0 < r) (g : Fin r → Fin r → C.R) (topRowQ : Fin r → C.R)
    (hh : C.mul h hinv = C.one) (ha : C.mul a ainv = C.one)
    (hdiv : fα = C.mul h fβ)
    (hg00 : g ⟨0, hr⟩ ⟨0, hr⟩ = C.add a (C.mul fα q0))
    (hg0j : ∀ j : Fin r, j.val ≠ 0 → g ⟨0, hr⟩ j = C.mul fα (topRowQ j)) :
    let gF := kernelTransMatrix C fβ hinv a q0 g topRowQ
    (∀ (i j : Fin r),
      C.mul (if i.val = 0 then fα else C.one) (gF i j) =
      C.mul (g i j) (if j.val = 0 then fβ else C.one)) ∧
    (∀ (ψα ψβ : Fin r → C.R),
      matTransposeMulVec C gF ψα = ψβ →
      ModEq C fβ (ψα ⟨0, hr⟩) (C.mul (C.mul h ainv) (ψβ ⟨0, hr⟩)) ∧
      ModEq C fα (ψα ⟨0, hr⟩) (C.mul (C.mul h ainv) (ψβ ⟨0, hr⟩))) := by
  intro gF
  have hdiv_iff : ∀ x : C.R, Divides C fβ x → Divides C fα x := by
    intro x ⟨q, hq⟩
    refine ⟨C.mul hinv q, ?_⟩
    rw [hq, hdiv, C.mul_assoc, C.mul_comm fβ (C.mul hinv q), ← C.mul_assoc, ← C.mul_assoc,
        hh, C.one_mul, C.mul_comm]
  refine ⟨?_, ?_⟩
  · intro i j
    dsimp [gF, kernelTransMatrix]
    by_cases hi : i.val = 0
    · have hieq : i = ⟨0, hr⟩ := Fin.ext hi
      rw [if_pos hi, if_pos hi, hieq]
      by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, hr⟩ := Fin.ext hj
        rw [if_pos hj, if_pos hj, hjeq, hg00, C.left_distrib, r_right_distrib]
        have hterm1 : C.mul fα (C.mul hinv a) = C.mul a fβ := by
          rw [hdiv, ← C.mul_assoc, C.mul_assoc h fβ hinv, C.mul_comm fβ hinv,
              ← C.mul_assoc h hinv fβ, hh, C.one_mul, C.mul_comm]
        have hterm2 : C.mul fα (C.mul fβ q0) = C.mul (C.mul fα q0) fβ := by
          rw [C.mul_assoc, C.mul_comm q0 fβ]
        rw [hterm1, hterm2]
      · rw [if_neg hj, if_neg hj, r_mul_one, hg0j j hj]
    · rw [if_neg hi, if_neg hi, C.one_mul]
      by_cases hj : j.val = 0
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj, r_mul_one]
  · intro ψα ψβ htr
    have h0 : matTransposeMulVec C gF ψα ⟨0, hr⟩ = ψβ ⟨0, hr⟩ := congrFun htr ⟨0, hr⟩
    dsimp [matTransposeMulVec] at h0
    rcases finSumR_split_zero C hr (fun i => C.mul (gF i ⟨0, hr⟩) (ψα i)) with
      ⟨tail, hsum, htail_div⟩
    rw [hsum] at h0
    have htail : Divides C fβ tail := by
      apply htail_div fβ
      intro i hi
      dsimp [gF, kernelTransMatrix]
      rw [if_neg hi]
      refine ⟨C.mul (g i ⟨0, hr⟩) (ψα i), ?_⟩
      rw [← C.mul_assoc, C.mul_comm fβ (g i ⟨0, hr⟩), C.mul_assoc]
    rcases htail with ⟨qt, hqt⟩
    have hgF00 : gF ⟨0, hr⟩ ⟨0, hr⟩ = C.add (C.mul hinv a) (C.mul fβ q0) := rfl
    rw [hgF00, r_right_distrib, hqt] at h0
    have hmod_β : ModEq C fβ (ψα ⟨0, hr⟩) (C.mul (C.mul h ainv) (ψβ ⟨0, hr⟩)) := by
      let c := C.mul h ainv
      have hunit : C.mul c (C.mul hinv a) = C.one := by
        dsimp [c]
        calc
          C.mul (C.mul h ainv) (C.mul hinv a)
              = C.mul (C.mul h hinv) (C.mul a ainv) := by
                rw [C.mul_assoc, ← C.mul_assoc ainv hinv a, C.mul_comm ainv hinv,
                    C.mul_assoc hinv ainv a, C.mul_comm ainv a, ← C.mul_assoc]
          _ = C.mul C.one C.one := by rw [hh, ha]
          _ = C.one := C.one_mul C.one
      refine ⟨C.neg (C.mul c (C.add (C.mul q0 (ψα ⟨0, hr⟩)) qt)), ?_⟩
      dsimp [rSub]
      rw [← h0, C.left_distrib, C.left_distrib]
      have ht1 : C.mul c (C.mul (C.mul hinv a) (ψα ⟨0, hr⟩)) = ψα ⟨0, hr⟩ := by
        rw [← C.mul_assoc, hunit, C.one_mul]
      rw [ht1]
      have hrest :
          C.add (C.mul c (C.mul (C.mul fβ q0) (ψα ⟨0, hr⟩))) (C.mul c (C.mul fβ qt)) =
          C.mul fβ (C.mul c (C.add (C.mul q0 (ψα ⟨0, hr⟩)) qt)) := by
        rw [C.left_distrib, C.left_distrib]
        have ha1 : C.mul c (C.mul (C.mul fβ q0) (ψα ⟨0, hr⟩)) =
            C.mul fβ (C.mul c (C.mul q0 (ψα ⟨0, hr⟩))) := by
          rw [C.mul_assoc fβ q0 (ψα ⟨0, hr⟩), ← C.mul_assoc c fβ, C.mul_comm c fβ, C.mul_assoc]
        have ha2 : C.mul c (C.mul fβ qt) = C.mul fβ (C.mul c qt) := by
          rw [← C.mul_assoc c fβ qt, C.mul_comm c fβ, C.mul_assoc]
        rw [ha1, ha2]
      rw [C.add_assoc, hrest]
      have hneg_add : ∀ u v : C.R, C.add u (C.neg (C.add u v)) = C.neg v := by
        intro u v
        have hsum_zero : C.add (C.add u v) (C.add (C.neg u) (C.neg v)) = C.zero := by
          rw [C.add_assoc, ← C.add_assoc v (C.neg u), C.add_comm v (C.neg u),
              C.add_assoc (C.neg u) v (C.neg v), r_add_right_neg, r_add_zero, r_add_right_neg]
        have hneg_eq : C.neg (C.add u v) = C.add (C.neg u) (C.neg v) := by
          calc
            C.neg (C.add u v) = C.add (C.neg (C.add u v)) C.zero := (r_add_zero C _).symm
            _ = C.add (C.neg (C.add u v)) (C.add (C.add u v) (C.add (C.neg u) (C.neg v))) := by
                  rw [hsum_zero]
            _ = C.add (C.add (C.neg (C.add u v)) (C.add u v)) (C.add (C.neg u) (C.neg v)) :=
                  (C.add_assoc _ _ _).symm
            _ = C.add C.zero (C.add (C.neg u) (C.neg v)) := by rw [C.add_left_neg]
            _ = C.add (C.neg u) (C.neg v) := C.zero_add _
        rw [hneg_eq, ← C.add_assoc, r_add_right_neg, C.zero_add]
      rw [hneg_add, r_mul_neg]
    exact ⟨hmod_β, hdiv_iff _ hmod_β⟩

/-! ### 5. Part 4: Concrete `ℙ^2` degree-`d` curve `rZPow` cocycle arithmetic -/

private theorem rNPow_add (C : CommRingData) (t : C.R) (m n : Nat) :
    rNPow C t (m + n) = C.mul (rNPow C t m) (rNPow C t n) := by
  induction n with
  | zero =>
    dsimp [rNPow]
    exact (r_mul_one C _).symm
  | succ k ih =>
    change C.mul (rNPow C t (m + k)) t = C.mul (rNPow C t m) (C.mul (rNPow C t k) t)
    rw [ih, C.mul_assoc]

private theorem rNPow_mul_inv_le (C : CommRingData) {t tinv : C.R} (ht : C.mul t tinv = C.one)
    {m n : Nat} (hle : n ≤ m) :
    C.mul (rNPow C t m) (rNPow C tinv n) = rNPow C t (m - n) := by
  have hcancel : ∀ k : Nat, C.mul (rNPow C t k) (rNPow C tinv k) = C.one := by
    intro k
    induction k with
    | zero => exact C.one_mul C.one
    | succ k ih =>
      dsimp [rNPow]
      calc
        C.mul (C.mul (rNPow C t k) t) (C.mul (rNPow C tinv k) tinv)
            = C.mul (C.mul (rNPow C t k) (rNPow C tinv k)) (C.mul t tinv) := by
              rw [C.mul_assoc, ← C.mul_assoc t (rNPow C tinv k) tinv,
                  C.mul_comm t (rNPow C tinv k), C.mul_assoc (rNPow C tinv k) t tinv,
                  ← C.mul_assoc]
        _ = C.mul C.one C.one := by rw [ih, ht]
        _ = C.one := C.one_mul C.one
  calc
    C.mul (rNPow C t m) (rNPow C tinv n)
        = C.mul (rNPow C t (m - n + n)) (rNPow C tinv n) := by rw [Nat.sub_add_cancel hle]
    _ = C.mul (C.mul (rNPow C t (m - n)) (rNPow C t n)) (rNPow C tinv n) := by rw [rNPow_add]
    _ = C.mul (rNPow C t (m - n)) (C.mul (rNPow C t n) (rNPow C tinv n)) := C.mul_assoc _ _ _
    _ = C.mul (rNPow C t (m - n)) C.one := by rw [hcancel n]
    _ = rNPow C t (m - n) := r_mul_one C _

private theorem rZPow_add_ofNat_negSucc (C : CommRingData) {t tinv : C.R} (ht : C.mul t tinv = C.one)
    (m n : Nat) :
    C.mul (rZPow C t tinv (Int.ofNat m)) (rZPow C t tinv (Int.negSucc n)) =
      rZPow C t tinv (Int.ofNat m + Int.negSucc n) := by
  rcases Nat.le_total (n + 1) m with hle | hle
  · have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
      calc
        Int.ofNat m + Int.negSucc n
            = Int.ofNat (m - (n + 1) + (n + 1)) + Int.negSucc n := by rw [Nat.sub_add_cancel hle]
        _ = (Int.ofNat (m - (n + 1)) + Int.ofNat (n + 1)) + Int.negSucc n := rfl
        _ = Int.ofNat (m - (n + 1)) + (Int.ofNat (n + 1) + -(Int.ofNat (n + 1))) :=
              Int.add_assoc _ _ _
        _ = Int.ofNat (m - (n + 1)) + 0 := by rw [Int.add_right_neg]
        _ = Int.ofNat (m - (n + 1)) := Int.add_zero _
    rw [heq]
    exact rNPow_mul_inv_le C ht hle
  · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · have heq : Int.ofNat (n + 1) + Int.negSucc n = Int.ofNat 0 :=
        Int.add_right_neg (Int.ofNat (n + 1))
      rw [heq]
      have h0 : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
      have h1 := rNPow_mul_inv_le C ht (Nat.le_refl (n + 1))
      rw [h0] at h1
      exact h1
    · have hsub_pos : 0 < n + 1 - m := Nat.sub_pos_of_lt hlt
      have hsub1 : (n + 1 - m - 1) + 1 = n + 1 - m := Nat.sub_add_cancel hsub_pos
      have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n + 1 - m - 1) := by
        calc
          Int.ofNat m + Int.negSucc n
              = Int.ofNat m + -(Int.ofNat (n + 1)) := rfl
          _ = Int.ofNat m + -(Int.ofNat (m + (n + 1 - m))) := by
                rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]
          _ = Int.ofNat m + -(Int.ofNat m + Int.ofNat (n + 1 - m)) := rfl
          _ = Int.ofNat m + (-(Int.ofNat m) + -(Int.ofNat (n + 1 - m))) := by rw [Int.neg_add]
          _ = (Int.ofNat m + -(Int.ofNat m)) + -(Int.ofNat (n + 1 - m)) := (Int.add_assoc _ _ _).symm
          _ = 0 + -(Int.ofNat (n + 1 - m)) := by rw [Int.add_right_neg]
          _ = -(Int.ofNat (n + 1 - m)) := Int.zero_add _
          _ = -(Int.ofNat ((n + 1 - m - 1) + 1)) := by rw [hsub1]
          _ = Int.negSucc (n + 1 - m - 1) := rfl
      rw [heq]
      dsimp [rZPow]
      rw [hsub1, C.mul_comm]
      have ht' : C.mul tinv t = C.one := by rw [C.mul_comm, ht]
      exact rNPow_mul_inv_le C ht' (Nat.le_of_lt hlt)

private theorem rZPow_add (C : CommRingData) {t tinv : C.R} (ht : C.mul t tinv = C.one)
    (a b : Int) :
    C.mul (rZPow C t tinv a) (rZPow C t tinv b) = rZPow C t tinv (a + b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact (rNPow_add C t m n).symm
    | negSucc n =>
      exact rZPow_add_ofNat_negSucc C ht m n
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [C.mul_comm, Int.add_comm]
      exact rZPow_add_ofNat_negSucc C ht n m
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := rfl
      rw [heq]
      dsimp [rZPow]
      have hidx : m + n + 1 + 1 = (m + 1) + (n + 1) := by
        rw [Nat.add_right_comm m n 1, Nat.add_assoc (m + 1) n 1]
      rw [hidx]
      exact (rNPow_add C tinv (m + 1) (n + 1)).symm

private theorem part4_p2 (C : CommRingData) (t tinv : C.R) (ht : C.mul t tinv = C.one) :
    (∀ d m : Int,
      C.mul (rZPow C t tinv d) (rZPow C t tinv (-m)) = rZPow C t tinv (d - m)) ∧
    C.mul (rZPow C t tinv 1) (rZPow C t tinv (-0)) = t := by
  refine ⟨fun d m => ?_, ?_⟩
  · rw [rZPow_add C ht d (-m), ← Int.sub_eq_add_neg]
  · change C.mul (C.mul C.one t) C.one = t
    rw [C.one_mul, r_mul_one]

end OMA.P_mo_202177

open OMA.S_mo_202177 OMA.P_mo_202177 in
theorem OMA.solution : type_of% @OMA.S_mo_202177.main :=
  ⟨part1_local, part2_overlap, part3_rank_r, part4_p2⟩
