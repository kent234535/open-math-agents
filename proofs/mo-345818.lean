import OMAStatements.S_mo_345818

open OMA.S_mo_345818

/-!
# Proof of MathOverflow 345818: Chern classes of torsion-free sheaves

All helper declarations are `private`. The proof is organized into five sections:
1. Elementary `CRing`, `RMod`, `finSum`, and `intSmul` helpers.
2. General Chern series inversion in any truncated graded ring (`TruncGradedRing D`) — Part 3.
3. Resolution Chern classes, direct sums of resolutions, and the Euler/Veronese inverse — Part 1(b).
4. Torsion-freeness and explicit local freeness on every chart $D_+(x_j)$ — Part 1(a) and Part 2.
5. Concrete $\mathbb{P}^N$ Koszul instantiation ($N \ge 2$) — Part 4.
-/

section Helpers

/-! ## Section 1: Elementary ring, module, and finite sum helpers -/

private theorem cring_add_zero (R : CRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem cring_add_right_neg (R : CRing) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem cring_neg_eq (R : CRing) (a b : R.Carrier) (h : R.add a b = R.zero) :
    b = R.neg a := by
  have h2 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, cring_add_zero] at h2
  exact h2

private theorem cring_neg_zero (R : CRing) : R.neg R.zero = R.zero :=
  (cring_neg_eq R R.zero R.zero (R.zero_add R.zero)).symm

private theorem cring_neg_neg (R : CRing) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (cring_neg_eq R (R.neg a) a (R.add_left_neg a)).symm

private theorem cring_neg_add (R : CRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply cring_neg_eq
  rw [R.add_assoc, R.add_comm b, R.add_assoc, R.add_left_neg, cring_add_zero, cring_add_right_neg]

private theorem cring_mul_zero (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

private theorem cring_zero_mul (R : CRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cring_mul_zero]

private theorem cring_mul_one (R : CRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem cring_right_distrib (R : CRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem cring_mul_neg (R : CRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply cring_neg_eq
  rw [← R.left_distrib, cring_add_right_neg, cring_mul_zero]

private theorem cring_neg_mul (R : CRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, cring_mul_neg, R.mul_comm]

private theorem cring_eq_of_sub_eq_zero (R : CRing) {a b : R.Carrier}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h2 := congrArg (R.add b) h
  rw [cring_add_zero, R.add_comm b, R.add_assoc, R.add_left_neg, cring_add_zero] at h2
  exact h2

private theorem rpow_add_p (R : CRing) (s : R.Carrier) (m : Nat) :
    ∀ n : Nat, rpow R s (m + n) = R.mul (rpow R s m) (rpow R s n)
  | 0 => by rw [Nat.add_zero, rpow, cring_mul_one]
  | n + 1 => by
    change rpow R s ((m + n) + 1) = R.mul (rpow R s m) (R.mul (rpow R s n) s)
    rw [rpow, rpow_add_p R s m n, R.mul_assoc]

private theorem natSmul_zero (R : CRing) : ∀ n : Nat, natSmul R n R.zero = R.zero
  | 0 => rfl
  | n + 1 => by rw [natSmul, natSmul_zero R n, R.zero_add]

private theorem intSmul_neg (R : CRing) (n : Int) (z : R.Carrier) :
    intSmul R (-n) z = R.neg (intSmul R n z) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact (cring_neg_zero R).symm
    | succ k => rfl
  | negSucc k =>
    show natSmul R (k + 1) z = R.neg (R.neg (natSmul R (k + 1) z))
    exact (cring_neg_neg R _).symm

private theorem proj_natSmul {D : Nat} (A : TruncGradedRing D) (i : Nat) (a : A.ring.Carrier) :
    ∀ n : Nat, A.proj i (natSmul A.ring n a) = natSmul A.ring n (A.proj i a)
  | 0 => A.proj_zero i
  | n + 1 => by rw [natSmul, A.proj_add, proj_natSmul A i a n, natSmul]

private theorem finSum_congr (R : CRing) :
    ∀ (n : Nat) (f g : Fin n → R.Carrier), (∀ i, f i = g i) → finSum R n f = finSum R n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show R.add (finSum R n (fun i => f ⟨i.1, _⟩)) (f ⟨n, _⟩) =
         R.add (finSum R n (fun i => g ⟨i.1, _⟩)) (g ⟨n, _⟩)
    rw [finSum_congr R n _ _ (fun i => h _), h]

private theorem finSum_zero (R : CRing) :
    ∀ (n : Nat) (f : Fin n → R.Carrier), (∀ i, f i = R.zero) → finSum R n f = R.zero
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    show R.add (finSum R n (fun i => f ⟨i.1, _⟩)) (f ⟨n, _⟩) = R.zero
    rw [finSum_zero R n _ (fun i => hf _), hf, R.zero_add]

private theorem finSum_single (R : CRing) :
    ∀ (n k : Nat) (hk : k < n) (f : Fin n → R.Carrier),
      (∀ j : Fin n, j.1 ≠ k → f j = R.zero) → finSum R n f = f ⟨k, hk⟩
  | 0, k, hk, _, _ => False.elim (Nat.not_lt_zero k hk)
  | n + 1, k, hk, f, hf => by
    show R.add (finSum R n (fun j => f ⟨j.1, _⟩)) (f ⟨n, _⟩) = f ⟨k, hk⟩
    by_cases hkn : k = n
    · subst hkn
      rw [finSum_zero R k (fun j => f ⟨j.1, _⟩) (fun j => hf ⟨j.1, _⟩ (Nat.ne_of_lt j.2)),
          R.zero_add]
    · have hlt : k < n := by omega
      rw [hf ⟨n, _⟩ (Ne.symm hkn), cring_add_zero]
      exact finSum_single R n k hlt (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun j hj => hf ⟨j.1, _⟩ hj)

private theorem finSum_head (R : CRing) :
    ∀ (k : Nat) (f : Fin (k + 1) → R.Carrier),
      finSum R (k + 1) f =
      R.add (f ⟨0, Nat.zero_lt_succ k⟩) (finSum R k (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
  | 0, f => by
    show R.add R.zero (f ⟨0, _⟩) = R.add (f ⟨0, _⟩) R.zero
    rw [R.zero_add, cring_add_zero]
  | k + 1, f => by
    show R.add (finSum R (k + 1) (fun i => f ⟨i.1, _⟩)) (f ⟨k + 1, _⟩) =
         R.add (f ⟨0, _⟩) (R.add (finSum R k (fun i => f ⟨i.1 + 1, _⟩)) (f ⟨k + 1, _⟩))
    rw [finSum_head R k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), R.add_assoc]

private theorem rmod_smul_zero {R : CRing} (M : RMod R) (c : R.Carrier) :
    M.smul c M.zero = M.zero := by
  have h := M.smul_add c M.zero M.zero
  rw [M.zero_add] at h
  have h2 := congrArg (M.add (M.neg (M.smul c M.zero))) h
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private def finSumMod {R : CRing} (M : RMod R) : (n : Nat) → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (finSumMod M n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

private theorem finSumMod_add {R : CRing} (M : RMod R) :
    ∀ (n : Nat) (f g : Fin n → M.Carrier),
      finSumMod M n (fun i => M.add (f i) (g i)) = M.add (finSumMod M n f) (finSumMod M n g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | n + 1, f, g => by
    show M.add (finSumMod M n (fun i => M.add (f ⟨i.1, _⟩) (g ⟨i.1, _⟩))) (M.add (f ⟨n, _⟩) (g ⟨n, _⟩)) =
         M.add (M.add (finSumMod M n (fun i => f ⟨i.1, _⟩)) (f ⟨n, _⟩))
               (M.add (finSumMod M n (fun i => g ⟨i.1, _⟩)) (g ⟨n, _⟩))
    rw [finSumMod_add M n, M.add_assoc, ← M.add_assoc (finSumMod M n (fun i => g ⟨i.1, _⟩)),
        M.add_comm (finSumMod M n (fun i => g ⟨i.1, _⟩)) (f ⟨n, _⟩),
        M.add_assoc (f ⟨n, _⟩), ← M.add_assoc]

private theorem finSumMod_smul {R : CRing} (M : RMod R) (c : R.Carrier) :
    ∀ (n : Nat) (f : Fin n → M.Carrier),
      finSumMod M n (fun i => M.smul c (f i)) = M.smul c (finSumMod M n f)
  | 0, _ => (rmod_smul_zero M c).symm
  | n + 1, f => by
    show M.add (finSumMod M n (fun i => M.smul c (f ⟨i.1, _⟩))) (M.smul c (f ⟨n, _⟩)) =
         M.smul c (M.add (finSumMod M n (fun i => f ⟨i.1, _⟩)) (f ⟨n, _⟩))
    rw [finSumMod_smul M c n, M.smul_add]

private theorem finSumMod_hom {R : CRing} {M N : RMod R} (φ : RModHom R M N) :
    ∀ (n : Nat) (f : Fin n → M.Carrier),
      φ.toFun (finSumMod M n f) = finSumMod N n (fun i => φ.toFun (f i))
  | 0, _ => by
    show φ.toFun M.zero = N.zero
    have h := φ.map_add M.zero M.zero
    rw [M.zero_add] at h
    have h2 := congrArg (N.add (N.neg (φ.toFun M.zero))) h
    rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2.symm
  | n + 1, f => by
    show φ.toFun (M.add (finSumMod M n (fun i => f ⟨i.1, _⟩)) (f ⟨n, _⟩)) =
         N.add (finSumMod N n (fun i => φ.toFun (f ⟨i.1, _⟩))) (φ.toFun (f ⟨n, _⟩))
    rw [φ.map_add, finSumMod_hom φ n]

/-! ## Section 2: Chern series inversion in any `TruncGradedRing D` -/

private theorem proj_finSum {D : Nat} (A : TruncGradedRing D) (k : Nat) :
    ∀ (n : Nat) (F : Fin n → A.ring.Carrier),
      A.proj k (finSum A.ring n F) = finSum A.ring n (fun i => A.proj k (F i))
  | 0, _ => A.proj_zero k
  | n + 1, F => by
    show A.proj k (A.ring.add (finSum A.ring n (fun i => F ⟨i.1, _⟩)) (F ⟨n, _⟩)) =
         A.ring.add (finSum A.ring n (fun i => A.proj k (F ⟨i.1, _⟩))) (A.proj k (F ⟨n, _⟩))
    rw [A.proj_add, proj_finSum A k n]

private theorem proj_chernInv {D : Nat} (A : TruncGradedRing D) (c : A.ring.Carrier)
    (k : Nat) (hk : k ≤ D) :
    A.proj k (chernInv A c) = A.proj k (chernInvComp A c k) := by
  unfold chernInv
  rw [proj_finSum]
  rw [finSum_single A.ring (D + 1) k (Nat.lt_succ_of_le hk)]
  · rw [A.proj_proj, if_pos rfl]
  · intro j hj
    rw [A.proj_proj, if_neg (Ne.symm hj)]

private theorem chernInvComp_homog {D : Nat} (A : TruncGradedRing D) (c : A.ring.Carrier) :
    ∀ (k : Nat), k ≤ D →
      (∀ m, m ≤ D → m ≠ k → A.proj m (chernInvComp A c k) = A.ring.zero) ∧
      A.proj k (chernInvComp A c k) = chernInvComp A c k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkD
    cases k with
    | zero =>
      rw [chernInvComp]
      refine ⟨fun m _ hm => A.proj_one_pos m (Nat.pos_of_ne_zero hm), A.proj_one_zero⟩
    | succ n =>
      have hterm : ∀ (m : Nat) (j : Fin (n + 1)), m ≤ D →
          A.proj m (A.ring.mul (A.proj (j.1 + 1) c) (chernInvComp A c (n - j.1))) =
          if m = n + 1 then A.ring.mul (A.proj (j.1 + 1) c) (chernInvComp A c (n - j.1))
          else A.ring.zero := by
        intro m j hmD
        rw [A.proj_mul m _ _ hmD]
        by_cases hmn : m = n + 1
        · subst hmn
          rw [if_pos rfl]
          have hjlt : j.1 + 1 < n + 1 + 1 := by omega
          rw [finSum_single A.ring (n + 1 + 1) (j.1 + 1) hjlt]
          · have hsub : n + 1 - (j.1 + 1) = n - j.1 := by omega
            have hih := ih (n - j.1) (by omega) (by omega)
            rw [A.proj_proj, if_pos rfl, hsub, hih.2]
          · intro r hr
            rw [A.proj_proj, if_neg hr, cring_zero_mul]
        · rw [if_neg hmn]
          apply finSum_zero
          intro r
          by_cases hrj : r.1 = j.1 + 1
          · have hne : m - r.1 ≠ n - j.1 := by omega
            have hle : m - r.1 ≤ D := by omega
            have hih := ih (n - j.1) (by omega) (by omega)
            rw [hih.1 (m - r.1) hle hne, cring_mul_zero]
          · rw [A.proj_proj, if_neg hrj, cring_zero_mul]
      have hoff : ∀ m, m ≤ D → m ≠ n + 1 → A.proj m (chernInvComp A c (n + 1)) = A.ring.zero := by
        intro m hmD hm
        unfold chernInvComp
        rw [A.proj_neg, proj_finSum]
        have hz : finSum A.ring (n + 1)
            (fun j => A.proj m (A.ring.mul (A.proj (j.1 + 1) c) (chernInvComp A c (n - j.1)))) =
            A.ring.zero := by
          apply finSum_zero
          intro j
          rw [hterm m j hmD, if_neg hm]
        rw [hz, cring_neg_zero]
      refine ⟨hoff, ?_⟩
      apply A.ext_proj
      intro m hmD
      rw [A.proj_proj]
      by_cases hmn : m = n + 1
      · subst hmn; rw [if_pos rfl]
      · rw [if_neg hmn, hoff m hmD hmn]

private theorem proj_chernInv_eq_comp {D : Nat} (A : TruncGradedRing D) (c : A.ring.Carrier)
    (k : Nat) (hk : k ≤ D) :
    A.proj k (chernInv A c) = chernInvComp A c k := by
  rw [proj_chernInv A c k hk, (chernInvComp_homog A c k hk).2]

private theorem chern_mul_chernInv {D : Nat} (A : TruncGradedRing D) (c : A.ring.Carrier)
    (hc0 : A.proj 0 c = A.ring.one) :
    A.ring.mul c (chernInv A c) = A.ring.one := by
  apply A.ext_proj
  intro k hkD
  rw [A.proj_mul k c (chernInv A c) hkD]
  cases k with
  | zero =>
    show A.ring.add A.ring.zero (A.ring.mul (A.proj 0 c) (A.proj 0 (chernInv A c))) = A.proj 0 A.ring.one
    rw [A.ring.zero_add, hc0, proj_chernInv_eq_comp A c 0 hkD, chernInvComp, A.ring.one_mul, A.proj_one_zero]
  | succ n =>
    rw [A.proj_one_pos (n + 1) (Nat.succ_pos n)]
    rw [finSum_head A.ring (n + 1)]
    have hfirst : A.ring.mul (A.proj 0 c) (A.proj (n + 1 - 0) (chernInv A c)) =
        chernInvComp A c (n + 1) := by
      rw [hc0, Nat.sub_zero, A.ring.one_mul, proj_chernInv_eq_comp A c (n + 1) hkD]
    rw [hfirst]
    have hrest : finSum A.ring (n + 1)
        (fun i => A.ring.mul (A.proj (i.1 + 1) c) (A.proj (n + 1 - (i.1 + 1)) (chernInv A c))) =
        finSum A.ring (n + 1)
        (fun i => A.ring.mul (A.proj (i.1 + 1) c) (chernInvComp A c (n - i.1))) := by
      apply finSum_congr
      intro i
      have hsub : n + 1 - (i.1 + 1) = n - i.1 := by omega
      rw [hsub, proj_chernInv_eq_comp A c (n - i.1) (by omega)]
    rw [hrest, chernInvComp]
    exact A.ring.add_left_neg _

private theorem chernInv_unique {D : Nat} (A : TruncGradedRing D) (c b : A.ring.Carrier)
    (hc0 : A.proj 0 c = A.ring.one) (hcb : A.ring.mul c b = A.ring.one) :
    b = chernInv A c := by
  calc b = A.ring.mul A.ring.one b := (A.ring.one_mul b).symm
    _ = A.ring.mul (A.ring.mul (chernInv A c) c) b := by
        rw [A.ring.mul_comm (chernInv A c) c, chern_mul_chernInv A c hc0]
    _ = A.ring.mul (chernInv A c) (A.ring.mul c b) := A.ring.mul_assoc _ _ _
    _ = A.ring.mul (chernInv A c) A.ring.one := by rw [hcb]
    _ = chernInv A c := cring_mul_one A.ring _

private theorem chernInv_leading {D : Nat} (A : TruncGradedRing D) (c : A.ring.Carrier)
    (k : Nat) (hk1 : 1 ≤ k) (hkD : k ≤ D)
    (hvan : ∀ i, 1 ≤ i → i < k → A.proj i c = A.ring.zero) :
    (∀ i, 1 ≤ i → i < k → A.proj i (chernInv A c) = A.ring.zero) ∧
    A.proj k (chernInv A c) = A.ring.neg (A.proj k c) := by
  have hvanInv : ∀ i, 1 ≤ i → i < k → chernInvComp A c i = A.ring.zero := by
    intro i hi1 hik
    cases i with
    | zero => omega
    | succ m =>
      unfold chernInvComp
      have hz : finSum A.ring (m + 1)
          (fun j => A.ring.mul (A.proj (j.1 + 1) c) (chernInvComp A c (m - j.1))) =
          A.ring.zero := by
        apply finSum_zero
        intro j
        rw [hvan (j.1 + 1) (by omega) (by omega), cring_zero_mul]
      rw [hz, cring_neg_zero]
  constructor
  · intro i hi1 hik
    rw [proj_chernInv_eq_comp A c i (by omega)]
    exact hvanInv i hi1 hik
  · rw [proj_chernInv_eq_comp A c k hkD]
    cases k with
    | zero => omega
    | succ m =>
      unfold chernInvComp
      have hsingle : finSum A.ring (m + 1)
          (fun j => A.ring.mul (A.proj (j.1 + 1) c) (chernInvComp A c (m - j.1))) =
          A.ring.mul (A.proj (m + 1) c) (chernInvComp A c (m - m)) := by
        exact finSum_single A.ring (m + 1) m (Nat.lt_succ_self m)
          (fun j => A.ring.mul (A.proj (j.1 + 1) c) (chernInvComp A c (m - j.1)))
          (fun j hj => by
            have hjlt : j.1 + 1 < m + 1 := by omega
            rw [hvan (j.1 + 1) (by omega) hjlt, cring_zero_mul])
      rw [hsingle, Nat.sub_self, chernInvComp, cring_mul_one]

/-! ## Section 3: Resolution Chern classes and direct sums -/

private theorem proj_zero_mul {D : Nat} (A : TruncGradedRing D) (a b : A.ring.Carrier) :
    A.proj 0 (A.ring.mul a b) = A.ring.mul (A.proj 0 a) (A.proj 0 b) := by
  rw [A.proj_mul 0 a b (Nat.zero_le D)]
  show A.ring.add A.ring.zero (A.ring.mul (A.proj 0 a) (A.proj 0 b)) = _
  exact A.ring.zero_add _

private theorem proj_zero_twistChern {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier)
    (hh : IsDegOne A h) (d : Nat) :
    A.proj 0 (twistChern A h d) = A.ring.one := by
  unfold twistChern intSmul
  rw [A.proj_add, A.proj_one_zero, A.proj_neg, proj_natSmul, hh 0 (by omega),
      natSmul_zero, cring_neg_zero, cring_add_zero]

private theorem proj_zero_sumTwistChern {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier)
    (hh : IsDegOne A h) :
    ∀ ds : List Nat, A.proj 0 (sumTwistChern A h ds) = A.ring.one
  | [] => A.proj_one_zero
  | d :: ds => by
    unfold sumTwistChern
    rw [proj_zero_mul, proj_zero_twistChern A h hh d, proj_zero_sumTwistChern A h hh ds,
        A.ring.one_mul]

private theorem proj_zero_resChern {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier)
    (hh : IsDegOne A h) :
    ∀ r : List (List Nat), A.proj 0 (resChern A h r) = A.ring.one
  | [] => A.proj_one_zero
  | ds :: rest => by
    unfold resChern
    rw [proj_zero_mul, proj_zero_sumTwistChern A h hh ds,
        proj_chernInv_eq_comp A _ 0 (Nat.zero_le D), chernInvComp, A.ring.one_mul]

private theorem sumTwistChern_append {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier) :
    ∀ d₁ d₂ : List Nat,
      sumTwistChern A h (d₁ ++ d₂) =
      A.ring.mul (sumTwistChern A h d₁) (sumTwistChern A h d₂)
  | [], d₂ => (A.ring.one_mul _).symm
  | d :: d₁, d₂ => by
    show A.ring.mul (twistChern A h d) (sumTwistChern A h (d₁ ++ d₂)) =
         A.ring.mul (A.ring.mul (twistChern A h d) (sumTwistChern A h d₁)) (sumTwistChern A h d₂)
    rw [sumTwistChern_append A h d₁ d₂, A.ring.mul_assoc]

private theorem sumTwistChern_replicate_zero {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier) :
    ∀ n : Nat, sumTwistChern A h (List.replicate n 0) = A.ring.one
  | 0 => rfl
  | n + 1 => by
    show A.ring.mul (twistChern A h 0) (sumTwistChern A h (List.replicate n 0)) = A.ring.one
    have ht0 : twistChern A h 0 = A.ring.one := by
      unfold twistChern intSmul natSmul
      rw [cring_neg_zero, cring_add_zero]
    rw [ht0, sumTwistChern_replicate_zero A h n, A.ring.one_mul]

private theorem chernInv_one {D : Nat} (A : TruncGradedRing D) :
    chernInv A A.ring.one = A.ring.one :=
  (chernInv_unique A A.ring.one A.ring.one A.proj_one_zero (A.ring.one_mul A.ring.one)).symm

private theorem chernInv_mul {D : Nat} (A : TruncGradedRing D) (a b : A.ring.Carrier)
    (ha0 : A.proj 0 a = A.ring.one) (hb0 : A.proj 0 b = A.ring.one) :
    chernInv A (A.ring.mul a b) = A.ring.mul (chernInv A a) (chernInv A b) := by
  symm
  apply chernInv_unique
  · rw [proj_zero_mul, ha0, hb0, A.ring.one_mul]
  · calc A.ring.mul (A.ring.mul a b) (A.ring.mul (chernInv A a) (chernInv A b))
        = A.ring.mul (A.ring.mul a (chernInv A a)) (A.ring.mul b (chernInv A b)) := by
            rw [A.ring.mul_assoc, ← A.ring.mul_assoc b (chernInv A a),
                A.ring.mul_comm b (chernInv A a), A.ring.mul_assoc (chernInv A a),
                ← A.ring.mul_assoc a]
      _ = A.ring.mul A.ring.one A.ring.one := by
            rw [chern_mul_chernInv A a ha0, chern_mul_chernInv A b hb0]
      _ = A.ring.one := A.ring.one_mul A.ring.one

private theorem resChern_eulerRes {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier)
    (hh : IsDegOne A h) (N d : Nat) :
    A.ring.mul (resChern A h (eulerRes N d)) (twistChern A h d) = A.ring.one := by
  unfold eulerRes resChern
  rw [sumTwistChern_replicate_zero, A.ring.one_mul]
  show A.ring.mul (chernInv A (A.ring.mul (A.ring.mul (twistChern A h d) A.ring.one) (chernInv A A.ring.one)))
         (twistChern A h d) = A.ring.one
  rw [chernInv_one, cring_mul_one, cring_mul_one, A.ring.mul_comm]
  exact chern_mul_chernInv A (twistChern A h d) (proj_zero_twistChern A h hh d)

private theorem resChern_directSumRes {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier)
    (hh : IsDegOne A h) :
    ∀ r₁ r₂ : List (List Nat),
      resChern A h (directSumRes r₁ r₂) =
      A.ring.mul (resChern A h r₁) (resChern A h r₂)
  | [], r₂ => (A.ring.one_mul _).symm
  | d₁ :: r₁, [] => (cring_mul_one A.ring _).symm
  | d₁ :: r₁, d₂ :: r₂ => by
    show A.ring.mul (sumTwistChern A h (d₁ ++ d₂)) (chernInv A (resChern A h (directSumRes r₁ r₂))) =
         A.ring.mul (A.ring.mul (sumTwistChern A h d₁) (chernInv A (resChern A h r₁)))
                    (A.ring.mul (sumTwistChern A h d₂) (chernInv A (resChern A h r₂)))
    rw [sumTwistChern_append, resChern_directSumRes A h hh r₁ r₂,
        chernInv_mul A _ _ (proj_zero_resChern A h hh r₁) (proj_zero_resChern A h hh r₂)]
    rw [A.ring.mul_assoc, ← A.ring.mul_assoc (sumTwistChern A h d₂),
        A.ring.mul_comm (sumTwistChern A h d₂) (chernInv A (resChern A h r₁)),
        A.ring.mul_assoc (chernInv A (resChern A h r₁)), ← A.ring.mul_assoc]

private theorem resChern_listDirectSumRes_euler {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier)
    (hh : IsDegOne A h) (N : Nat) :
    ∀ ds : List Nat,
      A.ring.mul (resChern A h (listDirectSumRes (ds.map (eulerRes N)))) (sumTwistChern A h ds) =
      A.ring.one
  | [] => A.ring.one_mul A.ring.one
  | d :: ds => by
    show A.ring.mul (resChern A h (directSumRes (eulerRes N d) (listDirectSumRes (ds.map (eulerRes N)))))
           (A.ring.mul (twistChern A h d) (sumTwistChern A h ds)) = A.ring.one
    rw [resChern_directSumRes A h hh]
    calc A.ring.mul (A.ring.mul (resChern A h (eulerRes N d))
                      (resChern A h (listDirectSumRes (ds.map (eulerRes N)))))
                    (A.ring.mul (twistChern A h d) (sumTwistChern A h ds))
        = A.ring.mul (A.ring.mul (resChern A h (eulerRes N d)) (twistChern A h d))
                     (A.ring.mul (resChern A h (listDirectSumRes (ds.map (eulerRes N))))
                       (sumTwistChern A h ds)) := by
            rw [A.ring.mul_assoc, ← A.ring.mul_assoc (resChern A h (listDirectSumRes _)),
                A.ring.mul_comm (resChern A h (listDirectSumRes _)) (twistChern A h d),
                A.ring.mul_assoc (twistChern A h d), ← A.ring.mul_assoc]
      _ = A.ring.mul A.ring.one A.ring.one := by
            rw [resChern_eulerRes A h hh N d, resChern_listDirectSumRes_euler A h hh N ds]
      _ = A.ring.one := A.ring.one_mul A.ring.one

/-! ## Section 4: Torsion-freeness and local freeness on every affine chart $D_+(x_j)$ -/

private theorem eulerQuotMod_isTorsionFree {N : Nat} (X : ProjCoordRing N) (d : Nat) :
    IsTorsionFree X.ring (eulerQuotMod X d) := by
  intro c m hc hcm
  refine Quotient.inductionOn m (fun v hcv => ?_) hcm
  apply Quotient.sound
  intro i j
  have hrel : eulerRel X d (fun p => X.ring.mul c (v p)) (fun _ => X.ring.zero) :=
    Quotient.exact hcv
  have hij := hrel i j
  dsimp only [eulerRel, eulerSatProp] at hij ⊢
  rw [cring_neg_zero, cring_add_zero, cring_add_zero] at hij ⊢
  have hdiff : X.ring.mul c
      (X.ring.add (X.ring.mul (v i) (rpow X.ring (X.coord j) d))
                  (X.ring.neg (X.ring.mul (v j) (rpow X.ring (X.coord i) d)))) = X.ring.zero := by
    rw [X.ring.left_distrib, cring_mul_neg, ← X.ring.mul_assoc, ← X.ring.mul_assoc, hij,
        cring_add_right_neg]
  cases X.isDomain.2 _ _ hdiff with
  | inl hc0 => exact False.elim (hc hc0)
  | inr hsub => exact cring_eq_of_sub_eq_zero X.ring hsub

private theorem freeMod_isTorsionFree (R : CRing) (hdom : IsDomain R) (r : Nat) :
    IsTorsionFree R (freeMod R r) := by
  intro c u hc hcu
  funext i
  have hi : R.mul c (u i) = R.zero := congrFun hcu i
  cases hdom.2 c (u i) hi with
  | inl hc0 => exact False.elim (hc hc0)
  | inr hu0 => exact hu0

private theorem kerMod_isTorsionFree (R : CRing) {M N : RMod R} (f : RModHom R M N)
    (htf : IsTorsionFree R M) : IsTorsionFree R (kerMod R f) := by
  intro c u hc hcu
  apply Subtype.ext
  exact htf c u.1 hc (congrArg Subtype.val hcu)

private theorem directSum_isTorsionFree (R : CRing) {M N : RMod R}
    (hM : IsTorsionFree R M) (hN : IsTorsionFree R N) :
    IsTorsionFree R (directSum R M N) := by
  intro c u hc hcu
  exact Prod.ext (hM c u.1 hc (congrArg Prod.fst hcu)) (hN c u.2 hc (congrArg Prod.snd hcu))

private theorem listDirectSum_isTorsionFree (R : CRing) (hdom : IsDomain R) :
    ∀ (Ms : List (RMod R)), (∀ M ∈ Ms, IsTorsionFree R M) → IsTorsionFree R (listDirectSum R Ms)
  | [], _ => freeMod_isTorsionFree R hdom 0
  | M :: rest, h =>
    directSum_isTorsionFree R
      (h M (List.Mem.head rest))
      (listDirectSum_isTorsionFree R hdom rest (fun N hN => h N (List.Mem.tail M hN)))

private def skipIdx {N : Nat} (j : Fin (N + 1)) (i : Fin N) : Fin (N + 1) :=
  if h : i.1 < j.1 then ⟨i.1, Nat.lt_trans h j.2⟩ else ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

private theorem skipIdx_ne {N : Nat} (j : Fin (N + 1)) (i : Fin N) : skipIdx j i ≠ j := by
  unfold skipIdx
  split
  · next h => intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
  · next h => intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega

private theorem skipIdx_inj {N : Nat} (j : Fin (N + 1)) {i₁ i₂ : Fin N}
    (h : skipIdx j i₁ = skipIdx j i₂) : i₁ = i₂ := by
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  apply Fin.ext
  split at hv <;> split at hv <;> simp only at hv <;> omega

private theorem skipIdx_surj {N : Nat} (j p : Fin (N + 1)) (hp : p ≠ j) :
    ∃ i : Fin N, skipIdx j i = p := by
  have hpv : p.1 ≠ j.1 := fun h => hp (Fin.ext h)
  by_cases hlt : p.1 < j.1
  · refine ⟨⟨p.1, by omega⟩, ?_⟩
    apply Fin.ext; unfold skipIdx; simp only [dif_pos hlt]
  · refine ⟨⟨p.1 - 1, by omega⟩, ?_⟩
    apply Fin.ext; unfold skipIdx
    have hnot : ¬(p.1 - 1 < j.1) := by omega
    simp only [dif_neg hnot]; omega

private def stdBasis {N : Nat} (R : CRing) (p : Fin (N + 1)) (c : R.Carrier) :
    Fin (N + 1) → R.Carrier :=
  fun q => if q = p then c else R.zero

private theorem euler_loc_iso {N : Nat} (X : ProjCoordRing N) (d : Nat)
    (htf : IsTorsionFree X.ring (eulerQuotMod X d))
    (j : Fin (N + 1)) (hj : X.coord j ≠ X.ring.zero) :
    Nonempty (RModIso (locRing X.ring X.isDomain (X.coord j) hj)
      (locMod X.ring X.isDomain (X.coord j) hj (eulerQuotMod X d) htf)
      (freeMod (locRing X.ring X.isDomain (X.coord j) hj) N)) := by
  let R := X.ring
  let s := X.coord j
  let LR := locRing R X.isDomain s hj
  let Q := eulerQuotMod X d
  let LQ := locMod R X.isDomain s hj Q htf
  let F := freeMod LR N
  let detCoord : (Fin (N + 1) → R.Carrier) → Fin N → R.Carrier :=
    fun v i => R.add (R.mul (v (skipIdx j i)) (rpow R s d))
                     (R.neg (R.mul (v j) (rpow R (X.coord (skipIdx j i)) d)))
  have hdet_eq : ∀ (v w : Fin (N + 1) → R.Carrier), eulerRel X d v w →
      ∀ i : Fin N, detCoord v i = detCoord w i := by
    intro v w hvw i
    have hi := hvw (skipIdx j i) j
    dsimp only [eulerRel, eulerSatProp] at hi
    rw [cring_right_distrib, cring_right_distrib, cring_neg_mul, cring_neg_mul] at hi
    have h1 := congrArg (R.add (R.neg (R.mul (v j) (rpow R (X.coord (skipIdx j i)) d)))) hi
    have h2 := congrArg (R.add (R.mul (w (skipIdx j i)) (rpow R s d))) h1
    apply cring_eq_of_sub_eq_zero R
    dsimp only [detCoord]
    rw [cring_neg_add, cring_neg_neg]
    calc R.add (R.add (R.mul (v (skipIdx j i)) (rpow R s d))
                      (R.neg (R.mul (v j) (rpow R (X.coord (skipIdx j i)) d))))
               (R.add (R.neg (R.mul (w (skipIdx j i)) (rpow R s d)))
                      (R.mul (w j) (rpow R (X.coord (skipIdx j i)) d)))
        = R.add (R.add (R.mul (v (skipIdx j i)) (rpow R s d))
                       (R.neg (R.mul (w (skipIdx j i)) (rpow R s d))))
                (R.neg (R.add (R.mul (v j) (rpow R (X.coord (skipIdx j i)) d))
                              (R.neg (R.mul (w j) (rpow R (X.coord (skipIdx j i)) d))))) := by
            rw [cring_neg_add, cring_neg_neg, R.add_assoc,
                ← R.add_assoc (R.neg (R.mul (v j) _)),
                R.add_comm (R.neg (R.mul (v j) _)) (R.neg (R.mul (w (skipIdx j i)) _)),
                R.add_assoc (R.neg (R.mul (w (skipIdx j i)) _)), ← R.add_assoc]
      _ = R.zero := by rw [hi, cring_add_right_neg]
  let phiRaw : Q.Carrier → Fin N → R.Carrier :=
    Quotient.lift detCoord (fun v w (hvw : eulerRel X d v w) => funext (hdet_eq v w hvw))
  have hphiRaw_smul : ∀ (c : R.Carrier) (q : Q.Carrier) (i : Fin N),
      phiRaw (Q.smul c q) i = R.mul c (phiRaw q i) := by
    intro c q i
    refine Quotient.inductionOn q (fun v => ?_)
    change detCoord (fun k => R.mul c (v k)) i = R.mul c (detCoord v i)
    dsimp only [detCoord]
    rw [R.left_distrib, cring_mul_neg, R.mul_assoc, R.mul_assoc]
  have hphiRaw_add : ∀ (q₁ q₂ : Q.Carrier) (i : Fin N),
      phiRaw (Q.add q₁ q₂) i = R.add (phiRaw q₁ i) (phiRaw q₂ i) := by
    intro q₁ q₂ i
    refine Quotient.inductionOn₂ q₁ q₂ (fun v w => ?_)
    change detCoord (fun k => R.add (v k) (w k)) i = R.add (detCoord v i) (detCoord w i)
    dsimp only [detCoord]
    rw [cring_right_distrib, cring_right_distrib, cring_neg_add,
        R.add_assoc, ← R.add_assoc (R.mul (w (skipIdx j i)) _),
        R.add_comm (R.mul (w (skipIdx j i)) _) (R.neg (R.mul (v j) _)),
        R.add_assoc (R.neg (R.mul (v j) _)), ← R.add_assoc]
  let phiFun : LQ.Carrier → F.Carrier :=
    Quotient.lift
      (fun p i => Quotient.mk (locRingSetoid R X.isDomain s hj) (phiRaw p.1 i, p.2 + d))
      (fun p q hpq => funext fun i => Quotient.sound (by
        show R.mul (phiRaw p.1 i) (rpow R s (q.2 + d)) = R.mul (phiRaw q.1 i) (rpow R s (p.2 + d))
        rw [rpow_add_p, rpow_add_p, ← R.mul_assoc, ← R.mul_assoc]
        apply congrArg (fun x => R.mul x (rpow R s d))
        rw [R.mul_comm (phiRaw p.1 i), R.mul_comm (phiRaw q.1 i), ← hphiRaw_smul, ← hphiRaw_smul]
        exact congrFun (congrArg phiRaw hpq) i))
  let phiHom : RModHom LR LQ F := {
    toFun := phiFun
    map_add := fun a b => Quotient.inductionOn₂ a b fun p q => funext fun i => Quotient.sound (by
      show R.mul (phiRaw (Q.add (Q.smul (rpow R s q.2) p.1) (Q.smul (rpow R s p.2) q.1)) i)
                 (rpow R s ((p.2 + d) + (q.2 + d))) =
           R.mul (R.add (R.mul (phiRaw p.1 i) (rpow R s (q.2 + d)))
                        (R.mul (phiRaw q.1 i) (rpow R s (p.2 + d))))
                 (rpow R s ((p.2 + q.2) + d))
      have hpow : (p.2 + d) + (q.2 + d) = d + ((p.2 + q.2) + d) := by omega
      rw [hpow, rpow_add_p, ← R.mul_assoc]
      apply congrArg (fun x => R.mul x (rpow R s ((p.2 + q.2) + d)))
      rw [hphiRaw_add, hphiRaw_smul, hphiRaw_smul, cring_right_distrib, rpow_add_p, rpow_add_p]
      have h1 : R.mul (R.mul (rpow R s q.2) (phiRaw p.1 i)) (rpow R s d) =
          R.mul (phiRaw p.1 i) (R.mul (rpow R s q.2) (rpow R s d)) := by
        rw [R.mul_comm (rpow R s q.2), R.mul_assoc]
      have h2 : R.mul (R.mul (rpow R s p.2) (phiRaw q.1 i)) (rpow R s d) =
          R.mul (phiRaw q.1 i) (R.mul (rpow R s p.2) (rpow R s d)) := by
        rw [R.mul_comm (rpow R s p.2), R.mul_assoc]
      rw [h1, h2])
    map_smul := fun c a => Quotient.inductionOn₂ c a fun r' p => funext fun i => Quotient.sound (by
      show R.mul (phiRaw (Q.smul r'.1 p.1) i) (rpow R s (r'.2 + (p.2 + d))) =
           R.mul (R.mul r'.1 (phiRaw p.1 i)) (rpow R s ((r'.2 + p.2) + d))
      rw [hphiRaw_smul, Nat.add_assoc])
  }
  let basisImg : Fin N → LQ.Carrier :=
    fun i => Quotient.mk (locModSetoid R X.isDomain s hj Q htf)
      (Quotient.mk (eulerSetoid X d) (stdBasis R (skipIdx j i) R.one), 0)
  let psiFun : F.Carrier → LQ.Carrier :=
    fun u => finSumMod LQ N (fun i => LQ.smul (u i) (basisImg i))
  let psiHom : RModHom LR F LQ := {
    toFun := psiFun
    map_add := fun u v => by
      dsimp only [psiFun]
      rw [← finSumMod_add]
      congr 1; funext i; exact LQ.add_smul (u i) (v i) (basisImg i)
    map_smul := fun c u => by
      dsimp only [psiFun]
      rw [← finSumMod_smul]
      congr 1; funext i; exact LQ.mul_smul c (u i) (basisImg i)
  }
  have hphi_basis : ∀ (i i' : Fin N),
      phiHom.toFun (basisImg i) i' = if i' = i then LR.one else LR.zero := by
    intro i i'
    show Quotient.mk (locRingSetoid R X.isDomain s hj)
      (detCoord (stdBasis R (skipIdx j i) R.one) i', 0 + d) =
      if i' = i then LR.one else LR.zero
    have hjne : j ≠ skipIdx j i := Ne.symm (skipIdx_ne j i)
    by_cases heq : i' = i
    · subst heq
      rw [if_pos rfl]
      apply Quotient.sound
      show R.mul (R.add (R.mul (if skipIdx j i' = skipIdx j i' then R.one else R.zero) (rpow R s d))
                        (R.neg (R.mul (if j = skipIdx j i' then R.one else R.zero)
                          (rpow R (X.coord (skipIdx j i')) d)))) (rpow R s 0) =
           R.mul R.one (rpow R s (0 + d))
      rw [if_pos rfl, if_neg hjne, R.one_mul, cring_zero_mul, cring_neg_zero, cring_add_zero,
          rpow, cring_mul_one, R.one_mul, Nat.zero_add]
    · rw [if_neg heq]
      apply Quotient.sound
      have hne : skipIdx j i' ≠ skipIdx j i := fun h => heq (skipIdx_inj j h)
      show R.mul (R.add (R.mul (if skipIdx j i' = skipIdx j i then R.one else R.zero) (rpow R s d))
                        (R.neg (R.mul (if j = skipIdx j i then R.one else R.zero)
                          (rpow R (X.coord (skipIdx j i')) d)))) (rpow R s 0) =
           R.mul R.zero (rpow R s (0 + d))
      rw [if_neg hne, if_neg hjne, cring_zero_mul, cring_zero_mul, cring_neg_zero,
          cring_add_zero, cring_zero_mul, cring_zero_mul]
  have hright : ∀ u : F.Carrier, phiHom.toFun (psiHom.toFun u) = u := by
    intro u
    dsimp only [psiHom, psiFun]
    rw [finSumMod_hom phiHom N]
    funext i'
    have heval : ∀ (n : Nat) (G : Fin n → F.Carrier),
        finSumMod F n G i' = finSum LR n (fun k => G k i') := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro G
        show LR.add (finSumMod F n (fun k => G ⟨k.1, _⟩) i') (G ⟨n, _⟩ i') =
             LR.add (finSum LR n (fun k => G ⟨k.1, _⟩ i')) (G ⟨n, _⟩ i')
        rw [ih]
    rw [heval]
    rw [finSum_single LR N i'.1 i'.2]
    · rw [phiHom.map_smul]
      show LR.mul (u i') (phiHom.toFun (basisImg i') i') = u i'
      rw [hphi_basis, if_pos rfl, cring_mul_one]
    · intro k hk
      rw [phiHom.map_smul]
      show LR.mul (u k) (phiHom.toFun (basisImg k) i') = LR.zero
      have hne : i' ≠ k := fun h => hk (congrArg Fin.val h).symm
      rw [hphi_basis, if_neg hne, cring_mul_zero]
  have hleft : ∀ x : LQ.Carrier, psiHom.toFun (phiHom.toFun x) = x := by
    intro x
    refine Quotient.inductionOn x (fun p => ?_)
    rcases p with ⟨q, m0⟩
    refine Quotient.inductionOn q (fun v => ?_)
    have hsum_vec : ∀ (k : Nat) (hk : k ≤ N) (c : Fin N → R.Carrier) (m : Nat),
        finSumMod LQ k
          (fun i => LQ.smul (Quotient.mk (locRingSetoid R X.isDomain s hj) (c ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, m))
                            (basisImg ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) =
        Quotient.mk (locModSetoid R X.isDomain s hj Q htf)
          (Quotient.mk (eulerSetoid X d)
            (fun q => finSum R k (fun i =>
              stdBasis R (skipIdx j ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) (c ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) q)), m) := by
      intro k
      induction k with
      | zero =>
        intro _ _ m
        apply Quotient.sound
        show Q.smul (rpow R s m) Q.zero = Q.smul (rpow R s 0) (Quotient.mk (eulerSetoid X d) (fun _ => R.zero))
        exact Eq.trans (rmod_smul_zero Q (rpow R s m)) (Q.one_smul Q.zero).symm
      | succ k ih =>
        intro hk c m
        show LQ.add (finSumMod LQ k _)
                    (LQ.smul (Quotient.mk (locRingSetoid R X.isDomain s hj) (c ⟨k, hk⟩, m))
                             (basisImg ⟨k, hk⟩)) = _
        rw [ih (Nat.le_of_succ_le hk) c m]
        apply Quotient.sound
        show Q.smul (rpow R s m)
               (Q.add (Q.smul (rpow R s (m + 0))
                        (Quotient.mk (eulerSetoid X d)
                          (fun q => finSum R k (fun i => stdBasis R (skipIdx j ⟨i.1, _⟩) (c ⟨i.1, _⟩) q))))
                      (Q.smul (rpow R s m)
                        (Q.smul (c ⟨k, hk⟩) (Quotient.mk (eulerSetoid X d) (stdBasis R (skipIdx j ⟨k, hk⟩) R.one))))) =
             Q.smul (rpow R s (m + (m + 0)))
               (Quotient.mk (eulerSetoid X d)
                 (fun q => R.add (finSum R k (fun i => stdBasis R (skipIdx j ⟨i.1, _⟩) (c ⟨i.1, _⟩) q))
                                 (stdBasis R (skipIdx j ⟨k, hk⟩) (c ⟨k, hk⟩) q)))
        have h1 : rpow R s (m + 0) = rpow R s m := congrArg (rpow R s) (Nat.add_zero m)
        have h2 : rpow R s (m + (m + 0)) = R.mul (rpow R s m) (rpow R s m) :=
          Eq.trans (congrArg (rpow R s) (congrArg (m + ·) (Nat.add_zero m))) (rpow_add_p R s m m)
        refine Eq.trans ?_ (Eq.trans (Q.mul_smul (rpow R s m) (rpow R s m) _).symm
          (congrArg (fun r => Q.smul r _) h2.symm))
        apply congrArg (Q.smul (rpow R s m))
        refine Eq.trans (congrArg (fun r => Q.add (Q.smul r _) _) h1) ?_
        refine Eq.trans (Q.smul_add (rpow R s m) _ _).symm ?_
        apply congrArg (Q.smul (rpow R s m))
        apply congrArg (Quotient.mk (eulerSetoid X d))
        funext q
        show R.add (finSum R k _) (R.mul (c ⟨k, hk⟩) (if q = skipIdx j ⟨k, hk⟩ then R.one else R.zero)) =
             R.add (finSum R k _) (if q = skipIdx j ⟨k, hk⟩ then c ⟨k, hk⟩ else R.zero)
        congr 1
        by_cases hq : q = skipIdx j ⟨k, hk⟩
        · rw [if_pos hq, if_pos hq, cring_mul_one]
        · rw [if_neg hq, if_neg hq, cring_mul_zero]
    change finSumMod LQ N
             (fun i => LQ.smul (Quotient.mk (locRingSetoid R X.isDomain s hj) (detCoord v i, m0 + d)) (basisImg i)) =
           Quotient.mk (locModSetoid R X.isDomain s hj Q htf) (Quotient.mk (eulerSetoid X d) v, m0)
    rw [hsum_vec N (Nat.le_refl N) (detCoord v) (m0 + d)]
    apply Quotient.sound
    show Q.smul (rpow R s m0)
           (Quotient.mk (eulerSetoid X d)
             (fun q => finSum R N (fun i => stdBasis R (skipIdx j i) (detCoord v i) q))) =
         Q.smul (rpow R s (m0 + d)) (Quotient.mk (eulerSetoid X d) v)
    refine Eq.trans ?_ (Eq.trans (Q.mul_smul (rpow R s m0) (rpow R s d) (Quotient.mk (eulerSetoid X d) v)).symm
      (congrArg (fun r => Q.smul r (Quotient.mk (eulerSetoid X d) v)) (rpow_add_p R s m0 d).symm))
    apply congrArg (Q.smul (rpow R s m0))
    apply Quotient.sound
    intro q₁ q₂
    have heval_q : ∀ q : Fin (N + 1),
        finSum R N (fun i => stdBasis R (skipIdx j i) (detCoord v i) q) =
        R.add (R.mul (v q) (rpow R s d)) (R.neg (R.mul (v j) (rpow R (X.coord q) d))) := by
      intro q
      by_cases hqj : q = j
      · rw [hqj, cring_add_right_neg]
        apply finSum_zero
        intro i
        dsimp only [stdBasis]
        rw [if_neg (Ne.symm (skipIdx_ne j i))]
      · obtain ⟨i₀, hi₀⟩ := skipIdx_surj j q hqj
        rw [finSum_single R N i₀.1 i₀.2]
        · dsimp only [stdBasis, detCoord]
          rw [if_pos hi₀.symm, hi₀]
        · intro i hi
          dsimp only [stdBasis]
          have hne : q ≠ skipIdx j i := fun h => hi (congrArg Fin.val (skipIdx_inj j (hi₀.trans h))).symm
          rw [if_neg hne]
    dsimp only [eulerRel, eulerSatProp]
    rw [heval_q q₁, heval_q q₂]
    have hsimp : ∀ q : Fin (N + 1),
        R.add (R.add (R.mul (v q) (rpow R s d)) (R.neg (R.mul (v j) (rpow R (X.coord q) d))))
              (R.neg (R.mul (rpow R s d) (v q))) =
        R.neg (R.mul (v j) (rpow R (X.coord q) d)) := fun q => by
      rw [R.mul_comm (rpow R s d) (v q), R.add_comm (R.mul (v q) (rpow R s d)),
          R.add_assoc, cring_add_right_neg, cring_add_zero]
    rw [hsimp q₁, hsimp q₂, cring_neg_mul, cring_neg_mul, R.mul_assoc, R.mul_assoc,
        R.mul_comm (rpow R (X.coord q₁) d) (rpow R (X.coord q₂) d)]
  exact ⟨⟨phiHom, psiHom, hleft, hright⟩⟩

/-! ## Section 5: Concrete $\mathbb{P}^N$ Koszul instantiation ($N \ge 2$) -/

private theorem projSpace_hyperplane_degOne (N : Nat) :
    IsDegOne (projSpaceChowRing N) (hyperplaneClass N) := by
  intro i hi
  funext m
  show (if m.1 = i then (if m.1 = 1 then (1 : Int) else 0) else 0) = 0
  by_cases hmi : m.1 = i
  · have hm1 : m.1 ≠ 1 := by omega
    rw [if_pos hmi, if_neg hm1]
  · rw [if_neg hmi]

private theorem projSpace_koszul_chern (N : Nat) (hN : 2 ≤ N) :
    let A := projSpaceChowRing N
    let h := hyperplaneClass N
    let resI : List (List Nat) := [[1, 1], [2]]
    let resM : List (List Nat) :=
      directSumRes [[2]] (listDirectSumRes [eulerRes N 1, eulerRes N 1])
    let h2 := A.ring.mul h h
    A.proj 1 (resChern A h resI) = A.ring.zero ∧
    A.proj 2 (resChern A h resI) = h2 ∧
    A.proj 1 (resChern A h resM) = A.ring.zero ∧
    A.proj 2 (resChern A h resM) = A.ring.neg h2 := by
  intro A h resI resM h2
  have hh : IsDegOne A h := projSpace_hyperplane_degOne N
  have h1_lt : 1 < N + 1 := by omega
  have h2_lt : 2 < N + 1 := by omega
  have hh_val : ∀ m : Fin (N + 1), h m = if m.1 = 1 then 1 else 0 := fun _ => rfl
  have ht1_val : ∀ m : Fin (N + 1),
      twistChern A h 1 m = if m.1 = 0 then 1 else if m.1 = 1 then -1 else 0 := by
    intro m
    show (if m.1 = 0 then (1 : Int) else 0) + -((0 : Int) + (if m.1 = 1 then 1 else 0)) = _
    by_cases h0 : m.1 = 0
    · simp only [h0, ite_true, show ¬(0 = 1) by omega, ite_false]; omega
    · by_cases h1 : m.1 = 1
      · simp only [h1, show ¬(1 = 0) by omega, ite_false, ite_true]; omega
      · simp only [if_neg h0, if_neg h1]; omega
  have ht2_val : ∀ m : Fin (N + 1),
      twistChern A h 2 m = if m.1 = 0 then 1 else if m.1 = 1 then -2 else 0 := by
    intro m
    show (if m.1 = 0 then (1 : Int) else 0) + -(((0 : Int) + (if m.1 = 1 then 1 else 0)) + (if m.1 = 1 then 1 else 0)) = _
    by_cases h0 : m.1 = 0
    · simp only [h0, ite_true, show ¬(0 = 1) by omega, ite_false]; omega
    · by_cases h1 : m.1 = 1
      · simp only [h1, show ¬(1 = 0) by omega, ite_false, ite_true]; omega
      · simp only [if_neg h0, if_neg h1]; omega
  have hh2_val : ∀ m : Fin (N + 1), h2 m = if m.1 = 2 then 1 else 0 := by
    intro m
    show finSumInt (m.1 + 1) (fun j => (if j.1 = 1 then (1 : Int) else 0) *
                                       (if m.1 - j.1 = 1 then 1 else 0)) = _
    by_cases hm2 : m.1 = 2
    · rw [if_pos hm2]
      have h1lt : 1 < m.1 + 1 := by omega
      have hsub : m.1 - 1 = 1 := by omega
      have hsum : finSumInt (m.1 + 1) (fun j => (if j.1 = 1 then (1 : Int) else 0) *
                                                (if m.1 - j.1 = 1 then 1 else 0)) = 1 := by
        have hsing : ∀ (n k : Nat) (hk : k < n) (g : Fin n → Int),
            (∀ j : Fin n, j.1 ≠ k → g j = 0) → finSumInt n g = g ⟨k, hk⟩ := by
          intro n
          induction n with
          | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
          | succ n ih =>
            intro k hk g hg
            show finSumInt n (fun j => g ⟨j.1, _⟩) + g ⟨n, _⟩ = g ⟨k, hk⟩
            by_cases hkn : k = n
            · subst hkn
              have hz : ∀ (r : Nat) (f : Fin r → Int), (∀ j, f j = 0) → finSumInt r f = 0 := by
                intro r; induction r with
                | zero => intro _ _; rfl
                | succ r ihr => intro f hf; show finSumInt r _ + f ⟨r, _⟩ = 0; rw [ihr _ (fun j => hf _), hf]; rfl
              rw [hz k _ (fun j => hg ⟨j.1, _⟩ (Nat.ne_of_lt j.2)), Int.zero_add]
            · rw [hg ⟨n, _⟩ (Ne.symm hkn), Int.add_zero]
              exact ih k (by omega) _ (fun j hj => hg ⟨j.1, _⟩ hj)
        rw [hsing (m.1 + 1) 1 h1lt]
        · simp only [ite_true, hsub]; rfl
        · intro j hj; simp only [if_neg hj, Int.zero_mul]
      exact hsum
    · rw [if_neg hm2]
      have hz : ∀ (r : Nat) (f : Fin r → Int), (∀ j, f j = 0) → finSumInt r f = 0 := by
        intro r; induction r with
        | zero => intro _ _; rfl
        | succ r ihr => intro f hf; show finSumInt r _ + f ⟨r, _⟩ = 0; rw [ihr _ (fun j => hf _), hf]; rfl
      apply hz
      intro j
      by_cases hj1 : j.1 = 1
      · have hne : m.1 - j.1 ≠ 1 := by omega
        simp only [if_neg hne, Int.mul_zero]
      · simp only [if_neg hj1, Int.zero_mul]
  -- Compute resI = (1 - h)^2 * (1 - 2h)^{-1} at degrees 0, 1, 2
  have hresI_eq : resChern A h resI =
      A.ring.mul (A.ring.mul (twistChern A h 1) (twistChern A h 1))
                 (chernInv A (twistChern A h 2)) := by
    show A.ring.mul (A.ring.mul (twistChern A h 1) (A.ring.mul (twistChern A h 1) A.ring.one))
                    (chernInv A (A.ring.mul (A.ring.mul (twistChern A h 2) A.ring.one) (chernInv A A.ring.one))) = _
    rw [chernInv_one, cring_mul_one, cring_mul_one, cring_mul_one]
  -- Instead of computing chernInv directly, verify: resI * (1 - 2h) = (1 - h)^2!
  have hmul_rel : A.ring.mul (resChern A h resI) (twistChern A h 2) =
      A.ring.mul (twistChern A h 1) (twistChern A h 1) := by
    rw [hresI_eq, A.ring.mul_assoc, A.ring.mul_comm (chernInv A (twistChern A h 2)),
        chern_mul_chernInv A _ (proj_zero_twistChern A h hh 2), cring_mul_one]
  -- Evaluate both sides at degree 0, 1, 2!
  have hc0 : resChern A h resI ⟨0, Nat.zero_lt_succ N⟩ = 1 := by
    have h0 := congrFun (proj_zero_resChern A h hh resI) ⟨0, Nat.zero_lt_succ N⟩
    exact h0
  have h1_eq : (A.ring.mul (resChern A h resI) (twistChern A h 2)) ⟨1, h1_lt⟩ =
               (A.ring.mul (twistChern A h 1) (twistChern A h 1)) ⟨1, h1_lt⟩ :=
    congrFun hmul_rel ⟨1, h1_lt⟩
  have h2_eq : (A.ring.mul (resChern A h resI) (twistChern A h 2)) ⟨2, h2_lt⟩ =
               (A.ring.mul (twistChern A h 1) (twistChern A h 1)) ⟨2, h2_lt⟩ :=
    congrFun hmul_rel ⟨2, h2_lt⟩
  have hmul1 : ∀ (f g : A.ring.Carrier),
      (A.ring.mul f g) ⟨1, h1_lt⟩ =
      f ⟨0, Nat.zero_lt_succ N⟩ * g ⟨1, h1_lt⟩ + f ⟨1, h1_lt⟩ * g ⟨0, Nat.zero_lt_succ N⟩ := by
    intro f g
    show ((0 : Int) + f ⟨0, _⟩ * g ⟨1, _⟩) + f ⟨1, _⟩ * g ⟨0, _⟩ = _
    rw [Int.zero_add]
  have hmul2 : ∀ (f g : A.ring.Carrier),
      (A.ring.mul f g) ⟨2, h2_lt⟩ =
      f ⟨0, Nat.zero_lt_succ N⟩ * g ⟨2, h2_lt⟩ +
      f ⟨1, h1_lt⟩ * g ⟨1, h1_lt⟩ +
      f ⟨2, h2_lt⟩ * g ⟨0, Nat.zero_lt_succ N⟩ := by
    intro f g
    show (((0 : Int) + f ⟨0, _⟩ * g ⟨2, _⟩) + f ⟨1, _⟩ * g ⟨1, _⟩) + f ⟨2, _⟩ * g ⟨0, _⟩ = _
    rw [Int.zero_add]
  rw [hmul1, hmul1, hc0, ht2_val, ht2_val, ht1_val, ht1_val] at h1_eq
  simp only [ite_true, show ¬(1 = 0) by omega, show ¬(0 = 1) by omega, ite_false] at h1_eq
  have hc1 : resChern A h resI ⟨1, h1_lt⟩ = 0 := by omega
  rw [hmul2, hmul2, hc0, hc1, ht2_val, ht2_val, ht2_val, ht1_val, ht1_val, ht1_val] at h2_eq
  simp only [ite_true, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega,
             show ¬(1 = 0) by omega, show ¬(0 = 1) by omega, ite_false] at h2_eq
  have hc2 : resChern A h resI ⟨2, h2_lt⟩ = 1 := by omega
  have hI1 : A.proj 1 (resChern A h resI) = A.ring.zero := by
    funext m
    show (if m.1 = 1 then resChern A h resI m else 0) = 0
    by_cases hm : m.1 = 1
    · have hmeq : m = ⟨1, h1_lt⟩ := Fin.ext hm
      rw [if_pos hm, hmeq, hc1]
    · rw [if_neg hm]
  have hI2 : A.proj 2 (resChern A h resI) = h2 := by
    funext m
    show (if m.1 = 2 then resChern A h resI m else 0) = h2 m
    rw [hh2_val m]
    by_cases hm : m.1 = 2
    · have hmeq : m = ⟨2, h2_lt⟩ := Fin.ext hm
      rw [if_pos hm, if_pos hm, hmeq, hc2]
    · rw [if_neg hm, if_neg hm]
  -- Now resChern A h resM = chernInv A (resChern A h resI)!
  have hM_inv : resChern A h resM = chernInv A (resChern A h resI) := by
    apply chernInv_unique A (resChern A h resI) (resChern A h resM) (proj_zero_resChern A h hh resI)
    dsimp only [resM, resI]
    rw [resChern_directSumRes A h hh]
    have hE : resChern A h (listDirectSumRes [eulerRes N 1, eulerRes N 1]) =
        resChern A h (listDirectSumRes ([1, 1].map (eulerRes N))) := rfl
    rw [hE]
    show A.ring.mul (A.ring.mul (sumTwistChern A h [1, 1]) (chernInv A (resChern A h [[2]])))
           (A.ring.mul (resChern A h [[2]]) (resChern A h (listDirectSumRes ([1, 1].map (eulerRes N))))) =
         A.ring.one
    calc A.ring.mul (A.ring.mul (sumTwistChern A h [1, 1]) (chernInv A (resChern A h [[2]])))
           (A.ring.mul (resChern A h [[2]]) (resChern A h (listDirectSumRes ([1, 1].map (eulerRes N)))))
        = A.ring.mul (A.ring.mul (resChern A h (listDirectSumRes ([1, 1].map (eulerRes N))))
                                 (sumTwistChern A h [1, 1]))
                     (A.ring.mul (resChern A h [[2]]) (chernInv A (resChern A h [[2]]))) := by
            let a := sumTwistChern A h [1, 1]
            let b := chernInv A (resChern A h [[2]])
            let c := resChern A h [[2]]
            let e := resChern A h (listDirectSumRes ([1, 1].map (eulerRes N)))
            calc A.ring.mul (A.ring.mul a b) (A.ring.mul c e)
                = A.ring.mul a (A.ring.mul b (A.ring.mul c e)) := A.ring.mul_assoc a b _
              _ = A.ring.mul a (A.ring.mul (A.ring.mul b c) e) := by rw [← A.ring.mul_assoc b c e]
              _ = A.ring.mul a (A.ring.mul e (A.ring.mul b c)) := by rw [A.ring.mul_comm (A.ring.mul b c) e]
              _ = A.ring.mul (A.ring.mul a e) (A.ring.mul b c) := (A.ring.mul_assoc a e _).symm
              _ = A.ring.mul (A.ring.mul e a) (A.ring.mul c b) := by rw [A.ring.mul_comm a e, A.ring.mul_comm b c]
      _ = A.ring.mul A.ring.one A.ring.one := by
            rw [resChern_listDirectSumRes_euler A h hh N [1, 1],
                chern_mul_chernInv A _ (proj_zero_resChern A h hh [[2]])]
      _ = A.ring.one := A.ring.one_mul A.ring.one
  have hlead := chernInv_leading A (resChern A h resI) 2 (by omega) hN (fun i hi1 hi2 => by
    have hi : i = 1 := by omega
    subst hi; exact hI1)
  refine ⟨hI1, hI2, ?_, ?_⟩
  · rw [hM_inv]; exact hlead.1 1 (by omega) (by omega)
  · rw [hM_inv, hlead.2, hI2]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_345818.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Euler/Veronese locally free torsion-free inverse of O_X(-d)
    intro N X d
    have htf := eulerQuotMod_isTorsionFree X d
    refine ⟨htf, ?_, ?_⟩
    · intro j hj
      exact euler_loc_iso X d htf j hj
    · intro D A h hh
      exact resChern_eulerRes A h hh N d
  · -- Part 2: Universal existence of opposite-sign torsion-free sheaf
    intro N D X A h I ds rest pi k n z hh hk1 hkD hvan hkval
    let M : RMod X.ring := directSum X.ring (kerMod X.ring pi) (listDirectSum X.ring (ds.map (eulerQuotMod X)))
    let resM : List (List Nat) := directSumRes rest (listDirectSumRes (ds.map (eulerRes N)))
    have htfM : IsTorsionFree X.ring M := by
      apply directSum_isTorsionFree X.ring
      · exact kerMod_isTorsionFree X.ring pi (freeMod_isTorsionFree X.ring X.isDomain ds.length)
      · apply listDirectSum_isTorsionFree X.ring X.isDomain
        intro Q hQ
        have hmem : ∀ (l : List Nat) (Q' : RMod X.ring),
            Q' ∈ l.map (eulerQuotMod X) → IsTorsionFree X.ring Q' := by
          intro l
          induction l with
          | nil => intro Q' h'; cases h'
          | cons d' ds' ih =>
            intro Q' h'
            cases h' with
            | head => exact eulerQuotMod_isTorsionFree X d'
            | tail _ ht => exact ih Q' ht
        exact hmem ds Q hQ
    have hprod : A.ring.mul (resChern A h resM) (resChern A h (ds :: rest)) = A.ring.one := by
      dsimp only [resM]
      rw [resChern_directSumRes A h hh]
      show A.ring.mul (A.ring.mul (resChern A h rest)
                        (resChern A h (listDirectSumRes (ds.map (eulerRes N)))))
                      (A.ring.mul (sumTwistChern A h ds) (chernInv A (resChern A h rest))) = A.ring.one
      calc A.ring.mul (A.ring.mul (resChern A h rest)
                        (resChern A h (listDirectSumRes (ds.map (eulerRes N)))))
                      (A.ring.mul (sumTwistChern A h ds) (chernInv A (resChern A h rest)))
          = A.ring.mul (A.ring.mul (resChern A h rest) (chernInv A (resChern A h rest)))
                       (A.ring.mul (resChern A h (listDirectSumRes (ds.map (eulerRes N))))
                                   (sumTwistChern A h ds)) := by
              rw [A.ring.mul_assoc,
                  A.ring.mul_comm (sumTwistChern A h ds) (chernInv A (resChern A h rest)),
                  ← A.ring.mul_assoc (resChern A h (listDirectSumRes _)),
                  A.ring.mul_comm (resChern A h (listDirectSumRes _)) (chernInv A (resChern A h rest)),
                  A.ring.mul_assoc (chernInv A (resChern A h rest)),
                  ← A.ring.mul_assoc (resChern A h rest)]
        _ = A.ring.mul A.ring.one A.ring.one := by
              rw [chern_mul_chernInv A _ (proj_zero_resChern A h hh rest),
                  resChern_listDirectSumRes_euler A h hh N ds]
        _ = A.ring.one := A.ring.one_mul A.ring.one
    have hresM_eq : resChern A h resM = chernInv A (resChern A h (ds :: rest)) := by
      apply chernInv_unique A (resChern A h (ds :: rest)) (resChern A h resM)
        (proj_zero_resChern A h hh (ds :: rest))
      rw [A.ring.mul_comm]; exact hprod
    have hlead := chernInv_leading A (resChern A h (ds :: rest)) k hk1 hkD hvan
    refine ⟨M, resM, htfM, rfl, hprod, ?_, ?_⟩
    · intro i hi1 hik
      rw [hresM_eq]; exact hlead.1 i hi1 hik
    · rw [hresM_eq, hlead.2, hkval, intSmul_neg]
  · -- Part 3: General Chern series inversion
    intro D A c hc0
    refine ⟨⟨chern_mul_chernInv A c hc0, fun b hcb => chernInv_unique A c b hc0 hcb⟩, ?_⟩
    intro k hk1 hkD hvan
    exact chernInv_leading A c k hk1 hkD hvan
  · -- Part 4: Concrete P^N Koszul instantiation
    intro N hN
    exact projSpace_koszul_chern N hN
