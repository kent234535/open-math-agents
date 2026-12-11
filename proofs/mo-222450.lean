import OMAStatements.S_mo_222450

namespace OMA.P_mo_222450

open OMA.S_mo_222450

/-! ### Part 1: Commutative Ring Helpers, `m`-Primary Criterion, and Integral Closure -/

private theorem ring_add_zero (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

private theorem ring_add_right_neg (R : CRing) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm]; exact R.add_left_neg a

private theorem ring_mul_one (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

private theorem ring_right_distrib (R : CRing) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CRing) (c : R.carrier) : R.mul c R.zero = R.zero := by
  have hEq : R.add (R.mul c R.zero) (R.mul c R.zero) = R.mul c R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have hAdd := congrArg (R.add (R.neg (R.mul c R.zero))) hEq
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at hAdd
  exact hAdd

private theorem ring_zero_mul (R : CRing) (c : R.carrier) : R.mul R.zero c = R.zero := by
  rw [R.mul_comm]; exact ring_mul_zero R c

private theorem ring_neg_eq_neg_one_mul (R : CRing) (a : R.carrier) :
    R.neg a = R.mul (R.neg R.one) a := by
  have hSum : R.add (R.mul (R.neg R.one) a) a = R.zero := by
    have h1 : R.add (R.mul (R.neg R.one) a) (R.mul R.one a) = R.zero := by
      rw [← ring_right_distrib, R.add_left_neg, ring_zero_mul]
    rw [R.one_mul] at h1
    exact h1
  have hAdd := congrArg (fun z => R.add z (R.neg a)) hSum
  rw [R.add_assoc, ring_add_right_neg, ring_add_zero, R.zero_add] at hAdd
  exact hAdd.symm

private theorem ideal_neg_mem {R : CRing} (J : Ideal R) {a : R.carrier} (ha : J.mem a) :
    J.mem (R.neg a) := by
  rw [ring_neg_eq_neg_one_mul]
  exact J.mul_mem (R.neg R.one) ha

private theorem ringPow_add (R : CRing) (x : R.carrier) (m n : Nat) :
    ringPow R x (m + n) = R.mul (ringPow R x m) (ringPow R x n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    change ringPow R x n = R.mul R.one (ringPow R x n)
    rw [R.one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    change R.mul x (ringPow R x (m + n)) = R.mul (R.mul x (ringPow R x m)) (ringPow R x n)
    rw [ih, R.mul_assoc]

private theorem ringPow_mul (R : CRing) (x : R.carrier) (a k : Nat) :
    ringPow R (ringPow R x a) k = ringPow R x (a * k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero]
    rfl
  | succ k ih =>
    change R.mul (ringPow R x a) (ringPow R (ringPow R x a) k) = ringPow R x (a * (k + 1))
    rw [Nat.mul_succ, Nat.add_comm (a * k) a, ih, ringPow_add]

/-- Binomial-style expansion: if `v * s + m0 = 1`, then for every `a`, `∃ t, v * t + m0^a = 1`. -/
private theorem comaximal_pow (R : CRing) (v s m0 : R.carrier)
    (h : R.add (R.mul v s) m0 = R.one) (a : Nat) :
    ∃ t : R.carrier, R.add (R.mul v t) (ringPow R m0 a) = R.one := by
  induction a with
  | zero =>
    exact ⟨R.zero, by change R.add (R.mul v R.zero) R.one = R.one; rw [ring_mul_zero, R.zero_add]⟩
  | succ n ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨R.add t (R.mul s (ringPow R m0 n)), ?_⟩
    change R.add (R.mul v (R.add t (R.mul s (ringPow R m0 n)))) (R.mul m0 (ringPow R m0 n)) = R.one
    rw [R.left_distrib, R.add_assoc, ← R.mul_assoc, ← ring_right_distrib, h, R.one_mul, ht]

/-- If `m` is maximal and `r^k ∈ m`, then `r ∈ m`. -/
private theorem maximal_mem_of_pow_mem {R : CRing} {m : Ideal R} (hm : IsMaximalIdeal R m)
    {r : R.carrier} {k : Nat} (hk : m.mem (ringPow R r k)) : m.mem r := by
  apply Classical.byContradiction
  intro hnr
  rcases hm.comaximal r hnr with ⟨s, m0, hm0, hEq⟩
  have hOne : m.mem R.one := by
    induction k with
    | zero => exact hk
    | succ n ih =>
      apply ih
      have hMul : m.mem (R.mul (R.add (R.mul r s) m0) (ringPow R r n)) := by
        rw [ring_right_distrib]
        apply m.add_mem
        · rw [R.mul_comm r s, R.mul_assoc]
          exact m.mul_mem s hk
        · rw [R.mul_comm]
          exact m.mul_mem (ringPow R r n) hm0
      rw [hEq, R.one_mul] at hMul
      exact hMul
  exact hm.proper hOne

/-- Part 1a: Every ideal `I` with `m^a ⊆ I ⊆ m` (`a ≥ 1`) is `m`-primary and has `Supp(R/I) = {m}`. -/
private theorem m_primary_of_sandwich (R : CRing) (m I : Ideal R) (a : Nat)
    (hm : IsMaximalIdeal R m) (_ha : 0 < a)
    (hPow : ∀ r, m.mem r → I.mem (ringPow R r a))
    (hSub : ∀ r, I.mem r → m.mem r) :
    IsPrimaryIdeal R I m ∧
    (∀ (p : Ideal R), IsPrimeIdeal R p → (∃ t, m.mem t ∧ ¬ p.mem t) → ∃ s, I.mem s ∧ ¬ p.mem s) := by
  constructor
  · refine ⟨fun h1 => hm.proper (hSub R.one h1), ?_, ?_⟩
    · intro r
      constructor
      · rintro ⟨k, hk⟩
        exact maximal_mem_of_pow_mem hm (hSub _ hk)
      · intro hr
        exact ⟨a, hPow r hr⟩
    · intro u v huv hnu
      have hv : m.mem v := by
        apply Classical.byContradiction
        intro hnv
        rcases hm.comaximal v hnv with ⟨s, m0, hm0, hEq⟩
        rcases comaximal_pow R v s m0 hEq a with ⟨t, ht⟩
        have huI : I.mem u := by
          have h1 : I.mem (R.mul (R.add (R.mul v t) (ringPow R m0 a)) u) := by
            rw [ring_right_distrib]
            apply I.add_mem
            · have hRe : R.mul (R.mul v t) u = R.mul t (R.mul u v) := by
                rw [R.mul_comm v t, R.mul_assoc, R.mul_comm v u]
              rw [hRe]
              exact I.mul_mem t huv
            · rw [R.mul_comm]
              exact I.mul_mem u (hPow m0 hm0)
          rw [ht, R.one_mul] at h1
          exact h1
        exact hnu huI
      exact ⟨a, hPow v hv⟩
  · intro p hp ⟨t, htm, htnp⟩
    refine ⟨ringPow R t a, hPow t htm, ?_⟩
    intro hta
    have hPowNot : ∀ k, p.mem (ringPow R t k) → False := by
      intro k
      induction k with
      | zero => exact hp.proper
      | succ n ih =>
        intro hn
        rcases hp.mul_or hn with ht' | hn'
        · exact htnp ht'
        · exact ih hn'
    exact hPowNot a hta

private theorem ringPow_mem_idealPow {R : CRing} {J : Ideal R} {r : R.carrier}
    (hr : J.mem r) : ∀ a : Nat, IdealPowMem R J a (ringPow R r a)
  | 0 => IdealPowMem.zero_pow R.one
  | a + 1 => IdealPowMem.mul_step hr (ringPow_mem_idealPow hr a)

private theorem idealPowMem_subset {R : CRing} {J : Ideal R} {k : Nat} (hk : 0 < k)
    {x : R.carrier} (hx : IdealPowMem R J k x) : J.mem x := by
  induction hx with
  | zero_pow _ => exact absurd hk (Nat.not_lt_zero 0)
  | zero_mem _ => exact J.zero_mem
  | add_mem _ _ iha ihb => exact J.add_mem (iha hk) (ihb hk)
  | @mul_step k' a b ha _ _ =>
    rw [R.mul_comm]
    exact J.mul_mem b ha

private theorem ideal_sumFin_mem {R : CRing} (J : Ideal R) (n : Nat) (g : Fin n → R.carrier)
    (hg : ∀ i, J.mem (g i)) : J.mem (ringSumFin R n g) := by
  induction n with
  | zero => exact J.zero_mem
  | succ n ih =>
    change J.mem (R.add (ringSumFin R n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (g ⟨n, Nat.lt_succ_self n⟩))
    exact J.add_mem (ih _ (fun i => hg _)) (hg _)

/-- Part 1b: Integral closure of `m^a` satisfies `m^a ⊆ \overline{m^a} ⊆ m`. -/
private theorem integral_closure_m_pow (R : CRing) (m : Ideal R) (a : Nat)
    (hm : IsMaximalIdeal R m) (ha : 0 < a) :
    (∀ r, IdealPowMem R m a r → IsIntegralOverIdeal R (idealPowIdeal R m a) r) ∧
    (∀ r, IsIntegralOverIdeal R (idealPowIdeal R m a) r → m.mem r) ∧
    (∀ I : Ideal R,
      (∀ r, IdealPowMem R m a r → I.mem r) →
      (∀ r, I.mem r → IsIntegralOverIdeal R (idealPowIdeal R m a) r) →
      IsPrimaryIdeal R I m) := by
  have hIn : ∀ r, IdealPowMem R m a r → IsIntegralOverIdeal R (idealPowIdeal R m a) r := by
    intro r hr
    refine ⟨1, fun _ => R.neg r, Nat.zero_lt_one, ?_, ?_⟩
    · intro i
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      rw [hi]
      have hNeg : (idealPowIdeal R m a).mem (R.neg r) := ideal_neg_mem (idealPowIdeal R m a) hr
      have h1 : IdealPowMem R (idealPowIdeal R m a) 1 (R.mul (R.neg r) R.one) :=
        IdealPowMem.mul_step hNeg (IdealPowMem.zero_pow R.one)
      rw [ring_mul_one] at h1
      exact h1
    · change R.add (R.mul r R.one) (R.add R.zero (R.mul (R.neg r) R.one)) = R.zero
      rw [ring_mul_one, ring_mul_one, R.zero_add, ring_add_right_neg]
  have hOut : ∀ r, IsIntegralOverIdeal R (idealPowIdeal R m a) r → m.mem r := by
    intro r ⟨d, c, _hd, hc, hEq⟩
    have hSumM : m.mem (ringSumFin R d (fun i => R.mul (c i) (ringPow R r (d - (i.val + 1))))) := by
      apply ideal_sumFin_mem m d
      intro i
      have hci : (idealPowIdeal R m a).mem (c i) := idealPowMem_subset (Nat.succ_pos i.val) (hc i)
      have hcm : m.mem (c i) := idealPowMem_subset ha hci
      rw [R.mul_comm]
      exact m.mul_mem _ hcm
    have hPowEq : ringPow R r d =
        R.neg (ringSumFin R d (fun i => R.mul (c i) (ringPow R r (d - (i.val + 1))))) := by
      let S := ringSumFin R d (fun i => R.mul (c i) (ringPow R r (d - (i.val + 1))))
      have hAdd := congrArg (fun z => R.add z (R.neg S)) hEq
      rw [R.add_assoc, ring_add_right_neg, ring_add_zero, R.zero_add] at hAdd
      exact hAdd
    have hPowM : m.mem (ringPow R r d) := by
      rw [hPowEq]
      exact ideal_neg_mem m hSumM
    exact maximal_mem_of_pow_mem hm hPowM
  refine ⟨hIn, hOut, ?_⟩
  intro I hLow hHigh
  exact (m_primary_of_sandwich R m I a hm ha
    (fun r hr => hLow _ (ringPow_mem_idealPow hr a))
    (fun r hr => hOut r (hHigh r hr))).1

/-! ### Part 2: Canonical Veronese `Proj` Chart Isomorphism -/

private theorem homogPowMem' {A : CRing} (S : GradedSubring A) {d : Nat} {g : A.carrier}
    (hg : S.mem d g) : ∀ k : Nat, S.mem (k * d) (ringPow A g k)
  | 0 => by
    have h0 : 0 * d = 0 := Nat.zero_mul d
    rw [h0]
    exact S.one_mem
  | k + 1 => by
    have hEq : d + k * d = (k + 1) * d := by rw [Nat.succ_mul, Nat.add_comm]
    rw [← hEq]
    exact S.mul_mem hg (homogPowMem' S hg k)

/-- Part 2a: `(S[g^{-1}])_0 ≅ (S^{(a)}[(g^a)^{-1}])_0` for any `a ≥ 1`. -/
private theorem veronese_proj_iso (A : CRing) (S : GradedSubring A) (a d : Nat)
    (g : A.carrier) (ha : 0 < a) (hg : S.mem d g) :
    ∃ hga : (veronese S a).mem d (ringPow A g a), Nonempty (HomogLocIso hg hga) := by
  have hga : (veronese S a).mem d (ringPow A g a) := by
    change S.mem (d * a) (ringPow A g a)
    rw [Nat.mul_comm d a]
    exact homogPowMem' S hg a
  have hA1 : 1 + (a - 1) = a := by
    cases a with
    | zero => exact absurd ha (Nat.not_lt_zero 0)
    | succ a' => rw [Nat.add_sub_cancel, Nat.add_comm]
  let toF : HomogFrac S d g → HomogFrac (veronese S a) d (ringPow A g a) := fun u =>
    { exp := u.exp
      num := A.mul u.num (ringPow A g (u.exp * (a - 1)))
      num_mem := by
        change S.mem ((u.exp * d) * a) (A.mul u.num (ringPow A g (u.exp * (a - 1))))
        have hDeg : u.exp * d + (u.exp * (a - 1)) * d = (u.exp * d) * a := by
          rw [← Nat.add_mul, Nat.mul_assoc u.exp d a, Nat.mul_comm d a, ← Nat.mul_assoc u.exp a d]
          congr 1
          have h1 : u.exp + u.exp * (a - 1) = u.exp * 1 + u.exp * (a - 1) := by rw [Nat.mul_one]
          rw [h1, ← Nat.mul_add, hA1]
        rw [← hDeg]
        exact S.mul_mem u.num_mem (homogPowMem' S hg (u.exp * (a - 1))) }
  let invF : HomogFrac (veronese S a) d (ringPow A g a) → HomogFrac S d g := fun v =>
    { exp := v.exp * a
      num := v.num
      num_mem := by
        have hDeg : (v.exp * a) * d = (v.exp * d) * a := by
          rw [Nat.mul_assoc, Nat.mul_comm a d, ← Nat.mul_assoc]
        rw [hDeg]
        exact v.num_mem }
  have hMulShift : ∀ (k : Nat), k * (a - 1) + k = a * k := by
    intro k
    have h1 : k * (a - 1) + k = k * (a - 1) + k * 1 := by rw [Nat.mul_one]
    rw [h1, ← Nat.mul_add, Nat.add_comm (a - 1) 1, hA1, Nat.mul_comm]
  refine ⟨hga, ⟨{
    toFun := toF
    invFun := invF
    toFun_congr := fun {u v} ⟨m, hm⟩ => by
      refine ⟨m, ?_⟩
      change A.mul (ringPow A (ringPow A g a) m)
          (A.mul (A.mul u.num (ringPow A g (u.exp * (a - 1)))) (ringPow A (ringPow A g a) v.exp)) =
        A.mul (ringPow A (ringPow A g a) m)
          (A.mul (A.mul v.num (ringPow A g (v.exp * (a - 1)))) (ringPow A (ringPow A g a) u.exp))
      rw [ringPow_mul, ringPow_mul, ringPow_mul]
      have hRearr : ∀ (x : A.carrier) (k1 k2 : Nat),
          A.mul (ringPow A g (a * m)) (A.mul (A.mul x (ringPow A g (k1 * (a - 1)))) (ringPow A g (a * k2))) =
          A.mul (ringPow A g (m * (a - 1) + (k1 + k2) * (a - 1)))
            (A.mul (ringPow A g m) (A.mul x (ringPow A g k2))) := by
        intro x k1 k2
        rw [A.mul_assoc x, ← ringPow_add, A.mul_comm x, ← A.mul_assoc, ← ringPow_add]
        rw [A.mul_comm x (ringPow A g k2), ← A.mul_assoc (ringPow A g m), ← ringPow_add,
            ← A.mul_assoc (ringPow A g _), ← ringPow_add]
        congr 1
        congr 1
        have hE1 : a * m = m * (a - 1) + m := (hMulShift m).symm
        have hE2 : a * k2 = k2 * (a - 1) + k2 := (hMulShift k2).symm
        rw [hE1, hE2, Nat.add_mul k1 k2 (a - 1)]
        rw [Nat.add_assoc (m * (a - 1)) m, Nat.add_assoc (m * (a - 1)) (k1 * (a - 1) + k2 * (a - 1))]
        congr 1
        rw [Nat.add_comm m (k1 * (a - 1) + (k2 * (a - 1) + k2)),
            Nat.add_assoc (k1 * (a - 1)), Nat.add_assoc (k2 * (a - 1)) k2 m,
            Nat.add_comm k2 m, ← Nat.add_assoc (k1 * (a - 1)) (k2 * (a - 1))]
      rw [hRearr u.num u.exp v.exp, hRearr v.num v.exp u.exp, Nat.add_comm v.exp u.exp, hm]
    invFun_congr := fun {u v} ⟨m, hm⟩ => by
      refine ⟨a * m, ?_⟩
      change A.mul (ringPow A g (a * m)) (A.mul u.num (ringPow A g (v.exp * a))) =
        A.mul (ringPow A g (a * m)) (A.mul v.num (ringPow A g (u.exp * a)))
      rw [Nat.mul_comm v.exp a, Nat.mul_comm u.exp a, ← ringPow_mul, ← ringPow_mul, ← ringPow_mul]
      exact hm
    map_zero := ⟨0, by
      change A.mul A.one (A.mul (A.mul A.zero (ringPow A g (0 * (a - 1)))) A.one) =
        A.mul A.one (A.mul A.zero A.one)
      rw [ring_zero_mul]⟩
    map_one := ⟨0, by
      change A.mul A.one (A.mul (A.mul A.one (ringPow A g (0 * (a - 1)))) A.one) =
        A.mul A.one (A.mul A.one A.one)
      rw [Nat.zero_mul]
      change A.mul A.one (A.mul (A.mul A.one A.one) A.one) = A.mul A.one (A.mul A.one A.one)
      rw [A.one_mul, A.one_mul]⟩
    map_add := fun u v => ⟨0, by
      change A.mul A.one
          (A.mul (A.mul (A.add (A.mul u.num (ringPow A g v.exp)) (A.mul v.num (ringPow A g u.exp)))
                        (ringPow A g ((u.exp + v.exp) * (a - 1))))
                 (ringPow A (ringPow A g a) (u.exp + v.exp))) =
        A.mul A.one
          (A.mul (A.add (A.mul (A.mul u.num (ringPow A g (u.exp * (a - 1)))) (ringPow A (ringPow A g a) v.exp))
                        (A.mul (A.mul v.num (ringPow A g (v.exp * (a - 1)))) (ringPow A (ringPow A g a) u.exp)))
                 (ringPow A (ringPow A g a) (u.exp + v.exp)))
      congr 1; congr 1
      rw [ring_right_distrib, Nat.add_mul, ringPow_add, ringPow_mul, ringPow_mul]
      have hTerm : ∀ (x : A.carrier) (k1 k2 : Nat),
          A.mul (A.mul x (ringPow A g k2)) (A.mul (ringPow A g (k1 * (a - 1))) (ringPow A g (k2 * (a - 1)))) =
          A.mul (A.mul x (ringPow A g (k1 * (a - 1)))) (ringPow A g (a * k2)) := by
        intro x k1 k2
        rw [A.mul_assoc x, ← A.mul_assoc (ringPow A g k2),
            A.mul_comm (ringPow A g k2) (ringPow A g (k1 * (a - 1))),
            A.mul_assoc (ringPow A g (k1 * (a - 1))), ← ringPow_add,
            Nat.add_comm k2 (k2 * (a - 1)), hMulShift k2, ← A.mul_assoc]
      rw [hTerm u.num u.exp v.exp]
      congr 1
      rw [A.mul_comm (ringPow A g (u.exp * (a - 1))) (ringPow A g (v.exp * (a - 1)))]
      exact hTerm v.num v.exp u.exp⟩
    map_mul := fun u v => ⟨0, by
      change A.mul A.one
          (A.mul (A.mul (A.mul u.num v.num) (ringPow A g ((u.exp + v.exp) * (a - 1))))
                 (ringPow A (ringPow A g a) (u.exp + v.exp))) =
        A.mul A.one
          (A.mul (A.mul (A.mul u.num (ringPow A g (u.exp * (a - 1))))
                        (A.mul v.num (ringPow A g (v.exp * (a - 1)))))
                 (ringPow A (ringPow A g a) (u.exp + v.exp)))
      congr 1; congr 1
      rw [Nat.add_mul, ringPow_add]
      rw [A.mul_assoc u.num, ← A.mul_assoc v.num,
          A.mul_comm v.num (ringPow A g (u.exp * (a - 1))),
          A.mul_assoc (ringPow A g (u.exp * (a - 1))), ← A.mul_assoc u.num]⟩
    left_inv := fun u => ⟨0, by
      change A.mul A.one (A.mul (A.mul u.num (ringPow A g (u.exp * (a - 1)))) (ringPow A g u.exp)) =
        A.mul A.one (A.mul u.num (ringPow A g (u.exp * a)))
      rw [A.mul_assoc, ← ringPow_add, hMulShift u.exp, Nat.mul_comm]⟩
    right_inv := fun v => ⟨0, by
      change A.mul A.one
          (A.mul (A.mul v.num (ringPow A g ((v.exp * a) * (a - 1)))) (ringPow A (ringPow A g a) v.exp)) =
        A.mul A.one (A.mul v.num (ringPow A (ringPow A g a) (v.exp * a)))
      rw [ringPow_mul, ringPow_mul, A.mul_assoc, ← ringPow_add]
      congr 1; congr 1; congr 1
      have hE := hMulShift (v.exp * a)
      rw [Nat.mul_comm v.exp a] at hE ⊢
      exact hE⟩ }⟩⟩

/-- Part 2b: Transport the Veronese chart isomorphism to `T = Rees(I)` when `S^{(a)} = T`. -/
private theorem blowup_along_I_iso_normalized_blowup (A : CRing) (S T : GradedSubring A)
    (a d : Nat) (g : A.carrier) (ha : 0 < a) (hg : S.mem d g)
    (hGen : VeroneseGeneratedInDegOne S T a) :
    ∃ hga : T.mem d (ringPow A g a), Nonempty (HomogLocIso hg hga) := by
  rcases veronese_proj_iso A S a d g ha hg with ⟨hgaV, ⟨iso⟩⟩
  have hgaT : T.mem d (ringPow A g a) := (hGen d (ringPow A g a)).mp hgaV
  let castTo : HomogFrac (veronese S a) d (ringPow A g a) → HomogFrac T d (ringPow A g a) :=
    fun u => ⟨u.exp, u.num, (hGen (u.exp * d) u.num).mp u.num_mem⟩
  let castFrom : HomogFrac T d (ringPow A g a) → HomogFrac (veronese S a) d (ringPow A g a) :=
    fun v => ⟨v.exp, v.num, (hGen (v.exp * d) v.num).mpr v.num_mem⟩
  refine ⟨hgaT, ⟨{
    toFun := fun u => castTo (iso.toFun u)
    invFun := fun v => iso.invFun (castFrom v)
    toFun_congr := fun h => iso.toFun_congr h
    invFun_congr := fun h => iso.invFun_congr h
    map_zero := iso.map_zero
    map_one := iso.map_one
    map_add := fun u v => iso.map_add u v
    map_mul := fun u v => iso.map_mul u v
    left_inv := fun u => iso.left_inv u
    right_inv := fun v => iso.right_inv (castFrom v) }⟩⟩

/-! ### Part 3: Concrete Surface Singularity `X : z^2 = x^4 + y^4` over `F_3` -/

private theorem f3Add_zero (a : F3) : f3Add a .z0 = a := by cases a <;> rfl
private theorem f3Zero_add (a : F3) : f3Add .z0 a = a := by cases a <;> rfl
private theorem f3Add_comm (a b : F3) : f3Add a b = f3Add b a := by cases a <;> cases b <;> rfl
private theorem f3Add_assoc (a b c : F3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem f3Mul_zero (a : F3) : f3Mul a .z0 = .z0 := by cases a <;> rfl
private theorem f3Zero_mul (a : F3) : f3Mul .z0 a = .z0 := by cases a <;> rfl
private theorem f3One_mul (a : F3) : f3Mul .z1 a = a := by cases a <;> rfl
private theorem f3Mul_one (a : F3) : f3Mul a .z1 = a := by cases a <;> rfl
private theorem f3Mul_add_left (a b c : F3) :
    f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem f3SumNat_zero (N : Nat) (g : Nat → F3) (hg : ∀ r, r < N → g r = .z0) :
    f3SumNat N g = .z0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change f3Add (f3SumNat n g) (g n) = .z0
    rw [ih (fun r hr => hg r (Nat.lt_succ_of_lt hr)), hg n (Nat.lt_succ_self n)]
    rfl

private theorem f3SumNat_congr (N : Nat) (f g : Nat → F3) (h : ∀ r, r < N → f r = g r) :
    f3SumNat N f = f3SumNat N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change f3Add (f3SumNat n f) (f n) = f3Add (f3SumNat n g) (g n)
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h n (Nat.lt_succ_self n)]

private theorem f3SumNat_single (N k : Nat) (hk : k < N) (g : Nat → F3)
    (hg : ∀ r, r < N → r ≠ k → g r = .z0) : f3SumNat N g = g k := by
  induction N with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    change f3Add (f3SumNat n g) (g n) = g k
    by_cases hkn : k = n
    · subst hkn
      rw [f3SumNat_zero k g (fun r hr => hg r (Nat.lt_succ_of_lt hr) (Nat.ne_of_lt hr)), f3Zero_add]
    · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
      rw [hg n (Nat.lt_succ_self n) (fun e => hkn e.symm), f3Add_zero]
      exact ih hlt (fun r hr hne => hg r (Nat.lt_succ_of_lt hr) hne)

private theorem f3SumNat_bound_indep (M N : Nat) (hMN : M ≤ N) (g : Nat → F3)
    (hg : ∀ r, M ≤ r → r < N → g r = .z0) : f3SumNat N g = f3SumNat M g := by
  induction N with
  | zero =>
    have hM0 : M = 0 := Nat.le_zero.mp hMN
    subst hM0; rfl
  | succ n ih =>
    by_cases hEq : M = n + 1
    · subst hEq; rfl
    · have hle : M ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hMN hEq)
      change f3Add (f3SumNat n g) (g n) = f3SumNat M g
      rw [hg n hle (Nat.lt_succ_self n), f3Add_zero]
      exact ih hle (fun r hr1 hr2 => hg r hr1 (Nat.lt_succ_of_lt hr2))

private theorem f3SumNat_shift_one (N : Nat) (g : Nat → F3) (h0 : g 0 = .z0) :
    f3SumNat (N + 1) g = f3SumNat N (fun r => g (r + 1)) := by
  induction N with
  | zero =>
    change f3Add .z0 (g 0) = .z0
    rw [h0]; rfl
  | succ n ih =>
    change f3Add (f3SumNat (n + 1) g) (g (n + 1)) =
      f3Add (f3SumNat n (fun r => g (r + 1))) (g (n + 1))
    rw [ih]

private theorem p2Mul_mono_left (a b : Nat) (p : Poly2) (i j : Nat) :
    (p2Mul (p2Mono a b) p).coeff i j = if a ≤ i ∧ b ≤ j then p.coeff (i - a) (j - b) else .z0 := by
  change f3SumNat (a + b + 1) (fun u => f3SumNat (a + b + 1) (fun v =>
    if u ≤ i ∧ v ≤ j then f3Mul (if u = a ∧ v = b then .z1 else .z0) (p.coeff (i - u) (j - v)) else .z0)) = _
  have ha : a < a + b + 1 := Nat.lt_succ_of_le (Nat.le_add_right a b)
  have hb : b < a + b + 1 := Nat.lt_succ_of_le (Nat.le_add_left b a)
  rw [f3SumNat_single (a + b + 1) a ha]
  · rw [f3SumNat_single (a + b + 1) b hb]
    · by_cases hle : a ≤ i ∧ b ≤ j
      · rw [if_pos hle, if_pos hle, if_pos ⟨rfl, rfl⟩, f3One_mul]
      · rw [if_neg hle, if_neg hle]
    · intro v _ hne
      by_cases hle : a ≤ i ∧ v ≤ j
      · rw [if_pos hle, if_neg (fun h => hne h.2), f3Zero_mul]
      · exact if_neg hle
  · intro u _ hne
    apply f3SumNat_zero; intro v _
    by_cases hle : u ≤ i ∧ v ≤ j
    · rw [if_pos hle, if_neg (fun h => hne h.1), f3Zero_mul]
    · exact if_neg hle

private theorem p2Mul_const1_left (p : Poly2) (i j : Nat) :
    (p2Mul (p2Const .z1) p).coeff i j = p.coeff i j := by
  change f3SumNat 1 (fun u => f3SumNat 1 (fun v =>
    if u ≤ i ∧ v ≤ j then f3Mul (if u = 0 ∧ v = 0 then .z1 else .z0) (p.coeff (i - u) (j - v)) else .z0)) = _
  change f3Add .z0 (f3Add .z0 (if 0 ≤ i ∧ 0 ≤ j then f3Mul (if 0 = 0 ∧ 0 = 0 then .z1 else .z0) (p.coeff (i - 0) (j - 0)) else .z0)) = _
  rw [if_pos ⟨Nat.zero_le i, Nat.zero_le j⟩, if_pos ⟨rfl, rfl⟩, f3One_mul, Nat.sub_zero, Nat.sub_zero, f3Zero_add, f3Zero_add]

private theorem p2Mul_zero_left (p : Poly2) (i j : Nat) :
    (p2Mul p2Zero p).coeff i j = .z0 := by
  change f3SumNat 1 (fun u => f3SumNat 1 (fun v =>
    if u ≤ i ∧ v ≤ j then f3Mul .z0 (p.coeff (i - u) (j - v)) else .z0)) = .z0
  apply f3SumNat_zero; intro u _
  apply f3SumNat_zero; intro v _
  by_cases hle : u ≤ i ∧ v ≤ j
  · rw [if_pos hle, f3Zero_mul]
  · exact if_neg hle

private theorem p2Mul_zero_right (p : Poly2) (i j : Nat) :
    (p2Mul p p2Zero).coeff i j = .z0 := by
  change f3SumNat (p.bound + 1) (fun u => f3SumNat (p.bound + 1) (fun v =>
    if u ≤ i ∧ v ≤ j then f3Mul (p.coeff u v) .z0 else .z0)) = .z0
  apply f3SumNat_zero; intro u _
  apply f3SumNat_zero; intro v _
  by_cases hle : u ≤ i ∧ v ≤ j
  · rw [if_pos hle, f3Mul_zero]
  · exact if_neg hle

/-- Shifting the first variable by `x` on the left factor of `p2Mul` shifts the output by `x`. -/
private theorem p2Mul_shiftX_left (p q : Poly2) (i j : Nat) :
    (p2Mul (p2Mul (p2Mono 1 0) p) q).coeff i j =
      if 1 ≤ i then (p2Mul p q).coeff (i - 1) j else .z0 := by
  change f3SumNat (1 + p.bound + 1) (fun u => f3SumNat (1 + p.bound + 1) (fun v =>
    if u ≤ i ∧ v ≤ j then
      f3Mul ((p2Mul (p2Mono 1 0) p).coeff u v) (q.coeff (i - u) (j - v))
    else .z0)) = _
  have hInner : ∀ u,
      f3SumNat (1 + p.bound + 1) (fun v =>
        if u ≤ i ∧ v ≤ j then
          f3Mul ((p2Mul (p2Mono 1 0) p).coeff u v) (q.coeff (i - u) (j - v))
        else .z0) =
      f3SumNat (p.bound + 1) (fun v =>
        if u ≤ i ∧ v ≤ j then
          f3Mul ((p2Mul (p2Mono 1 0) p).coeff u v) (q.coeff (i - u) (j - v))
        else .z0) := by
    intro u
    apply f3SumNat_bound_indep (p.bound + 1) (1 + p.bound + 1)
    · rw [Nat.add_comm 1 p.bound]; exact Nat.le_succ _
    · intro v hv _
      by_cases hle : u ≤ i ∧ v ≤ j
      · rw [if_pos hle, p2Mul_mono_left]
        by_cases hu : 1 ≤ u ∧ 0 ≤ v
        · rw [if_pos hu, Nat.sub_zero, p.vanish (u - 1) v (Or.inr hv), f3Zero_mul]
        · rw [if_neg hu, f3Zero_mul]
      · exact if_neg hle
  have h1 : f3SumNat (1 + p.bound + 1) (fun u => f3SumNat (1 + p.bound + 1) (fun v =>
      if u ≤ i ∧ v ≤ j then
        f3Mul ((p2Mul (p2Mono 1 0) p).coeff u v) (q.coeff (i - u) (j - v))
      else .z0)) =
      f3SumNat ((p.bound + 1) + 1) (fun u => f3SumNat (p.bound + 1) (fun v =>
        if u ≤ i ∧ v ≤ j then
          f3Mul ((p2Mul (p2Mono 1 0) p).coeff u v) (q.coeff (i - u) (j - v))
        else .z0)) := by
    have hB : 1 + p.bound + 1 = (p.bound + 1) + 1 := by rw [Nat.add_comm 1 p.bound]
    rw [hB]
    apply f3SumNat_congr; intro u _
    rw [← hB]; exact hInner u
  rw [h1]
  have h0 : f3SumNat (p.bound + 1) (fun v =>
      if 0 ≤ i ∧ v ≤ j then
        f3Mul ((p2Mul (p2Mono 1 0) p).coeff 0 v) (q.coeff (i - 0) (j - v))
      else .z0) = .z0 := by
    apply f3SumNat_zero; intro v _
    by_cases hle : 0 ≤ i ∧ v ≤ j
    · rw [if_pos hle, p2Mul_mono_left, if_neg (fun h => Nat.not_lt_zero 0 h.1), f3Zero_mul]
    · exact if_neg hle
  rw [f3SumNat_shift_one (p.bound + 1) _ h0]
  by_cases hi : 1 ≤ i
  · rw [if_pos hi]
    change f3SumNat (p.bound + 1) (fun u => f3SumNat (p.bound + 1) (fun v =>
      if u + 1 ≤ i ∧ v ≤ j then
        f3Mul ((p2Mul (p2Mono 1 0) p).coeff (u + 1) v) (q.coeff (i - (u + 1)) (j - v))
      else .z0)) =
      f3SumNat (p.bound + 1) (fun u => f3SumNat (p.bound + 1) (fun v =>
        if u ≤ i - 1 ∧ v ≤ j then f3Mul (p.coeff u v) (q.coeff (i - 1 - u) (j - v)) else .z0))
    apply f3SumNat_congr; intro u _
    apply f3SumNat_congr; intro v _
    have hIff : (u + 1 ≤ i ∧ v ≤ j) ↔ (u ≤ i - 1 ∧ v ≤ j) := by
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Nat.le_sub_of_add_le h1, h2⟩
      · intro ⟨h1, h2⟩
        have h3 := Nat.add_le_add_right h1 1
        rw [Nat.sub_add_cancel hi] at h3
        exact ⟨h3, h2⟩
    by_cases hle : u ≤ i - 1 ∧ v ≤ j
    · rw [if_pos (hIff.mpr hle), if_pos hle, p2Mul_mono_left,
          if_pos ⟨Nat.succ_le_succ (Nat.zero_le u), Nat.zero_le v⟩,
          Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_sub, Nat.add_comm 1 u]
    · rw [if_neg (fun h => hle (hIff.mp h)), if_neg hle]
  · rw [if_neg hi]
    have hi0 : i = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi))
    subst hi0
    apply f3SumNat_zero; intro u _
    apply f3SumNat_zero; intro v _
    exact if_neg (fun h => Nat.not_lt_zero u h.1)

/-- Shifting the first variable by `x` on the right factor of `p2Mul` shifts the output by `x`. -/
private theorem p2Mul_shiftX_right (p q : Poly2) (i j : Nat) :
    (p2Mul p (p2Mul (p2Mono 1 0) q)).coeff i j =
      if 1 ≤ i then (p2Mul p q).coeff (i - 1) j else .z0 := by
  change f3SumNat (p.bound + 1) (fun u => f3SumNat (p.bound + 1) (fun v =>
    if u ≤ i ∧ v ≤ j then
      f3Mul (p.coeff u v) ((p2Mul (p2Mono 1 0) q).coeff (i - u) (j - v))
    else .z0)) = _
  by_cases hi : 1 ≤ i
  · rw [if_pos hi]
    change _ = f3SumNat (p.bound + 1) (fun u => f3SumNat (p.bound + 1) (fun v =>
      if u ≤ i - 1 ∧ v ≤ j then f3Mul (p.coeff u v) (q.coeff (i - 1 - u) (j - v)) else .z0))
    apply f3SumNat_congr; intro u _
    apply f3SumNat_congr; intro v _
    by_cases hle : u ≤ i - 1 ∧ v ≤ j
    · have hui : u ≤ i := Nat.le_trans hle.1 (Nat.sub_le i 1)
      have h1iu : 1 ≤ i - u := by
        have h3 := Nat.add_le_add_right hle.1 1
        rw [Nat.sub_add_cancel hi] at h3
        exact Nat.le_sub_of_add_le' h3
      rw [if_pos ⟨hui, hle.2⟩, if_pos hle, p2Mul_mono_left,
          if_pos ⟨h1iu, Nat.zero_le (j - v)⟩, Nat.sub_zero, Nat.sub_right_comm]
    · rw [if_neg hle]
      by_cases hle' : u ≤ i ∧ v ≤ j
      · rw [if_pos hle', p2Mul_mono_left]
        have hnot1 : ¬ (1 ≤ i - u) := by
          intro h1iu
          apply hle
          refine ⟨?_, hle'.2⟩
          have h3 := Nat.add_le_add_right h1iu u
          rw [Nat.sub_add_cancel hle'.1, Nat.add_comm] at h3
          exact Nat.le_sub_of_add_le h3
        rw [if_neg (fun h => hnot1 h.1), f3Mul_zero]
      · exact if_neg hle'
  · rw [if_neg hi]
    have hi0 : i = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi))
    subst hi0
    apply f3SumNat_zero; intro u _
    apply f3SumNat_zero; intro v _
    by_cases hle : u ≤ 0 ∧ v ≤ j
    · rw [if_pos hle, p2Mul_mono_left, Nat.zero_sub,
          if_neg (fun h => Nat.not_lt_zero 0 h.1), f3Mul_zero]
    · exact if_neg hle

private theorem discBlowup_coeff_eq (a b : Nat) :
    discBlowupChart.coeff a b = if 2 ≤ a then discNormChart.coeff (a - 2) b else .z0 := by
  change f3Add (if a = 2 ∧ b = 0 then .z1 else .z0) (if a = 2 ∧ b = 4 then .z1 else .z0) =
    if 2 ≤ a then f3Add (if a - 2 = 0 ∧ b = 0 then .z1 else .z0) (if a - 2 = 0 ∧ b = 4 then .z1 else .z0) else .z0
  by_cases ha : 2 ≤ a
  · rw [if_pos ha]
    have hIff : a = 2 ↔ a - 2 = 0 := by
      constructor
      · intro h; subst h; rfl
      · intro h
        have h1 := congrArg (· + 2) h
        rw [Nat.sub_add_cancel ha, Nat.zero_add] at h1
        exact h1
    by_cases ha2 : a = 2
    · subst ha2
      change f3Add (if 2 = 2 ∧ b = 0 then .z1 else .z0) (if 2 = 2 ∧ b = 4 then .z1 else .z0) =
        f3Add (if 0 = 0 ∧ b = 0 then .z1 else .z0) (if 0 = 0 ∧ b = 4 then .z1 else .z0)
      by_cases hb0 : b = 0
      · subst hb0; rfl
      · by_cases hb4 : b = 4
        · subst hb4; rfl
        · rw [if_neg (fun h => hb0 h.2), if_neg (fun h => hb4 h.2),
              if_neg (fun h => hb0 h.2), if_neg (fun h => hb4 h.2)]
    · have ha2' : a - 2 ≠ 0 := fun h => ha2 (hIff.mpr h)
      rw [if_neg (fun h => ha2 h.1), if_neg (fun h => ha2 h.1),
          if_neg (fun h => ha2' h.1), if_neg (fun h => ha2' h.1)]
  · rw [if_neg ha]
    have hne : a ≠ 2 := fun h => ha (h ▸ Nat.le_refl 2)
    rw [if_neg (fun h => hne h.1), if_neg (fun h => hne h.1)]
    rfl

private theorem p2Mul_discBlowup_eq' (p : Poly2) (i j : Nat) :
    (p2Mul p discBlowupChart).coeff i j =
      if 2 ≤ i then (p2Mul p discNormChart).coeff (i - 2) j else .z0 := by
  change f3SumNat (p.bound + 1) (fun u => f3SumNat (p.bound + 1) (fun v =>
    if u ≤ i ∧ v ≤ j then f3Mul (p.coeff u v) (discBlowupChart.coeff (i - u) (j - v)) else .z0)) = _
  by_cases hi : 2 ≤ i
  · rw [if_pos hi]
    change _ = f3SumNat (p.bound + 1) (fun u => f3SumNat (p.bound + 1) (fun v =>
      if u ≤ i - 2 ∧ v ≤ j then f3Mul (p.coeff u v) (discNormChart.coeff (i - 2 - u) (j - v)) else .z0))
    apply f3SumNat_congr; intro u _
    apply f3SumNat_congr; intro v _
    by_cases hle : u ≤ i - 2 ∧ v ≤ j
    · have hui : u ≤ i := Nat.le_trans hle.1 (Nat.sub_le i 2)
      have h2iu : 2 ≤ i - u := by
        have h3 := Nat.add_le_add_right hle.1 2
        rw [Nat.sub_add_cancel hi] at h3
        exact Nat.le_sub_of_add_le' h3
      rw [if_pos ⟨hui, hle.2⟩, if_pos hle, discBlowup_coeff_eq, if_pos h2iu, Nat.sub_right_comm]
    · rw [if_neg hle]
      by_cases hle' : u ≤ i ∧ v ≤ j
      · rw [if_pos hle', discBlowup_coeff_eq]
        have hnot2 : ¬ (2 ≤ i - u) := by
          intro h2iu
          apply hle
          refine ⟨?_, hle'.2⟩
          have h3 := Nat.add_le_add_right h2iu u
          rw [Nat.sub_add_cancel hle'.1, Nat.add_comm] at h3
          exact Nat.le_sub_of_add_le h3
        rw [if_neg hnot2, f3Mul_zero]
      · exact if_neg hle'
  · rw [if_neg hi]
    apply f3SumNat_zero; intro u _
    apply f3SumNat_zero; intro v _
    by_cases hle : u ≤ i ∧ v ≤ j
    · rw [if_pos hle, discBlowup_coeff_eq]
      have hnot2 : ¬ (2 ≤ i - u) := fun h => hi (Nat.le_trans h (Nat.sub_le i u))
      rw [if_neg hnot2, f3Mul_zero]
    · exact if_neg hle

/-- Helper: multiplying on the left by a polynomial shifted by `x^2` shifts the output by `x^2`. -/
private theorem p2Mul_doubleShiftX_left (p q r : Poly2) (i j : Nat) :
    (p2Mul (p2Mul (p2Mul (p2Mono 1 0) p) (p2Mul (p2Mono 1 0) q)) r).coeff i j =
      if 2 ≤ i then (p2Mul (p2Mul p q) r).coeff (i - 2) j else .z0 := by
  have hPQ : ∀ u v, (p2Mul (p2Mul (p2Mono 1 0) p) (p2Mul (p2Mono 1 0) q)).coeff u v =
      (p2Mul (p2Mono 2 0) (p2Mul p q)).coeff u v := by
    intro u v
    rw [p2Mul_shiftX_left, p2Mul_mono_left]
    by_cases hu1 : 1 ≤ u
    · rw [if_pos hu1, p2Mul_shiftX_right]
      by_cases hu2 : 2 ≤ u
      · have h1u1 : 1 ≤ u - 1 := by
          have h3 : 1 + 1 ≤ u := hu2
          exact Nat.le_sub_of_add_le h3
        rw [if_pos h1u1, if_pos ⟨hu2, Nat.zero_le v⟩, Nat.sub_zero, Nat.sub_sub]
      · have hnot1 : ¬ (1 ≤ u - 1) := by
          intro h1u1
          apply hu2
          have h3 := Nat.add_le_add_right h1u1 1
          rw [Nat.sub_add_cancel hu1] at h3
          exact h3
        rw [if_neg hnot1, if_neg (fun h => hu2 h.1)]
    · have hu2 : ¬ (2 ≤ u) := fun h => hu1 (Nat.le_trans (by decide) h)
      rw [if_neg hu1, if_neg (fun h => hu2 h.1)]
  -- Use `hPQ` to reduce `p2Mul (...) r` to `p2Mul (p2Mul (p2Mono 2 0) (p2Mul p q)) r`
  -- and evaluate directly via `f3SumNat_shift_one` twice!
  have hCongr : ∀ (f1 f2 : Poly2), Poly2Eq f1 f2 → ∀ x y, (p2Mul f1 r).coeff x y = (p2Mul f2 r).coeff x y := by
    intro f1 f2 hf x y
    let B := f1.bound + f2.bound + 1
    have hEq1 : (p2Mul f1 r).coeff x y =
        f3SumNat B (fun u => f3SumNat B (fun v =>
          if u ≤ x ∧ v ≤ y then f3Mul (f1.coeff u v) (r.coeff (x - u) (y - v)) else .z0)) := by
      change f3SumNat (f1.bound + 1) (fun u => f3SumNat (f1.bound + 1) (fun v =>
        if u ≤ x ∧ v ≤ y then f3Mul (f1.coeff u v) (r.coeff (x - u) (y - v)) else .z0)) = _
      have hle : f1.bound + 1 ≤ B := Nat.add_le_add_right (Nat.le_add_right f1.bound f2.bound) 1
      rw [f3SumNat_bound_indep (f1.bound + 1) B hle]
      · apply f3SumNat_congr; intro u _
        rw [f3SumNat_bound_indep (f1.bound + 1) B hle]
        intro v hv _
        by_cases hxy : u ≤ x ∧ v ≤ y
        · rw [if_pos hxy, f1.vanish u v (Or.inr hv), f3Zero_mul]
        · exact if_neg hxy
      · intro u hu _
        apply f3SumNat_zero; intro v _
        by_cases hxy : u ≤ x ∧ v ≤ y
        · rw [if_pos hxy, f1.vanish u v (Or.inl hu), f3Zero_mul]
        · exact if_neg hxy
    have hEq2 : (p2Mul f2 r).coeff x y =
        f3SumNat B (fun u => f3SumNat B (fun v =>
          if u ≤ x ∧ v ≤ y then f3Mul (f2.coeff u v) (r.coeff (x - u) (y - v)) else .z0)) := by
      change f3SumNat (f2.bound + 1) (fun u => f3SumNat (f2.bound + 1) (fun v =>
        if u ≤ x ∧ v ≤ y then f3Mul (f2.coeff u v) (r.coeff (x - u) (y - v)) else .z0)) = _
      have hle : f2.bound + 1 ≤ B := Nat.add_le_add_right (Nat.le_add_left f2.bound f1.bound) 1
      rw [f3SumNat_bound_indep (f2.bound + 1) B hle]
      · apply f3SumNat_congr; intro u _
        rw [f3SumNat_bound_indep (f2.bound + 1) B hle]
        intro v hv _
        by_cases hxy : u ≤ x ∧ v ≤ y
        · rw [if_pos hxy, f2.vanish u v (Or.inr hv), f3Zero_mul]
        · exact if_neg hxy
      · intro u hu _
        apply f3SumNat_zero; intro v _
        by_cases hxy : u ≤ x ∧ v ≤ y
        · rw [if_pos hxy, f2.vanish u v (Or.inl hu), f3Zero_mul]
        · exact if_neg hxy
    rw [hEq1, hEq2]
    apply f3SumNat_congr; intro u _
    apply f3SumNat_congr; intro v _
    by_cases hxy : u ≤ x ∧ v ≤ y
    · rw [if_pos hxy, if_pos hxy, hf u v]
    · rw [if_neg hxy, if_neg hxy]
  have hStep : Poly2Eq (p2Mul (p2Mono 2 0) (p2Mul p q))
      (p2Mul (p2Mono 1 0) (p2Mul (p2Mono 1 0) (p2Mul p q))) := by
    intro u v
    rw [p2Mul_mono_left, p2Mul_mono_left]
    by_cases hu2 : 2 ≤ u
    · have hu1 : 1 ≤ u := Nat.le_trans (by decide) hu2
      have h1u1 : 1 ≤ u - 1 := Nat.le_sub_of_add_le hu2
      rw [if_pos ⟨hu2, Nat.zero_le v⟩, if_pos ⟨hu1, Nat.zero_le v⟩, Nat.sub_zero,
          p2Mul_mono_left, if_pos ⟨h1u1, Nat.zero_le v⟩, Nat.sub_zero, Nat.sub_sub]
    · rw [if_neg (fun h => hu2 h.1)]
      by_cases hu1 : 1 ≤ u
      · rw [if_pos ⟨hu1, Nat.zero_le v⟩, Nat.sub_zero, p2Mul_mono_left]
        have hnot1 : ¬ (1 ≤ u - 1) := by
          intro h1u1; apply hu2
          have h3 := Nat.add_le_add_right h1u1 1
          rw [Nat.sub_add_cancel hu1] at h3; exact h3
        rw [if_neg (fun h => hnot1 h.1)]
      · rw [if_neg (fun h => hu1 h.1)]
  rw [hCongr _ _ hPQ, hCongr _ _ hStep, p2Mul_shiftX_left]
  by_cases hi1 : 1 ≤ i
  · rw [if_pos hi1, p2Mul_shiftX_left]
    by_cases hi2 : 2 ≤ i
    · have h1i1 : 1 ≤ i - 1 := Nat.le_sub_of_add_le hi2
      rw [if_pos h1i1, if_pos hi2, Nat.sub_sub]
    · have hnot1 : ¬ (1 ≤ i - 1) := by
        intro h1i1; apply hi2
        have h3 := Nat.add_le_add_right h1i1 1
        rw [Nat.sub_add_cancel hi1] at h3; exact h3
      rw [if_neg hnot1, if_neg hi2]
  · have hi2 : ¬ (2 ≤ i) := fun h => hi1 (Nat.le_trans (by decide) h)
    rw [if_neg hi1, if_neg hi2]

/-- Part 3: Concrete surface singularity `X : z^2 = x^4 + y^4` over `F_3` witnessing `Y^ν ≇ Y`. -/
private theorem surface_blowup_nonnormal_witness :
    (inMaxIdealX elemZ ∧ ¬ inMaxIdealXSq elemZ ∧ inMaxIdealX4 (qeMul elemZ elemZ)) ∧
    QuadExtEq (chartMap (qeZero discBlowupChart)) (qeZero discNormChart) ∧
    QuadExtEq (chartMap (qeOne discBlowupChart)) (qeOne discNormChart) ∧
    (∀ a b, QuadExtEq (chartMap (qeAdd a b)) (qeAdd (chartMap a) (chartMap b))) ∧
    (∀ a b, QuadExtEq (chartMap (qeMul a b)) (qeMul (chartMap a) (chartMap b))) ∧
    (∀ a b, QuadExtEq (chartMap a) (chartMap b) → QuadExtEq a b) ∧
    QuadExtEq (qeMul (chartMap chartX) normU) (chartMap chartZ1) ∧
    QuadExtEq (qeMul normU normU) (chartMap chartOnePlusY4) ∧
    (¬ ∃ a : QuadExt discBlowupChart, QuadExtEq (chartMap a) normU) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `z ∈ m_X \ m_X^2` and `z^2 ∈ m_X^4`
    refine ⟨rfl, fun h => F3.noConfusion h.2.2.2, ?_, ?_⟩
    · intro i j hij
      change f3Add ((p2Mul p2Zero p2Zero).coeff i j)
        ((p2Mul (p2Mul (p2Const .z1) (p2Const .z1)) discX).coeff i j) = .z0
      rw [p2Mul_zero_left, f3Zero_add]
      have hOne : ∀ u v, (p2Mul (p2Const .z1) (p2Const .z1)).coeff u v = (p2Const .z1).coeff u v := by
        intro u v; rw [p2Mul_const1_left]
      have hMul : (p2Mul (p2Mul (p2Const .z1) (p2Const .z1)) discX).coeff i j = discX.coeff i j := by
        change f3SumNat 1 (fun u => f3SumNat 1 (fun v =>
          if u ≤ i ∧ v ≤ j then f3Mul ((p2Mul (p2Const .z1) (p2Const .z1)).coeff u v) (discX.coeff (i - u) (j - v)) else .z0)) = _
        change f3Add .z0 (f3Add .z0 (if 0 ≤ i ∧ 0 ≤ j then
          f3Mul ((p2Mul (p2Const .z1) (p2Const .z1)).coeff 0 0) (discX.coeff (i - 0) (j - 0)) else .z0)) = _
        rw [if_pos ⟨Nat.zero_le i, Nat.zero_le j⟩, hOne 0 0, Nat.sub_zero, Nat.sub_zero]
        change f3Add .z0 (f3Add .z0 (f3Mul .z1 (discX.coeff i j))) = _
        rw [f3One_mul, f3Zero_add, f3Zero_add]
      rw [hMul]
      change f3Add (if i = 4 ∧ j = 0 then .z1 else .z0) (if i = 0 ∧ j = 4 then .z1 else .z0) = .z0
      have h1 : ¬ (i = 4 ∧ j = 0) := fun h => by
        rw [h.1, h.2] at hij; exact Nat.not_lt_of_ge (Nat.le_refl 4) hij
      have h2 : ¬ (i = 0 ∧ j = 4) := fun h => by
        rw [h.1, h.2] at hij; exact Nat.not_lt_of_ge (Nat.le_refl 4) hij
      rw [if_neg h1, if_neg h2]; rfl
    · intro i j _
      change f3Add ((p2Mul p2Zero (p2Const .z1)).coeff i j) ((p2Mul (p2Const .z1) p2Zero).coeff i j) = .z0
      rw [p2Mul_zero_left, p2Mul_zero_right]; rfl
  · -- 2. `chartMap 0 = 0`
    exact ⟨fun _ _ => rfl, fun i j => p2Mul_zero_right (p2Mono 1 0) i j⟩
  · -- 3. `chartMap 1 = 1`
    exact ⟨fun _ _ => rfl, fun i j => p2Mul_zero_right (p2Mono 1 0) i j⟩
  · -- 4. `chartMap (a + b) = chartMap a + chartMap b`
    intro a b
    refine ⟨fun _ _ => rfl, fun i j => ?_⟩
    change (p2Mul (p2Mono 1 0) (p2Add a.q b.q)).coeff i j =
      f3Add ((p2Mul (p2Mono 1 0) a.q).coeff i j) ((p2Mul (p2Mono 1 0) b.q).coeff i j)
    rw [p2Mul_mono_left, p2Mul_mono_left, p2Mul_mono_left]
    by_cases h : 1 ≤ i ∧ 0 ≤ j
    · rw [if_pos h, if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, if_neg h]; rfl
  · -- 5. `chartMap (a * b) = chartMap a * chartMap b`
    intro a b
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · change f3Add ((p2Mul a.p b.p).coeff i j) ((p2Mul (p2Mul a.q b.q) discBlowupChart).coeff i j) =
        f3Add ((p2Mul a.p b.p).coeff i j)
          ((p2Mul (p2Mul (p2Mul (p2Mono 1 0) a.q) (p2Mul (p2Mono 1 0) b.q)) discNormChart).coeff i j)
      rw [p2Mul_discBlowup_eq', p2Mul_doubleShiftX_left]
    · change (p2Mul (p2Mono 1 0) (p2Add (p2Mul a.p b.q) (p2Mul a.q b.p))).coeff i j =
        f3Add ((p2Mul a.p (p2Mul (p2Mono 1 0) b.q)).coeff i j)
              ((p2Mul (p2Mul (p2Mono 1 0) a.q) b.p).coeff i j)
      rw [p2Mul_mono_left, p2Mul_shiftX_right, p2Mul_shiftX_left]
      by_cases hi : 1 ≤ i
      · rw [if_pos ⟨hi, Nat.zero_le j⟩, if_pos hi, if_pos hi, Nat.sub_zero]; rfl
      · rw [if_neg (fun h => hi h.1), if_neg hi, if_neg hi]; rfl
  · -- 6. `chartMap` is injective
    intro a b ⟨hp, hq⟩
    refine ⟨hp, fun i j => ?_⟩
    have h1 := hq (i + 1) j
    change (p2Mul (p2Mono 1 0) a.q).coeff (i + 1) j = (p2Mul (p2Mono 1 0) b.q).coeff (i + 1) j at h1
    rw [p2Mul_mono_left, p2Mul_mono_left,
        if_pos ⟨Nat.succ_le_succ (Nat.zero_le i), Nat.zero_le j⟩,
        Nat.add_sub_cancel, Nat.sub_zero] at h1
    exact h1
  · -- 7. `chartMap(x) * u = chartMap(z_1)`
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · change f3Add ((p2Mul (p2Mono 1 0) p2Zero).coeff i j)
        ((p2Mul (p2Mul (p2Mul (p2Mono 1 0) p2Zero) (p2Const .z1)) discNormChart).coeff i j) = .z0
      rw [p2Mul_zero_right, f3Zero_add]
      have h0 : ∀ u v, (p2Mul (p2Mul (p2Mono 1 0) p2Zero) (p2Const .z1)).coeff u v = .z0 := by
        intro u v; rw [p2Mul_shiftX_left]
        by_cases hu : 1 ≤ u
        · rw [if_pos hu, p2Mul_zero_left]
        · rw [if_neg hu]
      change f3SumNat _ (fun u => f3SumNat _ (fun v =>
        if u ≤ i ∧ v ≤ j then f3Mul ((p2Mul (p2Mul (p2Mono 1 0) p2Zero) (p2Const .z1)).coeff u v)
          (discNormChart.coeff (i - u) (j - v)) else .z0)) = .z0
      apply f3SumNat_zero; intro u _
      apply f3SumNat_zero; intro v _
      by_cases hle : u ≤ i ∧ v ≤ j
      · rw [if_pos hle, h0 u v, f3Zero_mul]
      · exact if_neg hle
    · change f3Add ((p2Mul (p2Mono 1 0) (p2Const .z1)).coeff i j)
        ((p2Mul (p2Mul (p2Mono 1 0) p2Zero) p2Zero).coeff i j) =
        (p2Mul (p2Mono 1 0) (p2Const .z1)).coeff i j
      rw [p2Mul_zero_right, f3Add_zero]
  · -- 8. `u^2 = chartMap(1 + y_1^4)`
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · change f3Add ((p2Mul p2Zero p2Zero).coeff i j)
        ((p2Mul (p2Mul (p2Const .z1) (p2Const .z1)) discNormChart).coeff i j) = discNormChart.coeff i j
      rw [p2Mul_zero_left, f3Zero_add]
      have hOne : (p2Mul (p2Const .z1) (p2Const .z1)).coeff 0 0 = .z1 := by
        rw [p2Mul_const1_left]; rfl
      change f3SumNat 1 (fun u => f3SumNat 1 (fun v =>
        if u ≤ i ∧ v ≤ j then f3Mul ((p2Mul (p2Const .z1) (p2Const .z1)).coeff u v)
          (discNormChart.coeff (i - u) (j - v)) else .z0)) = _
      change f3Add .z0 (f3Add .z0 (if 0 ≤ i ∧ 0 ≤ j then
        f3Mul ((p2Mul (p2Const .z1) (p2Const .z1)).coeff 0 0)
          (discNormChart.coeff (i - 0) (j - 0)) else .z0)) = _
      rw [if_pos ⟨Nat.zero_le i, Nat.zero_le j⟩, hOne, f3One_mul, Nat.sub_zero, Nat.sub_zero,
          f3Zero_add, f3Zero_add]
    · change f3Add ((p2Mul p2Zero (p2Const .z1)).coeff i j) ((p2Mul (p2Const .z1) p2Zero).coeff i j) =
        (p2Mul (p2Mono 1 0) p2Zero).coeff i j
      rw [p2Mul_zero_left, p2Mul_zero_right, p2Mul_zero_right]; rfl
  · -- 9. `u ∉ im(chartMap)`
    rintro ⟨a, _, hq⟩
    have h0 := hq 0 0
    change (p2Mul (p2Mono 1 0) a.q).coeff 0 0 = (p2Const .z1).coeff 0 0 at h0
    rw [p2Mul_mono_left, if_neg (fun h => Nat.not_lt_zero 0 h.1)] at h0
    exact F3.noConfusion h0

end OMA.P_mo_222450

theorem OMA.solution : type_of% @OMA.S_mo_222450.main := by
  exact ⟨OMA.P_mo_222450.m_primary_of_sandwich,
         OMA.P_mo_222450.integral_closure_m_pow,
         OMA.P_mo_222450.veronese_proj_iso,
         OMA.P_mo_222450.blowup_along_I_iso_normalized_blowup,
         OMA.P_mo_222450.surface_blowup_nonnormal_witness⟩
