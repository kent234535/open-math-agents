import OMAStatements.S_mo_409826

open OMA.S_mo_409826

-- ============================================================================
-- Section 1: Group, Field, and Unital Algebra Helpers
-- ============================================================================

private theorem grp_mul_right_inv (G : GroupData) (a : G.Carrier) :
    G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.mul (G.inv (G.inv a)) G.one := by
    rw [G.mul_left_inv]
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at h1
  have h2 : G.mul a (G.inv a) = G.mul (G.mul (G.inv (G.inv a)) G.one) (G.inv a) := by
    rw [← h1]
  rw [G.mul_assoc, G.one_mul, G.mul_left_inv] at h2
  exact h2

private theorem grp_mul_one (G : GroupData) (a : G.Carrier) :
    G.mul a G.one = a := by
  rw [← G.mul_left_inv a, ← G.mul_assoc, grp_mul_right_inv, G.one_mul]

private theorem grp_hom_one {G H : GroupData} (f : GroupHom G H) :
    f.toFun G.one = H.one := by
  have h1 : H.mul (f.toFun G.one) (f.toFun G.one) = f.toFun G.one := by
    rw [← f.map_mul, G.one_mul]
  have h2 := congrArg (H.mul (H.inv (f.toFun G.one))) h1
  rw [← H.mul_assoc, H.mul_left_inv, H.one_mul] at h2
  exact h2

private theorem grp_hom_inv {G H : GroupData} (f : GroupHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  have h1 : H.mul (f.toFun (G.inv a)) (f.toFun a) = H.one := by
    rw [← f.map_mul, G.mul_left_inv, grp_hom_one]
  have h2 := congrArg (fun z => H.mul z (H.inv (f.toFun a))) h1
  rw [H.mul_assoc, grp_mul_right_inv, grp_mul_one, H.one_mul] at h2
  exact h2

private theorem fld_add_zero (E : CharZeroFieldData) (a : E.Carrier) :
    E.add a E.zero = a := by
  rw [E.add_comm, E.zero_add]

private theorem fld_add_right_neg (E : CharZeroFieldData) (a : E.Carrier) :
    E.add a (E.neg a) = E.zero := by
  rw [E.add_comm, E.add_left_neg]

private theorem fld_neg_zero (E : CharZeroFieldData) :
    E.neg E.zero = E.zero := by
  have h := E.add_left_neg E.zero
  rw [fld_add_zero] at h
  exact h

private theorem fld_mul_zero (E : CharZeroFieldData) (a : E.Carrier) :
    E.mul a E.zero = E.zero := by
  have h1 : E.add (E.mul a E.zero) (E.mul a E.zero) = E.mul a E.zero := by
    rw [← E.left_distrib, E.zero_add]
  have h2 := congrArg (E.add (E.neg (E.mul a E.zero))) h1
  rw [← E.add_assoc, E.add_left_neg, E.zero_add] at h2
  exact h2

private theorem fld_zero_mul (E : CharZeroFieldData) (a : E.Carrier) :
    E.mul E.zero a = E.zero := by
  rw [E.mul_comm, fld_mul_zero]

private theorem fld_mul_one (E : CharZeroFieldData) (a : E.Carrier) :
    E.mul a E.one = a := by
  rw [E.mul_comm, E.one_mul]

private theorem fld_mul_neg (E : CharZeroFieldData) (a b : E.Carrier) :
    E.mul a (E.neg b) = E.neg (E.mul a b) := by
  have hsum : E.add (E.mul a (E.neg b)) (E.mul a b) = E.zero := by
    rw [← E.left_distrib, E.add_left_neg, fld_mul_zero]
  have h := congrArg (fun z => E.add z (E.neg (E.mul a b))) hsum
  rw [E.add_assoc, fld_add_right_neg, fld_add_zero, E.zero_add] at h
  exact h

private theorem fld_neg_neg (E : CharZeroFieldData) (a : E.Carrier) :
    E.neg (E.neg a) = a := by
  have h1 := E.add_left_neg (E.neg a)
  have h2 := congrArg (fun z => E.add z a) h1
  rw [E.add_assoc, E.add_left_neg, fld_add_zero, E.zero_add] at h2
  exact h2

private theorem natCastF_ne_zero (E : CharZeroFieldData) {m : Nat} (hm : 0 < m) :
    natCastF E m ≠ E.zero := by
  have heq : ∀ n : Nat, natCastF E n = Nat.rec E.zero (fun _ acc => E.add acc E.one) n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        dsimp only [natCastF]
        rw [ih]
  rw [heq m]
  exact E.char_zero m hm

private theorem alg_add_zero {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem alg_add_right_neg {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem alg_mul_zero {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.mul x A.zero = A.zero := by
  have h1 : A.add (A.mul x A.zero) (A.mul x A.zero) = A.mul x A.zero := by
    rw [← A.left_distrib, A.zero_add]
  have h2 := congrArg (A.add (A.neg (A.mul x A.zero))) h1
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2

private theorem alg_zero_mul {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.mul A.zero x = A.zero := by
  have h1 : A.add (A.mul A.zero x) (A.mul A.zero x) = A.mul A.zero x := by
    rw [← A.right_distrib, A.zero_add]
  have h2 := congrArg (A.add (A.neg (A.mul A.zero x))) h1
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2

private theorem alg_mul_neg {E : CharZeroFieldData} (A : UnitalEAlg E) (x y : A.Carrier) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  have hsum : A.add (A.mul x (A.neg y)) (A.mul x y) = A.zero := by
    rw [← A.left_distrib, A.add_left_neg, alg_mul_zero]
  have h := congrArg (fun z => A.add z (A.neg (A.mul x y))) hsum
  rw [A.add_assoc, alg_add_right_neg, alg_add_zero, A.zero_add] at h
  exact h

private theorem alg_neg_mul {E : CharZeroFieldData} (A : UnitalEAlg E) (x y : A.Carrier) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  have hsum : A.add (A.mul (A.neg x) y) (A.mul x y) = A.zero := by
    rw [← A.right_distrib, A.add_left_neg, alg_zero_mul]
  have h := congrArg (fun z => A.add z (A.neg (A.mul x y))) hsum
  rw [A.add_assoc, alg_add_right_neg, alg_add_zero, A.zero_add] at h
  exact h

private theorem alg_neg_neg {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.neg (A.neg x) = x := by
  have h1 := A.add_left_neg (A.neg x)
  have h2 := congrArg (fun z => A.add z x) h1
  rw [A.add_assoc, A.add_left_neg, alg_add_zero, A.zero_add] at h2
  exact h2

private theorem alg_smul_zero {E : CharZeroFieldData} (A : UnitalEAlg E) (r : E.Carrier) :
    A.smul r A.zero = A.zero := by
  have h1 : A.add (A.smul r A.zero) (A.smul r A.zero) = A.smul r A.zero := by
    rw [← A.smul_add, A.zero_add]
  have h2 := congrArg (A.add (A.neg (A.smul r A.zero))) h1
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2

private theorem alg_smul_neg {E : CharZeroFieldData} (A : UnitalEAlg E) (r : E.Carrier) (x : A.Carrier) :
    A.smul r (A.neg x) = A.neg (A.smul r x) := by
  have hsum : A.add (A.smul r (A.neg x)) (A.smul r x) = A.zero := by
    rw [← A.smul_add, A.add_left_neg, alg_smul_zero]
  have h := congrArg (fun z => A.add z (A.neg (A.smul r x))) hsum
  rw [A.add_assoc, alg_add_right_neg, alg_add_zero, A.zero_add] at h
  exact h

-- ============================================================================
-- Section 2: Part 1 — Exact Factorization Criterion & Inertia Kernel Split
-- ============================================================================

private theorem part1_factorization (S : ExactSeqWithSec) (H : GroupData) (ρ : GroupHom S.G H) :
    (FactorsThrough S.π ρ ↔ ∀ k : S.K.Carrier, ρ.toFun (S.ι.toFun k) = H.one) ∧
    (∀ (sp : InertiaKernelSplit S),
      FactorsThrough S.π ρ ↔
        (∀ p : sp.P.Carrier, ρ.toFun (S.ι.toFun (sp.embP.toFun p)) = H.one) ∧
        (∀ t : sp.Tprim.Carrier, ρ.toFun (S.ι.toFun (sp.embT.toFun t)) = H.one)) := by
  have hmain : FactorsThrough S.π ρ ↔ ∀ k : S.K.Carrier, ρ.toFun (S.ι.toFun k) = H.one := by
    constructor
    · rintro ⟨ρbar, hρbar⟩ k
      rw [← hρbar (S.ι.toFun k), S.π_ι, grp_hom_one]
    · intro hker
      have hconst : ∀ g : S.G.Carrier, ρ.toFun (S.sec (S.π.toFun g)) = ρ.toFun g := by
        intro g
        have hπ : S.π.toFun (S.G.mul g (S.G.inv (S.sec (S.π.toFun g)))) = S.Q.one := by
          rw [S.π.map_mul, grp_hom_inv, S.π_sec, grp_mul_right_inv]
        rcases S.exact _ hπ with ⟨k, hk⟩
        have hg : g = S.G.mul (S.ι.toFun k) (S.sec (S.π.toFun g)) := by
          rw [hk, S.G.mul_assoc, S.G.mul_left_inv, grp_mul_one]
        have hρ : ρ.toFun g = ρ.toFun (S.sec (S.π.toFun g)) := by
          conv => lhs; rw [hg]
          rw [ρ.map_mul, hker k, H.one_mul]
        exact hρ.symm
      let ρbar : GroupHom S.Q H :=
        { toFun := fun q => ρ.toFun (S.sec q)
          map_mul := fun q₁ q₂ => by
            have h1 : S.π.toFun (S.G.mul (S.sec q₁) (S.sec q₂)) = S.Q.mul q₁ q₂ := by
              rw [S.π.map_mul, S.π_sec, S.π_sec]
            have h2 := hconst (S.G.mul (S.sec q₁) (S.sec q₂))
            rw [h1, ρ.map_mul] at h2
            exact h2 }
      exact ⟨ρbar, hconst⟩
  refine ⟨hmain, fun sp => ?_⟩
  rw [hmain]
  constructor
  · intro hk
    exact ⟨fun p => hk (sp.embP.toFun p), fun t => hk (sp.embT.toFun t)⟩
  · rintro ⟨hp, ht⟩ k
    rcases sp.gen k with ⟨p, t, hpt⟩
    rw [hpt, S.ι.map_mul, ρ.map_mul, hp p, ht t, H.one_mul]

-- ============================================================================
-- Section 3: Part 2 — Unipotent + Finite-Order Vanishing in Characteristic 0
-- ============================================================================

private theorem algPow_mul_comm {E : CharZeroFieldData} (A : UnitalEAlg E)
    {x y : A.Carrier} (hxy : A.mul x y = A.mul y x) (n : Nat) :
    algPow A (A.mul x y) n = A.mul (algPow A x n) (algPow A y n) := by
  have hcomm_pow : ∀ k : Nat, A.mul y (algPow A x k) = A.mul (algPow A x k) y := by
    intro k
    induction k with
    | zero =>
        dsimp only [algPow]
        rw [A.mul_one, A.one_mul]
    | succ k ih =>
        dsimp only [algPow]
        rw [← A.mul_assoc, ← hxy, A.mul_assoc, ih, ← A.mul_assoc]
  induction n with
  | zero =>
      dsimp only [algPow]
      rw [A.one_mul]
  | succ n ih =>
      dsimp only [algPow]
      rw [ih, A.mul_assoc x y, ← A.mul_assoc y (algPow A x n), hcomm_pow n,
          A.mul_assoc (algPow A x n) y, ← A.mul_assoc x]

private theorem algPow_smul {E : CharZeroFieldData} (A : UnitalEAlg E)
    (r : E.Carrier) (x : A.Carrier) (n : Nat) :
    ∃ c : E.Carrier, algPow A (A.smul r x) n = A.smul c (algPow A x n) := by
  induction n with
  | zero =>
      exact ⟨E.one, by dsimp only [algPow]; rw [A.one_smul]⟩
  | succ n ih =>
      rcases ih with ⟨c, hc⟩
      refine ⟨E.mul r c, ?_⟩
      dsimp only [algPow]
      rw [hc, A.smul_mul_left, A.smul_mul_right, A.mul_smul]

private theorem algPow_neg {E : CharZeroFieldData} (A : UnitalEAlg E)
    (x : A.Carrier) (n : Nat) :
    algPow A (A.neg x) n = algPow A x n ∨ algPow A (A.neg x) n = A.neg (algPow A x n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rcases ih with h | h
      · right
        dsimp only [algPow]
        rw [h, alg_neg_mul]
      · left
        dsimp only [algPow]
        rw [h, alg_neg_mul, alg_mul_neg, alg_neg_neg]

private def geomSum {E : CharZeroFieldData} (A : UnitalEAlg E) (R : A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | n + 1 => A.add (geomSum A R n) (algPow A R n)

private theorem geomSum_mul {E : CharZeroFieldData} (A : UnitalEAlg E) (R : A.Carrier) (n : Nat) :
    A.mul (A.add A.one (A.neg R)) (geomSum A R n) = A.add A.one (A.neg (algPow A R n)) := by
  induction n with
  | zero =>
      dsimp only [geomSum, algPow]
      rw [alg_mul_zero, alg_add_right_neg]
  | succ n ih =>
      dsimp only [geomSum, algPow]
      rw [A.left_distrib, ih, A.right_distrib, A.one_mul, alg_neg_mul,
          A.add_assoc A.one (A.neg (algPow A R n)),
          ← A.add_assoc (A.neg (algPow A R n)) (algPow A R n),
          A.add_left_neg, A.zero_add]

private theorem one_add_pow_expand {E : CharZeroFieldData} (A : UnitalEAlg E) (U : A.Carrier) :
    ∀ m : Nat, 0 < m →
      ∃ Q : A.Carrier,
        A.mul U Q = A.mul Q U ∧
        algPow A (A.add A.one U) m =
          A.add A.one (A.mul U (A.add (A.smul (natCastF E m) A.one) (A.mul U Q))) := by
  intro m hm
  induction m with
  | zero => cases hm
  | succ k ih =>
      cases k with
      | zero =>
          refine ⟨A.zero, ?_, ?_⟩
          · rw [alg_mul_zero, alg_zero_mul]
          · dsimp only [algPow, natCastF]
            rw [A.mul_one, E.zero_add, A.one_smul, alg_mul_zero, alg_add_zero, A.mul_one]
      | succ k =>
          rcases ih (Nat.zero_lt_succ k) with ⟨Q, hUQ, hpow⟩
          let Q' := A.add Q (A.add (A.smul (natCastF E (k + 1)) A.one) (A.mul U Q))
          have hUQ' : A.mul U Q' = A.mul Q' U := by
            dsimp only [Q']
            rw [A.left_distrib, A.left_distrib, A.right_distrib, A.right_distrib,
                hUQ, A.smul_mul_right, A.smul_mul_left, A.mul_one, A.one_mul,
                ← A.mul_assoc U Q U, hUQ]
          refine ⟨Q', hUQ', ?_⟩
          change A.mul (A.add A.one U) (algPow A (A.add A.one U) (k + 1)) = _
          rw [hpow]
          let M := A.add (A.smul (natCastF E (k + 1)) A.one) (A.mul U Q)
          change A.mul (A.add A.one U) (A.add A.one (A.mul U M)) =
            A.add A.one (A.mul U (A.add (A.smul (natCastF E (k + 2)) A.one) (A.mul U Q')))
          rw [A.right_distrib, A.one_mul, A.left_distrib U A.one (A.mul U M), A.mul_one]
          rw [A.add_assoc A.one (A.mul U M)]
          congr 1
          have hstep : A.add (A.mul U M) (A.add U (A.mul U (A.mul U M))) =
              A.mul U (A.add (A.smul (natCastF E (k + 2)) A.one) (A.mul U Q')) := by
            have hlhs : A.add (A.mul U M) (A.add U (A.mul U (A.mul U M))) =
                A.mul U (A.add M (A.add A.one (A.mul U M))) := by
              rw [A.left_distrib U M, A.left_distrib U A.one, A.mul_one]
            rw [hlhs]
            congr 1
            have hnc : natCastF E (k + 2) = E.add (natCastF E (k + 1)) E.one := rfl
            rw [hnc, A.add_smul, A.one_smul]
            dsimp only [M, Q']
            rw [A.add_assoc (A.smul (natCastF E (k + 1)) A.one) (A.mul U Q),
                A.add_comm (A.mul U Q) (A.add A.one (A.mul U (A.add (A.smul (natCastF E (k + 1)) A.one) (A.mul U Q)))),
                A.add_assoc A.one (A.mul U (A.add (A.smul (natCastF E (k + 1)) A.one) (A.mul U Q))) (A.mul U Q),
                ← A.add_assoc (A.smul (natCastF E (k + 1)) A.one) A.one,
                A.add_comm (A.mul U (A.add (A.smul (natCastF E (k + 1)) A.one) (A.mul U Q))) (A.mul U Q),
                ← A.left_distrib U Q (A.add (A.smul (natCastF E (k + 1)) A.one) (A.mul U Q))]
          exact hstep

private theorem part2_unipotent_finite_order
    (E : CharZeroFieldData) (A : UnitalEAlg E) (T : A.Carrier) (m N : Nat)
    (hm : 0 < m)
    (hord : algPow A T m = A.one)
    (hunip : algPow A (A.add T (A.neg A.one)) N = A.zero) :
    T = A.one := by
  let U := A.add T (A.neg A.one)
  have hTU : T = A.add A.one U := by
    dsimp only [U]
    rw [A.add_comm T (A.neg A.one), ← A.add_assoc, alg_add_right_neg, A.zero_add]
  rcases one_add_pow_expand A U m hm with ⟨Q, hUQ, hexp⟩
  rw [← hTU, hord] at hexp
  have hzero : A.mul U (A.add (A.smul (natCastF E m) A.one) (A.mul U Q)) = A.zero := by
    have h1 := congrArg (A.add (A.neg A.one)) hexp
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
    exact h1.symm
  have hmne : natCastF E m ≠ E.zero := natCastF_ne_zero E hm
  let invM := E.inv (natCastF E m)
  let R := A.smul invM (A.neg (A.mul U Q))
  have hRN : algPow A R N = A.zero := by
    rcases algPow_smul A invM (A.neg (A.mul U Q)) N with ⟨c, hc⟩
    dsimp only [R]
    rw [hc]
    rcases algPow_neg A (A.mul U Q) N with hneg | hneg
    · rw [hneg, algPow_mul_comm A hUQ N, hunip, alg_zero_mul, alg_smul_zero]
    · rw [hneg, algPow_mul_comm A hUQ N, hunip, alg_zero_mul, alg_smul_neg, alg_smul_zero]
      have hnz : A.neg A.zero = A.zero := by
        have h := A.add_left_neg A.zero; rw [alg_add_zero] at h; exact h
      exact hnz
  have hfactor : A.add (A.smul (natCastF E m) A.one) (A.mul U Q) =
      A.smul (natCastF E m) (A.add A.one (A.neg R)) := by
    dsimp only [R, invM]
    rw [A.smul_add, alg_smul_neg, ← A.mul_smul, E.mul_inv_cancel _ hmne,
        A.one_smul, alg_neg_neg]
  rw [hfactor] at hzero
  let S := geomSum A R N
  have hinv : A.mul (A.add A.one (A.neg R)) S = A.one := by
    dsimp only [S]
    rw [geomSum_mul, hRN]
    have hnz : A.neg A.zero = A.zero := by
      have h := A.add_left_neg A.zero; rw [alg_add_zero] at h; exact h
    rw [hnz, alg_add_zero]
  have hfinal := congrArg (fun z => A.mul z (A.smul invM S)) hzero
  rw [alg_zero_mul, A.mul_assoc, A.smul_mul_left, A.smul_mul_right,
      A.smul_mul_right, A.smul_mul_right, ← A.mul_smul, E.mul_inv_cancel _ hmne,
      A.one_smul, hinv, A.mul_one] at hfinal
  rw [hTU, hfinal, alg_add_zero]

-- ============================================================================
-- Section 4: Part 3 — Concrete Semistable Frobenius-Monodromy Witness
-- ============================================================================

private theorem tateTau_pow (E : CharZeroFieldData) (q : Nat) :
    mat2Pow (tateTau E) q = ⟨E.one, natCastF E q, E.zero, E.one⟩ := by
  induction q with
  | zero => rfl
  | succ k ih =>
      dsimp only [mat2Pow]
      rw [ih]
      dsimp only [tateTau, mat2Mul, natCastF]
      congr 1
      · rw [E.one_mul, fld_mul_zero, fld_add_zero]
      · rw [E.one_mul, E.one_mul, E.add_comm]
      · rw [fld_zero_mul, fld_mul_zero, E.zero_add]
      · rw [fld_zero_mul, E.one_mul, E.zero_add]

private theorem part3_semistable_witness (E : CharZeroFieldData) (q : Nat) (hq : 0 < q) :
    mat2Mul (tatePhi E q) (tatePhiInv E q) = mat2One E ∧
    mat2Mul (tatePhiInv E q) (tatePhi E q) = mat2One E ∧
    mat2Mul (mat2Mul (tatePhi E q) (tateTau E)) (tatePhiInv E q) = mat2Pow (tateTau E) q ∧
    mat2Pow (mat2Add (tateTau E) (mat2Neg (mat2One E))) 2 = mat2Zero E ∧
    tateTau E ≠ mat2One E := by
  have hqne : natCastF E q ≠ E.zero := natCastF_ne_zero E hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [tatePhi, tatePhiInv, mat2Mul, mat2One]
    congr 1
    · rw [E.mul_inv_cancel _ hqne, fld_zero_mul, fld_add_zero]
    · rw [fld_mul_zero, fld_zero_mul, E.zero_add]
    · rw [fld_zero_mul, fld_mul_zero, E.zero_add]
    · rw [fld_zero_mul, E.one_mul, E.zero_add]
  · dsimp only [tatePhi, tatePhiInv, mat2Mul, mat2One]
    congr 1
    · rw [E.mul_comm, E.mul_inv_cancel _ hqne, fld_zero_mul, fld_add_zero]
    · rw [fld_mul_zero, fld_zero_mul, E.zero_add]
    · rw [fld_zero_mul, fld_mul_zero, E.zero_add]
    · rw [fld_zero_mul, E.one_mul, E.zero_add]
  · rw [tateTau_pow]
    dsimp only [tatePhi, tatePhiInv, tateTau, mat2Mul]
    congr 1
    · simp only [fld_mul_one, fld_mul_zero, fld_add_zero, E.mul_inv_cancel _ hqne]
    · simp only [fld_mul_one, fld_mul_zero, fld_add_zero, E.zero_add]
    · simp only [fld_zero_mul, fld_mul_zero, E.zero_add]
    · simp only [fld_zero_mul, fld_mul_zero, E.zero_add, E.one_mul]
  · dsimp only [mat2Pow, mat2Mul, mat2Add, mat2Neg, tateTau, mat2One, mat2Zero]
    congr 1 <;>
      simp only [fld_add_right_neg, fld_neg_zero, fld_add_zero, E.zero_add,
                 fld_mul_zero, E.one_mul, fld_mul_one]
  · intro h
    have hb := congrArg Mat2.b h
    exact E.zero_ne_one hb.symm

-- ============================================================================
-- Section 5: Part 4 — Sharpness Counterexamples (Kummer & Artin-Schreier)
-- ============================================================================

private theorem part4_counterexamples :
    ¬ FactorsThrough kummerProj3 kummerChar ∧
    (∀ E : CharZeroFieldData,
      mat2Pow (wildMat3 E) 3 = mat2One E ∧ wildMat3 E ≠ mat2One E) := by
  constructor
  · rintro ⟨ρbar, hρbar⟩
    have h0 := hρbar (false, ⟨0, by decide⟩)
    have h1 := hρbar (true, ⟨0, by decide⟩)
    dsimp only [kummerProj3, kummerChar] at h0 h1
    rw [h0] at h1
    cases h1
  · intro E
    constructor
    · dsimp only [mat2Pow, mat2Mul, wildMat3, mat2One]
      congr 1
      · simp only [fld_mul_zero, E.zero_add, fld_add_zero, E.one_mul, fld_mul_one,
                   fld_mul_neg, fld_neg_neg, fld_neg_zero]
      · simp only [fld_zero_mul, fld_mul_zero, E.zero_add, E.one_mul, fld_mul_one,
                   fld_mul_neg, fld_neg_neg, E.add_left_neg]
      · simp only [fld_mul_zero, E.zero_add, fld_add_zero, E.one_mul, fld_mul_one,
                   fld_mul_neg, fld_neg_neg, E.add_left_neg]
      · simp only [fld_mul_zero, E.zero_add, fld_add_zero, E.one_mul, fld_mul_one,
                   fld_mul_neg, fld_neg_neg, E.add_left_neg, fld_neg_zero]
    · intro h
      have ha := congrArg Mat2.a h
      exact E.zero_ne_one ha

-- ============================================================================
-- Section 6: Top-Level Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_409826.main :=
  ⟨part1_factorization,
   part2_unipotent_finite_order,
   part3_semistable_witness,
   part4_counterexamples⟩
