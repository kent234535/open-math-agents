import OMAStatements.S_mo_422385

namespace OMA.P_mo_422385

open OMA.S_mo_422385

/-! ### 1. Part 1: Completion tower equivalence and stabilization criteria -/

private theorem toInvLim_inj_iff (W : CompletionTower) :
    (∀ x y : W.X, toInvLim W x = toInvLim W y → x = y) ↔
    (∀ x y : W.X, (∀ n : Nat, W.κ n x = W.κ n y) → x = y) := by
  constructor
  · intro hinj x y h
    apply hinj x y
    apply Subtype.ext
    funext n
    exact h n
  · intro hsep x y heq
    apply hsep x y
    intro n
    exact congrFun (congrArg Subtype.val heq) n

private theorem toInvLim_bij_iff (W : CompletionTower) :
    ((∀ x y : W.X, toInvLim W x = toInvLim W y → x = y) ∧
      (∀ s : InvLim W, ∃ x : W.X, toInvLim W x = s)) ↔
    ((∀ x y : W.X, (∀ n : Nat, W.κ n x = W.κ n y) → x = y) ∧
      (∀ s : InvLim W, ∃ x : W.X, ∀ n : Nat, W.κ n x = s.val n)) := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨(toInvLim_inj_iff W).mp hinj, ?_⟩
    intro s
    rcases hsurj s with ⟨x, hx⟩
    exact ⟨x, fun n => congrFun (congrArg Subtype.val hx) n⟩
  · rintro ⟨hsep, hlift⟩
    refine ⟨(toInvLim_inj_iff W).mpr hsep, ?_⟩
    intro s
    rcases hlift s with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext n
    exact hx n

private theorem stabilization_criterion (W : CompletionTower) (N : Nat)
    (hinjN : ∀ x y : W.X, W.κ N x = W.κ N y → x = y)
    (hsurjN : ∀ t : W.T N, ∃ x : W.X, W.κ N x = t)
    (hprojInj : ∀ n : Nat, N ≤ n → ∀ t1 t2 : W.T (n + 1), W.proj n t1 = W.proj n t2 → t1 = t2) :
    (∀ x y : W.X, toInvLim W x = toInvLim W y → x = y) ∧
    (∀ s : InvLim W, ∃ x : W.X, toInvLim W x = s) := by
  constructor
  · intro x y heq
    exact hinjN x y (congrFun (congrArg Subtype.val heq) N)
  · intro s
    rcases hsurjN (s.val N) with ⟨x, hxN⟩
    have hup : ∀ k : Nat, W.κ (N + k) x = s.val (N + k) := by
      intro k
      induction k with
      | zero => exact hxN
      | succ k ih =>
        apply hprojInj (N + k) (Nat.le_add_right N k)
        change W.proj (N + k) (W.κ ((N + k) + 1) x) = W.proj (N + k) (s.val ((N + k) + 1))
        rw [W.compat (N + k) x, s.property (N + k)]
        exact ih
    have hdown : ∀ d n : Nat, n + d = N → W.κ n x = s.val n := by
      intro d
      induction d with
      | zero =>
        intro n hn
        have hEq : n = N := by omega
        rw [hEq]
        exact hxN
      | succ d ih =>
        intro n hn
        have hnext : W.κ (n + 1) x = s.val (n + 1) := ih (n + 1) (by omega)
        calc
          W.κ n x = W.proj n (W.κ (n + 1) x) := (W.compat n x).symm
          _ = W.proj n (s.val (n + 1)) := by rw [hnext]
          _ = s.val n := s.property n
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext n
    if hle : n ≤ N then
      exact hdown (N - n) n (by omega)
    else
      have hEq : N + (n - N) = n := by omega
      rw [← hEq]
      exact hup (n - N)

/-! ### 2. Part 2: Harper-Hess connectivity criteria vs. spectral Lie threshold -/

private theorem connBoundGen_diverges (c : Int) (hc : 0 ≤ c) (B : Int) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → B ≤ connBoundGen c n := by
  refine ⟨(B + 1).toNat, ?_⟩
  intro n hn
  unfold connBoundGen
  change B ≤ (n : Int) * (c + 1) - 1
  have h1 : B + 1 ≤ (n : Int) := by omega
  have h2 : (n : Int) * 1 ≤ (n : Int) * (c + 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
  omega

private theorem connBoundLie_diverges_iff (c : Int) :
    (∀ B : Int, ∃ N : Nat, ∀ n : Nat, N ≤ n → B ≤ connBoundLie c n) ↔ 1 ≤ c := by
  constructor
  · intro hdiv
    if hc : 1 ≤ c then
      exact hc
    else
      exfalso
      rcases hdiv 1 with ⟨N, hN⟩
      have hle := hN N (Nat.le_refl N)
      unfold connBoundLie at hle
      change 1 ≤ (N : Int) * c at hle
      have hnonpos : (N : Int) * c ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg N) (by omega)
      omega
  · intro hc B
    refine ⟨B.toNat, ?_⟩
    intro n hn
    unfold connBoundLie
    change B ≤ (n : Int) * c
    have h1 : B ≤ (n : Int) := by omega
    have h2 : (n : Int) * 1 ≤ (n : Int) * c :=
      Int.mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg n)
    omega

/-! ### 3. Part 3: Rational shifted Lie arity-3 vanishing and `freeSLieOne` realization -/

private theorem shifted_lie_arity3_vanish (A : ShiftedLieAlg) (x : A.L) (n : Nat) (hn : 2 ≤ n) :
    iterBr A x n = A.zero := by
  have h2 : iterBr A x 2 = A.zero := by
    unfold iterBr
    apply A.no_3_torsion
    exact A.jacobi x x x
  have hstep : ∀ k : Nat, iterBr A x (k + 2) = A.zero := by
    intro k
    induction k with
    | zero => exact h2
    | succ k ih =>
      change A.br x (iterBr A x (k + 2)) = A.zero
      rw [ih, A.br_zero_right]
  have hEq : (n - 2) + 2 = n := by omega
  rw [← hEq]
  exact hstep (n - 2)

private theorem freeSLieOne_realization :
    iterBr freeSLieOne ((1 : Int), (0 : Int)) 1 = ((0 : Int), (1 : Int)) ∧
    iterBr freeSLieOne ((1 : Int), (0 : Int)) 1 ≠ freeSLieOne.zero ∧
    ∀ n : Nat, 2 ≤ n → iterBr freeSLieOne ((1 : Int), (0 : Int)) n = freeSLieOne.zero := by
  refine ⟨rfl, fun h => by have h2 : (1 : Int) = 0 := congrArg Prod.snd h; omega, ?_⟩
  intro n hn
  exact shifted_lie_arity3_vanish freeSLieOne ((1 : Int), (0 : Int)) n hn

/-! ### 4. Part 4: Non-complete polynomial truncation tower -/

private theorem polyTruncTower_inj_not_surj :
    (∀ x y : polyTruncTower.X, toInvLim polyTruncTower x = toInvLim polyTruncTower y → x = y) ∧
    ¬ ∀ s : InvLim polyTruncTower, ∃ x : polyTruncTower.X, toInvLim polyTruncTower x = s := by
  constructor
  · intro x y heq
    apply Subtype.ext
    funext k
    have hk := congrFun (congrArg Subtype.val heq) (k + 1)
    exact congrFun hk ⟨k, Nat.lt_succ_self k⟩
  · intro hsurj
    let constOne : InvLim polyTruncTower := ⟨fun _ _ => (1 : Int), fun _ => rfl⟩
    rcases hsurj constOne with ⟨x, hx⟩
    rcases x.property with ⟨N, hN⟩
    have hzero : x.val N = 0 := hN N (Nat.le_refl N)
    have hone : x.val N = 1 := by
      have h := congrFun (congrArg Subtype.val hx) (N + 1)
      exact congrFun h ⟨N, Nat.lt_succ_self N⟩
    omega

end OMA.P_mo_422385

theorem OMA.solution : type_of% @OMA.S_mo_422385.main :=
  ⟨⟨OMA.P_mo_422385.toInvLim_inj_iff,
    OMA.P_mo_422385.toInvLim_bij_iff,
    OMA.P_mo_422385.stabilization_criterion⟩,
   ⟨OMA.P_mo_422385.connBoundGen_diverges,
    OMA.P_mo_422385.connBoundLie_diverges_iff⟩,
   ⟨OMA.P_mo_422385.shifted_lie_arity3_vanish,
    OMA.P_mo_422385.freeSLieOne_realization⟩,
   OMA.P_mo_422385.polyTruncTower_inj_not_surj⟩
