import OMAStatements.S_mo_270196

open OMA.S_mo_270196

private lemma zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  match t with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma wu_cartan_eval {n : ℕ} (A : PoincareDualityData n)
    {j k : ℕ} (h : j + (k + 1) = n) (h' : (j + 1) + k = n)
    (v : A.H_2_coh j) (u : A.H_2_coh k) :
    A.evalFund (A.cup h' (A.sq1 j v) u) + A.evalFund (A.cup h v (A.sq1 k u)) =
      A.evalFund (A.cup (by omega : 1 + (j + k) = n) A.w1 (A.cup rfl v u)) := by
  have hm : j + k + 1 = n := by omega
  subst hm
  have hwu := A.wu_formula rfl (A.cup rfl v u)
  dsimp only at hwu
  rw [A.cartan_sq1 v u, map_add] at hwu
  exact hwu

private lemma wu_bockstein_duality {n : ℕ} (A : PoincareDualityData n)
    (j k : ℕ) (h : j + (k + 1) = n) (h' : (j + 1) + k = n) (u : A.H_2_coh k) :
    A.sq1H j (A.pd h' u) =
      A.pd h (A.sq1 k u + A.cup (Nat.add_comm 1 k) A.w1 u) := by
  apply A.kronecker_nondeg j
  intro v
  have hlhs :
      A.kronecker j v (A.sq1H j (A.pd h' u)) =
        A.evalFund (A.cup h' (A.sq1 j v) u) := by
    change A.kronecker j v (A.redH j (A.bockH j (A.pd h' u))) = _
    rw [A.kronecker_bock, A.kronecker_pd h']
    rfl
  have hrhs :
      A.kronecker j v (A.pd h (A.sq1 k u + A.cup (Nat.add_comm 1 k) A.w1 u)) =
        A.evalFund (A.cup h v (A.sq1 k u)) +
          A.evalFund (A.cup h v (A.cup (Nat.add_comm 1 k) A.w1 u)) := by
    rw [A.kronecker_pd h, map_add, map_add]
  have hwu := wu_cartan_eval A h h' v u
  have hcomm_assoc :
      A.cup (by omega : 1 + (j + k) = n) A.w1 (A.cup rfl v u) =
        A.cup h v (A.cup (Nat.add_comm 1 k) A.w1 u) := by
    rw [← A.cup_assoc rfl (by omega : (1 + j) + k = n) rfl (by omega : 1 + (j + k) = n) A.w1 v u]
    rw [A.cup_comm rfl (Nat.add_comm j 1) A.w1 v]
    exact A.cup_assoc (Nat.add_comm j 1) (by omega : (1 + j) + k = n)
      (Nat.add_comm 1 k) h v A.w1 u
  rw [hcomm_assoc] at hwu
  rw [hlhs, hrhs]
  have h1 := congrArg (fun t => t + A.evalFund (A.cup h v (A.sq1 k u))) hwu
  rw [add_assoc, zmod2_add_self, add_zero] at h1
  exact h1.trans (add_comm _ _)

private lemma apd_implies_w1_cup_zero {n : ℕ} (A : PoincareDualityData n)
    (j k : ℕ) (h' : (j + 1) + k = n)
    (hAPD : AlmostPoincareDuality A (j + 1) k h') :
    ∀ x : A.H_Z_coh k, A.cup (Nat.add_comm 1 k) A.w1 (A.redC k x) = 0 := by
  intro x
  have h : j + (k + 1) = n := by omega
  have hwu := wu_bockstein_duality A j k h h' (A.redC k x)
  have hbH : A.bockH j (A.pd h' (A.redC k x)) = 0 := by
    rw [A.exact_red_bockH j]
    rcases hAPD x with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  have hsqH : A.sq1H j (A.pd h' (A.redC k x)) = 0 := by
    change A.redH j (A.bockH j (A.pd h' (A.redC k x))) = 0
    rw [hbH, map_zero]
  have hbC : A.bockC k (A.redC k x) = 0 := by
    rw [A.exact_red_bockC k]
    exact ⟨x, rfl⟩
  have hsqC : A.sq1 k (A.redC k x) = 0 := by
    change A.redC (k + 1) (A.bockC k (A.redC k x)) = 0
    rw [hbC, map_zero]
  rw [hsqH, hsqC, zero_add] at hwu
  apply (A.pd h).injective
  rw [map_zero]
  exact hwu.symm

private lemma rpBoundary_sq_zero (m k : ℕ) (x : ℤ) :
    rpBoundary m k (rpBoundary m (k + 1) x) = 0 := by
  unfold rpBoundary
  if h1 : (k + 1) % 2 = 0 ∧ 0 < k + 1 ∧ k + 1 ≤ 2 * m then
    have h2 : ¬ (k % 2 = 0 ∧ 0 < k ∧ k ≤ 2 * m) := by omega
    rw [if_pos h1, if_neg h2]
  else
    rw [if_neg h1]
    if h2 : k % 2 = 0 ∧ 0 < k ∧ k ≤ 2 * m then
      rw [if_pos h2]; rfl
    else
      rw [if_neg h2]

private lemma rpCoboundary_sq_zero (m k : ℕ) (x : ℤ) :
    rpCoboundary m (k + 1) (rpCoboundary m k x) = 0 := by
  unfold rpCoboundary
  unfold rpBoundary
  if h1 : (k + 1) % 2 = 0 ∧ 0 < k + 1 ∧ k + 1 ≤ 2 * m then
    have h2 : ¬ ((k + 1 + 1) % 2 = 0 ∧ 0 < k + 1 + 1 ∧ k + 1 + 1 ≤ 2 * m) := by omega
    rw [if_pos h1, if_neg h2]
  else
    rw [if_neg h1]
    if h2 : (k + 1 + 1) % 2 = 0 ∧ 0 < k + 1 + 1 ∧ k + 1 + 1 ≤ 2 * m then
      rw [if_pos h2]; rfl
    else
      rw [if_neg h2]

private lemma rp_apd_iff (m : ℕ) (k : ℕ) (hk : k ≤ 2 * m) :
    (∀ x : rpCohomZ m k, ∃ a : rpHomZ m (2 * m - k),
      rpCohomRed m k x = rpHomRed m (2 * m - k) a) ↔
    (k % 2 = 1 ∨ k = 2 * m) := by
  constructor
  · intro hAPD
    if hpar : k % 2 = 1 then
      exact Or.inl hpar
    else if htop : k = 2 * m then
      exact Or.inr htop
    else
      exfalso
      have heven : k % 2 = 0 := by omega
      have hlt : k < 2 * m := by omega
      have hc1 : rpCoboundary m k 1 = 0 := by
        unfold rpCoboundary rpBoundary
        have hcond : ¬ ((k + 1) % 2 = 0 ∧ 0 < k + 1 ∧ k + 1 ≤ 2 * m) := by omega
        rw [if_neg hcond]
      let x₁ : rpCohomZ m k := Quotient.mk (rpCohomSetoid m k) ⟨1, hc1⟩
      rcases hAPD x₁ with ⟨a, ha⟩
      refine Quotient.inductionOn a (fun c hc => ?_) ha
      have hbd : rpBoundary m (2 * m - k) c.1 = 0 := c.2
      unfold rpBoundary at hbd
      have hcond2 : (2 * m - k) % 2 = 0 ∧ 0 < 2 * m - k ∧ 2 * m - k ≤ 2 * m := by omega
      rw [if_pos hcond2] at hbd
      have hc0 : c.1 = 0 := by omega
      change ((1 : ℤ) : ZMod 2) = (c.1 : ZMod 2) at hc
      rw [hc0] at hc
      exact absurd hc (by decide)
  · intro hcase x
    refine Quotient.inductionOn x (fun c => ?_)
    rcases hcase with hodd | htop
    · have hc0 : c.1 = 0 := by
        have hcb : rpCoboundary m k c.1 = 0 := c.2
        unfold rpCoboundary rpBoundary at hcb
        have hcond : (k + 1) % 2 = 0 ∧ 0 < k + 1 ∧ k + 1 ≤ 2 * m := by omega
        rw [if_pos hcond] at hcb
        omega
      have h0bd : rpBoundary m (2 * m - k) 0 = 0 := by
        unfold rpBoundary
        if hcond : (2 * m - k) % 2 = 0 ∧ 0 < 2 * m - k ∧ 2 * m - k ≤ 2 * m then
          rw [if_pos hcond]; rfl
        else
          rw [if_neg hcond]
      refine ⟨Quotient.mk (rpHomSetoid m (2 * m - k)) ⟨0, h0bd⟩, ?_⟩
      change (c.1 : ZMod 2) = ((0 : ℤ) : ZMod 2)
      rw [hc0]
    · subst htop
      have hsub : 2 * m - 2 * m = 0 := Nat.sub_self (2 * m)
      have hbd : rpBoundary m (2 * m - 2 * m) c.1 = 0 := by
        rw [hsub]
        unfold rpBoundary
        have hcond : ¬ (0 % 2 = 0 ∧ 0 < 0 ∧ 0 ≤ 2 * m) := by omega
        rw [if_neg hcond]
      refine ⟨Quotient.mk (rpHomSetoid m (2 * m - 2 * m)) ⟨c.1, hbd⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_270196.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n A j k h h' u
    exact wu_bockstein_duality A j k h h' u
  · intro n A j k h' hAPD
    exact apd_implies_w1_cup_zero A j k h' hAPD
  · intro n A j k h' hno2 x
    have hb : A.bockH j (A.pd h' (A.redC k x)) = 0 := by
      apply hno2
      rw [← A.exact_bock_twoH j]
      exact ⟨A.pd h' (A.redC k x), rfl⟩
    rw [A.exact_red_bockH j] at hb
    rcases hb with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  · intro n A j k h' hno4
    constructor
    · exact apd_implies_w1_cup_zero A j k h'
    · intro hw x
      have h : j + (k + 1) = n := by omega
      have hwu := wu_bockstein_duality A j k h h' (A.redC k x)
      have hbC : A.bockC k (A.redC k x) = 0 := by
        rw [A.exact_red_bockC k]
        exact ⟨x, rfl⟩
      have hsqC : A.sq1 k (A.redC k x) = 0 := by
        change A.redC (k + 1) (A.bockC k (A.redC k x)) = 0
        rw [hbC, map_zero]
      rw [hsqC, hw x, zero_add, map_zero] at hwu
      have hred0 : A.redH j (A.bockH j (A.pd h' (A.redC k x))) = 0 := hwu
      rw [A.exact_two_redH j] at hred0
      rcases hred0 with ⟨y, hy⟩
      have h2b : A.bockH j (A.pd h' (A.redC k x)) + A.bockH j (A.pd h' (A.redC k x)) = 0 := by
        rw [← A.exact_bock_twoH j]
        exact ⟨A.pd h' (A.redC k x), rfl⟩
      rw [← hy] at h2b
      have hb0 : A.bockH j (A.pd h' (A.redC k x)) = 0 := by
        rw [← hy]
        exact hno4 y h2b
      rw [A.exact_red_bockH j] at hb0
      rcases hb0 with ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
  · intro n A j k h D hD x
    exact ⟨D x, (hD x).symm⟩
  · intro n A j h' hAPD
    rcases A.unit0_lift with ⟨x0, hx0⟩
    have h0 := apd_implies_w1_cup_zero A j 0 h' hAPD x0
    rw [hx0, A.cup_w1_unit0] at h0
    exact h0
  · intro m _
    refine ⟨rpBoundary_sq_zero m, rpCoboundary_sq_zero m, rp_apd_iff m⟩
