import OMAStatements.S_mo_394707

namespace OMA.P_mo_394707

open OMA.S_mo_394707

private theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  rcases le_total (0 : Rat) x with hx | hx
  · exact mul_nonneg hx hx
  · have hneg : (0 : Rat) ≤ -x := neg_nonneg.mpr hx
    have hmul : (0 : Rat) ≤ (-x) * (-x) := mul_nonneg hneg hneg
    rwa [neg_mul_neg] at hmul

private theorem finSum_congr :
    ∀ {m : Nat} {g₁ g₂ : Fin m → Rat},
      (∀ i : Fin m, g₁ i = g₂ i) → finSum m g₁ = finSum m g₂
  | 0, _, _, _ => rfl
  | m + 1, g₁, g₂, h => by
      show finSum m (fun i => g₁ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g₁ ⟨m, Nat.lt_succ_self m⟩ =
        finSum m (fun i => g₂ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g₂ ⟨m, Nat.lt_succ_self m⟩
      rw [finSum_congr (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_zero : ∀ (m : Nat), finSum m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by
      show finSum m (fun _ => 0) + 0 = 0
      rw [finSum_zero m, add_zero]

private theorem finSum_add :
    ∀ (m : Nat) (g₁ g₂ : Fin m → Rat),
      finSum m (fun i => g₁ i + g₂ i) = finSum m g₁ + finSum m g₂
  | 0, _, _ => by show (0 : Rat) = 0 + 0; rw [add_zero]
  | m + 1, g₁, g₂ => by
      show finSum m (fun i => g₁ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ + g₂ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
          (g₁ ⟨m, Nat.lt_succ_self m⟩ + g₂ ⟨m, Nat.lt_succ_self m⟩) =
        (finSum m (fun i => g₁ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g₁ ⟨m, Nat.lt_succ_self m⟩) +
        (finSum m (fun i => g₂ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g₂ ⟨m, Nat.lt_succ_self m⟩)
      rw [finSum_add m]
      ac_rfl

private theorem finSum_mul_left :
    ∀ (m : Nat) (c : Rat) (g : Fin m → Rat),
      finSum m (fun i => c * g i) = c * finSum m g
  | 0, c, _ => by show (0 : Rat) = c * 0; rw [mul_zero]
  | m + 1, c, g => by
      show finSum m (fun i => c * g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
          c * g ⟨m, Nat.lt_succ_self m⟩ =
        c * (finSum m (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g ⟨m, Nat.lt_succ_self m⟩)
      rw [finSum_mul_left m, mul_add]

private theorem finSum_mul_right :
    ∀ (m : Nat) (g : Fin m → Rat) (c : Rat),
      finSum m (fun i => g i * c) = finSum m g * c
  | 0, _, c => by show (0 : Rat) = 0 * c; rw [zero_mul]
  | m + 1, g, c => by
      show finSum m (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩ * c) +
          g ⟨m, Nat.lt_succ_self m⟩ * c =
        (finSum m (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g ⟨m, Nat.lt_succ_self m⟩) * c
      rw [finSum_mul_right m, add_mul]

private theorem finSum_nonneg :
    ∀ (m : Nat) (g : Fin m → Rat),
      (∀ i : Fin m, 0 ≤ g i) → 0 ≤ finSum m g
  | 0, _, _ => le_refl 0
  | m + 1, g, h => by
      show 0 ≤ finSum m (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g ⟨m, Nat.lt_succ_self m⟩
      exact add_nonneg (finSum_nonneg m _ (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (h ⟨m, Nat.lt_succ_self m⟩)

private theorem finSum_cast :
    ∀ (m : Nat) (g : Fin m → Nat),
      (finSumNat m g : Rat) = finSum m (fun i => (g i : Rat))
  | 0, _ => rfl
  | m + 1, g => by
      show ((finSumNat m (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
          g ⟨m, Nat.lt_succ_self m⟩ : Nat) : Rat) =
        finSum m (fun i => (g ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Rat)) +
          (g ⟨m, Nat.lt_succ_self m⟩ : Rat)
      rw [Nat.cast_add, finSum_cast m]

private theorem finSum_swap :
    ∀ (m k : Nat) (G : Fin m → Fin k → Rat),
      finSum m (fun i => finSum k (fun j => G i j)) =
      finSum k (fun j => finSum m (fun i => G i j))
  | 0, k, _ => by
      show (0 : Rat) = finSum k (fun _ => 0)
      rw [finSum_zero]
  | m + 1, k, G => by
      show finSum m (fun i => finSum k (fun j => G ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j)) +
          finSum k (fun j => G ⟨m, Nat.lt_succ_self m⟩ j) =
        finSum k (fun j =>
          finSum m (fun i => G ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j) +
            G ⟨m, Nat.lt_succ_self m⟩ j)
      rw [finSum_swap m k, ← finSum_add]

private theorem tracialState_ext {D : BratteliDiagram} {n : Nat}
    {τ₁ τ₂ : TracialState D n} (h : τ₁.weight = τ₂.weight) : τ₁ = τ₂ := by
  cases τ₁
  cases τ₂
  cases h
  rfl

private theorem afTracialState_ext {D : BratteliDiagram}
    {σ₁ σ₂ : AFTracialState D}
    (h : ∀ (n : Nat) (j : Fin (D.rank n)), (σ₁.level n).weight j = (σ₂.level n).weight j) :
    σ₁ = σ₂ := by
  cases σ₁ with
  | mk l₁ c₁ =>
    cases σ₂ with
    | mk l₂ c₂ =>
      have hl : l₁ = l₂ := by
        funext n
        apply tracialState_ext
        funext j
        exact h n j
      cases hl
      rfl

-- Part 1 proofs

private theorem pullback_valid (D : BratteliDiagram) (n : Nat) (τ : TracialState D (n + 1)) :
    (∀ j : Fin (D.rank n), 0 ≤ pullbackWeight D n τ.weight j) ∧
    finSum (D.rank n) (fun j => (blockDim D n j : Rat) * pullbackWeight D n τ.weight j) = 1 := by
  constructor
  · intro j
    unfold pullbackWeight
    apply finSum_nonneg
    intro i
    exact mul_nonneg (Nat.cast_nonneg _) (τ.nonneg i)
  · unfold pullbackWeight
    have hpush :
        finSum (D.rank n) (fun j =>
          (blockDim D n j : Rat) *
            finSum (D.rank (n + 1)) (fun i => (D.mult n i j : Rat) * τ.weight i)) =
        finSum (D.rank n) (fun j =>
          finSum (D.rank (n + 1)) (fun i =>
            (blockDim D n j : Rat) * ((D.mult n i j : Rat) * τ.weight i))) := by
      apply finSum_congr
      intro j
      rw [← finSum_mul_left]
    rw [hpush, finSum_swap]
    have hinner :
        finSum (D.rank (n + 1)) (fun i =>
          finSum (D.rank n) (fun j =>
            (blockDim D n j : Rat) * ((D.mult n i j : Rat) * τ.weight i))) =
        finSum (D.rank (n + 1)) (fun i => (blockDim D (n + 1) i : Rat) * τ.weight i) := by
      apply finSum_congr
      intro i
      have hterm :
          finSum (D.rank n) (fun j =>
            (blockDim D n j : Rat) * ((D.mult n i j : Rat) * τ.weight i)) =
          finSum (D.rank n) (fun j =>
            ((D.mult n i j * blockDim D n j : Nat) : Rat) * τ.weight i) := by
        apply finSum_congr
        intro j
        rw [Nat.cast_mul]
        ac_rfl
      rw [hterm, finSum_mul_right, ← finSum_cast]
      rfl
    rw [hinner]
    exact τ.normalized

private theorem pullback_affine (D : BratteliDiagram) (n : Nat)
    (w₁ w₂ : Fin (D.rank (n + 1)) → Rat) (t : Rat) (j : Fin (D.rank n)) :
    pullbackWeight D n (fun i => t * w₁ i + (1 - t) * w₂ i) j =
      t * pullbackWeight D n w₁ j + (1 - t) * pullbackWeight D n w₂ j := by
  unfold pullbackWeight
  have hsplit :
      finSum (D.rank (n + 1)) (fun i => (D.mult n i j : Rat) * (t * w₁ i + (1 - t) * w₂ i)) =
      finSum (D.rank (n + 1)) (fun i =>
        t * ((D.mult n i j : Rat) * w₁ i) + (1 - t) * ((D.mult n i j : Rat) * w₂ i)) := by
    apply finSum_congr
    intro i
    rw [mul_add]
    have h1 : (D.mult n i j : Rat) * (t * w₁ i) = t * ((D.mult n i j : Rat) * w₁ i) := by ac_rfl
    have h2 : (D.mult n i j : Rat) * ((1 - t) * w₂ i) =
        (1 - t) * ((D.mult n i j : Rat) * w₂ i) := by ac_rfl
    rw [h1, h2]
  rw [hsplit, finSum_add, finSum_mul_left, finSum_mul_left]

private theorem afTracial_convex (D : BratteliDiagram)
    (σ₁ σ₂ : AFTracialState D) (t : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ σ : AFTracialState D, ∀ (n : Nat) (j : Fin (D.rank n)),
      (σ.level n).weight j =
        t * (σ₁.level n).weight j + (1 - t) * (σ₂.level n).weight j := by
  have h1t : (0 : Rat) ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨⟨fun n => ⟨fun j => t * (σ₁.level n).weight j + (1 - t) * (σ₂.level n).weight j,
    fun j => add_nonneg (mul_nonneg ht0 ((σ₁.level n).nonneg j))
      (mul_nonneg h1t ((σ₂.level n).nonneg j)),
    ?_⟩, ?_⟩, fun _ _ => rfl⟩
  · have hstep :
        finSum (D.rank n) (fun j =>
          (blockDim D n j : Rat) *
            (t * (σ₁.level n).weight j + (1 - t) * (σ₂.level n).weight j)) =
        finSum (D.rank n) (fun j =>
          t * ((blockDim D n j : Rat) * (σ₁.level n).weight j) +
          (1 - t) * ((blockDim D n j : Rat) * (σ₂.level n).weight j)) := by
      apply finSum_congr
      intro j
      rw [mul_add]
      have h1 : (blockDim D n j : Rat) * (t * (σ₁.level n).weight j) =
          t * ((blockDim D n j : Rat) * (σ₁.level n).weight j) := by ac_rfl
      have h2 : (blockDim D n j : Rat) * ((1 - t) * (σ₂.level n).weight j) =
          (1 - t) * ((blockDim D n j : Rat) * (σ₂.level n).weight j) := by ac_rfl
      rw [h1, h2]
    rw [hstep, finSum_add, finSum_mul_left, finSum_mul_left,
      (σ₁.level n).normalized, (σ₂.level n).normalized, mul_one, mul_one,
      add_sub_cancel]
  · intro n j
    rw [pullback_affine, σ₁.compat n j, σ₂.compat n j]

private theorem afTracial_univ (D : BratteliDiagram) (X : Type)
    (f : (n : Nat) → X → TracialState D n)
    (hcompat : ∀ (n : Nat) (x : X) (j : Fin (D.rank n)),
      pullbackWeight D n (f (n + 1) x).weight j = (f n x).weight j) :
    ∃ u : X → AFTracialState D,
      (∀ (x : X) (n : Nat), (u x).level n = f n x) ∧
      (∀ (u' : X → AFTracialState D),
        (∀ (x : X) (n : Nat), (u' x).level n = f n x) → u' = u) := by
  refine ⟨fun x => ⟨fun n => f n x, fun n j => hcompat n x j⟩, fun _ _ => rfl, ?_⟩
  intro u' hu'
  funext x
  apply afTracialState_ext
  intro n j
  rw [hu' x n]

-- Part 2 proofs

private theorem pow2_pos_rat (n : Nat) : (0 : Rat) < ((2 ^ n : Nat) : Rat) := by
  have h : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  exact Nat.cast_pos.mpr h

private theorem pow2_ne_zero_rat (n : Nat) : ((2 ^ n : Nat) : Rat) ≠ 0 :=
  ne_of_gt (pow2_pos_rat n)

private theorem uhf2_blockDim :
    ∀ n : Nat, blockDim uhf2Diagram n ⟨0, Nat.zero_lt_one⟩ = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      show 0 + 2 * blockDim uhf2Diagram n ⟨0, Nat.zero_lt_one⟩ = 2 ^ (n + 1)
      rw [uhf2_blockDim n, Nat.zero_add, Nat.pow_succ, Nat.mul_comm]

private theorem uhf2_unique :
    ∃ σ : AFTracialState uhf2Diagram,
      (∀ n : Nat, (σ.level n).weight ⟨0, Nat.zero_lt_one⟩ = (1 : Rat) / ((2 ^ n : Nat) : Rat)) ∧
      (∀ σ' : AFTracialState uhf2Diagram, σ' = σ) := by
  let σ : AFTracialState uhf2Diagram :=
    { level := fun n =>
        { weight := fun _ => (1 : Rat) / ((2 ^ n : Nat) : Rat)
          nonneg := fun _ => div_nonneg (by decide : (0 : Rat) ≤ 1) (le_of_lt (pow2_pos_rat n))
          normalized := by
            show (0 : Rat) + (blockDim uhf2Diagram n ⟨0, Nat.zero_lt_one⟩ : Rat) *
              ((1 : Rat) / ((2 ^ n : Nat) : Rat)) = 1
            rw [zero_add, uhf2_blockDim n, mul_one_div_cancel (pow2_ne_zero_rat n)] }
      compat := fun n j => by
        show (0 : Rat) + ((2 : Nat) : Rat) * ((1 : Rat) / ((2 ^ (n + 1) : Nat) : Rat)) =
          (1 : Rat) / ((2 ^ n : Nat) : Rat)
        rw [zero_add, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.cast_mul]
        have h2 : ((2 : Nat) : Rat) ≠ 0 := by decide
        have hpn : ((2 ^ n : Nat) : Rat) ≠ 0 := pow2_ne_zero_rat n
        rw [mul_one_div, div_eq_div_iff (mul_ne_zero h2 hpn) hpn, one_mul, mul_comm] }
  refine ⟨σ, fun _ => rfl, ?_⟩
  intro σ'
  apply afTracialState_ext
  intro n j
  have hj : j = ⟨0, Nat.zero_lt_one⟩ := by
    cases j with
    | mk v hv =>
      change v < 1 at hv
      have hv0 : v = 0 := by omega
      subst hv0
      rfl
  subst hj
  have hnorm := (σ'.level n).normalized
  change (0 : Rat) + (blockDim uhf2Diagram n ⟨0, Nat.zero_lt_one⟩ : Rat) *
    (σ'.level n).weight ⟨0, Nat.zero_lt_one⟩ = 1 at hnorm
  rw [zero_add, uhf2_blockDim n] at hnorm
  have hpn : ((2 ^ n : Nat) : Rat) ≠ 0 := pow2_ne_zero_rat n
  exact eq_div_of_mul_eq hpn (by rw [mul_comm]; exact hnorm)

private theorem twoBranch_blockDim :
    ∀ (n : Nat) (j : Fin (twoBranchDiagram.rank n)), blockDim twoBranchDiagram n j = 2 ^ n
  | 0, _ => rfl
  | n + 1, ⟨0, _⟩ => by
      show ((0 + 2 * blockDim twoBranchDiagram n ⟨0, Nat.zero_lt_two⟩) +
        0 * blockDim twoBranchDiagram n ⟨1, Nat.lt_succ_self 1⟩) = 2 ^ (n + 1)
      rw [twoBranch_blockDim n ⟨0, Nat.zero_lt_two⟩, Nat.zero_add, Nat.zero_mul, Nat.add_zero,
        Nat.pow_succ, Nat.mul_comm]
  | n + 1, ⟨1, _⟩ => by
      show ((0 + 0 * blockDim twoBranchDiagram n ⟨0, Nat.zero_lt_two⟩) +
        2 * blockDim twoBranchDiagram n ⟨1, Nat.lt_succ_self 1⟩) = 2 ^ (n + 1)
      rw [twoBranch_blockDim n ⟨1, Nat.lt_succ_self 1⟩, Nat.zero_mul, Nat.zero_add,
        Nat.pow_succ, Nat.mul_comm]

private theorem twoBranch_param (p : Rat) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ σ : AFTracialState twoBranchDiagram,
      (∀ n : Nat,
        (σ.level n).weight ⟨0, Nat.zero_lt_two⟩ = p / ((2 ^ n : Nat) : Rat) ∧
        (σ.level n).weight ⟨1, Nat.lt_succ_self 1⟩ = (1 - p) / ((2 ^ n : Nat) : Rat)) ∧
      (∀ σ' : AFTracialState twoBranchDiagram,
        (σ'.level 0).weight ⟨0, Nat.zero_lt_two⟩ = p → σ' = σ) := by
  have h1p : (0 : Rat) ≤ 1 - p := sub_nonneg.mpr hp1
  let w : (n : Nat) → Fin 2 → Rat := fun n j =>
    if j.1 = 0 then p / ((2 ^ n : Nat) : Rat) else (1 - p) / ((2 ^ n : Nat) : Rat)
  let σ : AFTracialState twoBranchDiagram :=
    { level := fun n =>
        { weight := w n
          nonneg := fun j => by
            dsimp only [w]
            split
            · exact div_nonneg hp0 (le_of_lt (pow2_pos_rat n))
            · exact div_nonneg h1p (le_of_lt (pow2_pos_rat n))
          normalized := by
            show ((0 : Rat) +
                (blockDim twoBranchDiagram n ⟨0, Nat.zero_lt_two⟩ : Rat) *
                  (p / ((2 ^ n : Nat) : Rat))) +
              (blockDim twoBranchDiagram n ⟨1, Nat.lt_succ_self 1⟩ : Rat) *
                ((1 - p) / ((2 ^ n : Nat) : Rat)) = 1
            rw [zero_add, twoBranch_blockDim n ⟨0, Nat.zero_lt_two⟩,
              twoBranch_blockDim n ⟨1, Nat.lt_succ_self 1⟩]
            have hpn : ((2 ^ n : Nat) : Rat) ≠ 0 := pow2_ne_zero_rat n
            rw [mul_div_cancel₀ _ hpn, mul_div_cancel₀ _ hpn, add_sub_cancel] }
      compat := fun n j => by
        have h2 : ((2 : Nat) : Rat) ≠ 0 := by decide
        have hpn : ((2 ^ n : Nat) : Rat) ≠ 0 := pow2_ne_zero_rat n
        have hmul : ∀ x : Rat, ((2 : Nat) : Rat) * (x / ((2 ^ (n + 1) : Nat) : Rat)) =
            x / ((2 ^ n : Nat) : Rat) := by
          intro x
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.cast_mul, mul_div_assoc',
            div_eq_div_iff (mul_ne_zero h2 hpn) hpn]
          ac_rfl
        cases j with
        | mk v hv =>
          change v < 2 at hv
          have hv01 : v = 0 ∨ v = 1 := by omega
          rcases hv01 with rfl | rfl
          · show ((0 : Rat) + ((2 : Nat) : Rat) * (p / ((2 ^ (n + 1) : Nat) : Rat))) +
              ((0 : Nat) : Rat) * ((1 - p) / ((2 ^ (n + 1) : Nat) : Rat)) =
              p / ((2 ^ n : Nat) : Rat)
            rw [zero_add, Nat.cast_zero, zero_mul, add_zero, hmul]
          · show ((0 : Rat) + ((0 : Nat) : Rat) * (p / ((2 ^ (n + 1) : Nat) : Rat))) +
              ((2 : Nat) : Rat) * ((1 - p) / ((2 ^ (n + 1) : Nat) : Rat)) =
              (1 - p) / ((2 ^ n : Nat) : Rat)
            rw [Nat.cast_zero, zero_mul, add_zero, zero_add, hmul] }
  refine ⟨σ, fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro σ' h0
  have h01 : (σ'.level 0).weight ⟨1, Nat.lt_succ_self 1⟩ = 1 - p := by
    have hnorm := (σ'.level 0).normalized
    change ((0 : Rat) + ((1 : Nat) : Rat) * (σ'.level 0).weight ⟨0, Nat.zero_lt_two⟩) +
      ((1 : Nat) : Rat) * (σ'.level 0).weight ⟨1, Nat.lt_succ_self 1⟩ = 1 at hnorm
    rw [zero_add, Nat.cast_one, one_mul, one_mul, h0] at hnorm
    exact eq_sub_of_add_eq' hnorm
  have hall : ∀ n : Nat,
      (σ'.level n).weight ⟨0, Nat.zero_lt_two⟩ = p / ((2 ^ n : Nat) : Rat) ∧
      (σ'.level n).weight ⟨1, Nat.lt_succ_self 1⟩ = (1 - p) / ((2 ^ n : Nat) : Rat) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.pow_zero, Nat.cast_one, div_one, div_one]
      exact ⟨h0, h01⟩
    | succ n ih =>
      have hc0 := σ'.compat n ⟨0, Nat.zero_lt_two⟩
      have hc1 := σ'.compat n ⟨1, Nat.lt_succ_self 1⟩
      change ((0 : Rat) + ((2 : Nat) : Rat) * (σ'.level (n + 1)).weight ⟨0, Nat.zero_lt_two⟩) +
        ((0 : Nat) : Rat) * (σ'.level (n + 1)).weight ⟨1, Nat.lt_succ_self 1⟩ =
        (σ'.level n).weight ⟨0, Nat.zero_lt_two⟩ at hc0
      change ((0 : Rat) + ((0 : Nat) : Rat) * (σ'.level (n + 1)).weight ⟨0, Nat.zero_lt_two⟩) +
        ((2 : Nat) : Rat) * (σ'.level (n + 1)).weight ⟨1, Nat.lt_succ_self 1⟩ =
        (σ'.level n).weight ⟨1, Nat.lt_succ_self 1⟩ at hc1
      rw [zero_add, Nat.cast_zero, zero_mul, add_zero, ih.1] at hc0
      rw [Nat.cast_zero, zero_mul, add_zero, zero_add, ih.2] at hc1
      have h2 : ((2 : Nat) : Rat) ≠ 0 := by decide
      have hpn : ((2 ^ n : Nat) : Rat) ≠ 0 := pow2_ne_zero_rat n
      have hdiv : ∀ (y x : Rat), ((2 : Nat) : Rat) * y = x / ((2 ^ n : Nat) : Rat) →
          y = x / ((2 ^ (n + 1) : Nat) : Rat) := by
        intro y x hxy
        apply eq_div_of_mul_eq (pow2_ne_zero_rat (n + 1))
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.cast_mul]
        calc
          y * (((2 : Nat) : Rat) * ((2 ^ n : Nat) : Rat))
              = (((2 : Nat) : Rat) * y) * ((2 ^ n : Nat) : Rat) := by ac_rfl
          _ = (x / ((2 ^ n : Nat) : Rat)) * ((2 ^ n : Nat) : Rat) := by rw [hxy]
          _ = x := div_mul_cancel₀ x hpn
      exact ⟨hdiv _ _ hc0, hdiv _ _ hc1⟩
  apply afTracialState_ext
  intro n j
  cases j with
  | mk v hv =>
    change v < 2 at hv
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl
    · exact (hall n).1
    · exact (hall n).2

-- Part 3 proofs

private theorem finSum2_expand (g : Fin 2 → Rat) :
    finSum 2 g = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := by
  show ((0 : Rat) + g ⟨0, by decide⟩) + g ⟨1, by decide⟩ = g ⟨0, by decide⟩ + g ⟨1, by decide⟩
  rw [zero_add]

private theorem finSum4_expand (g : Fin 4 → Rat) :
    finSum 4 g = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ := by
  show ((((0 : Rat) + g ⟨0, by decide⟩) + g ⟨1, by decide⟩) + g ⟨2, by decide⟩) +
      g ⟨3, by decide⟩ =
    g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩
  rw [zero_add]

private theorem two_ne_zero_rat : (2 : Rat) ≠ 0 := by
  simp

private theorem half_nonneg : (0 : Rat) ≤ 1 / 2 := by
  exact div_nonneg zero_le_one (by simp)

private theorem half_add_half : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
  rw [← two_mul, mul_inv_cancel₀ two_ne_zero_rat]

private theorem half_sq_add_half_sq :
    (2 : Rat)⁻¹ * (2 : Rat)⁻¹ + (2 : Rat)⁻¹ * (2 : Rat)⁻¹ = (2 : Rat)⁻¹ := by
  rw [← mul_add, half_add_half, mul_one]

private theorem pullbackMat_state (B : Mat4) (hB : IsState4 B) :
    IsState2 (pullbackMat B) := by
  obtain ⟨hsym, hpsd, htr⟩ := hB
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold pullbackMat
    rw [hsym ⟨i.1, _⟩ ⟨j.1, _⟩, hsym ⟨i.1 + 2, _⟩ ⟨j.1 + 2, _⟩]
  · intro v
    let v1 : Fin 4 → Rat := fun a =>
      if h : a.1 < 2 then v ⟨a.1, h⟩ else 0
    let v2 : Fin 4 → Rat := fun a =>
      if h : 2 ≤ a.1 then v ⟨a.1 - 2, by omega⟩ else 0
    have hq1 := hpsd v1
    have hq2 := hpsd v2
    have hsum : (0 : Rat) ≤
        finSum 4 (fun a => finSum 4 (fun b => v1 a * B a b * v1 b)) +
        finSum 4 (fun a => finSum 4 (fun b => v2 a * B a b * v2 b)) :=
      add_nonneg hq1 hq2
    have heq :
        finSum 2 (fun i => finSum 2 (fun j => v i * pullbackMat B i j * v j)) =
        finSum 4 (fun a => finSum 4 (fun b => v1 a * B a b * v1 b)) +
        finSum 4 (fun a => finSum 4 (fun b => v2 a * B a b * v2 b)) := by
      simp only [finSum2_expand, finSum4_expand, pullbackMat, v1, v2]
      have h3lt : ¬ ((3 : Nat) < 2) := by decide
      have h0ge : ¬ ((2 : Nat) ≤ 0) := by decide
      have h1ge : ¬ ((2 : Nat) ≤ 1) := by decide
      have h3ge : (2 : Nat) ≤ 3 := by decide
      simp only [Nat.lt_irrefl, Nat.zero_lt_two, Nat.one_lt_two, Nat.le_refl,
        h3lt, h0ge, h1ge, h3ge, ↓reduceDIte, zero_mul, mul_zero, add_zero, zero_add,
        mul_add, add_mul]
      have h12 : (⟨1 + 2, by decide⟩ : Fin 4) = ⟨3, by decide⟩ := rfl
      have h22 : (⟨2 - 2, by decide⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
      have h32 : (⟨3 - 2, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
      simp only [h12, h22, h32]
      ac_rfl
    rw [heq]
    exact hsum
  · unfold tr2 pullbackMat
    unfold tr4 at htr
    rw [finSum2_expand]
    rw [finSum4_expand] at htr
    calc
      (B ⟨0, by decide⟩ ⟨0, by decide⟩ + B ⟨2, by decide⟩ ⟨2, by decide⟩) +
          (B ⟨1, by decide⟩ ⟨1, by decide⟩ + B ⟨3, by decide⟩ ⟨3, by decide⟩)
          = B ⟨0, by decide⟩ ⟨0, by decide⟩ + B ⟨1, by decide⟩ ⟨1, by decide⟩ +
            B ⟨2, by decide⟩ ⟨2, by decide⟩ + B ⟨3, by decide⟩ ⟨3, by decide⟩ := by ac_rfl
      _ = 1 := htr

private theorem pullbackMat_affine (B₁ B₂ : Mat4) (t : Rat) (i j : Fin 2) :
    pullbackMat (fun a b => t * B₁ a b + (1 - t) * B₂ a b) i j =
      t * pullbackMat B₁ i j + (1 - t) * pullbackMat B₂ i j := by
  dsimp only [pullbackMat]
  rw [mul_add, mul_add]
  ac_rfl

private def rho4 : Mat4 :=
  fun i j => if (i.1 = 0 ∨ i.1 = 3) ∧ (j.1 = 0 ∨ j.1 = 3) then (1 / 2 : Rat) else 0

private def projE1 : Mat2 :=
  fun i j => if i.1 = 0 ∧ j.1 = 0 then (1 : Rat) else 0

private def projE2 : Mat2 :=
  fun i j => if i.1 = 1 ∧ j.1 = 1 then (1 : Rat) else 0

private theorem rho4_pure : IsPureState4 rho4 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    unfold rho4
    simp only [and_comm]
  · intro v
    have hq :
        finSum 4 (fun i => finSum 4 (fun j => v i * rho4 i j * v j)) =
        (1 / 2 : Rat) * ((v ⟨0, by decide⟩ + v ⟨3, by decide⟩) *
          (v ⟨0, by decide⟩ + v ⟨3, by decide⟩)) := by
      simp only [finSum4_expand, rho4]
      simp only [Nat.reduceEqDiff, or_self, false_and, and_false, or_false, or_true, and_self,
        ↓reduceIte, zero_mul, mul_zero, add_zero, mul_add, add_mul]
      ac_rfl
    rw [hq]
    exact mul_nonneg half_nonneg (rat_sq_nonneg _)
  · simp [tr4, finSum4_expand, rho4]
    exact half_add_half
  · funext i k
    cases i with
    | mk iv ih =>
      cases k with
      | mk kv kh =>
        have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
        have hk : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
        rcases hi with rfl | rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl | rfl <;>
          (simp [mul4, finSum4_expand, rho4]; try exact half_sq_add_half_sq)

private theorem projE1_pure : IsPureState2 projE1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    unfold projE1
    simp only [and_comm]
  · intro v
    have hq :
        finSum 2 (fun i => finSum 2 (fun j => v i * projE1 i j * v j)) =
        v ⟨0, by decide⟩ * v ⟨0, by decide⟩ := by
      simp [finSum2_expand, projE1]
    rw [hq]
    exact rat_sq_nonneg _
  · simp [tr2, finSum2_expand, projE1]
  · funext i k
    cases i with
    | mk iv ih =>
      cases k with
      | mk kv kh =>
        have hi : iv = 0 ∨ iv = 1 := by omega
        have hk : kv = 0 ∨ kv = 1 := by omega
        rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;>
          simp [mul2, finSum2_expand, projE1]

private theorem projE2_pure : IsPureState2 projE2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    unfold projE2
    simp only [and_comm]
  · intro v
    have hq :
        finSum 2 (fun i => finSum 2 (fun j => v i * projE2 i j * v j)) =
        v ⟨1, by decide⟩ * v ⟨1, by decide⟩ := by
      simp [finSum2_expand, projE2]
    rw [hq]
    exact rat_sq_nonneg _
  · simp [tr2, finSum2_expand, projE2]
  · funext i k
    cases i with
    | mk iv ih =>
      cases k with
      | mk kv kh =>
        have hi : iv = 0 ∨ iv = 1 := by omega
        have hk : kv = 0 ∨ kv = 1 := by omega
        rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;>
          simp [mul2, finSum2_expand, projE2]

private theorem pure_not_preserved :
    ∃ (ρ₄ : Mat4) (P₁ P₂ : Mat2),
      IsPureState4 ρ₄ ∧
      ¬ IsPureState2 (pullbackMat ρ₄) ∧
      IsPureState2 P₁ ∧ IsPureState2 P₂ ∧ P₁ ≠ P₂ ∧
      ∀ i j : Fin 2, pullbackMat ρ₄ i j = (1 / 2 : Rat) * P₁ i j + (1 / 2 : Rat) * P₂ i j := by
  refine ⟨rho4, projE1, projE2, rho4_pure, ?_, projE1_pure, projE2_pure, ?_, ?_⟩
  · intro h
    have hidem := congrFun (congrFun h.2 ⟨0, by decide⟩) ⟨0, by decide⟩
    simp [mul2, finSum2_expand, pullbackMat, rho4] at hidem
  · intro heq
    have h00 := congrFun (congrFun heq ⟨0, by decide⟩) ⟨0, by decide⟩
    simp [projE1, projE2] at h00
  · intro i j
    cases i with
    | mk iv ih =>
      cases j with
      | mk kv kh =>
        have hi : iv = 0 ∨ iv = 1 := by omega
        have hk : kv = 0 ∨ kv = 1 := by omega
        rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;>
          simp [pullbackMat, rho4, projE1, projE2]

end OMA.P_mo_394707

theorem OMA.solution : type_of% @OMA.S_mo_394707.main :=
  ⟨⟨OMA.P_mo_394707.pullback_valid,
    OMA.P_mo_394707.pullback_affine,
    OMA.P_mo_394707.afTracial_convex,
    OMA.P_mo_394707.afTracial_univ⟩,
   ⟨OMA.P_mo_394707.uhf2_blockDim,
    OMA.P_mo_394707.uhf2_unique,
    OMA.P_mo_394707.twoBranch_param⟩,
   ⟨OMA.P_mo_394707.pullbackMat_state,
    OMA.P_mo_394707.pullbackMat_affine,
    OMA.P_mo_394707.pure_not_preserved⟩⟩
