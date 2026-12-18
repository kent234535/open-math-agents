import OMAStatements.S_mo_298868
import Mathlib.Init

/-!
# Proof of MathOverflow 298868: Finite generation of `K₀` and the Cuntz algebra `O_n`

Constructive, zero-`Classical.choice` proof of all parts of `OMA.S_mo_298868.main`
in pure `Mathlib.Init`.
-/

open OMA.S_mo_298868

/-! ## 1. Grothendieck group finite-generation criterion & Cuntz torsion -/

private theorem k0_fg_criterion (M : CommMonoidM) (gens : List M.Carrier)
    (hgen : ∀ m : M.Carrier, ∃ c : List (Nat × M.Carrier),
      (∀ p ∈ c, p.2 ∈ gens) ∧ monLinComb M c = m)
    (a b : M.Carrier) :
    ∃ pos neg : List (Nat × M.Carrier),
      (∀ p ∈ pos, p.2 ∈ gens) ∧ (∀ p ∈ neg, p.2 ∈ gens) ∧
      K0Eq M (a, b) (monLinComb M pos, monLinComb M neg) := by
  rcases hgen a with ⟨pos, hpos, ha⟩
  rcases hgen b with ⟨neg, hneg, hb⟩
  refine ⟨pos, neg, hpos, hneg, M.zero, ?_⟩
  rw [ha, hb]

private theorem cuntz_torsion_k0 (M : CommMonoidM) (n : Nat) (u : M.Carrier)
    (hn : 2 ≤ n) (hcuntz : monSmul M n u = u) :
    K0Eq M (monSmul M (n - 1) u, M.zero) (M.zero, M.zero) := by
  refine ⟨u, ?_⟩
  have h1 : M.add (monSmul M (n - 1) u) M.zero = monSmul M (n - 1) u := by
    rw [M.add_comm, M.zero_add]
  have h2 : M.add M.zero M.zero = M.zero := M.zero_add M.zero
  rw [h1, h2, M.zero_add]
  have hsucc : n = (n - 1) + 1 := by omega
  have hsmul : monSmul M ((n - 1) + 1) u = M.add (monSmul M (n - 1) u) u := rfl
  rw [← hsmul, ← hsucc, hcuntz]

/-! ## 2. Basic arithmetic for `ℤ[1/n]` -/

private theorem natIntPow_add (n a b : Nat) :
    natIntPow n (a + b) = natIntPow n a * natIntPow n b := by
  induction b with
  | zero =>
    change natIntPow n a = natIntPow n a * 1
    rw [Int.mul_one]
  | succ b ih =>
    change natIntPow n (a + b) * (n : Int) = natIntPow n a * (natIntPow n b * (n : Int))
    rw [ih, Int.mul_assoc]

private theorem natIntPow_pos (n : Nat) (hn : 2 ≤ n) (k : Nat) :
    0 < natIntPow n k := by
  induction k with
  | zero =>
    dsimp [natIntPow]
    omega
  | succ k ih =>
    dsimp [natIntPow]
    exact Int.mul_pos ih (by omega)

private theorem int_mul_cancel_right (a b c : Int) (hc : 0 < c)
    (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [Int.sub_mul, h]
    omega
  rcases Int.mul_eq_zero.mp hsub with hab | hc0
  · omega
  · omega

private theorem nadEq_trans (n : Nat) (hn : 2 ≤ n) (x y z : Int × Nat)
    (hxy : NadEq n x y) (hyz : NadEq n y z) : NadEq n x z := by
  dsimp [NadEq] at hxy hyz ⊢
  apply int_mul_cancel_right _ _ (natIntPow n y.2) (natIntPow_pos n hn y.2)
  calc x.1 * natIntPow n z.2 * natIntPow n y.2
      = (x.1 * natIntPow n y.2) * natIntPow n z.2 := by
        rw [Int.mul_assoc, Int.mul_comm (natIntPow n z.2) (natIntPow n y.2), ← Int.mul_assoc]
    _ = (y.1 * natIntPow n x.2) * natIntPow n z.2 := by rw [hxy]
    _ = (y.1 * natIntPow n z.2) * natIntPow n x.2 := by
        rw [Int.mul_assoc, Int.mul_comm (natIntPow n x.2) (natIntPow n z.2), ← Int.mul_assoc]
    _ = (z.1 * natIntPow n y.2) * natIntPow n x.2 := by rw [hyz]
    _ = z.1 * natIntPow n x.2 * natIntPow n y.2 := by
        rw [Int.mul_assoc, Int.mul_comm (natIntPow n y.2) (natIntPow n x.2), ← Int.mul_assoc]

private theorem nadAdd_congr (n : Nat) (x₁ x₂ y₁ y₂ : Int × Nat)
    (hx : NadEq n x₁ x₂) (hy : NadEq n y₁ y₂) :
    NadEq n (nadAdd n x₁ y₁) (nadAdd n x₂ y₂) := by
  dsimp [NadEq, nadAdd] at hx hy ⊢
  rw [natIntPow_add, natIntPow_add, Int.add_mul, Int.add_mul]
  have h1 : (x₁.1 * natIntPow n y₁.2) * (natIntPow n x₂.2 * natIntPow n y₂.2) =
      (x₂.1 * natIntPow n y₂.2) * (natIntPow n x₁.2 * natIntPow n y₁.2) := by
    calc (x₁.1 * natIntPow n y₁.2) * (natIntPow n x₂.2 * natIntPow n y₂.2)
        = (x₁.1 * natIntPow n x₂.2) * (natIntPow n y₁.2 * natIntPow n y₂.2) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (natIntPow n y₁.2),
              Int.mul_comm (natIntPow n y₁.2) (natIntPow n x₂.2),
              Int.mul_assoc (natIntPow n x₂.2), ← Int.mul_assoc]
      _ = (x₂.1 * natIntPow n x₁.2) * (natIntPow n y₁.2 * natIntPow n y₂.2) := by rw [hx]
      _ = (x₂.1 * natIntPow n y₂.2) * (natIntPow n x₁.2 * natIntPow n y₁.2) := by
          rw [Int.mul_comm (natIntPow n y₁.2) (natIntPow n y₂.2),
              Int.mul_assoc, ← Int.mul_assoc (natIntPow n x₁.2),
              Int.mul_comm (natIntPow n x₁.2) (natIntPow n y₂.2),
              Int.mul_assoc (natIntPow n y₂.2), ← Int.mul_assoc]
  have h2 : (y₁.1 * natIntPow n x₁.2) * (natIntPow n x₂.2 * natIntPow n y₂.2) =
      (y₂.1 * natIntPow n x₂.2) * (natIntPow n x₁.2 * natIntPow n y₁.2) := by
    calc (y₁.1 * natIntPow n x₁.2) * (natIntPow n x₂.2 * natIntPow n y₂.2)
        = (y₁.1 * natIntPow n y₂.2) * (natIntPow n x₁.2 * natIntPow n x₂.2) := by
          rw [Int.mul_comm (natIntPow n x₂.2) (natIntPow n y₂.2),
              Int.mul_assoc, ← Int.mul_assoc (natIntPow n x₁.2),
              Int.mul_comm (natIntPow n x₁.2) (natIntPow n y₂.2),
              Int.mul_assoc (natIntPow n y₂.2), ← Int.mul_assoc]
      _ = (y₂.1 * natIntPow n y₁.2) * (natIntPow n x₁.2 * natIntPow n x₂.2) := by rw [hy]
      _ = (y₂.1 * natIntPow n x₂.2) * (natIntPow n x₁.2 * natIntPow n y₁.2) := by
          rw [Int.mul_comm (natIntPow n x₁.2) (natIntPow n x₂.2),
              Int.mul_assoc, ← Int.mul_assoc (natIntPow n y₁.2),
              Int.mul_comm (natIntPow n y₁.2) (natIntPow n x₂.2),
              Int.mul_assoc (natIntPow n x₂.2), ← Int.mul_assoc,
              Int.mul_comm (natIntPow n y₁.2) (natIntPow n x₁.2)]
  rw [h1, h2]

/-! ## 3. Exact Pimsner–Voiculescu sequence on `ℤ[1/n]` -/

private theorem pv_step_num (n : Nat) (c : Int) (m : Nat) :
    c * natIntPow n (m + 1) + -c * natIntPow n m =
      c * ((n : Int) - 1) * natIntPow n m := by
  dsimp [natIntPow]
  rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.neg_mul]
  rw [← Int.mul_assoc, Int.mul_assoc c (natIntPow n m) (n : Int),
      Int.mul_comm (natIntPow n m) (n : Int), ← Int.mul_assoc]
  omega

private theorem pv_injective (n : Nat) (y : Int × Nat) (hn : 2 ≤ n)
    (h : NadEq n (nadAdd n y (nadNeg (cuntzEndo y))) (0, 0)) :
    NadEq n y (0, 0) := by
  rcases y with ⟨c, m⟩
  dsimp [NadEq, nadAdd, nadNeg, cuntzEndo] at h ⊢
  rw [Int.zero_mul] at h
  rw [Int.zero_mul]
  change (c * natIntPow n (m + 1) + -c * natIntPow n m) * 1 = 0 at h
  rw [Int.mul_one, pv_step_num] at h
  have hnm : 0 < ((n : Int) - 1) * natIntPow n m :=
    Int.mul_pos (by omega) (natIntPow_pos n hn m)
  rw [Int.mul_assoc] at h
  rcases Int.mul_eq_zero.mp h with hc | hpos
  · rw [hc, Int.zero_mul]
  · omega

private def geomSum (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => 1 + (n : Int) * geomSum n k

private theorem geomSum_mul (n k : Nat) :
    ((n : Int) - 1) * geomSum n k = natIntPow n k - 1 := by
  induction k with
  | zero =>
    dsimp [geomSum, natIntPow]
    rw [Int.mul_zero]
  | succ k ih =>
    dsimp [geomSum, natIntPow]
    rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc,
        Int.mul_comm ((n : Int) - 1) (n : Int), Int.mul_assoc, ih,
        Int.mul_sub, Int.mul_one, Int.mul_comm (n : Int) (natIntPow n k)]
    omega

private theorem pv_surjective (n : Nat) (a : Int) (k : Nat) (_hn : 2 ≤ n) :
    InPVImage n (nadAdd n (a, k) (nadNeg (a, 0))) := by
  cases k with
  | zero =>
    refine ⟨(0, 0), ?_⟩
    dsimp [NadEq, nadAdd, nadNeg, cuntzEndo, natIntPow]
    omega
  | succ m =>
    let c : Int := -a * geomSum n (m + 1)
    refine ⟨(c, m), ?_⟩
    dsimp [NadEq, nadAdd, nadNeg, cuntzEndo]
    rw [pv_step_num]
    have hc : c * ((n : Int) - 1) = a * 1 + -a * natIntPow n (m + 1) := by
      dsimp only [c]
      rw [Int.mul_assoc, Int.mul_comm (geomSum n (m + 1)) ((n : Int) - 1),
          geomSum_mul, Int.neg_mul, Int.mul_sub, Int.mul_one, Int.neg_mul]
      omega
    rw [hc, Int.mul_assoc]
    have hpow : natIntPow n (m + (m + 1)) = natIntPow n m * natIntPow n (m + 1) := by
      rw [← natIntPow_add]
    rw [hpow]
    rfl

private theorem pv_kernel_iff (n : Nat) (a : Int) (hn : 2 ≤ n) :
    InPVImage n (a, 0) ↔ ∃ q : Int, a = ((n : Int) - 1) * q := by
  constructor
  · rintro ⟨⟨c, m⟩, h⟩
    dsimp [NadEq, nadAdd, nadNeg, cuntzEndo] at h
    rw [pv_step_num] at h
    have hpow : natIntPow n (m + (m + 1)) = natIntPow n (m + 1) * natIntPow n m := by
      rw [← natIntPow_add]
      have heq : m + (m + 1) = (m + 1) + m := by omega
      rw [heq]
    rw [hpow] at h
    change a * (natIntPow n (m + 1) * natIntPow n m) =
      c * ((n : Int) - 1) * natIntPow n m * 1 at h
    rw [Int.mul_one, ← Int.mul_assoc] at h
    have h1 : a * natIntPow n (m + 1) = c * ((n : Int) - 1) :=
      int_mul_cancel_right _ _ (natIntPow n m) (natIntPow_pos n hn m) h
    have hgs : natIntPow n (m + 1) = 1 + ((n : Int) - 1) * geomSum n (m + 1) := by
      have hg := geomSum_mul n (m + 1)
      omega
    refine ⟨c - a * geomSum n (m + 1), ?_⟩
    rw [hgs, Int.mul_add, Int.mul_one] at h1
    rw [Int.mul_sub, Int.mul_comm ((n : Int) - 1) c,
        ← Int.mul_assoc, Int.mul_comm ((n : Int) - 1) a, Int.mul_assoc]
    omega
  · rintro ⟨q, hq⟩
    refine ⟨(q * (n : Int), 0), ?_⟩
    dsimp [NadEq, nadAdd, nadNeg, cuntzEndo]
    rw [pv_step_num]
    change a * natIntPow n (0 + 1) = q * (n : Int) * ((n : Int) - 1) * 1 * 1
    dsimp [natIntPow]
    rw [hq, Int.one_mul, Int.mul_one, Int.mul_one, Int.mul_assoc,
        Int.mul_comm ((n : Int) - 1) (q * (n : Int))]

/-! ## 4. Non-finitely-generated UHF core `ℤ[1/n]` -/

private theorem mem_le_maxDenom (x : Int × Nat) (fs : List (Int × Nat))
    (hx : x ∈ fs) : x.2 ≤ maxDenom fs := by
  induction fs with
  | nil => cases hx
  | cons y rest ih =>
    cases hx with
    | head =>
      dsimp [maxDenom]
      exact Nat.le_max_left _ _
    | tail _ hmem =>
      have hrest := ih hmem
      dsimp [maxDenom]
      exact Nat.le_trans hrest (Nat.le_max_right _ _)

private theorem nadLinComb_common_denom (n : Nat) (hn : 2 ≤ n)
    (fs : List (Int × Nat)) (comb : List (Int × (Int × Nat)))
    (hmem : ∀ p ∈ comb, p.2 ∈ fs) :
    ∃ num : Int, NadEq n (nadLinComb n comb) (num, maxDenom fs) := by
  induction comb with
  | nil =>
    refine ⟨0, ?_⟩
    dsimp [nadLinComb, NadEq]
    rw [Int.zero_mul, Int.zero_mul]
  | cons p rest ih =>
    rcases p with ⟨c, ⟨b, l⟩⟩
    have hl : l ≤ maxDenom fs := mem_le_maxDenom (b, l) fs (hmem (c, (b, l)) (List.Mem.head _))
    rcases ih (fun q hq => hmem q (List.Mem.tail _ hq)) with ⟨num_rest, hrest⟩
    let M := maxDenom fs
    let num1 : Int := c * b * natIntPow n (M - l)
    have h1 : NadEq n (c * b, l) (num1, M) := by
      dsimp [NadEq, num1]
      rw [Int.mul_assoc (c * b), ← natIntPow_add]
      have heq : M - l + l = M := by omega
      rw [heq]
    have hadd : NadEq n (nadAdd n (c * b, l) (nadLinComb n rest))
        (nadAdd n (num1, M) (num_rest, M)) :=
      nadAdd_congr n _ _ _ _ h1 hrest
    have hcollapse : NadEq n (nadAdd n (num1, M) (num_rest, M)) (num1 + num_rest, M) := by
      dsimp [NadEq, nadAdd]
      rw [natIntPow_add, ← Int.add_mul, Int.mul_assoc]
    refine ⟨num1 + num_rest, ?_⟩
    dsimp [nadLinComb]
    exact nadEq_trans n hn _ _ _ hadd hcollapse

private theorem uhf_not_fg (n : Nat) (fs : List (Int × Nat))
    (comb : List (Int × (Int × Nat))) (hn : 2 ≤ n)
    (hmem : ∀ p ∈ comb, p.2 ∈ fs) :
    ¬ NadEq n (1, maxDenom fs + 1) (nadLinComb n comb) := by
  intro heq
  rcases nadLinComb_common_denom n hn fs comb hmem with ⟨num, hnum⟩
  have htrans : NadEq n (1, maxDenom fs + 1) (num, maxDenom fs) :=
    nadEq_trans n hn _ _ _ heq hnum
  dsimp [NadEq] at htrans
  change 1 * natIntPow n (maxDenom fs) =
    num * (natIntPow n (maxDenom fs) * (n : Int)) at htrans
  rw [Int.one_mul, Int.mul_comm (natIntPow n (maxDenom fs)) (n : Int),
      ← Int.mul_assoc] at htrans
  have h1 : (1 : Int) = num * (n : Int) :=
    int_mul_cancel_right 1 (num * (n : Int)) (natIntPow n (maxDenom fs))
      (natIntPow_pos n hn (maxDenom fs)) (by rw [Int.one_mul]; exact htrans)
  rcases Int.lt_or_le num 1 with hlt | hge
  · have hle0 : num ≤ 0 := by omega
    have hmul : num * (n : Int) ≤ 0 := by
      have hpos : 0 ≤ (-num) * (n : Int) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul] at hpos
      omega
    omega
  · have hmul : (n : Int) ≤ num * (n : Int) := by
      have h := Int.mul_le_mul_of_nonneg_right hge (show (0 : Int) ≤ (n : Int) by omega)
      rw [Int.one_mul] at h
      exact h
    omega

private theorem main_proof :
    ((∀ (M : CommMonoidM) (gens : List M.Carrier),
        (∀ m : M.Carrier, ∃ c : List (Nat × M.Carrier),
          (∀ p ∈ c, p.2 ∈ gens) ∧ monLinComb M c = m) →
        ∀ a b : M.Carrier,
          ∃ pos neg : List (Nat × M.Carrier),
            (∀ p ∈ pos, p.2 ∈ gens) ∧ (∀ p ∈ neg, p.2 ∈ gens) ∧
            K0Eq M (a, b) (monLinComb M pos, monLinComb M neg)) ∧
     (∀ (M : CommMonoidM) (n : Nat) (u : M.Carrier),
        2 ≤ n → monSmul M n u = u →
        K0Eq M (monSmul M (n - 1) u, M.zero) (M.zero, M.zero))) ∧
    ((∀ (n : Nat) (y : Int × Nat),
        2 ≤ n → NadEq n (nadAdd n y (nadNeg (cuntzEndo y))) (0, 0) → NadEq n y (0, 0)) ∧
     (∀ (n : Nat) (a : Int) (k : Nat),
        2 ≤ n → InPVImage n (nadAdd n (a, k) (nadNeg (a, 0)))) ∧
     (∀ (n : Nat) (a : Int),
        2 ≤ n → (InPVImage n (a, 0) ↔ ∃ q : Int, a = ((n : Int) - 1) * q))) ∧
    (∀ (n : Nat) (fs : List (Int × Nat)) (comb : List (Int × (Int × Nat))),
      2 ≤ n →
      (∀ p ∈ comb, p.2 ∈ fs) →
      ¬ NadEq n (1, maxDenom fs + 1) (nadLinComb n comb)) := by
  refine ⟨⟨k0_fg_criterion, cuntz_torsion_k0⟩,
          ⟨pv_injective, pv_surjective, pv_kernel_iff⟩,
          uhf_not_fg⟩

theorem OMA.solution : type_of% @OMA.S_mo_298868.main :=
  main_proof
