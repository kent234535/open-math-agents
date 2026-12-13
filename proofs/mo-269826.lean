import OMAStatements.S_mo_269826

/-!
# Proof of MathOverflow 269826: Central isogenies differ by an element of the maximal torus

We prove `OMA.S_mo_269826.main` constructively (zero `Classical.choice`) in five stages:
1. Consequences of `IsAlgClosed k`: existence of `n`-th roots in `kˣ` and existence of
   field elements avoiding any two given values.
2. Constructive integer Gaussian elimination on `ℤ`-linearly independent simple roots
   `Δ ⊆ X*(T) = ℤ^r`, yielding surjectivity of the torus root evaluation map
   `t ↦ (α_i(t))_{i ∈ Fin l} : (Fin r → kˣ) → (Fin l → kˣ)`.
3. Automatic scalar linearity of any central isogeny on every simple root subgroup
   `U_{±α_i}` deduced purely from `T`-conjugation and torus surjectivity.
4. Rank-1 `SL₂` Gauss-Bruhat rigidity: if two central isogenies agree on `T` and on all
   positive simple root subgroups `U_α`, they automatically agree on all negative simple
   root subgroups `U_{-α}`.
5. Twisting `φ` by a torus element `t ∈ T` to match `φ'` on all `U_α`, applying stage 4,
   and concluding equality on all of `G` by induction on `GeneratedBy`.
-/

namespace OMA.P_mo_269826

open OMA.S_mo_269826

universe u

/-! ## Section 1: Consequences of `IsAlgClosed k` -/

private lemma exists_pow_eq {k : Type u} [Field k] (hk : IsAlgClosed k)
    {n : ℕ} (hn : 0 < n) (a : k) : ∃ y : k, y ^ n = a := by
  let c : Fin (n + 1) → k := fun i =>
    if i.1 = n then 1 else if i.1 = 0 then -a else 0
  have hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0 := by
    simp [c]
  obtain ⟨x, hx⟩ := hk n hn c hc
  refine ⟨x, ?_⟩
  have h0_ne : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
    intro h
    have : 0 = n := congrArg Fin.val h
    omega
  have hsum : (Finset.univ.sum fun i : Fin (n + 1) => c i * x ^ i.1) = x ^ n + -a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨n, Nat.lt_succ_self n⟩)]
    have hmem0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈
        Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩ :=
      Finset.mem_erase.mpr ⟨h0_ne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem0]
    have hrest :
        ((Finset.univ.erase ⟨n, Nat.lt_succ_self n⟩).erase ⟨0, Nat.succ_pos n⟩).sum
          (fun i : Fin (n + 1) => c i * x ^ i.1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi0 : i ≠ ⟨0, Nat.succ_pos n⟩ := (Finset.mem_erase.mp hi).1
      have hin : i ≠ ⟨n, Nat.lt_succ_self n⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hne_n : i.1 ≠ n := fun h => hin (Fin.ext h)
      have hne_0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
      have hci : c i = 0 := by dsimp only [c]; rw [if_neg hne_n, if_neg hne_0]
      rw [hci, zero_mul]
    rw [hrest, add_zero]
    have hn_val : c ⟨n, Nat.lt_succ_self n⟩ * x ^ n = x ^ n := by simp [c]
    have h0_val : c ⟨0, Nat.succ_pos n⟩ * x ^ 0 = -a := by
      have h0ne : (0 : ℕ) ≠ n := Nat.ne_of_lt hn
      simp [c, h0ne]
    rw [hn_val, h0_val]
  rw [hsum] at hx
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hx)

private lemma exists_units_pow_eq {k : Type u} [Field k] (hk : IsAlgClosed k)
    {n : ℕ} (hn : 0 < n) (u : kˣ) : ∃ y : kˣ, y ^ n = u := by
  obtain ⟨x, hx⟩ := exists_pow_eq hk hn u.val
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hn)] at hx
    exact u.ne_zero hx.symm
  refine ⟨⟨x, x⁻¹, mul_inv_cancel₀ hx0, inv_mul_cancel₀ hx0⟩, ?_⟩
  apply Units.ext
  exact hx

private lemma exists_units_pow_eq_fin {k : Type u} [Field k] (hk : IsAlgClosed k)
    {n : ℕ} (hn : 0 < n) :
    ∀ {l : ℕ} (c : Fin l → kˣ), ∃ y : Fin l → kˣ, ∀ i : Fin l, (y i) ^ n = c i
  | 0, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | l + 1, c => by
    obtain ⟨y0, hy0⟩ := exists_units_pow_eq hk hn (c 0)
    obtain ⟨yt, hyt⟩ := exists_units_pow_eq_fin hk hn (fun i : Fin l => c i.succ)
    refine ⟨Fin.cases y0 yt, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · exact hy0
    · intro j; exact hyt j

private lemma exists_ne_three {k : Type u} [Field k] (hk : IsAlgClosed k) (a b : k) :
    ∃ x : k, x ≠ 0 ∧ x ≠ a ∧ x ≠ b := by
  let c : Fin 4 → k := fun i =>
    match i.1 with
    | 0 => -1
    | 1 => a * b
    | 2 => -(a + b)
    | _ => 1
  have hc : c ⟨3, Nat.lt_succ_self 3⟩ ≠ 0 := by
    simp [c]
  obtain ⟨x, hx⟩ := hk 3 (by decide) c hc
  have hsum :
      (Finset.univ.sum fun i : Fin 4 => c i * x ^ i.1) =
        x * (x - a) * (x - b) - 1 := by
    rw [Fin.sum_univ_four]
    change (-1) * x ^ 0 + (a * b) * x ^ 1 + (-(a + b)) * x ^ 2 + 1 * x ^ 3 = _
    rw [pow_zero, pow_one, pow_two, pow_succ, pow_two]
    have h1 : x * (x - a) * (x - b) = x * x * x + (-(a * (x * x)) + -(b * (x * x))) + a * b * x := by
      rw [mul_sub, mul_sub, sub_mul, sub_mul]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have ha1 : x * a * x = a * (x * x) := by rw [mul_comm x a, mul_assoc]
      have hb1 : x * x * b = b * (x * x) := by rw [mul_comm (x * x) b]
      have hab : x * a * b = a * b * x := by rw [mul_comm x a, mul_assoc, mul_comm x b, ← mul_assoc]
      rw [ha1, hb1, hab]
      simp only [add_assoc]
    rw [h1, one_mul, mul_one, neg_mul, add_mul, neg_add, sub_eq_add_neg]
    rw [add_comm (-1 : k) (a * b * x),
      add_assoc (a * b * x) (-1 : k) (-(a * (x * x)) + -(b * (x * x))),
      add_comm (-1 : k) (-(a * (x * x)) + -(b * (x * x))),
      ← add_assoc (a * b * x) (-(a * (x * x)) + -(b * (x * x))) (-1 : k),
      add_assoc (a * b * x + (-(a * (x * x)) + -(b * (x * x)))) (-1 : k) (x * x * x),
      add_comm (-1 : k) (x * x * x),
      ← add_assoc (a * b * x + (-(a * (x * x)) + -(b * (x * x)))) (x * x * x) (-1 : k),
      add_comm (a * b * x + (-(a * (x * x)) + -(b * (x * x)))) (x * x * x),
      add_comm (a * b * x) (-(a * (x * x)) + -(b * (x * x))),
      ← add_assoc (x * x * x) (-(a * (x * x)) + -(b * (x * x))) (a * b * x)]
  rw [hsum] at hx
  have hprod : x * (x - a) * (x - b) = 1 := eq_of_sub_eq_zero hx
  have hne : x * (x - a) * (x - b) ≠ 0 := by rw [hprod]; exact one_ne_zero
  refine ⟨x, ?_, ?_, ?_⟩
  · intro h0; apply hne; rw [h0, zero_mul, zero_mul]
  · intro ha; apply hne; rw [ha, sub_self, mul_zero, zero_mul]
  · intro hb; apply hne; rw [hb, sub_self, mul_zero]

/-! ## Section 2: Constructive Integer Gaussian Elimination & Torus Surjectivity -/

private lemma exists_nonzero_coord :
    ∀ {r : ℕ} (v : Fin r → ℤ), (¬ ∀ s : Fin r, v s = 0) → ∃ s : Fin r, v s ≠ 0
  | 0, _, hv => False.elim (hv (fun s => Fin.elim0 s))
  | r + 1, v, hv => by
    by_cases h0 : v 0 = 0
    · have ht : ¬ ∀ s : Fin r, v s.succ = 0 := by
        intro hall
        apply hv
        intro s
        exact Fin.cases h0 hall s
      obtain ⟨s, hs⟩ := exists_nonzero_coord (fun s : Fin r => v s.succ) ht
      exact ⟨s.succ, hs⟩
    · exact ⟨0, h0⟩

private lemma int_right_inverse :
    ∀ {r l : ℕ} (A : Fin l → Fin r → ℤ),
      (∀ c : Fin l → ℤ, (∀ s : Fin r, (Finset.univ.sum fun i => c i * A i s) = 0) → ∀ i, c i = 0) →
      ∃ (D : ℕ), 0 < D ∧ ∃ M : Fin r → Fin l → ℤ,
        ∀ i j : Fin l, (Finset.univ.sum fun s : Fin r => A i s * M s j) = if i = j then (D : ℤ) else 0
  | _, 0, _, _ => ⟨1, Nat.zero_lt_one, fun _ j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | r, l + 1, A, hlin => by
    have hA0_ne : ¬ ∀ s : Fin r, A 0 s = 0 := by
      intro hall
      let c0 : Fin (l + 1) → ℤ := fun i => if i = 0 then 1 else 0
      have hzero : ∀ s : Fin r, (Finset.univ.sum fun i => c0 i * A i s) = 0 := by
        intro s
        rw [Fin.sum_univ_succ]
        simp only [c0, if_true, one_mul, hall s, zero_add]
        apply Finset.sum_eq_zero
        intro i _
        have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp [hne]
      have h10 : (1 : ℤ) = 0 := by simpa [c0] using hlin c0 hzero 0
      exact Int.zero_ne_one h10.symm
    obtain ⟨s₀, ha⟩ := exists_nonzero_coord (A 0) hA0_ne
    let a : ℤ := A 0 s₀
    let B : Fin l → Fin r → ℤ := fun i s => a * A i.succ s - A i.succ s₀ * A 0 s
    have hB_lin :
        ∀ c : Fin l → ℤ,
          (∀ s : Fin r, (Finset.univ.sum fun i => c i * B i s) = 0) →
          ∀ i, c i = 0 := by
      intro c hc
      let c' : Fin (l + 1) → ℤ :=
        Fin.cases (-(Finset.univ.sum fun i : Fin l => c i * A i.succ s₀)) (fun i => a * c i)
      have hc' : ∀ s : Fin r, (Finset.univ.sum fun i : Fin (l + 1) => c' i * A i s) = 0 := by
        intro s
        rw [Fin.sum_univ_succ]
        change (-(Finset.univ.sum fun i : Fin l => c i * A i.succ s₀)) * A 0 s +
            (Finset.univ.sum fun i : Fin l => (a * c i) * A i.succ s) = 0
        rw [neg_mul, Finset.sum_mul, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
        have hterm :
            (Finset.univ.sum fun i : Fin l => (a * c i) * A i.succ s - c i * A i.succ s₀ * A 0 s) =
              Finset.univ.sum fun i : Fin l => c i * B i s := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [B]
          rw [mul_sub, mul_comm a (c i), mul_assoc, mul_assoc]
        rw [hterm]
        exact hc s
      intro i
      have hi : a * c i = 0 := hlin c' hc' i.succ
      exact (mul_eq_zero.mp hi).resolve_left ha
    obtain ⟨D', hD'_pos, M', hM'⟩ := int_right_inverse B hB_lin
    let N : Fin r → Fin l → ℤ := fun s j =>
      a * M' s j - if s = s₀ then (Finset.univ.sum fun t : Fin r => A 0 t * M' t j) else 0
    have hN0 : ∀ j : Fin l, (Finset.univ.sum fun s : Fin r => A 0 s * N s j) = 0 := by
      intro j
      dsimp only [N]
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h1 : (Finset.univ.sum fun s : Fin r => A 0 s * (a * M' s j)) =
          a * (Finset.univ.sum fun s : Fin r => A 0 s * M' s j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [mul_left_comm]
      have h2 : (Finset.univ.sum fun s : Fin r =>
          A 0 s * if s = s₀ then (Finset.univ.sum fun t : Fin r => A 0 t * M' t j) else 0) =
          a * (Finset.univ.sum fun t : Fin r => A 0 t * M' t j) := by
        rw [Finset.sum_eq_single s₀]
        · simp [a]
        · intro s _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ s₀))
      rw [h1, h2, sub_self]
    have hNs : ∀ i j : Fin l,
        (Finset.univ.sum fun s : Fin r => A i.succ s * N s j) = if i = j then (D' : ℤ) else 0 := by
      intro i j
      dsimp only [N]
      simp only [mul_sub, Finset.sum_sub_distrib]
      have h1 : (Finset.univ.sum fun s : Fin r => A i.succ s * (a * M' s j)) =
          Finset.univ.sum fun s : Fin r => (a * A i.succ s) * M' s j := by
        apply Finset.sum_congr rfl
        intro s _
        rw [mul_left_comm, mul_assoc]
      have h2 : (Finset.univ.sum fun s : Fin r =>
          A i.succ s * if s = s₀ then (Finset.univ.sum fun t : Fin r => A 0 t * M' t j) else 0) =
          Finset.univ.sum fun s : Fin r => (A i.succ s₀ * A 0 s) * M' s j := by
        rw [Finset.sum_eq_single s₀]
        · rw [if_pos rfl, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [mul_assoc]
        · intro s _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ s₀))
      rw [h1, h2, ← Finset.sum_sub_distrib]
      have h3 : (Finset.univ.sum fun s : Fin r =>
          (a * A i.succ s) * M' s j - (A i.succ s₀ * A 0 s) * M' s j) =
          Finset.univ.sum fun s : Fin r => B i s * M' s j := by
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [B]
        rw [sub_mul]
      rw [h3]
      exact hM' i j
    let D : ℕ := a.natAbs * a.natAbs * D'
    have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr ha)) hD'_pos
    have hD_cast : (D : ℤ) = a * a * (D' : ℤ) := by
      dsimp only [D]
      rw [Nat.cast_mul, Int.natAbs_mul_self]
    let M : Fin r → Fin (l + 1) → ℤ := fun s =>
      Fin.cases
        ((if s = s₀ then a * (D' : ℤ) else 0) -
          a * (Finset.univ.sum fun k : Fin l => A k.succ s₀ * N s k))
        (fun j => (a * a) * N s j)
    refine ⟨D, hD_pos, M, fun i j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · -- Column `j = 0`
      refine Fin.cases ?_ ?_ i
      · -- Row `i = 0`, Column `j = 0`
        simp only [if_true]
        dsimp only [M]
        simp only [Fin.cases_zero, mul_sub, Finset.sum_sub_distrib]
        have h1 : (Finset.univ.sum fun s : Fin r => A 0 s * if s = s₀ then a * (D' : ℤ) else 0) =
            a * a * (D' : ℤ) := by
          rw [Finset.sum_eq_single s₀]
          · simp [a, mul_assoc]
          · intro s _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ s₀))
        have h2 : (Finset.univ.sum fun s : Fin r =>
            A 0 s * (a * (Finset.univ.sum fun k : Fin l => A k.succ s₀ * N s k))) = 0 := by
          calc
            (Finset.univ.sum fun s : Fin r =>
                A 0 s * (a * (Finset.univ.sum fun k : Fin l => A k.succ s₀ * N s k)))
                = a * (Finset.univ.sum fun s : Fin r =>
                    Finset.univ.sum fun k : Fin l => A k.succ s₀ * (A 0 s * N s k)) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro s _
                  rw [mul_left_comm, Finset.mul_sum]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [mul_left_comm]
            _ = a * (Finset.univ.sum fun k : Fin l =>
                    A k.succ s₀ * (Finset.univ.sum fun s : Fin r => A 0 s * N s k)) := by
                  rw [Finset.sum_comm]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [← Finset.mul_sum]
            _ = 0 := by
                  have : (Finset.univ.sum fun k : Fin l =>
                      A k.succ s₀ * (Finset.univ.sum fun s : Fin r => A 0 s * N s k)) = 0 := by
                    apply Finset.sum_eq_zero
                    intro k _
                    rw [hN0 k, mul_zero]
                  rw [this, mul_zero]
        rw [h1, h2, sub_zero, hD_cast]
      · -- Row `i = i'.succ`, Column `j = 0`
        intro i'
        rw [if_neg (Fin.succ_ne_zero i')]
        dsimp only [M]
        simp only [Fin.cases_zero, mul_sub, Finset.sum_sub_distrib]
        have h1 : (Finset.univ.sum fun s : Fin r => A i'.succ s * if s = s₀ then a * (D' : ℤ) else 0) =
            a * (A i'.succ s₀ * (D' : ℤ)) := by
          rw [Finset.sum_eq_single s₀]
          · simp [mul_left_comm]
          · intro s _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ s₀))
        have h2 : (Finset.univ.sum fun s : Fin r =>
            A i'.succ s * (a * (Finset.univ.sum fun k : Fin l => A k.succ s₀ * N s k))) =
            a * (A i'.succ s₀ * (D' : ℤ)) := by
          calc
            (Finset.univ.sum fun s : Fin r =>
                A i'.succ s * (a * (Finset.univ.sum fun k : Fin l => A k.succ s₀ * N s k)))
                = a * (Finset.univ.sum fun s : Fin r =>
                    Finset.univ.sum fun k : Fin l => A k.succ s₀ * (A i'.succ s * N s k)) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro s _
                  rw [mul_left_comm, Finset.mul_sum]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [mul_left_comm]
            _ = a * (Finset.univ.sum fun k : Fin l =>
                    A k.succ s₀ * (Finset.univ.sum fun s : Fin r => A i'.succ s * N s k)) := by
                  rw [Finset.sum_comm]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [← Finset.mul_sum]
            _ = a * (A i'.succ s₀ * (D' : ℤ)) := by
                  congr 1
                  rw [Finset.sum_eq_single i']
                  · rw [hNs i' i', if_pos rfl]
                  · intro k _ hne
                    rw [hNs i' k, if_neg (Ne.symm hne), mul_zero]
                  · intro h; exact False.elim (h (Finset.mem_univ i'))
        rw [h1, h2, sub_self]
    · -- Column `j = j'.succ`
      intro j'
      refine Fin.cases ?_ ?_ i
      · -- Row `i = 0`, Column `j = j'.succ`
        rw [if_neg (Ne.symm (Fin.succ_ne_zero j'))]
        dsimp only [M]
        simp only [Fin.cases_succ]
        calc
          (Finset.univ.sum fun s : Fin r => A 0 s * (a * a * N s j'))
              = (a * a) * (Finset.univ.sum fun s : Fin r => A 0 s * N s j') := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro s _
                rw [mul_left_comm]
          _ = 0 := by rw [hN0 j', mul_zero]
      · -- Row `i = i'.succ`, Column `j = j'.succ`
        intro i'
        dsimp only [M]
        simp only [Fin.cases_succ]
        calc
          (Finset.univ.sum fun s : Fin r => A i'.succ s * (a * a * N s j'))
              = (a * a) * (Finset.univ.sum fun s : Fin r => A i'.succ s * N s j') := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro s _
                rw [mul_left_comm]
          _ = (a * a) * (if i' = j' then (D' : ℤ) else 0) := by rw [hNs i' j']
          _ = if i'.succ = j'.succ then (D : ℤ) else 0 := by
                by_cases h : i' = j'
                · rw [if_pos h, if_pos (congrArg Fin.succ h), hD_cast]
                · have hne : i'.succ ≠ j'.succ := fun hs => h (Fin.succ_inj.mp hs)
                  rw [if_neg h, if_neg hne, mul_zero]

private lemma zpow_prod_finset {M : Type u} [CommGroup M] {ι : Type*} (s : Finset ι)
    (f : ι → M) (m : ℤ) : (s.prod f) ^ m = s.prod (fun i => (f i) ^ m) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, ih, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [zpow_add_one]
  | pred k ih =>
    rw [zpow_sub_one, ih, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [zpow_sub_one]

private lemma prod_zpow_finset {M : Type u} [CommGroup M] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : M) (f : ι → ℤ) : s.prod (fun i => x ^ (f i)) = x ^ (s.sum f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

private lemma torus_evalChar_surj {k : Type u} [Field k] (hk : IsAlgClosed k)
    {G : Type u} [Group G] {r l : ℕ} (D : ReductiveGroupData k G r l)
    (c : Fin l → kˣ) :
    ∃ t : Fin r → kˣ, ∀ i : Fin l, evalChar (D.alpha i) t = c i := by
  obtain ⟨D_nat, hD_pos, M, hM⟩ := int_right_inverse D.alpha D.alpha_linIndep
  obtain ⟨y, hy⟩ := exists_units_pow_eq_fin hk hD_pos c
  let t : Fin r → kˣ := fun s => Finset.univ.prod fun j : Fin l => (y j) ^ (M s j)
  refine ⟨t, fun i => ?_⟩
  unfold evalChar
  calc
    (Finset.univ.prod fun s : Fin r => (t s) ^ (D.alpha i s))
        = Finset.univ.prod fun s : Fin r =>
            Finset.univ.prod fun j : Fin l => (y j) ^ (M s j * D.alpha i s) := by
          apply Finset.prod_congr rfl
          intro s _
          dsimp only [t]
          rw [zpow_prod_finset]
          apply Finset.prod_congr rfl
          intro j _
          rw [← zpow_mul]
    _ = Finset.univ.prod fun j : Fin l =>
            Finset.univ.prod fun s : Fin r => (y j) ^ (D.alpha i s * M s j) := by
          rw [Finset.prod_comm]
          apply Finset.prod_congr rfl
          intro j _
          apply Finset.prod_congr rfl
          intro s _
          rw [mul_comm]
    _ = Finset.univ.prod fun j : Fin l =>
            (y j) ^ (Finset.univ.sum fun s : Fin r => D.alpha i s * M s j) := by
          apply Finset.prod_congr rfl
          intro j _
          exact prod_zpow_finset Finset.univ (y j) (fun s => D.alpha i s * M s j)
    _ = Finset.univ.prod fun j : Fin l =>
            (y j) ^ (if i = j then (D_nat : ℤ) else 0) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [hM i j]
    _ = (y i) ^ (D_nat : ℤ) := by
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact False.elim (h (Finset.mem_univ i))
    _ = c i := by
          rw [zpow_natCast]
          exact hy i

/-! ## Section 3: Automatic Scalar Linearity on Simple Root Subgroups -/

private lemma xPos_zero {k : Type u} [Field k] {G : Type u} [Group G] {r l : ℕ}
    (D : ReductiveGroupData k G r l) (i : Fin l) : D.xPos i 0 = 1 := by
  have h := D.xPos_add i 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one (D.xPos i 0)).symm)

private lemma xNeg_zero {k : Type u} [Field k] {G : Type u} [Group G] {r l : ℕ}
    (D : ReductiveGroupData k G r l) (i : Fin l) : D.xNeg i 0 = 1 := by
  have h := D.xNeg_add i 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one (D.xNeg i 0)).symm)

private lemma isogeny_xPos_linear {k : Type u} [Field k] (hk : IsAlgClosed k)
    {G G' : Type u} [Group G] [Group G'] {r r' l : ℕ}
    {D : ReductiveGroupData k G r l} {D' : ReductiveGroupData k G' r' l}
    {φ : G →* G'} (hφ : CentralIsogeny D D' φ) (i : Fin l) :
    ∃ a : kˣ, ∀ u : k, φ (D.xPos i u) = D'.xPos i (a.val * u) := by
  obtain ⟨a0, ha0_eq⟩ := hφ.maps_xPos i 1
  have ha0 : a0 ≠ 0 := by
    intro h0
    rw [h0, xPos_zero D'] at ha0_eq
    have h10 : (1 : k) = 0 := hφ.inj_xPos i 1 0 (by rw [ha0_eq, xPos_zero D, map_one])
    exact one_ne_zero h10
  let a : kˣ := ⟨a0, a0⁻¹, mul_inv_cancel₀ ha0, inv_mul_cancel₀ ha0⟩
  have hunit : ∀ c : kˣ, φ (D.xPos i c.val) = D'.xPos i (a.val * c.val) := by
    intro c
    obtain ⟨t, ht⟩ := torus_evalChar_surj hk D (fun _ => c)
    have h1 : D.xPos i c.val = D.torus t * D.xPos i 1 * (D.torus t)⁻¹ := by
      rw [D.torus_conj_xPos, ht i, mul_one]
    rw [h1, map_mul, map_mul, map_inv, hφ.map_torus, ha0_eq, D'.torus_conj_xPos,
      hφ.root_compat, ht i, mul_comm]
  refine ⟨a, fun u => ?_⟩
  obtain ⟨c, hc0, hc_ne, _⟩ := exists_ne_three hk (-u) 0
  have huc0 : u + c ≠ 0 := by
    intro h0
    apply hc_ne
    exact eq_neg_of_add_eq_zero_right h0
  let cu : kˣ := ⟨c, c⁻¹, mul_inv_cancel₀ hc0, inv_mul_cancel₀ hc0⟩
  let ucu : kˣ := ⟨u + c, (u + c)⁻¹, mul_inv_cancel₀ huc0, inv_mul_cancel₀ huc0⟩
  have hmul : φ (D.xPos i u) * φ (D.xPos i c) = φ (D.xPos i (u + c)) := by
    rw [← map_mul, ← D.xPos_add]
  have hc_eq : φ (D.xPos i c) = D'.xPos i (a.val * c) := hunit cu
  have huc_eq : φ (D.xPos i (u + c)) = D'.xPos i (a.val * (u + c)) := hunit ucu
  rw [hc_eq, huc_eq, mul_add, D'.xPos_add] at hmul
  exact mul_right_cancel hmul

private lemma isogeny_xPos_linear_fin {k : Type u} [Field k] (hk : IsAlgClosed k)
    {G G' : Type u} [Group G] [Group G'] {r r' l : ℕ}
    {D : ReductiveGroupData k G r l} {D' : ReductiveGroupData k G' r' l}
    {φ : G →* G'} (hφ : CentralIsogeny D D' φ) :
    ∀ {m : ℕ} (f : Fin m → Fin l),
      ∃ a : Fin m → kˣ, ∀ j : Fin m, ∀ u : k, φ (D.xPos (f j) u) = D'.xPos (f j) ((a j).val * u)
  | 0, _ => ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | m + 1, f => by
    obtain ⟨a0, ha0⟩ := isogeny_xPos_linear hk hφ (f 0)
    obtain ⟨at_, hat⟩ := isogeny_xPos_linear_fin hk hφ (fun j : Fin m => f j.succ)
    refine ⟨Fin.cases a0 at_, fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · exact ha0
    · intro j'; exact hat j'

private lemma isogeny_xNeg_linear {k : Type u} [Field k] (hk : IsAlgClosed k)
    {G G' : Type u} [Group G] [Group G'] {r r' l : ℕ}
    {D : ReductiveGroupData k G r l} {D' : ReductiveGroupData k G' r' l}
    {φ : G →* G'} (hφ : CentralIsogeny D D' φ) (i : Fin l) :
    ∃ b : kˣ, ∀ u : k, φ (D.xNeg i u) = D'.xNeg i (b.val * u) := by
  obtain ⟨b0, hb0_eq⟩ := hφ.maps_xNeg i 1
  have hb0 : b0 ≠ 0 := by
    intro h0
    rw [h0, xNeg_zero D'] at hb0_eq
    have h10 : (1 : k) = 0 := hφ.inj_xNeg i 1 0 (by rw [hb0_eq, xNeg_zero D, map_one])
    exact one_ne_zero h10
  let b : kˣ := ⟨b0, b0⁻¹, mul_inv_cancel₀ hb0, inv_mul_cancel₀ hb0⟩
  have hunit : ∀ c : kˣ, φ (D.xNeg i c.val) = D'.xNeg i (b.val * c.val) := by
    intro c
    obtain ⟨t, ht⟩ := torus_evalChar_surj hk D (fun _ => c⁻¹)
    have h1 : D.xNeg i c.val = D.torus t * D.xNeg i 1 * (D.torus t)⁻¹ := by
      rw [D.torus_conj_xNeg, ht i, inv_inv, mul_one]
    rw [h1, map_mul, map_mul, map_inv, hφ.map_torus, hb0_eq, D'.torus_conj_xNeg,
      hφ.root_compat, ht i, inv_inv, mul_comm]
  refine ⟨b, fun u => ?_⟩
  obtain ⟨c, hc0, hc_ne, _⟩ := exists_ne_three hk (-u) 0
  have huc0 : u + c ≠ 0 := by
    intro h0
    apply hc_ne
    exact eq_neg_of_add_eq_zero_right h0
  let cu : kˣ := ⟨c, c⁻¹, mul_inv_cancel₀ hc0, inv_mul_cancel₀ hc0⟩
  let ucu : kˣ := ⟨u + c, (u + c)⁻¹, mul_inv_cancel₀ huc0, inv_mul_cancel₀ huc0⟩
  have hmul : φ (D.xNeg i u) * φ (D.xNeg i c) = φ (D.xNeg i (u + c)) := by
    rw [← map_mul, ← D.xNeg_add]
  have hc_eq : φ (D.xNeg i c) = D'.xNeg i (b.val * c) := hunit cu
  have huc_eq : φ (D.xNeg i (u + c)) = D'.xNeg i (b.val * (u + c)) := hunit ucu
  rw [hc_eq, huc_eq, mul_add, D'.xNeg_add] at hmul
  exact mul_right_cancel hmul

/-! ## Section 4: Rank-1 `SL₂` Gauss-Bruhat Rigidity & Group Generation -/

private lemma agree_on_xNeg_of_agree_on_torus_and_xPos
    {k : Type u} [Field k] (hk : IsAlgClosed k)
    {G G' : Type u} [Group G] [Group G'] {r r' l : ℕ}
    {D : ReductiveGroupData k G r l} {D' : ReductiveGroupData k G' r' l}
    {φ φ' : G →* G'}
    (hφ : CentralIsogeny D D' φ)
    (hφ' : CentralIsogeny D D' φ')
    (hPos : ∀ i u, φ (D.xPos i u) = φ' (D.xPos i u)) :
    ∀ i v, φ (D.xNeg i v) = φ' (D.xNeg i v) := by
  intro i
  obtain ⟨a, ha⟩ := isogeny_xPos_linear hk hφ i
  obtain ⟨b, hb⟩ := isogeny_xNeg_linear hk hφ i
  obtain ⟨b', hb'⟩ := isogeny_xNeg_linear hk hφ' i
  let d : kˣ := b⁻¹ * b'
  have hd_mul : b.val * d.val = b'.val := by
    change b.val * (b⁻¹.val * b'.val) = b'.val
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hneg_rel : ∀ v : k, φ' (D.xNeg i v) = φ (D.xNeg i (d.val * v)) := by
    intro v
    rw [hb' v, hb (d.val * v), ← mul_assoc, hd_mul]
  obtain ⟨v, hv0, hv_ne1, hv_ned⟩ := exists_ne_three hk (-1) (-(d⁻¹).val)
  have h1 : 1 + 1 * v ≠ 0 := by
    rw [one_mul]
    intro h0
    exact hv_ne1 (eq_neg_of_add_eq_zero_right h0)
  have h2 : 1 + 1 * (d.val * v) ≠ 0 := by
    rw [one_mul]
    intro h0
    apply hv_ned
    have hdv : d.val * v = -1 := eq_neg_of_add_eq_zero_right h0
    calc
      v = (d⁻¹).val * (d.val * v) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (d⁻¹).val * (-1) := by rw [hdv]
      _ = -(d⁻¹).val := by rw [mul_neg, mul_one]
  let w1 : kˣ := ⟨1 + 1 * v, (1 + 1 * v)⁻¹, mul_inv_cancel₀ h1, inv_mul_cancel₀ h1⟩
  let w2 : kˣ := ⟨1 + 1 * (d.val * v), (1 + 1 * (d.val * v))⁻¹, mul_inv_cancel₀ h2, inv_mul_cancel₀ h2⟩
  have hg1 := congrArg φ' (D.sl2_gauss i 1 v h1)
  have hg2 := congrArg φ (D.sl2_gauss i 1 (d.val * v) h2)
  have hlhs : φ' (D.xNeg i v * D.xPos i 1) = φ (D.xNeg i (d.val * v) * D.xPos i 1) := by
    rw [map_mul, map_mul, hneg_rel v, hPos i 1]
  have hbig :
      D'.xPos i (a.val * (1 * (1 + 1 * v)⁻¹)) *
        D'.torus (hφ'.torusMap (evalCochar (D.coroot i) w1⁻¹)) *
        D'.xNeg i (b'.val * (v * (1 + 1 * v)⁻¹)) =
      D'.xPos i (a.val * (1 * (1 + 1 * (d.val * v))⁻¹)) *
        D'.torus (hφ.torusMap (evalCochar (D.coroot i) w2⁻¹)) *
        D'.xNeg i (b.val * (d.val * v * (1 + 1 * (d.val * v))⁻¹)) := by
    have h1' :
        φ' (D.xNeg i v * D.xPos i 1) =
          D'.xPos i (a.val * (1 * (1 + 1 * v)⁻¹)) *
          D'.torus (hφ'.torusMap (evalCochar (D.coroot i) w1⁻¹)) *
          D'.xNeg i (b'.val * (v * (1 + 1 * v)⁻¹)) := by
      rw [hg1, map_mul, map_mul, ← hPos, ha, hφ'.map_torus, hb']
    have h2' :
        φ (D.xNeg i (d.val * v) * D.xPos i 1) =
          D'.xPos i (a.val * (1 * (1 + 1 * (d.val * v))⁻¹)) *
          D'.torus (hφ.torusMap (evalCochar (D.coroot i) w2⁻¹)) *
          D'.xNeg i (b.val * (d.val * v * (1 + 1 * (d.val * v))⁻¹)) := by
      rw [hg2, map_mul, map_mul, ha, hφ.map_torus, hb]
    rw [← h1', ← h2', hlhs]
  have hu_eq : a.val * (1 * (1 + 1 * v)⁻¹) = a.val * (1 * (1 + 1 * (d.val * v))⁻¹) :=
    D'.bigCell_pos_inj i _ _ _ _ _ _ hbig
  have hinv_eq : (1 + 1 * v)⁻¹ = (1 + 1 * (d.val * v))⁻¹ := by
    have hmul_eq : 1 * (1 + 1 * v)⁻¹ = 1 * (1 + 1 * (d.val * v))⁻¹ :=
      mul_left_cancel₀ a.ne_zero hu_eq
    simpa only [one_mul] using hmul_eq
  have hden_eq : 1 + 1 * v = 1 + 1 * (d.val * v) := inv_injective hinv_eq
  have hdv_eq : v = d.val * v := by
    have := add_left_cancel hden_eq
    simpa only [one_mul] using this
  have hd_one : d.val = 1 := by
    have : d.val * v = 1 * v := by rw [one_mul]; exact hdv_eq.symm
    exact mul_right_cancel₀ hv0 this
  have hbb' : b.val = b'.val := by
    rw [← hd_mul, hd_one, mul_one]
  intro u
  rw [hb u, hb' u, hbb']

private lemma agree_on_all_of_agree_on_generators
    {k : Type u} [Field k] {G G' : Type u} [Group G] [Group G'] {r l : ℕ}
    (D : ReductiveGroupData k G r l)
    {φ φ' : G →* G'}
    (hT : ∀ t, φ (D.torus t) = φ' (D.torus t))
    (hPos : ∀ i u, φ (D.xPos i u) = φ' (D.xPos i u))
    (hNeg : ∀ i u, φ (D.xNeg i u) = φ' (D.xNeg i u)) :
    ∀ g : G, φ' g = φ g := by
  intro g
  induction D.generated g with
  | of hs =>
    rcases hs with ⟨t, rfl⟩ | ⟨i, u, rfl⟩ | ⟨i, u, rfl⟩
    · exact (hT t).symm
    · exact (hPos i u).symm
    · exact (hNeg i u).symm
  | one => rw [map_one, map_one]
  | mul _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
  | inv _ ih => rw [map_inv, map_inv, ih]

/-! ## Section 5: Torus Twist & Main Theorem Assembly -/

private lemma torus_comm {k : Type u} [Field k] {G : Type u} [Group G] {r l : ℕ}
    (D : ReductiveGroupData k G r l) (t s : Fin r → kˣ) :
    D.torus t * D.torus s * (D.torus t)⁻¹ = D.torus s := by
  have hcomm : D.torus t * D.torus s = D.torus s * D.torus t := by
    rw [← D.torus_mul, ← D.torus_mul]
    congr 1
    funext idx
    exact mul_comm (t idx) (s idx)
  rw [hcomm, mul_inv_cancel_right]

private def twistHom {G G' : Type u} [Group G] [Group G'] (φ : G →* G') (x : G) : G →* G' where
  toFun g := φ (x * g * x⁻¹)
  map_one' := by simp
  map_mul' g h := by
    rw [← map_mul]
    congr 1
    rw [mul_assoc (x * g) x⁻¹, ← mul_assoc x⁻¹ (x * h), ← mul_assoc x⁻¹ x h,
      inv_mul_cancel, one_mul, ← mul_assoc x g h, mul_assoc (x * g) h x⁻¹]

private def twist_centralIsogeny {k : Type u} [Field k] {G G' : Type u} [Group G] [Group G']
    {r r' l : ℕ} {D : ReductiveGroupData k G r l} {D' : ReductiveGroupData k G' r' l}
    {φ : G →* G'} (hφ : CentralIsogeny D D' φ) (t : Fin r → kˣ) :
    CentralIsogeny D D' (twistHom φ (D.torus t)) where
  torusMap := hφ.torusMap
  map_torus s := by
    change φ (D.torus t * D.torus s * (D.torus t)⁻¹) = D'.torus (hφ.torusMap s)
    rw [torus_comm D t s, hφ.map_torus]
  root_compat := hφ.root_compat
  maps_xPos i u := by
    change ∃ w, φ (D.torus t * D.xPos i u * (D.torus t)⁻¹) = D'.xPos i w
    rw [D.torus_conj_xPos]
    exact hφ.maps_xPos i _
  maps_xNeg i u := by
    change ∃ w, φ (D.torus t * D.xNeg i u * (D.torus t)⁻¹) = D'.xNeg i w
    rw [D.torus_conj_xNeg]
    exact hφ.maps_xNeg i _
  inj_xPos i u₁ u₂ heq := by
    change φ (D.torus t * D.xPos i u₁ * (D.torus t)⁻¹) =
      φ (D.torus t * D.xPos i u₂ * (D.torus t)⁻¹) at heq
    rw [D.torus_conj_xPos, D.torus_conj_xPos] at heq
    exact mul_left_cancel₀ (evalChar (D.alpha i) t).ne_zero (hφ.inj_xPos i _ _ heq)
  inj_xNeg i u₁ u₂ heq := by
    change φ (D.torus t * D.xNeg i u₁ * (D.torus t)⁻¹) =
      φ (D.torus t * D.xNeg i u₂ * (D.torus t)⁻¹) at heq
    rw [D.torus_conj_xNeg, D.torus_conj_xNeg] at heq
    exact mul_left_cancel₀ ((evalChar (D.alpha i) t)⁻¹).ne_zero (hφ.inj_xNeg i _ _ heq)

end OMA.P_mo_269826

theorem OMA.solution : type_of% @OMA.S_mo_269826.main := by
  intro k _ hk G G' _ _ r r' l D D' φ φ' hφ hφ' hT
  open OMA.S_mo_269826 OMA.P_mo_269826 in
  constructor
  · obtain ⟨a, ha⟩ := isogeny_xPos_linear_fin hk hφ (fun i : Fin l => i)
    obtain ⟨a', ha'⟩ := isogeny_xPos_linear_fin hk hφ' (fun i : Fin l => i)
    obtain ⟨t, ht⟩ := torus_evalChar_surj hk D (fun i => (a i)⁻¹ * a' i)
    refine ⟨t, ?_⟩
    let ψ : G →* G' := twistHom φ (D.torus t)
    have hψ : CentralIsogeny D D' ψ := twist_centralIsogeny hφ t
    have hψT : ∀ s, ψ (D.torus s) = φ' (D.torus s) := by
      intro s
      change φ (D.torus t * D.torus s * (D.torus t)⁻¹) = φ' (D.torus s)
      rw [torus_comm D t s, hT s]
    have hψPos : ∀ i u, ψ (D.xPos i u) = φ' (D.xPos i u) := by
      intro i u
      change φ (D.torus t * D.xPos i u * (D.torus t)⁻¹) = φ' (D.xPos i u)
      rw [D.torus_conj_xPos, ha i, ha' i, ht i]
      congr 1
      change (a i).val * (((a i)⁻¹.val * (a' i).val) * u) = (a' i).val * u
      rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    have hψNeg : ∀ i v, ψ (D.xNeg i v) = φ' (D.xNeg i v) :=
      agree_on_xNeg_of_agree_on_torus_and_xPos hk hψ hφ' hψPos
    exact agree_on_all_of_agree_on_generators D hψT hψPos hψNeg
  · intro hPos
    have hNeg : ∀ i v, φ (D.xNeg i v) = φ' (D.xNeg i v) :=
      agree_on_xNeg_of_agree_on_torus_and_xPos hk hφ hφ' hPos
    exact ⟨hNeg, agree_on_all_of_agree_on_generators D hT hPos hNeg⟩
