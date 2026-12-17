/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import OMAStatements.S_mo_408626

/-!
# Proof of `mo-408626`: Non-Archimedean Quasi-Split Gindikin–Karpelevich Formula

We prove `OMA.S_mo_408626.main` in four self-contained parts:
1. `split_gk_hasSum`: evaluates the rank-1 split (`A₁`) shell series by peeling off `m = 0`
   and summing the geometric series in `X`;
2. `su3_gk_hasSum`: evaluates the rank-1 unramified quasi-split (`²A₂`, `SU₃`) shell series by
   peeling off `m = 0`, splitting into even and odd indices via `HasSum.even_add_odd`, and
   summing the two geometric series in `X²`;
3. `heisenberg_step_card`: proves the finite-field Heisenberg step count via fiberwise
   translation bijections for the surjective trace `Tr : K →+ k`;
4. `quasisplit_gk_product`: combines the rank-1 identities across any finite index set of
   relative roots.
-/

namespace OMA.S_mo_408626.Proof

private theorem split_gk_hasSum (q X : ℝ) (hq : 0 < q) (hX : |X| < 1) :
    HasSum (fun m => splitShellVol q m * (X / q) ^ m) ((1 - X / q) / (1 - X)) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have h1X : 1 - X ≠ 0 := by
    have hlt : X < 1 := (abs_lt.mp hX).2
    linarith
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, splitShellVol, pow_zero, mul_one]
  have hterm : (fun m : ℕ => (q ^ (m + 1) - q ^ m) * (X / q) ^ (m + 1)) =
      fun m : ℕ => (X - X / q) * X ^ m := by
    funext m
    rw [div_pow, pow_succ q m, pow_succ X m]
    have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
    field_simp [hq0, hqm]
  rw [hterm]
  have hgeom : HasSum (fun m : ℕ => (X - X / q) * X ^ m) ((X - X / q) * (1 - X)⁻¹) :=
    (hasSum_geometric_of_abs_lt_one hX).mul_left (X - X / q)
  have hval : (X - X / q) * (1 - X)⁻¹ = (1 - X / q) / (1 - X) - 1 := by
    field_simp [hq0, h1X]
    ring
  rw [hval] at hgeom
  exact hgeom

private theorem su3_even_shell (q X : ℝ) (hq0 : q ≠ 0) (k : ℕ) :
    su3ShellVol q (2 * k + 1) * (X / q ^ 2) ^ (2 * k + 1) =
      (X / q - X / q ^ 2) * (X ^ 2) ^ k := by
  have h1 : 2 * (2 * k + 1) - (2 * k + 1) % 2 = 4 * k + 1 := by omega
  have h2 : 2 * (2 * k) - (2 * k) % 2 = 4 * k := by omega
  simp only [su3ShellVol, su3BallVol, h1, h2]
  rw [div_pow, ← pow_mul q 2 (2 * k + 1), show 2 * (2 * k + 1) = 4 * k + 2 by omega]
  rw [show X ^ (2 * k + 1) = (X ^ 2) ^ k * X by rw [← pow_mul, pow_succ]]
  have hq4 : q ^ (4 * k) ≠ 0 := pow_ne_zero (4 * k) hq0
  rw [pow_succ q (4 * k), show 4 * k + 2 = (4 * k) + 2 by omega, pow_add]
  field_simp [hq0, hq4]

private theorem su3_odd_shell (q X : ℝ) (hq0 : q ≠ 0) (k : ℕ) :
    su3ShellVol q (2 * k + 2) * (X / q ^ 2) ^ (2 * k + 2) =
      (X ^ 2 - X ^ 2 / q ^ 3) * (X ^ 2) ^ k := by
  have h1 : 2 * (2 * k + 2) - (2 * k + 2) % 2 = 4 * k + 4 := by omega
  have h2 : 2 * (2 * k + 1) - (2 * k + 1) % 2 = 4 * k + 1 := by omega
  simp only [su3ShellVol, su3BallVol, h1, h2]
  rw [div_pow, ← pow_mul q 2 (2 * k + 2), show 2 * (2 * k + 2) = 4 * k + 4 by omega]
  rw [show X ^ (2 * k + 2) = (X ^ 2) ^ k * X ^ 2 by rw [← pow_mul, pow_add]]
  have hq4 : q ^ (4 * k) ≠ 0 := pow_ne_zero (4 * k) hq0
  rw [show 4 * k + 4 = (4 * k) + 4 by omega, show 4 * k + 1 = (4 * k) + 1 by omega,
    pow_add, pow_add]
  field_simp [hq0, hq4]

private theorem su3_gk_hasSum (q X : ℝ) (hq : 0 < q) (hX : |X| < 1) :
    HasSum (fun m => su3ShellVol q m * (X / q ^ 2) ^ m)
      (((1 - X / q ^ 2) / (1 - X)) * ((1 + X / q) / (1 + X))) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have h1mX : 1 - X ≠ 0 := by
    have hlt : X < 1 := (abs_lt.mp hX).2
    linarith
  have h1pX : 1 + X ≠ 0 := by
    have hgt : -1 < X := (abs_lt.mp hX).1
    linarith
  have hX2 : |X ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg X]
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, su3ShellVol, pow_zero, mul_one]
  let g : ℕ → ℝ := fun m => su3ShellVol q (m + 1) * (X / q ^ 2) ^ (m + 1)
  have heven : HasSum (fun k : ℕ => g (2 * k))
      ((X / q - X / q ^ 2) * (1 - X ^ 2)⁻¹) := by
    have hfn : (fun k : ℕ => g (2 * k)) =
        fun k : ℕ => (X / q - X / q ^ 2) * (X ^ 2) ^ k :=
      funext (su3_even_shell q X hq0)
    rw [hfn]
    exact (hasSum_geometric_of_abs_lt_one hX2).mul_left (X / q - X / q ^ 2)
  have hodd : HasSum (fun k : ℕ => g (2 * k + 1))
      ((X ^ 2 - X ^ 2 / q ^ 3) * (1 - X ^ 2)⁻¹) := by
    have hfn : (fun k : ℕ => g (2 * k + 1)) =
        fun k : ℕ => (X ^ 2 - X ^ 2 / q ^ 3) * (X ^ 2) ^ k :=
      funext (su3_odd_shell q X hq0)
    rw [hfn]
    exact (hasSum_geometric_of_abs_lt_one hX2).mul_left (X ^ 2 - X ^ 2 / q ^ 3)
  have hcomb : HasSum g
      ((X / q - X / q ^ 2) * (1 - X ^ 2)⁻¹ + (X ^ 2 - X ^ 2 / q ^ 3) * (1 - X ^ 2)⁻¹) :=
    HasSum.even_add_odd heven hodd
  have hval : (X / q - X / q ^ 2) * (1 - X ^ 2)⁻¹ + (X ^ 2 - X ^ 2 / q ^ 3) * (1 - X ^ 2)⁻¹ =
      ((1 - X / q ^ 2) / (1 - X)) * ((1 + X / q) / (1 + X)) - 1 := by
    have h1X2 : 1 - X ^ 2 ≠ 0 := by
      have hfac : 1 - X ^ 2 = (1 - X) * (1 + X) := by ring
      rw [hfac]
      exact mul_ne_zero h1mX h1pX
    field_simp [hq0, h1mX, h1pX, h1X2]
    ring
  rw [hval] at hcomb
  exact hcomb

private theorem heisenberg_step_card (K k : Type) [AddCommGroup K] [AddCommGroup k]
    [Fintype K] [Fintype k] [DecidableEq k] (Tr : K →+ k) (Nm : K → k)
    (hsurj : Function.Surjective Tr) :
    Fintype.card { p : K × K // Nm p.1 + Tr p.2 = 0 } * Fintype.card k =
      Fintype.card K * Fintype.card K := by
  have hfiber : ∀ a : k, Fintype.card { v : K // Tr v = a } = Fintype.card { v : K // Tr v = 0 } := by
    intro a
    rcases hsurj a with ⟨v0, hv0⟩
    refine Fintype.card_congr
      { toFun := fun v => ⟨v.1 - v0, by rw [map_sub, v.2, hv0, sub_self]⟩
        invFun := fun w => ⟨w.1 + v0, by rw [map_add, w.2, hv0, zero_add]⟩
        left_inv := fun v => Subtype.ext (sub_add_cancel v.1 v0)
        right_inv := fun w => Subtype.ext (add_sub_cancel_right w.1 v0) }
  have hK : Fintype.card K = Fintype.card k * Fintype.card { v : K // Tr v = 0 } := by
    have heq := (Fintype.card_congr (Equiv.sigmaFiberEquiv Tr)).symm
    rw [Fintype.card_sigma] at heq
    rw [heq]
    calc
      ∑ a : k, Fintype.card { v : K // Tr v = a }
          = ∑ _a : k, Fintype.card { v : K // Tr v = 0 } := Finset.sum_congr rfl (fun a _ => hfiber a)
      _ = Fintype.card k * Fintype.card { v : K // Tr v = 0 } := by simp
  have hH : Fintype.card { p : K × K // Nm p.1 + Tr p.2 = 0 } =
      Fintype.card K * Fintype.card { v : K // Tr v = 0 } := by
    let e : { p : K × K // Nm p.1 + Tr p.2 = 0 } ≃ Σ u : K, { v : K // Tr v = -Nm u } :=
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, eq_neg_of_add_eq_zero_right p.2⟩⟩
        invFun := fun s => ⟨(s.1, s.2.1), by rw [s.2.2, add_neg_cancel]⟩
        left_inv := fun p => by
          cases p with
          | mk uv huv =>
            cases uv
            rfl
        right_inv := fun s => by
          cases s with
          | mk u v =>
            cases v
            rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    calc
      ∑ u : K, Fintype.card { v : K // Tr v = -Nm u }
          = ∑ _u : K, Fintype.card { v : K // Tr v = 0 } := Finset.sum_congr rfl (fun u _ => hfiber (-Nm u))
      _ = Fintype.card K * Fintype.card { v : K // Tr v = 0 } := by simp
  rw [hH, mul_assoc, mul_comm (Fintype.card { v : K // Tr v = 0 }), ← hK]

private theorem quasisplit_gk_product (ι : Type) [Fintype ι] (spec : ι → RootFactor)
    (hspec : ∀ i, 0 < (spec i).q ∧ |(spec i).X| < 1) :
    (∏ i : ι, ∑' m : ℕ, rootShellTerm (spec i) m) = ∏ i : ι, gkFactor (spec i) := by
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rcases hspec i with ⟨hq, hX⟩
  cases hkind : (spec i).kind
  · simp only [rootShellTerm, gkFactor, hkind]
    exact (split_gk_hasSum (spec i).q (spec i).X hq hX).tsum_eq
  · simp only [rootShellTerm, gkFactor, hkind]
    exact (su3_gk_hasSum (spec i).q (spec i).X hq hX).tsum_eq

end OMA.S_mo_408626.Proof

/-- Proof of `OMA.S_mo_408626.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_408626.main :=
  ⟨OMA.S_mo_408626.Proof.split_gk_hasSum,
   OMA.S_mo_408626.Proof.su3_gk_hasSum,
   OMA.S_mo_408626.Proof.heisenberg_step_card,
   OMA.S_mo_408626.Proof.quasisplit_gk_product⟩
