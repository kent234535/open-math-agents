/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import OMAStatements.S_mo_188670

/-!
# Proof of Jones Polynomial as an Equivariant Hodge–Dirac Index (`mo-188670`)

Direct proof of `OMA.S_mo_188670.main`:
1. **McKean–Singer supersymmetric cancellation & Dirac index**: explicit `LinearEquiv` between
   nonzero `λ`-eigenspaces of `D₋ ∘ D₊` and `D₊ ∘ D₋`, plus rank–nullity on `D₊` and `D₋`;
2. **Euler–Poincaré formula**: telescoping induction on chain degree using
   `LinearMap.finrank_range_add_finrank_ker`;
3. **Khovanov graded Euler characteristic = Kauffman bracket & skein relation**: double-sum swap
   with `popcount_le` and even/odd index splitting `intSum_double`.
-/

namespace OMA.S_mo_188670

/-! ### Part 1: Equivariant McKean–Singer cancellation & Hodge–Dirac index -/

private theorem mckean_singer_cancel
    (K : Type) [Field K] (V W : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (D_plus : V →ₗ[K] W) (D_minus : W →ₗ[K] V)
    (lam : K) (hlam : lam ≠ 0) :
    Module.finrank K (LinearMap.ker (D_minus.comp D_plus - lam • LinearMap.id)) =
    Module.finrank K (LinearMap.ker (D_plus.comp D_minus - lam • LinearMap.id)) := by
  let e : LinearMap.ker (D_minus.comp D_plus - lam • LinearMap.id) ≃ₗ[K]
      LinearMap.ker (D_plus.comp D_minus - lam • LinearMap.id) :=
    { toFun := fun x =>
        ⟨D_plus x.1, by
          have hx : D_minus (D_plus x.1) = lam • x.1 := by
            have hmem := x.2
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
              LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hmem
            exact hmem
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.smul_apply, LinearMap.id_apply, hx, map_smul, sub_self]⟩
      map_add' := fun x y => by
        ext
        exact map_add D_plus x.1 y.1
      map_smul' := fun c x => by
        ext
        exact map_smul D_plus c x.1
      invFun := fun y =>
        ⟨lam⁻¹ • D_minus y.1, by
          have hy : D_plus (D_minus y.1) = lam • y.1 := by
            have hmem := y.2
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
              LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hmem
            exact hmem
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.smul_apply, LinearMap.id_apply, map_smul, map_smul, hy,
            map_smul, smul_smul, smul_smul, inv_mul_cancel₀ hlam, mul_inv_cancel₀ hlam, sub_self]⟩
      left_inv := fun x => by
        ext
        have hx : D_minus (D_plus x.1) = lam • x.1 := by
          have hmem := x.2
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hmem
          exact hmem
        simp only [hx, smul_smul, inv_mul_cancel₀ hlam, one_smul]
      right_inv := fun y => by
        ext
        have hy : D_plus (D_minus y.1) = lam • y.1 := by
          have hmem := y.2
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hmem
          exact hmem
        simp only [map_smul, hy, smul_smul, inv_mul_cancel₀ hlam, one_smul] }
  exact e.finrank_eq

private theorem dirac_index_eq
    (K : Type) [Field K] (V W : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (D_plus : V →ₗ[K] W) (D_minus : W →ₗ[K] V)
    (hrank : Module.finrank K (LinearMap.range D_plus) = Module.finrank K (LinearMap.range D_minus)) :
    (Module.finrank K (LinearMap.ker D_plus) : Int) -
      (Module.finrank K (LinearMap.ker D_minus) : Int) =
    (Module.finrank K V : Int) - (Module.finrank K W : Int) := by
  have hV := LinearMap.finrank_range_add_finrank_ker D_plus
  have hW := LinearMap.finrank_range_add_finrank_ker D_minus
  omega

/-! ### Part 2: Euler–Poincaré formula for finite chain complexes -/

private theorem euler_poincare_aux
    (K : Type) [Field K] (C : Nat → Type)
    [∀ r, AddCommGroup (C r)] [∀ r, Module K (C r)] [∀ r, Module.Finite K (C r)]
    (d : ∀ r, C r →ₗ[K] C (r + 1)) :
    ∀ k : Nat,
      intSum (fun r => (-1 : Int) ^ r * (Module.finrank K (C r) : Int)) (k + 1) =
      intSum (fun r =>
        (-1 : Int) ^ r *
          ((Module.finrank K (LinearMap.ker (d r)) : Int) -
            (if r = 0 then (0 : Int) else (Module.finrank K (LinearMap.range (d (r - 1))) : Int))))
        (k + 1) +
      (-1 : Int) ^ k * (Module.finrank K (LinearMap.range (d k)) : Int) := by
  intro k
  induction k with
  | zero =>
    simp only [intSum, Int.zero_add, ↓reduceIte, Int.sub_zero, Int.pow_zero, Int.one_mul]
    have h0 := LinearMap.finrank_range_add_finrank_ker (d 0)
    omega
  | succ k ih =>
    change intSum (fun r => (-1 : Int) ^ r * (Module.finrank K (C r) : Int)) (k + 1) +
        (-1 : Int) ^ (k + 1) * (Module.finrank K (C (k + 1)) : Int) =
      (intSum (fun r =>
        (-1 : Int) ^ r *
          ((Module.finrank K (LinearMap.ker (d r)) : Int) -
            (if r = 0 then (0 : Int) else (Module.finrank K (LinearMap.range (d (r - 1))) : Int))))
        (k + 1) +
      (-1 : Int) ^ (k + 1) *
        ((Module.finrank K (LinearMap.ker (d (k + 1))) : Int) -
          (if k + 1 = 0 then (0 : Int)
            else (Module.finrank K (LinearMap.range (d (k + 1 - 1))) : Int)))) +
      (-1 : Int) ^ (k + 1) * (Module.finrank K (LinearMap.range (d (k + 1))) : Int)
    rw [ih]
    have hk := LinearMap.finrank_range_add_finrank_ker (d (k + 1))
    have hne : k + 1 ≠ 0 := by omega
    have hsub : k + 1 - 1 = k := by omega
    rw [if_neg hne, hsub]
    have hpow : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by
      rw [Int.pow_succ]
      omega
    have hC : (Module.finrank K (C (k + 1)) : Int) =
        (Module.finrank K (LinearMap.range (d (k + 1))) : Int) +
        (Module.finrank K (LinearMap.ker (d (k + 1))) : Int) := by omega
    rw [hC, hpow, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_add, Int.mul_sub]
    omega

private theorem euler_poincare
    (K : Type) [Field K] (n : Nat) (C : Nat → Type)
    [∀ r, AddCommGroup (C r)] [∀ r, Module K (C r)] [∀ r, Module.Finite K (C r)]
    (d : ∀ r, C r →ₗ[K] C (r + 1))
    (hdn : d n = 0) :
    intSum (fun r => (-1 : Int) ^ r * (Module.finrank K (C r) : Int)) (n + 1) =
    intSum (fun r =>
      (-1 : Int) ^ r *
        ((Module.finrank K (LinearMap.ker (d r)) : Int) -
          (if r = 0 then (0 : Int) else (Module.finrank K (LinearMap.range (d (r - 1))) : Int))))
      (n + 1) := by
  rw [euler_poincare_aux K C d n]
  have hr : LinearMap.range (d n) = ⊥ := by
    rw [hdn, LinearMap.range_zero]
  rw [hr, finrank_bot]
  simp

/-! ### Part 3 & 4: Khovanov cube of resolutions, Kauffman bracket, and skein relation -/

private theorem intSum_zero_fun (n : Nat) : intSum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [intSum, ih]

private theorem intSum_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem intSum_add (f g : Nat → Int) (n : Nat) :
    intSum (fun i => f i + g i) n = intSum f n + intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih]
    omega

private theorem intSum_comm (f : Nat → Nat → Int) (m n : Nat) :
    intSum (fun i => intSum (fun j => f i j) n) m =
    intSum (fun j => intSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [intSum]
    exact (intSum_zero_fun n).symm
  | succ m ih =>
    simp only [intSum]
    rw [ih, ← intSum_add]

private theorem intSum_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    c * intSum f n = intSum (fun i => c * f i) n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, Int.mul_add, ih]

private theorem intSum_ite_eq (a : Nat) (v : Int) (m : Nat) (h : a < m) :
    intSum (fun r => if a = r then v else 0) m = v := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [intSum]
    if ham : a = m then
      subst ham
      rw [if_pos rfl]
      have hz : intSum (fun r => if a = r then v else 0) a = 0 := by
        rw [intSum_congr (g := fun _ => 0) (fun r hr => by
          have hne : a ≠ r := by omega
          rw [if_neg hne])]
        exact intSum_zero_fun a
      rw [hz, Int.zero_add]
    else
      rw [if_neg ham, Int.add_zero]
      exact ih (by omega)

private theorem intSum_double (f : Nat → Int) (m : Nat) :
    intSum f (2 * m) =
    intSum (fun s => f (2 * s)) m + intSum (fun s => f (2 * s + 1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hidx]
    simp only [intSum, ih]
    omega

private theorem popcount_le : ∀ n s, popcount n s ≤ n := by
  intro n
  induction n with
  | zero =>
    intro s
    simp [popcount]
  | succ n ih =>
    intro s
    simp only [popcount]
    have h1 := ih (s / 2)
    omega

private theorem khovanov_euler_eq_kauffman (n : Nat) (circles : Nat → Nat) (M : Nat) (q : Int) :
    intSum (fun r => (-1 : Int) ^ r * khovanovGradDim n circles M q r) (n + 1) =
    kauffmanBracket n circles M q := by
  unfold khovanovGradDim kauffmanBracket
  have h1 :
      intSum (fun r => (-1 : Int) ^ r *
        intSum (fun s =>
          if popcount n s = r then q ^ (r + (M - circles s)) * (q ^ 2 + 1) ^ circles s else 0)
          (2 ^ n)) (n + 1) =
      intSum (fun r =>
        intSum (fun s =>
          if popcount n s = r then
            (-1 : Int) ^ popcount n s * q ^ (popcount n s + (M - circles s)) *
              (q ^ 2 + 1) ^ circles s
          else 0) (2 ^ n)) (n + 1) := by
    apply intSum_congr
    intro r _
    rw [intSum_mul_left]
    apply intSum_congr
    intro s _
    if hpr : popcount n s = r then
      rw [if_pos hpr, if_pos hpr, hpr, Int.mul_assoc]
    else
      rw [if_neg hpr, if_neg hpr, Int.mul_zero]
  rw [h1, intSum_comm]
  apply intSum_congr
  intro s _
  exact intSum_ite_eq (popcount n s) _ (n + 1) (Nat.lt_succ_of_le (popcount_le n s))

private theorem kauffman_skein (n : Nat) (circles : Nat → Nat) (M : Nat) (q : Int) :
    kauffmanBracket (n + 1) circles M q =
    kauffmanBracket n (fun s => circles (2 * s)) M q -
    q * kauffmanBracket n (fun s => circles (2 * s + 1)) M q := by
  unfold kauffmanBracket
  have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow2, intSum_double]
  have heven :
      intSum (fun s =>
        (-1 : Int) ^ popcount (n + 1) (2 * s) *
          q ^ (popcount (n + 1) (2 * s) + (M - circles (2 * s))) *
          (q ^ 2 + 1) ^ circles (2 * s)) (2 ^ n) =
      intSum (fun s =>
        (-1 : Int) ^ popcount n s *
          q ^ (popcount n s + (M - circles (2 * s))) *
          (q ^ 2 + 1) ^ circles (2 * s)) (2 ^ n) := by
    apply intSum_congr
    intro s _
    have hp : popcount (n + 1) (2 * s) = popcount n s := by
      simp only [popcount]
      have hm : (2 * s) % 2 = 0 := by omega
      have hd : (2 * s) / 2 = s := by omega
      rw [hm, hd, Nat.zero_add]
    rw [hp]
  have hodd :
      intSum (fun s =>
        (-1 : Int) ^ popcount (n + 1) (2 * s + 1) *
          q ^ (popcount (n + 1) (2 * s + 1) + (M - circles (2 * s + 1))) *
          (q ^ 2 + 1) ^ circles (2 * s + 1)) (2 ^ n) =
      (-q) * intSum (fun s =>
        (-1 : Int) ^ popcount n s *
          q ^ (popcount n s + (M - circles (2 * s + 1))) *
          (q ^ 2 + 1) ^ circles (2 * s + 1)) (2 ^ n) := by
    rw [intSum_mul_left]
    apply intSum_congr
    intro s _
    have hp : popcount (n + 1) (2 * s + 1) = popcount n s + 1 := by
      simp only [popcount]
      have hm : (2 * s + 1) % 2 = 1 := by omega
      have hd : (2 * s + 1) / 2 = s := by omega
      rw [hm, hd]
      omega
    rw [hp]
    have hexp : popcount n s + 1 + (M - circles (2 * s + 1)) =
        (popcount n s + (M - circles (2 * s + 1))) + 1 := by omega
    rw [hexp, Int.pow_succ (-1 : Int), Int.pow_succ q]
    have hmul :
        ((-1 : Int) ^ popcount n s * -1) *
          (q ^ (popcount n s + (M - circles (2 * s + 1))) * q) *
          (q ^ 2 + 1) ^ circles (2 * s + 1) =
        (-q) * ((-1 : Int) ^ popcount n s *
          q ^ (popcount n s + (M - circles (2 * s + 1))) *
          (q ^ 2 + 1) ^ circles (2 * s + 1)) := by
      ring
    exact hmul
  rw [heven, hodd, Int.neg_mul]
  dsimp only
  omega

end OMA.S_mo_188670

theorem OMA.solution : type_of% @OMA.S_mo_188670.main :=
  ⟨fun K _ V W _ _ _ _ _ _ D_plus D_minus =>
    ⟨OMA.S_mo_188670.mckean_singer_cancel K V W D_plus D_minus,
     OMA.S_mo_188670.dirac_index_eq K V W D_plus D_minus⟩,
   fun K _ n C _ _ _ d hdn => OMA.S_mo_188670.euler_poincare K n C d hdn,
   OMA.S_mo_188670.khovanov_euler_eq_kauffman,
   OMA.S_mo_188670.kauffman_skein⟩
