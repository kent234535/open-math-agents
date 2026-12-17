/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import OMAStatements.S_mo_322010

/-!
# Proof for `mo-322010`: Galois representation of an elliptic curve with CM

Purely constructive first-principles proof (zero `Classical.choice`, zero extra imports beyond
`OMAStatements.S_mo_322010`).
-/

namespace OMA.P_mo_322010

open OMA.S_mo_322010

/-! ## Section 1: Basic `Mat2` and Modular Congruence Algebra -/

private theorem int_dvd_sub_self (n x : Int) : n ∣ (x - x) := by
  rw [Int.sub_self]
  exact Int.dvd_zero n

private theorem int_dvd_sub_symm {n x y : Int} (h : n ∣ (x - y)) : n ∣ (y - x) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [Int.mul_neg]
  omega

private theorem int_dvd_sub_trans {n x y z : Int} (h1 : n ∣ (x - y)) (h2 : n ∣ (y - z)) :
    n ∣ (x - z) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add]
  omega

private theorem int_dvd_sub_add {n a b c d : Int} (h1 : n ∣ (a - b)) (h2 : n ∣ (c - d)) :
    n ∣ ((a + c) - (b + d)) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add]
  omega

private theorem int_dvd_sub_mul {n a b c d : Int} (h1 : n ∣ (a - b)) (h2 : n ∣ (c - d)) :
    n ∣ (a * c - b * d) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  have ha : a = b + n * k1 := by omega
  have hc : c = d + n * k2 := by omega
  rw [ha, hc]
  refine ⟨k1 * d + b * k2 + n * k1 * k2, ?_⟩
  have h1' : (b + n * k1) * (d + n * k2) =
      b * d + b * (n * k2) + (n * k1) * d + (n * k1) * (n * k2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  rw [h1']
  have h2' : n * (k1 * d + b * k2 + n * k1 * k2) =
      n * (k1 * d) + n * (b * k2) + n * (n * k1 * k2) := by
    rw [Int.mul_add, Int.mul_add]
  rw [h2']
  have e1 : b * (n * k2) = n * (b * k2) := by
    rw [← Int.mul_assoc, Int.mul_comm b n, Int.mul_assoc]
  have e2 : (n * k1) * d = n * (k1 * d) := Int.mul_assoc n k1 d
  have e3 : (n * k1) * (n * k2) = n * (n * k1 * k2) := by
    rw [Int.mul_assoc n k1 (n * k2), ← Int.mul_assoc k1 n k2, Int.mul_comm k1 n,
        Int.mul_assoc n k1 k2]
  rw [e1, e2, e3]
  omega

private theorem matEqMod_refl (n : Nat) (A : Mat2) : MatEqMod n A A :=
  ⟨int_dvd_sub_self _ _, int_dvd_sub_self _ _, int_dvd_sub_self _ _, int_dvd_sub_self _ _⟩

private theorem matEqMod_symm {n : Nat} {A B : Mat2} (h : MatEqMod n A B) : MatEqMod n B A :=
  ⟨int_dvd_sub_symm h.1, int_dvd_sub_symm h.2.1, int_dvd_sub_symm h.2.2.1,
    int_dvd_sub_symm h.2.2.2⟩

private theorem matEqMod_trans {n : Nat} {A B C : Mat2}
    (h1 : MatEqMod n A B) (h2 : MatEqMod n B C) : MatEqMod n A C :=
  ⟨int_dvd_sub_trans h1.1 h2.1, int_dvd_sub_trans h1.2.1 h2.2.1,
    int_dvd_sub_trans h1.2.2.1 h2.2.2.1, int_dvd_sub_trans h1.2.2.2 h2.2.2.2⟩

private theorem matEqMod_mul {n : Nat} {A B C D : Mat2}
    (h1 : MatEqMod n A B) (h2 : MatEqMod n C D) :
    MatEqMod n (matMul A C) (matMul B D) :=
  ⟨int_dvd_sub_add (int_dvd_sub_mul h1.1 h2.1) (int_dvd_sub_mul h1.2.1 h2.2.2.1),
   int_dvd_sub_add (int_dvd_sub_mul h1.1 h2.2.1) (int_dvd_sub_mul h1.2.1 h2.2.2.2),
   int_dvd_sub_add (int_dvd_sub_mul h1.2.2.1 h2.1) (int_dvd_sub_mul h1.2.2.2 h2.2.2.1),
   int_dvd_sub_add (int_dvd_sub_mul h1.2.2.1 h2.2.1) (int_dvd_sub_mul h1.2.2.2 h2.2.2.2)⟩

private theorem matEqMod_of_eq {n : Nat} {A B : Mat2} (h : A = B) : MatEqMod n A B := by
  subst h
  exact matEqMod_refl n A

private theorem int_mul2_assoc_entry (a b c d e f g h : Int) :
    (a * b + c * d) * e + (a * f + c * g) * h =
      a * (b * e + f * h) + c * (d * e + g * h) := by
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  omega

private theorem matMul_assoc (A B C : Mat2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A with
  | mk a11 a12 a21 a22 =>
    cases B with
    | mk b11 b12 b21 b22 =>
      cases C with
      | mk c11 c12 c21 c22 =>
        simp only [matMul]
        congr 1
        · exact int_mul2_assoc_entry a11 b11 a12 b21 c11 b12 b22 c21
        · exact int_mul2_assoc_entry a11 b11 a12 b21 c12 b12 b22 c22
        · exact int_mul2_assoc_entry a21 b11 a22 b21 c11 b12 b22 c21
        · exact int_mul2_assoc_entry a21 b11 a22 b21 c12 b12 b22 c22

private theorem matMul_id_left (A : Mat2) : matMul matId A = A := by
  cases A with
  | mk a11 a12 a21 a22 =>
    simp only [matMul, matId, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]

private theorem matMul_id_right (A : Mat2) : matMul A matId = A := by
  cases A with
  | mk a11 a12 a21 a22 =>
    simp only [matMul, matId, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

private theorem isUnitMod_congr {n : Nat} {x y : Int} (h : (n : Int) ∣ (x - y))
    (hx : IsUnitMod n x) : IsUnitMod n y := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨u, ?_⟩
  have hmul : (n : Int) ∣ (y * u - x * u) :=
    int_dvd_sub_mul (int_dvd_sub_symm h) (int_dvd_sub_self (n : Int) u)
  exact int_dvd_sub_trans hmul hu

/-! ## Section 2: Cartan Subgroup and Complex Conjugation Algebra -/

private theorem cartanMat_det (delta phi a b : Int) :
    matDet (cartanMat delta phi a b) = a * a + delta * a * b + phi * b * b := by
  simp only [matDet, cartanMat]
  rw [Int.mul_add, Int.neg_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg]
  have h1 : a * (delta * b) = delta * a * b := by
    rw [← Int.mul_assoc, Int.mul_comm a delta]
  rw [h1]

private theorem cartanMat_mul (delta phi a b c d : Int) :
    matMul (cartanMat delta phi a b) (cartanMat delta phi c d) =
      cartanMat delta phi (a * c - phi * b * d) (a * d + b * c + delta * b * d) := by
  simp only [matMul, cartanMat]
  congr 1
  · rw [Int.neg_mul, Int.neg_mul]
    omega
  · rw [Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    have e1 : a * (phi * d) = phi * (a * d) := by
      rw [← Int.mul_assoc, Int.mul_comm a phi, Int.mul_assoc]
    have e2 : phi * b * c = phi * (b * c) := Int.mul_assoc phi b c
    have e3 : phi * b * (delta * d) = phi * (delta * b * d) := by
      rw [Int.mul_assoc phi b (delta * d), ← Int.mul_assoc b delta d,
          Int.mul_comm b delta, Int.mul_assoc delta b d]
    rw [e1, e2, e3]
    omega
  · rw [Int.add_mul, Int.mul_assoc]
    omega
  · rw [Int.neg_mul, Int.mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add]
    have e1 : b * (phi * d) = phi * b * d := by
      rw [← Int.mul_assoc, Int.mul_comm b phi]
    have e2 : a * (delta * d) = delta * (a * d) := by
      rw [← Int.mul_assoc, Int.mul_comm a delta, Int.mul_assoc]
    have e3 : delta * b * c = delta * (b * c) := Int.mul_assoc delta b c
    have e4 : delta * b * (delta * d) = delta * (delta * b * d) := by
      rw [Int.mul_assoc delta b (delta * d), ← Int.mul_assoc b delta d,
          Int.mul_comm b delta, Int.mul_assoc delta b d]
    rw [e1, e2, e3, e4]
    omega

private theorem cartanMat_comm (delta phi a b c d : Int) :
    matMul (cartanMat delta phi a b) (cartanMat delta phi c d) =
      matMul (cartanMat delta phi c d) (cartanMat delta phi a b) := by
  rw [cartanMat_mul, cartanMat_mul]
  congr 1
  · have e1 : a * c = c * a := Int.mul_comm a c
    have e2 : phi * b * d = phi * d * b := by
      rw [Int.mul_assoc, Int.mul_comm b d, ← Int.mul_assoc]
    rw [e1, e2]
  · have e1 : a * d = d * a := Int.mul_comm a d
    have e2 : b * c = c * b := Int.mul_comm b c
    have e3 : delta * b * d = delta * d * b := by
      rw [Int.mul_assoc, Int.mul_comm b d, ← Int.mul_assoc]
    rw [e1, e2, e3]
    omega

private theorem inCartan_abelian (n : Nat) (delta phi : Int) :
    IsAbelianMod n (InCartan n delta phi) := by
  intro A B ⟨a, b, hA, _⟩ ⟨c, d, hB, _⟩
  exact matEqMod_trans (matEqMod_mul hA hB)
    (matEqMod_trans (matEqMod_of_eq (cartanMat_comm delta phi a b c d))
      (matEqMod_mul (matEqMod_symm hB) (matEqMod_symm hA)))

private theorem conjMat_sq (delta : Int) :
    matMul (conjMat delta) (conjMat delta) = matId := by
  simp only [matMul, conjMat, matId]
  congr 1 <;> omega

private theorem conjMat_cartan_conj (delta phi a b : Int) :
    matMul (matMul (conjMat delta) (cartanMat delta phi a b)) (conjMat delta) =
      cartanMat delta phi (a + delta * b) (-b) := by
  simp only [matMul, conjMat, cartanMat, Int.one_mul, Int.zero_mul, Int.mul_one, Int.mul_zero,
    Int.add_zero, Int.zero_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  congr 1
  · rw [Int.add_mul, Int.mul_add delta a (delta * b), Int.mul_comm a delta,
        Int.mul_comm (delta * b) delta]
    omega
  · rw [Int.mul_comm b delta]
    omega

private theorem cartan_comm_conj_iff (n : Nat) (delta phi a b : Int) :
    MatEqMod n
      (matMul (cartanMat delta phi a b) (conjMat delta))
      (matMul (conjMat delta) (cartanMat delta phi a b)) ↔
    ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ delta * b) := by
  constructor
  · intro ⟨_, _, h21, h22⟩
    simp only [matMul, cartanMat, conjMat] at h21 h22
    refine ⟨?_, ?_⟩
    · have e1 : b * 1 + (a + delta * b) * 0 - (0 * a + -1 * b) = 2 * b := by omega
      rwa [e1] at h21
    · have e2 : b * delta + (a + delta * b) * -1 - (0 * (-phi * b) + -1 * (a + delta * b)) =
          delta * b := by
        have hc : b * delta = delta * b := Int.mul_comm b delta
        omega
      rwa [e2] at h22
  · intro ⟨h2b, hdb⟩
    obtain ⟨k1, hk1⟩ := h2b
    obtain ⟨k2, hk2⟩ := hdb
    simp only [MatEqMod, matMul, cartanMat, conjMat]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨-k2, ?_⟩
      rw [Int.mul_neg]
      omega
    · refine ⟨phi * k1 - delta * k2, ?_⟩
      rw [Int.mul_sub, ← Int.mul_assoc (n : Int) phi k1, Int.mul_comm (n : Int) phi,
          Int.mul_assoc phi (n : Int) k1, ← Int.mul_assoc (n : Int) delta k2,
          Int.mul_comm (n : Int) delta, Int.mul_assoc delta (n : Int) k2, ← hk1, ← hk2]
      rw [Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.neg_neg]
      have e1 : a * delta = delta * a := Int.mul_comm a delta
      have e2 : phi * (2 * b) = phi * b + phi * b := by
        have h2 : 2 * b = b + b := by omega
        rw [h2, Int.mul_add]
      rw [e1, e2]
      omega
    · refine ⟨k1, ?_⟩
      omega
    · refine ⟨k2, ?_⟩
      have hc : b * delta = delta * b := Int.mul_comm b delta
      omega

private theorem cartan_has_inv {n : Nat} {delta phi a b : Int}
    (hu : IsUnitMod n (matDet (cartanMat delta phi a b))) :
    ∃ Ainv : Mat2, InCartan n delta phi Ainv ∧
      MatEqMod n (matMul (cartanMat delta phi a b) Ainv) matId ∧
      MatEqMod n (matMul Ainv (cartanMat delta phi a b)) matId := by
  obtain ⟨u, hdu⟩ := hu
  let a' := u * (a + delta * b)
  let b' := -(u * b)
  let Ainv := cartanMat delta phi a' b'
  have hprod : matMul (cartanMat delta phi a b) Ainv =
      cartanMat delta phi (matDet (cartanMat delta phi a b) * u) 0 := by
    rw [cartanMat_mul]
    congr 1
    · rw [cartanMat_det]
      dsimp only [a', b']
      rw [Int.mul_neg, Int.sub_eq_add_neg, Int.neg_neg, Int.mul_add, Int.mul_add,
          Int.add_mul, Int.add_mul]
      have e1 : a * (u * a) = a * a * u := by
        rw [← Int.mul_assoc, Int.mul_comm a u, Int.mul_assoc, Int.mul_comm u (a * a)]
      have e2 : a * (u * (delta * b)) = delta * a * b * u := by
        rw [← Int.mul_assoc, Int.mul_comm a u, Int.mul_assoc, Int.mul_comm u (a * (delta * b)),
            ← Int.mul_assoc a delta b, Int.mul_comm a delta]
      have e3 : phi * b * (u * b) = phi * b * b * u := by
        rw [← Int.mul_assoc, Int.mul_assoc phi b u, Int.mul_comm b u, ← Int.mul_assoc phi u b,
            Int.mul_comm phi u, Int.mul_assoc u phi b, Int.mul_assoc, Int.mul_comm u (phi * b * b)]
      rw [e1, e2, e3]
    · dsimp only [a', b']
      rw [Int.mul_neg, Int.mul_neg, Int.mul_add, Int.mul_add]
      have e1 : a * (u * b) = b * (u * a) := by
        rw [← Int.mul_assoc, Int.mul_comm a u, Int.mul_assoc, Int.mul_comm a b,
            ← Int.mul_assoc, Int.mul_comm u b, Int.mul_assoc]
      have e2 : delta * b * (u * b) = b * (u * (delta * b)) := by
        rw [Int.mul_assoc delta b (u * b), Int.mul_comm delta (b * (u * b)),
            Int.mul_assoc b (u * b) delta, Int.mul_assoc u b delta, Int.mul_comm b delta]
      rw [e1, e2]
      omega
  have hright : MatEqMod n (matMul (cartanMat delta phi a b) Ainv) matId := by
    rw [hprod]
    simp only [MatEqMod, cartanMat, matId, Int.mul_zero, Int.add_zero]
    exact ⟨hdu, int_dvd_sub_self _ _, int_dvd_sub_self _ _, hdu⟩
  have hleft : MatEqMod n (matMul Ainv (cartanMat delta phi a b)) matId := by
    rw [cartanMat_comm]
    exact hright
  have hdet_inv : IsUnitMod n (matDet Ainv) := by
    have hdet_eq : matDet Ainv = u * u * matDet (cartanMat delta phi a b) := by
      rw [cartanMat_det, cartanMat_det]
      dsimp only [a', b']
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_add, Int.add_mul]
      have f1 : u * a * (u * a) = u * u * (a * a) := by
        rw [Int.mul_assoc u a (u * a), ← Int.mul_assoc a u a, Int.mul_comm a u,
            Int.mul_assoc u a a, ← Int.mul_assoc]
      have f2 : u * a * (u * (delta * b)) = u * u * (delta * a * b) := by
        rw [Int.mul_assoc u a (u * (delta * b)), ← Int.mul_assoc a u (delta * b),
            Int.mul_comm a u, Int.mul_assoc u a (delta * b), ← Int.mul_assoc a delta b,
            Int.mul_comm a delta, ← Int.mul_assoc]
      have f3 : u * (delta * b) * (u * a) = u * u * (delta * a * b) := by
        rw [Int.mul_assoc u (delta * b) (u * a), ← Int.mul_assoc (delta * b) u a,
            Int.mul_comm (delta * b) u, Int.mul_assoc u (delta * b) a,
            Int.mul_assoc delta b a, Int.mul_comm b a, ← Int.mul_assoc delta a b,
            ← Int.mul_assoc]
      have f4 : u * (delta * b) * (u * (delta * b)) = delta * (u * (delta * b)) * (u * b) := by
        ac_rfl
      have f5 : delta * (u * a) * (u * b) = u * u * (delta * a * b) := by
        ac_rfl
      have f6 : phi * (u * b) * (u * b) = u * u * (phi * b * b) := by
        ac_rfl
      rw [f1, f2, f3, f4, f5, f6]
      omega
    rw [hdet_eq]
    refine ⟨matDet (cartanMat delta phi a b), ?_⟩
    have e : u * u * matDet (cartanMat delta phi a b) * matDet (cartanMat delta phi a b) - 1 =
        (matDet (cartanMat delta phi a b) * u - 1) * (matDet (cartanMat delta phi a b) * u + 1) := by
      rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      have e1 : u * u * matDet (cartanMat delta phi a b) * matDet (cartanMat delta phi a b) =
          matDet (cartanMat delta phi a b) * u * (matDet (cartanMat delta phi a b) * u) := by
        rw [Int.mul_assoc (matDet (cartanMat delta phi a b)) u _,
            ← Int.mul_assoc u (matDet (cartanMat delta phi a b)) u,
            Int.mul_comm u (matDet (cartanMat delta phi a b)),
            Int.mul_assoc (matDet (cartanMat delta phi a b)) u u,
            ← Int.mul_assoc (matDet (cartanMat delta phi a b)) (matDet (cartanMat delta phi a b)) (u * u),
            Int.mul_comm (matDet (cartanMat delta phi a b) * matDet (cartanMat delta phi a b)) (u * u),
            ← Int.mul_assoc]
      rw [e1]
      omega
    rw [e]
    obtain ⟨k, hk⟩ := hdu
    refine ⟨k * (matDet (cartanMat delta phi a b) * u + 1), ?_⟩
    rw [← Int.mul_assoc, ← hk]
  exact ⟨Ainv, ⟨a', b', matEqMod_refl n Ainv, hdet_inv⟩, hright, hleft⟩

private theorem inCartan_has_inv {n : Nat} {delta phi : Int} {C : Mat2}
    (hC : InCartan n delta phi C) :
    ∃ Cinv : Mat2, InCartan n delta phi Cinv ∧
      MatEqMod n (matMul C Cinv) matId ∧
      MatEqMod n (matMul Cinv C) matId := by
  obtain ⟨a, b, hEq, hu⟩ := hC
  obtain ⟨Ainv, hAinv, hR, hL⟩ := cartan_has_inv hu
  refine ⟨Ainv, hAinv,
    matEqMod_trans (matEqMod_mul hEq (matEqMod_refl n Ainv)) hR,
    matEqMod_trans (matEqMod_mul (matEqMod_refl n Ainv) hEq) hL⟩

private theorem inCartan_mul {n : Nat} {delta phi : Int} {A B : Mat2}
    (hA : InCartan n delta phi A) (hB : InCartan n delta phi B) :
    InCartan n delta phi (matMul A B) := by
  obtain ⟨a, b, hAe, huA⟩ := hA
  obtain ⟨c, d, hBe, huB⟩ := hB
  refine ⟨a * c - phi * b * d, a * d + b * c + delta * b * d, ?_, ?_⟩
  · exact matEqMod_trans (matEqMod_mul hAe hBe) (matEqMod_of_eq (cartanMat_mul delta phi a b c d))
  · obtain ⟨u, hu⟩ := huA
    obtain ⟨v, hv⟩ := huB
    have hdet_mul : matDet (cartanMat delta phi (a * c - phi * b * d) (a * d + b * c + delta * b * d)) =
        matDet (cartanMat delta phi a b) * matDet (cartanMat delta phi c d) := by
      rw [← cartanMat_mul]
      simp only [matDet, matMul]
      have hgeneral : ∀ p q r s t w x y : Int,
          (p * t + q * x) * (r * w + s * y) - (p * w + q * y) * (r * t + s * x) =
          (p * s - q * r) * (t * y - w * x) := by
        intro p q r s t w x y
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
            Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have e1 : p * t * (r * w) = p * w * (r * t) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc t r w, Int.mul_comm t r,
              Int.mul_assoc r t w, Int.mul_comm t w, ← Int.mul_assoc r w t,
              Int.mul_comm r w, Int.mul_assoc w r t]
        have e2 : p * t * (s * y) = p * s * (t * y) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc t s y, Int.mul_comm t s,
              Int.mul_assoc s t y]
        have e3 : q * x * (r * w) = q * r * (w * x) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc x r w, Int.mul_comm x r,
              Int.mul_assoc r x w, Int.mul_comm x w]
        have e4 : q * x * (s * y) = q * y * (s * x) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc x s y, Int.mul_comm x s,
              Int.mul_assoc s x y, Int.mul_comm x y, ← Int.mul_assoc s y x,
              Int.mul_comm s y, Int.mul_assoc y s x]
        have e5 : p * w * (s * x) = p * s * (w * x) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc w s x, Int.mul_comm w s,
              Int.mul_assoc s w x]
        have e6 : q * y * (r * t) = q * r * (t * y) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc y r t, Int.mul_comm y r,
              Int.mul_assoc r y t, Int.mul_comm y t]
        rw [e1, e2, e3, e4, e5, e6]
        omega
      exact hgeneral _ _ _ _ _ _ _ _
    rw [hdet_mul]
    refine ⟨u * v, ?_⟩
    obtain ⟨k1, hk1⟩ := hu
    obtain ⟨k2, hk2⟩ := hv
    have e1 : matDet (cartanMat delta phi a b) * u = 1 + (n : Int) * k1 := by omega
    have e2 : matDet (cartanMat delta phi c d) * v = 1 + (n : Int) * k2 := by omega
    have e3 : matDet (cartanMat delta phi a b) * matDet (cartanMat delta phi c d) * (u * v) =
        (matDet (cartanMat delta phi a b) * u) * (matDet (cartanMat delta phi c d) * v) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (matDet (cartanMat delta phi c d)) u v,
          Int.mul_comm (matDet (cartanMat delta phi c d)) u,
          Int.mul_assoc u (matDet (cartanMat delta phi c d)) v, ← Int.mul_assoc]
    rw [e3, e1, e2, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    refine ⟨k1 + k2 + (n : Int) * k1 * k2, ?_⟩
    rw [Int.mul_add, Int.mul_add]
    have e4 : (n : Int) * k1 * ((n : Int) * k2) = (n : Int) * ((n : Int) * k1 * k2) := by
      rw [Int.mul_assoc (n : Int) k1 ((n : Int) * k2), ← Int.mul_assoc k1 (n : Int) k2,
          Int.mul_comm k1 (n : Int), Int.mul_assoc (n : Int) k1 k2]
    rw [e4]
    omega

/-! ## Section 3: Exact Abelianity Criterion for Subgroups of `N_{delta, phi}(n)` -/

private theorem cartan_conj_comm_of_dvd {n : Nat} {delta phi : Int} {A : Mat2}
    (hA : ∃ a b, MatEqMod n A (cartanMat delta phi a b) ∧
      ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ delta * b)) :
    MatEqMod n (matMul A (conjMat delta)) (matMul (conjMat delta) A) := by
  obtain ⟨a, b, hEq, hcond⟩ := hA
  have hcomm := (cartan_comm_conj_iff n delta phi a b).mpr hcond
  exact matEqMod_trans (matEqMod_mul hEq (matEqMod_refl n _))
    (matEqMod_trans hcomm (matEqMod_mul (matEqMod_refl n _) (matEqMod_symm hEq)))

private theorem subgroup_abelian_iff (n : Nat) (delta phi : Int) (G : Mat2 → Prop)
    (hG : IsSubgroupOfNormalizer n delta phi G)
    (hOuter : ∃ C : Mat2, InCartan n delta phi C ∧ G (matMul C (conjMat delta))) :
    IsAbelianMod n G ↔
      ∀ a b : Int, G (cartanMat delta phi a b) →
        ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ delta * b) := by
  rcases hG with ⟨hEqCl, hSub, _, hMulCl, hInvCl⟩
  constructor
  · intro hAb a b hM
    obtain ⟨C, hC, hCc⟩ := hOuter
    obtain ⟨Cinv, _, _, hCinvL⟩ := inCartan_has_inv hC
    obtain ⟨c, d, hCEq, _⟩ := hC
    have hMC : MatEqMod n (matMul (cartanMat delta phi a b) C)
        (matMul C (cartanMat delta phi a b)) :=
      matEqMod_trans (matEqMod_mul (matEqMod_refl n _) hCEq)
        (matEqMod_trans (matEqMod_of_eq (cartanMat_comm delta phi a b c d))
          (matEqMod_mul (matEqMod_symm hCEq) (matEqMod_refl n _)))
    have hcomm := hAb (cartanMat delta phi a b) (matMul C (conjMat delta)) hM hCc
    have h1 : MatEqMod n
        (matMul C (matMul (cartanMat delta phi a b) (conjMat delta)))
        (matMul C (matMul (conjMat delta) (cartanMat delta phi a b))) := by
      have hl : MatEqMod n
          (matMul C (matMul (cartanMat delta phi a b) (conjMat delta)))
          (matMul (cartanMat delta phi a b) (matMul C (conjMat delta))) := by
        rw [← matMul_assoc, ← matMul_assoc]
        exact matEqMod_mul (matEqMod_symm hMC) (matEqMod_refl n _)
      have hr : matMul (matMul C (conjMat delta)) (cartanMat delta phi a b) =
          matMul C (matMul (conjMat delta) (cartanMat delta phi a b)) :=
        matMul_assoc C (conjMat delta) (cartanMat delta phi a b)
      exact matEqMod_trans hl (matEqMod_trans hcomm (matEqMod_of_eq hr))
    have h2 := matEqMod_mul (matEqMod_refl n Cinv) h1
    rw [← matMul_assoc Cinv C (matMul (cartanMat delta phi a b) (conjMat delta)),
        ← matMul_assoc Cinv C (matMul (conjMat delta) (cartanMat delta phi a b))] at h2
    have h3 : MatEqMod n
        (matMul (cartanMat delta phi a b) (conjMat delta))
        (matMul (conjMat delta) (cartanMat delta phi a b)) := by
      have hl : MatEqMod n
          (matMul (cartanMat delta phi a b) (conjMat delta))
          (matMul (matMul Cinv C) (matMul (cartanMat delta phi a b) (conjMat delta))) :=
        matEqMod_trans (matEqMod_of_eq (matMul_id_left _).symm)
          (matEqMod_mul (matEqMod_symm hCinvL) (matEqMod_refl n _))
      have hr : MatEqMod n
          (matMul (matMul Cinv C) (matMul (conjMat delta) (cartanMat delta phi a b)))
          (matMul (conjMat delta) (cartanMat delta phi a b)) :=
        matEqMod_trans (matEqMod_mul hCinvL (matEqMod_refl n _))
          (matEqMod_of_eq (matMul_id_left _))
      exact matEqMod_trans hl (matEqMod_trans h2 hr)
    exact (cartan_comm_conj_iff n delta phi a b).mp h3
  · intro hcond
    have hFix : ∀ X, InCartan n delta phi X → G X →
        MatEqMod n (matMul X (conjMat delta)) (matMul (conjMat delta) X) := by
      intro X ⟨a, b, hEq, _⟩ hGX
      exact cartan_conj_comm_of_dvd ⟨a, b, hEq, hcond a b (hEqCl _ _ hEq hGX)⟩
    intro A B hGA hGB
    rcases hSub A hGA with hAC | ⟨U, hUC, hAEq⟩
    · rcases hSub B hGB with hBC | ⟨V, hVC, hBEq⟩
      · exact inCartan_abelian n delta phi A B hAC hBC
      · have hAV := inCartan_abelian n delta phi A V hAC hVC
        have hAc := hFix A hAC hGA
        have h1 : MatEqMod n (matMul A B) (matMul (matMul A V) (conjMat delta)) := by
          rw [matMul_assoc]
          exact matEqMod_mul (matEqMod_refl n A) hBEq
        have h2 : MatEqMod n (matMul (matMul A V) (conjMat delta))
            (matMul V (matMul A (conjMat delta))) := by
          rw [← matMul_assoc]
          exact matEqMod_mul hAV (matEqMod_refl n _)
        have h3 : MatEqMod n (matMul V (matMul A (conjMat delta)))
            (matMul (matMul V (conjMat delta)) A) := by
          rw [matMul_assoc]
          exact matEqMod_mul (matEqMod_refl n V) hAc
        have h4 : MatEqMod n (matMul (matMul V (conjMat delta)) A) (matMul B A) :=
          matEqMod_mul (matEqMod_symm hBEq) (matEqMod_refl n A)
        exact matEqMod_trans h1 (matEqMod_trans h2 (matEqMod_trans h3 h4))
    · rcases hSub B hGB with hBC | ⟨V, hVC, hBEq⟩
      · have hUB := inCartan_abelian n delta phi U B hUC hBC
        have hBc := hFix B hBC hGB
        have h1 : MatEqMod n (matMul A B) (matMul U (matMul (conjMat delta) B)) := by
          rw [← matMul_assoc]
          exact matEqMod_mul hAEq (matEqMod_refl n B)
        have h2 : MatEqMod n (matMul U (matMul (conjMat delta) B))
            (matMul (matMul U B) (conjMat delta)) := by
          rw [matMul_assoc]
          exact matEqMod_mul (matEqMod_refl n U) (matEqMod_symm hBc)
        have h3 : MatEqMod n (matMul (matMul U B) (conjMat delta))
            (matMul B (matMul U (conjMat delta))) := by
          rw [← matMul_assoc]
          exact matEqMod_mul hUB (matEqMod_refl n _)
        have h4 : MatEqMod n (matMul B (matMul U (conjMat delta))) (matMul B A) :=
          matEqMod_mul (matEqMod_refl n B) (matEqMod_symm hAEq)
        exact matEqMod_trans h1 (matEqMod_trans h2 (matEqMod_trans h3 h4))
      · obtain ⟨Binv, hGBinv, hBBinv⟩ := hInvCl B hGB
        obtain ⟨Vinv, hVinvC, hVinvR, hVinvL⟩ := inCartan_has_inv hVC
        let c := conjMat delta
        have hLeftInv : MatEqMod n (matMul (matMul c Vinv) B) matId := by
          have s1 : MatEqMod n (matMul (matMul c Vinv) B)
              (matMul c (matMul (matMul Vinv V) c)) := by
            have e : matMul (matMul c Vinv) (matMul V c) =
                matMul c (matMul (matMul Vinv V) c) := by
              rw [matMul_assoc c Vinv (matMul V c), ← matMul_assoc Vinv V c]
            exact matEqMod_trans (matEqMod_mul (matEqMod_refl n _) hBEq) (matEqMod_of_eq e)
          have s2 : MatEqMod n (matMul c (matMul (matMul Vinv V) c)) (matMul c c) := by
            have e : matMul c (matMul matId c) = matMul c c := by rw [matMul_id_left]
            exact matEqMod_trans
              (matEqMod_mul (matEqMod_refl n c) (matEqMod_mul hVinvL (matEqMod_refl n c)))
              (matEqMod_of_eq e)
          exact matEqMod_trans s1 (matEqMod_trans s2 (matEqMod_of_eq (conjMat_sq delta)))
        have hBinvEq : MatEqMod n Binv (matMul c Vinv) := by
          have s1 : MatEqMod n Binv (matMul (matMul (matMul c Vinv) B) Binv) :=
            matEqMod_trans (matEqMod_of_eq (matMul_id_left Binv).symm)
              (matEqMod_mul (matEqMod_symm hLeftInv) (matEqMod_refl n Binv))
          have s2 : MatEqMod n (matMul (matMul (matMul c Vinv) B) Binv) (matMul c Vinv) := by
            rw [matMul_assoc]
            exact matEqMod_trans (matEqMod_mul (matEqMod_refl n _) hBBinv)
              (matEqMod_of_eq (matMul_id_right _))
          exact matEqMod_trans s1 s2
        have hABinv : MatEqMod n (matMul A Binv) (matMul U Vinv) := by
          have s1 : MatEqMod n (matMul A Binv) (matMul (matMul U c) (matMul c Vinv)) :=
            matEqMod_mul hAEq hBinvEq
          have e : matMul (matMul U c) (matMul c Vinv) = matMul U Vinv := by
            rw [matMul_assoc U c (matMul c Vinv), ← matMul_assoc c c Vinv,
                conjMat_sq delta, matMul_id_left]
          exact matEqMod_trans s1 (matEqMod_of_eq e)
        have hUVinvC : InCartan n delta phi (matMul U Vinv) := inCartan_mul hUC hVinvC
        have hGUVinv : G (matMul U Vinv) := hEqCl _ _ hABinv (hMulCl A Binv hGA hGBinv)
        have hUVinvFix := hFix (matMul U Vinv) hUVinvC hGUVinv
        have hStep1 : MatEqMod n
            (matMul (matMul (matMul U Vinv) c) (matMul V c))
            (matMul (matMul c (matMul U Vinv)) (matMul V c)) :=
          matEqMod_mul hUVinvFix (matEqMod_refl n (matMul V c))
        have hStep2 : MatEqMod n
            (matMul V (matMul (matMul (matMul U Vinv) c) (matMul V c)))
            (matMul V (matMul (matMul c (matMul U Vinv)) (matMul V c))) :=
          matEqMod_mul (matEqMod_refl n V) hStep1
        have hVUVinv : MatEqMod n (matMul V (matMul U Vinv)) U := by
          have s1 : MatEqMod n (matMul V (matMul U Vinv)) (matMul (matMul U Vinv) V) :=
            inCartan_abelian n delta phi V (matMul U Vinv) hVC hUVinvC
          have s2 : MatEqMod n (matMul (matMul U Vinv) V) U := by
            rw [matMul_assoc]
            exact matEqMod_trans (matEqMod_mul (matEqMod_refl n U) hVinvL)
              (matEqMod_of_eq (matMul_id_right U))
          exact matEqMod_trans s1 s2
        have hLHS : MatEqMod n (matMul A B)
            (matMul V (matMul (matMul (matMul U Vinv) c) (matMul V c))) := by
          have e1 : matMul V (matMul (matMul (matMul U Vinv) c) (matMul V c)) =
              matMul (matMul V (matMul U Vinv)) (matMul c (matMul V c)) := by
            rw [matMul_assoc (matMul U Vinv) c (matMul V c),
                ← matMul_assoc V (matMul U Vinv) (matMul c (matMul V c))]
          have e2 : matMul (matMul U c) (matMul V c) = matMul U (matMul c (matMul V c)) :=
            matMul_assoc U c (matMul V c)
          exact matEqMod_trans (matEqMod_mul hAEq hBEq)
            (matEqMod_trans (matEqMod_of_eq e2)
              (matEqMod_trans (matEqMod_mul (matEqMod_symm hVUVinv) (matEqMod_refl n _))
                (matEqMod_of_eq e1.symm)))
        have hRHS : MatEqMod n
            (matMul V (matMul (matMul c (matMul U Vinv)) (matMul V c)))
            (matMul B A) := by
          have e1 : matMul V (matMul (matMul c (matMul U Vinv)) (matMul V c)) =
              matMul (matMul V c) (matMul U (matMul (matMul Vinv V) c)) := by
            rw [matMul_assoc c (matMul U Vinv) (matMul V c),
                matMul_assoc U Vinv (matMul V c),
                ← matMul_assoc Vinv V c,
                ← matMul_assoc V c (matMul U (matMul (matMul Vinv V) c))]
          have s1 : MatEqMod n
              (matMul (matMul V c) (matMul U (matMul (matMul Vinv V) c)))
              (matMul (matMul V c) (matMul U c)) := by
            have e : matMul U (matMul matId c) = matMul U c := by rw [matMul_id_left]
            exact matEqMod_mul (matEqMod_refl n _)
              (matEqMod_trans
                (matEqMod_mul (matEqMod_refl n U) (matEqMod_mul hVinvL (matEqMod_refl n c)))
                (matEqMod_of_eq e))
          exact matEqMod_trans (matEqMod_of_eq e1)
            (matEqMod_trans s1 (matEqMod_mul (matEqMod_symm hBEq) (matEqMod_symm hAEq)))
        exact matEqMod_trans hLHS (matEqMod_trans hStep2 hRHS)

/-! ## Section 4: Bézout's Identity and Existence of Non-Central Cartan Units for `n >= 3` -/

private theorem bezout_nat (m n : Nat) :
    ∃ u v : Int, u * (m : Int) + v * (n : Int) = (Nat.gcd m n : Int) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, 0, ?_⟩
      simp only [Nat.gcd_zero_right, Int.one_mul, Int.zero_mul, Int.add_zero]
    · have hlt : m % n < n := Nat.mod_lt m (Nat.pos_of_ne_zero hn)
      obtain ⟨u', v', huv⟩ := ih (m % n) hlt n
      have hgcd : Nat.gcd m n = Nat.gcd n (m % n) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : ((m % n : Nat) : Int) = (m : Int) - ((m / n : Nat) : Int) * (n : Int) := by
        have hd := Nat.div_add_mod m n
        have hmul : ((n * (m / n) : Nat) : Int) = ((m / n : Nat) : Int) * (n : Int) := by
          rw [Nat.mul_comm, Int.natCast_mul]
        omega
      refine ⟨v', u' - v' * ((m / n : Nat) : Int), ?_⟩
      rw [hgcd, ← huv, hdiv]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      omega

private theorem isUnitMod_of_coprime {m : Nat} {x : Int} (h : Nat.Coprime m x.natAbs) :
    IsUnitMod m x := by
  obtain ⟨u, v, huv⟩ := bezout_nat m x.natAbs
  rw [h.gcd_eq_one] at huv
  cases x with
  | ofNat k =>
    refine ⟨v, ⟨-u, ?_⟩⟩
    have hnat : ((Int.ofNat k).natAbs : Int) = Int.ofNat k := rfl
    rw [hnat, Int.mul_comm u (m : Int), Int.mul_comm v (Int.ofNat k)] at huv
    rw [Int.mul_neg]
    omega
  | negSucc k =>
    refine ⟨-v, ⟨-u, ?_⟩⟩
    have hnat : ((Int.negSucc k).natAbs : Int) = -Int.negSucc k := by omega
    rw [hnat, Int.mul_comm u (m : Int), Int.mul_neg, Int.mul_comm v (Int.negSucc k)] at huv
    rw [Int.mul_neg, Int.mul_neg]
    omega

private theorem isUnitMod_mul_coprime {m1 m2 : Nat} {d : Int}
    (hcop : Nat.Coprime m1 m2) (h1 : IsUnitMod m1 d) (h2 : IsUnitMod m2 d) :
    IsUnitMod (m1 * m2) d := by
  obtain ⟨x, ⟨k1, hk1⟩⟩ := h1
  obtain ⟨y, ⟨k2, hk2⟩⟩ := h2
  obtain ⟨u, v, huv⟩ := bezout_nat m1 m2
  rw [hcop.gcd_eq_one] at huv
  refine ⟨y * (u * (m1 : Int)) + x * (v * (m2 : Int)), ?_⟩
  have heq : d * (y * (u * (m1 : Int)) + x * (v * (m2 : Int))) - 1 =
      (d * y - 1) * (u * (m1 : Int)) + (d * x - 1) * (v * (m2 : Int)) := by
    rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul,
        Int.mul_assoc, Int.mul_assoc]
    omega
  rw [heq, hk1, hk2]
  refine ⟨k2 * u + k1 * v, ?_⟩
  rw [Int.natCast_mul, Int.mul_add]
  have e1 : (m2 : Int) * k2 * (u * (m1 : Int)) = (m1 : Int) * (m2 : Int) * (k2 * u) := by
    rw [Int.mul_assoc (m2 : Int) k2 (u * (m1 : Int)), ← Int.mul_assoc k2 u (m1 : Int),
        Int.mul_comm (k2 * u) (m1 : Int), ← Int.mul_assoc (m2 : Int) (m1 : Int) (k2 * u),
        Int.mul_comm (m2 : Int) (m1 : Int)]
  have e2 : (m1 : Int) * k1 * (v * (m2 : Int)) = (m1 : Int) * (m2 : Int) * (k1 * v) := by
    rw [Int.mul_assoc (m1 : Int) k1 (v * (m2 : Int)), ← Int.mul_assoc k1 v (m2 : Int),
        Int.mul_comm (k1 * v) (m2 : Int), ← Int.mul_assoc (m1 : Int) (m2 : Int) (k1 * v)]
  rw [e1, e2]

private theorem split_pow_factor (p m : Nat) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ∃ k r : Nat, m = p ^ k * r ∧ ¬ p ∣ r := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hd : p ∣ m
    · obtain ⟨q, hq⟩ := hd
      have hqpos : 1 ≤ q := by
        cases q with
        | zero => omega
        | succ _ => omega
      have hqlt : q < m := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
        omega
      obtain ⟨k, r, hqr, hnd⟩ := ih q hqlt hqpos
      refine ⟨k + 1, r, ?_, hnd⟩
      rw [hq, hqr, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    · exact ⟨0, m, by simp only [Nat.pow_zero, Nat.one_mul], hd⟩

private theorem exists_unit_for_odd (delta phi : Int) (m : Nat) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    ∃ a : Int, IsUnitMod m (a * a + delta * a + phi) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨0, ⟨0, Int.one_dvd _⟩⟩
    · let p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hm1
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      have hp2 : 2 ≤ p := hp.two_le
      have hpodd : p % 2 = 1 := by
        obtain ⟨q, hq⟩ := hpdvd
        have h1 : (p * q) % 2 = 1 := hq ▸ hodd
        rw [Nat.mul_mod] at h1
        by_cases hp0 : p % 2 = 0
        · rw [hp0, Nat.zero_mul] at h1; omega
        · omega
      have hp3 : 3 ≤ p := by omega
      obtain ⟨k, r, hmr, hnd⟩ := split_pow_factor p m hp2 hm
      have hk1 : 1 ≤ k := by
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.one_mul] at hmr
          exact absurd (hmr ▸ hpdvd) hnd
        | succ _ => omega
      have hrpos : 1 ≤ r := by
        cases r with
        | zero =>
          rw [Nat.mul_zero] at hmr
          omega
        | succ _ => omega
      have hpk2 : 2 ≤ p ^ k := by
        have : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk1
        rw [Nat.pow_one] at this
        omega
      have hrlt : r < m := by
        have : 2 * r ≤ p ^ k * r := Nat.mul_le_mul_right r hpk2
        omega
      have hrodd : r % 2 = 1 := by
        have hmul : (p ^ k * r) % 2 = 1 := hmr ▸ hodd
        rw [Nat.mul_mod] at hmul
        by_cases hr0 : r % 2 = 0
        · rw [hr0, Nat.mul_zero] at hmul; omega
        · omega
      obtain ⟨ar, har⟩ := ih r hrlt hrpos hrodd
      let f : Int → Int := fun a => a * a + delta * a + phi
      have h3 : ∃ ap : Int, ¬ (p : Int) ∣ f ap := by
        by_cases h0 : (p : Int) ∣ f 0
        · by_cases h1 : (p : Int) ∣ f 1
          · refine ⟨2, fun h2 => ?_⟩
            obtain ⟨c0, hc0⟩ := h0
            obtain ⟨c1, hc1⟩ := h1
            obtain ⟨c2, hc2⟩ := h2
            have hid : f 0 - 2 * f 1 + f 2 = 2 := by
              dsimp only [f]
              omega
            have hdiv2 : (p : Int) ∣ 2 := by
              refine ⟨c0 - 2 * c1 + c2, ?_⟩
              rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (p : Int) 2,
                  Int.mul_assoc, ← hc0, ← hc1, ← hc2]
              exact hid.symm
            have hle : (p : Int) ≤ 2 := Int.le_of_dvd (by decide) hdiv2
            omega
          · exact ⟨1, h1⟩
        · exact ⟨0, h0⟩
      obtain ⟨ap, hap⟩ := h3
      have hcop_ap : Nat.Coprime (p ^ k) (f ap).natAbs := by
        have hnotdvd : ¬ p ∣ (f ap).natAbs := by
          intro h
          apply hap
          obtain ⟨q, hq⟩ := h
          cases hfa : f ap with
          | ofNat s =>
            rw [hfa] at hq
            refine ⟨(q : Int), ?_⟩
            change (s : Int) = (p : Int) * (q : Int)
            rw [← Int.natCast_mul]
            exact congrArg Int.ofNat hq
          | negSucc s =>
            rw [hfa] at hq
            refine ⟨-(q : Int), ?_⟩
            rw [Int.mul_neg, ← Int.natCast_mul, ← hq]
            omega
        exact (hp.coprime_iff_not_dvd.mpr hnotdvd).pow_left k
      have hap_unit : IsUnitMod (p ^ k) (f ap) := isUnitMod_of_coprime hcop_ap
      have hcop_pr : Nat.Coprime (p ^ k) r := (hp.coprime_iff_not_dvd.mpr hnd).pow_left k
      obtain ⟨u, v, huv⟩ := bezout_nat (p ^ k) r
      rw [hcop_pr.gcd_eq_one] at huv
      let a := ar * (u * ((p ^ k : Nat) : Int)) + ap * (v * (r : Int))
      have hcong_p : ((p ^ k : Nat) : Int) ∣ (a - ap) := by
        refine ⟨(ar - ap) * u, ?_⟩
        have heq : a - ap = (ar - ap) * (u * ((p ^ k : Nat) : Int)) := by
          dsimp only [a]
          rw [Int.sub_mul]
          have : ap * (v * (r : Int)) - ap = -(ap * (u * ((p ^ k : Nat) : Int))) := by
            have h1 : ap * (u * ((p ^ k : Nat) : Int) + v * (r : Int)) = ap * 1 := by rw [huv]; rfl
            rw [Int.mul_add, Int.mul_one] at h1
            omega
          omega
        rw [heq, ← Int.mul_assoc, Int.mul_comm (ar - ap) u, Int.mul_comm ((p ^ k : Nat) : Int),
            Int.mul_assoc]
      have hcong_r : (r : Int) ∣ (a - ar) := by
        refine ⟨(ap - ar) * v, ?_⟩
        have heq : a - ar = (ap - ar) * (v * (r : Int)) := by
          dsimp only [a]
          rw [Int.sub_mul]
          have : ar * (u * ((p ^ k : Nat) : Int)) - ar = -(ar * (v * (r : Int))) := by
            have h1 : ar * (u * ((p ^ k : Nat) : Int) + v * (r : Int)) = ar * 1 := by rw [huv]; rfl
            rw [Int.mul_add, Int.mul_one] at h1
            omega
          omega
        rw [heq, ← Int.mul_assoc, Int.mul_comm (ap - ar) v, Int.mul_comm (r : Int),
            Int.mul_assoc]
      have hf_congr : ∀ (q : Nat) (x y : Int), (q : Int) ∣ (x - y) → (q : Int) ∣ (f x - f y) := by
        intro q x y hxy
        dsimp only [f]
        have hsq := int_dvd_sub_mul hxy hxy
        have hlin := int_dvd_sub_mul (int_dvd_sub_self (q : Int) delta) hxy
        have hsum := int_dvd_sub_add hsq hlin
        have hsum2 := int_dvd_sub_add hsum (int_dvd_sub_self (q : Int) phi)
        exact hsum2
      have hu_p : IsUnitMod (p ^ k) (f a) :=
        isUnitMod_congr (int_dvd_sub_symm (hf_congr (p ^ k) a ap hcong_p)) hap_unit
      have hu_r : IsUnitMod r (f a) :=
        isUnitMod_congr (int_dvd_sub_symm (hf_congr r a ar hcong_r)) har
      rw [hmr]
      exact ⟨a, isUnitMod_mul_coprime hcop_pr hu_p hu_r⟩

private theorem isUnitMod_two_pow_of_odd (e : Nat) {d : Int} (hodd : d % 2 = 1) :
    IsUnitMod (2 ^ e) d := by
  have hnot2 : ¬ 2 ∣ d.natAbs := by
    intro h
    obtain ⟨q, hq⟩ := h
    cases hd : d with
    | ofNat s =>
      rw [hd] at hq hodd
      omega
    | negSucc s =>
      rw [hd] at hq hodd
      omega
  have hcop : Nat.Coprime (2 ^ e) d.natAbs :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left e
  exact isUnitMod_of_coprime hcop

/-! ## Section 5: Full Normalizer Abelianity Classification and Concrete `n = 2` Examples -/

private theorem normalizer_abelian_iff (n : Nat) (delta phi : Int)
    (hn : 1 ≤ n) (hdelta : delta = 0 ∨ delta = 1) :
    IsAbelianMod n (InNormalizer n delta phi) ↔
      (n = 1 ∨ (n = 2 ∧ (delta = 0 ∨ (2 : Int) ∣ phi))) := by
  constructor
  · intro hAb
    have hConj : InNormalizer n delta phi (conjMat delta) := by
      refine Or.inr ⟨matId, ⟨1, 0, ?_, ⟨1, ?_⟩⟩, matEqMod_of_eq (matMul_id_left _).symm⟩
      · simp only [cartanMat, matId, Int.mul_zero, Int.add_zero]
        exact matEqMod_refl n matId
      · simp only [matDet, cartanMat, Int.mul_zero, Int.add_zero, Int.mul_one, Int.sub_zero]
        exact Int.dvd_zero _
    have hCrit : ∀ a b : Int,
        IsUnitMod n (matDet (cartanMat delta phi a b)) →
        ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ delta * b) := by
      intro a b hu
      have hM : InNormalizer n delta phi (cartanMat delta phi a b) :=
        Or.inl ⟨a, b, matEqMod_refl n _, hu⟩
      exact (cartan_comm_conj_iff n delta phi a b).mp (hAb _ _ hM hConj)
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · by_cases hn2 : n = 2
      · refine Or.inr ⟨hn2, ?_⟩
        rcases hdelta with rfl | rfl
        · exact Or.inl rfl
        · right
          by_cases h2phi : (2 : Int) ∣ phi
          · exact h2phi
          · exfalso
            have hodd : phi % 2 = 1 := by omega
            have hu : IsUnitMod 2 (matDet (cartanMat 1 phi 0 1)) := by
              rw [cartanMat_det]
              have hval : (0 : Int) * 0 + 1 * 0 * 1 + phi * 1 * 1 = phi := by omega
              rw [hval]
              have := isUnitMod_two_pow_of_odd 1 hodd
              simpa only [Nat.pow_one] using this
            have ⟨_, hdvd⟩ := hCrit 0 1 (hn2 ▸ hu)
            rw [hn2] at hdvd
            have h1 : (1 : Int) * 1 = 1 := rfl
            rw [h1] at hdvd
            have hle : (2 : Int) ≤ 1 := Int.le_of_dvd (by decide) hdvd
            omega
      · exfalso
        have hn3 : 3 ≤ n := by omega
        obtain ⟨e, m, hnm, hnd2⟩ := split_pow_factor 2 n (by decide) hn
        have hmpos : 1 ≤ m := by
          cases m with
          | zero => rw [Nat.mul_zero] at hnm; omega
          | succ _ => omega
        have hmodd : m % 2 = 1 := by
          by_cases h : m % 2 = 0
          · exact absurd (Nat.dvd_of_mod_eq_zero h) hnd2
          · omega
        by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.mul_one] at hnm
          have he2 : 2 ≤ e := by
            cases e with
            | zero => simp only [Nat.pow_zero] at hnm; omega
            | succ e' =>
              cases e' with
              | zero =>
                have h21 : 2 ^ (0 + 1) = 2 := rfl
                omega
              | succ _ => omega
          have h4le : 4 ≤ n := by
            have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
            omega
          rcases hdelta with rfl | rfl
          · by_cases h2phi : (2 : Int) ∣ phi
            · have hodd : (matDet (cartanMat 0 phi 1 1)) % 2 = 1 := by
                rw [cartanMat_det]
                obtain ⟨q, hq⟩ := h2phi
                omega
              have hu : IsUnitMod n (matDet (cartanMat 0 phi 1 1)) :=
                hnm ▸ isUnitMod_two_pow_of_odd e hodd
              have ⟨h2b, _⟩ := hCrit 1 1 hu
              have hle : (n : Int) ≤ 2 := Int.le_of_dvd (by decide) h2b
              omega
            · have hodd : (matDet (cartanMat 0 phi 0 1)) % 2 = 1 := by
                rw [cartanMat_det]
                omega
              have hu : IsUnitMod n (matDet (cartanMat 0 phi 0 1)) :=
                hnm ▸ isUnitMod_two_pow_of_odd e hodd
              have ⟨h2b, _⟩ := hCrit 0 1 hu
              have hle : (n : Int) ≤ 2 := Int.le_of_dvd (by decide) h2b
              omega
          · have hodd : (matDet (cartanMat 1 phi 1 2)) % 2 = 1 := by
              rw [cartanMat_det]
              omega
            have hu : IsUnitMod n (matDet (cartanMat 1 phi 1 2)) :=
              hnm ▸ isUnitMod_two_pow_of_odd e hodd
            have ⟨_, hdb⟩ := hCrit 1 2 hu
            have hle : (n : Int) ≤ 2 := Int.le_of_dvd (by decide) hdb
            omega
        · have hm3 : 3 ≤ m := by omega
          obtain ⟨am, ham⟩ := exists_unit_for_odd delta phi m hmpos hmodd
          have hcop : Nat.Coprime (2 ^ e) m := (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).pow_left e
          obtain ⟨u, v, huv⟩ := bezout_nat (2 ^ e) m
          rw [hcop.gcd_eq_one] at huv
          let a : Int := am * (u * ((2 ^ e : Nat) : Int)) + v * (m : Int)
          let b : Int := u * ((2 ^ e : Nat) : Int)
          have ha2 : ((2 ^ e : Nat) : Int) ∣ (a - 1) := by
            refine ⟨(am - 1) * u, ?_⟩
            have heq : a - 1 = (am - 1) * (u * ((2 ^ e : Nat) : Int)) := by
              dsimp only [a]
              rw [Int.sub_mul, Int.one_mul]
              omega
            rw [heq, ← Int.mul_assoc, Int.mul_comm (am - 1) u,
                Int.mul_comm ((2 ^ e : Nat) : Int), Int.mul_assoc]
          have hb2 : ((2 ^ e : Nat) : Int) ∣ (b - 0) := by
            refine ⟨u, ?_⟩
            dsimp only [b]
            rw [Int.sub_zero, Int.mul_comm]
          have ham_cong : (m : Int) ∣ (a - am) := by
            refine ⟨(1 - am) * v, ?_⟩
            have heq : a - am = (1 - am) * (v * (m : Int)) := by
              dsimp only [a]
              rw [Int.sub_mul, Int.one_mul]
              have h1 : am * (u * ((2 ^ e : Nat) : Int) + v * (m : Int)) = am * 1 := by rw [huv]; rfl
              rw [Int.mul_add, Int.mul_one] at h1
              omega
            rw [heq, ← Int.mul_assoc, Int.mul_comm (1 - am) v, Int.mul_comm (m : Int),
                Int.mul_assoc]
          have hbm_cong : (m : Int) ∣ (b - 1) := by
            refine ⟨-v, ?_⟩
            dsimp only [b]
            rw [Int.mul_neg, Int.mul_comm (m : Int) v]
            omega
          have hdet_cong : ∀ (q : Nat) (x1 y1 x2 y2 : Int),
              (q : Int) ∣ (x1 - x2) → (q : Int) ∣ (y1 - y2) →
              (q : Int) ∣ (matDet (cartanMat delta phi x1 y1) -
                matDet (cartanMat delta phi x2 y2)) := by
            intro q x1 y1 x2 y2 hx hy
            rw [cartanMat_det, cartanMat_det]
            have s1 := int_dvd_sub_mul hx hx
            have s2 := int_dvd_sub_mul (int_dvd_sub_mul (int_dvd_sub_self (q : Int) delta) hx) hy
            have s3 := int_dvd_sub_mul (int_dvd_sub_mul (int_dvd_sub_self (q : Int) phi) hy) hy
            exact int_dvd_sub_add (int_dvd_sub_add s1 s2) s3
          have hu2 : IsUnitMod (2 ^ e) (matDet (cartanMat delta phi a b)) := by
            have h1 : IsUnitMod (2 ^ e) (matDet (cartanMat delta phi 1 0)) := by
              rw [cartanMat_det]
              exact ⟨1, by simp only [Int.mul_zero, Int.add_zero, Int.mul_one, Int.sub_self, Int.dvd_zero]⟩
            exact isUnitMod_congr (int_dvd_sub_symm (hdet_cong (2 ^ e) a b 1 0 ha2 hb2)) h1
          have hum : IsUnitMod m (matDet (cartanMat delta phi a b)) := by
            have h1 : IsUnitMod m (matDet (cartanMat delta phi am 1)) := by
              rw [cartanMat_det]
              have heq : am * am + delta * am * 1 + phi * 1 * 1 = am * am + delta * am + phi := by
                rw [Int.mul_one, Int.mul_one, Int.mul_one]
              rw [heq]
              exact ham
            exact isUnitMod_congr (int_dvd_sub_symm (hdet_cong m a b am 1 ham_cong hbm_cong)) h1
          have hu : IsUnitMod n (matDet (cartanMat delta phi a b)) :=
            hnm ▸ isUnitMod_mul_coprime hcop hu2 hum
          have ⟨h2b, _⟩ := hCrit a b hu
          have hm_dvd_2b : (m : Int) ∣ 2 * b := by
            have hm_dvd_n : (m : Int) ∣ (n : Int) := ⟨((2 ^ e : Nat) : Int), by
              rw [hnm, Int.natCast_mul, Int.mul_comm]⟩
            exact Int.dvd_trans hm_dvd_n h2b
          have hm_dvd_2 : (m : Int) ∣ 2 := by
            obtain ⟨k1, hk1⟩ := hm_dvd_2b
            obtain ⟨k2, hk2⟩ := hbm_cong
            refine ⟨k1 - 2 * k2, ?_⟩
            rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (m : Int) 2, Int.mul_assoc,
                ← hk1, ← hk2]
            omega
          have hle : (m : Int) ≤ 2 := Int.le_of_dvd (by decide) hm_dvd_2
          omega
  · intro hcase
    rcases hcase with rfl | ⟨rfl, hsub⟩
    · intro A B _ _
      exact ⟨Int.one_dvd _, Int.one_dvd _, Int.one_dvd _, Int.one_dvd _⟩
    · rcases hsub with rfl | h2phi
      · have hconj_id : MatEqMod 2 (conjMat 0) matId := by
          simp only [MatEqMod, conjMat, matId]
          exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨-1, rfl⟩⟩
        have hNormToCartan : ∀ A, InNormalizer 2 0 phi A → InCartan 2 0 phi A := by
          intro A hA
          rcases hA with hAC | ⟨C, ⟨a, b, hCEq, hu⟩, hAEq⟩
          · exact hAC
          · refine ⟨a, b, ?_, hu⟩
            exact matEqMod_trans hAEq
              (matEqMod_trans (matEqMod_mul hCEq hconj_id)
                (matEqMod_of_eq (matMul_id_right _)))
        intro A B hA hB
        exact inCartan_abelian 2 0 phi A B (hNormToCartan A hA) (hNormToCartan B hB)
      · rcases hdelta with rfl | rfl
        · have hconj_id : MatEqMod 2 (conjMat 0) matId := by
            simp only [MatEqMod, conjMat, matId]
            exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨-1, rfl⟩⟩
          have hNormToCartan : ∀ A, InNormalizer 2 0 phi A → InCartan 2 0 phi A := by
            intro A hA
            rcases hA with hAC | ⟨C, ⟨a, b, hCEq, hu⟩, hAEq⟩
            · exact hAC
            · refine ⟨a, b, ?_, hu⟩
              exact matEqMod_trans hAEq
                (matEqMod_trans (matEqMod_mul hCEq hconj_id)
                  (matEqMod_of_eq (matMul_id_right _)))
          intro A B hA hB
          exact inCartan_abelian 2 0 phi A B (hNormToCartan A hA) (hNormToCartan B hB)
        · have hCartanId : ∀ C, InCartan 2 1 phi C → MatEqMod 2 C matId := by
            intro C ⟨a, b, hCEq, ⟨u, hu⟩⟩
            rw [cartanMat_det] at hu
            obtain ⟨q, hq⟩ := h2phi
            obtain ⟨k, hk⟩ := hu
            have ha_odd : a % 2 = 1 := by
              by_cases ha : a % 2 = 0
              · have h1 : (a * a + 1 * a * b + phi * b * b) % 2 = 0 := by
                  rw [hq]
                  have he : (a * a + 1 * a * b + 2 * q * b * b) =
                      2 * ((a / 2) * a + (a / 2) * b + q * b * b) := by
                    have hdiv : a = 2 * (a / 2) := by omega
                    rw [Int.one_mul, Int.mul_add, Int.mul_add, ← Int.mul_assoc 2 (a / 2) a,
                        ← Int.mul_assoc 2 (a / 2) b, ← hdiv,
                        ← Int.mul_assoc 2 (q * b) b, ← Int.mul_assoc 2 q b]
                  omega
                have h2 : ((a * a + 1 * a * b + phi * b * b) * u) % 2 = 0 := by
                  have hd : (2 : Int) ∣ (a * a + 1 * a * b + phi * b * b) := Int.dvd_of_emod_eq_zero h1
                  obtain ⟨t, ht⟩ := hd
                  rw [ht, Int.mul_assoc]
                  omega
                omega
              · omega
            have hb_even : b % 2 = 0 := by
              by_cases hb : b % 2 = 0
              · exact hb
              · have h1 : (a * a + 1 * a * b + phi * b * b) % 2 = 0 := by
                  rw [hq]
                  have ha1 : a = 2 * (a / 2) + 1 := by omega
                  have hb1 : b = 2 * (b / 2) + 1 := by omega
                  have hsum : a * a + 1 * a * b = a * (a + b) := by
                    rw [Int.one_mul, Int.mul_add]
                  let s := a / 2 + b / 2 + 1
                  have hab : a + b = 2 * s := by dsimp only [s]; omega
                  rw [hsum, hab]
                  have he : a * (2 * s) + 2 * q * b * b =
                      2 * (a * s + q * b * b) := by
                    rw [Int.mul_add (2 : Int) (a * s) (q * b * b), ← Int.mul_assoc a 2 s,
                        Int.mul_comm a 2, Int.mul_assoc 2 a s, Int.mul_assoc 2 q b,
                        Int.mul_assoc 2 (q * b) b]
                  omega
                have h2 : ((a * a + 1 * a * b + phi * b * b) * u) % 2 = 0 := by
                  have hd : (2 : Int) ∣ (a * a + 1 * a * b + phi * b * b) := Int.dvd_of_emod_eq_zero h1
                  obtain ⟨t, ht⟩ := hd
                  rw [ht, Int.mul_assoc]
                  omega
                omega
            have hMId : MatEqMod 2 (cartanMat 1 phi a b) matId := by
              simp only [MatEqMod, cartanMat, matId]
              refine ⟨⟨a / 2, by omega⟩, ⟨-(q * b), ?_⟩, ⟨b / 2, by omega⟩, ⟨a / 2 + b / 2, by omega⟩⟩
              rw [hq, Int.sub_zero, Int.neg_mul, Int.mul_neg, Int.mul_assoc]; rfl
            exact matEqMod_trans hCEq hMId
          have hDich : ∀ A, InNormalizer 2 1 phi A →
              MatEqMod 2 A matId ∨ MatEqMod 2 A (conjMat 1) := by
            intro A hA
            rcases hA with hAC | ⟨C, hCC, hAEq⟩
            · exact Or.inl (hCartanId A hAC)
            · exact Or.inr (matEqMod_trans hAEq
                (matEqMod_trans (matEqMod_mul (hCartanId C hCC) (matEqMod_refl 2 _))
                  (matEqMod_of_eq (matMul_id_left _))))
          intro A B hA hB
          rcases hDich A hA with hA1 | hAc <;> rcases hDich B hB with hB1 | hBc
          · exact matEqMod_trans (matEqMod_mul hA1 hB1)
              (matEqMod_mul (matEqMod_symm hB1) (matEqMod_symm hA1))
          · exact matEqMod_trans (matEqMod_mul hA1 hBc)
              (matEqMod_trans (matEqMod_of_eq (by rw [matMul_id_left, matMul_id_right]))
                (matEqMod_mul (matEqMod_symm hBc) (matEqMod_symm hA1)))
          · exact matEqMod_trans (matEqMod_mul hAc hB1)
              (matEqMod_trans (matEqMod_of_eq (by rw [matMul_id_right, matMul_id_left]))
                (matEqMod_mul (matEqMod_symm hB1) (matEqMod_symm hAc)))
          · exact matEqMod_trans (matEqMod_mul hAc hBc)
              (matEqMod_mul (matEqMod_symm hBc) (matEqMod_symm hAc))

end OMA.P_mo_322010

theorem OMA.solution : type_of% @OMA.S_mo_322010.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n delta phi
    exact ⟨OMA.P_mo_322010.inCartan_abelian n delta phi,
      OMA.P_mo_322010.matEqMod_of_eq (OMA.P_mo_322010.conjMat_sq delta),
      fun a b => OMA.P_mo_322010.matEqMod_of_eq (OMA.P_mo_322010.conjMat_cartan_conj delta phi a b),
      OMA.P_mo_322010.cartan_comm_conj_iff n delta phi⟩
  · exact OMA.P_mo_322010.subgroup_abelian_iff
  · exact OMA.P_mo_322010.normalizer_abelian_iff
  · refine ⟨?_, ?_, ?_⟩
    · exact (OMA.P_mo_322010.normalizer_abelian_iff 2 0 1 (by decide) (Or.inl rfl)).mpr
        (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact (OMA.P_mo_322010.normalizer_abelian_iff 2 1 2 (by decide) (Or.inr rfl)).mpr
        (Or.inr ⟨rfl, Or.inr ⟨1, rfl⟩⟩)
    · intro h
      have hcond := (OMA.P_mo_322010.normalizer_abelian_iff 2 1 1 (by decide) (Or.inr rfl)).mp h
      rcases hcond with h1 | ⟨_, h0 | ⟨k, hk⟩⟩
      · omega
      · omega
      · omega
