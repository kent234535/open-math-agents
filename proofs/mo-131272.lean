import OMAStatements.S_mo_131272

/-!
# Proof of mo-131272: Conjugacy classes of centralizers of semisimple elements in a finite group of Lie type

Purely constructive proof (axioms `[propext, Quot.sound]`, zero custom structures) of
the main theorem for mo-131272.
-/

namespace OMA.P_mo_131272

open OMA.S_mo_131272

section Part1_WeylLaws

private lemma part1_weyl (n : ℕ) (f g h w wInv : Fin n → Fin n) :
    permComp (permId n) f = f ∧
    permComp f (permId n) = f ∧
    permComp (permComp f g) h = permComp f (permComp g h) ∧
    (permComp w wInv = permId n → permComp wInv w = permId n →
      permConj w wInv (permComp f g) = permComp (permConj w wInv f) (permConj w wInv g) ∧
      permConj w wInv (permId n) = permId n) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro hww hww'
  refine ⟨?_, ?_⟩
  · funext x
    have hinv : wInv (w (g (wInv x))) = g (wInv x) := congrFun hww' (g (wInv x))
    simp only [permConj, permComp, hinv]
  · funext x
    exact congrFun hww x

end Part1_WeylLaws

section Part2_EllipticNonContainment

variable {K : Type*} [CommRing K]

private lemma neg_mul_r (a b : K) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← add_mul, neg_add_cancel, zero_mul]
  calc (-a) * b = (-a) * b + 0 := (add_zero _).symm
    _ = (-a) * b + (a * b + -(a * b)) := by rw [add_neg_cancel]
    _ = ((-a) * b + a * b) + -(a * b) := (add_assoc _ _ _).symm
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := zero_add _

private lemma mul_neg_r (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul_r, mul_comm]

private lemma sub_eq_zero_iff_eq_r (a b : K) (h : a - b = 0) : a = b := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (-b + b) := by rw [neg_add_cancel]
    _ = (a + -b) + b := (add_assoc a (-b) b).symm
    _ = (a - b) + b := by rw [sub_eq_add_neg]
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

omit [CommRing K] in
private lemma mat2_ext {M N : Fin 2 → Fin 2 → K}
    (h00 : M ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = N ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩)
    (h01 : M ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ = N ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩)
    (h10 : M ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = N ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩)
    (h11 : M ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ = N ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩) :
    M = N := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11

private lemma mat2Mul_assoc (M N P : Fin 2 → Fin 2 → K) :
    mat2Mul (mat2Mul M N) P = mat2Mul M (mat2Mul N P) := by
  funext i j
  simp only [mat2Mul, add_mul, mul_add, mul_assoc]
  rw [add_assoc, ← add_assoc (M i ⟨1, _⟩ * (N ⟨1, _⟩ ⟨0, _⟩ * P ⟨0, _⟩ j)),
    add_comm (M i ⟨1, _⟩ * (N ⟨1, _⟩ ⟨0, _⟩ * P ⟨0, _⟩ j))
      (M i ⟨0, _⟩ * (N ⟨0, _⟩ ⟨1, _⟩ * P ⟨1, _⟩ j)),
    add_assoc (M i ⟨0, _⟩ * (N ⟨0, _⟩ ⟨1, _⟩ * P ⟨1, _⟩ j)), ← add_assoc]

private lemma mat2Mul_one_right (M : Fin 2 → Fin 2 → K) : mat2Mul M mat2One = M := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [mat2Mul, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero,
      add_zero, zero_add]

private lemma elliptic_comm (d a b a' b' : K) :
    mat2Mul (ellipticTorusElem d a b) (ellipticS d) =
      mat2Mul (ellipticS d) (ellipticTorusElem d a b) ∧
    mat2Mul (ellipticTorusElem d a b) (ellipticTorusElem d a' b') =
      mat2Mul (ellipticTorusElem d a' b') (ellipticTorusElem d a b) := by
  refine ⟨?_, ?_⟩
  · refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [mat2Mul, ellipticTorusElem, ellipticS, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_zero, mul_one, zero_add, mul_comm]
    · simp only [mat2Mul, ellipticTorusElem, ellipticS, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_zero, add_zero, zero_add, mul_comm]
    · simp only [mat2Mul, ellipticTorusElem, ellipticS, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero]
    · simp only [mat2Mul, ellipticTorusElem, ellipticS, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_zero, zero_mul, one_mul, add_zero]
  · refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [mat2Mul, ellipticTorusElem, mat2, ↓reduceIte, Nat.one_ne_zero]
      rw [mul_comm a a', mul_comm (b * d) b', mul_comm b d, ← mul_assoc]
    · simp only [mat2Mul, ellipticTorusElem, mat2, ↓reduceIte, Nat.one_ne_zero]
      rw [mul_comm a (b' * d), mul_comm (b * d) a', add_comm]
    · simp only [mat2Mul, ellipticTorusElem, mat2, ↓reduceIte, Nat.one_ne_zero]
      rw [mul_comm b a', mul_comm a b', add_comm]
    · simp only [mat2Mul, ellipticTorusElem, mat2, ↓reduceIte, Nat.one_ne_zero]
      rw [mul_comm a a', mul_comm b (b' * d), mul_comm b d, ← mul_assoc]

private lemma elliptic_not_upper_tri
    (hdom : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    (h10 : (1 : K) ≠ 0)
    (d : K) (hnonsq : ∀ t : K, t * t ≠ d)
    (g gInv : Fin 2 → Fin 2 → K)
    (hgg : mat2Mul g gInv = mat2One)
    (hg'g : mat2Mul gInv g = mat2One) :
    ¬ isUpperTri2 (mat2Mul (mat2Mul g (ellipticS d)) gInv) := by
  intro hupper
  let B := mat2Mul (mat2Mul g (ellipticS d)) gInv
  have hBg : mat2Mul B g = mat2Mul g (ellipticS d) := by
    dsimp only [B]
    rw [mat2Mul_assoc, hg'g, mat2Mul_one_right]
  let c := g ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩
  let e := g ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  let nu := B ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  have hB10 : B ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = 0 := hupper
  have h10_eq : nu * c = e := by
    have h := congrFun (congrFun hBg ⟨1, Nat.one_lt_two⟩) ⟨0, Nat.zero_lt_two⟩
    simp only [mat2Mul, ellipticS, mat2, ↓reduceIte, Nat.one_ne_zero, hB10,
      zero_mul, mul_zero, mul_one, zero_add] at h
    exact h
  have h11_eq : nu * e = c * d := by
    have h := congrFun (congrFun hBg ⟨1, Nat.one_lt_two⟩) ⟨1, Nat.one_lt_two⟩
    simp only [mat2Mul, ellipticS, mat2, ↓reduceIte, Nat.one_ne_zero, hB10,
      zero_mul, mul_zero, zero_add, add_zero] at h
    exact h
  have hquad : c * (nu * nu - d) = 0 := by
    have hsq : c * (nu * nu) = c * d := by
      calc c * (nu * nu) = nu * (nu * c) := by
            rw [mul_comm c, mul_assoc]
        _ = nu * e := by rw [h10_eq]
        _ = c * d := h11_eq
    rw [sub_eq_add_neg, mul_add, mul_neg_r, hsq, add_neg_cancel]
  cases hdom c (nu * nu - d) hquad with
  | inr hsub =>
    exact hnonsq nu (sub_eq_zero_iff_eq_r (nu * nu) d hsub)
  | inl hc =>
    have he : e = 0 := by
      rw [← h10_eq, hc, mul_zero]
    have h1 : (1 : K) = 0 := by
      have h := congrFun (congrFun hgg ⟨1, Nat.one_lt_two⟩) ⟨1, Nat.one_lt_two⟩
      simp only [mat2Mul, mat2One, mat2, ↓reduceIte, Nat.one_ne_zero] at h
      change c * gInv ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ +
          e * gInv ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ = 1 at h
      rw [hc, he, zero_mul, zero_mul, add_zero] at h
      exact h.symm
    exact h10 h1

end Part2_EllipticNonContainment

section Part3_RationalDistinction

private lemma fin4_ext {f g : Fin 4 → Fin 4}
    (h0 : f ⟨0, by decide⟩ = g ⟨0, by decide⟩)
    (h1 : f ⟨1, by decide⟩ = g ⟨1, by decide⟩)
    (h2 : f ⟨2, by decide⟩ = g ⟨2, by decide⟩)
    (h3 : f ⟨3, by decide⟩ = g ⟨3, by decide⟩) :
    f = g := by
  funext x
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private lemma s4_swapBlocks_sq : permComp s4_swapBlocks s4_swapBlocks = permId 4 := by
  refine fin4_ext rfl rfl rfl rfl

private lemma s4_conj_swap_id : permConj s4_swapBlocks s4_swapBlocks (permId 4) = permId 4 := by
  refine fin4_ext rfl rfl rfl rfl

private lemma s4_conj_swap_s1 : permConj s4_swapBlocks s4_swapBlocks s4_s1 = s4_s3 := by
  refine fin4_ext rfl rfl rfl rfl

private lemma s4_conj_swap_s3 : permConj s4_swapBlocks s4_swapBlocks s4_s3 = s4_s1 := by
  refine fin4_ext rfl rfl rfl rfl

private lemma s4_conj_swap_s1s3 : permConj s4_swapBlocks s4_swapBlocks s4_s1s3 = s4_s1s3 := by
  refine fin4_ext rfl rfl rfl rfl

private lemma s4_s1_ne_s3 : s4_s1 ≠ s4_s3 := by
  intro h
  have h0 := congrFun h ⟨0, by decide⟩
  simp only [s4_s1, s4_s3, permSwap] at h0
  exact absurd h0 (by decide)

private lemma part3_rational :
    normalizes inW_s1s3 (permId 4) (permId 4) ∧
    normalizes inW_s1s3 s4_swapBlocks s4_swapBlocks ∧
    ¬ inW_s1s3 s4_swapBlocks ∧
    (∀ x, inW_s1s3 x → fixedByConj inW_s1s3 (permId 4) (permId 4) x) ∧
    (∀ x, fixedByConj inW_s1s3 s4_swapBlocks s4_swapBlocks x ↔
      x = permId 4 ∨ x = s4_s1s3) ∧
    ¬ fixedByConj inW_s1s3 s4_swapBlocks s4_swapBlocks s4_s1 ∧
    ¬ fixedByConj inW_s1s3 s4_swapBlocks s4_swapBlocks s4_s3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, fun x hx => hx⟩
  · refine ⟨s4_swapBlocks_sq, s4_swapBlocks_sq, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [s4_conj_swap_id]; exact Or.inl rfl
    · rw [s4_conj_swap_s1]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [s4_conj_swap_s3]; exact Or.inr (Or.inl rfl)
    · rw [s4_conj_swap_s1s3]; exact Or.inr (Or.inr (Or.inr rfl))
  · intro h
    rcases h with h | h | h | h
    · have h0 := congrFun h ⟨0, by decide⟩
      simp only [s4_swapBlocks, permComp, permSwap, permId] at h0
      exact absurd h0 (by decide)
    · have h0 := congrFun h ⟨0, by decide⟩
      simp only [s4_swapBlocks, s4_s1, permComp, permSwap] at h0
      exact absurd h0 (by decide)
    · have h0 := congrFun h ⟨0, by decide⟩
      simp only [s4_swapBlocks, s4_s3, permComp, permSwap] at h0
      exact absurd h0 (by decide)
    · have h0 := congrFun h ⟨0, by decide⟩
      simp only [s4_swapBlocks, s4_s1s3, s4_s1, s4_s3, permComp, permSwap] at h0
      exact absurd h0 (by decide)
  · intro x hx
    exact ⟨hx, rfl⟩
  · intro x
    constructor
    · rintro ⟨hx, hfix⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [s4_conj_swap_s1] at hfix
        exact absurd hfix.symm s4_s1_ne_s3
      · rw [s4_conj_swap_s3] at hfix
        exact absurd hfix s4_s1_ne_s3
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, s4_conj_swap_id⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), s4_conj_swap_s1s3⟩
  · rintro ⟨_, hfix⟩
    rw [s4_conj_swap_s1] at hfix
    exact s4_s1_ne_s3 hfix.symm
  · rintro ⟨_, hfix⟩
    rw [s4_conj_swap_s3] at hfix
    exact s4_s1_ne_s3 hfix

end Part3_RationalDistinction

section Part4_InclusionCounterexample

variable {K : Type*} [CommRing K]

private lemma mat4Mul_diag4_right (M : Fin 4 → Fin 4 → K) (d : Fin 4 → K) (i j : Fin 4) :
    mat4Mul M (diag4 d) i j = M i j * d j := by
  match j with
  | ⟨0, _⟩ =>
    have h10 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    have h20 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    have h30 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    simp only [mat4Mul, diag4, if_neg h10, if_neg h20, if_neg h30, ↓reduceIte,
      mul_zero, add_zero]
  | ⟨1, _⟩ =>
    have h01 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    have h21 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    have h31 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    simp only [mat4Mul, diag4, if_neg h01, if_neg h21, if_neg h31, ↓reduceIte,
      mul_zero, zero_add, add_zero]
  | ⟨2, _⟩ =>
    have h02 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    have h12 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    have h32 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    simp only [mat4Mul, diag4, if_neg h02, if_neg h12, if_neg h32, ↓reduceIte,
      mul_zero, zero_add, add_zero]
  | ⟨3, _⟩ =>
    have h03 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    have h13 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    have h23 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    simp only [mat4Mul, diag4, if_neg h03, if_neg h13, if_neg h23, ↓reduceIte,
      mul_zero, zero_add]

private lemma mat4Mul_diag4_left (M : Fin 4 → Fin 4 → K) (d : Fin 4 → K) (i j : Fin 4) :
    mat4Mul (diag4 d) M i j = d i * M i j := by
  match i with
  | ⟨0, _⟩ =>
    have h01 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    have h02 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    have h03 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    simp only [mat4Mul, diag4, if_neg h01, if_neg h02, if_neg h03, ↓reduceIte,
      zero_mul, add_zero]
  | ⟨1, _⟩ =>
    have h10 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    have h12 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    have h13 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    simp only [mat4Mul, diag4, if_neg h10, if_neg h12, if_neg h13, ↓reduceIte,
      zero_mul, zero_add, add_zero]
  | ⟨2, _⟩ =>
    have h20 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    have h21 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    have h23 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    simp only [mat4Mul, diag4, if_neg h20, if_neg h21, if_neg h23, ↓reduceIte,
      zero_mul, zero_add, add_zero]
  | ⟨3, _⟩ =>
    have h30 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    have h31 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    have h32 : (⟨3, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    simp only [mat4Mul, diag4, if_neg h30, if_neg h31, if_neg h32, ↓reduceIte,
      zero_mul, zero_add]

private lemma reg_cancel_symm {u v x : K} (hreg : ∀ z : K, (u - v) * z = 0 → z = 0)
    (heq : x * u = v * x) : x = 0 := by
  apply hreg
  rw [sub_eq_add_neg, add_mul, neg_mul_r, mul_comm u x, heq, add_neg_cancel]

private lemma reg_cancel_dir {u v x : K} (hreg : ∀ z : K, (u - v) * z = 0 → z = 0)
    (heq : x * v = u * x) : x = 0 := by
  apply hreg
  rw [sub_eq_add_neg, add_mul, neg_mul_r, mul_comm v x, heq, add_neg_cancel]

private lemma part4_matrices (a b c : K)
    (hab : ∀ x : K, (a - b) * x = 0 → x = 0)
    (hac : ∀ x : K, (a - c) * x = 0 → x = 0)
    (hne_bc : b ≠ c) :
    let ds : Fin 4 → K := fun i => if i.1 = 0 then a else if i.1 = 1 then b else c
    let ds' : Fin 4 → K := fun i => if i.1 = 0 then a else c
    (∀ M : Fin 4 → Fin 4 → K,
      commutes4 M (diag4 ds) → commutes4 M (diag4 ds')) ∧
    commutes4 (witnessE12 : Fin 4 → Fin 4 → K) (diag4 ds') ∧
    ¬ commutes4 (witnessE12 : Fin 4 → Fin 4 → K) (diag4 ds) := by
  dsimp only
  let ds : Fin 4 → K := fun i => if i.1 = 0 then a else if i.1 = 1 then b else c
  let ds' : Fin 4 → K := fun i => if i.1 = 0 then a else c
  refine ⟨?_, ?_, ?_⟩
  · intro M hM
    unfold commutes4 at hM ⊢
    funext i j
    rw [mat4Mul_diag4_right, mat4Mul_diag4_left]
    have hij := congrFun (congrFun hM i) j
    rw [mat4Mul_diag4_right, mat4Mul_diag4_left] at hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact mul_comm _ _
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hm : M ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := reg_cancel_dir hab hij
      rw [hm, zero_mul, mul_zero]
    | ⟨0, _⟩, ⟨2, _⟩ =>
      have hm : M ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := reg_cancel_dir hac hij
      rw [hm, zero_mul, mul_zero]
    | ⟨0, _⟩, ⟨3, _⟩ =>
      have hm : M ⟨0, by decide⟩ ⟨3, by decide⟩ = 0 := reg_cancel_dir hac hij
      rw [hm, zero_mul, mul_zero]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      have hm : M ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 := reg_cancel_symm hab hij
      rw [hm, zero_mul, mul_zero]
    | ⟨1, _⟩, ⟨1, _⟩ => exact mul_comm _ _
    | ⟨1, _⟩, ⟨2, _⟩ => exact mul_comm _ _
    | ⟨1, _⟩, ⟨3, _⟩ => exact mul_comm _ _
    | ⟨2, _⟩, ⟨0, _⟩ =>
      have hm : M ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 := reg_cancel_symm hac hij
      rw [hm, zero_mul, mul_zero]
    | ⟨2, _⟩, ⟨1, _⟩ => exact mul_comm _ _
    | ⟨2, _⟩, ⟨2, _⟩ => exact mul_comm _ _
    | ⟨2, _⟩, ⟨3, _⟩ => exact mul_comm _ _
    | ⟨3, _⟩, ⟨0, _⟩ =>
      have hm : M ⟨3, by decide⟩ ⟨0, by decide⟩ = 0 := reg_cancel_symm hac hij
      rw [hm, zero_mul, mul_zero]
    | ⟨3, _⟩, ⟨1, _⟩ => exact mul_comm _ _
    | ⟨3, _⟩, ⟨2, _⟩ => exact mul_comm _ _
    | ⟨3, _⟩, ⟨3, _⟩ => exact mul_comm _ _
  · unfold commutes4
    funext i j
    rw [mat4Mul_diag4_right, mat4Mul_diag4_left]
    have hw0 : ∀ (p q : Fin 4), p ≠ q → ¬ (p.1 = 1 ∧ q.1 = 2) →
        (witnessE12 : Fin 4 → Fin 4 → K) p q = 0 := by
      intro p q h1 h2
      simp only [witnessE12, if_neg h1, if_neg h2]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact mul_comm _ _
    | ⟨0, _⟩, ⟨1, _⟩ => rw [hw0 _ _ (by intro h; cases h) (by rintro ⟨h1, h2⟩; simp only at h1 h2; omega), zero_mul, mul_zero]
    | ⟨0, _⟩, ⟨2, _⟩ => rw [hw0 _ _ (by intro h; cases h) (by rintro ⟨h1, h2⟩; simp only at h1 h2; omega), zero_mul, mul_zero]
    | ⟨0, _⟩, ⟨3, _⟩ => rw [hw0 _ _ (by intro h; cases h) (by rintro ⟨h1, h2⟩; simp only at h1 h2; omega), zero_mul, mul_zero]
    | ⟨1, _⟩, ⟨0, _⟩ => rw [hw0 _ _ (by intro h; cases h) (by rintro ⟨h1, h2⟩; simp only at h1 h2; omega), zero_mul, mul_zero]
    | ⟨1, _⟩, ⟨1, _⟩ => exact mul_comm _ _
    | ⟨1, _⟩, ⟨2, _⟩ => exact mul_comm _ _
    | ⟨1, _⟩, ⟨3, _⟩ => exact mul_comm _ _
    | ⟨2, _⟩, ⟨0, _⟩ => rw [hw0 _ _ (by intro h; cases h) (by rintro ⟨h1, h2⟩; simp only at h1 h2; omega), zero_mul, mul_zero]
    | ⟨2, _⟩, ⟨1, _⟩ => exact mul_comm _ _
    | ⟨2, _⟩, ⟨2, _⟩ => exact mul_comm _ _
    | ⟨2, _⟩, ⟨3, _⟩ => exact mul_comm _ _
    | ⟨3, _⟩, ⟨0, _⟩ => rw [hw0 _ _ (by intro h; cases h) (by rintro ⟨h1, h2⟩; simp only at h1 h2; omega), zero_mul, mul_zero]
    | ⟨3, _⟩, ⟨1, _⟩ => exact mul_comm _ _
    | ⟨3, _⟩, ⟨2, _⟩ => exact mul_comm _ _
    | ⟨3, _⟩, ⟨3, _⟩ => exact mul_comm _ _
  · intro hcomm
    have h12 := congrFun (congrFun hcomm ⟨1, by decide⟩) ⟨2, by decide⟩
    rw [mat4Mul_diag4_right, mat4Mul_diag4_left] at h12
    have hw : (witnessE12 : Fin 4 → Fin 4 → K) ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 := by
      have hne : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
      simp only [witnessE12, if_neg hne, ↓reduceIte, and_self]
    rw [hw, one_mul, mul_one] at h12
    exact hne_bc h12.symm

end Part4_InclusionCounterexample

section Part4_WeylConjugate

private lemma s4_w0_sq : permComp s4_w0 s4_w0 = permId 4 := by
  refine fin4_ext rfl rfl rfl rfl

private lemma s4_w0_conj_s1 : permConj s4_w0 s4_w0 s4_s1 = s4_s3 := by
  refine fin4_ext rfl rfl rfl rfl

private lemma s4_w0_conj_id : permConj s4_w0 s4_w0 (permId 4) = permId 4 := by
  refine fin4_ext rfl rfl rfl rfl

private lemma s4_s3_sq : permComp s4_s3 s4_s3 = permId 4 := by
  refine fin4_ext rfl rfl rfl rfl

private lemma part4_weyl_conj :
    ¬ (∀ i : Fin 3, rootSetJ1 i → rootSetJ23 i) ∧
    permComp s4_w0 s4_w0 = permId 4 ∧
    permConj s4_w0 s4_w0 s4_s1 = s4_s3 ∧
    (∀ x, inW_s1 x → inW_s2s3 (permConj s4_w0 s4_w0 x)) := by
  refine ⟨?_, s4_w0_sq, s4_w0_conj_s1, ?_⟩
  · intro h
    have h0 := h ⟨0, by decide⟩ rfl
    rcases h0 with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  · intro x hx
    rcases hx with rfl | rfl
    · rw [s4_w0_conj_id]
      exact ⟨rfl, permId 4, rfl, rfl⟩
    · rw [s4_w0_conj_s1]
      exact ⟨rfl, s4_s3, s4_s3_sq, s4_s3_sq⟩

end Part4_WeylConjugate

end OMA.P_mo_131272

theorem OMA.solution : type_of% @OMA.S_mo_131272.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n f g h w wInv
    exact OMA.P_mo_131272.part1_weyl n f g h w wInv
  · intro K _ hdom h10 d hnonsq
    exact ⟨fun a b a' b' => OMA.P_mo_131272.elliptic_comm d a b a' b',
      fun g gInv hgg hg'g => OMA.P_mo_131272.elliptic_not_upper_tri hdom h10 d hnonsq g gInv hgg hg'g⟩
  · exact OMA.P_mo_131272.part3_rational
  · exact ⟨fun K _ a b c hab hac hne_bc => OMA.P_mo_131272.part4_matrices a b c hab hac hne_bc,
      OMA.P_mo_131272.part4_weyl_conj⟩
