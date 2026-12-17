import OMAStatements.S_mo_210945

open OMA.S_mo_210945

namespace OMA.P_mo_210945

-- ============================================================================
-- 1. List-Product Helpers
-- ============================================================================

private theorem listProd_append : ∀ as bs : List Int,
    listProd (as ++ bs) = listProd as * listProd bs
  | [], bs => by simp [listProd]
  | a :: as, bs => by
      simp only [List.cons_append, listProd, listProd_append as bs, Int.mul_assoc]

private theorem listProd_zero_of_mem : ∀ xs : List Int, (0 : Int) ∈ xs → listProd xs = 0
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · simp [listProd]
      · simp [listProd, listProd_zero_of_mem xs hmem]

private theorem listProd_pos_of_mem : ∀ xs : List Int, (∀ x ∈ xs, x > 0) → listProd xs > 0
  | [], _ => by simp [listProd]
  | x :: xs, h => by
      have hx : x > 0 := h x (List.mem_cons_self ..)
      have hxs : listProd xs > 0 := listProd_pos_of_mem xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [listProd]
      exact Int.mul_pos hx hxs

private theorem listProd_replicate_one : ∀ k : Nat, listProd (List.replicate k (1 : Int)) = 1
  | 0 => rfl
  | k + 1 => by
      simp [List.replicate_succ, listProd, listProd_replicate_one k]

-- ============================================================================
-- 2. Orientability, Lowest-Rank Positive Cases, Real Sym^2, and Rank-2 Formula
-- ============================================================================

private theorem w1_orientable :
    ∀ r s : Nat, w1Tensor r s false false = false ∧ w1Sym2 r false = false := by
  intro r s
  simp [w1Tensor, w1Sym2]

private theorem rank1_real_tensor :
    ∃ f : Int → Int → Int, ∀ x y : Int,
      eulerRealTensor [x] [y] = f (eulerClass [x]) (eulerClass [y]) := by
  refine ⟨fun x y => y * y - x * x, fun x y => ?_⟩
  simp [eulerRealTensor, realTensorSummands, eulerClass, listProd]

private theorem rank1_complex_tensor :
    ∃ f : Int → Int → Int, ∀ x y : Int,
      eulerComplexTensor [x] [y] = f (eulerClass [x]) (eulerClass [y]) := by
  refine ⟨fun x y => x + y, fun x y => ?_⟩
  simp [eulerComplexTensor, complexTensorSummands, eulerClass, listProd]

private theorem rank1_complex_sym2 :
    ∃ f : Int → Int, ∀ x : Int,
      eulerComplexSym2 [x] = f (eulerClass [x]) := by
  refine ⟨fun x => 2 * x, fun x => ?_⟩
  simp [eulerComplexSym2, complexSym2Summands, eulerClass, listProd]

private theorem real_sym2_vanish :
    ∀ xs : List Int, xs ≠ [] → eulerRealSym2 xs = 0
  | [], h => absurd rfl h
  | x :: xs, _ => by simp [eulerRealSym2, realSym2Summands, listProd]

private theorem rank2_complex_sym2_formula :
    ∀ x₁ x₂ : Int,
      eulerComplexSym2 [x₁, x₂] = 4 * eulerClass [x₁, x₂] * c1 [x₁, x₂] := by
  intro x₁ x₂
  simp only [eulerComplexSym2, complexSym2Summands, eulerClass, c1, listProd,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, Int.mul_one, Int.add_zero]
  calc
    2 * x₁ * ((x₁ + x₂) * (2 * x₂))
        = (2 * 2) * (x₁ * x₂) * (x₁ + x₂) := by
          simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = 4 * (x₁ * x₂) * (x₁ + x₂) := rfl

-- ============================================================================
-- 3. Higher-Rank Impossibility for Real Tensor Products
-- ============================================================================

private theorem realTensor_replicate_zero_one :
    ∀ k n : Nat, eulerRealTensor (List.replicate k (0 : Int)) (List.replicate n (1 : Int)) = 1
  | 0, _ => rfl
  | k + 1, n => by
      simp only [eulerRealTensor, List.replicate_succ, realTensorSummands, listProd_append,
        List.map_replicate]
      have h1 : (1 : Int) * 1 - 0 * 0 = 1 := by decide
      rw [h1, listProd_replicate_one n, Int.one_mul]
      exact realTensor_replicate_zero_one k n

private theorem no_real_tensor_formula :
    ∀ m n : Nat, m ≥ 2 → n ≥ 1 →
      ¬ ∃ f : Int → Int → Int, ∀ xs ys : List Int,
        xs.length = m → ys.length = n →
        eulerRealTensor xs ys = f (eulerClass xs) (eulerClass ys) := by
  intro m n hm hn ⟨f, hf⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  let ξ₁ : List Int := List.replicate (k + 2) 0
  let ξ₂ : List Int := 0 :: 1 :: List.replicate k 1
  let η : List Int := List.replicate (j + 1) 1
  have hlen1 : ξ₁.length = k + 2 := List.length_replicate
  have hlen2 : ξ₂.length = k + 2 := by simp [ξ₂]
  have hlenη : η.length = j + 1 := List.length_replicate
  have he1 : eulerClass ξ₁ = 0 := by
    simp [eulerClass, ξ₁, List.replicate_succ, listProd]
  have he2 : eulerClass ξ₂ = 0 := by
    simp [eulerClass, ξ₂, listProd]
  have ht1 : eulerRealTensor ξ₁ η = 1 := realTensor_replicate_zero_one (k + 2) (j + 1)
  have ht2 : eulerRealTensor ξ₂ η = 0 := by
    apply listProd_zero_of_mem
    simp [ξ₂, η, List.replicate_succ, realTensorSummands]
  have hfeq : eulerRealTensor ξ₁ η = eulerRealTensor ξ₂ η := by
    rw [hf ξ₁ η hlen1 hlenη, hf ξ₂ η hlen2 hlenη, he1, he2]
  omega

-- ============================================================================
-- 4. Higher-Rank Impossibility for Complex Tensor Products
-- ============================================================================

private theorem complexTensor_replicate_zero_one :
    ∀ k n : Nat, eulerComplexTensor (List.replicate k (0 : Int)) (List.replicate n (1 : Int)) = 1
  | 0, _ => rfl
  | k + 1, n => by
      simp only [eulerComplexTensor, List.replicate_succ, complexTensorSummands, listProd_append,
        List.map_replicate]
      have h1 : (0 : Int) + 1 = 1 := by decide
      rw [h1, listProd_replicate_one n, Int.one_mul]
      exact complexTensor_replicate_zero_one k n

private theorem complexTensorSummands_replicate_one_pos :
    ∀ k n : Nat, ∀ z ∈ complexTensorSummands (List.replicate k (1 : Int)) (List.replicate n (1 : Int)),
      z > 0
  | 0, _, _, h => False.elim (List.not_mem_nil h)
  | k + 1, n, z, h => by
      simp only [List.replicate_succ, complexTensorSummands, List.map_replicate,
        List.mem_append] at h
      rcases h with hmem | hmem
      · have hz := (List.mem_replicate.mp hmem).2
        omega
      · exact complexTensorSummands_replicate_one_pos k n z hmem

private theorem no_complex_tensor_formula :
    ∀ m n : Nat, m ≥ 2 → n ≥ 1 →
      ¬ ∃ f : Int → Int → Int, ∀ xs ys : List Int,
        xs.length = m → ys.length = n →
        eulerComplexTensor xs ys = f (eulerClass xs) (eulerClass ys) := by
  intro m n hm hn ⟨f, hf⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  let ξ₁ : List Int := List.replicate (k + 2) 0
  let ξ₂ : List Int := 0 :: 1 :: List.replicate k 1
  let η : List Int := List.replicate (j + 1) 1
  have hlen1 : ξ₁.length = k + 2 := List.length_replicate
  have hlen2 : ξ₂.length = k + 2 := by simp [ξ₂]
  have hlenη : η.length = j + 1 := List.length_replicate
  have he1 : eulerClass ξ₁ = 0 := by
    simp [eulerClass, ξ₁, List.replicate_succ, listProd]
  have he2 : eulerClass ξ₂ = 0 := by
    simp [eulerClass, ξ₂, listProd]
  have ht1 : eulerComplexTensor ξ₁ η = 1 := complexTensor_replicate_zero_one (k + 2) (j + 1)
  have ht2 : eulerComplexTensor ξ₂ η ≥ 2 := by
    have hrest : eulerComplexTensor (List.replicate k 1) (List.replicate (j + 1) 1) > 0 :=
      listProd_pos_of_mem _ (complexTensorSummands_replicate_one_pos k (j + 1))
    have hrep2 : listProd (List.replicate j (2 : Int)) > 0 := by
      apply listProd_pos_of_mem
      intro z hz
      have := (List.mem_replicate.mp hz).2
      omega
    have hcalc : eulerComplexTensor ξ₂ η =
        2 * (listProd (List.replicate j (2 : Int)) *
          eulerComplexTensor (List.replicate k 1) (List.replicate (j + 1) 1)) := by
      simp only [eulerComplexTensor, ξ₂, η, complexTensorSummands, listProd_append,
        List.map_replicate]
      have h01 : (0 : Int) + 1 = 1 := by decide
      have h11 : (1 : Int) + 1 = 2 := by decide
      rw [h01, h11, listProd_replicate_one (j + 1), Int.one_mul, List.replicate_succ, listProd,
        Int.mul_assoc]
    have hprod_pos : listProd (List.replicate j (2 : Int)) *
        eulerComplexTensor (List.replicate k 1) (List.replicate (j + 1) 1) ≥ 1 := by
      have := Int.mul_pos hrep2 hrest
      omega
    omega
  have hfeq : eulerComplexTensor ξ₁ η = eulerComplexTensor ξ₂ η := by
    rw [hf ξ₁ η hlen1 hlenη, hf ξ₂ η hlen2 hlenη, he1, he2]
  omega

-- ============================================================================
-- 5. Higher-Rank Impossibility for Complex Symmetric Square
-- ============================================================================

private theorem complexSym2Summands_replicate_one_pos :
    ∀ k : Nat, ∀ z ∈ complexSym2Summands (List.replicate k (1 : Int)), z > 0
  | 0, _, h => False.elim (List.not_mem_nil h)
  | k + 1, z, h => by
      simp only [List.replicate_succ, complexSym2Summands, List.map_replicate,
        List.mem_cons, List.mem_append] at h
      rcases h with (rfl | hmem) | hmem
      · decide
      · have hz := (List.mem_replicate.mp hmem).2
        omega
      · exact complexSym2Summands_replicate_one_pos k z hmem

private theorem no_complex_sym2_formula :
    ∀ m : Nat, m ≥ 2 →
      ¬ ∃ f : Int → Int, ∀ xs : List Int,
        xs.length = m →
        eulerComplexSym2 xs = f (eulerClass xs) := by
  intro m hm ⟨f, hf⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let ξ₁ : List Int := List.replicate (k + 2) 1
  let ξ₂ : List Int := (-1) :: (-1) :: List.replicate k 1
  have hlen1 : ξ₁.length = k + 2 := List.length_replicate
  have hlen2 : ξ₂.length = k + 2 := by simp [ξ₂]
  have he1 : eulerClass ξ₁ = 1 := listProd_replicate_one (k + 2)
  have he2 : eulerClass ξ₂ = 1 := by
    simp [eulerClass, ξ₂, listProd, listProd_replicate_one k]
  have hs1 : eulerComplexSym2 ξ₁ > 0 :=
    listProd_pos_of_mem _ (complexSym2Summands_replicate_one_pos (k + 2))
  have hs2 : eulerComplexSym2 ξ₂ ≤ 0 := by
    cases k with
    | zero =>
        have hval : eulerComplexSym2 [(-1 : Int), -1] = -8 := by decide
        simp only [ξ₂, List.replicate_zero]
        omega
    | succ k' =>
        have hzero : eulerComplexSym2 ξ₂ = 0 := by
          apply listProd_zero_of_mem
          simp [ξ₂, List.replicate_succ, complexSym2Summands]
        omega
  have hfeq : eulerComplexSym2 ξ₁ = eulerComplexSym2 ξ₂ := by
    rw [hf ξ₁ hlen1, hf ξ₂ hlen2, he1, he2]
  omega

end OMA.P_mo_210945

theorem OMA.solution : type_of% @OMA.S_mo_210945.main :=
  ⟨OMA.P_mo_210945.w1_orientable,
   OMA.P_mo_210945.rank1_real_tensor,
   OMA.P_mo_210945.rank1_complex_tensor,
   OMA.P_mo_210945.rank1_complex_sym2,
   OMA.P_mo_210945.real_sym2_vanish,
   OMA.P_mo_210945.rank2_complex_sym2_formula,
   OMA.P_mo_210945.no_real_tensor_formula,
   OMA.P_mo_210945.no_complex_tensor_formula,
   OMA.P_mo_210945.no_complex_sym2_formula⟩
