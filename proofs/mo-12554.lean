import OMAStatements.S_mo_12554

namespace OMA.P_mo_12554

open OMA.S_mo_12554

/-! ### Part 1: Augmentation / column-sum law -/

theorem incidenceMat_col_sum {V E : Type} [Fintype V] [DecidableEq V]
    (src tgt : E → V) (e : E) :
    (∑ v : V, incidenceMat src tgt v e) = 0 := by
  simp only [incidenceMat, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sub_self]

theorem incidenceMat_mulVec_sum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (x : E → Int) :
    (∑ v : V, Matrix.mulVec (incidenceMat src tgt) x v) = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro e _
  rw [← Finset.sum_mul, incidenceMat_col_sum, zero_mul]

/-! ### Part 2: Telescoping boundary of oriented walks -/

private theorem mulVec_single_step {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (s : E × Bool) (v : V) :
    Matrix.mulVec (incidenceMat src tgt)
      (fun e' => if e' = s.1 then (if s.2 then (1 : Int) else -1) else 0) v =
      (if v = stepHead src tgt s then 1 else 0) -
      (if v = stepTail src tgt s then 1 else 0) := by
  rcases s with ⟨e, b⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single e]
  · simp only [↓reduceIte, incidenceMat, stepHead, stepTail]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_sub]
    | true =>
      simp only [↓reduceIte, mul_one]
  · intro e' _ he'
    simp [he']
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem mulVec_walkChain_oriented {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (s : E × Bool) (rest : List (E × Bool))
    (hw : IsOrientedWalk src tgt (s :: rest)) (v : V) :
    Matrix.mulVec (incidenceMat src tgt) (walkChain (s :: rest)) v =
      (if v = stepHead src tgt (rest.getLastD s) then 1 else 0) -
      (if v = stepTail src tgt s then 1 else 0) := by
  induction rest generalizing s with
  | nil =>
    have hch : walkChain [s] =
        fun e' => if e' = s.1 then (if s.2 then (1 : Int) else -1) else 0 := by
      funext e'
      simp [walkChain]
    rw [hch]
    exact mulVec_single_step src tgt s v
  | cons s₂ rest' ih =>
    rcases hw with ⟨hmatch, hrest⟩
    have hch : walkChain (s :: s₂ :: rest') =
        (fun e' => if e' = s.1 then (if s.2 then (1 : Int) else -1) else 0) +
        walkChain (s₂ :: rest') := by
      funext e'
      simp [walkChain]
    rw [hch, Matrix.mulVec_add, Pi.add_apply, mulVec_single_step, ih s₂ hrest]
    simp only [List.getLastD_cons, hmatch]
    omega

/-! ### Part 3: Derivation of `∂₀ * ∂₁ = 0` from closed face boundaries -/

theorem incidenceMat_mul_faceIncidenceMat {V E F : Type}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (bdry : F → List (E × Bool))
    (hclosed : ∀ f : F, IsClosedWalk src tgt (bdry f)) :
    incidenceMat src tgt * faceIncidenceMat bdry = 0 := by
  ext v f
  have hentry : (incidenceMat src tgt * faceIncidenceMat bdry) v f =
      Matrix.mulVec (incidenceMat src tgt) (walkChain (bdry f)) v := by
    rfl
  rw [hentry, Matrix.zero_apply]
  have hf := hclosed f
  cases hbd : bdry f with
  | nil =>
    simp [walkChain]
  | cons s rest =>
    rw [hbd] at hf
    rcases hf with ⟨hwalk, hloop⟩
    rw [mulVec_walkChain_oriented src tgt s rest hwalk v, hloop, sub_self]

/-! ### Part 4: Kirchhoff cycle law -/

theorem kirchhoff_cycle_law {V E : Type} [DecidableEq V] [Fintype E]
    (src tgt : E → V) (x : E → Int) :
    Matrix.mulVec (incidenceMat src tgt) x = 0 ↔
      ∀ v : V,
        (∑ e : E, if v = tgt e then x e else 0) =
        (∑ e : E, if v = src e then x e else 0) := by
  have hentry : ∀ v : V,
      Matrix.mulVec (incidenceMat src tgt) x v =
        (∑ e : E, if v = tgt e then x e else 0) -
        (∑ e : E, if v = src e then x e else 0) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, incidenceMat, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro e _
      by_cases h : v = tgt e <;> simp [h]
    · refine Finset.sum_congr rfl ?_
      intro e _
      by_cases h : v = src e <;> simp [h]
  constructor
  · intro h0 v
    have hv : Matrix.mulVec (incidenceMat src tgt) x v = 0 := by
      rw [h0]; rfl
    rw [hentry v, sub_eq_zero] at hv
    exact hv
  · intro hbal
    funext v
    rw [hentry v, hbal v, sub_self]
    rfl

/-! ### Part 5: Combinatorial 1-form Hodge Laplacian and discrete Hodge theorem -/

theorem laplacian1_transpose {V E F : Type} [Fintype V] [Fintype F]
    (d0 : Matrix V E Int) (d1 : Matrix E F Int) :
    (laplacian1 d0 d1).transpose = laplacian1 d0 d1 := by
  unfold laplacian1
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]

private theorem dotProduct_mulVec_transpose_mul {α β : Type} [Fintype α] [Fintype β]
    (M : Matrix α β Int) (x : β → Int) :
    dotProduct x (Matrix.mulVec (M.transpose * M) x) =
      ∑ a : α, Matrix.mulVec M x a * Matrix.mulVec M x a := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

private theorem dotProduct_mulVec_mul_transpose {α β : Type} [Fintype α] [Fintype β]
    (M : Matrix α β Int) (x : α → Int) :
    dotProduct x (Matrix.mulVec (M * M.transpose) x) =
      ∑ b : β, Matrix.mulVec M.transpose x b * Matrix.mulVec M.transpose x b := by
  have h := dotProduct_mulVec_transpose_mul M.transpose x
  rwa [Matrix.transpose_transpose] at h

theorem laplacian1_energy {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (d0 : Matrix V E Int) (d1 : Matrix E F Int) (x : E → Int) :
    dotProduct x (Matrix.mulVec (laplacian1 d0 d1) x) =
      (∑ v : V, Matrix.mulVec d0 x v * Matrix.mulVec d0 x v) +
      (∑ f : F, Matrix.mulVec d1.transpose x f * Matrix.mulVec d1.transpose x f) := by
  unfold laplacian1
  rw [Matrix.add_mulVec, dotProduct_add,
      dotProduct_mulVec_transpose_mul d0 x,
      dotProduct_mulVec_mul_transpose d1 x]

private theorem sum_sq_nonneg {α : Type} [Fintype α] (g : α → Int) :
    0 ≤ ∑ a : α, g a * g a := by
  exact Finset.sum_nonneg (fun a _ => mul_self_nonneg (g a))

private theorem sum_sq_eq_zero_iff {α : Type} [Fintype α] (g : α → Int) :
    (∑ a : α, g a * g a) = 0 → g = 0 := by
  intro hsum
  funext a
  have h0 : g a * g a = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_self_nonneg (g b))).mp
      hsum a (Finset.mem_univ a)
  exact mul_self_eq_zero.mp h0

theorem laplacian1_kernel_iff {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (d0 : Matrix V E Int) (d1 : Matrix E F Int) (x : E → Int) :
    Matrix.mulVec (laplacian1 d0 d1) x = 0 ↔
      Matrix.mulVec d0 x = 0 ∧ Matrix.mulVec d1.transpose x = 0 := by
  constructor
  · intro hL
    have henergy := laplacian1_energy d0 d1 x
    rw [hL, dotProduct_zero] at henergy
    have h0 : 0 ≤ ∑ v : V, Matrix.mulVec d0 x v * Matrix.mulVec d0 x v :=
      sum_sq_nonneg (Matrix.mulVec d0 x)
    have h1 : 0 ≤ ∑ f : F, Matrix.mulVec d1.transpose x f * Matrix.mulVec d1.transpose x f :=
      sum_sq_nonneg (Matrix.mulVec d1.transpose x)
    have hz0 : (∑ v : V, Matrix.mulVec d0 x v * Matrix.mulVec d0 x v) = 0 := by omega
    have hz1 : (∑ f : F, Matrix.mulVec d1.transpose x f * Matrix.mulVec d1.transpose x f) = 0 := by omega
    exact ⟨sum_sq_eq_zero_iff _ hz0, sum_sq_eq_zero_iff _ hz1⟩
  · rintro ⟨h0, h1⟩
    unfold laplacian1
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        h0, h1, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

theorem coboundary_orthogonal_boundary {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (d0 : Matrix V E Int) (d1 : Matrix E F Int) (hcomp : d0 * d1 = 0)
    (u : V → Int) (y : F → Int) :
    dotProduct (Matrix.mulVec d0.transpose u) (Matrix.mulVec d1 y) = 0 := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.transpose_transpose, hcomp, Matrix.zero_mulVec, dotProduct_zero]

end OMA.P_mo_12554

theorem OMA.solution : type_of% @OMA.S_mo_12554.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V E _ _ _ src tgt
    exact ⟨OMA.P_mo_12554.incidenceMat_col_sum src tgt,
      OMA.P_mo_12554.incidenceMat_mulVec_sum src tgt⟩
  · intro V E _ _ _ src tgt s rest hw v
    exact OMA.P_mo_12554.mulVec_walkChain_oriented src tgt s rest hw v
  · intro V E F _ _ _ src tgt bdry hclosed
    exact OMA.P_mo_12554.incidenceMat_mul_faceIncidenceMat src tgt bdry hclosed
  · intro V E _ _ src tgt x
    exact OMA.P_mo_12554.kirchhoff_cycle_law src tgt x
  · intro V E F _ _ _ d0 d1
    exact ⟨OMA.P_mo_12554.laplacian1_transpose d0 d1,
      OMA.P_mo_12554.laplacian1_energy d0 d1,
      OMA.P_mo_12554.laplacian1_kernel_iff d0 d1,
      OMA.P_mo_12554.coboundary_orthogonal_boundary d0 d1⟩
