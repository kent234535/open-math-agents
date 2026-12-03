import OMAStatements.S_mo_392146
import Mathlib

namespace OMA.S_mo_392146

open Matrix
open scoped BigOperators
open Finset

private abbrev Vec (p n : ℕ) := Fin (n + 1) → ZMod p
private abbrev Tail (p n : ℕ) := Fin n → ZMod p

private def rowEval {p n : ℕ} (x : Bool) (w : Tail p n)
    (a : Vec p n × Vec p n) : ZMod p :=
  a.1 ⬝ᵥ Fin.cons 1 w + if x then a.2 ⬝ᵥ Fin.cons 1 w else 0

private lemma rowEval_add {p n : ℕ} (x : Bool) (w : Tail p n)
    (a b : Vec p n × Vec p n) :
    rowEval x w (a + b) = rowEval x w a + rowEval x w b := by
  cases x <;> simp [rowEval, add_dotProduct] <;> ring

private theorem rowEval_surj {p n : ℕ} (x : Bool) (w : Tail p n) :
    Function.Surjective (rowEval x w) := by
  intro a
  refine ⟨(Pi.single 0 a, 0), ?_⟩
  cases x <;> simp [rowEval, single_dotProduct]

private theorem rowEval_pair {p n : ℕ} [Fact p.Prime]
    (x y : Bool) (v w : Tail p n) (h : x ≠ y ∨ v ≠ w) (a b : ZMod p) :
    ∃ r, rowEval x v r = a ∧ rowEval y w r = b := by
  classical
  by_cases hvw : v = w
  · subst w
    have hxy : x ≠ y := h.resolve_right (fun hn => hn rfl)
    cases x <;> cases y
    · exact (hxy rfl).elim
    · refine ⟨(Pi.single 0 a, Pi.single 0 (b - a)), ?_, ?_⟩ <;>
        simp [rowEval, single_dotProduct]
    · refine ⟨(Pi.single 0 b, Pi.single 0 (a - b)), ?_, ?_⟩ <;>
        simp [rowEval, single_dotProduct]
    · exact (hxy rfl).elim
  · obtain ⟨j, hj⟩ : ∃ j, v j ≠ w j := by
      by_contra! hn
      exact hvw (funext hn)
    let t : ZMod p := (b - a) / (w j - v j)
    have ht : t * (w j - v j) = b - a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hj))
    refine ⟨(Pi.single 0 (a - t * v j) + Pi.single j.succ t, 0), ?_, ?_⟩
    · cases x <;> simp [rowEval, single_dotProduct, add_dotProduct]
    · cases y <;> simp [rowEval, single_dotProduct, add_dotProduct] <;>
        linear_combination ht

private def evalMap {p n : ℕ} (x : Assignment n) (v : Tail p n) :
    Input p n →+ Vec p n where
  toFun D i := rowEval (x i) v (D.1 i, D.2 i)
  map_zero' := by
    funext i
    change rowEval (x i) v ((0 : Vec p n), 0) = 0
    cases x i <;> simp [rowEval]
  map_add' D E := by
    funext i
    exact rowEval_add (x i) v (D.1 i, D.2 i) (E.1 i, E.2 i)

private theorem evalMap_surj {p n : ℕ} (x : Assignment n) (v : Tail p n) :
    Function.Surjective (evalMap x v) := by
  intro a
  choose r hr using fun i => rowEval_surj (x i) v (a i)
  exact ⟨(fun i => (r i).1, fun i => (r i).2), funext hr⟩

private theorem evalMap_pair_surj {p n : ℕ} [Fact p.Prime]
    (x y : Assignment n) (v w : Tail p n) (h : v ≠ w) :
    Function.Surjective ((evalMap x v).prod (evalMap y w)) := by
  intro a
  choose r h₁ h₂ using fun i => rowEval_pair (x i) (y i) v w (Or.inr h) (a.1 i) (a.2 i)
  exact ⟨(fun i => (r i).1, fun i => (r i).2), Prod.ext (funext h₁) (funext h₂)⟩

private def extraMap {p n : ℕ} (x y : Assignment n) (v w : Tail p n)
    (k : Fin (n + 1)) : Input p n →+ Vec p n × ZMod p :=
  (evalMap x v).prod
    { toFun := fun D => evalMap y w D k
      map_zero' := congrFun (map_zero (evalMap y w)) k
      map_add' := fun D E => congrFun (map_add (evalMap y w) D E) k }

private theorem extraMap_surj {p n : ℕ} [Fact p.Prime]
    (x y : Assignment n) (v w : Tail p n) (k : Fin (n + 1)) (h : x k ≠ y k) :
    Function.Surjective (extraMap x y v w k) := by
  intro a
  obtain ⟨s, hs, hs'⟩ := rowEval_pair (x k) (y k) v w (Or.inl h) (a.1 k) a.2
  choose r hr using fun i => rowEval_surj (x i) v (a.1 i)
  let R := fun i => if i = k then s else r i
  refine ⟨(fun i => (R i).1, fun i => (R i).2), Prod.ext (funext ?_) ?_⟩
  · intro i
    change rowEval (x i) v (R i) = a.1 i
    by_cases hi : i = k
    · subst i
      simpa [R] using hs
    · simpa [R, hi] using hr i
  · change rowEval (y k) w (R k) = a.2
    simpa [R] using hs'

private theorem evalMap_singular {p n : ℕ} [Fact p.Prime]
    (D : Input p n) (x : Assignment n) (v : Tail p n)
    (h : evalMap x v D = 0) : (selected D x).det = 0 := by
  classical
  by_contra hd
  have hM : IsUnit (selected D x) :=
    (Matrix.isUnit_iff_isUnit_det (selected D x)).mpr (isUnit_iff_ne_zero.mpr hd)
  have H : selected D x *ᵥ Fin.cons 1 v = selected D x *ᵥ 0 := by
    funext i
    have hi := congrFun h i
    change rowEval (x i) v (D.1 i, D.2 i) = 0 at hi
    rw [Matrix.mulVec_zero]
    change (selected D x i) ⬝ᵥ Fin.cons 1 v = 0
    cases hx : x i
    · have hh : selected D x i = D.1 i := by
        funext j
        simp [selected, hx]
      simpa [hh, rowEval, hx] using hi
    · have hh : selected D x i = D.1 i + D.2 i := by
        funext j
        simp [selected, hx, Pi.add_apply]
      simpa [hh, rowEval, hx, add_dotProduct] using hi
  have hz := congrFun (Matrix.mulVec_injective_of_isUnit hM H) 0
  simp at hz

private noncomputable def indicator (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

private theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  by_cases h : P <;> simp [indicator, h]

private theorem indicator_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  classical
  by_cases hp : P
  · simp [indicator, hp, h hp]
  · simpa [indicator, hp] using indicator_nonneg Q

private theorem indicator_mul (P Q : Prop) :
    indicator P * indicator Q = indicator (P ∧ Q) := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp [indicator, hp, hq]

private theorem indicator_sum {D : Type*} [Fintype D] (P : D → Prop) [Fintype {d // P d}] :
    ∑ d, indicator (P d) = (Fintype.card {d // P d} : ℝ) := by
  classical
  rw [Fintype.card_subtype]
  simp [indicator]

private theorem fiberCount {D V : Type*} [AddCommGroup D] [AddCommGroup V]
    [Fintype D] [Fintype V] (L : D →+ V) (h : Function.Surjective L)
    (hV : (Fintype.card V : ℝ) ≠ 0) :
    ∑ D', indicator (L D' = 0) = (Fintype.card D : ℝ) / Fintype.card V := by
  classical
  choose r hr using h
  let e : D ≃ {d : D // L d = 0} × V :=
    { toFun := fun d => (⟨d - r (L d), by rw [map_sub, hr, sub_self]⟩, L d)
      invFun := fun z => z.1.1 + r z.2
      left_inv := fun d => sub_add_cancel _ _
      right_inv := fun z => by
        have he : L (z.1.1 + r z.2) = z.2 := by rw [map_add, z.1.2, hr, zero_add]
        exact Prod.ext (Subtype.ext (by simp [he])) he }
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod] at hc
  rw [indicator_sum, eq_div_iff hV, ← Nat.cast_mul, ← hc]

set_option maxHeartbeats 1000000 in
private theorem probability {p n : ℕ} [Fact p.Prime]
    (S : Finset (Assignment n)) (hS : S.card = p) : (1 / 3 : ℝ) ≤ success (p := p) S := by
  classical
  let W := ↥S × Tail p n
  let T : ℝ := Fintype.card (Input p n)
  let q : ℝ := (p : ℝ) ^ (n + 1)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq : 0 < q := pow_pos hp _
  have hT : 0 < T := by
    dsimp [T]
    exact_mod_cast Fintype.card_pos (α := Input p n)
  have hV : (Fintype.card (Vec p n) : ℝ) = q := by
    simp [Vec, q, ZMod.card]
  have hW : (Fintype.card W : ℝ) = q := by
    simp [W, Tail, q, ZMod.card, hS, pow_succ, mul_comm]
  let L : W → Input p n →+ Vec p n := fun a => evalMap a.1.1 a.2
  let I : W → Input p n → ℝ := fun a D => indicator (L a D = 0)
  let Z : Input p n → ℝ := fun D => ∑ a, I a D
  let J : Input p n → ℝ :=
    fun D => indicator (∃ x ∈ S, (selected D x).det = 0)
  have hOne (a : W) : ∑ D, I a D = T / q := by
    simpa [I, T, hV] using
      (fiberCount (L a) (evalMap_surj a.1.1 a.2) (by rw [hV]; exact hq.ne'))
  have hDiff (a b : W) (h : a.2 ≠ b.2) : ∑ D, I a D * I b D = T / (q * q) := by
    have hh : (Fintype.card (Vec p n × Vec p n) : ℝ) = q * q := by
      rw [Fintype.card_prod, Nat.cast_mul, hV]
    have hs := fiberCount ((L a).prod (L b))
      (evalMap_pair_surj a.1.1 b.1.1 a.2 b.2 h) (by rw [hh]; exact mul_ne_zero hq.ne' hq.ne')
    simpa [I, T, indicator_mul, Prod.ext_iff, hh] using hs
  have hEqual (a b : W) (hab : a ≠ b) (hv : a.2 = b.2) :
      ∑ D, I a D * I b D ≤ T / (q * p) := by
    have hx : a.1.1 ≠ b.1.1 := fun h => hab (Prod.ext (Subtype.ext h) hv)
    obtain ⟨k, hk⟩ : ∃ k, a.1.1 k ≠ b.1.1 k := by
      by_contra! H
      exact hx (funext H)
    let M := extraMap a.1.1 b.1.1 a.2 b.2 k
    have hh : (Fintype.card (Vec p n × ZMod p) : ℝ) = q * p := by
      rw [Fintype.card_prod, Nat.cast_mul, hV, ZMod.card]
    have hc : ∑ D, indicator (M D = 0) = T / (q * p) := by
      simpa [T, hh] using
        (fiberCount M (extraMap_surj a.1.1 b.1.1 a.2 b.2 k hk)
          (by rw [hh]; exact mul_ne_zero hq.ne' hp.ne'))
    rw [← hc]
    apply Finset.sum_le_sum
    intro D _
    rw [show I a D * I b D = indicator (L a D = 0 ∧ L b D = 0) from indicator_mul _ _]
    apply indicator_mono
    rintro ⟨ha, hb⟩
    exact Prod.ext ha (congrFun hb k)
  have hBound (a b : W) :
      ∑ D, I a D * I b D ≤
        (if a = b then T / q else 0) +
        (if a.2 = b.2 then T / (q * p) else 0) + T / (q * q) := by
    have h₁ : 0 ≤ T / (q * p) := div_nonneg hT.le (mul_nonneg hq.le hp.le)
    have h₂ : 0 ≤ T / (q * q) := div_nonneg hT.le (mul_nonneg hq.le hq.le)
    by_cases hab : a = b
    · subst b
      have hI (D : Input p n) : I a D * I a D = I a D := by
        simp [I, indicator_mul]
      simp [hI, hOne a]
      linarith
    · by_cases hv : a.2 = b.2
      · simp only [if_neg hab, if_pos hv, zero_add]
        exact (hEqual a b hab hv).trans (le_add_of_nonneg_right h₂)
      · simpa [hab, hv] using (hDiff a b hv).le
  have hFirst : ∑ D, Z D = T := by
    simp only [Z]
    rw [Finset.sum_comm]
    simp only [hOne, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hW]
    field_simp [hq.ne']
  have hRow (a : W) :
      ∑ b : W, (if a.2 = b.2 then T / (q * p) else 0) = p * (T / (q * p)) := by
    change (∑ b : ↥S × Tail p n, (if a.2 = b.2 then T / (q * p) else 0)) = _
    rw [Fintype.sum_prod_type]
    simp [eq_comm, hS, nsmul_eq_mul]
  have hDiagonal (a : W) :
      (∑ b : W, if a = b then T / q else 0) = T / q := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Ne.symm hba]
    · simp
  have hSecond : ∑ D, (Z D) ^ 2 ≤ 3 * T := by
    calc
      ∑ D, (Z D) ^ 2 = ∑ a : W, ∑ b : W, ∑ D, I a D * I b D := by
        simp only [Z, pow_two, Finset.sum_mul, Finset.mul_sum]
        calc
          (∑ D : Input p n, ∑ b : W, ∑ a : W, I a D * I b D) =
              ∑ D, ∑ a : W, ∑ b : W, I a D * I b D :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ a : W, ∑ D, ∑ b : W, I a D * I b D := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ ∑ a : W, ∑ b : W, ((if a = b then T / q else 0) +
          (if a.2 = b.2 then T / (q * p) else 0) + T / (q * q)) := by
        exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hBound a b))
      _ = 3 * T := by
        simp only [Finset.sum_add_distrib, hRow, hDiagonal, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hW]
        field_simp [hq.ne', hp.ne']
        <;> ring
  have hTouch (D : Input p n) : J D * Z D = Z D := by
    by_cases h : ∃ x ∈ S, (selected D x).det = 0
    · simp [J, indicator, h]
    · have hz : Z D = 0 := Finset.sum_eq_zero (fun a _ => by
        have hn : L a D ≠ 0 :=
          fun he => h ⟨a.1.1, a.1.2, evalMap_singular D a.1.1 a.2 he⟩
        simp [I, indicator, hn])
      simp [hz]
  have hJsq (D : Input p n) : J D ^ 2 = J D := by
    by_cases h : ∃ x ∈ S, (selected D x).det = 0 <;> simp [J, indicator, h]
  have hA : 0 ≤ ∑ D, J D := Finset.sum_nonneg fun _ _ => indicator_nonneg _
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ J Z
  simp only [hTouch, hJsq, hFirst] at hCS
  have hm := hCS.trans (mul_le_mul_of_nonneg_left hSecond hA)
  have hc : T ≤ (∑ D, J D) * 3 := by
    apply (mul_le_mul_iff_right₀ hT).mp
    calc
      T * T ≤ (∑ D, J D) * (3 * T) := by simpa only [pow_two] using hm
      _ = T * ((∑ D, J D) * 3) := by ring
  have hSuccess : success (p := p) S = (∑ D, J D) / T := by
    unfold success
    congr 1
    apply Finset.sum_congr rfl
    intro D _
    by_cases h : ∃ x ∈ S, (selected D x).det = 0 <;> simp [J, indicator, h]
  rw [hSuccess]
  apply (le_div_iff₀ hT).mpr
  linarith

end OMA.S_mo_392146

open OMA.S_mo_392146

theorem OMA.solution : type_of% @OMA.S_mo_392146.main := by
  intro p n _ hp
  classical
  refine ⟨?_, probability⟩
  have h : p ≤ (Finset.univ : Finset (Assignment n)).card := by
    simpa [Assignment, Fintype.card_fun] using hp
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq h
  exact ⟨S, hS⟩
