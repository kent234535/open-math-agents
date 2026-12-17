import OMAStatements.S_mo_401685
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Proof of MO-401685: Representation-Theoretic Meaning of Semi-Invariant Rings of Quivers

We prove `OMA.S_mo_401685.main`, establishing all four parts:
1. King's balance (`∑ v, σ v * α v = 0`) and `σ`-semistability (`0 ≤ ∑ v, σ v * finrank(W v)`)
   from 1-parameter subgroup degenerations over any infinite field `k`.
2. Schofield's determinantal semi-invariants `c^N` via block-diagonal `GL(α)` equivariance
   and nonsingularity detecting `Hom_Q(N, M) = 0`.
3. Sato–Kimura multiplicity-one theorem for Zariski-dense orbits.
4. Complete determination of `SI(A₂, (n, n)) = k[det]` for `n ≥ 1`.
-/

namespace OMA.P_mo_401685

open OMA.S_mo_401685

universe u v

/-! ### Section 1: Polynomial and zpow helpers over infinite fields -/

/-- Over an infinite field, a polynomial vanishing on all nonzero elements is zero. -/
private lemma poly_eq_zero_of_eval_ne_zero {k : Type v} [Field k] [Infinite k]
    (p : Polynomial k) (h : ∀ t : k, t ≠ 0 → p.eval t = 0) : p = 0 := by
  classical
  by_contra hp
  have hfin : ({0} : Set k)ᶜ.Finite := by
    have hsub : ({0} : Set k)ᶜ ⊆ (p.roots.toFinset : Set k) := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact h t ht
    exact (p.roots.toFinset.finite_toSet).subset hsub
  have huniv : (Set.univ : Set k).Finite := by
    rw [show (Set.univ : Set k) = {0} ∪ ({0} : Set k)ᶜ from (Set.union_compl_self {0}).symm]
    exact (Set.finite_singleton 0).union hfin
  exact Set.infinite_univ huniv

/-- Over an infinite field, if `c ^ m = 1` for all nonzero `c`, then `m = 0`. -/
private lemma zpow_eq_one_imp_zero {k : Type v} [Field k] [Infinite k]
    (m : ℤ) (h : ∀ c : k, c ≠ 0 → c ^ m = 1) : m = 0 := by
  by_contra hm
  have hd : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hpow : ∀ c : k, c ≠ 0 → c ^ m.natAbs = 1 := by
    intro c hc
    cases Int.natAbs_eq m with
    | inl hpos =>
      have := h c hc
      rw [hpos, zpow_natCast] at this
      exact this
    | inr hneg =>
      have := h c hc
      rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at this
      exact this
  let p : Polynomial k := Polynomial.X ^ m.natAbs - 1
  have hp0 : p = 0 := poly_eq_zero_of_eval_ne_zero p fun c hc => by
    simp [p, hpow c hc]
  have hev : p.eval 0 = 0 := by rw [hp0, Polynomial.eval_zero]
  simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    zero_pow hd.ne', zero_sub, neg_eq_zero, one_ne_zero] at hev

/-- Over an infinite field, if a polynomial `q` satisfies `q(t) = t^m * a` with `a ≠ 0`
for all `t ≠ 0`, then `0 ≤ m`. -/
private lemma poly_zpow_ge_zero {k : Type v} [Field k] [Infinite k]
    (q : Polynomial k) (a : k) (ha : a ≠ 0) (m : ℤ)
    (h : ∀ t : k, t ≠ 0 → q.eval t = t ^ m * a) : 0 ≤ m := by
  by_contra hlt
  have hneg : m < 0 := not_le.mp hlt
  let d : ℕ := (-m).toNat
  have hd_pos : 0 < d := by omega
  have hmd : -(d : ℤ) = m := by omega
  let p : Polynomial k := Polynomial.X ^ d * q - Polynomial.C a
  have hp0 : p = 0 := poly_eq_zero_of_eval_ne_zero p fun t ht => by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, h t ht, ← hmd, zpow_neg, zpow_natCast]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d ht), one_mul, sub_self]
  have hev : p.eval 0 = 0 := by rw [hp0, Polynomial.eval_zero]
  simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, zero_pow hd_pos.ne', zero_mul, zero_sub,
    neg_eq_zero] at hev
  exact ha hev

/-- Product of integer powers of a nonzero field element equals the power of the sum. -/
private lemma prod_zpow_eq_zpow_sum {ι : Type u} {k : Type v} [Field k]
    (s : Finset ι) (c : k) (hc : c ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, c ^ (f i) = c ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hc, ih]

/-! ### Section 2: Part (1) — King's balance and `σ`-semistability -/

/-- Construct a `GL(n, k)` element from a nonzero-entry diagonal vector with explicit inverse. -/
private def glDiagonal {n : ℕ} {k : Type v} [Field k]
    (d : Fin n → k) (hd : ∀ i, d i ≠ 0) : Matrix.GeneralLinearGroup (Fin n) k :=
  Units.mk (Matrix.diagonal d) (Matrix.diagonal (fun i => (d i)⁻¹))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [mul_inv_cancel₀ (hd i)]
      · simp [hij])
    (by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [inv_mul_cancel₀ (hd i)]
      · simp [hij])

/-- Every `Submodule k (Fin n → k)` has a `GL(n, k)` change-of-basis matrix whose first
`finrank W` columns lie in `W`, and whose remaining columns lie in a complement of `W`. -/
private lemma exists_adapted_gl {n : ℕ} {k : Type v} [Field k]
    (W : Submodule k (Fin n → k)) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) k,
      (∀ j : Fin n, j.val < Module.finrank k W → P.val.mulVec (Pi.single j 1) ∈ W) ∧
      (∀ w : Fin n → k, P.val.mulVec w ∈ W →
        ∀ i : Fin n, Module.finrank k W ≤ i.val → w i = 0) := by
  classical
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let eSpace : (W × U) ≃ₗ[k] (Fin n → k) := Submodule.prodEquivOfIsCompl W U hWU
  have hsum : Module.finrank k W + Module.finrank k U = n := by
    rw [← Module.finrank_prod, LinearEquiv.finrank_eq eSpace, Module.finrank_fin_fun]
  let bW : Module.Basis (Fin (Module.finrank k W)) k W := Module.finBasis k W
  let bU : Module.Basis (Fin (Module.finrank k U)) k U := Module.finBasis k U
  let eIdx : Fin (Module.finrank k W) ⊕ Fin (Module.finrank k U) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hsum)
  let bProd : Module.Basis (Fin (Module.finrank k W) ⊕ Fin (Module.finrank k U)) k (W × U) :=
    bW.prod bU
  let b : Module.Basis (Fin n) k (Fin n → k) := (bProd.map eSpace).reindex eIdx
  let Pmat : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => b j i
  have hPmul_mat : ∀ w : Fin n → k, Pmat.mulVec w = ∑ j : Fin n, w j • b j := by
    intro w
    ext i
    simp [Pmat, Matrix.mulVec, dotProduct, mul_comm]
  have hPdet : Pmat.det ≠ 0 := by
    intro hdet
    obtain ⟨w, hw0, hmw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [hPmul_mat] at hmw
    have hli : ∀ j : Fin n, w j = 0 := by
      have hrepr := congrArg b.repr hmw
      rw [map_zero, map_sum] at hrepr
      intro j
      have hj := congrArg (fun f => f j) hrepr
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply, map_smul,
        Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul] at hj
      rw [Finset.sum_eq_single j] at hj
      · simpa [Finsupp.single_eq_same] using hj
      · intro l _ hlj
        simp [Finsupp.single_eq_of_ne (Ne.symm hlj)]
      · intro h; exact absurd (Finset.mem_univ j) h
    exact hw0 (funext hli)
  let P : Matrix.GeneralLinearGroup (Fin n) k :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPdet
  have hPmul : ∀ w : Fin n → k, P.val.mulVec w = ∑ j : Fin n, w j • b j := hPmul_mat
  have hbj_lt : ∀ j : Fin n, (hj : j.val < Module.finrank k W) → b j ∈ W := by
    intro j hj
    have hpre : eIdx.symm j = Sum.inl ⟨j.val, hj⟩ := by
      apply eIdx.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [eIdx, finSumFinEquiv_apply_left]
    simp only [b, Module.Basis.reindex_apply, hpre, Module.Basis.map_apply, bProd,
      Module.Basis.prod_apply, LinearMap.coe_inl]
    change (bW ⟨j.val, hj⟩ : Fin n → k) + (0 : Fin n → k) ∈ W
    rw [add_zero]
    exact (bW ⟨j.val, hj⟩).2
  have hbj_ge : ∀ j : Fin n, (hj : Module.finrank k W ≤ j.val) → b j ∈ U := by
    intro j hj
    have hjU : j.val - Module.finrank k W < Module.finrank k U := by omega
    have hpre : eIdx.symm j = Sum.inr ⟨j.val - Module.finrank k W, hjU⟩ := by
      apply eIdx.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp only [eIdx, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd]
      omega
    simp only [b, Module.Basis.reindex_apply, hpre, Module.Basis.map_apply, bProd,
      Module.Basis.prod_apply, LinearMap.coe_inr]
    change (0 : Fin n → k) + (bU ⟨j.val - Module.finrank k W, hjU⟩ : Fin n → k) ∈ U
    rw [zero_add]
    exact (bU ⟨j.val - Module.finrank k W, hjU⟩).2
  refine ⟨P, ?_, ?_⟩
  · intro j hj
    rw [hPmul]
    have hsum1 : (∑ i : Fin n, (Pi.single j (1 : k) : Fin n → k) i • b i) = b j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum1]
    exact hbj_lt j hj
  · intro w hw i hi
    rw [hPmul] at hw
    let sW : Fin n → k := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < Module.finrank k W),
      w j • b j
    let sU : Fin n → k := ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < Module.finrank k W),
      w j • b j
    have hsplit : ∑ j : Fin n, w j • b j = sW + sU :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n => j.val < Module.finrank k W) (fun j => w j • b j)).symm
    have hsW : sW ∈ W := Submodule.sum_mem W fun j hj =>
      W.smul_mem (w j) (hbj_lt j (Finset.mem_filter.mp hj).2)
    have hsU : sU ∈ U := Submodule.sum_mem U fun j hj =>
      U.smul_mem (w j) (hbj_ge j (not_lt.mp (Finset.mem_filter.mp hj).2))
    have hsU_W : sU ∈ W := by
      have : sU = (sW + sU) - sW := by abel
      rw [this, ← hsplit]
      exact W.sub_mem hw hsW
    have hsU_zero : sU = 0 := by
      have hmem : sU ∈ W ⊓ U := ⟨hsU_W, hsU⟩
      rw [hWU.inf_eq_bot] at hmem
      exact hmem
    have hrepr : b.repr sU i = 0 := by rw [hsU_zero, map_zero]; rfl
    have hrepr_sU : b.repr sU i = w i := by
      simp only [sU, map_sum, Finsupp.finsetSum_apply, map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [Finsupp.single_eq_same]
      · intro j _ hji
        simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
      · intro hi'
        exfalso
        apply hi'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mpr hi⟩
    rw [← hrepr_sU, hrepr]

/-- Part (1): King's balance condition and `σ`-semistability for nonzero semi-invariants. -/
private lemma king_balance_and_semistability
    {V E : Type u} [Fintype V]
    (src dst : E → V) (α : V → ℕ) {k : Type v} [Field k] [Infinite k]
    (σ : V → ℤ) (f : MvPolynomial (RepVar src dst α) k)
    (hf : IsSemiInvariant src dst α σ f)
    (M : RepSpace src dst α k) (hM : evalRep M f ≠ 0) :
    (∑ v : V, σ v * (α v : ℤ) = 0) ∧
    (∀ W : ∀ v : V, Submodule k (Fin (α v) → k),
      IsSubrep M W → 0 ≤ ∑ v : V, σ v * (Module.finrank k (W v) : ℤ)) := by
  constructor
  · apply zpow_eq_one_imp_zero (k := k)
    intro c hc
    let g : GLProd α k := fun v => glDiagonal (fun _ : Fin (α v) => c) (fun _ => hc)
    have hact : glAction g M = M := by
      funext e
      ext i j
      change (Matrix.diagonal (fun _ : Fin (α (dst e)) => c) * M e *
        Matrix.diagonal (fun _ : Fin (α (src e)) => c⁻¹)) i j = M e i j
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc, mul_comm c,
        inv_mul_cancel₀ hc]
    have hsemi := hf g M
    rw [hact] at hsemi
    have hprod : (∏ v : V, (Matrix.det (g v).val) ^ (σ v)) =
        c ^ (∑ v : V, σ v * (α v : ℤ)) := by
      have hterm : ∀ v : V, (Matrix.det (g v).val) ^ (σ v) = c ^ (σ v * (α v : ℤ)) := by
        intro v
        have hdet : Matrix.det (g v).val = c ^ (α v) := by
          change Matrix.det (Matrix.diagonal fun _ : Fin (α v) => c) = c ^ (α v)
          simp [Matrix.det_diagonal]
        rw [hdet, ← zpow_natCast, ← zpow_mul, mul_comm]
      simp_rw [hterm]
      exact prod_zpow_eq_zpow_sum Finset.univ c hc _
    rw [hprod] at hsemi
    have h1 : (c ^ (∑ v : V, σ v * (α v : ℤ)) - 1) * evalRep M f = 0 := by
      rw [sub_mul, one_mul, ← hsemi, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hM)
  · intro W hW
    let β : V → ℕ := fun v => Module.finrank k (W v)
    have hP_ex : ∀ v : V, ∃ P : Matrix.GeneralLinearGroup (Fin (α v)) k,
        (∀ j : Fin (α v), j.val < β v → P.val.mulVec (Pi.single j 1) ∈ W v) ∧
        (∀ w : Fin (α v) → k, P.val.mulVec w ∈ W v →
          ∀ i : Fin (α v), β v ≤ i.val → w i = 0) :=
      fun v => exists_adapted_gl (W v)
    let P : GLProd α k := fun v => Classical.choose (hP_ex v)
    have hP1 : ∀ v (j : Fin (α v)), j.val < β v → (P v).val.mulVec (Pi.single j 1) ∈ W v :=
      fun v => (Classical.choose_spec (hP_ex v)).1
    have hP2 : ∀ v (w : Fin (α v) → k), (P v).val.mulVec w ∈ W v →
        ∀ i : Fin (α v), β v ≤ i.val → w i = 0 :=
      fun v => (Classical.choose_spec (hP_ex v)).2
    let Pinv : GLProd α k := fun v => (P v)⁻¹
    let M' : RepSpace src dst α k := glAction Pinv M
    have hM'ne : evalRep M' f ≠ 0 := by
      rw [hf Pinv M]
      apply mul_ne_zero _ hM
      refine Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero (σ v) ?_
      exact (Matrix.GeneralLinearGroup.det (Pinv v)).ne_zero
    have hupper : ∀ (e : E) (i : Fin (α (dst e))) (j : Fin (α (src e))),
        β (dst e) ≤ i.val → j.val < β (src e) → M' e i j = 0 := by
      intro e i j hi hj
      have hcol : (P (dst e)).val.mulVec ((M' e).mulVec (Pi.single j 1)) ∈ W (dst e) := by
        have hmul : (P (dst e)).val.mulVec ((M' e).mulVec (Pi.single j 1)) =
            (M e).mulVec ((P (src e)).val.mulVec (Pi.single j 1)) := by
          simp only [M', glAction, Pinv, inv_inv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
          have hcancel : (P (dst e)).val * (P (dst e))⁻¹.val = 1 :=
            congrArg Units.val (mul_inv_cancel (P (dst e)))
          rw [hcancel, Matrix.one_mul]
        rw [hmul]
        exact hW e _ (hP1 (src e) j hj)
      have h0 := hP2 (dst e) ((M' e).mulVec (Pi.single j 1)) hcol i hi
      simpa [Matrix.mulVec_single] using h0
    let polyEntry : RepVar src dst α → Polynomial k := fun x =>
      if x.2.1.val < β (dst x.1) ∧ β (src x.1) ≤ x.2.2.val then
        Polynomial.X * Polynomial.C (M' x.1 x.2.1 x.2.2)
      else
        Polynomial.C (M' x.1 x.2.1 x.2.2)
    let q : Polynomial k := MvPolynomial.eval₂ Polynomial.C polyEntry f
    apply poly_zpow_ge_zero q (evalRep M' f) hM'ne
    intro t ht
    let Dt : GLProd α k := fun v =>
      glDiagonal (fun i : Fin (α v) => if i.val < β v then t else 1) (fun i => by
        split_ifs
        · exact ht
        · exact one_ne_zero)
    have heval_q : q.eval t = evalRep (glAction Dt M') f := by
      change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C polyEntry f) =
        MvPolynomial.eval₂ (RingHom.id k) (fun x => glAction Dt M' x.1 x.2.1 x.2.2) f
      rw [MvPolynomial.hom_eval₂]
      have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by
        ext x
        simp
      rw [hcomp]
      congr 1
      funext ⟨e, i, j⟩
      change (polyEntry ⟨e, i, j⟩).eval t =
        (Matrix.diagonal (fun r : Fin (α (dst e)) => if r.val < β (dst e) then t else 1) *
          M' e *
          Matrix.diagonal (fun c : Fin (α (src e)) => (if c.val < β (src e) then t else 1)⁻¹)) i j
      simp only [polyEntry, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hi : i.val < β (dst e) <;> by_cases hj : j.val < β (src e)
      · have hge : ¬ β (src e) ≤ j.val := not_le.mpr hj
        simp [hi, hj, hge, mul_comm t, mul_assoc, inv_mul_cancel₀ ht]
      · have hge : β (src e) ≤ j.val := not_lt.mp hj
        simp [hi, hj, hge, mul_comm t]
      · have hz : M' e i j = 0 := hupper e i j (not_lt.mp hi) hj
        simp [hi, hj, hz]
      · simp [hi, hj]
    rw [heval_q, hf Dt M']
    congr 1
    have hdet_Dt : ∀ v : V, (Matrix.det (Dt v).val) ^ (σ v) = t ^ (σ v * (β v : ℤ)) := by
      intro v
      have hdet : Matrix.det (Dt v).val = t ^ (β v) := by
        change Matrix.det (Matrix.diagonal fun i : Fin (α v) => if i.val < β v then t else 1) =
          t ^ (β v)
        rw [Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const]
        congr 1
        have hle : β v ≤ α v := by
          simpa [β, Module.finrank_fin_fun] using Submodule.finrank_le (W v)
        let fEmb : Fin (β v) ↪ Fin (α v) := ⟨fun x => ⟨x.val, lt_of_lt_of_le x.2 hle⟩,
          fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (α v) → ℕ) h)⟩
        have hmap : Finset.univ.filter (fun i : Fin (α v) => i.val < β v) =
            Finset.univ.map fEmb := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, fEmb]
          constructor
          · intro hx
            exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
          · rintro ⟨y, rfl⟩
            exact y.2
        rw [hmap, Finset.card_map, Finset.card_fin]
      rw [hdet, ← zpow_natCast, ← zpow_mul, mul_comm]
    simp_rw [hdet_Dt]
    exact prod_zpow_eq_zpow_sum Finset.univ t ht _

/-! ### Section 3: Part (2) — Schofield's determinantal semi-invariants -/

/-- Evaluation of a polynomial matrix determinant commutes with `evalRep`. -/
private lemma evalRep_det
    {V E : Type u} {n : Type u} [Fintype n] [DecidableEq n]
    (src dst : E → V) (α : V → ℕ) {k : Type v} [CommRing k]
    (M : RepSpace src dst α k)
    (A : Matrix n n (MvPolynomial (RepVar src dst α) k)) :
    evalRep M A.det = (A.map (MvPolynomial.eval fun x => M x.1 x.2.1 x.2.2)).det := by
  unfold evalRep
  rw [RingHom.map_det]
  rfl

/-- Determinant of a dependent block-diagonal matrix `Matrix.blockDiagonal'`. -/
private lemma det_blockDiagonal'
    {o : Type u} [Fintype o] [DecidableEq o]
    {m : o → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {R : Type v} [CommRing R]
    (M : ∀ i : o, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i : o, (M i).det := by
  let e : o ≃ Fin (Fintype.card o) := Fintype.equivFin o
  let b : (Σ i : o, m i) → Fin (Fintype.card o) := fun x => e x.1
  have htri : (Matrix.blockDiagonal' M).BlockTriangular b := by
    intro x y hlt
    have hne : x.1 ≠ y.1 := fun h => ne_of_lt hlt (congrArg e h.symm)
    exact Matrix.blockDiagonal'_apply_ne M x.2 y.2 hne
  rw [htri.det_fintype]
  rw [← Fintype.prod_equiv e (fun i => ((Matrix.blockDiagonal' M).toSquareBlock b (e i)).det)
    (fun j => ((Matrix.blockDiagonal' M).toSquareBlock b j).det) (fun _ => rfl)]
  refine Finset.prod_congr rfl fun i _ => ?_
  let eqv : { x : Σ i' : o, m i' // b x = e i } ≃ m i :=
    { toFun := fun x => (e.injective x.2) ▸ x.1.2
      invFun := fun a => ⟨⟨i, a⟩, rfl⟩
      left_inv := fun ⟨⟨i', a⟩, h⟩ => by
        have hi' : i' = i := e.injective h
        subst hi'
        rfl
      right_inv := fun _ => rfl }
  rw [← Matrix.det_reindex_self eqv]
  congr 1
  ext a c
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def, eqv,
    Matrix.blockDiagonal'_apply_eq]

/-- Entry of the universal Schofield matrix before row reindexing. -/
private noncomputable def schofieldEntry
    {V E : Type u} [DecidableEq V]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [CommRing k]
    (N : RepSpace src dst β k)
    (r' : Σ e : E, Fin (α (dst e)) × Fin (β (src e)))
    (c : Σ v : V, Fin (α v) × Fin (β v)) :
    MvPolynomial (RepVar src dst α) k :=
  (if h1 : src r'.1 = c.1 then
    if r'.2.2 = h1.symm ▸ c.2.2 then MvPolynomial.X ⟨r'.1, r'.2.1, h1.symm ▸ c.2.1⟩ else 0
  else 0) -
  (if h2 : dst r'.1 = c.1 then
    if r'.2.1 = h2.symm ▸ c.2.1 then MvPolynomial.C (N r'.1 (h2.symm ▸ c.2.2) r'.2.2) else 0
  else 0)

/-- Universal Schofield matrix over `MvPolynomial (RepVar src dst α) k`. -/
private noncomputable def schofieldPolyMat
    {V E : Type u} [DecidableEq V]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [CommRing k]
    (N : RepSpace src dst β k)
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v))) :
    Matrix (Σ v : V, Fin (α v) × Fin (β v)) (Σ v : V, Fin (α v) × Fin (β v))
      (MvPolynomial (RepVar src dst α) k) :=
  Matrix.of fun r c => schofieldEntry src dst α β N (eIdx.symm r) c

/-- Evaluated Schofield matrix at a representation `M`. -/
private noncomputable def schofieldEvalMat
    {V E : Type u} [DecidableEq V]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [CommRing k]
    (N : RepSpace src dst β k)
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v)))
    (M : RepSpace src dst α k) :
    Matrix (Σ v : V, Fin (α v) × Fin (β v)) (Σ v : V, Fin (α v) × Fin (β v)) k :=
  (schofieldPolyMat src dst α β N eIdx).map (MvPolynomial.eval fun x => M x.1 x.2.1 x.2.2)

/-- Action of `schofieldEvalMat` at an image row `eIdx ⟨e, i, j⟩`. -/
private lemma schofieldEvalMat_mulVec_eIdx
    {V E : Type u} [Fintype V] [DecidableEq V]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [CommRing k]
    (N : RepSpace src dst β k)
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v)))
    (M : RepSpace src dst α k)
    (φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k)
    (e : E) (i : Fin (α (dst e))) (j : Fin (β (src e))) :
    (schofieldEvalMat src dst α β N eIdx M).mulVec (fun c => φ c.1 c.2.1 c.2.2)
        (eIdx ⟨e, i, j⟩) =
      (M e * φ (src e) - φ (dst e) * N e) i j := by
  simp only [Matrix.mulVec, dotProduct, schofieldEvalMat, Matrix.map_apply, schofieldPolyMat,
    Matrix.of_apply, Equiv.symm_apply_apply]
  simp only [schofieldEntry, map_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single (src e)]
    · rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro q _ hqj
        simp [Ne.symm hqj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro v _ hv
      simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ (src e)) h
  · rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single (dst e)]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mul_apply, mul_comm]
      · intro p _ hpi
        simp [Ne.symm hpi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro v _ hv
      simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ (dst e)) h

/-- Action of `schofieldEvalMat` on a flattened family of matrices `φ`. -/
private lemma schofieldEvalMat_mulVec
    {V E : Type u} [Fintype V] [DecidableEq V]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [CommRing k]
    (N : RepSpace src dst β k)
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v)))
    (M : RepSpace src dst α k)
    (φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k)
    (r : Σ v : V, Fin (α v) × Fin (β v)) :
    (schofieldEvalMat src dst α β N eIdx M).mulVec (fun c => φ c.1 c.2.1 c.2.2) r =
      (M (eIdx.symm r).1 * φ (src (eIdx.symm r).1) -
        φ (dst (eIdx.symm r).1) * N (eIdx.symm r).1) (eIdx.symm r).2.1 (eIdx.symm r).2.2 := by
  have hr : eIdx ⟨(eIdx.symm r).1, (eIdx.symm r).2.1, (eIdx.symm r).2.2⟩ = r :=
    Equiv.apply_symm_apply eIdx r
  have h := schofieldEvalMat_mulVec_eIdx src dst α β N eIdx M φ
    (eIdx.symm r).1 (eIdx.symm r).2.1 (eIdx.symm r).2.2
  rw [hr] at h
  exact h

/-- Reindexing equivalence for the domain block-diagonal matrix. -/
private def colBlockEquiv {V : Type u} (α β : V → ℕ) :
    (Σ x : Σ v : V, Fin (β v), Fin (α x.1)) ≃ (Σ v : V, Fin (α v) × Fin (β v)) :=
  (Equiv.sigmaAssoc (fun (v : V) (_ : Fin (β v)) => Fin (α v))).trans
    (Equiv.sigmaCongrRight fun v =>
      (Equiv.sigmaEquivProd (Fin (β v)) (Fin (α v))).trans
        (Equiv.prodComm (Fin (β v)) (Fin (α v))))

private lemma colBlockEquiv_symm {V : Type u} (α β : V → ℕ)
    (v : V) (p : Fin (α v)) (q : Fin (β v)) :
    (colBlockEquiv α β).symm ⟨v, p, q⟩ = ⟨⟨v, q⟩, p⟩ := rfl

/-- Reindexing equivalence for the codomain block-diagonal matrix. -/
private def rowBlockEquiv {V E : Type u} (src dst : E → V) (α β : V → ℕ)
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v))) :
    (Σ x : Σ e : E, Fin (β (src e)), Fin (α (dst x.1))) ≃
      (Σ v : V, Fin (α v) × Fin (β v)) :=
  ((Equiv.sigmaAssoc (fun (e : E) (_ : Fin (β (src e))) => Fin (α (dst e)))).trans
    (Equiv.sigmaCongrRight fun e =>
      (Equiv.sigmaEquivProd (Fin (β (src e))) (Fin (α (dst e)))).trans
        (Equiv.prodComm (Fin (β (src e))) (Fin (α (dst e)))))).trans eIdx

private lemma rowBlockEquiv_symm {V E : Type u} (src dst : E → V) (α β : V → ℕ)
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v)))
    (e : E) (i : Fin (α (dst e))) (j : Fin (β (src e))) :
    (rowBlockEquiv src dst α β eIdx).symm (eIdx ⟨e, i, j⟩) = ⟨⟨e, j⟩, i⟩ := by
  rw [rowBlockEquiv, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Block-diagonal action of `GL(α)` on the domain index `Σ v, Fin (α v) × Fin (β v)`. -/
private def colBlockMat
    {V : Type u} [DecidableEq V] (α β : V → ℕ) {k : Type v} [CommRing k]
    (g : GLProd α k) :
    Matrix (Σ v : V, Fin (α v) × Fin (β v)) (Σ v : V, Fin (α v) × Fin (β v)) k :=
  Matrix.reindex (colBlockEquiv α β) (colBlockEquiv α β)
    (Matrix.blockDiagonal' (fun x : Σ v : V, Fin (β v) => (g x.1).val))

/-- Block-diagonal action of `GL(α)` on the codomain index `Σ e, Fin (α (dst e)) × Fin (β (src e))`
transported along `eIdx`. -/
private def rowBlockMat
    {V E : Type u} [DecidableEq E] (src dst : E → V) (α β : V → ℕ) {k : Type v} [CommRing k]
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v)))
    (g : GLProd α k) :
    Matrix (Σ v : V, Fin (α v) × Fin (β v)) (Σ v : V, Fin (α v) × Fin (β v)) k :=
  Matrix.reindex (rowBlockEquiv src dst α β eIdx) (rowBlockEquiv src dst α β eIdx)
    (Matrix.blockDiagonal' (fun x : Σ e : E, Fin (β (src e)) => (g (dst x.1)).val))

/-- Action of `colBlockMat g` on a flattened family of matrices `φ`. -/
private lemma colBlockMat_mulVec
    {V : Type u} [Fintype V] [DecidableEq V] (α β : V → ℕ) {k : Type v} [CommRing k]
    (g : GLProd α k) (φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k)
    (c : Σ v : V, Fin (α v) × Fin (β v)) :
    (colBlockMat α β g).mulVec (fun x => φ x.1 x.2.1 x.2.2) c =
      ((g c.1).val * φ c.1) c.2.1 c.2.2 := by
  rcases c with ⟨v, p, q⟩
  simp only [Matrix.mulVec, dotProduct, colBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single v]
  · rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single q]
    · simp only [colBlockEquiv_symm, Matrix.blockDiagonal'_apply_eq]
    · intro q' _ hq'
      have hne : (⟨v, q⟩ : Σ v : V, Fin (β v)) ≠ ⟨v, q'⟩ := by
        intro h
        exact hq' (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
      simp only [colBlockEquiv_symm, Matrix.blockDiagonal'_apply_ne _ _ _ hne, zero_mul]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · intro v' _ hv'
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q' _ => ?_
    have hne : (⟨v, q⟩ : Σ v : V, Fin (β v)) ≠ ⟨v', q'⟩ := by
      intro h
      exact hv' (Sigma.mk.inj_iff.mp h).1.symm
    simp only [colBlockEquiv_symm, Matrix.blockDiagonal'_apply_ne _ _ _ hne, zero_mul]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- Action of `rowBlockMat` on a flattened family of arrow-indexed matrices `ψ`. -/
private lemma rowBlockMat_mulVec
    {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [CommRing k]
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v)))
    (g : GLProd α k)
    (ψ : ∀ e : E, Matrix (Fin (α (dst e))) (Fin (β (src e))) k)
    (r : Σ v : V, Fin (α v) × Fin (β v)) :
    (rowBlockMat src dst α β eIdx g).mulVec
        (fun x => ψ (eIdx.symm x).1 (eIdx.symm x).2.1 (eIdx.symm x).2.2) r =
      ((g (dst (eIdx.symm r).1)).val * ψ (eIdx.symm r).1) (eIdx.symm r).2.1 (eIdx.symm r).2.2 := by
  suffices ∀ r' : Σ e : E, Fin (α (dst e)) × Fin (β (src e)),
      (rowBlockMat src dst α β eIdx g).mulVec
          (fun x => ψ (eIdx.symm x).1 (eIdx.symm x).2.1 (eIdx.symm x).2.2) (eIdx r') =
        ((g (dst r'.1)).val * ψ r'.1) r'.2.1 r'.2.2 by
    simpa only [Equiv.apply_symm_apply] using this (eIdx.symm r)
  have hsym : ∀ x : Σ e : E, Fin (α (dst e)) × Fin (β (src e)),
      ψ (eIdx.symm (eIdx x)).1 (eIdx.symm (eIdx x)).2.1 (eIdx.symm (eIdx x)).2.2 =
        ψ x.1 x.2.1 x.2.2 := fun x => by
    generalize h : eIdx.symm (eIdx x) = y
    rw [Equiv.symm_apply_apply] at h
    subst h
    rfl
  rintro ⟨e, i, j⟩
  simp only [Matrix.mulVec, dotProduct, rowBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp eIdx]
  simp_rw [hsym]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single e]
  · rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [rowBlockEquiv_symm, Matrix.blockDiagonal'_apply_eq]
    · intro j' _ hj'
      have hne : (⟨e, j⟩ : Σ e : E, Fin (β (src e))) ≠ ⟨e, j'⟩ := by
        intro h
        exact hj' (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
      simp only [rowBlockEquiv_symm, Matrix.blockDiagonal'_apply_ne _ _ _ hne, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro e' _ he'
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j' _ => ?_
    have hne : (⟨e, j⟩ : Σ e : E, Fin (β (src e))) ≠ ⟨e', j'⟩ := by
      intro h
      exact he' (Sigma.mk.inj_iff.mp h).1.symm
    simp only [rowBlockEquiv_symm, Matrix.blockDiagonal'_apply_ne _ _ _ hne, zero_mul]
  · intro he; exact absurd (Finset.mem_univ e) he

/-- Determinant of `colBlockMat α β g`. -/
private lemma det_colBlockMat
    {V : Type u} [Fintype V] [DecidableEq V] (α β : V → ℕ) {k : Type v} [CommRing k]
    (g : GLProd α k) :
    (colBlockMat α β g).det = ∏ v : V, (Matrix.det (g v).val) ^ (β v) := by
  simp only [colBlockMat, Matrix.det_reindex_self, det_blockDiagonal', Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact (Finset.prod_const (s := (Finset.univ : Finset (Fin (β v)))) (Matrix.det (g v).val)).trans
    (by rw [Finset.card_univ, Fintype.card_fin])

/-- Determinant of `rowBlockMat src dst α β eIdx g`. -/
private lemma det_rowBlockMat
    {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [CommRing k]
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v)))
    (g : GLProd α k) :
    (rowBlockMat src dst α β eIdx g).det =
      ∏ v : V, (Matrix.det (g v).val) ^ (∑ e : E, if dst e = v then β (src e) else 0) := by
  simp only [rowBlockMat, Matrix.det_reindex_self, det_blockDiagonal', Fintype.prod_sigma]
  have hpow : (∏ e : E, ∏ _ : Fin (β (src e)), (Matrix.det (g (dst e)).val)) =
      ∏ e : E, (Matrix.det (g (dst e)).val) ^ β (src e) :=
    Finset.prod_congr rfl fun e _ =>
      (Finset.prod_const _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  rw [hpow]
  rw [← Finset.prod_fiberwise_of_maps_to (g := dst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h1 : (∏ e ∈ Finset.univ.filter (fun e : E => dst e = v),
      (Matrix.det (g (dst e)).val) ^ β (src e)) =
      ∏ e ∈ Finset.univ.filter (fun e : E => dst e = v),
      (Matrix.det (g v).val) ^ β (src e) :=
    Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  rw [h1, Finset.prod_pow_eq_pow_sum, Finset.sum_filter]

/-- Equivariance of the Schofield matrix under `GL(α)`. -/
private lemma schofield_isSemiInvariant
    {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [Field k]
    (N : RepSpace src dst β k)
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v))) :
    IsSemiInvariant src dst α
      (fun v => (∑ e : E, if dst e = v then (β (src e) : ℤ) else 0) - (β v : ℤ))
      (schofieldPolyMat src dst α β N eIdx).det := by
  intro g M
  rw [evalRep_det src dst α (glAction g M) (schofieldPolyMat src dst α β N eIdx),
    evalRep_det src dst α M (schofieldPolyMat src dst α β N eIdx)]
  change (schofieldEvalMat src dst α β N eIdx (glAction g M)).det =
    (∏ v : V, (Matrix.det (g v).val) ^
      ((∑ e : E, if dst e = v then (β (src e) : ℤ) else 0) - (β v : ℤ))) *
    (schofieldEvalMat src dst α β N eIdx M).det
  let gInv : GLProd α k := fun v => (g v)⁻¹
  have hmat : schofieldEvalMat src dst α β N eIdx (glAction g M) =
      rowBlockMat src dst α β eIdx g *
      schofieldEvalMat src dst α β N eIdx M *
      colBlockMat α β gInv := by
    apply Matrix.ext_of_mulVec_single
    intro c₀
    let φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k :=
      fun v => Matrix.of fun p q =>
        (Pi.single c₀ (1 : k) : (Σ v : V, Fin (α v) × Fin (β v)) → k) ⟨v, p, q⟩
    have hvec : (fun c : Σ v : V, Fin (α v) × Fin (β v) => φ c.1 c.2.1 c.2.2) =
        Pi.single c₀ (1 : k) := by
      funext c
      simp [φ]
    ext r
    rw [← hvec]
    rw [schofieldEvalMat_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hcol : (colBlockMat α β gInv).mulVec (fun c => φ c.1 c.2.1 c.2.2) =
        fun c => ((gInv c.1).val * φ c.1) c.2.1 c.2.2 := by
      funext c
      exact colBlockMat_mulVec α β gInv φ c
    rw [hcol]
    have hmid : (schofieldEvalMat src dst α β N eIdx M).mulVec
        (fun c => ((gInv c.1).val * φ c.1) c.2.1 c.2.2) =
        fun x => (M (eIdx.symm x).1 * ((gInv (src (eIdx.symm x).1)).val * φ (src (eIdx.symm x).1)) -
          ((gInv (dst (eIdx.symm x).1)).val * φ (dst (eIdx.symm x).1)) * N (eIdx.symm x).1)
          (eIdx.symm x).2.1 (eIdx.symm x).2.2 := by
      funext x
      exact schofieldEvalMat_mulVec src dst α β N eIdx M (fun v => (gInv v).val * φ v) x
    rw [hmid]
    rw [rowBlockMat_mulVec src dst α β eIdx g
      (fun e => M e * ((gInv (src e)).val * φ (src e)) -
        ((gInv (dst e)).val * φ (dst e)) * N e) r]
    have hcancel : (g (dst (eIdx.symm r).1)).val * (gInv (dst (eIdx.symm r).1)).val = 1 :=
      congrArg Units.val (mul_inv_cancel (g (dst (eIdx.symm r).1)))
    simp only [glAction, gInv, Matrix.mul_sub, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, det_rowBlockMat, det_colBlockMat]
  rw [mul_right_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hdet_ne : Matrix.det (g v).val ≠ 0 := (Matrix.GeneralLinearGroup.det (g v)).ne_zero
  have hdet_inv : Matrix.det (gInv v).val = (Matrix.det (g v).val)⁻¹ := by
    have h1 : Matrix.det (g v).val * Matrix.det (gInv v).val = 1 := by
      rw [← Matrix.det_mul, show (g v).val * (gInv v).val = 1 from
        congrArg Units.val (mul_inv_cancel (g v)), Matrix.det_one]
    exact eq_inv_of_mul_eq_one_right h1
  rw [hdet_inv, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
    ← zpow_add₀ hdet_ne, sub_eq_add_neg]
  congr 1
  push_cast
  rfl

/-- Nonvanishing of the Schofield determinant detects `Hom_Q(N, M) = 0`. -/
private lemma schofield_detects_hom
    {V E : Type u} [Fintype V] [DecidableEq V]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [Field k]
    (N : RepSpace src dst β k)
    (eIdx : (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
            (Σ v : V, Fin (α v) × Fin (β v)))
    (M : RepSpace src dst α k) :
    evalRep M (schofieldPolyMat src dst α β N eIdx).det ≠ 0 ↔
      (∀ φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k,
        IsQuiverHom N M φ → φ = 0) := by
  rw [evalRep_det src dst α M (schofieldPolyMat src dst α β N eIdx)]
  change (schofieldEvalMat src dst α β N eIdx M).det ≠ 0 ↔ _
  have hiff : (schofieldEvalMat src dst α β N eIdx M).det ≠ 0 ↔
      ∀ w : (Σ v : V, Fin (α v) × Fin (β v)) → k,
        (schofieldEvalMat src dst α β N eIdx M).mulVec w = 0 → w = 0 := by
    constructor
    · intro hdet w hw
      have hunit : IsUnit (schofieldEvalMat src dst α β N eIdx M) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
      obtain ⟨u, hu⟩ := hunit
      have h1 : u⁻¹.val.mulVec ((schofieldEvalMat src dst α β N eIdx M).mulVec w) = 0 := by
        rw [hw, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← hu, show u⁻¹.val * u.val = 1 from
        congrArg Units.val (inv_mul_cancel u), Matrix.one_mulVec] at h1
      exact h1
    · intro hinj
      by_contra hdet
      obtain ⟨w, hw0, hmw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      exact hw0 (hinj w hmw)
  rw [hiff]
  constructor
  · intro hinj φ hφ
    have hmw : (schofieldEvalMat src dst α β N eIdx M).mulVec
        (fun c => φ c.1 c.2.1 c.2.2) = 0 := by
      funext r
      rw [schofieldEvalMat_mulVec, hφ (eIdx.symm r).1, sub_self]
      rfl
    have hw0 := hinj _ hmw
    funext v
    ext p q
    exact congrFun hw0 ⟨v, p, q⟩
  · intro hhom w hmw
    let φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k :=
      fun v => Matrix.of fun p q => w ⟨v, p, q⟩
    have hφ : IsQuiverHom N M φ := by
      intro e
      ext i j
      have hr := congrFun hmw (eIdx ⟨e, i, j⟩)
      have hmv := schofieldEvalMat_mulVec_eIdx src dst α β N eIdx M φ e i j
      have hvec : (fun c : Σ v : V, Fin (α v) × Fin (β v) => φ c.1 c.2.1 c.2.2) = w := rfl
      rw [hvec, hr] at hmv
      exact sub_eq_zero.mp hmv.symm
    have hφ0 := hhom φ hφ
    funext ⟨v, p, q⟩
    exact congrFun (congrFun (congrFun hφ0 v) p) q

/-- Part (2): Schofield's determinantal semi-invariants detect `Hom_Q(N, M) = 0`. -/
private lemma schofield_semiInvariant
    {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (α β : V → ℕ) {k : Type v} [Field k]
    (hsq : ∑ v : V, α v * β v = ∑ e : E, α (dst e) * β (src e))
    (N : RepSpace src dst β k) :
    ∃ cN : MvPolynomial (RepVar src dst α) k,
      IsSemiInvariant src dst α
        (fun v => (∑ e : E, if dst e = v then (β (src e) : ℤ) else 0) - (β v : ℤ)) cN ∧
      ∀ M : RepSpace src dst α k,
        evalRep M cN ≠ 0 ↔
          (∀ φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k,
            IsQuiverHom N M φ → φ = 0) := by
  let : DecidableEq E := Classical.decEq E
  have hcard : Fintype.card (Σ e : E, Fin (α (dst e)) × Fin (β (src e))) =
      Fintype.card (Σ v : V, Fin (α v) × Fin (β v)) := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, hsq]
  obtain ⟨eIdx⟩ : Nonempty ((Σ e : E, Fin (α (dst e)) × Fin (β (src e))) ≃
      (Σ v : V, Fin (α v) × Fin (β v))) := ⟨Fintype.equivOfCardEq hcard⟩
  exact ⟨(schofieldPolyMat src dst α β N eIdx).det,
    schofield_isSemiInvariant src dst α β N eIdx,
    schofield_detects_hom src dst α β N eIdx⟩

/-! ### Section 4: Part (3) — Sato–Kimura prehomogeneous uniqueness -/

/-- Part (3): A Zariski-dense `GL(α)`-orbit forces every semi-invariant weight space to have
dimension at most `1`. -/
private lemma sato_kimura_uniqueness
    {V E : Type u} [Fintype V] (src dst : E → V) (α : V → ℕ) {k : Type v} [Field k]
    (M₀ : RepSpace src dst α k)
    (hdense : ∀ p : MvPolynomial (RepVar src dst α) k,
      (∀ g : GLProd α k, evalRep (glAction g M₀) p = 0) → p = 0)
    (σ : V → ℤ) (f₁ f₂ : MvPolynomial (RepVar src dst α) k)
    (hf₁ : IsSemiInvariant src dst α σ f₁) (hf₂ : IsSemiInvariant src dst α σ f₂) :
    ∃ c₁ c₂ : k, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      MvPolynomial.C c₁ * f₁ + MvPolynomial.C c₂ * f₂ = 0 := by
  by_cases h1 : evalRep M₀ f₁ = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp only [map_one, one_mul, map_zero, zero_mul, add_zero]
    apply hdense
    intro g
    rw [hf₁ g M₀, h1, mul_zero]
  · refine ⟨evalRep M₀ f₂, -(evalRep M₀ f₁), Or.inr (neg_ne_zero.mpr h1), ?_⟩
    apply hdense
    intro g
    simp only [evalRep, map_add, map_mul, MvPolynomial.eval_C]
    change evalRep M₀ f₂ * evalRep (glAction g M₀) f₁ +
      -(evalRep M₀ f₁) * evalRep (glAction g M₀) f₂ = 0
    rw [hf₁ g M₀, hf₂ g M₀]
    ring

/-! ### Section 5: Part (4) — Polynomial semi-invariant ring `SI(A₂, (n, n)) = k[det]` -/

/-- Evaluation of `detPolyA2 n k` at any representation `M` of `A₂` is `Matrix.det (M ())`. -/
private lemma evalRep_detPolyA2 (n : ℕ) {k : Type v} [CommRing k]
    (M : RepSpace (V := Fin 2) (E := Unit) (fun _ => 0) (fun _ => 1) (fun _ => n) k) :
    evalRep M (detPolyA2 n k) = Matrix.det (M ()) := by
  simp only [evalRep, detPolyA2]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Part (4): Complete determination of `SI(A₂, (n, n)) = k[det]`. -/
private lemma a2_polynomial_semiInvariants
    (n : ℕ) (hn : 0 < n) {k : Type v} [Field k] [Infinite k] :
    let srcA2 : Unit → Fin 2 := fun _ => 0
    let dstA2 : Unit → Fin 2 := fun _ => 1
    let αA2 : Fin 2 → ℕ := fun _ => n
    let σDet : Fin 2 → ℤ := fun v => if v = 1 then 1 else -1
    IsSemiInvariant srcA2 dstA2 αA2 σDet (detPolyA2 n k) ∧
    (∀ M : RepSpace srcA2 dstA2 αA2 k,
      evalRep M (detPolyA2 n k) ≠ 0 ↔ IsUnit (M ())) ∧
    (∀ (σ : Fin 2 → ℤ) (f : MvPolynomial (RepVar srcA2 dstA2 αA2) k),
      IsSemiInvariant srcA2 dstA2 αA2 σ f →
      (σ 0 + σ 1 ≠ 0 ∨ σ 1 < 0 → f = 0) ∧
      (∀ m : ℕ, σ 1 = (m : ℤ) →
        ∃ c : k, f = (MvPolynomial.C c : MvPolynomial (RepVar srcA2 dstA2 αA2) k) *
          (detPolyA2 n k) ^ m)) := by
  let srcA2 : Unit → Fin 2 := fun _ => 0
  let dstA2 : Unit → Fin 2 := fun _ => 1
  let αA2 : Fin 2 → ℕ := fun _ => n
  let σDet : Fin 2 → ℤ := fun v => if v = 1 then 1 else -1
  have hdet_ne : detPolyA2 n k ≠ 0 := by
    intro h0
    have h1 := evalRep_detPolyA2 n (k := k) (fun _ => 1)
    rw [h0] at h1
    simp [evalRep] at h1
  have hfunext : ∀ p : MvPolynomial (RepVar srcA2 dstA2 αA2) k,
      (∀ M : RepSpace srcA2 dstA2 αA2 k, evalRep M p = 0) → p = 0 := by
    intro p hp
    apply MvPolynomial.funext
    intro x
    have hMx := hp (fun _ => Matrix.of fun i j => x ⟨(), i, j⟩)
    simpa [evalRep] using hMx
  refine ⟨?_, ?_, ?_⟩
  · intro g M
    rw [evalRep_detPolyA2, evalRep_detPolyA2]
    simp only [glAction, Matrix.det_mul, Fin.prod_univ_two]
    have hinv : Matrix.det (g 0)⁻¹.val = (Matrix.det (g 0).val)⁻¹ := by
      have h1 : Matrix.det (g 0).val * Matrix.det (g 0)⁻¹.val = 1 := by
        rw [← Matrix.det_mul, show (g 0).val * (g 0)⁻¹.val = 1 from
          congrArg Units.val (mul_inv_cancel (g 0)), Matrix.det_one]
      exact eq_inv_of_mul_eq_one_right h1
    simp only [Fin.isValue, Fin.zero_ne_one, ↓reduceIte, zpow_neg, zpow_one, hinv]
    ring
  · intro M
    rw [evalRep_detPolyA2, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · intro σ f hf
    let M1 : RepSpace srcA2 dstA2 αA2 k := fun _ => 1
    constructor
    · intro hor
      rcases hor with hne | hlt
      · apply hfunext
        intro M
        by_contra hM
        have hbal := (king_balance_and_semistability srcA2 dstA2 αA2 σ f hf M hM).1
        simp only [Fin.sum_univ_two, αA2] at hbal
        have hfac : (σ 0 + σ 1) * (n : ℤ) = 0 := by linarith
        have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
        exact hne ((mul_eq_zero.mp hfac).resolve_right hn0)
      · let d : ℕ := (-σ 1).toNat
        have hd_pos : 0 < d := by omega
        have hsd : -(d : ℤ) = σ 1 := by omega
        by_cases hbal : σ 0 + σ 1 = 0
        · let hpoly : MvPolynomial (RepVar srcA2 dstA2 αA2) k :=
            f * (detPolyA2 n k) ^ d - MvPolynomial.C (evalRep M1 f)
          have hmul0 : hpoly * detPolyA2 n k = 0 := by
            apply hfunext
            intro M
            simp only [evalRep, map_mul, map_sub, map_pow, MvPolynomial.eval_C, hpoly]
            change (evalRep M f * (evalRep M (detPolyA2 n k)) ^ d - evalRep M1 f) *
              evalRep M (detPolyA2 n k) = 0
            by_cases hdetM : Matrix.det (M ()) = 0
            · rw [evalRep_detPolyA2, hdetM, mul_zero]
            · let gM : GLProd αA2 k := fun v =>
                if v = 1 then Matrix.GeneralLinearGroup.mkOfDetNeZero (M ()) hdetM else 1
              have hgM0 : (gM 0).val = 1 := by simp [gM]
              have hgM1 : (gM 1).val = M () := by simp [gM]
              have hactM : glAction gM M1 = M := by
                funext u
                cases u
                simp [glAction, gM, M1, srcA2, dstA2, Matrix.GeneralLinearGroup.mkOfDetNeZero]
              have hsemi := hf gM M1
              rw [hactM] at hsemi
              rw [evalRep_detPolyA2, hsemi]
              simp only [Fin.prod_univ_two, hgM0, hgM1, Matrix.det_one, one_zpow, one_mul,
                ← hsd, zpow_neg, zpow_natCast]
              rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero d hdetM), one_mul, sub_self,
                zero_mul]
          have hh0 : hpoly = 0 := (mul_eq_zero.mp hmul0).resolve_right hdet_ne
          have hzero : evalRep M1 f = 0 := by
            have hev0 := congrArg (evalRep (fun _ => (0 : Matrix (Fin n) (Fin n) k))) hh0
            simp only [hpoly, evalRep, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
              map_zero] at hev0
            have hdet0 : evalRep (fun _ => (0 : Matrix (Fin n) (Fin n) k)) (detPolyA2 n k) = 0 := by
              rw [evalRep_detPolyA2]
              have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
              exact Matrix.det_zero
            change evalRep (fun _ => 0) f *
              (evalRep (fun _ => 0) (detPolyA2 n k)) ^ d - evalRep M1 f = 0 at hev0
            rw [hdet0, zero_pow hd_pos.ne', mul_zero, zero_sub, neg_eq_zero] at hev0
            exact hev0
          have hfpow : f * (detPolyA2 n k) ^ d = 0 := by
            dsimp only [hpoly] at hh0
            rw [hzero, map_zero, sub_zero] at hh0
            exact hh0
          exact (mul_eq_zero.mp hfpow).resolve_right (pow_ne_zero d hdet_ne)
        · apply hfunext
          intro M
          by_contra hM
          have hbal' := (king_balance_and_semistability srcA2 dstA2 αA2 σ f hf M hM).1
          simp only [Fin.sum_univ_two, αA2] at hbal'
          have hfac : (σ 0 + σ 1) * (n : ℤ) = 0 := by linarith
          have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
          exact hbal ((mul_eq_zero.mp hfac).resolve_right hn0)
    · intro m hs1
      refine ⟨evalRep M1 f, ?_⟩
      let hpoly : MvPolynomial (RepVar srcA2 dstA2 αA2) k :=
        f - (MvPolynomial.C (evalRep M1 f) : MvPolynomial (RepVar srcA2 dstA2 αA2) k) *
          (detPolyA2 n k) ^ m
      have hmul0 : hpoly * detPolyA2 n k = 0 := by
        apply hfunext
        intro M
        simp only [hpoly, evalRep, map_mul, map_sub, map_pow, MvPolynomial.eval_C]
        change (evalRep M f - evalRep M1 f * (evalRep M (detPolyA2 n k)) ^ m) *
          evalRep M (detPolyA2 n k) = 0
        by_cases hdetM : Matrix.det (M ()) = 0
        · rw [evalRep_detPolyA2, hdetM, mul_zero]
        · let gM : GLProd αA2 k := fun v =>
            if v = 1 then Matrix.GeneralLinearGroup.mkOfDetNeZero (M ()) hdetM else 1
          have hgM0 : (gM 0).val = 1 := by simp [gM]
          have hgM1 : (gM 1).val = M () := by simp [gM]
          have hactM : glAction gM M1 = M := by
            funext u
            cases u
            simp [glAction, gM, M1, srcA2, dstA2, Matrix.GeneralLinearGroup.mkOfDetNeZero]
          have hsemi := hf gM M1
          rw [hactM] at hsemi
          rw [evalRep_detPolyA2, hsemi]
          simp only [Fin.prod_univ_two, hgM0, hgM1, Matrix.det_one, one_zpow, one_mul, hs1,
            zpow_natCast]
          ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hdet_ne)

end OMA.P_mo_401685

theorem OMA.solution : type_of% @OMA.S_mo_401685.main :=
  ⟨fun {_ _} _ src dst α {_} _ _ σ f hf M hM =>
      OMA.P_mo_401685.king_balance_and_semistability src dst α σ f hf M hM,
   fun {_ _} _ _ _ src dst α β {_} _ hsq N =>
      OMA.P_mo_401685.schofield_semiInvariant src dst α β hsq N,
   fun {_ _} _ src dst α {_} _ M₀ hdense σ f₁ f₂ hf₁ hf₂ =>
      OMA.P_mo_401685.sato_kimura_uniqueness src dst α M₀ hdense σ f₁ f₂ hf₁ hf₂,
   fun n hn {_} _ _ =>
      OMA.P_mo_401685.a2_polynomial_semiInvariants n hn⟩
