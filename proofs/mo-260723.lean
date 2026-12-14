import OMAStatements.S_mo_260723
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

namespace OMA.P_mo_260723

open OMA.S_mo_260723 MvPolynomial

/-! ### Section 1: Shift, Translation, and Specialization Maps -/

private noncomputable def shiftMap {K : Type*} [Field K] (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => X i + C (i : K))

private noncomputable def unshiftMap {K : Type*} [Field K] (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => X i - C (i : K))

private noncomputable def transMap {K : Type*} [Field K] (n : ℕ) (c : K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => X i + C c)

private noncomputable def centerMap {K : Type*} [Field K] (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => X i - C ((n : K)⁻¹) * ∑ j : Fin n, X j)

private lemma shiftMap_unshiftMap {K : Type*} [Field K] (n : ℕ) (p : MvPolynomial (Fin n) K) :
    shiftMap n (unshiftMap n p) = p := by
  have h : (shiftMap (K := K) n).comp (unshiftMap n) = AlgHom.id K _ := by
    apply algHom_ext
    intro i
    simp [shiftMap, unshiftMap]
  exact AlgHom.congr_fun h p

private lemma unshiftMap_shiftMap {K : Type*} [Field K] (n : ℕ) (p : MvPolynomial (Fin n) K) :
    unshiftMap n (shiftMap n p) = p := by
  have h : (unshiftMap (K := K) n).comp (shiftMap n) = AlgHom.id K _ := by
    apply algHom_ext
    intro i
    simp [shiftMap, unshiftMap]
  exact AlgHom.congr_fun h p

private lemma transMap_comp_transMap {K : Type*} [Field K] (n : ℕ) (c d : K)
    (p : MvPolynomial (Fin n) K) :
    transMap n c (transMap n d p) = transMap n (c + d) p := by
  have h : (transMap (K := K) n c).comp (transMap n d) = transMap n (c + d) := by
    apply algHom_ext
    intro i
    simp [transMap, add_assoc]
  exact AlgHom.congr_fun h p

private lemma transMap_zero {K : Type*} [Field K] (n : ℕ) (p : MvPolynomial (Fin n) K) :
    transMap n 0 p = p := by
  have h : transMap (K := K) n 0 = AlgHom.id K _ := by
    apply algHom_ext
    intro i
    simp [transMap]
  exact AlgHom.congr_fun h p

private lemma transMap_shiftMap_comm {K : Type*} [Field K] (n : ℕ) (c : K)
    (p : MvPolynomial (Fin n) K) :
    transMap n c (shiftMap n p) = shiftMap n (transMap n c p) := by
  have h : (transMap (K := K) n c).comp (shiftMap n) = (shiftMap n).comp (transMap n c) := by
    apply algHom_ext
    intro i
    simp [transMap, shiftMap]
    ring
  exact AlgHom.congr_fun h p

private lemma isTranslationInvariant_shiftMap_iff {K : Type*} [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) :
    isTranslationInvariant (shiftMap n p) ↔ isTranslationInvariant p := by
  constructor
  · intro hp c
    have h1 := hp c
    change transMap n c (shiftMap n p) = shiftMap n p at h1
    rw [transMap_shiftMap_comm] at h1
    have h2 := congrArg (unshiftMap n) h1
    simpa [unshiftMap_shiftMap, transMap] using h2
  · intro hp c
    change transMap n c (shiftMap n p) = shiftMap n p
    rw [transMap_shiftMap_comm]
    exact congrArg (shiftMap n) (hp c)

private lemma isSymmetric_transMap {K : Type*} [Field K] {n : ℕ} (c : K)
    {p : MvPolynomial (Fin n) K} (hp : p.IsSymmetric) :
    (transMap n c p).IsSymmetric := by
  intro σ
  have hcomm : (rename σ).comp (transMap (K := K) n c) = (transMap n c).comp (rename σ) := by
    apply algHom_ext
    intro i
    simp [transMap]
  calc
    rename σ (transMap n c p) = transMap n c (rename σ p) := AlgHom.congr_fun hcomm p
    _ = transMap n c p := by rw [hp σ]

private lemma eval_aeval_eq {K : Type*} [Field K] {σ τ : Type*}
    (f : σ → MvPolynomial τ K) (v : τ → K) (p : MvPolynomial σ K) :
    eval v (aeval f p) = eval (fun i => eval v (f i)) p := by
  rw [← aeval_eq_eval, ← aeval_eq_eval]
  have h : (aeval v).comp (aeval f) = aeval (fun i => aeval v (f i)) := by
    apply algHom_ext
    intro i
    simp
  exact AlgHom.congr_fun h p

/-! ### Section 2: Elementary Symmetric Polynomials Under Specialization -/

private lemma esymm_one_eq_sum {K : Type*} [Field K] (n : ℕ) :
    esymm (Fin n) K 1 = ∑ j : Fin n, X j := by
  rw [esymm, Finset.powersetCard_one, Finset.sum_map]
  simp

private lemma aeval_snoc_zero_esymm {K : Type*} [Field K] {α : Type*} [CommSemiring α]
    [Algebra K α] (n k : ℕ) (v : Fin n → α) :
    aeval (Fin.snoc v (0 : α)) (esymm (Fin (n + 1)) K k) =
      aeval v (esymm (Fin n) K k) := by
  symm
  simp only [esymm, map_sum, map_prod, aeval_X]
  refine Finset.sum_bij_ne_zero (fun t _ _ => t.image Fin.castSucc) ?_ ?_ ?_ ?_
  · intro t ht _
    rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n), ht.2]⟩
  · intro t1 _ _ t2 _ _ himg
    ext i
    have hmem : i.castSucc ∈ t1.image Fin.castSucc ↔ i.castSucc ∈ t2.image Fin.castSucc := by
      rw [himg]
    simpa [Fin.castSucc_injective n] using hmem
  · intro s hs hne
    have hnotlast : Fin.last n ∉ s := fun hmem =>
      hne (Finset.prod_eq_zero hmem (by simp))
    let t : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ s)
    have himg : t.image Fin.castSucc = s := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [hnotlast, Fin.castSucc_ne_last]
      · intro i
        simp [t]
    have ht_card : t.card = k := by
      rw [Finset.mem_powersetCard] at hs
      have := Finset.card_image_of_injective t (Fin.castSucc_injective n)
      rw [himg, hs.2] at this
      exact this.symm
    refine ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht_card⟩, ?_, himg⟩
    intro hzero
    apply hne
    rw [← himg, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
    simpa using hzero
  · intro t _ _
    rw [Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
    simp

private lemma aeval_snoc_zero_esymm_top {K : Type*} [Field K] {α : Type*} [CommSemiring α]
    [Algebra K α] (n : ℕ) (v : Fin n → α) :
    aeval (Fin.snoc v (0 : α)) (esymm (Fin (n + 1)) K (n + 1)) = 0 := by
  rw [aeval_snoc_zero_esymm, esymm, Finset.powersetCard_eq_empty.mpr (by simp),
    Finset.sum_empty, map_zero]

/-! ### Section 3: Part (1) — Surjectivity of Constant Specialization for `gl_n` -/

private theorem part1_gl_surjective {K : Type*} [Field K] (n : ℕ) (a : K)
    (g : MvPolynomial (Fin n) K) (hg : isShiftedSymmetric g) :
    ∃ f : MvPolynomial (Fin (n + 1)) K, isShiftedSymmetric f ∧ constSpec n a f = g := by
  let b : K := a - (n : K)
  let G : MvPolynomial (Fin n) K := shiftMap n g
  have hG : G.IsSymmetric := hg
  let G1 : MvPolynomial (Fin n) K := transMap n b G
  have hG1 : G1.IsSymmetric := isSymmetric_transMap b hG
  obtain ⟨P, hP⟩ := (esymmAlgHom_fin_bijective K n).2 ⟨G1, hG1⟩
  have hPval : aeval (fun i : Fin n => esymm (Fin n) K (i + 1)) P = G1 := by
    have h := congrArg Subtype.val hP
    rwa [esymmAlgHom_apply] at h
  let F1 : MvPolynomial (Fin (n + 1)) K :=
    aeval (fun i : Fin n => esymm (Fin (n + 1)) K (i + 1)) P
  have hF1 : F1.IsSymmetric := by
    have hmem : F1 = (esymmAlgHom (Fin (n + 1)) K n P).val := (esymmAlgHom_apply _).symm
    rw [hmem]
    exact (esymmAlgHom (Fin (n + 1)) K n P).2
  let F : MvPolynomial (Fin (n + 1)) K := transMap (n + 1) (-b) F1
  have hF : F.IsSymmetric := isSymmetric_transMap (-b) hF1
  let f : MvPolynomial (Fin (n + 1)) K := unshiftMap (n + 1) F
  refine ⟨f, ?_, ?_⟩
  · change (shiftMap (n + 1) (unshiftMap (n + 1) F)).IsSymmetric
    rw [shiftMap_unshiftMap]
    exact hF
  · apply (show Function.Injective (shiftMap (K := K) n) from
      Function.LeftInverse.injective (unshiftMap_shiftMap n))
    have h1 : (shiftMap (K := K) n).comp ((constSpec n a).comp (unshiftMap (n + 1))) =
        aeval (Fin.snoc (fun i : Fin n => X i) (C b)) := by
      apply algHom_ext
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [shiftMap, constSpec, unshiftMap, b]
      · intro i
        simp [shiftMap, constSpec, unshiftMap]
    have h2 : (aeval (Fin.snoc (fun i : Fin n => X i) (C b))).comp (transMap (n + 1) (-b)) =
        (transMap n (-b)).comp (aeval (Fin.snoc (fun i : Fin n => X i) (0 : MvPolynomial (Fin n) K))) := by
      apply algHom_ext
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [transMap]
      · intro i
        simp [transMap]
    have h3 : (aeval (Fin.snoc (fun i : Fin n => X i) (0 : MvPolynomial (Fin n) K))).comp
        (aeval (fun i : Fin n => esymm (Fin (n + 1)) K (i + 1))) =
        aeval (fun i : Fin n => esymm (Fin n) K (i + 1)) := by
      apply algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X]
      rw [aeval_snoc_zero_esymm]
      exact AlgHom.congr_fun (show aeval (X : Fin n → MvPolynomial (Fin n) K) = AlgHom.id K _ by
        apply algHom_ext; intro j; simp) (esymm (Fin n) K (i + 1))
    have h3P : aeval (Fin.snoc (fun i : Fin n => X i) (0 : MvPolynomial (Fin n) K)) F1 =
        aeval (fun i : Fin n => esymm (Fin n) K (i + 1)) P :=
      AlgHom.congr_fun h3 P
    calc
      shiftMap n (constSpec n a f)
          = aeval (Fin.snoc (fun i : Fin n => X i) (C b)) F := AlgHom.congr_fun h1 F
      _ = transMap n (-b) (aeval (Fin.snoc (fun i : Fin n => X i) (0 : MvPolynomial (Fin n) K)) F1) :=
          AlgHom.congr_fun h2 F1
      _ = transMap n (-b) (aeval (fun i : Fin n => esymm (Fin n) K (i + 1)) P) :=
          congrArg (transMap n (-b)) h3P
      _ = transMap n (-b) (transMap n b G) := by rw [hPval]
      _ = transMap n (-b + b) G := transMap_comp_transMap n (-b) b G
      _ = G := by rw [neg_add_cancel, transMap_zero]

/-! ### Section 4: Part (2) — Obstruction to Constant-Specialization Coherence for `sl_n` -/

private lemma eval_trans_eq {K : Type*} [Field K] {n : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : isTranslationInvariant f) (v : Fin n → K) (c : K) :
    eval (fun i => v i + c) f = eval v f := by
  have h := congrArg (eval v) (hf c)
  rw [eval_aeval_eq] at h
  simpa using h

private lemma eval_shifted_symm {K : Type*} [Field K] {n : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : isShiftedSymmetric f) (σ : Equiv.Perm (Fin n)) (y : Fin n → K) :
    eval (fun i => y (σ i) + (i : K)) f = eval (fun i => y i + (i : K)) f := by
  have h := congrArg (eval y) (hf σ)
  rw [eval_rename, eval_aeval_eq, eval_aeval_eq] at h
  simpa using h

private lemma eval_constSpec_eq {K : Type*} [Field K] (n : ℕ) (a : K)
    (f : MvPolynomial (Fin (n + 1)) K) (w : Fin n → K) :
    eval w (constSpec n a f) = eval (Fin.snoc (α := fun _ => K) w a) f := by
  rw [constSpec, eval_aeval_eq]
  have harg : (fun j : Fin (n + 1) =>
      eval w (Fin.snoc (α := fun _ => MvPolynomial (Fin n) K) (fun i : Fin n => X i) (C a) j)) =
      Fin.snoc (α := fun _ => K) w a := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last, eval_C]
    · intro i
      simp only [Fin.snoc_castSucc, eval_X]
  exact congrFun (congrArg (fun g => (eval g : MvPolynomial (Fin (n + 1)) K → K)) harg) f

private lemma eval_indep_last {K : Type*} [Field K] (n : ℕ) (a : K)
    (f : MvPolynomial (Fin (n + 1)) K)
    (hf : isTranslationInvariant f) (hg : isTranslationInvariant (constSpec n a f))
    (v : Fin (n + 1) → K) (t : K) :
    eval (Function.update v (Fin.last n) t) f = eval v f := by
  let w : Fin n → K := fun i => v i.castSucc
  have hsnoc : ∀ s : K, Function.update v (Fin.last n) s = Fin.snoc (α := fun _ => K) w s := by
    intro s
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Function.update_self, Fin.snoc_last]
    · intro i
      simp only [Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc, w]
  have hstep : ∀ s : K,
      eval (Fin.snoc (α := fun _ => K) w s) f = eval (Fin.snoc (α := fun _ => K) w a) f := by
    intro s
    let c : K := a - s
    have h2 : (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => K) w s i + c) =
        Fin.snoc (α := fun _ => K) (fun i => w i + c) a := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last, c, add_sub_cancel]
      · intro i
        simp only [Fin.snoc_castSucc]
    have h2' : eval (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => K) w s i + c) f =
        eval (Fin.snoc (α := fun _ => K) (fun i => w i + c) a) f :=
      congrFun (congrArg (fun g => (eval g : MvPolynomial (Fin (n + 1)) K → K)) h2) f
    calc
      eval (Fin.snoc (α := fun _ => K) w s) f
          = eval (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => K) w s i + c) f :=
            (eval_trans_eq hf (Fin.snoc (α := fun _ => K) w s) c).symm
      _ = eval (Fin.snoc (α := fun _ => K) (fun i => w i + c) a) f := h2'
      _ = eval (fun i => w i + c) (constSpec n a f) := (eval_constSpec_eq n a f _).symm
      _ = eval w (constSpec n a f) := eval_trans_eq hg w c
      _ = eval (Fin.snoc (α := fun _ => K) w a) f := eval_constSpec_eq n a f w
  have ht : eval (Function.update v (Fin.last n) t) f =
      eval (Fin.snoc (α := fun _ => K) w t) f :=
    congrFun (congrArg (fun g => (eval g : MvPolynomial (Fin (n + 1)) K → K)) (hsnoc t)) f
  have hv : eval (Function.update v (Fin.last n) (v (Fin.last n))) f =
      eval (Fin.snoc (α := fun _ => K) w (v (Fin.last n))) f :=
    congrFun (congrArg (fun g => (eval g : MvPolynomial (Fin (n + 1)) K → K)) (hsnoc (v (Fin.last n)))) f
  have hself : Function.update v (Fin.last n) (v (Fin.last n)) = v :=
    Function.update_eq_self (Fin.last n) v
  have hself' : eval (Function.update v (Fin.last n) (v (Fin.last n))) f = eval v f :=
    congrFun (congrArg (fun g => (eval g : MvPolynomial (Fin (n + 1)) K → K)) hself) f
  exact ht.trans ((hstep t).trans ((hstep (v (Fin.last n))).symm.trans (hv.symm.trans hself')))

private theorem part2_sl_obstruction {K : Type*} [Field K] [CharZero K] (n : ℕ) (a : K)
    (f : MvPolynomial (Fin (n + 1)) K) (hf : isSlCenter f) (hg : isSlCenter (constSpec n a f)) :
    ∃ c : K, f = C c := by
  have hindep : ∀ (v : Fin (n + 1) → K) (t : K),
      eval (Function.update v (Fin.last n) t) f = eval v f :=
    eval_indep_last n a f hf.2 hg.2
  have hzero_coord : ∀ (v : Fin (n + 1) → K) (i : Fin n),
      eval (Function.update v i.castSucc 0) f = eval v f := by
    intro v i
    let v1 : Fin (n + 1) → K := Function.update v (Fin.last n) ((n : K) - (i : K))
    let y : Fin (n + 1) → K := fun j => v1 j - (j : K)
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i.castSucc (Fin.last n)
    have hsym := eval_shifted_symm hf.1 σ y
    have hLHS : (fun j => y (σ j) + (j : K)) =
        Function.update (Function.update v i.castSucc 0) (Fin.last n) (v i.castSucc - (i : K) + (n : K)) := by
      ext j
      by_cases hjl : j = Fin.last n
      · subst hjl
        simp only [σ, Equiv.swap_apply_right, y, v1, Function.update_of_ne (Fin.castSucc_ne_last i),
          Function.update_self, Fin.val_castSucc, Fin.val_last]
      · by_cases hji : j = i.castSucc
        · subst hji
          simp only [σ, Equiv.swap_apply_left, y, v1, Function.update_self,
            Function.update_of_ne (Fin.castSucc_ne_last i), Fin.val_last, Fin.val_castSucc]
          ring
        · simp only [σ, Equiv.swap_apply_of_ne_of_ne hji hjl, y, v1,
            Function.update_of_ne hjl, Function.update_of_ne hji, sub_add_cancel]
    have hRHS : (fun j => y j + (j : K)) = v1 := by
      ext j
      simp only [y, sub_add_cancel]
    rw [hLHS, hRHS] at hsym
    calc
      eval (Function.update v i.castSucc 0) f
          = eval (Function.update (Function.update v i.castSucc 0) (Fin.last n)
              (v i.castSucc - (i : K) + (n : K))) f := (hindep _ _).symm
      _ = eval v1 f := hsym
      _ = eval v f := hindep v _
  refine ⟨eval 0 f, ?_⟩
  apply MvPolynomial.funext
  intro v
  rw [eval_C]
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n),
      eval (fun j : Fin (n + 1) => if j.val < k then (0 : K) else v j) f = eval v f := by
    intro k
    induction k with
    | zero =>
        intro _
        have hz : (fun j : Fin (n + 1) => if j.val < 0 then (0 : K) else v j) = v := by
          funext j
          simp
        rw [hz]
    | succ k ih =>
        intro hk
        let ik : Fin n := ⟨k, hk⟩
        let u : Fin (n + 1) → K := fun j => if j.val < k then (0 : K) else v j
        have hupd : (fun j : Fin (n + 1) => if j.val < k + 1 then (0 : K) else v j) =
            Function.update u ik.castSucc 0 := by
          ext j
          by_cases hj : j = ik.castSucc
          · subst hj
            simp [ik]
          · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
            have hlt : (j.val < k + 1) ↔ (j.val < k) := by omega
            simp only [Function.update_of_ne hj, u, hlt]
        rw [hupd, hzero_coord u ik]
        exact ih (Nat.le_of_succ_le hk)
  have hlast_only : eval (Function.update (0 : Fin (n + 1) → K) (Fin.last n) (v (Fin.last n))) f =
      eval v f := by
    have heq : Function.update (0 : Fin (n + 1) → K) (Fin.last n) (v (Fin.last n)) =
        fun j : Fin (n + 1) => if j.val < n then (0 : K) else v j := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i
        simp [Fin.castSucc_ne_last, i.isLt]
    rw [heq]
    exact hprefix n le_rfl
  rw [← hlast_only]
  exact hindep 0 (v (Fin.last n))

/-! ### Section 5: Part (3a) — Exact Polynomial Basis of `Z(sl_n)` -/

private lemma centerMap_isSymmetric {K : Type*} [Field K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.IsSymmetric) :
    (centerMap n p).IsSymmetric := by
  intro σ
  have hsum : rename σ (∑ j : Fin n, (X j : MvPolynomial (Fin n) K)) = ∑ j : Fin n, X j := by
    rw [map_sum]
    simpa [rename_X] using Equiv.sum_comp σ (fun j : Fin n => (X j : MvPolynomial (Fin n) K))
  have hcomm : (rename σ).comp (centerMap (K := K) n) = (centerMap n).comp (rename σ) := by
    apply algHom_ext
    intro i
    simp [centerMap, hsum]
  calc
    rename σ (centerMap n p) = centerMap n (rename σ p) := AlgHom.congr_fun hcomm p
    _ = centerMap n p := by rw [hp σ]

private lemma centerMap_isTranslationInvariant {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (p : MvPolynomial (Fin n) K) :
    isTranslationInvariant (centerMap n p) := by
  intro c
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp : (transMap (K := K) n c).comp (centerMap n) = centerMap n := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply, centerMap, transMap, aeval_X, map_sub, map_mul, aeval_C,
      map_sum, algebraMap_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_add, ← mul_assoc, ← map_natCast C n, ← C_mul, inv_mul_cancel₀ hn0, map_one, one_mul]
    ring
  exact AlgHom.congr_fun hcomp p

private lemma centerMap_eq_self_of_transInv {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : isTranslationInvariant p) :
    centerMap n p = p := by
  apply MvPolynomial.funext
  intro v
  rw [centerMap, eval_aeval_eq]
  have harg : (fun i : Fin n => eval v (X i - C ((n : K)⁻¹) * ∑ j : Fin n, X j)) =
      (fun i : Fin n => v i + (-(n : K)⁻¹ * ∑ j : Fin n, v j)) := by
    ext i
    simp [sub_eq_add_neg]
  rw [harg]
  exact eval_trans_eq hp v (-(n : K)⁻¹ * ∑ j : Fin n, v j)

private lemma shiftMap_centeredShiftedEsymm {K : Type*} [Field K] (n k : ℕ) :
    shiftMap n (centeredShiftedEsymm (K := K) n k) = centerMap n (esymm (Fin n) K k) := by
  have hdef : centeredShiftedEsymm (K := K) n k = unshiftMap n (centerMap n (esymm (Fin n) K k)) := by
    have hc : (unshiftMap (K := K) n).comp (centerMap n) =
        aeval (fun i : Fin n => (X i - C (i : K)) - C ((n : K)⁻¹) * ∑ j : Fin n, (X j - C (j : K))) := by
      apply algHom_ext
      intro i
      simp [unshiftMap, centerMap]
    exact (AlgHom.congr_fun hc (esymm (Fin n) K k)).symm
  rw [hdef, shiftMap_unshiftMap]

private lemma centerMap_esymm_one {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    centerMap n (esymm (Fin n) K 1) = 0 := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [esymm_one_eq_sum, map_sum]
  simp only [centerMap, aeval_X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← map_natCast C n, ← C_mul, mul_inv_cancel₀ hn0, map_one, one_mul, sub_self]

private lemma centerMap_sub_self_dvd_esymm_one {K : Type*} [Field K] (n : ℕ)
    (p : MvPolynomial (Fin n) K) :
    ∃ q : MvPolynomial (Fin n) K, centerMap n p - p = esymm (Fin n) K 1 * q := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      refine ⟨0, ?_⟩
      simp [centerMap]
  | add p1 p2 ih1 ih2 =>
      rcases ih1 with ⟨q1, hq1⟩
      rcases ih2 with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      rw [map_add, mul_add, ← hq1, ← hq2]
      ring
  | mul_X p i ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨q * centerMap n (X i) - p * C ((n : K)⁻¹), ?_⟩
      rw [map_mul, esymm_one_eq_sum]
      have hxi : centerMap n (X i) - X i = -(C ((n : K)⁻¹) * ∑ j : Fin n, X j) := by
        simp [centerMap]
      have hq' : centerMap n p - p = (∑ j : Fin n, X j) * q := by
        simpa [esymm_one_eq_sum] using hq
      have hkey : centerMap n p * centerMap n (X i) - p * X i =
          (centerMap n p - p) * centerMap n (X i) + p * (centerMap n (X i) - X i) := by ring
      rw [hkey, hq', hxi]
      ring

private lemma esymm_one_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    esymm (Fin n) K 1 ≠ 0 := by
  intro h
  have h2 := congrArg (coeff (Finsupp.single ⟨0, hn⟩ 1)) h
  rw [esymm_one_eq_sum, coeff_sum, coeff_zero] at h2
  simp only [coeff_X] at h2
  rw [Finset.sum_eq_single ⟨0, hn⟩] at h2
  · simp at h2
  · intro b _ hb
    rw [if_neg]
    intro heq
    exact hb (Finsupp.single_left_injective one_ne_zero heq)
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem part3a_sl_basis {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (slBasisMap (K := K) n) ∧
    ∀ f : MvPolynomial (Fin n) K,
      isSlCenter f ↔ ∃ P : MvPolynomial (Fin (n - 1)) K, slBasisMap n P = f := by
  let Φ : MvPolynomial (Fin (n - 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval (fun k : Fin (n - 1) => centerMap n (esymm (Fin n) K (k.val + 2)))
  have hshiftΦ : (shiftMap (K := K) n).comp (slBasisMap n) = Φ := by
    apply algHom_ext
    intro k
    simp [slBasisMap, Φ, shiftMap_centeredShiftedEsymm]
  have hΦ_inj : Function.Injective Φ := by
    have hbij := esymmAlgHom_fin_bijective K n
    have hex : ∀ k : Fin (n - 1),
        ∃ R : MvPolynomial (Fin n) K,
          (esymmAlgHom (Fin n) K n (X ⟨k.val + 1, by omega⟩ + X ⟨0, hn⟩ * R)).val =
            centerMap n (esymm (Fin n) K (k.val + 2)) := by
      intro k
      obtain ⟨q, hq⟩ := centerMap_sub_self_dvd_esymm_one n (esymm (Fin n) K (k.val + 2))
      have hqsym : q.IsSymmetric := by
        intro σ
        have hmul : esymm (Fin n) K 1 * rename σ q = esymm (Fin n) K 1 * q := by
          calc
            esymm (Fin n) K 1 * rename σ q
                = rename σ (esymm (Fin n) K 1) * rename σ q := by
                  rw [esymm_isSymmetric (Fin n) K 1 σ]
            _ = rename σ (esymm (Fin n) K 1 * q) := (map_mul _ _ _).symm
            _ = rename σ (centerMap n (esymm (Fin n) K (k.val + 2)) - esymm (Fin n) K (k.val + 2)) := by
                  rw [← hq]
            _ = centerMap n (esymm (Fin n) K (k.val + 2)) - esymm (Fin n) K (k.val + 2) := by
                  rw [map_sub, centerMap_isSymmetric (esymm_isSymmetric (Fin n) K (k.val + 2)) σ,
                    esymm_isSymmetric (Fin n) K (k.val + 2) σ]
            _ = esymm (Fin n) K 1 * q := hq
        exact mul_left_cancel₀ (esymm_one_ne_zero hn) hmul
      obtain ⟨R, hR⟩ := hbij.2 ⟨q, hqsym⟩
      refine ⟨R, ?_⟩
      rw [map_add, map_mul]
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, esymmAlgHom_apply, aeval_X]
      rw [← esymmAlgHom_apply, hR]
      change esymm (Fin n) K (k.val + 2) + esymm (Fin n) K 1 * q =
        centerMap n (esymm (Fin n) K (k.val + 2))
      rw [← hq]
      ring
    choose R hR using hex
    let liftMap : MvPolynomial (Fin (n - 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
      aeval (fun k : Fin (n - 1) => X ⟨k.val + 1, by omega⟩ + X ⟨0, hn⟩ * R k)
    have hcomp : ∀ P : MvPolynomial (Fin (n - 1)) K,
        (esymmAlgHom (Fin n) K n (liftMap P)).val = Φ P := by
      intro P
      have halg : (Subalgebra.val _).comp ((esymmAlgHom (Fin n) K n).comp liftMap) = Φ := by
        apply algHom_ext
        intro k
        simp only [AlgHom.comp_apply, Subalgebra.coe_val, liftMap, Φ, aeval_X]
        exact hR k
      exact AlgHom.congr_fun halg P
    let ev0 : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n - 1)) K :=
      aeval (fun j : Fin n =>
        if hj : j.val = 0 then 0 else X ⟨j.val - 1, by omega⟩)
    have hev0 : ev0.comp liftMap = AlgHom.id K _ := by
      apply algHom_ext
      intro k
      simp [ev0, liftMap]
    intro P1 P2 hP
    have h1 : esymmAlgHom (Fin n) K n (liftMap P1) = esymmAlgHom (Fin n) K n (liftMap P2) := by
      apply Subtype.ext
      rw [hcomp P1, hcomp P2, hP]
    have h2 : liftMap P1 = liftMap P2 := hbij.1 h1
    have h3 : ev0 (liftMap P1) = ev0 (liftMap P2) := congrArg ev0 h2
    have hev1 : ev0 (liftMap P1) = P1 := AlgHom.congr_fun hev0 P1
    have hev2 : ev0 (liftMap P2) = P2 := AlgHom.congr_fun hev0 P2
    rw [hev1, hev2] at h3
    exact h3
  constructor
  · intro P1 P2 hP
    apply hΦ_inj
    have h := congrArg (shiftMap n) hP
    simpa [← AlgHom.congr_fun hshiftΦ] using h
  · intro f
    constructor
    · rintro ⟨hfsym, hftrans⟩
      let g : MvPolynomial (Fin n) K := shiftMap n f
      have hgsym : g.IsSymmetric := hfsym
      have hgtrans : isTranslationInvariant g :=
        (isTranslationInvariant_shiftMap_iff f).2 hftrans
      obtain ⟨Q, hQ⟩ := (esymmAlgHom_fin_bijective K n).2 ⟨g, hgsym⟩
      have hQval : aeval (fun i : Fin n => esymm (Fin n) K (i + 1)) Q = g := by
        have h := congrArg Subtype.val hQ
        rwa [esymmAlgHom_apply] at h
      let proj : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n - 1)) K :=
        aeval (fun i : Fin n =>
          if hi : i.val = 0 then 0 else X ⟨i.val - 1, by omega⟩)
      refine ⟨proj Q, ?_⟩
      apply (show Function.Injective (shiftMap (K := K) n) from
        Function.LeftInverse.injective (unshiftMap_shiftMap n))
      rw [show shiftMap n (slBasisMap n (proj Q)) = Φ (proj Q) from AlgHom.congr_fun hshiftΦ (proj Q)]
      have hc : Φ.comp proj =
          (centerMap n).comp (aeval (fun i : Fin n => esymm (Fin n) K (i + 1))) := by
        apply algHom_ext
        intro i
        simp only [AlgHom.comp_apply, proj, aeval_X]
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte, map_zero]
          exact (centerMap_esymm_one hn).symm
        · simp only [hi, ↓reduceDIte, Φ, aeval_X]
          have hi1 : i.val - 1 + 2 = i.val + 1 := by omega
          rw [hi1]
      calc
        Φ (proj Q) = centerMap n (aeval (fun i : Fin n => esymm (Fin n) K (i + 1)) Q) :=
          AlgHom.congr_fun hc Q
        _ = centerMap n g := by rw [hQval]
        _ = g := centerMap_eq_self_of_transInv hgtrans
    · rintro ⟨P, rfl⟩
      have hgen : ∀ k : Fin (n - 1), isSlCenter (centeredShiftedEsymm (K := K) n (k.val + 2)) := by
        intro k
        constructor
        · change (shiftMap n (centeredShiftedEsymm n (k.val + 2))).IsSymmetric
          rw [shiftMap_centeredShiftedEsymm]
          exact centerMap_isSymmetric (esymm_isSymmetric (Fin n) K (k.val + 2))
        · rw [← isTranslationInvariant_shiftMap_iff, shiftMap_centeredShiftedEsymm]
          exact centerMap_isTranslationInvariant hn _
      induction P using MvPolynomial.induction_on with
      | C r =>
          have hCr : slBasisMap (K := K) n (C r) = C r := by
            simp [slBasisMap]
          rw [hCr]
          exact ⟨fun σ => by simp, fun c => by simp⟩
      | add P1 P2 ih1 ih2 =>
          rw [map_add]
          exact ⟨fun σ => by
              change rename σ (aeval (fun i : Fin n => X i + C (i : K)) (slBasisMap n P1 + slBasisMap n P2)) = _
              rw [map_add, map_add, ih1.1 σ, ih2.1 σ],
            fun c => by
              rw [map_add, ih1.2 c, ih2.2 c]⟩
      | mul_X P k ih =>
          rw [map_mul]
          have hxk : slBasisMap (K := K) n (X k) = centeredShiftedEsymm n (k.val + 2) := by
            simp [slBasisMap]
          rw [hxk]
          have hk := hgen k
          exact ⟨fun σ => by
              change rename σ (aeval (fun i : Fin n => X i + C (i : K))
                (slBasisMap n P * centeredShiftedEsymm n (k.val + 2))) = _
              rw [map_mul, map_mul, ih.1 σ, hk.1 σ],
            fun c => by
              rw [map_mul, ih.2 c, hk.2 c]⟩

/-! ### Section 6: Part (3b) — Barycentric Specialization and Exact Coherence -/

private lemma sum_fin_cast {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    2 * (∑ i : Fin n, (i : K)) = (n : K) * ((n : K) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      rw [mul_add, ih]
      ring

private lemma barySpec_centeredShiftedEsymm_aux {K : Type*} [Field K] [CharZero K]
    (n k : ℕ) (hn : 1 ≤ n) :
    barySpec n (centeredShiftedEsymm (K := K) (n + 1) k) =
      aeval (Fin.snoc (fun i : Fin n =>
        (X i - C (i : K)) - C ((n : K)⁻¹) * ∑ j : Fin n, (X j - C (j : K))) 0)
        (esymm (Fin (n + 1)) K k) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : K) ≠ 0 := by norm_num
  let y : Fin n → MvPolynomial (Fin n) K := fun i => X i - C (i : K)
  let ybar : MvPolynomial (Fin n) K := C ((n : K)⁻¹) * ∑ j : Fin n, y j
  have hlast : barySpec n (X (Fin.last n) - C ((n : ℕ) : K)) = ybar := by
    simp only [barySpec, map_sub, aeval_X, aeval_C, algebraMap_eq, Fin.snoc_last]
    have hsum_y : ∑ j : Fin n, y j = (∑ j : Fin n, X j) - C (∑ j : Fin n, (j : K)) := by
      simp [y, Finset.sum_sub_distrib, map_sum]
    rw [show ybar = C ((n : K)⁻¹) * ((∑ j : Fin n, X j) - C (∑ j : Fin n, (j : K))) by
      simp [ybar, hsum_y]]
    rw [mul_sub, ← C_mul]
    have hconst : ((n + 1 : ℕ) : K) / 2 - (n : K) = -((n : K)⁻¹ * ∑ j : Fin n, (j : K)) := by
      have hgauss := sum_fin_cast (K := K) n
      have h1 : (∑ j : Fin n, (j : K)) = (n : K) * ((n : K) - 1) / 2 := by
        rw [eq_div_iff h2, mul_comm, hgauss]
      rw [h1, ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
      apply mul_left_cancel₀ h2
      rw [mul_sub, mul_div_cancel₀ _ h2, mul_neg, mul_div_cancel₀ _ h2]
      push_cast
      ring
    rw [add_sub_assoc, ← map_sub C, hconst, map_neg, sub_eq_add_neg]
  have hsum_bary : barySpec n (∑ j : Fin (n + 1), (X j - C (j : K))) = C ((n + 1 : ℕ) : K) * ybar := by
    rw [Fin.sum_univ_castSucc, map_add, map_sum]
    have hcast : ∑ i : Fin n, barySpec n (X i.castSucc - C ((i.castSucc : ℕ) : K)) = ∑ i : Fin n, y i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [barySpec, y]
    rw [hcast, Fin.val_last, hlast]
    have hny : ∑ i : Fin n, y i = C (n : K) * ybar := by
      simp only [ybar, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hn0, map_one, one_mul]
    rw [hny, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  have hbar_eq : barySpec n (C (((n + 1 : ℕ) : K)⁻¹) * ∑ j : Fin (n + 1), (X j - C (j : K))) = ybar := by
    have hC : barySpec (K := K) n (C (((n + 1 : ℕ) : K)⁻¹)) = C (((n + 1 : ℕ) : K)⁻¹) := by
      simp [barySpec]
    rw [map_mul, hC, hsum_bary, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hn1, map_one, one_mul]
  rw [centeredShiftedEsymm]
  have hcomp : (barySpec (K := K) n).comp
      (aeval (fun i : Fin (n + 1) =>
        (X i - C (i : K)) - C (((n + 1 : ℕ) : K)⁻¹) * ∑ j : Fin (n + 1), (X j - C (j : K)))) =
      aeval (Fin.snoc (fun i : Fin n => y i - ybar) 0) := by
    apply algHom_ext
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [AlgHom.comp_apply, aeval_X, map_sub, Fin.val_last, hlast, hbar_eq, sub_self,
        Fin.snoc_last]
    · intro i
      simp only [AlgHom.comp_apply, aeval_X, map_sub, hbar_eq, Fin.snoc_castSucc]
      simp [barySpec, y]
  exact AlgHom.congr_fun hcomp (esymm (Fin (n + 1)) K k)

private theorem part3b_bary_coherence {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n) :
    (∀ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f → isSlCenter (barySpec n f)) ∧
    (∀ g : MvPolynomial (Fin n) K, isSlCenter g →
      ∃ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f ∧ barySpec n f = g) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ n →
      barySpec n (centeredShiftedEsymm (K := K) (n + 1) k) = centeredShiftedEsymm n k) ∧
    barySpec n (centeredShiftedEsymm (K := K) (n + 1) (n + 1)) = 0 := by
  have hcoh : ∀ k : ℕ, 2 ≤ k → k ≤ n →
      barySpec n (centeredShiftedEsymm (K := K) (n + 1) k) = centeredShiftedEsymm n k := by
    intro k _ _
    rw [barySpec_centeredShiftedEsymm_aux n k hn, aeval_snoc_zero_esymm]
    rfl
  have htop : barySpec n (centeredShiftedEsymm (K := K) (n + 1) (n + 1)) = 0 := by
    rw [barySpec_centeredShiftedEsymm_aux n (n + 1) hn, aeval_snoc_zero_esymm_top]
  have hpres : ∀ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f → isSlCenter (barySpec n f) := by
    intro f hf
    obtain ⟨P, rfl⟩ := ((part3a_sl_basis (K := K) (n + 1) (by omega)).2 f).1 hf
    let Q : MvPolynomial (Fin (n - 1)) K :=
      aeval (fun j : Fin ((n + 1) - 1) =>
        if hj : j.val < n - 1 then X ⟨j.val, hj⟩ else 0) P
    have hcomp : (barySpec (K := K) n).comp (slBasisMap (n + 1)) =
        (slBasisMap n).comp (aeval (fun j : Fin ((n + 1) - 1) =>
          if hj : j.val < n - 1 then X ⟨j.val, hj⟩ else 0)) := by
      apply algHom_ext
      intro j
      simp only [AlgHom.comp_apply, slBasisMap, aeval_X]
      by_cases hj : j.val < n - 1
      · simp only [hj, ↓reduceDIte, aeval_X]
        exact hcoh (j.val + 2) (by omega) (by omega)
      · simp only [hj, ↓reduceDIte, map_zero]
        have hjtop : j.val + 2 = n + 1 := by omega
        rw [hjtop]
        exact htop
    have hQ : slBasisMap n Q = barySpec n (slBasisMap (n + 1) P) :=
      (AlgHom.congr_fun hcomp P).symm
    exact ((part3a_sl_basis (K := K) n hn).2 _).2 ⟨Q, hQ⟩
  have hsurj : ∀ g : MvPolynomial (Fin n) K, isSlCenter g →
      ∃ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f ∧ barySpec n f = g := by
    intro g hg
    obtain ⟨P, rfl⟩ := ((part3a_sl_basis (K := K) n hn).2 g).1 hg
    let emb : Fin (n - 1) → Fin ((n + 1) - 1) := fun j => ⟨j.val, by omega⟩
    let f : MvPolynomial (Fin (n + 1)) K := slBasisMap (n + 1) (rename emb P)
    refine ⟨f, ((part3a_sl_basis (K := K) (n + 1) (by omega)).2 f).2 ⟨rename emb P, rfl⟩, ?_⟩
    have hcomp : (barySpec (K := K) n).comp ((slBasisMap (n + 1)).comp (rename emb)) = slBasisMap n := by
      apply algHom_ext
      intro j
      simp only [AlgHom.comp_apply, rename_X, slBasisMap, aeval_X, emb]
      exact hcoh (j.val + 2) (by omega) (by omega)
    exact AlgHom.congr_fun hcomp P
  exact ⟨hpres, hsurj, hcoh, htop⟩

end OMA.P_mo_260723

theorem OMA.solution : type_of% @OMA.S_mo_260723.main := by
  intro K _ _
  exact ⟨OMA.P_mo_260723.part1_gl_surjective,
    OMA.P_mo_260723.part2_sl_obstruction,
    OMA.P_mo_260723.part3a_sl_basis,
    OMA.P_mo_260723.part3b_bary_coherence⟩
