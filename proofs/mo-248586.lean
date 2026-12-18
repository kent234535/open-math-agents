import OMAStatements.S_mo_248586

/-!
# Proof of MathOverflow 248586: General Density Theorem vs. Closing Lemma

Complete first-principles proof of all four parts of `OMA.S_mo_248586.main`.
-/

namespace OMA.S_mo_248586

/-! ## Part 1: Foundations of Periodic and Nonwandering Sets -/

private theorem periodicSet_subset_nonwanderingSet {M : Type} [TopologicalSpace M] (f : M → M) :
    periodicSet f ⊆ nonwanderingSet f := by
  intro p hp U _ hpU
  rcases hp with ⟨n, hn, hfix⟩
  exact ⟨n, hn, p, hpU, p, hpU, hfix⟩

private theorem isClosed_nonwanderingSet {M : Type} [TopologicalSpace M] (f : M → M) :
    IsClosed (nonwanderingSet f) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  have hnot : ¬ ∀ U : Set M, IsOpen U → p ∈ U → ∃ n : ℕ, 0 < n ∧ (U ∩ f^[n] '' U).Nonempty := hp
  push Not at hnot
  rcases hnot with ⟨U, hUopen, hpU, hUdisj⟩
  refine ⟨U, ?_, hUopen, hpU⟩
  intro q hqU hqnw
  rcases hqnw U hUopen hqU with ⟨n, hn, hne⟩
  exact Set.not_nonempty_empty (hUdisj n hn ▸ hne)

private theorem nonwanderingSet_subset_closure_iff {M : Type} [TopologicalSpace M] (f : M → M) :
    nonwanderingSet f ⊆ closure (periodicSet f) ↔ closure (periodicSet f) = nonwanderingSet f := by
  constructor
  · intro hsub
    exact Set.Subset.antisymm
      (closure_minimal (periodicSet_subset_nonwanderingSet f) (isClosed_nonwanderingSet f))
      hsub
  · intro heq
    rw [heq]

/-! ## Part 2: GDT + Lower Semicontinuity of Ω Implies Closing -/

private theorem iterate_conj {M : Type} [TopologicalSpace M] (g g' : M → M) (h : M ≃ₜ M)
    (hconj : ∀ x, g' (h x) = h (g x)) :
    ∀ (k : ℕ) (x : M), g'^[k] (h x) = h (g^[k] x) := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    simp only [Function.iterate_succ_apply']
    rw [ih x, hconj]

private theorem gdt_lsc_implies_weak_closing {X M : Type} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace M] (eval : X → M → M) (hGDT : SatisfiesGDT eval)
    (f : X) (hLSC : IsOmegaLSC eval f) :
    SatisfiesWeakClosingAt eval f := by
  rcases hGDT with ⟨U, hU, hUsub⟩
  have hDense : Dense (⋂ n, U n) :=
    dense_iInter_of_isOpen_nat (fun n => (hU n).1) (fun n => (hU n).2)
  intro p hp W hW hfW V hV hpV
  rcases hLSC p hp V hV hpV with ⟨W₁, hW₁, hfW₁, hW₁ne⟩
  have hWW₁_open : IsOpen (W ∩ W₁) := hW.inter hW₁
  have hWW₁_ne : (W ∩ W₁).Nonempty := ⟨f, hfW, hfW₁⟩
  rcases hDense.inter_open_nonempty (W ∩ W₁) hWW₁_open hWW₁_ne with ⟨g, ⟨hgW, hgW₁⟩, hgU⟩
  rcases hW₁ne g hgW₁ with ⟨y, hynw, hyV⟩
  have hycl : y ∈ closure (periodicSet (eval g)) := hUsub hgU hynw
  rcases mem_closure_iff.mp hycl V hV hyV with ⟨q, hqV, hqper⟩
  exact ⟨g, hgW, q, hqV, hqper⟩

private theorem gdt_lsc_conj_implies_pointwise_closing {X M : Type} [TopologicalSpace X]
    [BaireSpace X] [TopologicalSpace M] (eval : X → M → M) (hGDT : SatisfiesGDT eval)
    (f : X) (hLSC : IsOmegaLSC eval f) (p : M) (hp : p ∈ nonwanderingSet (eval f))
    (hConj : HasLocalConjugacy eval f p) :
    SatisfiesPointwiseClosingAt eval f p := by
  have hWeak := gdt_lsc_implies_weak_closing eval hGDT f hLSC
  intro W hW hfW
  rcases hConj W hW hfW with ⟨W', hW', hfW', V, hV, hpV, hact⟩
  rcases hWeak p hp W' hW' hfW' V hV hpV with ⟨g, hgW', q, hqV, n, hn, hfix⟩
  rcases hact g hgW' q hqV with ⟨g', hg'W, h, hqp, hconj⟩
  refine ⟨g', hg'W, n, hn, ?_⟩
  rw [← hqp, iterate_conj (eval g) (eval g') h hconj n q, hfix]

/-! ## Part 3: Concrete Smooth Counterexample on S² -/

private theorem mobiusTau_nonneg (t : ℝ) : 0 ≤ mobiusTau t := by
  unfold mobiusTau
  have h1 : 0 < 1 + t ^ 2 := by positivity
  set s := t ^ 2 / (1 + t ^ 2)
  have hs : 0 ≤ s := div_nonneg (sq_nonneg t) (le_of_lt h1)
  have h2 : 0 < 1 + s ^ 2 := by positivity
  exact div_nonneg (by linarith) (le_of_lt h2)

private theorem mobiusTau_lt_one (t : ℝ) : mobiusTau t < 1 := by
  unfold mobiusTau
  have h1 : 0 < 1 + t ^ 2 := by positivity
  set s := t ^ 2 / (1 + t ^ 2) with hs_def
  have hs_lt : s < 1 := by
    rw [hs_def, div_lt_one h1]
    linarith
  have h2 : 0 < 1 + s ^ 2 := by positivity
  rw [div_lt_one h2]
  nlinarith [sq_nonneg (1 - s)]

private theorem mobiusTau_pos {t : ℝ} (ht : t ≠ 0) : 0 < mobiusTau t := by
  unfold mobiusTau
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have h1 : 0 < 1 + t ^ 2 := by positivity
  set s := t ^ 2 / (1 + t ^ 2)
  have hs : 0 < s := div_pos ht2 h1
  have h2 : 0 < 1 + s ^ 2 := by positivity
  exact div_pos (by linarith) h2

private theorem mobiusTau_zero : mobiusTau 0 = 0 := by
  simp [mobiusTau]

private theorem mobiusScale_zero : mobiusScale 0 = 1 := by
  simp [mobiusScale]

private theorem mobius_pyth (t : ℝ) : mobiusScale t ^ 2 + mobiusTau t ^ 2 = 1 := by
  unfold mobiusScale mobiusTau
  set s := t ^ 2 / (1 + t ^ 2)
  have h1s : 1 + s ^ 2 ≠ 0 := by positivity
  field_simp [h1s]
  ring

private theorem sphere_z_bounds (p : UnitSphere) : -1 ≤ p.1.2.2 ∧ p.1.2.2 ≤ 1 := by
  have hp := p.2
  have h1 : p.1.2.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.1]
  constructor <;> nlinarith

private theorem sphere_denom_pos (t : ℝ) (z : ℝ) (hz : z ≤ 1) : 0 < 1 - mobiusTau t * z := by
  have h0 := mobiusTau_nonneg t
  have h1 := mobiusTau_lt_one t
  nlinarith

private theorem sphere_denom_add_pos (t : ℝ) (z : ℝ) (hz : -1 ≤ z) : 0 < 1 + mobiusTau t * z := by
  have h0 := mobiusTau_nonneg t
  have h1 := mobiusTau_lt_one t
  nlinarith

private theorem continuous_mobiusTau : Continuous mobiusTau := by
  unfold mobiusTau
  have hs : Continuous (fun t : ℝ => t ^ 2 / (1 + t ^ 2)) :=
    (continuous_pow 2).div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  exact (continuous_const.mul hs).div (continuous_const.add (hs.pow 2)) (fun t => by positivity)

private theorem continuous_mobiusScale : Continuous mobiusScale := by
  unfold mobiusScale
  have hs : Continuous (fun t : ℝ => t ^ 2 / (1 + t ^ 2)) :=
    (continuous_pow 2).div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  exact (continuous_const.sub (hs.pow 2)).div
    (continuous_const.add (hs.pow 2)) (fun t => by positivity)

private theorem continuous_sphereFamily_joint :
    Continuous (fun p : ℝ × UnitSphere => sphereFamily p.1 p.2) := by
  apply Continuous.subtype_mk
  have htau : Continuous (fun p : ℝ × UnitSphere => mobiusTau p.1) :=
    continuous_mobiusTau.comp continuous_fst
  have hscale : Continuous (fun p : ℝ × UnitSphere => mobiusScale p.1) :=
    continuous_mobiusScale.comp continuous_fst
  have hx : Continuous (fun p : ℝ × UnitSphere => p.2.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hy : Continuous (fun p : ℝ × UnitSphere => p.2.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hz : Continuous (fun p : ℝ × UnitSphere => p.2.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hd : Continuous (fun p : ℝ × UnitSphere => 1 - mobiusTau p.1 * p.2.1.2.2) :=
    continuous_const.sub (htau.mul hz)
  have hd_ne : ∀ p : ℝ × UnitSphere, 1 - mobiusTau p.1 * p.2.1.2.2 ≠ 0 :=
    fun p => ne_of_gt (sphere_denom_pos p.1 p.2.1.2.2 (sphere_z_bounds p.2).2)
  have hfac : Continuous (fun p : ℝ × UnitSphere =>
      mobiusScale p.1 / (1 - mobiusTau p.1 * p.2.1.2.2)) :=
    hscale.div hd hd_ne
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact hfac.mul (((continuous_const.mul hx).sub (continuous_const.mul hy)).div_const 5)
  · exact hfac.mul (((continuous_const.mul hx).add (continuous_const.mul hy)).div_const 5)
  · exact (hz.sub htau).div hd hd_ne

private noncomputable def sphereInvRaw (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let τ := mobiusTau t
  let c := mobiusScale t
  let d := 1 + τ * p.2.2
  (c / d * ((3 * p.1 + 4 * p.2.1) / 5),
   c / d * ((-4 * p.1 + 3 * p.2.1) / 5),
   (p.2.2 + τ) / d)

private noncomputable def sphereInv (t : ℝ) (p : UnitSphere) : UnitSphere :=
  ⟨sphereInvRaw t p.1, by
    have hp := p.2
    have hpyth := mobius_pyth t
    have hd_ne : 1 + mobiusTau t * p.1.2.2 ≠ 0 :=
      ne_of_gt (sphere_denom_add_pos t p.1.2.2 (sphere_z_bounds p).1)
    simp only [sphereInvRaw]
    field_simp [hd_ne]
    nlinarith [hp, hpyth]⟩

private theorem continuous_sphereFamily_at (t : ℝ) : Continuous (sphereFamily t) := by
  apply Continuous.subtype_mk
  have hx : Continuous (fun p : UnitSphere => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hy : Continuous (fun p : UnitSphere => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hz : Continuous (fun p : UnitSphere => p.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hd : Continuous (fun p : UnitSphere => 1 - mobiusTau t * p.1.2.2) :=
    continuous_const.sub (continuous_const.mul hz)
  have hd_ne : ∀ p : UnitSphere, 1 - mobiusTau t * p.1.2.2 ≠ 0 :=
    fun p => ne_of_gt (sphere_denom_pos t p.1.2.2 (sphere_z_bounds p).2)
  have hfac : Continuous (fun p : UnitSphere => mobiusScale t / (1 - mobiusTau t * p.1.2.2)) :=
    continuous_const.div hd hd_ne
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact hfac.mul (((continuous_const.mul hx).sub (continuous_const.mul hy)).div_const 5)
  · exact hfac.mul (((continuous_const.mul hx).add (continuous_const.mul hy)).div_const 5)
  · exact (hz.sub continuous_const).div hd hd_ne

private theorem continuous_sphereInv (t : ℝ) : Continuous (sphereInv t) := by
  apply Continuous.subtype_mk
  have hx : Continuous (fun p : UnitSphere => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hy : Continuous (fun p : UnitSphere => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hz : Continuous (fun p : UnitSphere => p.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hd : Continuous (fun p : UnitSphere => 1 + mobiusTau t * p.1.2.2) :=
    continuous_const.add (continuous_const.mul hz)
  have hd_ne : ∀ p : UnitSphere, 1 + mobiusTau t * p.1.2.2 ≠ 0 :=
    fun p => ne_of_gt (sphere_denom_add_pos t p.1.2.2 (sphere_z_bounds p).1)
  have hfac : Continuous (fun p : UnitSphere => mobiusScale t / (1 + mobiusTau t * p.1.2.2)) :=
    continuous_const.div hd hd_ne
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact hfac.mul (((continuous_const.mul hx).add (continuous_const.mul hy)).div_const 5)
  · exact hfac.mul (((continuous_const.mul hx).add (continuous_const.mul hy)).div_const 5)
  · exact (hz.add continuous_const).div hd hd_ne

private theorem sphereFamily_homeo (t : ℝ) :
    ∃ h : UnitSphere ≃ₜ UnitSphere, ∀ p, h p = sphereFamily t p := by
  refine ⟨{
    toFun := sphereFamily t
    invFun := sphereInv t
    left_inv := fun p => by
      have hpyth := mobius_pyth t
      have hd1 : 1 - mobiusTau t * p.1.2.2 ≠ 0 :=
        ne_of_gt (sphere_denom_pos t p.1.2.2 (sphere_z_bounds p).2)
      have htau_sq : 1 - mobiusTau t ^ 2 ≠ 0 := by
        have := mobiusTau_nonneg t
        have := mobiusTau_lt_one t
        nlinarith
      have hdenom_eq : 1 + mobiusTau t * ((p.1.2.2 - mobiusTau t) / (1 - mobiusTau t * p.1.2.2)) =
          (1 - mobiusTau t ^ 2) / (1 - mobiusTau t * p.1.2.2) := by
        field_simp [hd1]; ring
      have hrel : mobiusScale t ^ 2 = 1 - mobiusTau t ^ 2 := by linarith
      apply Subtype.ext
      simp only [sphereInv, sphereFamily, sphereInvRaw, sphereMapRaw, hdenom_eq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · field_simp [hd1, htau_sq]
        rw [hrel]; ring
      · field_simp [hd1, htau_sq]
        rw [hrel]; ring
      · have hd1' : 1 - p.1.2.2 * mobiusTau t ≠ 0 := by rwa [mul_comm]
        have hnum : (p.1.2.2 - mobiusTau t) / (1 - mobiusTau t * p.1.2.2) + mobiusTau t =
            p.1.2.2 * (1 - mobiusTau t ^ 2) / (1 - mobiusTau t * p.1.2.2) := by
          field_simp [hd1, hd1']; ring
        rw [hnum]
        field_simp [hd1, hd1', htau_sq]
    right_inv := fun p => by
      have hpyth := mobius_pyth t
      have hd1 : 1 + mobiusTau t * p.1.2.2 ≠ 0 :=
        ne_of_gt (sphere_denom_add_pos t p.1.2.2 (sphere_z_bounds p).1)
      have htau_sq : 1 - mobiusTau t ^ 2 ≠ 0 := by
        have := mobiusTau_nonneg t
        have := mobiusTau_lt_one t
        nlinarith
      have hdenom_eq : 1 - mobiusTau t * ((p.1.2.2 + mobiusTau t) / (1 + mobiusTau t * p.1.2.2)) =
          (1 - mobiusTau t ^ 2) / (1 + mobiusTau t * p.1.2.2) := by
        field_simp [hd1]; ring
      have hrel : mobiusScale t ^ 2 = 1 - mobiusTau t ^ 2 := by linarith
      apply Subtype.ext
      simp only [sphereInv, sphereFamily, sphereInvRaw, sphereMapRaw, hdenom_eq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · field_simp [hd1, htau_sq]
        rw [hrel]; ring
      · field_simp [hd1, htau_sq]
        rw [hrel]; ring
      · have hd1' : 1 + p.1.2.2 * mobiusTau t ≠ 0 := by rwa [mul_comm]
        have hnum : (p.1.2.2 + mobiusTau t) / (1 + mobiusTau t * p.1.2.2) - mobiusTau t =
            p.1.2.2 * (1 - mobiusTau t ^ 2) / (1 + mobiusTau t * p.1.2.2) := by
          field_simp [hd1, hd1']; ring
        rw [hnum]
        field_simp [hd1, hd1', htau_sq]
    continuous_toFun := continuous_sphereFamily_at t
    continuous_invFun := continuous_sphereInv t
  }, fun _ => rfl⟩

private theorem sphereFamily_northPole (t : ℝ) : sphereFamily t northPole = northPole := by
  have hd : 1 - mobiusTau t ≠ 0 := by
    have := sphere_denom_pos t 1 le_rfl
    linarith
  apply Subtype.ext
  simp only [sphereFamily, sphereMapRaw, northPole]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · ring
  · rw [mul_one]; exact div_self hd

private theorem sphereFamily_southPole (t : ℝ) : sphereFamily t southPole = southPole := by
  have hd : 1 + mobiusTau t ≠ 0 := by
    have := sphere_denom_pos t (-1) (by norm_num)
    linarith
  apply Subtype.ext
  simp only [sphereFamily, sphereMapRaw, southPole]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · ring
  · rw [mul_neg_one, sub_neg_eq_add]
    have hneg : -1 - mobiusTau t = -(1 + mobiusTau t) := by ring
    rw [hneg, neg_div, div_self hd]

private theorem poles_mem_periodicSet (t : ℝ) :
    ({northPole, southPole} : Set UnitSphere) ⊆ periodicSet (sphereFamily t) := by
  intro p hp
  rcases hp with rfl | rfl
  · exact ⟨1, Nat.one_pos, by simp [sphereFamily_northPole]⟩
  · exact ⟨1, Nat.one_pos, by simp [sphereFamily_southPole]⟩

private noncomputable def mobiusZ (t z : ℝ) : ℝ :=
  (z - mobiusTau t) / (1 - mobiusTau t * z)

private theorem sphereFamily_z (t : ℝ) (p : UnitSphere) :
    (sphereFamily t p).1.2.2 = mobiusZ t p.1.2.2 := rfl

private theorem sphereFamily_iterate_z (t : ℝ) :
    ∀ (n : ℕ) (p : UnitSphere), ((sphereFamily t)^[n] p).1.2.2 = (mobiusZ t)^[n] p.1.2.2 := by
  intro n
  induction n with
  | zero => intro p; rfl
  | succ n ih =>
    intro p
    simp only [Function.iterate_succ_apply']
    rw [sphereFamily_z, ih]

private theorem mobiusZ_le_self (t z : ℝ) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    mobiusZ t z ≤ z := by
  unfold mobiusZ
  have hd : 0 < 1 - mobiusTau t * z := sphere_denom_pos t z hz2
  rw [div_le_iff₀ hd]
  have htau := mobiusTau_nonneg t
  have hsq : 0 ≤ 1 - z ^ 2 := by nlinarith
  nlinarith

private theorem mobiusZ_lt_self {t : ℝ} (ht : t ≠ 0) {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) :
    mobiusZ t z < z := by
  unfold mobiusZ
  have hd : 0 < 1 - mobiusTau t * z := sphere_denom_pos t z (le_of_lt hz2)
  rw [div_lt_iff₀ hd]
  have htau := mobiusTau_pos ht
  have hsq : 0 < 1 - z ^ 2 := by nlinarith
  nlinarith

private theorem mobiusZ_bounds (t : ℝ) {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    -1 ≤ mobiusZ t z ∧ mobiusZ t z ≤ 1 := by
  unfold mobiusZ
  have hd : 0 < 1 - mobiusTau t * z := sphere_denom_pos t z hz2
  have htau0 := mobiusTau_nonneg t
  have htau1 := mobiusTau_lt_one t
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · rw [div_le_iff₀ hd]; nlinarith

private theorem mobiusZ_iterate_le_first (t : ℝ) :
    ∀ (n : ℕ), 0 < n → ∀ (z : ℝ), -1 ≤ z → z ≤ 1 → (mobiusZ t)^[n] z ≤ mobiusZ t z := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ z hz1 hz2
    cases n with
    | zero => exact le_rfl
    | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      have hstep : (mobiusZ t)^[m + 1] z ≤ mobiusZ t z := ih hpos z hz1 hz2
      have hbd : ∀ k : ℕ, -1 ≤ (mobiusZ t)^[k] z ∧ (mobiusZ t)^[k] z ≤ 1 := by
        intro k
        induction k with
        | zero => exact ⟨hz1, hz2⟩
        | succ k ihk =>
          simp only [Function.iterate_succ_apply']
          exact mobiusZ_bounds t ihk.1 ihk.2
      rw [Function.iterate_succ_apply']
      exact le_trans (mobiusZ_le_self t ((mobiusZ t)^[m + 1] z) (hbd (m + 1)).1 (hbd (m + 1)).2) hstep

private theorem sphere_not_poles_z_strict {p : UnitSphere}
    (hN : p ≠ northPole) (hS : p ≠ southPole) :
    -1 < p.1.2.2 ∧ p.1.2.2 < 1 := by
  have hbd := sphere_z_bounds p
  constructor
  · refine lt_of_le_of_ne hbd.1 ?_
    intro heq
    apply hS
    apply Subtype.ext
    have hp := p.2
    have hxy : p.1.1 ^ 2 + p.1.2.1 ^ 2 = 0 := by nlinarith [heq]
    have hx : p.1.1 = 0 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.1]
    have hy : p.1.2.1 = 0 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.1]
    exact Prod.ext hx (Prod.ext hy heq.symm)
  · refine lt_of_le_of_ne hbd.2 ?_
    intro heq
    apply hN
    apply Subtype.ext
    have hp := p.2
    have hxy : p.1.1 ^ 2 + p.1.2.1 ^ 2 = 0 := by nlinarith [heq]
    have hx : p.1.1 = 0 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.1]
    have hy : p.1.2.1 = 0 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.1]
    exact Prod.ext hx (Prod.ext hy heq)

private theorem sphereFamily_nonwandering_ne_zero {t : ℝ} (ht : t ≠ 0) :
    nonwanderingSet (sphereFamily t) = ({northPole, southPole} : Set UnitSphere) ∧
    periodicSet (sphereFamily t) = ({northPole, southPole} : Set UnitSphere) := by
  have hsub_nw : nonwanderingSet (sphereFamily t) ⊆ ({northPole, southPole} : Set UnitSphere) := by
    intro p hp
    by_contra hnot
    have hN : p ≠ northPole := fun h => hnot (Or.inl h)
    have hS : p ≠ southPole := fun h => hnot (Or.inr h)
    rcases sphere_not_poles_z_strict hN hS with ⟨hz1, hz2⟩
    have hlt : mobiusZ t p.1.2.2 < p.1.2.2 := mobiusZ_lt_self ht hz1 hz2
    let a : ℝ := (p.1.2.2 + mobiusZ t p.1.2.2) / 2
    have ha1 : mobiusZ t p.1.2.2 < a := by dsimp only [a]; linarith
    have ha2 : a < p.1.2.2 := by dsimp only [a]; linarith
    let U : Set UnitSphere := {q | a < q.1.2.2 ∧ (sphereFamily t q).1.2.2 < a}
    have hz_cont : Continuous (fun q : UnitSphere => q.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have hfz_cont : Continuous (fun q : UnitSphere => (sphereFamily t q).1.2.2) :=
      hz_cont.comp (continuous_sphereFamily_at t)
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const hz_cont).inter (isOpen_lt hfz_cont continuous_const)
    have hpU : p ∈ U := ⟨ha2, ha1⟩
    rcases hp U hUopen hpU with ⟨n, hn, q, hqU, r, hrU, hrq⟩
    have hqz : q.1.2.2 = (mobiusZ t)^[n] r.1.2.2 := by
      rw [← hrq, sphereFamily_iterate_z]
    have hle : (mobiusZ t)^[n] r.1.2.2 ≤ mobiusZ t r.1.2.2 :=
      mobiusZ_iterate_le_first t n hn r.1.2.2 (sphere_z_bounds r).1 (sphere_z_bounds r).2
    have hlt_a : mobiusZ t r.1.2.2 < a := hrU.2
    linarith [hqU.1]
  have hpoles_per := poles_mem_periodicSet t
  have hper_nw := periodicSet_subset_nonwanderingSet (sphereFamily t)
  exact ⟨Set.Subset.antisymm hsub_nw (hpoles_per.trans hper_nw),
    Set.Subset.antisymm (hper_nw.trans hsub_nw) hpoles_per⟩

private theorem sphereFamily_satisfies_gdt : SatisfiesGDT sphereFamily := by
  refine ⟨fun _ => {t : ℝ | t ≠ 0}, ?_, ?_⟩
  · intro _
    refine ⟨isOpen_ne, ?_⟩
    rw [dense_iff_inter_open]
    intro W hW ⟨x, hxW⟩
    by_cases hx0 : x = 0
    · subst hx0
      rcases Metric.isOpen_iff.mp hW 0 hxW with ⟨ε, hε, hball⟩
      refine ⟨ε / 2, hball ?_, ne_of_gt (by linarith)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    · exact ⟨x, hxW, hx0⟩
  · intro t ht
    have ht0 : t ≠ 0 := Set.mem_iInter.mp ht 0
    have h := sphereFamily_nonwandering_ne_zero ht0
    show nonwanderingSet (sphereFamily t) ⊆ closure (periodicSet (sphereFamily t))
    rw [h.1, ← h.2]
    exact subset_closure

-- Integer recurrence for Pythagorean rotation R = (3/5, -4/5; 4/5, 3/5)
private def rotA : ℕ → ℤ
  | 0 => 1
  | n + 1 => 3 * rotA n - 4 * rotB n
where
  rotB : ℕ → ℤ
    | 0 => 0
    | n + 1 => 4 * rotA n + 3 * rotB n

private theorem rotAB_mod_five : ∀ n : ℕ, 0 < n → rotA n % 5 = 3 ∧ rotA.rotB n % 5 = 4 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    cases n with
    | zero => decide
    | succ m =>
      have h := ih (Nat.succ_pos m)
      change (3 * rotA (m + 1) - 4 * rotA.rotB (m + 1)) % 5 = 3 ∧
        (4 * rotA (m + 1) + 3 * rotA.rotB (m + 1)) % 5 = 4
      omega

private theorem sphereFamily_zero_apply (p : UnitSphere) :
    (sphereFamily 0 p).1 =
      ((3 * p.1.1 - 4 * p.1.2.1) / 5, (4 * p.1.1 + 3 * p.1.2.1) / 5, p.1.2.2) := by
  simp only [sphereFamily, sphereMapRaw, mobiusTau_zero, mobiusScale_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

private theorem sphereFamily_zero_iterate :
    ∀ (n : ℕ) (p : UnitSphere),
      ((sphereFamily 0)^[n] p).1 =
        (((rotA n : ℝ) * p.1.1 - (rotA.rotB n : ℝ) * p.1.2.1) / (5 : ℝ) ^ n,
         ((rotA.rotB n : ℝ) * p.1.1 + (rotA n : ℝ) * p.1.2.1) / (5 : ℝ) ^ n,
         p.1.2.2) := by
  intro n
  induction n with
  | zero =>
    intro p
    simp [rotA, rotA.rotB]
  | succ n ih =>
    intro p
    simp only [Function.iterate_succ_apply']
    rw [sphereFamily_zero_apply, ih p]
    simp only [rotA, rotA.rotB, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    have h5 : (5 : ℝ) ^ n ≠ 0 := by positivity
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> field_simp [h5] <;> ring

private theorem sphereFamily_zero_periodicSet :
    periodicSet (sphereFamily 0) = ({northPole, southPole} : Set UnitSphere) := by
  refine Set.Subset.antisymm ?_ (poles_mem_periodicSet 0)
  intro p ⟨n, hn, hfix⟩
  by_contra hnot
  have hN : p ≠ northPole := fun h => hnot (Or.inl h)
  have hS : p ≠ southPole := fun h => hnot (Or.inr h)
  rcases sphere_not_poles_z_strict hN hS with ⟨hz1, hz2⟩
  have hxy_pos : 0 < p.1.1 ^ 2 + p.1.2.1 ^ 2 := by nlinarith [p.2]
  have hiter := sphereFamily_zero_iterate n p
  rw [hfix] at hiter
  have hx := congrArg Prod.fst hiter
  have hy := congrArg (fun q => q.2.1) hiter
  dsimp only at hx hy
  have h5 : (5 : ℝ) ^ n ≠ 0 := by positivity
  have hx' : (rotA n : ℝ) * p.1.1 - (rotA.rotB n : ℝ) * p.1.2.1 = (5 : ℝ) ^ n * p.1.1 := by
    have := (eq_div_iff h5).mp hx
    linarith
  have hy' : (rotA.rotB n : ℝ) * p.1.1 + (rotA n : ℝ) * p.1.2.1 = (5 : ℝ) ^ n * p.1.2.1 := by
    have := (eq_div_iff h5).mp hy
    linarith
  have hcomb : (((rotA n : ℝ) - (5 : ℝ) ^ n) ^ 2 + (rotA.rotB n : ℝ) ^ 2) *
      (p.1.1 ^ 2 + p.1.2.1 ^ 2) = 0 := by
    have e1 : ((rotA n : ℝ) - (5 : ℝ) ^ n) * p.1.1 - (rotA.rotB n : ℝ) * p.1.2.1 = 0 := by
      linarith
    have e2 : (rotA.rotB n : ℝ) * p.1.1 + ((rotA n : ℝ) - (5 : ℝ) ^ n) * p.1.2.1 = 0 := by
      linarith
    nlinarith [sq_nonneg (((rotA n : ℝ) - (5 : ℝ) ^ n) * p.1.1 - (rotA.rotB n : ℝ) * p.1.2.1),
      sq_nonneg ((rotA.rotB n : ℝ) * p.1.1 + ((rotA n : ℝ) - (5 : ℝ) ^ n) * p.1.2.1)]
  have hBmod : rotA.rotB n % 5 = 4 := (rotAB_mod_five n hn).2
  have hBne : rotA.rotB n ≠ 0 := by omega
  have hBpos : (0 : ℝ) < (rotA.rotB n : ℝ) ^ 2 := by
    have : (rotA.rotB n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hBne
    exact sq_pos_of_ne_zero this
  nlinarith [sq_nonneg ((rotA n : ℝ) - (5 : ℝ) ^ n)]

private theorem sphereFamily_zero_isometry (p q : UnitSphere) :
    ((sphereFamily 0 p).1.1 - (sphereFamily 0 q).1.1) ^ 2 +
      ((sphereFamily 0 p).1.2.1 - (sphereFamily 0 q).1.2.1) ^ 2 =
      (p.1.1 - q.1.1) ^ 2 + (p.1.2.1 - q.1.2.1) ^ 2 := by
  have hp := sphereFamily_zero_apply p
  have hq := sphereFamily_zero_apply q
  have hpx := congrArg Prod.fst hp
  have hpy := congrArg (fun u => u.2.1) hp
  have hqx := congrArg Prod.fst hq
  have hqy := congrArg (fun u => u.2.1) hq
  dsimp only at hpx hpy hqx hqy
  rw [hpx, hpy, hqx, hqy]
  ring

private theorem sphereFamily_zero_iterate_isometry (k : ℕ) (p q : UnitSphere) :
    (((sphereFamily 0)^[k] p).1.1 - ((sphereFamily 0)^[k] q).1.1) ^ 2 +
      (((sphereFamily 0)^[k] p).1.2.1 - ((sphereFamily 0)^[k] q).1.2.1) ^ 2 =
      (p.1.1 - q.1.1) ^ 2 + (p.1.2.1 - q.1.2.1) ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [sphereFamily_zero_isometry, ih]

private theorem fin_pigeonhole {a b : ℕ} (hab : b < a) (f : Fin a → Fin b) :
    ∃ i j : Fin a, i.val < j.val ∧ f i = f j := by
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, heq, hne⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ⟨i, j, hlt, heq⟩
  · exact ⟨j, i, hgt, heq.symm⟩

private theorem abs_lt_of_sq_lt {x ε : ℝ} (hε : 0 < ε) (h : x ^ 2 < ε ^ 2) : |x| < ε := by
  rw [abs_lt]
  constructor <;> nlinarith

private theorem sq_le_sq_of_abs_le {x a : ℝ} (h : |x| ≤ a) : x ^ 2 ≤ a ^ 2 := by
  have := abs_le.mp h
  nlinarith

private theorem sq_lt_sq_of_pos_lt {a b : ℝ} (ha : 0 < a) (h : a < b) : a ^ 2 < b ^ 2 := by
  nlinarith

private theorem nat_div_mod_unique {a₁ b₁ a₂ b₂ m : ℕ}
    (hb₁ : b₁ < m) (hb₂ : b₂ < m) (heq : a₁ * m + b₁ = a₂ * m + b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  exact ⟨ha, by subst ha; omega⟩

private theorem equatorPoint_nonwandering_zero :
    equatorPoint ∈ nonwanderingSet (sphereFamily 0) := by
  intro U hU heqU
  rcases isOpen_induced_iff.mp hU with ⟨W, hW, hWU⟩
  have heqW : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ W := by
    rw [← hWU] at heqU
    exact heqU
  rw [Metric.isOpen_iff] at hW
  rcases hW ((1 : ℝ), (0 : ℝ), (0 : ℝ)) heqW with ⟨ε, hε, hball⟩
  rcases exists_nat_gt (4 / ε) with ⟨N, hN⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos (by norm_num) hε) hN
  have h4N : 4 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hN
    linarith
  let orb : ℕ → UnitSphere := fun k => (sphereFamily 0)^[k] equatorPoint
  have horb_bd : ∀ k : ℕ, -1 ≤ (orb k).1.1 ∧ (orb k).1.1 ≤ 1 ∧
      -1 ≤ (orb k).1.2.1 ∧ (orb k).1.2.1 ≤ 1 := by
    intro k
    have hk := (orb k).2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (orb k).1.1, sq_nonneg (orb k).1.2.1,
      sq_nonneg (orb k).1.2.2]
  let idxX : ℕ → ℕ := fun k => Nat.floor ((N : ℝ) * (((orb k).1.1 + 1) / 2))
  let idxY : ℕ → ℕ := fun k => Nat.floor ((N : ℝ) * (((orb k).1.2.1 + 1) / 2))
  have hidxX_le : ∀ k : ℕ, idxX k ≤ N := by
    intro k
    have hle : (N : ℝ) * (((orb k).1.1 + 1) / 2) ≤ (N : ℝ) := by
      have := (horb_bd k).2.1
      nlinarith
    exact Nat.floor_le_of_le hle
  have hidxY_le : ∀ k : ℕ, idxY k ≤ N := by
    intro k
    have hle : (N : ℝ) * (((orb k).1.2.1 + 1) / 2) ≤ (N : ℝ) := by
      have := (horb_bd k).2.2.2
      nlinarith
    exact Nat.floor_le_of_le hle
  let M : ℕ := (N + 1) * (N + 1)
  let box : Fin (M + 1) → Fin M := fun k =>
    ⟨idxX k.val * (N + 1) + idxY k.val, by
      have hx := hidxX_le k.val
      have hy := hidxY_le k.val
      have h1 : idxX k.val * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right (N + 1) hx
      dsimp only [M]
      nlinarith⟩
  rcases fin_pigeonhole (Nat.lt_succ_self M) box with ⟨i, j, hij, hbox⟩
  have hbox_val : idxX i.val * (N + 1) + idxY i.val = idxX j.val * (N + 1) + idxY j.val :=
    congrArg Fin.val hbox
  have hyi : idxY i.val < N + 1 := Nat.lt_succ_of_le (hidxY_le i.val)
  have hyj : idxY j.val < N + 1 := Nat.lt_succ_of_le (hidxY_le j.val)
  have hXYeq := nat_div_mod_unique hyi hyj hbox_val
  have hXeq : idxX i.val = idxX j.val := hXYeq.1
  have hYeq : idxY i.val = idxY j.val := hXYeq.2
  have hXnonneg : ∀ k : ℕ, 0 ≤ (N : ℝ) * (((orb k).1.1 + 1) / 2) := fun k => by
    have := (horb_bd k).1; nlinarith
  have hYnonneg : ∀ k : ℕ, 0 ≤ (N : ℝ) * (((orb k).1.2.1 + 1) / 2) := fun k => by
    have := (horb_bd k).2.2.1; nlinarith
  have hdx : |((orb j.val).1.1 - (orb i.val).1.1)| ≤ 2 / (N : ℝ) := by
    have h1 := Nat.floor_le (hXnonneg i.val)
    have h2 := Nat.lt_floor_add_one ((N : ℝ) * (((orb i.val).1.1 + 1) / 2))
    have h3 := Nat.floor_le (hXnonneg j.val)
    have h4 := Nat.lt_floor_add_one ((N : ℝ) * (((orb j.val).1.1 + 1) / 2))
    have hcast : (idxX i.val : ℝ) = (idxX j.val : ℝ) := by exact_mod_cast hXeq
    have hbound : |(N : ℝ) * (((orb j.val).1.1 + 1) / 2) -
        (N : ℝ) * (((orb i.val).1.1 + 1) / 2)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hsimp : (N : ℝ) * (((orb j.val).1.1 + 1) / 2) -
        (N : ℝ) * (((orb i.val).1.1 + 1) / 2) =
        ((N : ℝ) / 2) * ((orb j.val).1.1 - (orb i.val).1.1) := by ring
    rw [hsimp, abs_mul, abs_of_pos (by positivity)] at hbound
    rw [le_div_iff₀ hN_pos]
    linarith
  have hdy : |((orb j.val).1.2.1 - (orb i.val).1.2.1)| ≤ 2 / (N : ℝ) := by
    have h1 := Nat.floor_le (hYnonneg i.val)
    have h2 := Nat.lt_floor_add_one ((N : ℝ) * (((orb i.val).1.2.1 + 1) / 2))
    have h3 := Nat.floor_le (hYnonneg j.val)
    have h4 := Nat.lt_floor_add_one ((N : ℝ) * (((orb j.val).1.2.1 + 1) / 2))
    have hcast : (idxY i.val : ℝ) = (idxY j.val : ℝ) := by exact_mod_cast hYeq
    have hbound : |(N : ℝ) * (((orb j.val).1.2.1 + 1) / 2) -
        (N : ℝ) * (((orb i.val).1.2.1 + 1) / 2)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hsimp : (N : ℝ) * (((orb j.val).1.2.1 + 1) / 2) -
        (N : ℝ) * (((orb i.val).1.2.1 + 1) / 2) =
        ((N : ℝ) / 2) * ((orb j.val).1.2.1 - (orb i.val).1.2.1) := by ring
    rw [hsimp, abs_mul, abs_of_pos (by positivity)] at hbound
    rw [le_div_iff₀ hN_pos]
    linarith
  let d : ℕ := j.val - i.val
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hij
  have hjd : i.val + d = j.val := Nat.add_sub_of_le (le_of_lt hij)
  have horb_j : orb j.val = (sphereFamily 0)^[i.val] (orb d) := by
    show (sphereFamily 0)^[j.val] equatorPoint =
      (sphereFamily 0)^[i.val] ((sphereFamily 0)^[d] equatorPoint)
    rw [← Function.iterate_add_apply, hjd]
  have hisom := sphereFamily_zero_iterate_isometry i.val (orb d) equatorPoint
  rw [← horb_j] at hisom
  have hsq_lt : ((orb d).1.1 - 1) ^ 2 + ((orb d).1.2.1 - 0) ^ 2 < ε ^ 2 := by
    have h1 : ((orb j.val).1.1 - (orb i.val).1.1) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 :=
      sq_le_sq_of_abs_le hdx
    have h2 : ((orb j.val).1.2.1 - (orb i.val).1.2.1) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 :=
      sq_le_sq_of_abs_le hdy
    have h3 : 2 * (2 / (N : ℝ)) ^ 2 < (4 / (N : ℝ)) ^ 2 := by
      have hdiff : (4 / (N : ℝ)) ^ 2 - 2 * (2 / (N : ℝ)) ^ 2 = 8 / (N : ℝ) ^ 2 := by ring
      have hpos : (0 : ℝ) < 8 / (N : ℝ) ^ 2 := by positivity
      linarith
    have h4 : (4 / (N : ℝ)) ^ 2 < ε ^ 2 :=
      sq_lt_sq_of_pos_lt (by positivity) h4N
    change ((orb d).1.1 - equatorPoint.1.1) ^ 2 + ((orb d).1.2.1 - equatorPoint.1.2.1) ^ 2 < ε ^ 2
    linarith
  have hz_d : (orb d).1.2.2 = 0 := by
    have h := congrArg (fun q => q.2.2) (sphereFamily_zero_iterate d equatorPoint)
    simpa [orb, equatorPoint] using h
  have hxd_lt : |(orb d).1.1 - 1| < ε :=
    abs_lt_of_sq_lt hε (by linarith [sq_nonneg ((orb d).1.2.1 - 0)])
  have hyd_lt : |(orb d).1.2.1 - 0| < ε :=
    abs_lt_of_sq_lt hε (by linarith [sq_nonneg ((orb d).1.1 - 1)])
  have hball_pt : ∀ q : ℝ × ℝ × ℝ,
      |q.1 - 1| < ε → |q.2.1 - 0| < ε → |q.2.2 - 0| < ε → q ∈ W := by
    intro q hq1 hq2 hq3
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.dist_eq]; exact hq1
    · rw [Real.dist_eq]; exact hq2
    · rw [Real.dist_eq]; exact hq3
  have horb_d_W : (orb d).1 ∈ W :=
    hball_pt (orb d).1 hxd_lt hyd_lt (by rw [hz_d, sub_self, abs_zero]; exact hε)
  have horb_d_U : orb d ∈ U := by
    rw [← hWU]
    exact horb_d_W
  exact ⟨d, hd_pos, orb d, horb_d_U, equatorPoint, heqU, rfl⟩

private theorem sphereFamily_counterexample_conclusions :
    (∃ V : Set UnitSphere, IsOpen V ∧ equatorPoint ∈ V ∧
      ∀ t : ℝ, periodicSet (sphereFamily t) ∩ V = ∅) ∧
    ¬ SatisfiesWeakClosingAt sphereFamily 0 ∧
    ¬ SatisfiesPointwiseClosingAt sphereFamily 0 equatorPoint ∧
    ¬ IsOmegaLSC sphereFamily 0 := by
  let V : Set UnitSphere := {q | |q.1.2.2| < 1 / 2}
  have hz_cont : Continuous (fun q : UnitSphere => q.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hVopen : IsOpen V := isOpen_lt hz_cont.abs continuous_const
  have heqV : equatorPoint ∈ V := by
    show |(0 : ℝ)| < 1 / 2
    norm_num
  have hVdisj_poles : ({northPole, southPole} : Set UnitSphere) ∩ V = ∅ := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro (rfl | rfl) hqV
    · have : |(1 : ℝ)| < 1 / 2 := hqV; norm_num at this
    · have : |(-1 : ℝ)| < 1 / 2 := hqV; norm_num at this
  have hVdisj : ∀ t : ℝ, periodicSet (sphereFamily t) ∩ V = ∅ := by
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [sphereFamily_zero_periodicSet]
      exact hVdisj_poles
    · rw [(sphereFamily_nonwandering_ne_zero ht).2]
      exact hVdisj_poles
  refine ⟨⟨V, hVopen, heqV, hVdisj⟩, ?_, ?_, ?_⟩
  · intro hWeak
    rcases hWeak equatorPoint equatorPoint_nonwandering_zero Set.univ isOpen_univ (Set.mem_univ 0)
      V hVopen heqV with ⟨t, _, q, hqV, hqper⟩
    have hmem : q ∈ periodicSet (sphereFamily t) ∩ V := ⟨hqper, hqV⟩
    rw [hVdisj t] at hmem
    exact hmem
  · intro hPt
    rcases hPt Set.univ isOpen_univ (Set.mem_univ 0) with ⟨t, _, hper⟩
    have hmem : equatorPoint ∈ periodicSet (sphereFamily t) ∩ V := ⟨hper, heqV⟩
    rw [hVdisj t] at hmem
    exact hmem
  · intro hLSC
    rcases hLSC equatorPoint equatorPoint_nonwandering_zero V hVopen heqV with ⟨W, hW, h0W, hWne⟩
    rcases Metric.isOpen_iff.mp hW 0 h0W with ⟨ε, hε, hball⟩
    have hmemW : ε / 2 ∈ W := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    rcases hWne (ε / 2) hmemW with ⟨q, hqnw, hqV⟩
    have hne0 : ε / 2 ≠ 0 := by linarith
    rw [(sphereFamily_nonwandering_ne_zero hne0).1] at hqnw
    have hmem : q ∈ ({northPole, southPole} : Set UnitSphere) ∩ V := ⟨hqnw, hqV⟩
    rw [hVdisj_poles] at hmem
    exact hmem

/-! ## Part 4: Converse (Pugh Baire-Category Argument) -/

private theorem persistent_closing_implies_gdt {X M : Type} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace M] (B : ℕ → Set M) (hB_open : ∀ n, IsOpen (B n))
    (hB_basis : ∀ U : Set M, IsOpen U → ∀ x ∈ U, ∃ n, x ∈ B n ∧ B n ⊆ U)
    (eval : X → M → M) (hPC : SatisfiesPersistentClosing eval) :
    SatisfiesGDT eval := by
  let U : ℕ → Set X := fun n =>
    interior {f : X | (periodicSet (eval f) ∩ B n).Nonempty} ∪
    interior {f : X | nonwanderingSet (eval f) ∩ B n = ∅}
  refine ⟨U, ?_, ?_⟩
  · intro n
    refine ⟨isOpen_interior.union isOpen_interior, ?_⟩
    rw [dense_iff_inter_open]
    intro W hW ⟨f₀, hf₀W⟩
    by_cases hall : ∀ g ∈ W, nonwanderingSet (eval g) ∩ B n = ∅
    · have hsub : W ⊆ interior {g : X | nonwanderingSet (eval g) ∩ B n = ∅} :=
        interior_maximal hall hW
      exact ⟨f₀, hf₀W, Or.inr (hsub hf₀W)⟩
    · push Not at hall
      rcases hall with ⟨g, hgW, hne⟩
      rcases hne with ⟨p, hpnw, hpB⟩
      rcases hPC g p hpnw W hW hgW (B n) (hB_open n) hpB with ⟨W', hW'open, ⟨g', hg'W'⟩, hW'sub, hW'per⟩
      have hsub : W' ⊆ interior {h : X | (periodicSet (eval h) ∩ B n).Nonempty} :=
        interior_maximal hW'per hW'open
      exact ⟨g', hW'sub hg'W', Or.inl (hsub hg'W')⟩
  · intro f hf p hpnw
    rw [mem_closure_iff]
    intro V hV hpV
    rcases hB_basis V hV p hpV with ⟨n, hpB, hBsub⟩
    rcases Set.mem_iInter.mp hf n with hper | hemp
    · rcases interior_subset hper with ⟨q, hqper, hqB⟩
      exact ⟨q, hBsub hqB, hqper⟩
    · have hemp' : f ∈ {g : X | nonwanderingSet (eval g) ∩ B n = ∅} := interior_subset hemp
      have hmem : p ∈ nonwanderingSet (eval f) ∩ B n := ⟨hpnw, hpB⟩
      rw [hemp'] at hmem
      exact False.elim hmem

end OMA.S_mo_248586

theorem OMA.solution : type_of% @OMA.S_mo_248586.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ f
    exact ⟨OMA.S_mo_248586.periodicSet_subset_nonwanderingSet f,
      OMA.S_mo_248586.isClosed_nonwanderingSet f,
      OMA.S_mo_248586.nonwanderingSet_subset_closure_iff f⟩
  · intro X M _ _ _ eval hGDT f hLSC
    exact ⟨OMA.S_mo_248586.gdt_lsc_implies_weak_closing eval hGDT f hLSC,
      fun p hp hConj =>
        OMA.S_mo_248586.gdt_lsc_conj_implies_pointwise_closing eval hGDT f hLSC p hp hConj⟩
  · rcases OMA.S_mo_248586.sphereFamily_counterexample_conclusions with ⟨hV, hnw, hnp, hnlsc⟩
    exact ⟨OMA.S_mo_248586.continuous_sphereFamily_joint,
      OMA.S_mo_248586.sphereFamily_homeo,
      OMA.S_mo_248586.sphereFamily_satisfies_gdt,
      fun t ht => OMA.S_mo_248586.sphereFamily_nonwandering_ne_zero ht,
      OMA.S_mo_248586.equatorPoint_nonwandering_zero,
      hV, hnw, hnp, hnlsc⟩
  · intro X M _ _ _ B hB_open hB_basis eval hPC
    exact OMA.S_mo_248586.persistent_closing_implies_gdt B hB_open hB_basis eval hPC
