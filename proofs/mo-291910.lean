import OMAStatements.S_mo_291910

open OMA.S_mo_291910 MvPolynomial Matrix Filter Topology
open scoped ComplexOrder

private noncomputable def atVec (x : Var → ℂ) (p : N → R) : V :=
  fun i => eval x (p i)

private lemma atDot (x : Var → ℂ) (p q : N → R) :
    eval x (p ⬝ᵥ q) = atVec x p ⬝ᵥ atVec x q := by
  simp [dotProduct, atVec, map_sum]

private lemma atSubst (x : Var → ℂ) (A : Form) (p : N → R) :
    atVec x (substitute A p) = coeffs A (atVec x p) := by
  funext i
  exact aeval_bind₁ x p (A i)

private lemma atCross (x : Var → ℂ) (p q : N → R) :
    atVec x (p ⨯₃ q) = atVec x p ⨯₃ atVec x q := by
  funext i
  fin_cases i <;> simp [atVec, cross_apply]

private lemma atTest (x : Var → ℂ) (A : Form) (z b u : V)
    (hz : atVec x Z = z) (hb : atVec x B = b) (hu : atVec x U = u) :
    eval x (test A) = coeffs A (z + horizontal z b (coeffs A z ⨯₃ u)) ⬝ᵥ
      horizontal z b (coeffs A z ⨯₃ u) := by
  let w := substitute A Z ⨯₃ U
  have hw : atVec x w = coeffs A z ⨯₃ u := by
    unfold w
    rw [atCross, atSubst, hz, hu]
  have hh : atVec x (horizontal Z B w) = horizontal z b (coeffs A z ⨯₃ u) := by
    funext i
    change eval x ((B ⬝ᵥ Z) * w i - (B ⬝ᵥ w) * Z i) = _
    rw [map_sub, map_mul, map_mul, atDot, atDot, hb, hz, hw]
    rw [show eval x (w i) = _ from congrFun hw i, show eval x (Z i) = _ from congrFun hz i]
    rfl
  have ha : atVec x (Z + horizontal Z B w) = z + horizontal z b (coeffs A z ⨯₃ u) := by
    have hhadd : atVec x (Z + horizontal Z B w) = atVec x Z + atVec x (horizontal Z B w) := by
      funext i
      exact map_add (eval x) _ _
    rw [hhadd, hz, hh]
  change eval x (substitute A (Z + horizontal Z B w) ⬝ᵥ horizontal Z B w) = _
  rw [atDot, atSubst, ha, hh]

private lemma extendLine (A : Form) (z v : V)
    (he : ∀ᶠ t : ℝ in 𝓝 0, coeffs A (z + (t : ℂ) • v) ⬝ᵥ v = 0) :
    coeffs A (z + v) ⬝ᵥ v = 0 := by
  let g : ℝ → V := fun t => z + (t : ℂ) • v
  have hg (i : N) : AnalyticOnNhd ℝ (fun t => g t i) Set.univ := by
    intro t _
    exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const)
  have hp (i : N) : AnalyticOnNhd ℝ (fun t => coeffs A (g t) i * v i) Set.univ := by
    intro t _
    exact (AnalyticAt.aeval_mvPolynomial (f := g) (fun j => hg j t trivial) (A i)).mul
      analyticAt_const
  have hq : AnalyticOnNhd ℝ (fun t => coeffs A (g t) ⬝ᵥ v) Set.univ := by
    simp only [vec3_dotProduct]
    intro t ht
    exact ((hp 0 t ht).add (hp 1 t ht)).add (hp 2 t ht)
  have h := hq.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℂ))) isPreconnected_univ (Set.mem_univ (0 : ℝ))
      he (Set.mem_univ (1 : ℝ))
  simpa [g] using h

theorem OMA.solution : type_of% @OMA.S_mo_291910.main := by
  intro A _ _ euler
  constructor
  · intro fs
    let S : Var → Set ℂ := Sum.elim (fun _ => Set.range Complex.ofReal)
      (Sum.elim (fun _ => Set.range Complex.ofReal) (fun _ => Set.univ))
    have inf : (Set.range Complex.ofReal).Infinite :=
      Set.infinite_range_of_injective Complex.ofReal_injective
    apply MvPolynomial.funext_set S (by
      rintro (i | i | i)
      · exact inf
      · exact inf
      · exact Set.infinite_univ)
    intro x hx
    have hc : atVec x B = star (atVec x Z) := by
      funext i
      obtain ⟨a, ha⟩ := (show x (.inl i) ∈ Set.range Complex.ofReal from hx (.inl i) trivial)
      obtain ⟨b, hb⟩ := (show x (.inr (.inl i)) ∈ Set.range Complex.ofReal from hx (.inr (.inl i)) trivial)
      simp [atVec, B, Z, ← ha, ← hb, sub_eq_add_neg]
    rw [map_zero, atTest x A _ _ _ rfl hc rfl]
    let z := atVec x Z
    let a := coeffs A z
    let w := a ⨯₃ atVec x U
    let v := horizontal z (star z) w
    change coeffs A (z + v) ⬝ᵥ v = 0
    by_cases hz : z = 0
    · have hv : v = 0 := by simp [v, horizontal, hz]
      simp [hv]
    by_cases ha : a = 0
    · have hv : v = 0 := by simp [v, horizontal, w, ha]
      simp [hv]
    have h1 : star z ⬝ᵥ v = 0 := by
      unfold v horizontal
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, mul_comm, sub_self]
    have h2 : coeffs A z ⬝ᵥ v = 0 := by
      have hw : coeffs A z ⬝ᵥ w = 0 := dot_self_cross _ _
      unfold v horizontal
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hw, euler, smul_zero,
        smul_zero, sub_zero]
    exact extendLine A z v (fs z v hz ha h1 h2)
  · intro ht z v hz ha h1 h2
    apply Eventually.of_forall
    intro t
    by_cases h0 : (t : ℂ) = 0
    · rw [h0, zero_smul, add_zero]; exact h2
    let a := coeffs A z
    have hn : star z ⬝ᵥ z ≠ 0 := dotProduct_star_self_eq_zero.not.mpr hz
    have hn' : a ⬝ᵥ star a ≠ 0 := dotProduct_self_star_eq_zero.not.mpr ha
    let d := (a ⬝ᵥ star a)⁻¹ • star a
    have hd : a ⬝ᵥ d = 1 := by
      unfold d
      rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hn']
    let k := (t : ℂ) / (star z ⬝ᵥ z)
    let u := (k • v) ⨯₃ d
    have hv : horizontal z (star z) (coeffs A z ⨯₃ u) = (t : ℂ) • v := by
      have hv' : (k • v) ⬝ᵥ a = 0 := by
        rw [dotProduct_comm, dotProduct_smul, show a ⬝ᵥ v = 0 from h2, smul_zero]
      have hw : a ⨯₃ u = k • v := by
        unfold u
        rw [cross_cross_eq_smul_sub_smul', hd, hv', one_smul, zero_smul, sub_zero]
      change horizontal z (star z) (a ⨯₃ u) = _
      unfold horizontal
      rw [hw, dotProduct_smul, h1, smul_zero, zero_smul, sub_zero, smul_smul]
      exact congrArg (fun c : ℂ => c • v) (mul_div_cancel₀ _ hn)
    let x : Var → ℂ := Sum.elim (fun i => ((z i).re : ℂ))
      (Sum.elim (fun i => ((z i).im : ℂ)) u)
    have hZ : atVec x Z = z := by
      funext i
      simp only [atVec, Z, map_add, map_mul, eval_X, eval_C, x, Sum.elim_inl, Sum.elim_inr]
      rw [mul_comm, Complex.re_add_im]
    have hB : atVec x B = star z := by
      funext i
      have h := congrFun hZ i
      change atVec x B i = star (z i)
      conv_rhs => rw [← h]
      simp [atVec, B, Z, x, sub_eq_add_neg]
    have hU : atVec x U = u := by funext i; simp [atVec, U, x]
    have pe := atTest x A z (star z) u hZ hB hU
    rw [ht, map_zero, hv, dotProduct_smul, smul_eq_mul] at pe
    exact (mul_eq_zero.mp pe.symm).resolve_left h0
