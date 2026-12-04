import OMAStatements.S_mo_312141

open scoped BigOperators
open MeasureTheory Filter

namespace OMA.P_mo_312141

noncomputable def S (t c : ℝ) : ℝ := t ^ 2 + c ^ 2 + 1

noncomputable def R (t c : ℝ) : ℝ := Real.sqrt (S t c)

noncomputable def Q (t c : ℝ) : ℝ := Real.sqrt (R t c)

noncomputable def G (t c : ℝ) : ℝ := Real.exp (-R t c) / Q t c

noncomputable def G₁ (t c : ℝ) : ℝ :=
  -t * (2 * R t c + 1) * Real.exp (-R t c) / (2 * S t c * Q t c)

noncomputable def G₂ (t c : ℝ) : ℝ :=
  (4 * t ^ 2 * (t ^ 2 + c ^ 2) + 4 * R t c * (t ^ 2 - c ^ 2 - 1) +
    7 * t ^ 2 - 2 * c ^ 2 - 2) * Real.exp (-R t c) / (4 * S t c ^ 2 * Q t c)

noncomputable def uFn (z : ℂ) : ℝ := z.im * G z.re z.im

noncomputable def gFn (z : ℂ) : ℝ :=
  z.im * (8 * R z.re z.im ^ 3 + 7 * S z.re z.im + 8 * R z.re z.im + 5) *
    Real.exp (-R z.re z.im) / (4 * S z.re z.im ^ 2 * Q z.re z.im)

lemma one_le_S (t c : ℝ) : 1 ≤ S t c := by
  unfold S; nlinarith [sq_nonneg t, sq_nonneg c]

lemma S_pos (t c : ℝ) : 0 < S t c := lt_of_lt_of_le zero_lt_one (one_le_S t c)

lemma S_ne_zero (t c : ℝ) : S t c ≠ 0 := (S_pos t c).ne'

lemma one_le_R (t c : ℝ) : 1 ≤ R t c := by
  unfold R; exact Real.one_le_sqrt.mpr (one_le_S t c)

lemma R_pos (t c : ℝ) : 0 < R t c := lt_of_lt_of_le zero_lt_one (one_le_R t c)

lemma R_ne_zero (t c : ℝ) : R t c ≠ 0 := (R_pos t c).ne'

lemma R_sq (t c : ℝ) : R t c ^ 2 = S t c := Real.sq_sqrt (S_pos t c).le

lemma one_le_Q (t c : ℝ) : 1 ≤ Q t c := by
  unfold Q; exact Real.one_le_sqrt.mpr (one_le_R t c)

lemma Q_pos (t c : ℝ) : 0 < Q t c := lt_of_lt_of_le zero_lt_one (one_le_Q t c)

lemma Q_ne_zero (t c : ℝ) : Q t c ≠ 0 := (Q_pos t c).ne'

lemma Q_sq (t c : ℝ) : Q t c ^ 2 = R t c := Real.sq_sqrt (R_pos t c).le

lemma S_comm (t c : ℝ) : S t c = S c t := by unfold S; ring
lemma R_comm (t c : ℝ) : R t c = R c t := by unfold R; rw [S_comm]
lemma Q_comm (t c : ℝ) : Q t c = Q c t := by unfold Q; rw [R_comm]
lemma G_comm (t c : ℝ) : G t c = G c t := by unfold G; rw [R_comm, Q_comm]

lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma norm_le_R (z : ℂ) : ‖z‖ ≤ R z.re z.im := by
  rw [← Real.sqrt_sq (norm_nonneg z), norm_sq_eq]
  unfold R S
  exact Real.sqrt_le_sqrt (by linarith)

lemma hasDerivAt_S (t c : ℝ) : HasDerivAt (fun x => S x c) (2 * t) t := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2 + (c ^ 2 + 1)) (↑(2 : ℕ) * t ^ (2 - 1)) t :=
    (hasDerivAt_pow 2 t).add_const (c ^ 2 + 1)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · unfold S; ring
  · norm_num

lemma hasDerivAt_R (t c : ℝ) : HasDerivAt (fun x => R x c) (t / R t c) t := by
  have h := (hasDerivAt_S t c).sqrt (S_ne_zero t c)
  refine h.congr_deriv ?_
  change (2 * t) / (2 * R t c) = t / R t c
  field_simp [R_ne_zero t c]

lemma hasDerivAt_Q (t c : ℝ) : HasDerivAt (fun x => Q x c) (t / (2 * R t c * Q t c)) t := by
  have h := (hasDerivAt_R t c).sqrt (R_ne_zero t c)
  refine h.congr_deriv ?_
  change (t / R t c) / (2 * Q t c) = t / (2 * R t c * Q t c)
  field_simp [R_ne_zero t c, Q_ne_zero t c]

lemma hasDerivAt_expR (t c : ℝ) :
    HasDerivAt (fun x => Real.exp (-R x c)) (-(t / R t c) * Real.exp (-R t c)) t := by
  refine ((hasDerivAt_R t c).neg.exp).congr_deriv ?_
  dsimp
  ring

lemma hasDerivAt_G (t c : ℝ) : HasDerivAt (fun x => G x c) (G₁ t c) t := by
  have h := (hasDerivAt_expR t c).div (hasDerivAt_Q t c) (Q_ne_zero t c)
  refine h.congr_deriv ?_
  unfold G₁
  have hQ2 : Q t c ^ 2 = R t c := Q_sq t c
  have hR2 : R t c ^ 2 = S t c := R_sq t c
  have hR3 : R t c ^ 3 = R t c * S t c := by rw [pow_succ, hR2, mul_comm]
  field_simp [S_ne_zero t c, R_ne_zero t c, Q_ne_zero t c]
  simp only [hQ2]
  ring_nf
  simp only [hR2, hR3]
  ring

lemma hasDerivAt_G₁ (t c : ℝ) : HasDerivAt (fun x => G₁ x c) (G₂ t c) t := by
  have hnum : HasDerivAt (fun x => -x * (2 * R x c + 1) * Real.exp (-R x c))
      ((-1 * (2 * R t c + 1) + -t * (2 * (t / R t c))) * Real.exp (-R t c) +
        (-t * (2 * R t c + 1)) * (-(t / R t c) * Real.exp (-R t c))) t := by
    have h1 : HasDerivAt (fun x => -x) (-1) t := (hasDerivAt_id' t).neg
    have h2 : HasDerivAt (fun x => 2 * R x c + 1) (2 * (t / R t c)) t :=
      ((hasDerivAt_R t c).const_mul 2).add_const 1
    exact (h1.mul h2).mul (hasDerivAt_expR t c)
  have hden : HasDerivAt (fun x => 2 * S x c * Q x c)
      (2 * (2 * t) * Q t c + 2 * S t c * (t / (2 * R t c * Q t c))) t :=
    ((hasDerivAt_S t c).const_mul 2).mul (hasDerivAt_Q t c)
  have hden_ne : 2 * S t c * Q t c ≠ 0 := by positivity [S_pos t c, Q_pos t c]
  have h := hnum.div hden hden_ne
  refine h.congr_deriv ?_
  unfold G₂
  have hQ2 : Q t c ^ 2 = R t c := Q_sq t c
  have hR2 : R t c ^ 2 = t ^ 2 + c ^ 2 + 1 := R_sq t c
  have hR3 : R t c ^ 3 = R t c * (t ^ 2 + c ^ 2 + 1) := by rw [pow_succ, hR2, mul_comm]
  have hS : S t c = t ^ 2 + c ^ 2 + 1 := rfl
  field_simp [S_ne_zero t c, R_ne_zero t c, Q_ne_zero t c]
  simp only [hQ2, hS]
  ring_nf
  simp only [hR2, hR3]
  ring

lemma deriv_x_uFn (x y : ℝ) :
    deriv (fun x' : ℝ => uFn ((x' : ℂ) + (y : ℂ) * Complex.I)) x = y * G₁ x y := by
  have hfun : (fun x' : ℝ => uFn ((x' : ℂ) + (y : ℂ) * Complex.I)) = fun x' => y * G x' y := by
    ext x'; simp [uFn]
  rw [hfun]
  exact ((hasDerivAt_G x y).const_mul y).deriv

lemma deriv_xx_uFn (x y : ℝ) :
    deriv (fun x' : ℝ => deriv (fun x'' : ℝ => uFn ((x'' : ℂ) + (y : ℂ) * Complex.I)) x') x =
      y * G₂ x y := by
  have hfun : (fun x' : ℝ => deriv (fun x'' : ℝ => uFn ((x'' : ℂ) + (y : ℂ) * Complex.I)) x') =
      fun x' => y * G₁ x' y := by
    ext x'; exact deriv_x_uFn x' y
  rw [hfun]
  exact ((hasDerivAt_G₁ x y).const_mul y).deriv

lemma deriv_y_uFn (x y : ℝ) :
    deriv (fun y' : ℝ => uFn ((x : ℂ) + (y' : ℂ) * Complex.I)) y = G y x + y * G₁ y x := by
  have hfun : (fun y' : ℝ => uFn ((x : ℂ) + (y' : ℂ) * Complex.I)) = fun y' => y' * G y' x := by
    ext y'; simp [uFn, G_comm]
  rw [hfun]
  have hd := (hasDerivAt_id' y).mul (hasDerivAt_G y x)
  refine hd.deriv.trans ?_
  ring

lemma deriv_yy_uFn (x y : ℝ) :
    deriv (fun y' : ℝ => deriv (fun y'' : ℝ => uFn ((x : ℂ) + (y'' : ℂ) * Complex.I)) y') y =
      2 * G₁ y x + y * G₂ y x := by
  have hfun : (fun y' : ℝ => deriv (fun y'' : ℝ => uFn ((x : ℂ) + (y'' : ℂ) * Complex.I)) y') =
      fun y' => G y' x + y' * G₁ y' x := by
    ext y'; exact deriv_y_uFn x y'
  rw [hfun]
  have hd := (hasDerivAt_G y x).add ((hasDerivAt_id' y).mul (hasDerivAt_G₁ y x))
  refine hd.deriv.trans ?_
  ring

lemma uFn_pde (z : ℂ) :
    OMA.S_mo_312141.laplacian uFn z - (1 : ℝ) ^ 2 * uFn z = -gFn z := by
  unfold OMA.S_mo_312141.laplacian
  rw [deriv_xx_uFn, deriv_yy_uFn]
  unfold uFn gFn G G₁ G₂
  rw [S_comm z.im z.re, R_comm z.im z.re, Q_comm z.im z.re]
  have hR2 : R z.re z.im ^ 2 = S z.re z.im := R_sq z.re z.im
  have hR3 : R z.re z.im ^ 3 = R z.re z.im * S z.re z.im := by rw [pow_succ, hR2, mul_comm]
  have hS : S z.re z.im = z.re ^ 2 + z.im ^ 2 + 1 := rfl
  field_simp [S_ne_zero z.re z.im, R_ne_zero z.re z.im, Q_ne_zero z.re z.im]
  simp only [hR3, hS]
  ring

lemma S_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => S z.re z.im) := by
  unfold S
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  exact ((hre.pow 2).add (him.pow 2)).add contDiff_const

lemma R_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => R z.re z.im) :=
  S_contDiff.sqrt (fun z => S_ne_zero z.re z.im)

lemma Q_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => Q z.re z.im) :=
  R_contDiff.sqrt (fun z => R_ne_zero z.re z.im)

lemma uFn_contDiff : ContDiff ℝ (⊤ : ℕ∞) uFn := by
  unfold uFn G
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  exact him.mul ((R_contDiff.neg.exp).div Q_contDiff (fun z => Q_ne_zero z.re z.im))

lemma gFn_contDiff : ContDiff ℝ (⊤ : ℕ∞) gFn := by
  unfold gFn
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hpoly : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : ℂ => 8 * R z.re z.im ^ 3 + 7 * S z.re z.im + 8 * R z.re z.im + 5) :=
    (((contDiff_const.mul (R_contDiff.pow 3)).add (contDiff_const.mul S_contDiff)).add
      (contDiff_const.mul R_contDiff)).add contDiff_const
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => 4 * S z.re z.im ^ 2 * Q z.re z.im) :=
    (contDiff_const.mul (S_contDiff.pow 2)).mul Q_contDiff
  exact ((him.mul hpoly).mul (R_contDiff.neg.exp)).div hden (fun z => by
    have hS := S_pos z.re z.im
    have hQ := Q_pos z.re z.im
    positivity)

lemma uFn_bdry_integrable : Integrable (fun x : ℝ => uFn (x : ℂ)) := by
  have h0 : (fun x : ℝ => uFn (x : ℂ)) = 0 := by
    ext x; simp [uFn]
  rw [h0]
  exact integrable_zero _ _ _

lemma uFn_tendsto :
    Tendsto uFn (Filter.comap norm Filter.atTop) (nhds 0) := by
  have hbound : ∀ z : ℂ, ‖z‖ > 0 → ‖uFn z‖ ≤ 2 / ‖z‖ := by
    intro z hz
    have hR_pos := R_pos z.re z.im
    have hQ1 : 1 ≤ Q z.re z.im := one_le_Q z.re z.im
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hzR : ‖z‖ ≤ R z.re z.im := norm_le_R z
    have hpow : R z.re z.im ^ 2 / 2 ≤ Real.exp (R z.re z.im) := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (R z.re z.im) hR_pos.le 2
    have hexp : Real.exp (-R z.re z.im) ≤ 2 / R z.re z.im ^ 2 := by
      rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hR_pos)]
      have h1 : (R z.re z.im ^ 2 / 2) * (Real.exp (R z.re z.im))⁻¹ ≤
          Real.exp (R z.re z.im) * (Real.exp (R z.re z.im))⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr (Real.exp_pos _).le)
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h1
      linarith
    have hu : ‖uFn z‖ = |z.im| * (Real.exp (-R z.re z.im) / Q z.re z.im) := by
      unfold uFn G
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (Q_pos _ _)]
    rw [hu]
    calc
      |z.im| * (Real.exp (-R z.re z.im) / Q z.re z.im)
          ≤ R z.re z.im * (Real.exp (-R z.re z.im) / 1) := by
            gcongr
            exact him.trans hzR
      _ = R z.re z.im * Real.exp (-R z.re z.im) := by rw [div_one]
      _ ≤ R z.re z.im * (2 / R z.re z.im ^ 2) := by
            gcongr
      _ = 2 / R z.re z.im := by
            field_simp [hR_pos.ne']
      _ ≤ 2 / ‖z‖ := by
            gcongr
  have h2 : Tendsto (fun z : ℂ => 2 / ‖z‖) (Filter.comap norm Filter.atTop) (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).comp tendsto_comap
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  exact hbound z hz

lemma gFn_pos (z : ℂ) (hz : 0 < z.im) : 0 < gFn z := by
  unfold gFn
  have hS := S_pos z.re z.im
  have hR := R_pos z.re z.im
  have hQ := Q_pos z.re z.im
  positivity

lemma gFn_decay : OMA.S_mo_312141.HasBesselDecay 1 gFn := by
  refine ⟨7, 1, zero_lt_one, ?_⟩
  intro z hz hnorm
  have hS_pos := S_pos z.re z.im
  have hR_pos := R_pos z.re z.im
  have hQ_pos := Q_pos z.re z.im
  have hR1 : 1 ≤ R z.re z.im := one_le_R z.re z.im
  have hzR : ‖z‖ ≤ R z.re z.im := norm_le_R z
  have him : z.im ≤ R z.re z.im :=
    (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans hzR)
  have hg_pos : 0 < gFn z := gFn_pos z hz
  rw [abs_of_pos hg_pos]
  unfold gFn
  have hS_eq : S z.re z.im = R z.re z.im ^ 2 := (R_sq z.re z.im).symm
  have hnum : 8 * R z.re z.im ^ 3 + 7 * S z.re z.im + 8 * R z.re z.im + 5 ≤
      28 * R z.re z.im ^ 3 := by
    rw [hS_eq]
    have hR2 : R z.re z.im ^ 2 ≤ R z.re z.im ^ 3 := by nlinarith
    have hR13 : R z.re z.im ≤ R z.re z.im ^ 3 := by nlinarith
    have h13 : 1 ≤ R z.re z.im ^ 3 := by nlinarith
    linarith
  have hratio : z.im * (8 * R z.re z.im ^ 3 + 7 * S z.re z.im + 8 * R z.re z.im + 5) /
      (4 * S z.re z.im ^ 2 * Q z.re z.im) ≤ 7 / Q z.re z.im := by
    rw [div_le_div_iff₀ (by positivity) hQ_pos]
    calc
      z.im * (8 * R z.re z.im ^ 3 + 7 * S z.re z.im + 8 * R z.re z.im + 5) * Q z.re z.im
          ≤ R z.re z.im * (28 * R z.re z.im ^ 3) * Q z.re z.im := by
            gcongr
      _ = 7 * (4 * (R z.re z.im ^ 2) ^ 2 * Q z.re z.im) := by ring
      _ = 7 * (4 * S z.re z.im ^ 2 * Q z.re z.im) := by rw [hS_eq]
  have hexp : Real.exp (-R z.re z.im) ≤ Real.exp (-1 * ‖z‖) := by
    rw [Real.exp_le_exp]
    linarith
  have hQ_ge : Real.sqrt ‖z‖ ≤ Q z.re z.im := by
    unfold Q
    exact Real.sqrt_le_sqrt hzR
  have hsqrt_pos : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr (by linarith)
  calc
    z.im * (8 * R z.re z.im ^ 3 + 7 * S z.re z.im + 8 * R z.re z.im + 5) *
        Real.exp (-R z.re z.im) / (4 * S z.re z.im ^ 2 * Q z.re z.im)
        = (z.im * (8 * R z.re z.im ^ 3 + 7 * S z.re z.im + 8 * R z.re z.im + 5) /
            (4 * S z.re z.im ^ 2 * Q z.re z.im)) * Real.exp (-R z.re z.im) := by ring
    _ ≤ (7 / Q z.re z.im) * Real.exp (-1 * ‖z‖) := by
          gcongr
    _ ≤ (7 / Real.sqrt ‖z‖) * Real.exp (-1 * ‖z‖) := by
          gcongr
    _ = 7 * (Real.exp (-1 * ‖z‖) / Real.sqrt ‖z‖) := by ring

lemma uFn_not_decay : ¬ OMA.S_mo_312141.HasBesselDecay 1 uFn := by
  rintro ⟨C, R₀, hR₀, hbound⟩
  let r : ℝ := max R₀ (max 10 (5 * |C| + 1))
  have hr10 : 10 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrR0 : R₀ ≤ r := le_max_left _ _
  have hrC : 5 * |C| + 1 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have hr_pos : 0 < r := by linarith
  let z : ℂ := (r : ℂ) * Complex.I
  have hzim : z.im = r := by simp [z]
  have hzre : z.re = 0 := by simp [z]
  have hznorm : ‖z‖ = r := by
    simp [z, abs_of_pos hr_pos]
  have hbd := hbound z (by linarith [hzim]) (by linarith [hznorm])
  rw [hznorm] at hbd
  have hR_le : R 0 r ≤ r + 1 := by
    unfold R S
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hR_le2r : R 0 r ≤ 2 * r := by linarith
  have hQ_le : Q 0 r ≤ Real.sqrt 2 * Real.sqrt r := by
    unfold Q
    calc
      Real.sqrt (R 0 r) ≤ Real.sqrt (2 * r) := Real.sqrt_le_sqrt hR_le2r
      _ = Real.sqrt 2 * Real.sqrt r := Real.sqrt_mul (by norm_num) r
  have hexp_ge : Real.exp (-1) * Real.exp (-r) ≤ Real.exp (-R 0 r) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hu_eq : |uFn z| = r * Real.exp (-R 0 r) / Q 0 r := by
    unfold uFn G
    rw [hzre, hzim, abs_mul, abs_div, abs_of_pos hr_pos, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Q_pos _ _), mul_div_assoc]
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h5 : Real.sqrt 2 * Real.exp 1 < 5 := by nlinarith [Real.sqrt_nonneg 2, Real.exp_pos 1]
  have hsqrt_r_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hr_factor : C < r / (Real.sqrt 2 * Real.exp 1) := by
    have hC_le : C ≤ |C| := le_abs_self C
    have hdenom_pos : 0 < Real.sqrt 2 * Real.exp 1 := by positivity
    rw [lt_div_iff₀ hdenom_pos]
    nlinarith
  have hlow : (r / (Real.sqrt 2 * Real.exp 1)) * (Real.exp (-r) / Real.sqrt r) ≤ |uFn z| := by
    rw [hu_eq]
    have h1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    calc
      (r / (Real.sqrt 2 * Real.exp 1)) * (Real.exp (-r) / Real.sqrt r)
          = (r * (Real.exp (-1) * Real.exp (-r))) / (Real.sqrt 2 * Real.sqrt r) := by
            rw [h1]; ring
      _ ≤ (r * Real.exp (-R 0 r)) / (Real.sqrt 2 * Real.sqrt r) := by
            gcongr
      _ ≤ (r * Real.exp (-R 0 r)) / Q 0 r := by
            gcongr
            exact Q_pos 0 r
  have hpos_rhs : 0 < Real.exp (-r) / Real.sqrt r := by positivity
  have hstrict : C * (Real.exp (-1 * r) / Real.sqrt r) < |uFn z| := by
    calc
      C * (Real.exp (-1 * r) / Real.sqrt r)
          = C * (Real.exp (-r) / Real.sqrt r) := by ring_nf
      _ < (r / (Real.sqrt 2 * Real.exp 1)) * (Real.exp (-r) / Real.sqrt r) :=
            mul_lt_mul_of_pos_right hr_factor hpos_rhs
      _ ≤ |uFn z| := hlow
  linarith

end OMA.P_mo_312141

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312141.main) := by
  intro hmain
  have hu_decay : OMA.S_mo_312141.HasBesselDecay 1 OMA.P_mo_312141.uFn :=
    hmain 1 zero_lt_one OMA.P_mo_312141.uFn OMA.P_mo_312141.gFn
      OMA.P_mo_312141.uFn_contDiff
      OMA.P_mo_312141.gFn_contDiff
      OMA.P_mo_312141.uFn_bdry_integrable
      OMA.P_mo_312141.uFn_tendsto
      OMA.P_mo_312141.gFn_pos
      (fun z _ => OMA.P_mo_312141.uFn_pde z)
      OMA.P_mo_312141.gFn_decay
  exact OMA.P_mo_312141.uFn_not_decay hu_decay
