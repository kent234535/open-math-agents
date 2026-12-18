import OMAStatements.S_mo_514092
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

namespace OMA.P_mo_514092

open OMA.S_mo_514092

/-!
## Part 0: Noncommutative `NormedAlgebra ℝ` on `BanachAlg R p` and `ℚ`-Restriction Helper
-/

private noncomputable abbrev ratNormedAlgebra (A : Type) [NormedRing A] [NormedAlgebra ℝ A] :
    NormedAlgebra ℚ A where
  smul q a := (q : ℝ) • a
  algebraMap := (algebraMap ℝ A).comp (algebraMap ℚ ℝ)
  commutes' q a := Algebra.commutes (q : ℝ) a
  smul_def' q a := Algebra.smul_def (q : ℝ) a
  norm_smul_le q a := by
    change ‖(q : ℝ) • a‖ ≤ ‖q‖ * ‖a‖
    have hq : ‖(q : ℝ)‖ = ‖q‖ := by
      rw [Real.norm_eq_abs]
      rfl
    rw [← hq]
    exact norm_smul_le (q : ℝ) a

private noncomputable instance instAlgebraBanachAlg {R : Type} [Ring R] [Algebra ℝ R]
    (p : SubmultSeminorm R) : Algebra ℝ (BanachAlg R p) where
  smul := (· • ·)
  algebraMap := UniformSpace.Completion.coeRingHom.comp (algebraMap ℝ (WithSeminorm R p))
  commutes' c x :=
    UniformSpace.Completion.induction_on x
      (isClosed_eq (continuous_const_mul _) (continuous_mul_const _))
      (fun a => by
        change ((algebraMap ℝ (WithSeminorm R p) c : WithSeminorm R p) : BanachAlg R p) * a =
          a * ((algebraMap ℝ (WithSeminorm R p) c : WithSeminorm R p) : BanachAlg R p)
        rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_mul,
          Algebra.commutes c a])
  smul_def' c x :=
    UniformSpace.Completion.induction_on x
      (isClosed_eq (continuous_const_smul c) (continuous_const_mul _))
      (fun a => by
        change c • (a : BanachAlg R p) =
          ((algebraMap ℝ (WithSeminorm R p) c : WithSeminorm R p) : BanachAlg R p) * a
        rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_mul,
          Algebra.smul_def c a])

private noncomputable instance instNormedAlgebraBanachAlg {R : Type} [Ring R] [Algebra ℝ R]
    (p : SubmultSeminorm R) : NormedAlgebra ℝ (BanachAlg R p) where
  toAlgebra := instAlgebraBanachAlg p
  norm_smul_le c x := norm_smul_le c x

private lemma algebraMap_banachAlg_eq_coe {R : Type} [Ring R] [Algebra ℝ R]
    (p : SubmultSeminorm R) (c : ℝ) :
    algebraMap ℝ (BanachAlg R p) c =
      ((algebraMap ℝ (WithSeminorm R p) c : WithSeminorm R p) : BanachAlg R p) :=
  rfl

/-!
## Part 1: Arens–Michael Envelope Structure, Exponential Map, and Universal Property
-/

private def transitionHom {R : Type} [Ring R] [Algebra ℝ R]
    (p q : SubmultSeminorm R) : WithSeminorm R q →+* WithSeminorm R p where
  toFun x := ⟨x.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma transitionHom_continuous {R : Type} [Ring R] [Algebra ℝ R]
    (p q : SubmultSeminorm R) (C : ℝ) (hC : 0 ≤ C) (hle : ∀ x : R, p.toFun x ≤ C * q.toFun x) :
    Continuous (transitionHom p q) := by
  have hlip : LipschitzWith (Real.toNNReal C) (transitionHom p q) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change p.toFun (x.val - y.val) ≤ (Real.toNNReal C : ℝ) * q.toFun (x.val - y.val)
    rw [Real.coe_toNNReal C hC]
    exact hle (x.val - y.val)
  exact hlip.continuous

private lemma map_transition_eq_mapRingHom {R : Type} [Ring R] [Algebra ℝ R]
    (p q : SubmultSeminorm R) (C : ℝ) (hC : 0 ≤ C) (hle : ∀ x : R, p.toFun x ≤ C * q.toFun x)
    (z : BanachAlg R q) :
    UniformSpace.Completion.map (fun x : WithSeminorm R q => (⟨x.val⟩ : WithSeminorm R p)) z =
      UniformSpace.Completion.mapRingHom (transitionHom p q)
        (transitionHom_continuous p q C hC hle) z :=
  rfl

private lemma map_transition_algebraMap {R : Type} [Ring R] [Algebra ℝ R]
    (p q : SubmultSeminorm R) (C : ℝ) (hC : 0 ≤ C) (hle : ∀ x : R, p.toFun x ≤ C * q.toFun x)
    (c : ℝ) :
    UniformSpace.Completion.mapRingHom (transitionHom p q)
      (transitionHom_continuous p q C hC hle) (algebraMap ℝ (BanachAlg R q) c) =
      algebraMap ℝ (BanachAlg R p) c := by
  rw [algebraMap_banachAlg_eq_coe q c, algebraMap_banachAlg_eq_coe p c,
    UniformSpace.Completion.mapRingHom_coe]
  rfl

private lemma map_transition_smul {R : Type} [Ring R] [Algebra ℝ R]
    (p q : SubmultSeminorm R) (C : ℝ) (hC : 0 ≤ C) (hle : ∀ x : R, p.toFun x ≤ C * q.toFun x)
    (c : ℝ) (z : BanachAlg R q) :
    UniformSpace.Completion.mapRingHom (transitionHom p q)
      (transitionHom_continuous p q C hC hle) (c • z) =
      c • UniformSpace.Completion.mapRingHom (transitionHom p q)
        (transitionHom_continuous p q C hC hle) z := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_transition_algebraMap p q C hC hle c]

private noncomputable instance amRing {R : Type} [Ring R] [Algebra ℝ R] :
    Ring (ArensMichaelEnv R) where
  add f g := ⟨fun p => f.val p + g.val p, fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_add]
    exact congrArg₂ (· + ·) (f.property p q C hC hle) (g.property p q C hC hle)⟩
  zero := ⟨fun _ => 0, fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_zero]⟩
  neg f := ⟨fun p => -f.val p, fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_neg]
    exact congrArg Neg.neg (f.property p q C hC hle)⟩
  sub f g := ⟨fun p => f.val p - g.val p, fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_sub]
    exact congrArg₂ (· - ·) (f.property p q C hC hle) (g.property p q C hC hle)⟩
  nsmul n f := ⟨fun p => n • f.val p, fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_nsmul]
    exact congrArg (n • ·) (f.property p q C hC hle)⟩
  zsmul n f := ⟨fun p => n • f.val p, fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_zsmul]
    exact congrArg (n • ·) (f.property p q C hC hle)⟩
  mul f g := ⟨fun p => f.val p * g.val p, fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_mul]
    exact congrArg₂ (· * ·) (f.property p q C hC hle) (g.property p q C hC hle)⟩
  one := ⟨fun _ => 1, fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_one]⟩
  natCast n := ⟨fun _ => (n : BanachAlg R _), fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_natCast]⟩
  intCast n := ⟨fun _ => (n : BanachAlg R _), fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_intCast]⟩
  add_assoc a b c := Subtype.ext (funext fun p => add_assoc (a.val p) (b.val p) (c.val p))
  zero_add a := Subtype.ext (funext fun p => zero_add (a.val p))
  add_zero a := Subtype.ext (funext fun p => add_zero (a.val p))
  neg_add_cancel a := Subtype.ext (funext fun p => neg_add_cancel (a.val p))
  add_comm a b := Subtype.ext (funext fun p => add_comm (a.val p) (b.val p))
  sub_eq_add_neg a b := Subtype.ext (funext fun p => sub_eq_add_neg (a.val p) (b.val p))
  nsmul_zero a := Subtype.ext (funext fun p => zero_nsmul (a.val p))
  nsmul_succ n a := Subtype.ext (funext fun p => succ_nsmul (a.val p) n)
  zsmul_zero' a := Subtype.ext (funext fun p => zero_zsmul (a.val p))
  zsmul_succ' n a := Subtype.ext (funext fun p => by
    change (Int.ofNat n.succ) • a.val p = (Int.ofNat n) • a.val p + a.val p
    simp [Int.ofNat_eq_natCast]; noncomm_ring)
  zsmul_neg' n a := Subtype.ext (funext fun p => by
    change (Int.negSucc n) • a.val p = -((Int.ofNat (n + 1)) • a.val p)
    simp [Int.ofNat_eq_natCast]; noncomm_ring)
  mul_assoc a b c := Subtype.ext (funext fun p => mul_assoc (a.val p) (b.val p) (c.val p))
  one_mul a := Subtype.ext (funext fun p => one_mul (a.val p))
  mul_one a := Subtype.ext (funext fun p => mul_one (a.val p))
  left_distrib a b c := Subtype.ext (funext fun p => left_distrib (a.val p) (b.val p) (c.val p))
  right_distrib a b c := Subtype.ext (funext fun p => right_distrib (a.val p) (b.val p) (c.val p))
  zero_mul a := Subtype.ext (funext fun p => zero_mul (a.val p))
  mul_zero a := Subtype.ext (funext fun p => mul_zero (a.val p))
  natCast_zero := Subtype.ext (funext fun _ => Nat.cast_zero)
  natCast_succ n := Subtype.ext (funext fun _ => Nat.cast_succ n)
  intCast_ofNat n := Subtype.ext (funext fun _ => Int.cast_natCast n)
  intCast_negSucc n := Subtype.ext (funext fun _ => Int.cast_negSucc n)

private noncomputable instance amAlgebra {R : Type} [Ring R] [Algebra ℝ R] :
    Algebra ℝ (ArensMichaelEnv R) where
  smul c f := ⟨fun p => c • f.val p, fun p q C hC hle => by
    rw [map_transition_eq_mapRingHom p q C hC hle, map_transition_smul p q C hC hle]
    exact congrArg (c • ·) (f.property p q C hC hle)⟩
  algebraMap :=
    { toFun := fun c => ⟨fun p => algebraMap ℝ (BanachAlg R p) c, fun p q C hC hle => by
        rw [map_transition_eq_mapRingHom p q C hC hle, map_transition_algebraMap p q C hC hle c]⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun c d => Subtype.ext (funext fun _ => map_mul _ c d)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun c d => Subtype.ext (funext fun _ => map_add _ c d) }
  commutes' c f := Subtype.ext (funext fun p => Algebra.commutes c (f.val p))
  smul_def' c f := Subtype.ext (funext fun p => Algebra.smul_def c (f.val p))

private noncomputable def amCanon {R : Type} [Ring R] [Algebra ℝ R] :
    R →ₐ[ℝ] ArensMichaelEnv R where
  toFun r := ⟨fun p => ((⟨r⟩ : WithSeminorm R p) : BanachAlg R p),
    fun p q C hC hle => by
      rw [map_transition_eq_mapRingHom p q C hC hle, UniformSpace.Completion.mapRingHom_coe]
      rfl⟩
  map_one' := Subtype.ext (funext fun p => UniformSpace.Completion.coe_one (WithSeminorm R p))
  map_mul' x y := Subtype.ext (funext fun p => UniformSpace.Completion.coe_mul (⟨x⟩ : WithSeminorm R p) ⟨y⟩)
  map_zero' := Subtype.ext (funext fun p => UniformSpace.Completion.coe_zero (α := WithSeminorm R p))
  map_add' x y := Subtype.ext (funext fun p => UniformSpace.Completion.coe_add (⟨x⟩ : WithSeminorm R p) ⟨y⟩)
  commutes' c := Subtype.ext (funext fun p => (algebraMap_banachAlg_eq_coe p c).symm)

private noncomputable def amExpVal {R : Type} [Ring R] [Algebra ℝ R]
    (x : ArensMichaelEnv R) : ArensMichaelEnv R :=
  ⟨fun p => NormedSpace.exp (x.val p), fun p q C hC hle => by
    let _ : NormedAlgebra ℚ (BanachAlg R q) := ratNormedAlgebra (BanachAlg R q)
    let _ : NormedAlgebra ℚ (BanachAlg R p) := ratNormedAlgebra (BanachAlg R p)
    rw [map_transition_eq_mapRingHom p q C hC hle]
    have hcont : Continuous (UniformSpace.Completion.mapRingHom (transitionHom p q)
        (transitionHom_continuous p q C hC hle)) :=
      UniformSpace.Completion.continuous_map
    rw [NormedSpace.map_exp _ hcont]
    exact congrArg NormedSpace.exp (x.property p q C hC hle)⟩

private noncomputable def amExp {R : Type} [Ring R] [Algebra ℝ R]
    (x : ArensMichaelEnv R) : Units (ArensMichaelEnv R) where
  val := amExpVal x
  inv := amExpVal (-x)
  val_inv := Subtype.ext (funext fun p => by
    let _ : NormedAlgebra ℚ (BanachAlg R p) := ratNormedAlgebra (BanachAlg R p)
    change NormedSpace.exp (x.val p) * NormedSpace.exp (-(x.val p)) = 1
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (x.val p))),
      add_neg_cancel, NormedSpace.exp_zero])
  inv_val := Subtype.ext (funext fun p => by
    let _ : NormedAlgebra ℚ (BanachAlg R p) := ratNormedAlgebra (BanachAlg R p)
    change NormedSpace.exp (-(x.val p)) * NormedSpace.exp (x.val p) = 1
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl (x.val p))),
      neg_add_cancel, NormedSpace.exp_zero])

private lemma amExp_add_of_commute {R : Type} [Ring R] [Algebra ℝ R]
    (x y : ArensMichaelEnv R) (hxy : Commute x y) :
    amExp (x + y) = amExp x * amExp y := by
  apply Units.ext
  apply Subtype.ext
  funext p
  let _ : NormedAlgebra ℚ (BanachAlg R p) := ratNormedAlgebra (BanachAlg R p)
  have hp : Commute (x.val p) (y.val p) := congrArg (fun f : ArensMichaelEnv R => f.val p) hxy
  exact NormedSpace.exp_add_of_commute hp

private noncomputable def pullbackSeminorm {R A : Type} [Ring R] [Algebra ℝ R]
    [NormedRing A] [NormedAlgebra ℝ A] (φ : R →ₐ[ℝ] A) : SubmultSeminorm R where
  toFun r := ‖φ r‖
  nonneg' r := norm_nonneg (φ r)
  map_zero' := by simp
  add_le' x y := by rw [map_add]; exact norm_add_le _ _
  smul' c x := by rw [map_smul, norm_smul]
  mul_le' x y := by rw [map_mul]; exact norm_mul_le _ _

private def pullbackRingHom {R A : Type} [Ring R] [Algebra ℝ R]
    [NormedRing A] [NormedAlgebra ℝ A] (φ : R →ₐ[ℝ] A) :
    WithSeminorm R (pullbackSeminorm φ) →+* A where
  toFun x := φ x.val
  map_one' := φ.map_one
  map_mul' x y := φ.map_mul x.val y.val
  map_zero' := φ.map_zero
  map_add' x y := φ.map_add x.val y.val

private lemma pullbackRingHom_continuous {R A : Type} [Ring R] [Algebra ℝ R]
    [NormedRing A] [NormedAlgebra ℝ A] (φ : R →ₐ[ℝ] A) :
    Continuous (pullbackRingHom φ) := by
  have hlip : LipschitzWith 1 (pullbackRingHom φ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (φ x.val) (φ y.val) ≤ (1 : ℝ) * ‖φ (x.val - y.val)‖
    rw [one_mul, dist_eq_norm, ← map_sub]
  exact hlip.continuous

private noncomputable def amUniversalExt {R A : Type} [Ring R] [Algebra ℝ R]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (φ : R →ₐ[ℝ] A) : BanachAlg R (pullbackSeminorm φ) →+* A :=
  UniformSpace.Completion.extensionHom (pullbackRingHom φ) (pullbackRingHom_continuous φ)

private noncomputable def amUniversal {R A : Type} [Ring R] [Algebra ℝ R]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (φ : R →ₐ[ℝ] A) : ArensMichaelEnv R →ₐ[ℝ] A where
  toFun f := amUniversalExt φ (f.val (pullbackSeminorm φ))
  map_one' := (amUniversalExt φ).map_one
  map_mul' f g := (amUniversalExt φ).map_mul (f.val (pullbackSeminorm φ)) (g.val (pullbackSeminorm φ))
  map_zero' := (amUniversalExt φ).map_zero
  map_add' f g := (amUniversalExt φ).map_add (f.val (pullbackSeminorm φ)) (g.val (pullbackSeminorm φ))
  commutes' c := by
    change amUniversalExt φ (algebraMap ℝ (BanachAlg R (pullbackSeminorm φ)) c) = algebraMap ℝ A c
    rw [algebraMap_banachAlg_eq_coe (pullbackSeminorm φ) c]
    unfold amUniversalExt
    rw [UniformSpace.Completion.extensionHom_coe]
    exact φ.commutes c

private lemma amUniversal_comp {R A : Type} [Ring R] [Algebra ℝ R]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (φ : R →ₐ[ℝ] A) (r : R) :
    amUniversal φ (amCanon r) = φ r := by
  change amUniversalExt φ ((⟨r⟩ : WithSeminorm R (pullbackSeminorm φ)) :
    BanachAlg R (pullbackSeminorm φ)) = φ r
  unfold amUniversalExt
  rw [UniformSpace.Completion.extensionHom_coe]
  rfl

private lemma amUniversal_exp {R A : Type} [Ring R] [Algebra ℝ R]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (φ : R →ₐ[ℝ] A) (x : ArensMichaelEnv R) :
    amUniversal φ (amExp x : ArensMichaelEnv R) = NormedSpace.exp (amUniversal φ x) := by
  let _ : NormedAlgebra ℚ (BanachAlg R (pullbackSeminorm φ)) :=
    ratNormedAlgebra (BanachAlg R (pullbackSeminorm φ))
  let _ : NormedAlgebra ℚ A := ratNormedAlgebra A
  have hcont_ext : Continuous (amUniversalExt φ) := UniformSpace.Completion.continuous_extension
  exact NormedSpace.map_exp (amUniversalExt φ) hcont_ext (x.val (pullbackSeminorm φ))

/-!
## Part 2: Exact Heisenberg BCH Identity in Any Banach ℝ-Algebra and Faithful 3×3 Representation
-/

private lemma commute_exp_left {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {a b : A} (hab : Commute a b) : Commute (NormedSpace.exp a) b := by
  have hseries : ∀ n : ℕ, Commute ((n.factorial : ℝ)⁻¹ • a ^ n) b := fun n =>
    (hab.pow_left n).smul_left _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hsum := NormedSpace.expSeries_summable' (𝕂 := ℝ) a
  have h1 : (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • a ^ n) * b =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • a ^ n) * b :=
    (hsum.hasSum.mul_right b).tsum_eq.symm
  have h2 : b * (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • a ^ n) =
      ∑' n : ℕ, b * ((n.factorial : ℝ)⁻¹ • a ^ n) :=
    (hsum.hasSum.mul_left b).tsum_eq.symm
  show (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • a ^ n) * b =
      b * (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • a ^ n)
  rw [h1, h2]
  exact tsum_congr hseries

private lemma exp_conj_heisenberg {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X Y Z : A) (hXY : X * Y - Y * X = Z) (hXZ : Commute X Z) (t : ℝ) :
    NormedSpace.exp (t • X) * Y * NormedSpace.exp (-(t • X)) = Y + t • Z := by
  let _ : NormedAlgebra ℚ A := ratNormedAlgebra A
  let g : ℝ → A := fun u =>
    NormedSpace.exp (u • X) * Y * NormedSpace.exp ((-u) • X) - (Y + u • Z)
  have hderiv : ∀ u : ℝ, HasDerivAt g 0 u := fun u => by
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X))
        (NormedSpace.exp (u • X) * X) u :=
      hasDerivAt_exp_smul_const X u
    have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • X))
        ((-X) * NormedSpace.exp ((-u) • X)) u := by
      have hneg := hasDerivAt_exp_smul_const' (-X) u
      have hfun : (fun s : ℝ => NormedSpace.exp (s • (-X))) =
          (fun s : ℝ => NormedSpace.exp ((-s) • X)) := by
        funext s; rw [smul_neg, neg_smul]
      rw [hfun, smul_neg, ← neg_smul] at hneg
      exact hneg
    have hprod : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * Y * NormedSpace.exp ((-s) • X))
        ((NormedSpace.exp (u • X) * X * Y) * NormedSpace.exp ((-u) • X) +
          (NormedSpace.exp (u • X) * Y) * ((-X) * NormedSpace.exp ((-u) • X))) u :=
      (h1.mul_const Y).mul h2
    have hlin : HasDerivAt (fun s : ℝ => Y + s • Z) Z u := by
      have hsz : HasDerivAt (fun s : ℝ => s • Z) ((1 : ℝ) • Z) u :=
        (hasDerivAt_id u).smul_const Z
      rw [one_smul] at hsz
      have hadd := (hasDerivAt_const u Y).add hsz
      rw [zero_add] at hadd
      exact hadd
    have hsub := hprod.sub hlin
    have hval : (NormedSpace.exp (u • X) * X * Y) * NormedSpace.exp ((-u) • X) +
        (NormedSpace.exp (u • X) * Y) * ((-X) * NormedSpace.exp ((-u) • X)) - Z = 0 := by
      have hcomb : (NormedSpace.exp (u • X) * X * Y) * NormedSpace.exp ((-u) • X) +
          (NormedSpace.exp (u • X) * Y) * ((-X) * NormedSpace.exp ((-u) • X)) =
          NormedSpace.exp (u • X) * (X * Y - Y * X) * NormedSpace.exp ((-u) • X) := by
        noncomm_ring
      rw [hcomb, hXY]
      have hcomm : Commute (NormedSpace.exp (u • X)) Z :=
        commute_exp_left (hXZ.smul_left u)
      have hinv : NormedSpace.exp (u • X) * NormedSpace.exp ((-u) • X) = 1 := by
        rw [← NormedSpace.exp_add_of_commute
          (((Commute.refl X).smul_left u).smul_right (-u)), ← add_smul, add_neg_cancel,
          zero_smul, NormedSpace.exp_zero]
      calc NormedSpace.exp (u • X) * Z * NormedSpace.exp ((-u) • X) - Z
          = Z * (NormedSpace.exp (u • X) * NormedSpace.exp ((-u) • X)) - Z := by
            rw [hcomm.eq, mul_assoc]
        _ = Z * 1 - Z := by rw [hinv]
        _ = 0 := by rw [mul_one, sub_self]
    rw [hval] at hsub
    exact hsub
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero
    (fun u => (hderiv u).differentiableAt) (fun u => (hderiv u).deriv) t 0
  have hg0 : g 0 = 0 := by
    simp [g, NormedSpace.exp_zero]
  rw [hg0] at hconst
  have hneg : (-t) • X = -(t • X) := neg_smul t X
  rw [← hneg]
  exact sub_eq_zero.mp hconst

private lemma heisenberg_bch {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X Y Z : A) (hXY : X * Y - Y * X = Z) (hXZ : Commute X Z) (hYZ : Commute Y Z) :
    NormedSpace.exp X * NormedSpace.exp Y = NormedSpace.exp (X + Y + (1 / 2 : ℝ) • Z) := by
  let _ : NormedAlgebra ℚ A := ratNormedAlgebra A
  let k : ℝ → A := fun u =>
    NormedSpace.exp (u • X) * NormedSpace.exp (u • Y) * NormedSpace.exp ((-(u ^ 2 / 2)) • Z)
  let h : ℝ → A := fun u => NormedSpace.exp ((-u) • (X + Y)) * k u
  have hk_deriv : ∀ u : ℝ, HasDerivAt k ((X + Y) * k u) u := fun u => by
    have hX : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X))
        (X * NormedSpace.exp (u • X)) u :=
      hasDerivAt_exp_smul_const' X u
    have hY : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Y))
        (Y * NormedSpace.exp (u • Y)) u :=
      hasDerivAt_exp_smul_const' Y u
    have hXY_prod : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp (s • Y))
        ((X * NormedSpace.exp (u • X)) * NormedSpace.exp (u • Y) +
          NormedSpace.exp (u • X) * (Y * NormedSpace.exp (u • Y))) u :=
      hX.mul hY
    have hquad : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-u) u := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (1 * u + u * 1) u := by
        have hmul : HasDerivAt (fun s : ℝ => s * s) (1 * u + u * 1) u :=
          (hasDerivAt_id' u).mul (hasDerivAt_id' u)
        simp_rw [sq]
        exact hmul
      have hdiv : HasDerivAt (fun s : ℝ => s ^ 2 / 2) ((1 * u + u * 1) / 2) u :=
        hsq.div_const 2
      have hneg := hdiv.neg
      have hsimp : -((1 * u + u * 1) / 2) = -u := by ring
      rw [hsimp] at hneg
      exact hneg
    have hZ : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-(s ^ 2 / 2)) • Z))
        ((-u) • (NormedSpace.exp ((-(u ^ 2 / 2)) • Z) * Z)) u := by
      show HasDerivAt ((fun w : ℝ => NormedSpace.exp (w • Z)) ∘ (fun s : ℝ => -(s ^ 2 / 2)))
        ((-u) • (NormedSpace.exp ((-(u ^ 2 / 2)) • Z) * Z)) u
      exact (hasDerivAt_exp_smul_const Z (-(u ^ 2 / 2))).scomp u hquad
    have htot := hXY_prod.mul hZ
    have hval :
        ((X * NormedSpace.exp (u • X)) * NormedSpace.exp (u • Y) +
          NormedSpace.exp (u • X) * (Y * NormedSpace.exp (u • Y))) *
            NormedSpace.exp ((-(u ^ 2 / 2)) • Z) +
          (NormedSpace.exp (u • X) * NormedSpace.exp (u • Y)) *
            ((-u) • (NormedSpace.exp ((-(u ^ 2 / 2)) • Z) * Z)) =
        (X + Y) * k u := by
      have hconj := exp_conj_heisenberg X Y Z hXY hXZ u
      have hpush : NormedSpace.exp (u • X) * Y = (Y + u • Z) * NormedSpace.exp (u • X) := by
        have hinv : NormedSpace.exp (-(u • X)) * NormedSpace.exp (u • X) = 1 := by
          rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl (u • X))),
            neg_add_cancel, NormedSpace.exp_zero]
        calc NormedSpace.exp (u • X) * Y
            = (NormedSpace.exp (u • X) * Y) * (NormedSpace.exp (-(u • X)) * NormedSpace.exp (u • X)) := by
              rw [hinv, mul_one]
          _ = (NormedSpace.exp (u • X) * Y * NormedSpace.exp (-(u • X))) * NormedSpace.exp (u • X) := by
              noncomm_ring
          _ = (Y + u • Z) * NormedSpace.exp (u • X) := by rw [hconj]
      have hcommZ : Commute (k u) Z := by
        have c1 : Commute (NormedSpace.exp (u • X)) Z := commute_exp_left (hXZ.smul_left u)
        have c2 : Commute (NormedSpace.exp (u • Y)) Z := commute_exp_left (hYZ.smul_left u)
        have c3 : Commute (NormedSpace.exp ((-(u ^ 2 / 2)) • Z)) Z :=
          commute_exp_left ((Commute.refl Z).smul_left _)
        exact (c1.mul_left c2).mul_left c3
      have hterm1 : ((X * NormedSpace.exp (u • X)) * NormedSpace.exp (u • Y) +
            NormedSpace.exp (u • X) * (Y * NormedSpace.exp (u • Y))) *
              NormedSpace.exp ((-(u ^ 2 / 2)) • Z) =
          (X + Y + u • Z) * k u := by
        calc ((X * NormedSpace.exp (u • X)) * NormedSpace.exp (u • Y) +
              NormedSpace.exp (u • X) * (Y * NormedSpace.exp (u • Y))) *
                NormedSpace.exp ((-(u ^ 2 / 2)) • Z)
            = ((X * NormedSpace.exp (u • X)) * NormedSpace.exp (u • Y) +
                ((NormedSpace.exp (u • X) * Y) * NormedSpace.exp (u • Y))) *
                  NormedSpace.exp ((-(u ^ 2 / 2)) • Z) := by noncomm_ring
          _ = ((X * NormedSpace.exp (u • X)) * NormedSpace.exp (u • Y) +
                (((Y + u • Z) * NormedSpace.exp (u • X)) * NormedSpace.exp (u • Y))) *
                  NormedSpace.exp ((-(u ^ 2 / 2)) • Z) := by rw [hpush]
          _ = (X + Y + u • Z) * k u := by
              dsimp only [k]; noncomm_ring
      have hterm2 : (NormedSpace.exp (u • X) * NormedSpace.exp (u • Y)) *
            ((-u) • (NormedSpace.exp ((-(u ^ 2 / 2)) • Z) * Z)) =
          (-(u • Z)) * k u := by
        calc (NormedSpace.exp (u • X) * NormedSpace.exp (u • Y)) *
              ((-u) • (NormedSpace.exp ((-(u ^ 2 / 2)) • Z) * Z))
            = (-u) • (k u * Z) := by
              dsimp only [k]; rw [mul_smul_comm, ← mul_assoc]
          _ = (-u) • (Z * k u) := by rw [hcommZ.eq]
          _ = (-(u • Z)) * k u := by rw [← smul_mul_assoc, neg_smul]
      rw [hterm1, hterm2, ← add_mul]
      congr 1
      abel
    rw [hval] at htot
    exact htot
  have hh_deriv : ∀ u : ℝ, HasDerivAt h 0 u := fun u => by
    have hleft : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • (X + Y)))
        (NormedSpace.exp ((-u) • (X + Y)) * (-(X + Y))) u := by
      have hneg := hasDerivAt_exp_smul_const (-(X + Y)) u
      have hfun : (fun s : ℝ => NormedSpace.exp (s • (-(X + Y)))) =
          (fun s : ℝ => NormedSpace.exp ((-s) • (X + Y))) := by
        funext s; rw [smul_neg, neg_smul]
      rw [hfun, smul_neg, ← neg_smul] at hneg
      exact hneg
    have hprod := hleft.mul (hk_deriv u)
    have hval : (NormedSpace.exp ((-u) • (X + Y)) * (-(X + Y))) * k u +
        NormedSpace.exp ((-u) • (X + Y)) * ((X + Y) * k u) = 0 := by
      noncomm_ring
    rw [hval] at hprod
    exact hprod
  have hh1 : h 1 = h 0 := is_const_of_deriv_eq_zero
    (fun u => (hh_deriv u).differentiableAt) (fun u => (hh_deriv u).deriv) 1 0
  have hh0 : h 0 = 1 := by
    simp [h, k, NormedSpace.exp_zero]
  rw [hh0] at hh1
  have hk1 : k 1 = NormedSpace.exp (X + Y) := by
    have hinv : NormedSpace.exp (X + Y) * NormedSpace.exp ((-(1 : ℝ)) • (X + Y)) = 1 := by
      rw [neg_smul, one_smul,
        ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (X + Y))),
        add_neg_cancel, NormedSpace.exp_zero]
    calc k 1 = 1 * k 1 := (one_mul _).symm
      _ = (NormedSpace.exp (X + Y) * NormedSpace.exp ((-(1 : ℝ)) • (X + Y))) * k 1 := by rw [hinv]
      _ = NormedSpace.exp (X + Y) * h 1 := by dsimp only [h]; rw [mul_assoc]
      _ = NormedSpace.exp (X + Y) * 1 := by rw [hh1]
      _ = NormedSpace.exp (X + Y) := mul_one _
  have hZinv : NormedSpace.exp ((-(1 ^ 2 / 2 : ℝ)) • Z) * NormedSpace.exp ((1 / 2 : ℝ) • Z) = 1 := by
    rw [← NormedSpace.exp_add_of_commute
      (((Commute.refl Z).smul_left _).smul_right _), ← add_smul]
    have hzero : -(1 ^ 2 / 2 : ℝ) + (1 / 2 : ℝ) = 0 := by ring
    rw [hzero, zero_smul, NormedSpace.exp_zero]
  have hcomm_XY_Z : Commute (X + Y) ((1 / 2 : ℝ) • Z) :=
    (hXZ.add_left hYZ).smul_right (1 / 2 : ℝ)
  calc NormedSpace.exp X * NormedSpace.exp Y
      = (NormedSpace.exp ((1 : ℝ) • X) * NormedSpace.exp ((1 : ℝ) • Y)) * 1 := by
        rw [one_smul, one_smul, mul_one]
    _ = (NormedSpace.exp ((1 : ℝ) • X) * NormedSpace.exp ((1 : ℝ) • Y)) *
          (NormedSpace.exp ((-(1 ^ 2 / 2 : ℝ)) • Z) * NormedSpace.exp ((1 / 2 : ℝ) • Z)) := by
        rw [hZinv]
    _ = k 1 * NormedSpace.exp ((1 / 2 : ℝ) • Z) := by dsimp only [k]; noncomm_ring
    _ = NormedSpace.exp (X + Y) * NormedSpace.exp ((1 / 2 : ℝ) • Z) := by rw [hk1]
    _ = NormedSpace.exp (X + Y + (1 / 2 : ℝ) • Z) :=
        (NormedSpace.exp_add_of_commute hcomm_XY_Z).symm

/-- 4-dimensional upper-triangular unital Banach `ℝ`-algebra realizing `H₃(ℝ)` faithfully as
matrices `[[s, x, z], [0, s, y], [0, 0, s]]` with the submultiplicative `ℓ¹`-norm. -/
private structure HeisUpper where
  s : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

private instance instAddCommGroupHeisUpper : AddCommGroup HeisUpper :=
  Equiv.addCommGroup
    (⟨fun a => (a.s, a.x, a.y, a.z), fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩ : HeisUpper ≃ ℝ × ℝ × ℝ × ℝ)

private noncomputable instance instRingHeisUpper : Ring HeisUpper where
  toAddCommGroup := instAddCommGroupHeisUpper
  mul a b := ⟨a.s * b.s, a.s * b.x + a.x * b.s, a.s * b.y + a.y * b.s,
    a.s * b.z + a.x * b.y + a.z * b.s⟩
  one := ⟨1, 0, 0, 0⟩
  natCast n := ⟨n, 0, 0, 0⟩
  intCast n := ⟨n, 0, 0, 0⟩
  mul_assoc a b c := by
    rcases a with ⟨as, ax, ay, az⟩; rcases b with ⟨bs, bx, by_, bz⟩; rcases c with ⟨cs, cx, cy, cz⟩
    change (⟨as * bs * cs,
      as * bs * cx + (as * bx + ax * bs) * cs,
      as * bs * cy + (as * by_ + ay * bs) * cs,
      as * bs * cz + (as * bx + ax * bs) * cy + (as * bz + ax * by_ + az * bs) * cs⟩ : HeisUpper) =
      ⟨as * (bs * cs),
      as * (bs * cx + bx * cs) + ax * (bs * cs),
      as * (bs * cy + by_ * cs) + ay * (bs * cs),
      as * (bs * cz + bx * cy + bz * cs) + ax * (bs * cy + by_ * cs) + az * (bs * cs)⟩
    congr 1 <;> ring
  one_mul a := by
    rcases a with ⟨as, ax, ay, az⟩
    change (⟨1 * as, 1 * ax + 0 * as, 1 * ay + 0 * as, 1 * az + 0 * ay + 0 * as⟩ : HeisUpper) =
      ⟨as, ax, ay, az⟩
    congr 1 <;> ring
  mul_one a := by
    rcases a with ⟨as, ax, ay, az⟩
    change (⟨as * 1, as * 0 + ax * 1, as * 0 + ay * 1, as * 0 + ax * 0 + az * 1⟩ : HeisUpper) =
      ⟨as, ax, ay, az⟩
    congr 1 <;> ring
  left_distrib a b c := by
    rcases a with ⟨as, ax, ay, az⟩; rcases b with ⟨bs, bx, by_, bz⟩; rcases c with ⟨cs, cx, cy, cz⟩
    change (⟨as * (bs + cs), as * (bx + cx) + ax * (bs + cs),
      as * (by_ + cy) + ay * (bs + cs),
      as * (bz + cz) + ax * (by_ + cy) + az * (bs + cs)⟩ : HeisUpper) =
      ⟨as * bs + as * cs, (as * bx + ax * bs) + (as * cx + ax * cs),
      (as * by_ + ay * bs) + (as * cy + ay * cs),
      (as * bz + ax * by_ + az * bs) + (as * cz + ax * cy + az * cs)⟩
    congr 1 <;> ring
  right_distrib a b c := by
    rcases a with ⟨as, ax, ay, az⟩; rcases b with ⟨bs, bx, by_, bz⟩; rcases c with ⟨cs, cx, cy, cz⟩
    change (⟨(as + bs) * cs, (as + bs) * cx + (ax + bx) * cs,
      (as + bs) * cy + (ay + by_) * cs,
      (as + bs) * cz + (ax + bx) * cy + (az + bz) * cs⟩ : HeisUpper) =
      ⟨as * cs + bs * cs, (as * cx + ax * cs) + (bs * cx + bx * cs),
      (as * cy + ay * cs) + (bs * cy + by_ * cs),
      (as * cz + ax * cy + az * cs) + (bs * cz + bx * cy + bz * cs)⟩
    congr 1 <;> ring
  zero_mul a := by
    rcases a with ⟨as, ax, ay, az⟩
    change (⟨0 * as, 0 * ax + 0 * as, 0 * ay + 0 * as, 0 * az + 0 * ay + 0 * as⟩ : HeisUpper) =
      ⟨0, 0, 0, 0⟩
    congr 1 <;> ring
  mul_zero a := by
    rcases a with ⟨as, ax, ay, az⟩
    change (⟨as * 0, as * 0 + ax * 0, as * 0 + ay * 0, as * 0 + ax * 0 + az * 0⟩ : HeisUpper) =
      ⟨0, 0, 0, 0⟩
    congr 1 <;> ring
  natCast_zero := by change (⟨(0 : ℕ), 0, 0, 0⟩ : HeisUpper) = ⟨0, 0, 0, 0⟩; simp
  natCast_succ n := by
    change (⟨((n + 1 : ℕ) : ℝ), 0, 0, 0⟩ : HeisUpper) = ⟨(n : ℝ) + 1, 0 + 0, 0 + 0, 0 + 0⟩
    push_cast; congr 1 <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    change (⟨((Int.negSucc n : ℤ) : ℝ), 0, 0, 0⟩ : HeisUpper) =
      ⟨-((n + 1 : ℕ) : ℝ), -0, -0, -0⟩
    push_cast; congr 1 <;> ring

private noncomputable instance instNormedRingHeisUpper : NormedRing HeisUpper where
  norm a := |a.s| + |a.x| + |a.y| + |a.z|
  dist a b := |a.s - b.s| + |a.x - b.x| + |a.y - b.y| + |a.z - b.z|
  dist_self a := by simp
  dist_comm a b := by
    simp only [abs_sub_comm]
  dist_triangle a b c := by
    have h1 := abs_sub_le a.s b.s c.s
    have h2 := abs_sub_le a.x b.x c.x
    have h3 := abs_sub_le a.y b.y c.y
    have h4 := abs_sub_le a.z b.z c.z
    linarith
  eq_of_dist_eq_zero {a b} h := by
    have h1 : 0 ≤ |a.s - b.s| := abs_nonneg _
    have h2 : 0 ≤ |a.x - b.x| := abs_nonneg _
    have h3 : 0 ≤ |a.y - b.y| := abs_nonneg _
    have h4 : 0 ≤ |a.z - b.z| := abs_nonneg _
    have hs : a.s = b.s := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
    have hx : a.x = b.x := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
    have hy : a.y = b.y := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
    have hz : a.z = b.z := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
    cases a; cases b; simp_all
  dist_eq a b := by
    change |a.s - b.s| + |a.x - b.x| + |a.y - b.y| + |a.z - b.z| =
      |(-a.s + b.s)| + |(-a.x + b.x)| + |(-a.y + b.y)| + |(-a.z + b.z)|
    have e1 : |a.s - b.s| = |-a.s + b.s| := by rw [← abs_neg]; congr 1; ring
    have e2 : |a.x - b.x| = |-a.x + b.x| := by rw [← abs_neg]; congr 1; ring
    have e3 : |a.y - b.y| = |-a.y + b.y| := by rw [← abs_neg]; congr 1; ring
    have e4 : |a.z - b.z| = |-a.z + b.z| := by rw [← abs_neg]; congr 1; ring
    rw [e1, e2, e3, e4]
  norm_mul_le a b := by
    change |a.s * b.s| + |a.s * b.x + a.x * b.s| + |a.s * b.y + a.y * b.s| +
      |a.s * b.z + a.x * b.y + a.z * b.s| ≤
      (|a.s| + |a.x| + |a.y| + |a.z|) * (|b.s| + |b.x| + |b.y| + |b.z|)
    have h1 : |a.s * b.s| = |a.s| * |b.s| := abs_mul _ _
    have h2 : |a.s * b.x + a.x * b.s| ≤ |a.s| * |b.x| + |a.x| * |b.s| := by
      calc |a.s * b.x + a.x * b.s| ≤ |a.s * b.x| + |a.x * b.s| := abs_add_le _ _
        _ = |a.s| * |b.x| + |a.x| * |b.s| := by rw [abs_mul, abs_mul]
    have h3 : |a.s * b.y + a.y * b.s| ≤ |a.s| * |b.y| + |a.y| * |b.s| := by
      calc |a.s * b.y + a.y * b.s| ≤ |a.s * b.y| + |a.y * b.s| := abs_add_le _ _
        _ = |a.s| * |b.y| + |a.y| * |b.s| := by rw [abs_mul, abs_mul]
    have h4 : |a.s * b.z + a.x * b.y + a.z * b.s| ≤
        |a.s| * |b.z| + |a.x| * |b.y| + |a.z| * |b.s| := by
      calc |a.s * b.z + a.x * b.y + a.z * b.s|
          ≤ |a.s * b.z + a.x * b.y| + |a.z * b.s| := abs_add_le _ _
        _ ≤ |a.s * b.z| + |a.x * b.y| + |a.z * b.s| := by linarith [abs_add_le (a.s * b.z) (a.x * b.y)]
        _ = |a.s| * |b.z| + |a.x| * |b.y| + |a.z| * |b.s| := by rw [abs_mul, abs_mul, abs_mul]
    have p1 : 0 ≤ |a.x| * |b.x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have p2 : 0 ≤ |a.x| * |b.z| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have p3 : 0 ≤ |a.y| * |b.x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have p4 : 0 ≤ |a.y| * |b.y| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have p5 : 0 ≤ |a.y| * |b.z| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have p6 : 0 ≤ |a.z| * |b.x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have p7 : 0 ≤ |a.z| * |b.y| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have p8 : 0 ≤ |a.z| * |b.z| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith

private noncomputable instance instNormedAlgebraHeisUpper : NormedAlgebra ℝ HeisUpper where
  smul c a := ⟨c * a.s, c * a.x, c * a.y, c * a.z⟩
  algebraMap :=
    { toFun := fun c => ⟨c, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun c d => by
        change (⟨c * d, 0, 0, 0⟩ : HeisUpper) = ⟨c * d, c * 0 + 0 * d, c * 0 + 0 * d, c * 0 + 0 * 0 + 0 * d⟩
        congr 1 <;> ring
      map_zero' := rfl
      map_add' := fun c d => by
        change (⟨c + d, 0, 0, 0⟩ : HeisUpper) = ⟨c + d, 0 + 0, 0 + 0, 0 + 0⟩
        congr 1 <;> ring }
  commutes' c a := by
    rcases a with ⟨as, ax, ay, az⟩
    change (⟨c * as, c * ax + 0 * as, c * ay + 0 * as, c * az + 0 * ay + 0 * as⟩ : HeisUpper) =
      ⟨as * c, as * 0 + ax * c, as * 0 + ay * c, as * 0 + ax * 0 + az * c⟩
    congr 1 <;> ring
  smul_def' c a := by
    rcases a with ⟨as, ax, ay, az⟩
    change (⟨c * as, c * ax, c * ay, c * az⟩ : HeisUpper) =
      ⟨c * as, c * ax + 0 * as, c * ay + 0 * as, c * az + 0 * ay + 0 * as⟩
    congr 1 <;> ring
  norm_smul_le c a := by
    change |c * a.s| + |c * a.x| + |c * a.y| + |c * a.z| ≤
      ‖c‖ * (|a.s| + |a.x| + |a.y| + |a.z|)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, Real.norm_eq_abs]
    linarith

private instance instCompleteSpaceHeisUpper : CompleteSpace HeisUpper := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hs : CauchySeq (fun n => (u n).s) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    change |(u m).s - (u n).s| + |(u m).x - (u n).x| + |(u m).y - (u n).y| + |(u m).z - (u n).z| < ε at h
    rw [Real.dist_eq]
    linarith [abs_nonneg ((u m).x - (u n).x), abs_nonneg ((u m).y - (u n).y),
      abs_nonneg ((u m).z - (u n).z)]
  have hx : CauchySeq (fun n => (u n).x) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    change |(u m).s - (u n).s| + |(u m).x - (u n).x| + |(u m).y - (u n).y| + |(u m).z - (u n).z| < ε at h
    rw [Real.dist_eq]
    linarith [abs_nonneg ((u m).s - (u n).s), abs_nonneg ((u m).y - (u n).y),
      abs_nonneg ((u m).z - (u n).z)]
  have hy : CauchySeq (fun n => (u n).y) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    change |(u m).s - (u n).s| + |(u m).x - (u n).x| + |(u m).y - (u n).y| + |(u m).z - (u n).z| < ε at h
    rw [Real.dist_eq]
    linarith [abs_nonneg ((u m).s - (u n).s), abs_nonneg ((u m).x - (u n).x),
      abs_nonneg ((u m).z - (u n).z)]
  have hz : CauchySeq (fun n => (u n).z) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    change |(u m).s - (u n).s| + |(u m).x - (u n).x| + |(u m).y - (u n).y| + |(u m).z - (u n).z| < ε at h
    rw [Real.dist_eq]
    linarith [abs_nonneg ((u m).s - (u n).s), abs_nonneg ((u m).x - (u n).x),
      abs_nonneg ((u m).y - (u n).y)]
  rcases cauchySeq_tendsto_of_complete hs with ⟨ls, hls⟩
  rcases cauchySeq_tendsto_of_complete hx with ⟨lx, hlx⟩
  rcases cauchySeq_tendsto_of_complete hy with ⟨ly, hly⟩
  rcases cauchySeq_tendsto_of_complete hz with ⟨lz, hlz⟩
  refine ⟨⟨ls, lx, ly, lz⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hls hlx hly hlz ⊢
  intro ε hε
  rcases hls (ε / 4) (by linarith) with ⟨Ns, hNs⟩
  rcases hlx (ε / 4) (by linarith) with ⟨Nx, hNx⟩
  rcases hly (ε / 4) (by linarith) with ⟨Ny, hNy⟩
  rcases hlz (ε / 4) (by linarith) with ⟨Nz, hNz⟩
  refine ⟨max (max Ns Nx) (max Ny Nz), fun n hn => ?_⟩
  have h1 := hNs n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have h2 := hNx n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have h3 := hNy n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have h4 := hNz n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  rw [Real.dist_eq] at h1 h2 h3 h4
  change |(u n).s - ls| + |(u n).x - lx| + |(u n).y - ly| + |(u n).z - lz| < ε
  linarith

private noncomputable instance instLieRingHeisUpper : LieRing HeisUpper :=
  LieRing.ofAssociativeRing

private noncomputable instance instLieAlgebraHeisUpper : LieAlgebra ℝ HeisUpper :=
  LieAlgebra.ofAssociativeAlgebra

private noncomputable def heisUpperRep : HeisenbergLie →ₗ⁅ℝ⁆ HeisUpper where
  toFun u := ⟨0, u.x, u.y, u.z⟩
  map_add' u v := by cases u; cases v; change (⟨0, _, _, _⟩ : HeisUpper) = ⟨0 + 0, _, _, _⟩; congr 1; ring
  map_smul' c u := by cases u; change (⟨0, _, _, _⟩ : HeisUpper) = ⟨c * 0, _, _, _⟩; congr 1; ring
  map_lie' {u v} := by
    rcases u with ⟨ux, uy, uz⟩; rcases v with ⟨vx, vy, vz⟩
    change (⟨0, 0, 0, ux * vy - uy * vx⟩ : HeisUpper) =
      ⟨0 * 0 - 0 * 0, (0 * vx + ux * 0) - (0 * ux + vx * 0),
        (0 * vy + uy * 0) - (0 * uy + vy * 0),
        (0 * vz + ux * vy + uz * 0) - (0 * uz + vx * uy + vz * 0)⟩
    congr 1 <;> ring

private lemma heisUpper_exp_nilp (x y z : ℝ) :
    NormedSpace.exp (⟨0, x, y, z⟩ : HeisUpper) = ⟨1, x, y, z + (1 / 2 : ℝ) * (x * y)⟩ := by
  let a : HeisUpper := ⟨0, x, y, z⟩
  have ha2 : a ^ 2 = ⟨0, 0, 0, x * y⟩ := by
    rw [sq]
    change (⟨0 * 0, 0 * x + x * 0, 0 * y + y * 0, 0 * z + x * y + z * 0⟩ : HeisUpper) =
      ⟨0, 0, 0, x * y⟩
    congr 1 <;> ring
  have ha3 : a ^ 3 = 0 := by
    rw [pow_succ, ha2]
    change (⟨0 * 0, 0 * x + 0 * 0, 0 * y + 0 * 0, 0 * z + 0 * y + (x * y) * 0⟩ : HeisUpper) =
      ⟨0, 0, 0, 0⟩
    congr 1 <;> ring
  have ha_ge3 : ∀ n : ℕ, 3 ≤ n → a ^ n = 0 := fun n hn => by
    rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
    rw [pow_add, ha3, zero_mul]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    have h3 : 3 ≤ n := by
      simp only [Finset.mem_range, not_lt] at hn
      exact hn
    rw [ha_ge3 n h3, smul_zero])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [pow_zero, pow_one, ha2]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
  change (⟨(1 : ℝ)⁻¹ * 1 + (1 : ℝ)⁻¹ * 0 + (2 : ℝ)⁻¹ * 0,
    (1 : ℝ)⁻¹ * 0 + (1 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹ * 0,
    (1 : ℝ)⁻¹ * 0 + (1 : ℝ)⁻¹ * y + (2 : ℝ)⁻¹ * 0,
    (1 : ℝ)⁻¹ * 0 + (1 : ℝ)⁻¹ * z + (2 : ℝ)⁻¹ * (x * y)⟩ : HeisUpper) =
    ⟨1, x, y, z + (1 / 2 : ℝ) * (x * y)⟩
  congr 1 <;> ring

private noncomputable def heisenbergPhi :
    HeisenbergGroup →*
      Units (ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)) where
  toFun g := amExp (amCanon (UniversalEnvelopingAlgebra.ι ℝ (⟨g.x, g.y, g.z⟩ : HeisenbergLie)))
  map_one' := by
    apply Units.ext; apply Subtype.ext; funext p
    change NormedSpace.exp ((amCanon (UniversalEnvelopingAlgebra.ι ℝ (⟨0, 0, 0⟩ : HeisenbergLie))).val p) = 1
    have h0 : (⟨0, 0, 0⟩ : HeisenbergLie) = 0 := rfl
    rw [h0, map_zero, map_zero]
    exact NormedSpace.exp_zero
  map_mul' g h := by
    let _ : LieRing (UniversalEnvelopingAlgebra ℝ HeisenbergLie) := LieRing.ofAssociativeRing
    apply Units.ext; apply Subtype.ext; funext p
    let u : HeisenbergLie := ⟨g.x, g.y, g.z⟩
    let v : HeisenbergLie := ⟨h.x, h.y, h.z⟩
    let w : HeisenbergLie := ⁅u, v⁆
    let X : BanachAlg (UniversalEnvelopingAlgebra ℝ HeisenbergLie) p :=
      (amCanon (UniversalEnvelopingAlgebra.ι ℝ u)).val p
    let Y : BanachAlg (UniversalEnvelopingAlgebra ℝ HeisenbergLie) p :=
      (amCanon (UniversalEnvelopingAlgebra.ι ℝ v)).val p
    let Z : BanachAlg (UniversalEnvelopingAlgebra ℝ HeisenbergLie) p :=
      (amCanon (UniversalEnvelopingAlgebra.ι ℝ w)).val p
    have hXY : X * Y - Y * X = Z := by
      have hlie : UniversalEnvelopingAlgebra.ι ℝ u * UniversalEnvelopingAlgebra.ι ℝ v -
          UniversalEnvelopingAlgebra.ι ℝ v * UniversalEnvelopingAlgebra.ι ℝ u =
          UniversalEnvelopingAlgebra.ι ℝ w :=
        ((UniversalEnvelopingAlgebra.ι ℝ).map_lie u v).symm
      have hmap : amCanon (UniversalEnvelopingAlgebra.ι ℝ u * UniversalEnvelopingAlgebra.ι ℝ v -
          UniversalEnvelopingAlgebra.ι ℝ v * UniversalEnvelopingAlgebra.ι ℝ u) =
          amCanon (UniversalEnvelopingAlgebra.ι ℝ w) :=
        congrArg amCanon hlie
      rw [map_sub, map_mul, map_mul] at hmap
      exact congrArg (fun f : ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie) => f.val p) hmap
    have hXZ : Commute X Z := by
      have huw : ⁅u, w⁆ = 0 := by
        change (⟨0, 0, u.x * 0 - u.y * 0⟩ : HeisenbergLie) = ⟨0, 0, 0⟩
        congr 1; ring
      have hlie : UniversalEnvelopingAlgebra.ι ℝ u * UniversalEnvelopingAlgebra.ι ℝ w -
          UniversalEnvelopingAlgebra.ι ℝ w * UniversalEnvelopingAlgebra.ι ℝ u = 0 := by
        have h1 : UniversalEnvelopingAlgebra.ι ℝ u * UniversalEnvelopingAlgebra.ι ℝ w -
            UniversalEnvelopingAlgebra.ι ℝ w * UniversalEnvelopingAlgebra.ι ℝ u =
            UniversalEnvelopingAlgebra.ι ℝ ⁅u, w⁆ :=
          ((UniversalEnvelopingAlgebra.ι ℝ).map_lie u w).symm
        rw [huw, map_zero] at h1
        exact h1
      have hmap := congrArg amCanon hlie
      rw [map_sub, map_mul, map_mul, map_zero] at hmap
      have hsub : X * Z - Z * X = 0 :=
        congrArg (fun f : ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie) => f.val p) hmap
      exact sub_eq_zero.mp hsub
    have hYZ : Commute Y Z := by
      have hvw : ⁅v, w⁆ = 0 := by
        change (⟨0, 0, v.x * 0 - v.y * 0⟩ : HeisenbergLie) = ⟨0, 0, 0⟩
        congr 1; ring
      have hlie : UniversalEnvelopingAlgebra.ι ℝ v * UniversalEnvelopingAlgebra.ι ℝ w -
          UniversalEnvelopingAlgebra.ι ℝ w * UniversalEnvelopingAlgebra.ι ℝ v = 0 := by
        have h1 : UniversalEnvelopingAlgebra.ι ℝ v * UniversalEnvelopingAlgebra.ι ℝ w -
            UniversalEnvelopingAlgebra.ι ℝ w * UniversalEnvelopingAlgebra.ι ℝ v =
            UniversalEnvelopingAlgebra.ι ℝ ⁅v, w⁆ :=
          ((UniversalEnvelopingAlgebra.ι ℝ).map_lie v w).symm
        rw [hvw, map_zero] at h1
        exact h1
      have hmap := congrArg amCanon hlie
      rw [map_sub, map_mul, map_mul, map_zero] at hmap
      have hsub : Y * Z - Z * Y = 0 :=
        congrArg (fun f : ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie) => f.val p) hmap
      exact sub_eq_zero.mp hsub
    have hbch := heisenberg_bch X Y Z hXY hXZ hYZ
    have hgh : (⟨(g * h).x, (g * h).y, (g * h).z⟩ : HeisenbergLie) =
        u + v + (1 / 2 : ℝ) • w := by
      change (⟨g.x + h.x, g.y + h.y, g.z + h.z + (1 / 2 : ℝ) * (g.x * h.y - g.y * h.x)⟩ :
        HeisenbergLie) =
        ⟨g.x + h.x + (1 / 2 : ℝ) * 0, g.y + h.y + (1 / 2 : ℝ) * 0,
          g.z + h.z + (1 / 2 : ℝ) * (g.x * h.y - g.y * h.x)⟩
      congr 1 <;> ring
    change NormedSpace.exp ((amCanon (UniversalEnvelopingAlgebra.ι ℝ ⟨(g * h).x, (g * h).y, (g * h).z⟩)).val p) =
      NormedSpace.exp X * NormedSpace.exp Y
    rw [hgh, map_add, map_add, map_smul, map_add, map_add, map_smul]
    exact hbch.symm

private lemma heisenberg_lie_injective :
    Function.Injective (fun u : HeisenbergLie =>
      amCanon (UniversalEnvelopingAlgebra.ι ℝ u)) := by
  let φ : UniversalEnvelopingAlgebra ℝ HeisenbergLie →ₐ[ℝ] HeisUpper :=
    UniversalEnvelopingAlgebra.lift ℝ heisUpperRep
  intro u v huv
  have h1 := congrArg (amUniversal φ) huv
  rw [amUniversal_comp, amUniversal_comp] at h1
  have hu : φ (UniversalEnvelopingAlgebra.ι ℝ u) = heisUpperRep u :=
    UniversalEnvelopingAlgebra.lift_ι_apply (R := ℝ) heisUpperRep u
  have hv : φ (UniversalEnvelopingAlgebra.ι ℝ v) = heisUpperRep v :=
    UniversalEnvelopingAlgebra.lift_ι_apply (R := ℝ) heisUpperRep v
  rw [hu, hv] at h1
  cases u; cases v
  cases h1
  rfl

private lemma heisenberg_group_injective : Function.Injective heisenbergPhi := by
  let φ : UniversalEnvelopingAlgebra ℝ HeisenbergLie →ₐ[ℝ] HeisUpper :=
    UniversalEnvelopingAlgebra.lift ℝ heisUpperRep
  intro g h hgh
  have hval : (heisenbergPhi g : ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)) =
      (heisenbergPhi h : ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)) :=
    congrArg Units.val hgh
  have h1 := congrArg (amUniversal φ) hval
  change amUniversal φ (amExp (amCanon (UniversalEnvelopingAlgebra.ι ℝ (⟨g.x, g.y, g.z⟩ : HeisenbergLie))) :
      ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)) =
    amUniversal φ (amExp (amCanon (UniversalEnvelopingAlgebra.ι ℝ (⟨h.x, h.y, h.z⟩ : HeisenbergLie))) :
      ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)) at h1
  rw [amUniversal_exp, amUniversal_exp, amUniversal_comp, amUniversal_comp] at h1
  have hg : φ (UniversalEnvelopingAlgebra.ι ℝ (⟨g.x, g.y, g.z⟩ : HeisenbergLie)) = ⟨0, g.x, g.y, g.z⟩ :=
    UniversalEnvelopingAlgebra.lift_ι_apply (R := ℝ) heisUpperRep (⟨g.x, g.y, g.z⟩ : HeisenbergLie)
  have hh : φ (UniversalEnvelopingAlgebra.ι ℝ (⟨h.x, h.y, h.z⟩ : HeisenbergLie)) = ⟨0, h.x, h.y, h.z⟩ :=
    UniversalEnvelopingAlgebra.lift_ι_apply (R := ℝ) heisUpperRep (⟨h.x, h.y, h.z⟩ : HeisenbergLie)
  rw [hg, hh, heisUpper_exp_nilp, heisUpper_exp_nilp] at h1
  rcases g with ⟨gx, gy, gz⟩
  rcases h with ⟨hx, hy, hz⟩
  have hx' : gx = hx := congrArg HeisUpper.x h1
  have hy' : gy = hy := congrArg HeisUpper.y h1
  have hz' : gz + (1 / 2 : ℝ) * (gx * gy) = hz + (1 / 2 : ℝ) * (hx * hy) :=
    congrArg HeisUpper.z h1
  subst hx'; subst hy'
  have hz'' : gz = hz := by linarith
  subst hz''
  rfl

/-!
## Part 3: Sharp Banach-Algebra Obstructions (Nilpotency of 𝔰𝔩₂ Root Vectors & Wintner–Wielandt)
-/

private lemma ad_pow_eigenvector {A : Type} [Ring A] [Algebra ℝ A]
    (H X : A) (c : ℝ) (hHX : H * X - X * H = c • X) :
    ∀ n : ℕ, H * X ^ n - X ^ n * H = ((n : ℝ) * c) • X ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := ad_pow_eigenvector H X c hHX n
    have hstep : H * X ^ (n + 1) - X ^ (n + 1) * H =
        (H * X ^ n - X ^ n * H) * X + X ^ n * (H * X - X * H) := by
      rw [pow_succ]; noncomm_ring
    rw [hstep, ih, hHX, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
    congr 1
    push_cast
    ring

private lemma sl2_nilpotent_root {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    (H E : A) (c : ℝ) (hc : c ≠ 0) (hHE : H * E - E * H = c • E) :
    ∀ n : ℕ, (2 * ‖H‖) / |c| < (n : ℝ) → E ^ n = 0 := fun n hn => by
  have hcomm := ad_pow_eigenvector H E c hHE n
  have hnorm : ‖((n : ℝ) * c) • E ^ n‖ ≤ (2 * ‖H‖) * ‖E ^ n‖ := by
    rw [← hcomm]
    calc ‖H * E ^ n - E ^ n * H‖
        ≤ ‖H * E ^ n‖ + ‖E ^ n * H‖ := norm_sub_le _ _
      _ ≤ ‖H‖ * ‖E ^ n‖ + ‖E ^ n‖ * ‖H‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (2 * ‖H‖) * ‖E ^ n‖ := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hnorm
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hstrict : 2 * ‖H‖ < (n : ℝ) * |c| := (div_lt_iff₀ hc_pos).mp hn
  by_contra hne
  have hpos : 0 < ‖E ^ n‖ := norm_pos_iff.mpr hne
  have hle : (n : ℝ) * |c| ≤ 2 * ‖H‖ := le_of_mul_le_mul_right hnorm hpos
  linarith

private lemma heisenberg_comm_pow {A : Type} [Ring A] [Algebra ℝ A]
    (X Y : A) (hXY : X * Y - Y * X = 1) :
    ∀ n : ℕ, X * Y ^ (n + 1) - Y ^ (n + 1) * X = ((n + 1 : ℕ) : ℝ) • Y ^ n
  | 0 => by simp [hXY]
  | n + 1 => by
    have ih := heisenberg_comm_pow X Y hXY n
    have hstep : X * Y ^ (n + 2) - Y ^ (n + 2) * X =
        (X * Y ^ (n + 1) - Y ^ (n + 1) * X) * Y + Y ^ (n + 1) * (X * Y - Y * X) := by
      rw [pow_succ]; noncomm_ring
    rw [hstep, ih, hXY, smul_mul_assoc, ← pow_succ, mul_one]
    have hadd : ((n + 1 : ℕ) : ℝ) • Y ^ (n + 1) + Y ^ (n + 1) =
        (((n + 1 : ℕ) : ℝ) + 1) • Y ^ (n + 1) := by
      rw [add_smul, one_smul]
    rw [hadd]
    congr 1
    push_cast
    ring

private lemma wintner_wielandt {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [Nontrivial A] (X Y : A) : X * Y - Y * X ≠ 1 := by
  intro hXY
  have hpow_ne : ∀ n : ℕ, Y ^ n ≠ 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hzero
      have hcomm := heisenberg_comm_pow X Y hXY n
      rw [hzero, mul_zero, zero_mul, sub_self] at hcomm
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hYn : Y ^ n = 0 := by
        have hsm := congrArg (((n + 1 : ℕ) : ℝ)⁻¹ • ·) hcomm.symm
        rw [smul_smul, inv_mul_cancel₀ hpos, one_smul, smul_zero] at hsm
        exact hsm
      exact ih hYn
  let n : ℕ := Nat.floor (2 * ‖X‖ * ‖Y‖) + 1
  have hcomm := heisenberg_comm_pow X Y hXY n
  have hnorm : ((n + 1 : ℕ) : ℝ) * ‖Y ^ n‖ ≤ (2 * ‖X‖ * ‖Y‖) * ‖Y ^ n‖ := by
    have h1 : ‖((n + 1 : ℕ) : ℝ) • Y ^ n‖ = ((n + 1 : ℕ) : ℝ) * ‖Y ^ n‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [← h1, ← hcomm]
    calc ‖X * Y ^ (n + 1) - Y ^ (n + 1) * X‖
        ≤ ‖X * (Y ^ n * Y)‖ + ‖(Y ^ n * Y) * X‖ := by rw [pow_succ]; exact norm_sub_le _ _
      _ ≤ ‖X‖ * ‖Y ^ n * Y‖ + ‖Y ^ n * Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖X‖ * (‖Y ^ n‖ * ‖Y‖) + (‖Y ^ n‖ * ‖Y‖) * ‖X‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (2 * ‖X‖ * ‖Y‖) * ‖Y ^ n‖ := by ring
  have hpos : 0 < ‖Y ^ n‖ := norm_pos_iff.mpr (hpow_ne n)
  have hle : ((n + 1 : ℕ) : ℝ) ≤ 2 * ‖X‖ * ‖Y‖ := le_of_mul_le_mul_right hnorm hpos
  have hlt : 2 * ‖X‖ * ‖Y‖ < (n : ℝ) := by
    simpa [n] using Nat.lt_floor_add_one (2 * ‖X‖ * ‖Y‖)
  push_cast at hle
  linarith

end OMA.P_mo_514092

open OMA.S_mo_514092 OMA.P_mo_514092 in
theorem OMA.solution : type_of% @OMA.S_mo_514092.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    refine ⟨amRing, amAlgebra, amCanon, amExp, ?_, ?_, ?_, ?_⟩
    · intro r p; rfl
    · intro x p; rfl
    · exact amExp_add_of_commute
    · intro A _ _ _ φ
      exact ⟨amUniversal φ, amUniversal_comp φ, amUniversal_exp φ⟩
  · refine ⟨amRing, amAlgebra, amCanon, heisenbergPhi,
      heisenberg_lie_injective, heisenberg_group_injective, ?_⟩
    intro g p
    rfl
  · intro A _ _ _
    refine ⟨?_, ?_⟩
    · intro H E F hHE hHF _
      let n : ℕ := Nat.floor ‖H‖ + 1
      have hn_pos : 0 < n := Nat.succ_pos _
      have hn_gt : ‖H‖ < (n : ℝ) := by
        simpa [n] using Nat.lt_floor_add_one ‖H‖
      have hE : E ^ n = 0 := sl2_nilpotent_root H E 2 (by norm_num) hHE n (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith)
      have hF : F ^ n = 0 := sl2_nilpotent_root H F (-2) (by norm_num) hHF n (by
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith)
      exact ⟨n, hn_pos, hE, hF⟩
    · intro hnt X Y
      exact @wintner_wielandt A _ _ hnt X Y
