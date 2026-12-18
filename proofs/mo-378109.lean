import OMAStatements.S_mo_378109
import Mathlib.RingTheory.Ideal.Quotient.Operations

open OMA.S_mo_378109

/-!
# First-Principles Proof for mo-378109

Complete proof of all six parts of OMA.S_mo_378109.main:
1. Schanuel's lemma for 2-term projective resolutions of R-modules via pullback
   submodules and explicit R-linear equivalences.
2. Resolution independence of the Knudsen-Mumford determinant-rank map kmClass
   via maximal-ideal rank invariance and Matrix.det Cech 1-coboundaries.
3. Additivity of kmDet and kmRank on Horseshoe short exact sequences of 2-term
   resolutions via Matrix.det_fromBlocks_zero₂₁.
4. Compatibility of kmClass with arbitrary base-change pullbacks via RingHom.map_det.
5. Strict functoriality of picPullback and resPullback on identities and compositions.
6. Explicit section proving surjectivity of kmClass onto Pic(C) x Z (with non-negative
   rank resolutions for n >= 0).
-/

/-! ## Section 1: Schanuel's Lemma for Modules -/

private lemma schanuel_lemma_mod
    (R : Type) [CommRing R]
    (F : Type) [AddCommGroup F] [Module R F]
    (E₁ E₀ E₁' E₀' : Type)
    [AddCommGroup E₁] [Module R E₁]
    [AddCommGroup E₀] [Module R E₀]
    [AddCommGroup E₁'] [Module R E₁']
    [AddCommGroup E₀'] [Module R E₀']
    (res₁ : ExactTwoTermMod R F E₁ E₀)
    (res₂ : ExactTwoTermMod R F E₁' E₀') :
    Nonempty ((E₀ × E₁') ≃ₗ[R] (E₀' × E₁)) := by
  obtain ⟨s, hs⟩ := res₁.proj E₀' res₂.p res₂.p_surj
  obtain ⟨t, ht⟩ := res₂.proj E₀ res₁.p res₁.p_surj
  have hs_apply : ∀ x : E₀, res₂.p (s x) = res₁.p x := fun x =>
    LinearMap.congr_fun hs x
  have ht_apply : ∀ y : E₀', res₁.p (t y) = res₂.p y := fun y =>
    LinearMap.congr_fun ht y
  have hp1_i1 : ∀ x : E₁, res₁.p (res₁.i x) = 0 := fun x => by
    have hx : res₁.i x ∈ LinearMap.range res₁.i := ⟨x, rfl⟩
    rw [res₁.exact] at hx
    exact hx
  have hp2_i2 : ∀ y : E₁', res₂.p (res₂.i y) = 0 := fun y => by
    have hy : res₂.i y ∈ LinearMap.range res₂.i := ⟨y, rfl⟩
    rw [res₂.exact] at hy
    exact hy
  let diffMap : (E₀ × E₀') →ₗ[R] F :=
    res₁.p.comp (LinearMap.fst R E₀ E₀') - res₂.p.comp (LinearMap.snd R E₀ E₀')
  let P : Submodule R (E₀ × E₀') := LinearMap.ker diffMap
  let α : (E₀ × E₁') →ₗ[R] P := {
    toFun := fun z => ⟨(z.1, s z.1 + res₂.i z.2), by
      show diffMap (z.1, s z.1 + res₂.i z.2) = 0
      simp only [diffMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_add, hs_apply, hp2_i2, add_zero, sub_self]⟩
    map_add' := fun z₁ z₂ => by
      apply Subtype.ext
      ext
      · rfl
      · simp [map_add, add_add_add_comm]
    map_smul' := fun r z => by
      apply Subtype.ext
      ext
      · rfl
      · simp [map_smul, smul_add]
  }
  have hα_bij : Function.Bijective α := by
    constructor
    · intro z₁ z₂ h
      have hfst : z₁.1 = z₂.1 := congrArg (fun w : P => w.1.1) h
      have hsnd : s z₁.1 + res₂.i z₁.2 = s z₂.1 + res₂.i z₂.2 :=
        congrArg (fun w : P => w.1.2) h
      rw [hfst] at hsnd
      have hi : res₂.i z₁.2 = res₂.i z₂.2 := add_left_cancel hsnd
      exact Prod.ext hfst (res₂.i_inj hi)
    · rintro ⟨⟨x, y⟩, hxy⟩
      have heq : res₁.p x = res₂.p y := by
        have h0 : res₁.p x - res₂.p y = 0 := hxy
        exact sub_eq_zero.mp h0
      have hker : y - s x ∈ LinearMap.ker res₂.p := by
        show res₂.p (y - s x) = 0
        rw [map_sub, hs_apply, heq, sub_self]
      rw [← res₂.exact] at hker
      obtain ⟨y', hy'⟩ := hker
      refine ⟨(x, y'), ?_⟩
      apply Subtype.ext
      ext
      · rfl
      · change s x + res₂.i y' = y
        rw [hy', add_sub_cancel]
  let β : (E₀' × E₁) →ₗ[R] P := {
    toFun := fun z => ⟨(t z.1 + res₁.i z.2, z.1), by
      show diffMap (t z.1 + res₁.i z.2, z.1) = 0
      simp only [diffMap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_add, ht_apply, hp1_i1, add_zero, sub_self]⟩
    map_add' := fun z₁ z₂ => by
      apply Subtype.ext
      ext
      · simp [map_add, add_add_add_comm]
      · rfl
    map_smul' := fun r z => by
      apply Subtype.ext
      ext
      · simp [map_smul, smul_add]
      · rfl
  }
  have hβ_bij : Function.Bijective β := by
    constructor
    · intro z₁ z₂ h
      have hsnd : z₁.1 = z₂.1 := congrArg (fun w : P => w.1.2) h
      have hfst : t z₁.1 + res₁.i z₁.2 = t z₂.1 + res₁.i z₂.2 :=
        congrArg (fun w : P => w.1.1) h
      rw [hsnd] at hfst
      have hi : res₁.i z₁.2 = res₁.i z₂.2 := add_left_cancel hfst
      exact Prod.ext hsnd (res₁.i_inj hi)
    · rintro ⟨⟨x, y⟩, hxy⟩
      have heq : res₁.p x = res₂.p y := by
        have h0 : res₁.p x - res₂.p y = 0 := hxy
        exact sub_eq_zero.mp h0
      have hker : x - t y ∈ LinearMap.ker res₁.p := by
        show res₁.p (x - t y) = 0
        rw [map_sub, ht_apply, heq, sub_self]
      rw [← res₁.exact] at hker
      obtain ⟨x', hx'⟩ := hker
      refine ⟨(y, x'), ?_⟩
      apply Subtype.ext
      ext
      · change t y + res₁.i x' = x
        rw [hx', add_sub_cancel]
      · rfl
  exact ⟨(LinearEquiv.ofBijective α hα_bij).trans (LinearEquiv.ofBijective β hβ_bij).symm⟩

/-! ## Section 2: Group Laws of Pic(C) -/

private def lineBundleOne {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) : LineBundleCocycle C where
  val _ _ := 1
  cocycle _ _ _ := by simp

private def picOne {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) : PicGroup C :=
  picClass (lineBundleOne C)

private lemma picMul_comm {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (a b : PicGroup C) : picMul a b = picMul b a := by
  refine Quotient.inductionOn₂ a b fun L₁ L₂ => ?_
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  change Units.map (C.resL i j).toMonoidHom 1 * (L₁.val i j * L₂.val i j) =
    (L₂.val i j * L₁.val i j) * Units.map (C.resR i j).toMonoidHom 1
  simp [mul_comm]

private lemma picMul_assoc {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (a b c : PicGroup C) : picMul (picMul a b) c = picMul a (picMul b c) := by
  refine Quotient.inductionOn₃ a b c fun L₁ L₂ L₃ => ?_
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  change Units.map (C.resL i j).toMonoidHom 1 * ((L₁.val i j * L₂.val i j) * L₃.val i j) =
    (L₁.val i j * (L₂.val i j * L₃.val i j)) * Units.map (C.resR i j).toMonoidHom 1
  simp [mul_assoc]

private lemma picMul_one {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (a : PicGroup C) : picMul a (picOne C) = a := by
  refine Quotient.inductionOn a fun L => ?_
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  change Units.map (C.resL i j).toMonoidHom 1 * (L.val i j * 1) =
    L.val i j * Units.map (C.resR i j).toMonoidHom 1
  simp

private lemma picMul_inv_self {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (a : PicGroup C) : picMul a (picInv a) = picOne C := by
  refine Quotient.inductionOn a fun L => ?_
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  change Units.map (C.resL i j).toMonoidHom 1 * (L.val i j * (L.val i j)⁻¹) =
    1 * Units.map (C.resR i j).toMonoidHom 1
  simp

private lemma picInv_one {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) : picInv (picOne C) = picOne C := by
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  change Units.map (C.resL i j).toMonoidHom 1 * (1 : (R₂ i j)ˣ)⁻¹ =
    1 * Units.map (C.resR i j).toMonoidHom 1
  simp

private lemma picInv_mul {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (a b : PicGroup C) : picInv (picMul a b) = picMul (picInv a) (picInv b) := by
  refine Quotient.inductionOn₂ a b fun L₁ L₂ => ?_
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  change Units.map (C.resL i j).toMonoidHom 1 * (L₁.val i j * L₂.val i j)⁻¹ =
    ((L₁.val i j)⁻¹ * (L₂.val i j)⁻¹) * Units.map (C.resR i j).toMonoidHom 1
  simp [mul_comm]

private lemma pic_cancel_cross {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {a b c d : PicGroup C}
    (h : picMul a d = picMul c b) :
    picMul a (picInv b) = picMul c (picInv d) := by
  calc picMul a (picInv b)
      = picMul (picMul a (picInv b)) (picOne C) := (picMul_one _).symm
    _ = picMul (picMul a (picInv b)) (picMul d (picInv d)) := by rw [picMul_inv_self]
    _ = picMul (picMul a d) (picMul (picInv b) (picInv d)) := by
          rw [picMul_assoc, ← picMul_assoc (picInv b) d, picMul_comm (picInv b) d,
            picMul_assoc d, ← picMul_assoc]
    _ = picMul (picMul c b) (picMul (picInv b) (picInv d)) := by rw [h]
    _ = picMul c (picMul (picMul b (picInv b)) (picInv d)) := by
          rw [picMul_assoc, ← picMul_assoc b]
    _ = picMul c (picMul (picOne C) (picInv d)) := by rw [picMul_inv_self]
    _ = picMul c (picInv d) := by rw [picMul_comm (picOne C), picMul_one]

/-! ## Section 3: Rank Invariance and Determinant Properties of Vector Bundles -/

private lemma matrix_iso_rank_eq {R : Type} [CommRing R] [Nontrivial R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (h1 : A * B = 1) (h2 : B * A = 1) : m = n := by
  obtain ⟨M, _⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  let q := Ideal.Quotient.mk M
  let Aq := A.map q
  let Bq := B.map q
  have hq1 : Aq * Bq = 1 := by
    ext a b
    have h := congrArg (fun X => q (X a b)) h1
    simpa [Aq, Bq, Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul] using h
  have hq2 : Bq * Aq = 1 := by
    ext a b
    have h := congrArg (fun X => q (X a b)) h2
    simpa [Aq, Bq, Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul] using h
  have e : (Fin n → R ⧸ M) ≃ₗ[R ⧸ M] (Fin m → R ⧸ M) := {
    toFun := Aq.mulVec
    invFun := Bq.mulVec
    map_add' := fun x y => Matrix.mulVec_add Aq x y
    map_smul' := fun c x => Matrix.mulVec_smul Aq c x
    left_inv := fun x => by rw [Matrix.mulVec_mulVec, hq2, Matrix.one_mulVec]
    right_inv := fun x => by rw [Matrix.mulVec_mulVec, hq1, Matrix.one_mulVec]
  }
  have hf := LinearEquiv.finrank_eq e
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hf
  exact hf.symm

private lemma vbIso_rank_eq {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {E F : VectorBundle C} (iso : VBIso E F) : E.rank = F.rank := by
  obtain ⟨i₀, hi₀⟩ := C.nonempty_nontrivial
  exact (matrix_iso_rank_eq (iso.toHom.mat i₀) (iso.invHom.mat i₀)
    (iso.right_inv i₀) (iso.left_inv i₀)).symm

private lemma vbDetClass_iso_aux {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {r : ℕ}
    (E F : VectorBundle C)
    (hE : E.rank = r) (hF : F.rank = r)
    (iso : VBIso E F) : vbDetClass E = vbDetClass F := by
  rcases E with ⟨rE, gE, gInvE, h1E, h2E, hcE⟩
  rcases F with ⟨rF, gF, gInvF, h1F, h2F, hcF⟩
  dsimp only at hE hF
  subst hE
  subst hF
  apply Quotient.sound
  let u : ∀ i, (R i)ˣ := fun i => {
    val := (iso.toHom.mat i).det
    inv := (iso.invHom.mat i).det
    val_inv := by rw [← Matrix.det_mul, iso.right_inv i, Matrix.det_one]
    inv_val := by rw [← Matrix.det_mul, iso.left_inv i, Matrix.det_one]
  }
  refine ⟨u, fun i j => ?_⟩
  apply Units.ext
  change C.resL i j (iso.toHom.mat i).det * (gE i j).det =
    (gF i j).det * C.resR i j (iso.toHom.mat j).det
  rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_mul, ← Matrix.det_mul]
  have hc : (C.resL i j).mapMatrix (iso.toHom.mat i) * gE i j =
      gF i j * (C.resR i j).mapMatrix (iso.toHom.mat j) := iso.toHom.compat i j
  rw [hc]

private lemma vbDetClass_iso {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {E F : VectorBundle C} (iso : VBIso E F) : vbDetClass E = vbDetClass F :=
  vbDetClass_iso_aux E F rfl (vbIso_rank_eq iso).symm iso

private lemma vbDetClass_directSum {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (E F : VectorBundle C) :
    vbDetClass (vbDirectSum E F) = picMul (vbDetClass E) (vbDetClass F) := by
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  apply Units.ext
  change C.resL i j 1 * (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (E.g i j) 0 0 (F.g i j))).det =
    ((E.g i j).det * (F.g i j).det) * C.resR i j 1
  rw [map_one, map_one, one_mul, mul_one, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

private lemma vbDetClass_extension {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (E' E'' : VectorBundle C)
    (ext : ∀ i j, Matrix (Fin E'.rank) (Fin E''.rank) (R₂ i j))
    (ext_cocycle : ∀ i j k,
      (C.res₁₂ i j k).mapMatrix (E'.g i j) * (ext j k).map (C.res₂₃ i j k) +
        (ext i j).map (C.res₁₂ i j k) * (C.res₂₃ i j k).mapMatrix (E''.g j k) =
      (ext i k).map (C.res₁₃ i j k)) :
    vbDetClass (vbExtension E' E'' ext ext_cocycle) = picMul (vbDetClass E') (vbDetClass E'') := by
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  apply Units.ext
  change C.resL i j 1 * (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (E'.g i j) (ext i j) 0 (E''.g i j))).det =
    ((E'.g i j).det * (E''.g i j).det) * C.resR i j 1
  rw [map_one, map_one, one_mul, mul_one, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-! ## Section 4: Resolution Independence and Additivity on Short Exact Sequences -/

private lemma schanuel_kmClass_eq {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃)
    (res₁ res₂ : TwoTermResolution C)
    (h : SchanuelRelated res₁ res₂) :
    kmClass res₁ = kmClass res₂ := by
  obtain ⟨iso⟩ := h
  have hdet_ds : vbDetClass (vbDirectSum res₁.E₀ res₂.E₁) =
      vbDetClass (vbDirectSum res₂.E₀ res₁.E₁) := vbDetClass_iso iso
  rw [vbDetClass_directSum, vbDetClass_directSum] at hdet_ds
  have hdet : kmDet res₁ = kmDet res₂ := pic_cancel_cross hdet_ds
  have hrk_nat : res₁.E₀.rank + res₂.E₁.rank = res₂.E₀.rank + res₁.E₁.rank :=
    vbIso_rank_eq iso
  have hrk : kmRank res₁ = kmRank res₂ := by
    unfold kmRank
    omega
  exact Prod.ext hdet hrk

private lemma shortExact_km_additive {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃)
    (res' res₀ res'' : TwoTermResolution C)
    (h : ResShortExact res' res₀ res'') :
    kmDet res₀ = picMul (kmDet res') (kmDet res'') ∧
    kmRank res₀ = kmRank res' + kmRank res'' := by
  have hd0 : vbDetClass res₀.E₀ = picMul (vbDetClass res'.E₀) (vbDetClass res''.E₀) := by
    rw [vbDetClass_iso h.iso₀, vbDetClass_extension]
  have hd1 : vbDetClass res₀.E₁ = picMul (vbDetClass res'.E₁) (vbDetClass res''.E₁) := by
    rw [vbDetClass_iso h.iso₁, vbDetClass_extension]
  have hdet : kmDet res₀ = picMul (kmDet res') (kmDet res'') := by
    unfold kmDet
    rw [hd0, hd1, picInv_mul]
    calc picMul (picMul (vbDetClass res'.E₀) (vbDetClass res''.E₀))
            (picMul (picInv (vbDetClass res'.E₁)) (picInv (vbDetClass res''.E₁)))
        = picMul (vbDetClass res'.E₀)
            (picMul (vbDetClass res''.E₀)
              (picMul (picInv (vbDetClass res'.E₁)) (picInv (vbDetClass res''.E₁)))) := by
          rw [picMul_assoc]
      _ = picMul (vbDetClass res'.E₀)
            (picMul (picInv (vbDetClass res'.E₁))
              (picMul (vbDetClass res''.E₀) (picInv (vbDetClass res''.E₁)))) := by
          rw [← picMul_assoc (vbDetClass res''.E₀), picMul_comm (vbDetClass res''.E₀),
            picMul_assoc]
      _ = picMul (picMul (vbDetClass res'.E₀) (picInv (vbDetClass res'.E₁)))
            (picMul (vbDetClass res''.E₀) (picInv (vbDetClass res''.E₁))) := by
          rw [← picMul_assoc]
  have hr0 : res₀.E₀.rank = res'.E₀.rank + res''.E₀.rank := vbIso_rank_eq h.iso₀
  have hr1 : res₀.E₁.rank = res'.E₁.rank + res''.E₁.rank := vbIso_rank_eq h.iso₁
  have hrk : kmRank res₀ = kmRank res' + kmRank res'' := by
    unfold kmRank
    omega
  exact ⟨hdet, hrk⟩

/-! ## Section 5: Base-Change Compatibility and Functoriality (Stack Morphism) -/

private lemma picPullback_mul {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {D : CechRingSystem I S S₂ S₃}
    (φ : CechRingHom C D) (a b : PicGroup C) :
    picPullback φ (picMul a b) = picMul (picPullback φ a) (picPullback φ b) := by
  refine Quotient.inductionOn₂ a b fun L₁ L₂ => ?_
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  apply Units.ext
  change D.resL i j 1 * φ.f₂ i j ((L₁.val i j : R₂ i j) * (L₂.val i j : R₂ i j)) =
    (φ.f₂ i j (L₁.val i j : R₂ i j) * φ.f₂ i j (L₂.val i j : R₂ i j)) * D.resR i j 1
  rw [map_one, map_one, one_mul, mul_one, map_mul]

private lemma picPullback_inv {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {D : CechRingSystem I S S₂ S₃}
    (φ : CechRingHom C D) (a : PicGroup C) :
    picPullback φ (picInv a) = picInv (picPullback φ a) := by
  refine Quotient.inductionOn a fun L => ?_
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  change Units.map (D.resL i j).toMonoidHom 1 *
      Units.map (φ.f₂ i j).toMonoidHom (L.val i j)⁻¹ =
    (Units.map (φ.f₂ i j).toMonoidHom (L.val i j))⁻¹ *
      Units.map (D.resR i j).toMonoidHom 1
  simp [map_inv]

private lemma vbDetClass_pullback {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {D : CechRingSystem I S S₂ S₃}
    (φ : CechRingHom C D) (E : VectorBundle C) :
    vbDetClass (vbPullback φ E) = picPullback φ (vbDetClass E) := by
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  apply Units.ext
  change D.resL i j 1 * ((φ.f₂ i j).mapMatrix (E.g i j)).det =
    φ.f₂ i j (E.g i j).det * D.resR i j 1
  rw [map_one, map_one, one_mul, mul_one, RingHom.map_det]

private lemma kmClass_pullback {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    (C : CechRingSystem I R R₂ R₃)
    (D : CechRingSystem I S S₂ S₃)
    (φ : CechRingHom C D) (res : TwoTermResolution C) :
    kmClass (resPullback φ res) = (picPullback φ (kmDet res), kmRank res) := by
  apply Prod.ext
  · change picMul (vbDetClass (vbPullback φ res.E₀))
        (picInv (vbDetClass (vbPullback φ res.E₁))) =
      picPullback φ (picMul (vbDetClass res.E₀) (picInv (vbDetClass res.E₁)))
    rw [vbDetClass_pullback, vbDetClass_pullback, picPullback_mul, picPullback_inv]
  · rfl

private lemma picPullback_id {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) (L : PicGroup C) :
    picPullback (CechRingHom.id C) L = L := by
  refine Quotient.inductionOn L fun lc => ?_
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  apply Units.ext
  change C.resL i j 1 * (lc.val i j : R₂ i j) = (lc.val i j : R₂ i j) * C.resR i j 1
  simp

private lemma picPullback_comp {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {T : I → Type} [∀ i, CommRing (T i)]
    {T₂ : I → I → Type} [∀ i j, CommRing (T₂ i j)]
    {T₃ : I → I → I → Type} [∀ i j k, CommRing (T₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {D : CechRingSystem I S S₂ S₃}
    {E : CechRingSystem I T T₂ T₃}
    (φ : CechRingHom C D) (ψ : CechRingHom D E) (L : PicGroup C) :
    picPullback (CechRingHom.comp ψ φ) L = picPullback ψ (picPullback φ L) := by
  refine Quotient.inductionOn L fun lc => ?_
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  apply Units.ext
  change E.resL i j 1 * ψ.f₂ i j (φ.f₂ i j (lc.val i j : R₂ i j)) =
    ψ.f₂ i j (φ.f₂ i j (lc.val i j : R₂ i j)) * E.resR i j 1
  simp

private lemma stack_functoriality {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {T : I → Type} [∀ i, CommRing (T i)]
    {T₂ : I → I → Type} [∀ i j, CommRing (T₂ i j)]
    {T₃ : I → I → I → Type} [∀ i j k, CommRing (T₃ i j k)]
    (C : CechRingSystem I R R₂ R₃)
    (D : CechRingSystem I S S₂ S₃)
    (E : CechRingSystem I T T₂ T₃)
    (φ : CechRingHom C D) (ψ : CechRingHom D E)
    (L : PicGroup C) (res : TwoTermResolution C) :
    picPullback (CechRingHom.id C) L = L ∧
    picPullback (CechRingHom.comp ψ φ) L = picPullback ψ (picPullback φ L) ∧
    kmClass (resPullback (CechRingHom.id C) res) = kmClass res ∧
    kmClass (resPullback (CechRingHom.comp ψ φ) res) =
      kmClass (resPullback ψ (resPullback φ res)) := by
  refine ⟨picPullback_id C L, picPullback_comp φ ψ L, ?_, ?_⟩
  · rw [kmClass_pullback C C (CechRingHom.id C) res, picPullback_id]
    rfl
  · rw [kmClass_pullback C E (CechRingHom.comp ψ φ) res,
      kmClass_pullback D E ψ (resPullback φ res)]
    have hdet : kmDet (resPullback φ res) = picPullback φ (kmDet res) :=
      congrArg Prod.fst (kmClass_pullback C D φ res)
    have hrk : kmRank (resPullback φ res) = kmRank res := rfl
    rw [hdet, hrk, picPullback_comp]

/-! ## Section 6: Explicit Section onto Pic(C) x Z -/

private def vbTrivial {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) (r : ℕ) : VectorBundle C where
  rank := r
  g _ _ := 1
  gInv _ _ := 1
  g_mul_gInv _ _ := mul_one 1
  gInv_mul_g _ _ := mul_one 1
  cocycle _ _ _ := by simp

private def vbOfLineBundle {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (lc : LineBundleCocycle C) : VectorBundle C where
  rank := 1
  g i j := Matrix.of (fun _ _ => (lc.val i j).val)
  gInv i j := Matrix.of (fun _ _ => (lc.val i j).inv)
  g_mul_gInv i j := by
    ext a b
    fin_cases a; fin_cases b
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    exact (lc.val i j).val_inv
  gInv_mul_g i j := by
    ext a b
    fin_cases a; fin_cases b
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    exact (lc.val i j).inv_val
  cocycle i j k := by
    ext a b
    fin_cases a; fin_cases b
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    exact congrArg Units.val (lc.cocycle i j k)

private def vbZeroHom {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (E F : VectorBundle C) : VBHom E F where
  mat _ := 0
  compat i j := by
    ext a b
    simp [Matrix.mul_apply]

private lemma vbDetClass_trivial {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) (r : ℕ) :
    vbDetClass (vbTrivial C r) = picOne C := by
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  apply Units.ext
  change C.resL i j 1 * (1 : Matrix (Fin r) (Fin r) (R₂ i j)).det = 1 * C.resR i j 1
  rw [Matrix.det_one, map_one, map_one]

private lemma vbDetClass_ofLineBundle {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (lc : LineBundleCocycle C) :
    vbDetClass (vbOfLineBundle lc) = picClass lc := by
  apply Quotient.sound
  refine ⟨fun _ => 1, fun i j => ?_⟩
  apply Units.ext
  have hdet : ((vbOfLineBundle lc).g i j).det = (lc.val i j).val :=
    Matrix.det_fin_one ((vbOfLineBundle lc).g i j)
  change C.resL i j 1 * ((vbOfLineBundle lc).g i j).det = (lc.val i j).val * C.resR i j 1
  rw [hdet, map_one, map_one, one_mul, mul_one]

private lemma kmClass_surjective {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃)
    (L : PicGroup C) (n : ℤ) :
    ∃ res : TwoTermResolution C,
      kmClass res = (L, n) ∧ (0 ≤ n → res.E₁.rank ≤ res.E₀.rank) := by
  refine Quotient.inductionOn L fun lc => ?_
  by_cases hn : 0 < n
  · let k : ℕ := (n - 1).toNat
    let E₀ := vbDirectSum (vbOfLineBundle lc) (vbTrivial C k)
    let E₁ := vbTrivial C 0
    let res : TwoTermResolution C := ⟨E₁, E₀, vbZeroHom E₁ E₀⟩
    refine ⟨res, ?_, fun _ => Nat.zero_le _⟩
    apply Prod.ext
    · change picMul (vbDetClass E₀) (picInv (vbDetClass E₁)) = picClass lc
      rw [vbDetClass_directSum, vbDetClass_ofLineBundle, vbDetClass_trivial,
        vbDetClass_trivial, picMul_one, picInv_one, picMul_one]
    · change ((1 + k : ℕ) : ℤ) - (0 : ℤ) = n
      have hk : (k : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
      omega
  · let k : ℕ := (1 - n).toNat
    let E₀ := vbOfLineBundle lc
    let E₁ := vbTrivial C k
    let res : TwoTermResolution C := ⟨E₁, E₀, vbZeroHom E₁ E₀⟩
    refine ⟨res, ?_, fun h0 => ?_⟩
    · apply Prod.ext
      · change picMul (vbDetClass E₀) (picInv (vbDetClass E₁)) = picClass lc
        rw [vbDetClass_ofLineBundle, vbDetClass_trivial, picInv_one, picMul_one]
      · change (1 : ℤ) - (k : ℤ) = n
        have hk : (k : ℤ) = 1 - n := Int.toNat_of_nonneg (by omega)
        omega
    · change k ≤ 1
      have hk : (k : ℤ) = 1 - n := Int.toNat_of_nonneg (by omega)
      omega

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_378109.main :=
  ⟨fun R _ F _ _ E₁ E₀ E₁' E₀' _ _ _ _ _ _ _ _ res₁ res₂ =>
     schanuel_lemma_mod R F E₁ E₀ E₁' E₀' res₁ res₂,
   fun C res₁ res₂ h => schanuel_kmClass_eq C res₁ res₂ h,
   fun C res' res₀ res'' h => shortExact_km_additive C res' res₀ res'' h,
   fun C D φ res => kmClass_pullback C D φ res,
   fun C D E φ ψ L res => stack_functoriality C D E φ ψ L res,
   fun C L n => kmClass_surjective C L n⟩
