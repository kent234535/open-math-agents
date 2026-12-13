import OMAStatements.S_mo_272503
import Mathlib.Tactic.Ring

open OMA.S_mo_272503

/-! ### Part 1: General properties of residual gerbes, fields of definition, and equalizers -/

private lemma ringHom_injective {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Injective φ := by
  intro a b hab
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have h1 : φ ((a - b) * (a - b)⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hsub, map_one]
  rw [map_mul, map_sub, hab, sub_self, zero_mul] at h1
  exact zero_ne_one h1

private lemma pull_eq {k F E : Type} [Field k] [Field F] [Field E]
    {sF : k →+* F} {sE : k →+* E} (X : FieldStack k)
    {φ₁ φ₂ : F →+* E} (h : φ₁ = φ₂) (h₁ : φ₁.comp sF = sE) (h₂ : φ₂.comp sF = sE)
    (y : X.Obj F sF) :
    X.pull φ₁ h₁ y = X.pull φ₂ h₂ y := by
  subst h
  rfl

private lemma samePoint_refl {k L : Type} [Field k] [Field L] {sL : k →+* L}
    (X : FieldStack k) (x : X.Obj L sL) :
    SamePoint X x x :=
  ⟨L, inferInstance, sL, RingHom.id L, RingHom.id_comp sL,
   RingHom.id L, RingHom.id_comp sL, ⟨X.isoRefl _⟩⟩

private lemma samePoint_pull_self {k L E : Type} [Field k] [Field L] [Field E]
    {sL : k →+* L} {sE : k →+* E} (X : FieldStack k) (x : X.Obj L sL)
    (ψ : L →+* E) (hψ : ψ.comp sL = sE) :
    SamePoint X (X.pull ψ hψ x) x :=
  ⟨E, inferInstance, sE, RingHom.id E, RingHom.id_comp sE, ψ, hψ, ⟨X.pullId _⟩⟩

private lemma samePoint_of_iso_pull {k L E : Type} [Field k] [Field L] [Field E]
    {sL : k →+* L} {sE : k →+* E} (X : FieldStack k) (x : X.Obj L sL)
    (ψ : L →+* E) (hψ : ψ.comp sL = sE) (z : X.Obj E sE)
    (iso : X.Iso z (X.pull ψ hψ x)) :
    SamePoint X z x :=
  ⟨E, inferInstance, sE, RingHom.id E, RingHom.id_comp sE, ψ, hψ,
   ⟨X.isoTrans (X.pullId z) iso⟩⟩

private lemma range_sub_isoFieldIntersection {k L K : Type} [Field k] [Field L] [Field K]
    {sL : k →+* L} {sK : k →+* K}
    (X : FieldStack k) (x : X.Obj L sL) (G : ResidualGerbe X x K sK)
    (hx : G.inGerbe x) :
    Set.range (G.resMap x hx) ⊆ isoFieldIntersection X x := by
  rintro _ ⟨c, rfl⟩ F ⟨sF, hFs, y, E, instE, sE, ψ, hψ, ⟨iso⟩⟩
  have hψF : (ψ.comp F.subtype).comp sF = sE := by
    rw [RingHom.comp_assoc, hFs, hψ]
  have hy : G.inGerbe y :=
    G.mem_of_samePoint y ⟨E, instE, sE, ψ.comp F.subtype, hψF, ψ, hψ, ⟨iso⟩⟩
  have hpy : G.inGerbe (X.pull (ψ.comp F.subtype) hψF y) :=
    G.mem_of_samePoint _ (samePoint_of_iso_pull X x ψ hψ _ iso)
  have hpx : G.inGerbe (X.pull ψ hψ x) :=
    G.mem_of_samePoint _ (samePoint_pull_self X x ψ hψ)
  have heq : (ψ.comp F.subtype).comp (G.resMap y hy) = ψ.comp (G.resMap x hx) := by
    calc (ψ.comp F.subtype).comp (G.resMap y hy)
        = G.resMap (X.pull (ψ.comp F.subtype) hψF y) hpy :=
          (G.resMap_pull (ψ.comp F.subtype) hψF y hy hpy).symm
      _ = G.resMap (X.pull ψ hψ x) hpx := G.resMap_iso hpy hpx iso
      _ = ψ.comp (G.resMap x hx) := G.resMap_pull ψ hψ x hx hpx
  have hval : ψ (F.subtype (G.resMap y hy c)) = ψ (G.resMap x hx c) :=
    RingHom.congr_fun heq c
  have hsub : (G.resMap y hy c : L) = G.resMap x hx c := ringHom_injective ψ hval
  rw [← hsub]
  exact (G.resMap y hy c).2

private lemma isoFieldIntersection_sub_fieldOfModuliDef {k L : Type} [Field k] [Field L]
    {sL : k →+* L} (X : FieldStack k) (x : X.Obj L sL) :
    isoFieldIntersection X x ⊆ fieldOfModuliDef X x := by
  intro a ha F ⟨sF, hFs, y, ⟨iso⟩⟩
  apply ha F
  refine ⟨sF, hFs, y, L, inferInstance, sL, RingHom.id L, RingHom.id_comp sL, ?_⟩
  have heq : X.pull ((RingHom.id L).comp F.subtype)
      (by rw [RingHom.comp_assoc, hFs, RingHom.id_comp]) y = X.pull F.subtype hFs y :=
    pull_eq X (RingHom.id_comp F.subtype) _ _ y
  exact ⟨heq ▸ X.isoTrans iso (X.isoSymm (X.pullId x))⟩

private lemma range_sub_autoEqualizer {k L K : Type} [Field k] [Field L] [Field K]
    {sL : k →+* L} {sK : k →+* K}
    (X : FieldStack k) (x : X.Obj L sL) (G : ResidualGerbe X x K sK)
    (hx : G.inGerbe x) :
    Set.range (G.resMap x hx) ⊆ autoEqualizer X x := by
  rintro _ ⟨c, rfl⟩ σ _ hσ ⟨iso⟩
  have hpx : G.inGerbe (X.pull σ hσ x) :=
    G.mem_of_samePoint _
      ⟨L, inferInstance, sL, RingHom.id L, RingHom.id_comp sL,
       RingHom.id L, RingHom.id_comp sL,
       ⟨X.isoTrans (X.pullId _) (X.isoTrans iso (X.isoSymm (X.pullId x)))⟩⟩
  have heq : σ.comp (G.resMap x hx) = G.resMap x hx := by
    calc σ.comp (G.resMap x hx)
        = G.resMap (X.pull σ hσ x) hpx := (G.resMap_pull σ hσ x hx hpx).symm
      _ = G.resMap x hx := G.resMap_iso hpx hx iso
  exact RingHom.congr_fun heq c

private lemma neutral_eq_isoFieldIntersection {k L K : Type} [Field k] [Field L] [Field K]
    {sL : k →+* L} {sK : k →+* K}
    (X : FieldStack k) (x : X.Obj L sL) (G : ResidualGerbe X x K sK)
    (hx : G.inGerbe x)
    (hneut : ∃ (y₀ : X.Obj K sK) (E : Type) (_ : Field E) (sE : k →+* E)
      (ψ : L →+* E) (hψ : ψ.comp sL = sE)
      (hψι : (ψ.comp (G.resMap x hx)).comp sK = sE),
      Nonempty (X.Iso (X.pull (ψ.comp (G.resMap x hx)) hψι y₀) (X.pull ψ hψ x))) :
    Set.range (G.resMap x hx) = isoFieldIntersection X x := by
  set ι : K →+* L := G.resMap x hx
  apply Set.Subset.antisymm (range_sub_isoFieldIntersection X x G hx)
  rcases hneut with ⟨y₀, E, instE, sE, ψ, hψ, hψι, ⟨iso⟩⟩
  let F : Subfield L :=
    { carrier := Set.range ι
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul ι a b⟩
      one_mem' := ⟨1, map_one ι⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add ι a b⟩
      zero_mem' := ⟨0, map_zero ι⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, map_neg ι a⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ ι a⟩ }
  let e : K →+* F :=
    { toFun := fun c => ⟨ι c, ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b => Subtype.ext (map_mul ι a b)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b => Subtype.ext (map_add ι a b) }
  let sF : k →+* F := e.comp sK
  have hFs : F.subtype.comp sF = sL := by
    ext c
    exact RingHom.congr_fun (G.resMap_base x hx) c
  have he : e.comp sK = sF := rfl
  have hψF : (ψ.comp F.subtype).comp sF = sE := by
    rw [RingHom.comp_assoc, hFs, hψ]
  have hcomp_eq : (ψ.comp F.subtype).comp e = ψ.comp ι := by
    ext c
    rfl
  let y : X.Obj F sF := X.pull e he y₀
  have hisoF : IsIsoFieldOfDef X x F := by
    refine ⟨sF, hFs, y, E, instE, sE, ψ, hψ, ?_⟩
    have h1 : X.Iso (X.pull (ψ.comp F.subtype) hψF (X.pull e he y₀))
        (X.pull ((ψ.comp F.subtype).comp e) (by rw [RingHom.comp_assoc, he, hψF]) y₀) :=
      X.pullComp e he (ψ.comp F.subtype) hψF y₀
    have h2 : X.pull ((ψ.comp F.subtype).comp e) (by rw [RingHom.comp_assoc, he, hψF]) y₀ =
        X.pull (ψ.comp ι) hψι y₀ :=
      pull_eq X hcomp_eq _ _ y₀
    exact ⟨X.isoTrans h1 (h2 ▸ iso)⟩
  intro a ha
  exact ha F hisoF

/-! ### Part 2: Counterexample — Hamilton quaternion `μ₂`-gerbe over `ℚ` at `L = ℚ(i)` -/

private lemma qi_ext {z w : Qi} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z
  cases w
  simp only [Qi.mk.injEq]
  exact ⟨hre, him⟩

private def qiAdd (z w : Qi) : Qi := ⟨z.re + w.re, z.im + w.im⟩
private def qiNeg (z : Qi) : Qi := ⟨-z.re, -z.im⟩
private def qiMul (z w : Qi) : Qi := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
private def qiInv (z : Qi) : Qi :=
  ⟨z.re / (z.re * z.re + z.im * z.im), -z.im / (z.re * z.re + z.im * z.im)⟩

private lemma qi_norm_ne_zero {z : Qi} (hz : z ≠ ⟨0, 0⟩) :
    z.re * z.re + z.im * z.im ≠ 0 := by
  intro h
  have h1 : 0 ≤ z.re * z.re := mul_self_nonneg z.re
  have h2 : 0 ≤ z.im * z.im := mul_self_nonneg z.im
  have hre0 : z.re * z.re = 0 := (add_eq_zero_iff_of_nonneg h1 h2).mp h |>.1
  have him0 : z.im * z.im = 0 := (add_eq_zero_iff_of_nonneg h1 h2).mp h |>.2
  have hre : z.re = 0 := mul_self_eq_zero.mp hre0
  have him : z.im = 0 := mul_self_eq_zero.mp him0
  exact hz (qi_ext hre him)

private instance instFieldQi : Field Qi where
  add := qiAdd
  add_assoc := fun a b c => qi_ext
    (by change (a.re + b.re) + c.re = a.re + (b.re + c.re); ring)
    (by change (a.im + b.im) + c.im = a.im + (b.im + c.im); ring)
  zero := ⟨0, 0⟩
  zero_add := fun a => qi_ext (by change 0 + a.re = a.re; ring) (by change 0 + a.im = a.im; ring)
  add_zero := fun a => qi_ext (by change a.re + 0 = a.re; ring) (by change a.im + 0 = a.im; ring)
  nsmul := fun n a => ⟨(n : ℚ) * a.re, (n : ℚ) * a.im⟩
  nsmul_zero := fun a => qi_ext
    (by change ((0 : ℕ) : ℚ) * a.re = 0; simp)
    (by change ((0 : ℕ) : ℚ) * a.im = 0; simp)
  nsmul_succ := fun n a => qi_ext
    (by change (((n + 1 : ℕ) : ℚ) * a.re) = (n : ℚ) * a.re + a.re; push_cast; ring)
    (by change (((n + 1 : ℕ) : ℚ) * a.im) = (n : ℚ) * a.im + a.im; push_cast; ring)
  neg := qiNeg
  zsmul := fun n a => ⟨(n : ℚ) * a.re, (n : ℚ) * a.im⟩
  zsmul_zero' := fun a => qi_ext
    (by change ((0 : ℤ) : ℚ) * a.re = 0; simp)
    (by change ((0 : ℤ) : ℚ) * a.im = 0; simp)
  zsmul_succ' := fun n a => qi_ext
    (by change (((↑n.succ : ℤ) : ℚ) * a.re) = ((↑n : ℤ) : ℚ) * a.re + a.re; push_cast; ring)
    (by change (((↑n.succ : ℤ) : ℚ) * a.im) = ((↑n : ℤ) : ℚ) * a.im + a.im; push_cast; ring)
  zsmul_neg' := fun n a => qi_ext
    (by change ((Int.negSucc n : ℚ) * a.re) = -(((↑n.succ : ℤ) : ℚ) * a.re); push_cast; ring)
    (by change ((Int.negSucc n : ℚ) * a.im) = -(((↑n.succ : ℤ) : ℚ) * a.im); push_cast; ring)
  neg_add_cancel := fun a => qi_ext
    (by change -a.re + a.re = 0; ring)
    (by change -a.im + a.im = 0; ring)
  add_comm := fun a b => qi_ext
    (by change a.re + b.re = b.re + a.re; ring)
    (by change a.im + b.im = b.im + a.im; ring)
  mul := qiMul
  left_distrib := fun a b c => qi_ext
    (by change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
          (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib := fun a b c => qi_ext
    (by change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
          (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul := fun a => qi_ext
    (by change 0 * a.re - 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero := fun a => qi_ext
    (by change a.re * 0 - a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  mul_assoc := fun a b c => qi_ext
    (by change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); ring)
  one := ⟨1, 0⟩
  one_mul := fun a => qi_ext
    (by change 1 * a.re - 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one := fun a => qi_ext
    (by change a.re * 1 - a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  mul_comm := fun a b => qi_ext
    (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  inv := qiInv
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by intro h; cases h⟩
  mul_inv_cancel := fun a ha => by
    have hn : a.re * a.re + a.im * a.im ≠ 0 := qi_norm_ne_zero ha
    apply qi_ext
    · change a.re * (a.re / (a.re * a.re + a.im * a.im)) -
          a.im * (-a.im / (a.re * a.re + a.im * a.im)) = 1
      calc a.re * (a.re / (a.re * a.re + a.im * a.im)) -
            a.im * (-a.im / (a.re * a.re + a.im * a.im))
          = (a.re * a.re + a.im * a.im) / (a.re * a.re + a.im * a.im) := by ring
        _ = 1 := div_self hn
    · change a.re * (-a.im / (a.re * a.re + a.im * a.im)) +
          a.im * (a.re / (a.re * a.re + a.im * a.im)) = 0
      ring
  inv_zero := qi_ext
    (by change (0 : ℚ) / (0 * 0 + 0 * 0) = 0; simp)
    (by change -(0 : ℚ) / (0 * 0 + 0 * 0) = 0; simp)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

private lemma qi_add_re (z w : Qi) : (z + w).re = z.re + w.re := rfl
private lemma qi_add_im (z w : Qi) : (z + w).im = z.im + w.im := rfl
private lemma qi_sub_re (z w : Qi) : (z - w).re = z.re - w.re := by
  change z.re + -w.re = z.re - w.re; ring
private lemma qi_sub_im (z w : Qi) : (z - w).im = z.im - w.im := by
  change z.im + -w.im = z.im - w.im; ring
private lemma qi_neg_re (z : Qi) : (-z).re = -z.re := rfl
private lemma qi_neg_im (z : Qi) : (-z).im = -z.im := rfl
private lemma qi_mul_re (z w : Qi) : (z * w).re = z.re * w.re - z.im * w.im := rfl
private lemma qi_mul_im (z w : Qi) : (z * w).im = z.re * w.im + z.im * w.re := rfl
private lemma qi_zero_re : (0 : Qi).re = 0 := rfl
private lemma qi_zero_im : (0 : Qi).im = 0 := rfl
private lemma qi_one_re : (1 : Qi).re = 1 := rfl
private lemma qi_one_im : (1 : Qi).im = 0 := rfl

private def mat2Map {F E : Type} [Field F] [Field E] (φ : F →+* E) (M : Mat2 F) : Mat2 E :=
  ⟨φ M.a, φ M.b, φ M.c, φ M.d⟩

private def mat2Det {F : Type} [Field F] (M : Mat2 F) : F :=
  M.a * M.d - M.b * M.c

private lemma mat2_ext {F : Type} {M N : Mat2 F}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M
  cases N
  simp only [Mat2.mk.injEq]
  exact ⟨ha, hb, hc, hd⟩

private lemma mat2Mul_assoc {F : Type} [Field F] (A B C : Mat2 F) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  apply mat2_ext <;> dsimp [Mat2.mul] <;> ring

private lemma mat2Mul_one_left {F : Type} [Field F] (A : Mat2 F) :
    Mat2.mul ⟨1, 0, 0, 1⟩ A = A := by
  apply mat2_ext <;> dsimp [Mat2.mul] <;> ring

private lemma mat2Mul_one_right {F : Type} [Field F] (A : Mat2 F) :
    Mat2.mul A ⟨1, 0, 0, 1⟩ = A := by
  apply mat2_ext <;> dsimp [Mat2.mul] <;> ring

private lemma mat2Det_mul {F : Type} [Field F] (A B : Mat2 F) :
    mat2Det (Mat2.mul A B) = mat2Det A * mat2Det B := by
  dsimp [mat2Det, Mat2.mul]
  ring

private lemma mat2Map_mul {F E : Type} [Field F] [Field E] (φ : F →+* E) (A B : Mat2 F) :
    mat2Map φ (Mat2.mul A B) = Mat2.mul (mat2Map φ A) (mat2Map φ B) := by
  apply mat2_ext <;> dsimp [mat2Map, Mat2.mul] <;> simp

private lemma mat2Map_add {F E : Type} [Field F] [Field E] (φ : F →+* E) (A B : Mat2 F) :
    mat2Map φ (Mat2.add A B) = Mat2.add (mat2Map φ A) (mat2Map φ B) := by
  apply mat2_ext <;> dsimp [mat2Map, Mat2.add] <;> simp

private lemma mat2Map_det {F E : Type} [Field F] [Field E] (φ : F →+* E) (A : Mat2 F) :
    mat2Det (mat2Map φ A) = φ (mat2Det A) := by
  dsimp [mat2Det, mat2Map]
  simp

private structure QuatIso {F : Type} [Field F] (x y : QuatObj F) where
  P : Mat2 F
  hdet : mat2Det P = 1
  hI : Mat2.mul P x.I = Mat2.mul y.I P
  hJ : Mat2.mul P x.J = Mat2.mul y.J P

private def quatObjMap {F E : Type} [Field F] [Field E] (φ : F →+* E) (x : QuatObj F) :
    QuatObj E where
  I := mat2Map φ x.I
  J := mat2Map φ x.J
  hI := by
    rw [← mat2Map_mul, x.hI]
    apply mat2_ext <;> dsimp [mat2Map] <;> simp
  hJ := by
    rw [← mat2Map_mul, x.hJ]
    apply mat2_ext <;> dsimp [mat2Map] <;> simp
  hIJ := by
    rw [← mat2Map_mul, ← mat2Map_mul, ← mat2Map_add, x.hIJ]
    apply mat2_ext <;> dsimp [mat2Map] <;> simp

private def quatIsoRefl {F : Type} [Field F] (x : QuatObj F) : QuatIso x x where
  P := ⟨1, 0, 0, 1⟩
  hdet := by dsimp [mat2Det]; ring
  hI := by rw [mat2Mul_one_left, mat2Mul_one_right]
  hJ := by rw [mat2Mul_one_left, mat2Mul_one_right]

private def quatIsoSymm {F : Type} [Field F] {x y : QuatObj F} (f : QuatIso x y) :
    QuatIso y x := by
  let Q : Mat2 F := ⟨f.P.d, -f.P.b, -f.P.c, f.P.a⟩
  have hQP : Mat2.mul Q f.P = ⟨1, 0, 0, 1⟩ := by
    apply mat2_ext <;> dsimp [Q, Mat2.mul]
    · rw [← f.hdet]; dsimp [mat2Det]; ring
    · ring
    · ring
    · rw [← f.hdet]; dsimp [mat2Det]; ring
  have hPQ : Mat2.mul f.P Q = ⟨1, 0, 0, 1⟩ := by
    apply mat2_ext <;> dsimp [Q, Mat2.mul]
    · rw [← f.hdet]; dsimp [mat2Det]; ring
    · ring
    · ring
    · rw [← f.hdet]; dsimp [mat2Det]; ring
  refine ⟨Q, ?_, ?_, ?_⟩
  · dsimp [Q, mat2Det]
    rw [← f.hdet]; dsimp [mat2Det]; ring
  · calc Mat2.mul Q y.I
        = Mat2.mul (Mat2.mul Q y.I) ⟨1, 0, 0, 1⟩ := (mat2Mul_one_right _).symm
      _ = Mat2.mul (Mat2.mul Q y.I) (Mat2.mul f.P Q) := by rw [hPQ]
      _ = Mat2.mul Q (Mat2.mul (Mat2.mul y.I f.P) Q) := by simp only [mat2Mul_assoc]
      _ = Mat2.mul Q (Mat2.mul (Mat2.mul f.P x.I) Q) := by rw [f.hI]
      _ = Mat2.mul (Mat2.mul Q f.P) (Mat2.mul x.I Q) := by simp only [mat2Mul_assoc]
      _ = Mat2.mul x.I Q := by rw [hQP, mat2Mul_one_left]
  · calc Mat2.mul Q y.J
        = Mat2.mul (Mat2.mul Q y.J) ⟨1, 0, 0, 1⟩ := (mat2Mul_one_right _).symm
      _ = Mat2.mul (Mat2.mul Q y.J) (Mat2.mul f.P Q) := by rw [hPQ]
      _ = Mat2.mul Q (Mat2.mul (Mat2.mul y.J f.P) Q) := by simp only [mat2Mul_assoc]
      _ = Mat2.mul Q (Mat2.mul (Mat2.mul f.P x.J) Q) := by rw [f.hJ]
      _ = Mat2.mul (Mat2.mul Q f.P) (Mat2.mul x.J Q) := by simp only [mat2Mul_assoc]
      _ = Mat2.mul x.J Q := by rw [hQP, mat2Mul_one_left]

private def quatIsoTrans {F : Type} [Field F] {x y z : QuatObj F}
    (f : QuatIso x y) (g : QuatIso y z) : QuatIso x z where
  P := Mat2.mul g.P f.P
  hdet := by rw [mat2Det_mul, g.hdet, f.hdet, mul_one]
  hI := by rw [mat2Mul_assoc, f.hI, ← mat2Mul_assoc, g.hI, mat2Mul_assoc]
  hJ := by rw [mat2Mul_assoc, f.hJ, ← mat2Mul_assoc, g.hJ, mat2Mul_assoc]

private def quatStack : FieldStack ℚ where
  Obj F _ _ := QuatObj F
  Iso := QuatIso
  isoRefl := quatIsoRefl
  isoSymm := quatIsoSymm
  isoTrans := quatIsoTrans
  pull φ _ x := quatObjMap φ x
  pullIso := fun {_ _} _ _ {_ _} φ _ {_ _} f =>
    { P := mat2Map φ f.P
      hdet := by rw [mat2Map_det, f.hdet, map_one]
      hI := by
        dsimp [quatObjMap]
        rw [← mat2Map_mul, f.hI, mat2Map_mul]
      hJ := by
        dsimp [quatObjMap]
        rw [← mat2Map_mul, f.hJ, mat2Map_mul] }
  pullId x := by
    have h : quatObjMap (RingHom.id _) x = x := by
      rcases x with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _⟩
      rfl
    rw [h]
    exact quatIsoRefl x
  pullComp φ _ ψ _ x := by
    have h : quatObjMap ψ (quatObjMap φ x) = quatObjMap (ψ.comp φ) x := by
      rcases x with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _⟩
      rfl
    rw [h]
    exact quatIsoRefl _

private lemma quatObj_rat_empty (x : QuatObj ℚ) : False := by
  rcases x with ⟨⟨a, b, c, _⟩, ⟨p, q, r, _⟩, hI, hJ, hIJ⟩
  have hI11 : a * a + b * c = -1 := congrArg Mat2.a hI
  have hJ11 : p * p + q * r = -1 := congrArg Mat2.a hJ
  have hIJ11 : (a * p + b * r) + (p * a + q * c) = 0 := congrArg Mat2.a hIJ
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, zero_mul, add_zero] at hI11
    have hnn : (0 : ℚ) ≤ a * a := mul_self_nonneg a
    rw [hI11] at hnn
    exact absurd hnn (by decide)
  have hbc : b * c = -1 - a * a := by
    calc b * c = (a * a + b * c) - a * a := by ring
      _ = -1 - a * a := by rw [hI11]
  have hqr : q * r = -1 - p * p := by
    calc q * r = (p * p + q * r) - p * p := by ring
      _ = -1 - p * p := by rw [hJ11]
  have hsum : b * b + q * q + (a * q - b * p) * (a * q - b * p) = 0 := by
    calc b * b + q * q + (a * q - b * p) * (a * q - b * p)
        = -(q * q) * (-1 - a * a) - (b * b) * (-1 - p * p) - 2 * a * p * b * q := by ring
      _ = -(q * q) * (b * c) - (b * b) * (q * r) - 2 * a * p * b * q := by rw [← hbc, ← hqr]
      _ = -(b * q) * ((a * p + b * r) + (p * a + q * c)) := by ring
      _ = -(b * q) * 0 := by rw [hIJ11]
      _ = 0 := by ring
  have h1 : 0 ≤ b * b := mul_self_nonneg b
  have h2 : 0 ≤ q * q := mul_self_nonneg q
  have h3 : 0 ≤ (a * q - b * p) * (a * q - b * p) := mul_self_nonneg _
  have h12 : b * b + q * q = 0 :=
    (add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3).mp hsum |>.1
  have hbb : b * b = 0 := (add_eq_zero_iff_of_nonneg h1 h2).mp h12 |>.1
  exact hb0 (mul_self_eq_zero.mp hbb)

theorem OMA.solution : type_of% @OMA.S_mo_272503.main := by
  refine ⟨?_, ?_⟩
  · intro k L K _ _ _ sL sK X x G
    have hx : G.inGerbe x := G.mem_of_samePoint x (samePoint_refl X x)
    refine ⟨G.resMap x hx, ringHom_injective (G.resMap x hx), G.resMap_base x hx,
      range_sub_isoFieldIntersection X x G hx,
      isoFieldIntersection_sub_fieldOfModuliDef X x,
      range_sub_autoEqualizer X x G hx,
      neutral_eq_isoFieldIntersection X x G hx⟩
  · let sQi : ℚ →+* Qi :=
      { toFun := fun q => ⟨q, 0⟩
        map_one' := rfl
        map_mul' := fun a b => qi_ext
          (by rw [qi_mul_re]; ring)
          (by rw [qi_mul_im]; ring)
        map_zero' := rfl
        map_add' := fun a b => qi_ext rfl (by rw [qi_add_im]; ring) }
    let x₀ : quatStack.Obj Qi sQi :=
      { I := ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩
        J := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
        hI := by
          apply mat2_ext <;> apply qi_ext <;>
            simp only [Mat2.mul, qi_add_re, qi_add_im, qi_mul_re, qi_mul_im,
              qi_neg_re, qi_neg_im, qi_zero_re, qi_zero_im, qi_one_re, qi_one_im] <;> ring
        hJ := by
          apply mat2_ext <;> apply qi_ext <;>
            simp only [Mat2.mul, qi_add_re, qi_add_im, qi_mul_re, qi_mul_im,
              qi_neg_re, qi_neg_im, qi_zero_re, qi_zero_im, qi_one_re, qi_one_im] <;> ring
        hIJ := by
          apply mat2_ext <;> apply qi_ext <;>
            simp only [Mat2.add, Mat2.mul, qi_add_re, qi_add_im, qi_mul_re, qi_mul_im,
              qi_zero_re, qi_zero_im] <;> ring }
    let G : ResidualGerbe quatStack x₀ ℚ (RingHom.id ℚ) :=
      { inGerbe := fun _ => True
        mem_of_samePoint := fun _ _ => trivial
        resMap := fun {F} _ {sF} _ _ => sF
        resMap_base := fun {F} _ {sF} _ _ => RingHom.comp_id sF
        resMap_pull := fun _ hφ _ _ _ => hφ.symm
        resMap_iso := fun _ _ _ => rfl }
    have hsQi_inj : Function.Injective sQi := by
      intro a b hab
      exact congrArg Qi.re hab
    have hiso_univ : isoFieldIntersection quatStack x₀ = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z F ⟨sF, hFs, y, _, _, _, _, _, _⟩
      have hsQi_mem : ∀ q : ℚ, (⟨q, 0⟩ : Qi) ∈ F := by
        intro q
        have hq : F.subtype (sF q) = sQi q := RingHom.congr_fun hFs q
        change sQi q ∈ F
        rw [← hq]
        exact (sF q).2
      have hi_mem : (⟨0, 1⟩ : Qi) ∈ F := by
        by_contra hni
        have him_zero : ∀ w : F, (w : Qi).im = 0 := by
          intro w
          by_contra him
          have hw1 : (w : Qi) - ⟨(w : Qi).re, 0⟩ ∈ F := F.sub_mem w.2 (hsQi_mem (w : Qi).re)
          have hw2 : (⟨(w : Qi).im, 0⟩ : Qi)⁻¹ ∈ F := F.inv_mem (hsQi_mem (w : Qi).im)
          have hprod : ((w : Qi) - ⟨(w : Qi).re, 0⟩) * (⟨(w : Qi).im, 0⟩ : Qi)⁻¹ ∈ F :=
            F.mul_mem hw1 hw2
          have heqi : ((w : Qi) - ⟨(w : Qi).re, 0⟩) * (⟨(w : Qi).im, 0⟩ : Qi)⁻¹ = ⟨0, 1⟩ := by
            apply qi_ext
            · rw [qi_mul_re, qi_sub_re, qi_sub_im]
              change ((w : Qi).re - (w : Qi).re) *
                ((w : Qi).im / ((w : Qi).im * (w : Qi).im + 0 * 0)) -
                ((w : Qi).im - 0) * (-0 / ((w : Qi).im * (w : Qi).im + 0 * 0)) = 0
              ring
            · rw [qi_mul_im, qi_sub_re, qi_sub_im]
              have hsq : (w : Qi).im * (w : Qi).im ≠ 0 := mul_ne_zero him him
              change ((w : Qi).re - (w : Qi).re) *
                (-0 / ((w : Qi).im * (w : Qi).im + 0 * 0)) +
                ((w : Qi).im - 0) * ((w : Qi).im / ((w : Qi).im * (w : Qi).im + 0 * 0)) = 1
              calc ((w : Qi).re - (w : Qi).re) *
                    (-0 / ((w : Qi).im * (w : Qi).im + 0 * 0)) +
                    ((w : Qi).im - 0) * ((w : Qi).im / ((w : Qi).im * (w : Qi).im + 0 * 0))
                  = ((w : Qi).im * (w : Qi).im) / ((w : Qi).im * (w : Qi).im) := by ring
                _ = 1 := div_self hsq
          rw [heqi] at hprod
          exact hni hprod
        let φ : F →+* ℚ :=
          { toFun := fun w => (w : Qi).re
            map_one' := rfl
            map_mul' := fun u v => by
              change (u : Qi).re * (v : Qi).re - (u : Qi).im * (v : Qi).im =
                (u : Qi).re * (v : Qi).re
              rw [him_zero u, him_zero v]
              ring
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        exact quatObj_rat_empty (quatObjMap φ y)
      have hz_eq : z = ⟨z.re, 0⟩ + ⟨z.im, 0⟩ * ⟨0, 1⟩ := by
        apply qi_ext
        · rw [qi_add_re, qi_mul_re]; ring
        · rw [qi_add_im, qi_mul_im]; ring
      rw [hz_eq]
      exact F.add_mem (hsQi_mem z.re) (F.mul_mem (hsQi_mem z.im) hi_mem)
    have hmod_univ : fieldOfModuliDef quatStack x₀ = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      have hsub := isoFieldIntersection_sub_fieldOfModuliDef quatStack x₀
      apply hsub
      rw [hiso_univ]
      trivial
    have hrange_ssub : Set.range sQi ⊂ Set.univ := by
      refine ⟨Set.subset_univ _, ?_⟩
      intro huniv
      have hmem : (⟨0, 1⟩ : Qi) ∈ Set.range sQi := huniv trivial
      rcases hmem with ⟨q, hq⟩
      have h01 : (0 : ℚ) = 1 := congrArg Qi.im hq
      exact absurd h01 (by decide)
    have heq_auto : autoEqualizer quatStack x₀ = Set.range sQi := by
      apply Set.Subset.antisymm
      · intro z hz
        let conj : Qi →+* Qi :=
          { toFun := fun w => ⟨w.re, -w.im⟩
            map_one' := qi_ext rfl (by rw [qi_one_im]; ring)
            map_mul' := fun u v => qi_ext
              (by rw [qi_mul_re, qi_mul_re]; ring)
              (by rw [qi_mul_im, qi_mul_im]; ring)
            map_zero' := qi_ext rfl (by rw [qi_zero_im]; ring)
            map_add' := fun u v => qi_ext rfl (by rw [qi_add_im, qi_add_im]; ring) }
        have hconj_bij : Function.Bijective conj :=
          ⟨ringHom_injective conj, fun w => ⟨conj w, qi_ext rfl (neg_neg w.im)⟩⟩
        have hconj_sQi : conj.comp sQi = sQi := by
          ext q
          exact qi_ext rfl (by simp)
        have hconj_iso : QuatIso (quatObjMap conj x₀) x₀ :=
          { P := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
            hdet := by
              apply qi_ext <;>
                simp only [mat2Det, qi_sub_re, qi_sub_im, qi_mul_re, qi_mul_im,
                  qi_one_re, qi_one_im] <;> ring
            hI := by
              apply mat2_ext <;> apply qi_ext <;>
                simp only [x₀, quatObjMap, mat2Map, conj, RingHom.coe_mk, MonoidHom.coe_mk,
                  OneHom.coe_mk, Mat2.mul, qi_add_re, qi_add_im, qi_mul_re, qi_mul_im] <;> ring
            hJ := by
              apply mat2_ext <;> apply qi_ext <;>
                simp only [x₀, quatObjMap, mat2Map, conj, RingHom.coe_mk, MonoidHom.coe_mk,
                  OneHom.coe_mk, Mat2.mul, qi_add_re, qi_add_im, qi_mul_re, qi_mul_im] <;> ring }
        have hfix : conj z = z := hz conj hconj_bij hconj_sQi ⟨hconj_iso⟩
        have him : z.im = 0 := by
          have hneg : -z.im = z.im := congrArg Qi.im hfix
          have h2 : (2 : ℚ) * z.im = 0 := by
            calc (2 : ℚ) * z.im = z.im - (-z.im) := by ring
              _ = z.im - z.im := by rw [hneg]
              _ = 0 := by ring
          exact (mul_eq_zero.mp h2).resolve_left (by decide)
        exact ⟨z.re, qi_ext rfl him.symm⟩
      · rintro _ ⟨q, rfl⟩ σ _ hσ _
        exact RingHom.congr_fun hσ q
    refine ⟨instFieldQi, sQi, quatStack, x₀, G, fun _ _ _ => rfl, hsQi_inj, ?_, ?_,
      hiso_univ, hmod_univ, heq_auto⟩
    · rw [hiso_univ]; exact hrange_ssub
    · rw [hmod_univ]; exact hrange_ssub
