import OMAStatements.S_mo_319596
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.EuclideanDomain.Int

open OMA.S_mo_319596
open scoped TensorProduct

namespace OMA.P_mo_319596

/-! ## Section 1: Divisible Abelian Groups and Baer's Criterion over `ℤ` -/

private def IsDivisible (Q : Type) [AddCommGroup Q] : Prop :=
  ∀ (q : Q) (n : ℤ), n ≠ 0 → ∃ y : Q, n • y = q

private theorem baer_of_isDivisible {Q : Type} [AddCommGroup Q] (hQ : IsDivisible Q) :
    Module.Baer ℤ Q := by
  intro I g
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hd_mem : d ∈ I := Submodule.IsPrincipal.generator_mem I
  have hgen : ∀ x ∈ I, ∃ k : ℤ, k * d = x := by
    intro x hx
    rw [← Submodule.IsPrincipal.span_singleton_generator I] at hx
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨k, by simpa [smul_eq_mul] using hk⟩
  by_cases hd0 : d = 0
  · refine ⟨0, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := hgen x hx
    have hx0 : x = 0 := by rw [← hk, hd0, mul_zero]
    subst hx0
    exact (map_zero g).symm
  · obtain ⟨y, hy⟩ := hQ (g ⟨d, hd_mem⟩) d hd0
    let g' : ℤ →ₗ[ℤ] Q :=
      { toFun := fun m => m • y
        map_add' := fun m₁ m₂ => add_zsmul y m₁ m₂
        map_smul' := fun r m => by
          change (r * m) • y = r • (m • y)
          rw [mul_zsmul] }
    refine ⟨g', fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := hgen x hx
    have hxeq : (⟨x, hx⟩ : I) = k • (⟨d, hd_mem⟩ : I) := Subtype.ext hk.symm
    rw [hxeq, map_smul, ← hy]
    change x • y = k • (d • y)
    rw [← mul_zsmul, hk]

private theorem isDivisible_qModZ : IsDivisible QModZ := by
  intro q n hn
  refine QuotientAddGroup.induction_on q fun r => ?_
  refine ⟨QuotientAddGroup.mk (r / (n : ℚ)), ?_⟩
  change n • qToQModZ (r / (n : ℚ)) = qToQModZ r
  rw [← map_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  exact mul_div_cancel₀ r hnQ

private theorem isDivisible_range_pushQModZ (B : Type) [AddCommGroup B] :
    IsDivisible (pushQModZ B).range := by
  rintro ⟨_, ⟨f, rfl⟩⟩ n hn
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  let f' : B →+ ℚ :=
    { toFun := fun b => f b / (n : ℚ)
      map_zero' := by simp
      map_add' := fun b₁ b₂ => by rw [map_add, add_div] }
  refine ⟨⟨pushQModZ B f', ⟨f', rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change n • pushQModZ B f' = pushQModZ B f
  rw [← map_zsmul]
  congr 1
  ext b
  change n • (f b / (n : ℚ)) = f b
  rw [zsmul_eq_mul]
  exact mul_div_cancel₀ (f b) hnQ

private theorem isDivisible_finsupp_hom (B : Type) :
    IsDivisible ((B →₀ ℤ) →+ QModZ) := by
  intro φ n hn
  have hchoice : ∀ b : B, ∃ y : QModZ, n • y = φ (Finsupp.single b 1) :=
    fun b => isDivisible_qModZ (φ (Finsupp.single b 1)) n hn
  let yFun : B → QModZ := fun b => Classical.choose (hchoice b)
  have hyFun : ∀ b : B, n • yFun b = φ (Finsupp.single b 1) :=
    fun b => Classical.choose_spec (hchoice b)
  let ψ : (B →₀ ℤ) →+ QModZ :=
    Finsupp.liftAddHom (fun b =>
      { toFun := fun m => m • yFun b
        map_zero' := zero_zsmul (yFun b)
        map_add' := fun m₁ m₂ => add_zsmul (yFun b) m₁ m₂ })
  refine ⟨ψ, ?_⟩
  apply Finsupp.addHom_ext'
  intro b
  apply AddMonoidHom.ext; intro m
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, Finsupp.singleAddHom_apply,
    ψ, Finsupp.liftAddHom_apply_single]
  change n • (m • yFun b) = φ (Finsupp.single b m)
  have hsing : Finsupp.single b m = m • Finsupp.single b (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsing, map_zsmul, ← hyFun b, ← mul_zsmul, mul_comm, mul_zsmul]

/-! ## Section 2: Splitting `0 → im(pushQModZ B) → Hom(B, ℚ/ℤ) → Ext1Z B → 0` -/

private theorem ext1Z_section (B : Type) [AddCommGroup B] :
    ∃ s : Ext1Z B →+ (B →+ QModZ), ∀ e, QuotientAddGroup.mk (s e) = e := by
  let D : AddSubgroup (B →+ QModZ) := (pushQModZ B).range
  have hbaer : Module.Baer ℤ D := baer_of_isDivisible (isDivisible_range_pushQModZ B)
  obtain ⟨r, hr⟩ := hbaer.extension_property_addMonoidHom D.subtype Subtype.val_injective (AddMonoidHom.id D)
  let u : (B →+ QModZ) →+ (B →+ QModZ) :=
    { toFun := fun f => f - (r f : B →+ QModZ)
      map_zero' := by simp
      map_add' := fun f₁ f₂ => by
        simp only [map_add, AddSubgroup.coe_add]
        abel }
  have hu_ker : ∀ f ∈ D, u f = 0 := by
    intro f hf
    have hrf : r f = ⟨f, hf⟩ := by
      have := DFunLike.congr_fun hr ⟨f, hf⟩
      simpa using this
    change f - (r f : B →+ QModZ) = 0
    rw [hrf]
    exact sub_self f
  let s : Ext1Z B →+ (B →+ QModZ) := QuotientAddGroup.lift D u hu_ker
  refine ⟨s, fun e => ?_⟩
  refine QuotientAddGroup.induction_on e fun f => ?_
  change QuotientAddGroup.mk (f - (r f : B →+ QModZ)) = QuotientAddGroup.mk f
  rw [QuotientAddGroup.eq]
  have hmem : (r f : B →+ QModZ) ∈ D := (r f).2
  have hneg : -(f - (r f : B →+ QModZ)) + f = (r f : B →+ QModZ) := by abel
  rw [hneg]
  exact hmem

/-! ## Section 3: Part 2 — General Cotorsion Splitting Theorem -/

private theorem flat_hom_int (A : Type) [AddCommGroup A] : Module.Flat ℤ (A →+ ℤ) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨⟨n, hn⟩, hzero⟩ := hφ
  have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
  ext a
  have ha : n * φ a = 0 := by
    have := DFunLike.congr_fun hzero a
    simpa [zsmul_eq_mul] using this
  exact (mul_eq_zero.mp ha).resolve_left hn0

private theorem section_of_retraction {E M F : Type}
    [AddCommGroup E] [AddCommGroup M] [AddCommGroup F]
    {ι : E →+ M} {π : M →+ F} (hex : IsShortExact ι π)
    (ret : M →+ E) (hret : ∀ e, ret (ι e) = e) :
    ∃ s : F →+ M, ∀ y, π (s y) = y := by
  have huniq : ∀ m₁ m₂ : M, π m₁ = π m₂ → m₁ - ι (ret m₁) = m₂ - ι (ret m₂) := by
    intro m₁ m₂ hpi
    have hdiff : π (m₁ - m₂) = 0 := by rw [map_sub, hpi, sub_self]
    obtain ⟨e, he⟩ := (hex.2.2 (m₁ - m₂)).mp hdiff
    have h1 : m₁ - m₂ = ι e := he.symm
    have h2 : ret m₁ - ret m₂ = e := by rw [← map_sub, h1, hret]
    have h3 : ι (ret m₁) - ι (ret m₂) = m₁ - m₂ := by rw [← map_sub, h2, h1]
    apply eq_of_sub_eq_zero
    have h4 : (m₁ - ι (ret m₁)) - (m₂ - ι (ret m₂)) = (m₁ - m₂) - (ι (ret m₁) - ι (ret m₂)) := by abel
    rw [h4, h3, sub_self]
  let lift : F → M := fun y => Classical.choose (hex.2.1 y)
  have hlift : ∀ y, π (lift y) = y := fun y => Classical.choose_spec (hex.2.1 y)
  let s : F →+ M :=
    { toFun := fun y => lift y - ι (ret (lift y))
      map_zero' := by
        have h := huniq (lift 0) 0 (by rw [hlift, map_zero])
        simpa using h
      map_add' := fun y₁ y₂ => by
        have h := huniq (lift (y₁ + y₂)) (lift y₁ + lift y₂) (by rw [hlift, map_add, hlift, hlift])
        rw [h, map_add, map_add]
        abel }
  refine ⟨s, fun y => ?_⟩
  change π (lift y - ι (ret (lift y))) = y
  rw [map_sub, hlift]
  have h0 : π (ι (ret (lift y))) = 0 := (hex.2.2 _).mpr ⟨ret (lift y), rfl⟩
  rw [h0, sub_zero]

private theorem part2_split (A B M : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (ι : Ext1Z B →+ M) (π : M →+ (A →+ ℤ)) (hex : IsShortExact ι π) :
    ∃ s : (A →+ ℤ) →+ M, ∀ φ, π (s φ) = φ := by
  let L := B →₀ ℤ
  let pLin : L →ₗ[ℤ] B := Finsupp.linearCombination ℤ (id : B → B)
  let p : L →+ B := pLin.toAddMonoidHom
  have hp_surj : Function.Surjective p := fun b =>
    ⟨Finsupp.single b 1, by
      change Finsupp.linearCombination ℤ (id : B → B) (Finsupp.single b 1) = b
      rw [Finsupp.linearCombination_single]
      exact one_zsmul b⟩
  let R : Submodule ℤ L := LinearMap.ker pLin
  let j : R →ₗ[ℤ] L := R.subtype
  have hj_inj : Function.Injective j := Subtype.val_injective
  obtain ⟨sE, hsE⟩ := ext1Z_section B
  let pStar : (B →+ QModZ) →+ (L →+ QModZ) :=
    { toFun := fun f => f.comp p
      map_zero' := by ext l; simp
      map_add' := fun f₁ f₂ => by ext l; simp }
  have hpStar_inj : Function.Injective pStar := by
    intro f₁ f₂ h
    ext b
    obtain ⟨l, rfl⟩ := hp_surj b
    exact DFunLike.congr_fun h l
  have hpStar_exact : ∀ g : L →+ QModZ, (∀ r : R, g r.1 = 0) → ∃ f : B →+ QModZ, pStar f = g := by
    intro g hg
    have hwd : ∀ l₁ l₂ : L, p l₁ = p l₂ → g l₁ = g l₂ := by
      intro l₁ l₂ hp12
      have hmem : l₁ - l₂ ∈ R := by
        change pLin (l₁ - l₂) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hp12
      have h0 : g (l₁ - l₂) = 0 := hg ⟨l₁ - l₂, hmem⟩
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    let pre : B → L := fun b => Classical.choose (hp_surj b)
    have hpre : ∀ b, p (pre b) = b := fun b => Classical.choose_spec (hp_surj b)
    let f : B →+ QModZ :=
      { toFun := fun b => g (pre b)
        map_zero' := by
          rw [hwd (pre 0) 0 (by rw [hpre, map_zero]), map_zero]
        map_add' := fun b₁ b₂ => by
          rw [hwd (pre (b₁ + b₂)) (pre b₁ + pre b₂) (by rw [hpre, map_add, hpre, hpre]), map_add] }
    refine ⟨f, ?_⟩
    apply AddMonoidHom.ext; intro l
    exact hwd (pre (p l)) l (hpre (p l))
  -- Extend `pStar ∘ sE` along `ι : Ext1Z B ↪ M` into the divisible group `L →+ QModZ`
  have hbaerL : Module.Baer ℤ (L →+ QModZ) := baer_of_isDivisible (isDivisible_finsupp_hom B)
  obtain ⟨Φ, hΦ⟩ := hbaerL.extension_property_addMonoidHom ι hex.1 (pStar.comp sE)
  -- Restrict `Φ` to `R`; it vanishes on `im ι = ker π`, hence descends to `ψ : Hom(A, ℤ) →+ Hom(R, ℚ/ℤ)`
  let ΦR : M →+ (R →+ QModZ) :=
    { toFun := fun m => (Φ m).comp j.toAddMonoidHom
      map_zero' := by ext r; simp
      map_add' := fun m₁ m₂ => by ext r; simp }
  have hΦR_ker : ∀ m₁ m₂ : M, π m₁ = π m₂ → ΦR m₁ = ΦR m₂ := by
    intro m₁ m₂ hpi
    have hdiff : π (m₁ - m₂) = 0 := by rw [map_sub, hpi, sub_self]
    obtain ⟨e, he⟩ := (hex.2.2 (m₁ - m₂)).mp hdiff
    have hzero : ΦR (m₁ - m₂) = 0 := by
      rw [← he]
      ext r
      change Φ (ι e) r.1 = 0
      have hΦe := DFunLike.congr_fun hΦ e
      change Φ (ι e) = pStar (sE e) at hΦe
      rw [hΦe]
      change sE e (p r.1) = 0
      have hr0 : p r.1 = 0 := r.2
      rw [hr0, map_zero]
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  let preF : (A →+ ℤ) → M := fun φ => Classical.choose (hex.2.1 φ)
  have hpreF : ∀ φ, π (preF φ) = φ := fun φ => Classical.choose_spec (hex.2.1 φ)
  let ψ : (A →+ ℤ) →+ (R →+ QModZ) :=
    { toFun := fun φ => ΦR (preF φ)
      map_zero' := by
        rw [hΦR_ker (preF 0) 0 (by rw [hpreF, map_zero]), map_zero]
      map_add' := fun φ₁ φ₂ => by
        rw [hΦR_ker (preF (φ₁ + φ₂)) (preF φ₁ + preF φ₂)
          (by rw [hpreF, map_add, hpreF, hpreF]), map_add] }
  have hψ_pi : ∀ m : M, ψ (π m) = ΦR m := fun m => hΦR_ker (preF (π m)) m (hpreF (π m))
  -- Tensor-Hom adjunction: lift `ψ` to `ψHat : R ⊗[ℤ] (A →+ ℤ) →ₗ[ℤ] QModZ`
  let bil : R →ₗ[ℤ] (A →+ ℤ) →ₗ[ℤ] QModZ :=
    { toFun := fun r =>
        { toFun := fun φ => ψ φ r
          map_add' := fun φ₁ φ₂ => by simp
          map_smul' := fun z φ => by simp }
      map_add' := fun r₁ r₂ => by ext φ; simp
      map_smul' := fun z r => by ext φ; simp }
  let ψHat : (R ⊗[ℤ] (A →+ ℤ)) →ₗ[ℤ] QModZ := TensorProduct.lift bil
  -- Since `A →+ ℤ` is torsion-free hence flat over `ℤ`, `j ⊗ id` is injective
  have : Module.Flat ℤ (A →+ ℤ) := flat_hom_int A
  let jTensor : (R ⊗[ℤ] (A →+ ℤ)) →ₗ[ℤ] (L ⊗[ℤ] (A →+ ℤ)) := j.rTensor (A →+ ℤ)
  have hjTensor_inj : Function.Injective jTensor :=
    Module.Flat.rTensor_preserves_injective_linearMap j hj_inj
  -- Extend `ψHat` along `jTensor` into the divisible group `QModZ`
  have hbaerQ : Module.Baer ℤ QModZ := baer_of_isDivisible isDivisible_qModZ
  obtain ⟨ΨHat, hΨHat⟩ := hbaerQ.extension_property_addMonoidHom
    jTensor.toAddMonoidHom hjTensor_inj ψHat.toAddMonoidHom
  -- Uncurry `ΨHat` to `Ψ : (A →+ ℤ) →+ (L →+ QModZ)`
  let Ψ : (A →+ ℤ) →+ (L →+ QModZ) :=
    { toFun := fun φ =>
        { toFun := fun l => ΨHat (l ⊗ₜ[ℤ] φ)
          map_zero' := by rw [TensorProduct.zero_tmul, map_zero]
          map_add' := fun l₁ l₂ => by rw [TensorProduct.add_tmul, map_add] }
      map_zero' := by
        apply AddMonoidHom.ext; intro l
        change ΨHat (l ⊗ₜ[ℤ] 0) = 0
        rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun φ₁ φ₂ => by
        apply AddMonoidHom.ext; intro l
        change ΨHat (l ⊗ₜ[ℤ] (φ₁ + φ₂)) = ΨHat (l ⊗ₜ[ℤ] φ₁) + ΨHat (l ⊗ₜ[ℤ] φ₂)
        rw [TensorProduct.tmul_add, map_add] }
  -- `Φ m - Ψ (π m)` vanishes on `R`, hence factors uniquely through `pStar`
  have hvanish : ∀ m : M, ∃ f : B →+ QModZ, pStar f = Φ m - Ψ (π m) := by
    intro m
    refine hpStar_exact (Φ m - Ψ (π m)) fun r => ?_
    change Φ m r.1 - ΨHat (r.1 ⊗ₜ[ℤ] π m) = 0
    have hcomp := DFunLike.congr_fun hΨHat (r ⊗ₜ[ℤ] π m)
    have hjr : jTensor (r ⊗ₜ[ℤ] π m) = r.1 ⊗ₜ[ℤ] π m := rfl
    change ΨHat (jTensor (r ⊗ₜ[ℤ] π m)) = ψHat (r ⊗ₜ[ℤ] π m) at hcomp
    have htmul : ψHat (r ⊗ₜ[ℤ] π m) = ψ (π m) r := TensorProduct.lift.tmul r (π m)
    rw [hjr, htmul] at hcomp
    rw [hcomp]
    change ΦR m r - ψ (π m) r = 0
    rw [hψ_pi m, sub_self]
  let rTilde : M → (B →+ QModZ) := fun m => Classical.choose (hvanish m)
  have hrTilde : ∀ m, pStar (rTilde m) = Φ m - Ψ (π m) :=
    fun m => Classical.choose_spec (hvanish m)
  let rTildeHom : M →+ (B →+ QModZ) :=
    { toFun := rTilde
      map_zero' := hpStar_inj (by rw [hrTilde, map_zero, map_zero, map_zero, map_zero, sub_self])
      map_add' := fun m₁ m₂ => hpStar_inj (by
        rw [map_add, hrTilde, hrTilde, hrTilde, map_add, map_add, map_add]
        abel) }
  let ret : M →+ Ext1Z B := (QuotientAddGroup.mk' (pushQModZ B).range).comp rTildeHom
  have hret : ∀ e : Ext1Z B, ret (ι e) = e := by
    intro e
    have hrt : rTilde (ι e) = sE e := by
      apply hpStar_inj
      rw [hrTilde]
      have hpi0 : π (ι e) = 0 := (hex.2.2 _).mpr ⟨e, rfl⟩
      have hΦe : Φ (ι e) = pStar (sE e) := DFunLike.congr_fun hΦ e
      rw [hpi0, map_zero, sub_zero, hΦe]
    change QuotientAddGroup.mk (rTilde (ι e)) = e
    rw [hrt, hsE]
  exact section_of_retraction hex ret hret

/-! ## Section 4: Part 1 — Universal Coefficient Short Exact Sequence from `AndersonDualLES` -/

private theorem part1_anderson_uc (A B I : Type)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup I] (h : AndersonDualLES A B I) :
    ∃ (ι : Ext1Z B →+ I) (π : I →+ (A →+ ℤ)),
      (∀ f, ι (QuotientAddGroup.mk f) = h.delta f) ∧
      (∀ x a, ((π x a : ℤ) : ℚ) = h.alpha x a) ∧
      IsShortExact ι π ∧
      ∃ s : (A →+ ℤ) →+ I, ∀ φ, π (s φ) = φ := by
  let ι : Ext1Z B →+ I :=
    QuotientAddGroup.lift (pushQModZ B).range h.delta (fun f hf => (h.exact_delta f).mpr hf)
  have hι_mk : ∀ f, ι (QuotientAddGroup.mk f) = h.delta f := fun _ => rfl
  have hι_inj : Function.Injective ι := by
    intro e₁ e₂
    refine QuotientAddGroup.induction_on e₁ fun f₁ => QuotientAddGroup.induction_on e₂ fun f₂ h12 => ?_
    change h.delta f₁ = h.delta f₂ at h12
    have h0 : h.delta (-f₁ + f₂) = 0 := by rw [map_add, map_neg, h12, neg_add_cancel]
    exact QuotientAddGroup.eq.mpr ((h.exact_delta (-f₁ + f₂)).mp h0)
  have halpha_int : ∀ (x : I) (a : A), ∃ z : ℤ, (z : ℚ) = h.alpha x a := by
    intro x a
    have hpush0 : pushQModZ A (h.alpha x) = 0 := (h.exact_push (h.alpha x)).mpr ⟨x, rfl⟩
    have hqa : qToQModZ (h.alpha x a) = 0 := DFunLike.congr_fun hpush0 a
    have hmem : h.alpha x a ∈ (Int.castAddHom ℚ).range :=
      (QuotientAddGroup.eq_zero_iff (h.alpha x a)).mp hqa
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, hz⟩
  let πFun : I → A → ℤ := fun x a => Classical.choose (halpha_int x a)
  have hπFun : ∀ x a, ((πFun x a : ℤ) : ℚ) = h.alpha x a :=
    fun x a => Classical.choose_spec (halpha_int x a)
  let π : I →+ (A →+ ℤ) :=
    { toFun := fun x =>
        { toFun := πFun x
          map_zero' := Int.cast_injective (α := ℚ) (by rw [hπFun, map_zero, Int.cast_zero])
          map_add' := fun a₁ a₂ => Int.cast_injective (α := ℚ)
            (by rw [hπFun, map_add, Int.cast_add, hπFun, hπFun]) }
      map_zero' := by
        apply AddMonoidHom.ext; intro a
        exact Int.cast_injective (α := ℚ) (by
          change ((πFun 0 a : ℤ) : ℚ) = ((0 : ℤ) : ℚ)
          rw [hπFun, map_zero, Int.cast_zero]; rfl)
      map_add' := fun x₁ x₂ => by
        apply AddMonoidHom.ext; intro a
        exact Int.cast_injective (α := ℚ)
          (by change ((πFun (x₁ + x₂) a : ℤ) : ℚ) = ((πFun x₁ a + πFun x₂ a : ℤ) : ℚ)
              rw [hπFun, map_add, Int.cast_add, hπFun, hπFun]; rfl) }
  have hπ_surj : Function.Surjective π := by
    intro φ
    let g : A →+ ℚ := (Int.castAddHom ℚ).comp φ
    have hpush0 : pushQModZ A g = 0 := by
      apply AddMonoidHom.ext; intro a
      change QuotientAddGroup.mk ((φ a : ℤ) : ℚ) = (0 : QModZ)
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨φ a, rfl⟩
    obtain ⟨x, hx⟩ := (h.exact_push g).mp hpush0
    refine ⟨x, ?_⟩
    apply AddMonoidHom.ext; intro a
    exact Int.cast_injective (α := ℚ) (by
      change ((πFun x a : ℤ) : ℚ) = ((φ a : ℤ) : ℚ)
      rw [hπFun, hx]; rfl)
  have h_exact : ∀ x, π x = 0 ↔ x ∈ ι.range := by
    intro x
    constructor
    · intro hpx
      have hax : h.alpha x = 0 := by
        apply AddMonoidHom.ext; intro a
        have ha0 : π x a = 0 := by
          have := DFunLike.congr_fun hpx a
          simpa using this
        rw [← hπFun x a]
        change ((π x a : ℤ) : ℚ) = 0
        rw [ha0, Int.cast_zero]
      obtain ⟨f, hf⟩ := (h.exact_alpha x).mp hax
      exact ⟨QuotientAddGroup.mk f, hf⟩
    · rintro ⟨e, rfl⟩
      refine QuotientAddGroup.induction_on e fun f => ?_
      ext a
      have hax : h.alpha (h.delta f) = 0 := (h.exact_alpha (h.delta f)).mpr ⟨f, rfl⟩
      exact Int.cast_injective (α := ℚ) (by
        change ((πFun (h.delta f) a : ℤ) : ℚ) = ((0 : ℤ) : ℚ)
        rw [hπFun, hax, Int.cast_zero]; rfl)
  have hex : IsShortExact ι π := ⟨hι_inj, hπ_surj, h_exact⟩
  obtain ⟨s, hs⟩ := part2_split A B I ι π hex
  exact ⟨ι, π, hι_mk, hπFun, hex, s, hs⟩

/-! ## Section 5: Part 3 — Non-Naturality of the Splitting -/

private theorem part3_non_natural :
    ∃ (A₁ B₁ M₁ A₂ B₂ M₂ : Type)
      (_ : AddCommGroup A₁) (_ : AddCommGroup B₁) (_ : AddCommGroup M₁)
      (_ : AddCommGroup A₂) (_ : AddCommGroup B₂) (_ : AddCommGroup M₂)
      (ι₁ : Ext1Z B₁ →+ M₁) (π₁ : M₁ →+ (A₁ →+ ℤ))
      (ι₂ : Ext1Z B₂ →+ M₂) (π₂ : M₂ →+ (A₂ →+ ℤ))
      (fA : A₂ →+ A₁) (fB : B₂ →+ B₁) (fM : M₁ →+ M₂),
      IsShortExact ι₁ π₁ ∧
      IsShortExact ι₂ π₂ ∧
      (∀ f, fM (ι₁ (QuotientAddGroup.mk f)) = ι₂ (QuotientAddGroup.mk (f.comp fB))) ∧
      (∀ x, π₂ (fM x) = (π₁ x).comp fA) ∧
      ∀ (s₁ : (A₁ →+ ℤ) →+ M₁) (s₂ : (A₂ →+ ℤ) →+ M₂),
        (∀ φ, π₁ (s₁ φ) = φ) → (∀ ψ, π₂ (s₂ ψ) = ψ) →
        ∃ φ, fM (s₁ φ) ≠ s₂ (φ.comp fA) := by
  let B₂ : Type := ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)
  -- Every element of `B₂` is 2-torsion
  have hB₂_two : ∀ b : B₂, b + b = 0 := by
    intro b
    refine QuotientAddGroup.induction_on b fun n => ?_
    change QuotientAddGroup.mk (n + n) = (0 : B₂)
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨n, by change n * 2 = n + n; rw [mul_two]⟩
  -- Hence every element of `Ext1Z B₂` is 2-torsion
  have hExt_two : ∀ e : Ext1Z B₂, e + e = 0 := by
    intro e
    refine QuotientAddGroup.induction_on e fun f => ?_
    change QuotientAddGroup.mk (f + f) = (0 : Ext1Z B₂)
    have hff : f + f = 0 := by
      apply AddMonoidHom.ext; intro b
      change f b + f b = 0
      rw [← map_add, hB₂_two b, map_zero]
    rw [hff]
    rfl
  -- Explicit nonzero element `e₀ ∈ Ext1Z B₂` represented by `n ↦ (n / 2 : ℚ / ℤ)`
  let halfZ : ℤ →+ QModZ :=
    { toFun := fun n => qToQModZ ((n : ℚ) / 2)
      map_zero' := by simp
      map_add' := fun n₁ n₂ => by rw [Int.cast_add, add_div, map_add] }
  have hhalf_ker : ∀ n ∈ AddSubgroup.zmultiples (2 : ℤ), halfZ n = 0 := by
    rintro n ⟨k, rfl⟩
    change QuotientAddGroup.mk (((k • (2 : ℤ) : ℤ) : ℚ) / 2) = (0 : QModZ)
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨k, ?_⟩
    change (k : ℚ) = ((k * 2 : ℤ) : ℚ) / 2
    rw [Int.cast_mul, Int.cast_ofNat]
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    exact (mul_div_cancel_right₀ (k : ℚ) h2).symm
  let halfMap : B₂ →+ QModZ := QuotientAddGroup.lift (AddSubgroup.zmultiples (2 : ℤ)) halfZ hhalf_ker
  let e₀ : Ext1Z B₂ := QuotientAddGroup.mk halfMap
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hmem : halfMap ∈ (pushQModZ B₂).range := (QuotientAddGroup.eq_zero_iff halfMap).mp h0
    obtain ⟨g, hg⟩ := hmem
    let oneB : B₂ := QuotientAddGroup.mk (1 : ℤ)
    have hg0 : g oneB = 0 := by
      have h2g : g oneB + g oneB = 0 := by rw [← map_add, hB₂_two oneB, map_zero]
      have h2g' : (2 : ℚ) * g oneB = 0 := by rw [two_mul]; exact h2g
      exact (mul_eq_zero.mp h2g').resolve_left (by norm_num)
    have hval := DFunLike.congr_fun hg oneB
    change qToQModZ (g oneB) = halfZ 1 at hval
    rw [hg0, map_zero] at hval
    have hhalf0 : qToQModZ ((1 : ℚ) / 2) = 0 := by simpa [halfZ] using hval.symm
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).mp hhalf0
    have hz' : (z : ℚ) * 2 = 1 := by
      change (z : ℚ) = 1 / 2 at hz
      rw [hz]
      norm_num
    have hzZ : z * 2 = 1 := Int.cast_injective (α := ℚ) (by simpa using hz')
    omega
  -- Define the two short exact sequences and the morphism between them
  let mulHom : ℤ →+ (ℤ →+ ℤ) :=
    { toFun := fun k =>
        { toFun := fun n => k * n
          map_zero' := mul_zero k
          map_add' := fun n₁ n₂ => mul_add k n₁ n₂ }
      map_zero' := by apply AddMonoidHom.ext; intro n; simp
      map_add' := fun k₁ k₂ => by apply AddMonoidHom.ext; intro n; exact add_mul k₁ k₂ n }
  have hmulHom_surj : Function.Surjective mulHom := by
    intro φ
    refine ⟨φ 1, ?_⟩
    apply AddMonoidHom.ext; intro n
    change φ 1 * n = φ n
    rw [mul_comm, ← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
  let ι₁ : Ext1Z PUnit →+ ℤ := 0
  let π₁ : ℤ →+ (ℤ →+ ℤ) := mulHom
  let ι₂ : Ext1Z B₂ →+ (Ext1Z B₂ × ℤ) := AddMonoidHom.inl (Ext1Z B₂) ℤ
  let π₂ : (Ext1Z B₂ × ℤ) →+ (ℤ →+ ℤ) := mulHom.comp (AddMonoidHom.snd (Ext1Z B₂) ℤ)
  let fA : ℤ →+ ℤ :=
    { toFun := fun n => 2 * n
      map_zero' := by simp
      map_add' := fun n₁ n₂ => mul_add 2 n₁ n₂ }
  let fB : B₂ →+ PUnit := 0
  let fM : ℤ →+ (Ext1Z B₂ × ℤ) :=
    { toFun := fun k => (k • e₀, 2 * k)
      map_zero' := by simp
      map_add' := fun k₁ k₂ => by
        ext
        · exact add_zsmul e₀ k₁ k₂
        · exact mul_add 2 k₁ k₂ }
  refine ⟨ℤ, PUnit, ℤ, ℤ, B₂, Ext1Z B₂ × ℤ,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ι₁, π₁, ι₂, π₂, fA, fB, fM, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsShortExact ι₁ π₁`
    refine ⟨?_, hmulHom_surj, ?_⟩
    · intro e₁ e₂ _
      refine QuotientAddGroup.induction_on e₁ fun f₁ => QuotientAddGroup.induction_on e₂ fun f₂ => ?_
      have hf : f₁ = f₂ := by
        apply AddMonoidHom.ext; rintro ⟨⟩
        rw [show f₁ PUnit.unit = 0 from map_zero f₁, show f₂ PUnit.unit = 0 from map_zero f₂]
      rw [hf]
    · intro k
      constructor
      · intro hk
        have hk0 : k = 0 := by simpa [π₁, mulHom] using DFunLike.congr_fun hk 1
        subst hk0
        exact ⟨0, rfl⟩
      · rintro ⟨_, rfl⟩
        simp [π₁, ι₁]
  · -- `IsShortExact ι₂ π₂`
    refine ⟨fun e₁ e₂ h => congrArg Prod.fst h, fun φ => ?_, fun ⟨e, k⟩ => ?_⟩
    · obtain ⟨k, hk⟩ := hmulHom_surj φ
      exact ⟨(0, k), hk⟩
    · constructor
      · intro hpi
        have hk0 : k = 0 := by simpa [π₂, mulHom] using DFunLike.congr_fun hpi 1
        subst hk0
        exact ⟨e, rfl⟩
      · rintro ⟨e', he'⟩
        have hk0 : k = 0 := (congrArg Prod.snd he').symm
        subst hk0
        simp [π₂]
  · -- Left square commutes
    intro f
    have hf0 : f.comp fB = 0 := by
      apply AddMonoidHom.ext; intro b
      change f PUnit.unit = 0
      exact map_zero f
    rw [hf0]
    change fM 0 = (QuotientAddGroup.mk (0 : B₂ →+ QModZ), 0)
    rw [map_zero]
    rfl
  · -- Right square commutes
    intro k
    apply AddMonoidHom.ext; intro n
    change (2 * k) * n = k * (2 * n)
    rw [mul_comm 2 k, mul_assoc]
  · -- No pair of splittings makes the right square commute
    intro s₁ s₂ hs₁ hs₂
    refine ⟨AddMonoidHom.id ℤ, ?_⟩
    intro hcomm
    have hs₁_id : s₁ (AddMonoidHom.id ℤ) = 1 := by
      have h1 := DFunLike.congr_fun (hs₁ (AddMonoidHom.id ℤ)) 1
      simpa [π₁, mulHom] using h1
    have hcomp : (AddMonoidHom.id ℤ).comp fA = AddMonoidHom.id ℤ + AddMonoidHom.id ℤ := by
      apply AddMonoidHom.ext; intro n
      change 2 * n = n + n
      exact two_mul n
    have hfst := congrArg Prod.fst hcomm
    rw [hs₁_id, hcomp, map_add] at hfst
    have hlhs : (fM 1).1 = e₀ := by simp [fM]
    have hrhs : (s₂ (AddMonoidHom.id ℤ) + s₂ (AddMonoidHom.id ℤ)).1 = 0 := hExt_two _
    rw [hlhs, hrhs] at hfst
    exact he₀_ne hfst

end OMA.P_mo_319596

theorem OMA.solution : type_of% @OMA.S_mo_319596.main :=
  ⟨OMA.P_mo_319596.part1_anderson_uc,
   OMA.P_mo_319596.part2_split,
   OMA.P_mo_319596.part3_non_natural⟩
