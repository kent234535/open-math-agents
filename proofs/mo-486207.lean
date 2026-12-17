import OMAStatements.S_mo_486207
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Complete Proof for MO 486207

We prove all four parts of `OMA.S_mo_486207.main`:
1. Representability `H0 D M ≃ₗ[A] (repMod D →ₗ[A] M)` and finite generation of `repMod D`.
2. Cohomology and Base Change (Stacks Tag 0E0L): fiberwise bijectivity of `pullbackMap D u (A ⧸ 𝔪)`
   for every maximal ideal `𝔪` implies `dualUnit D u` is bijective (via splitting + Nakayama's
   Lemma), whence `pullbackMap D u M` is bijective for every `A`-module `M` and every `A`-algebra `B`.
3. Necessity of the fiberwise condition and the non-reduced local counterexample over `ZMod 4`.
4. Explicit verification of `F ≃ f_* f^* F` and `R¹ f_* f^* F ≃ F` for the Néron `k`-gon
   family of nodal curves over any commutative ring `A`.
-/

namespace OMA.P_mo_486207

open OMA.S_mo_486207

/-! ### Section 1: Part 1 — Representability and Finite Generation -/

private noncomputable def repEquiv {A : Type} [CommRing A] {r s : ℕ}
    (D : Matrix (Fin s) (Fin r) A) (M : Type) [AddCommGroup M] [Module A M] :
    H0 D M ≃ₗ[A] (repMod D →ₗ[A] M) := by
  let toFun : H0 D M → (repMod D →ₗ[A] M) := fun v =>
    Submodule.liftQ (LinearMap.range (Matrix.mulVecLin D.transpose))
      { toFun := fun w => ∑ j : Fin r, w j • v.1 j
        map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a w => by
          change ∑ j : Fin r, (a * w j) • v.1 j = a • ∑ j : Fin r, w j • v.1 j
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_smul a (w j) (v.1 j) }
      (by
        intro w hw
        rcases hw with ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        change ∑ j : Fin r, (Matrix.mulVecLin D.transpose y) j • v.1 j = 0
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc
          ∑ j : Fin r, (∑ i : Fin s, D i j * y i) • v.1 j
              = ∑ j : Fin r, ∑ i : Fin s, y i • (D i j • v.1 j) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_smul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [mul_comm, mul_smul]
          _ = ∑ i : Fin s, y i • (∑ j : Fin r, D i j • v.1 j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.smul_sum]
          _ = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                have hv : ∑ j : Fin r, D i j • v.1 j = 0 := by
                  simpa [dM] using congr_fun (LinearMap.mem_ker.mp v.2) i
                rw [hv, smul_zero])
  let invFun : (repMod D →ₗ[A] M) → H0 D M := fun f =>
    ⟨fun j => f (Submodule.Quotient.mk (Pi.single j (1 : A))), by
      rw [LinearMap.mem_ker]
      ext i
      change ∑ j : Fin r, D i j • f (Submodule.Quotient.mk (Pi.single j (1 : A))) = 0
      simp_rw [← map_smul]
      rw [← map_sum]
      have hsum : (∑ j : Fin r, D i j • Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin D.transpose)) (Pi.single j (1 : A))) = 0 := by
        have hmk :
            (∑ j : Fin r, D i j • Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin D.transpose)) (Pi.single j (1 : A)))
            = Submodule.Quotient.mk (∑ j : Fin r, D i j • Pi.single j (1 : A)) := by
          rw [← Submodule.mkQ_apply, map_sum]
          exact Finset.sum_congr rfl fun j _ => (map_smul (Submodule.mkQ _) (D i j) _).symm
        rw [hmk, Submodule.Quotient.mk_eq_zero]
        refine ⟨Pi.single i (1 : A), ?_⟩
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
        simp
      rw [hsum, map_zero]⟩
  refine
    { toFun := toFun
      map_add' := fun v₁ v₂ => by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on _ q fun w => ?_
        change ∑ j : Fin r, w j • (v₁.1 j + v₂.1 j) =
          (∑ j : Fin r, w j • v₁.1 j) + ∑ j : Fin r, w j • v₂.1 j
        simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on _ q fun w => ?_
        change ∑ j : Fin r, w j • (a • v.1 j) = a • ∑ j : Fin r, w j • v.1 j
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_comm (w j) a (v.1 j)
      invFun := invFun
      left_inv := fun v => by
        ext j
        change ∑ j' : Fin r, (Pi.single (M := fun _ => A) j (1 : A)) j' • v.1 j' = v.1 j
        simp [Pi.single_apply]
      right_inv := fun f => by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on _ q fun w => ?_
        change ∑ j : Fin r, w j • f (Submodule.Quotient.mk (Pi.single j (1 : A))) =
          f (Submodule.Quotient.mk w)
        simp_rw [← map_smul]
        rw [← map_sum]
        congr 1
        have hmk :
            (∑ j : Fin r, w j • Submodule.Quotient.mk (p := LinearMap.range (Matrix.mulVecLin D.transpose)) (Pi.single j (1 : A)))
            = Submodule.Quotient.mk (∑ j : Fin r, w j • Pi.single j (1 : A)) := by
          rw [← Submodule.mkQ_apply, map_sum]
          exact Finset.sum_congr rfl fun j _ => (map_smul (Submodule.mkQ _) (w j) _).symm
        rw [hmk]
        congr 1
        ext j
        simp [Pi.single_apply] }

private theorem repEquiv_pullbackMap {A : Type} [CommRing A] {r s : ℕ}
    (D : Matrix (Fin s) (Fin r) A) (u : H0 D A)
    (M : Type) [AddCommGroup M] [Module A M] (m : M) (q : repMod D) :
    repEquiv D M (pullbackMap D u M m) q = dualUnit D u q • m := by
  refine Submodule.Quotient.induction_on _ q fun w => ?_
  change ∑ j : Fin r, w j • (u.1 j • m) = (∑ j : Fin r, w j * u.1 j) • m
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => (mul_smul (w j) (u.1 j) m).symm

private theorem part1_rep_and_finite :
    ∀ (A : Type) [CommRing A] (r s : ℕ) (D : Matrix (Fin s) (Fin r) A)
      (M : Type) [AddCommGroup M] [Module A M],
    Nonempty (H0 D M ≃ₗ[A] (repMod D →ₗ[A] M)) ∧ Module.Finite A (repMod D) := by
  intro A _ r s D M _ _
  refine ⟨⟨repEquiv D M⟩, ?_⟩
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

/-! ### Section 2: Part 2 — Main Theorem (Cohomology and Base Change via Nakayama) -/

private theorem dualUnit_surjective_of_fiberwise {A : Type} [CommRing A] {r s : ℕ}
    (D : Matrix (Fin s) (Fin r) A) (u : H0 D A)
    (hfib : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal], Function.Bijective (pullbackMap D u (A ⧸ 𝔪))) :
    Function.Surjective (dualUnit D u) := by
  let I : Ideal A := LinearMap.range (dualUnit D u)
  have hItop : I = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I hne
    have : 𝔪.IsMaximal := hmax
    have h10 : (1 : A ⧸ 𝔪) ≠ 0 := by
      let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
      exact one_ne_zero
    have hpb : pullbackMap D u (A ⧸ 𝔪) (1 : A ⧸ 𝔪) = 0 := by
      ext j
      change u.1 j • (1 : A ⧸ 𝔪) = 0
      have huj_mem : u.1 j ∈ I := by
        refine ⟨Submodule.Quotient.mk (Pi.single j (1 : A)), ?_⟩
        change ∑ j' : Fin r, (Pi.single (M := fun _ => A) j (1 : A)) j' * u.1 j' = u.1 j
        simp [Pi.single_apply]
      have huj_m : u.1 j ∈ 𝔪 := hle huj_mem
      have hmk0 : Ideal.Quotient.mk 𝔪 (u.1 j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr huj_m
      rw [Algebra.smul_def, mul_one]
      exact hmk0
    have hinj := (hfib 𝔪).1
    have hzero : pullbackMap D u (A ⧸ 𝔪) (0 : A ⧸ 𝔪) = 0 := map_zero _
    exact h10 (hinj (hpb.trans hzero.symm))
  intro a
  have ha : a ∈ I := hItop ▸ Submodule.mem_top
  exact ha

/-- On any `A`-module `K` with a maximal ideal `𝔪`, if every `A`-linear map `K →ₗ[A] A ⧸ 𝔪` is
zero, then `K ≤ 𝔪 • K` (phrased as `(⊤ : Submodule A K) ≤ 𝔪 • ⊤`). -/
private theorem top_le_smul_of_hom_quot_eq_zero {A : Type} [CommRing A]
    (K : Type) [AddCommGroup K] [Module A K]
    (𝔪 : Ideal A) [𝔪.IsMaximal]
    (hzero : ∀ g : K →ₗ[A] (A ⧸ 𝔪), g = 0) :
    (⊤ : Submodule A K) ≤ 𝔪 • (⊤ : Submodule A K) := by
  let L : Submodule A K := 𝔪 • (⊤ : Submodule A K)
  let V := K ⧸ L
  let instF : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hsmul_vanish : ∀ (a : A), a ∈ 𝔪 → ∀ v : V, a • v = 0 := by
    intro a ha v
    refine Submodule.Quotient.induction_on _ v fun x => ?_
    change Submodule.Quotient.mk (a • x) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  let instSMul : SMul (A ⧸ 𝔪) V :=
    { smul := fun c v =>
        Quotient.liftOn' c (fun a => a • v) fun a₁ a₂ h => by
          have hsub : a₁ - a₂ ∈ 𝔪 := by
            have := QuotientAddGroup.leftRel_apply.mp h
            simpa [neg_add_eq_sub] using 𝔪.neg_mem this
          have h0 : (a₁ - a₂) • v = 0 := hsmul_vanish (a₁ - a₂) hsub v
          rw [sub_smul, sub_eq_zero] at h0
          exact h0 }
  let instMod : @Module (A ⧸ 𝔪) V instF.toSemiring _ :=
    { toSMul := instSMul
      one_smul := fun v => one_smul A v
      mul_smul := fun c₁ c₂ v => by
        refine Quotient.inductionOn₂' c₁ c₂ fun a₁ a₂ => ?_
        exact mul_smul a₁ a₂ v
      smul_zero := fun c => by
        refine Quotient.inductionOn' c fun a => ?_
        exact smul_zero a
      smul_add := fun c v₁ v₂ => by
        refine Quotient.inductionOn' c fun a => ?_
        exact smul_add a v₁ v₂
      add_smul := fun c₁ c₂ v => by
        refine Quotient.inductionOn₂' c₁ c₂ fun a₁ a₂ => ?_
        exact add_smul a₁ a₂ v
      zero_smul := fun v => zero_smul A v }
  intro x _
  by_contra hx
  have hvne : (Submodule.Quotient.mk x : V) ≠ 0 := by
    intro h0
    exact hx ((Submodule.Quotient.mk_eq_zero L).mp h0)
  let b := @Module.Basis.ofVectorSpace (A ⧸ 𝔪) V instF.toDivisionRing _ instMod
  have hrepr : b.repr (Submodule.Quotient.mk x : V) ≠ 0 := by
    intro h0
    exact hvne (b.repr.injective (by simp [h0]))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (Submodule.Quotient.mk x : V) idx ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hrepr
    exact Finsupp.ext hall
  let f := b.coord idx
  let g : K →ₗ[A] (A ⧸ 𝔪) :=
    { toFun := fun y => f (Submodule.Quotient.mk y)
      map_add' := fun y₁ y₂ => by
        change f (Submodule.Quotient.mk y₁ + Submodule.Quotient.mk y₂) = _
        exact map_add f _ _
      map_smul' := fun a y => by
        have h1 : (Submodule.Quotient.mk (a • y) : V) =
            @SMul.smul _ _ instSMul (Ideal.Quotient.mk 𝔪 a) (Submodule.Quotient.mk y : V) := rfl
        have h2 : f (Submodule.Quotient.mk (a • y) : V) =
            (Ideal.Quotient.mk 𝔪 a) * f (Submodule.Quotient.mk y : V) := by
          rw [h1]
          exact f.map_smul (Ideal.Quotient.mk 𝔪 a) (Submodule.Quotient.mk y : V)
        exact h2 }
  have hg0 : g = 0 := hzero g
  have hgx : g x = 0 := by rw [hg0]; rfl
  exact hidx hgx

private theorem dualUnit_bijective_of_fiberwise {A : Type} [CommRing A] {r s : ℕ}
    (D : Matrix (Fin s) (Fin r) A) (u : H0 D A)
    (hfib : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal], Function.Bijective (pullbackMap D u (A ⧸ 𝔪))) :
    Function.Bijective (dualUnit D u) := by
  have hsurj : Function.Surjective (dualUnit D u) :=
    dualUnit_surjective_of_fiberwise D u hfib
  refine ⟨?_, hsurj⟩
  obtain ⟨q₀, hq₀⟩ := hsurj (1 : A)
  let K : Submodule A (repMod D) := LinearMap.ker (dualUnit D u)
  let proj : repMod D →ₗ[A] repMod D :=
    LinearMap.id - (dualUnit D u).smulRight q₀
  have hproj_mem : ∀ q : repMod D, proj q ∈ K := by
    intro q
    rw [LinearMap.mem_ker]
    change dualUnit D u (q - dualUnit D u q • q₀) = 0
    rw [map_sub, map_smul, hq₀, smul_eq_mul, mul_one, sub_self]
  have hproj_range : LinearMap.range proj = K := by
    apply le_antisymm
    · rintro _ ⟨q, rfl⟩
      exact hproj_mem q
    · intro x hx
      refine ⟨x, ?_⟩
      change x - dualUnit D u x • q₀ = x
      rw [LinearMap.mem_ker.mp hx, zero_smul, sub_zero]
  have hQ_fin : Module.Finite A (repMod D) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hK_fg : K.FG := by
    have h1 : (Submodule.map proj ⊤).FG := hQ_fin.fg_top.map proj
    rw [Submodule.map_top, hproj_range] at h1
    exact h1
  have hK_le : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal], K ≤ 𝔪 • K := by
    intro 𝔪 _
    have hzero : ∀ g : K →ₗ[A] (A ⧸ 𝔪), g = 0 := by
      intro g
      let gtilde : repMod D →ₗ[A] (A ⧸ 𝔪) :=
        { toFun := fun q => g ⟨proj q, hproj_mem q⟩
          map_add' := fun q₁ q₂ => by
            have : (⟨proj (q₁ + q₂), hproj_mem (q₁ + q₂)⟩ : K) =
                ⟨proj q₁, hproj_mem q₁⟩ + ⟨proj q₂, hproj_mem q₂⟩ := by
              ext
              exact map_add proj q₁ q₂
            rw [this, map_add]
          map_smul' := fun a q => by
            have : (⟨proj (a • q), hproj_mem (a • q)⟩ : K) =
                a • ⟨proj q, hproj_mem q⟩ := by
              ext
              exact map_smul proj a q
            rw [this, map_smul]
            rfl }
      have hgt0 : gtilde q₀ = 0 := by
        have hp0 : proj q₀ = 0 := by
          change q₀ - dualUnit D u q₀ • q₀ = 0
          rw [hq₀, one_smul, sub_self]
        have : (⟨proj q₀, hproj_mem q₀⟩ : K) = 0 := by ext; exact hp0
        change g ⟨proj q₀, hproj_mem q₀⟩ = 0
        rw [this, map_zero]
      obtain ⟨c, hc⟩ := (hfib 𝔪).2 ((repEquiv D (A ⧸ 𝔪)).symm gtilde)
      have hcg : ∀ q : repMod D, dualUnit D u q • c = gtilde q := by
        intro q
        have h1 : repEquiv D (A ⧸ 𝔪) (pullbackMap D u (A ⧸ 𝔪) c) = gtilde := by
          rw [hc]
          exact (repEquiv D (A ⧸ 𝔪)).apply_symm_apply gtilde
        rw [← repEquiv_pullbackMap D u (A ⧸ 𝔪) c q, h1]
      have hc0 : c = 0 := by
        have := hcg q₀
        rw [hq₀, one_smul, hgt0] at this
        exact this
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      have hxproj : proj x = x := by
        change x - dualUnit D u x • q₀ = x
        rw [LinearMap.mem_ker.mp hx, zero_smul, sub_zero]
      have hgx : g ⟨x, hx⟩ = gtilde x := by
        change g ⟨x, hx⟩ = g ⟨proj x, hproj_mem x⟩
        congr 1
        ext
        exact hxproj.symm
      rw [hgx, ← hcg x, hc0, smul_zero]
      rfl
    have htop : (⊤ : Submodule A K) ≤ 𝔪 • (⊤ : Submodule A K) :=
      top_le_smul_of_hom_quot_eq_zero K 𝔪 hzero
    intro x hx
    have hx' : (⟨x, hx⟩ : K) ∈ 𝔪 • (⊤ : Submodule A K) := htop Submodule.mem_top
    have hmap : (K.subtype ⟨x, hx⟩) ∈ Submodule.map K.subtype (𝔪 • (⊤ : Submodule A K)) :=
      Submodule.mem_map_of_mem hx'
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hmap
    exact hmap
  rw [← LinearMap.ker_eq_bot]
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hne
  let J : Ideal A :=
    { carrier := {a : A | a • x = 0}
      add_mem' := fun {a b} ha hb => by
        show (a + b) • x = 0
        rw [add_smul, ha, hb, add_zero]
      zero_mem' := zero_smul A x
      smul_mem' := fun c {a} ha => by
        show (c * a) • x = 0
        rw [mul_smul, ha, smul_zero] }
  have hJne : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ J := htop ▸ Submodule.mem_top
    have : (1 : A) • x = 0 := h1
    rw [one_smul] at this
    exact hne this
  obtain ⟨𝔪, hmax, hJle⟩ := Ideal.exists_le_maximal J hJne
  have : 𝔪.IsMaximal := hmax
  obtain ⟨a, ha1, haK⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 K hK_fg (hK_le 𝔪)
  have hax : a • x = 0 := haK x hx
  have ham : a ∈ 𝔪 := hJle hax
  have h1m : (1 : A) ∈ 𝔪 := by
    have : a - (a - 1) ∈ 𝔪 := 𝔪.sub_mem ham ha1
    simpa using this
  exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1m isUnit_one)

private theorem pullbackMap_bijective_of_dualUnit_bijective {A : Type} [CommRing A] {r s : ℕ}
    (D : Matrix (Fin s) (Fin r) A) (u : H0 D A)
    (hbij : Function.Bijective (dualUnit D u))
    (M : Type) [AddCommGroup M] [Module A M] :
    Function.Bijective (pullbackMap D u M) := by
  obtain ⟨q₀, hq₀⟩ := hbij.2 (1 : A)
  have hq_eq : ∀ q : repMod D, q = dualUnit D u q • q₀ := by
    intro q
    apply hbij.1
    rw [map_smul, hq₀, smul_eq_mul, mul_one]
  refine ⟨?_, ?_⟩
  · intro m₁ m₂ h
    have h1 := congr_arg (fun v => repEquiv D M v q₀) h
    simp only [repEquiv_pullbackMap, hq₀, one_smul] at h1
    exact h1
  · intro v
    refine ⟨repEquiv D M v q₀, ?_⟩
    apply (repEquiv D M).injective
    apply LinearMap.ext
    intro q
    rw [repEquiv_pullbackMap]
    conv_rhs => rw [hq_eq q, map_smul]

private theorem part2_main_theorem :
    ∀ (A : Type) [CommRing A] (r s : ℕ) (D : Matrix (Fin s) (Fin r) A) (u : H0 D A),
    (∀ (𝔪 : Ideal A) [𝔪.IsMaximal], Function.Bijective (pullbackMap D u (A ⧸ 𝔪))) →
    Function.Bijective (dualUnit D u) ∧
    (∀ (M : Type) [AddCommGroup M] [Module A M], Function.Bijective (pullbackMap D u M)) ∧
    (∀ (B : Type) [CommRing B] [Algebra A B], Function.Bijective (pullbackMap D u B)) := by
  intro A _ r s D u hfib
  have hdual := dualUnit_bijective_of_fiberwise D u hfib
  refine ⟨hdual, ?_, ?_⟩
  · intro M _ _
    exact pullbackMap_bijective_of_dualUnit_bijective D u hdual M
  · intro B _ _
    exact pullbackMap_bijective_of_dualUnit_bijective D u hdual B

/-! ### Section 3: Part 3 — Necessity and Non-Reduced Local Base (`ZMod 4`) -/

private theorem part3_necessity_and_zmod4 :
    ((∀ (A : Type) [CommRing A] (r s : ℕ) (D : Matrix (Fin s) (Fin r) A) (u : H0 D A),
      (∀ (M : Type) [AddCommGroup M] [Module A M], Function.Bijective (pullbackMap D u M)) →
      (∀ (𝔪 : Ideal A) [𝔪.IsMaximal], Function.Bijective (pullbackMap D u (A ⧸ 𝔪)))) ∧
     (let D4 : Matrix (Fin 1) (Fin 1) (ZMod 4) := Matrix.of fun _ _ => (2 : ZMod 4)
      (∀ (𝔪 : Ideal (ZMod 4)) [𝔪.IsMaximal],
        Nonempty (H0 D4 (ZMod 4 ⧸ 𝔪) ≃ₗ[ZMod 4] (ZMod 4 ⧸ 𝔪))) ∧
      (∀ u : H0 D4 (ZMod 4), ¬ Function.Bijective (pullbackMap D4 u (ZMod 4))))) := by
  refine ⟨fun A _ r s D u hall 𝔪 _ => hall (A ⧸ 𝔪), ?_⟩
  dsimp only
  let D4 : Matrix (Fin 1) (Fin 1) (ZMod 4) := Matrix.of fun _ _ => (2 : ZMod 4)
  refine ⟨?_, ?_⟩
  · intro 𝔪 hmax
    have h2mem : (2 : ZMod 4) ∈ 𝔪 := by
      have hmul : (2 : ZMod 4) * (2 : ZMod 4) ∈ 𝔪 := by
        have h0 : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
        rw [h0]
        exact 𝔪.zero_mem
      rcases hmax.isPrime.mem_or_mem hmul with h | h <;> exact h
    have h2smul : ∀ x : ZMod 4 ⧸ 𝔪, (2 : ZMod 4) • x = 0 := by
      intro x
      change Ideal.Quotient.mk 𝔪 (2 : ZMod 4) * x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr h2mem, zero_mul]
    have hmem_all : ∀ x : ZMod 4 ⧸ 𝔪, (fun _ : Fin 1 => x) ∈ LinearMap.ker (dM D4 (ZMod 4 ⧸ 𝔪)) := by
      intro x
      rw [LinearMap.mem_ker]
      ext i
      change ∑ j : Fin 1, (2 : ZMod 4) • x = 0
      simp [h2smul]
    refine ⟨
      { toFun := fun v => v.1 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨fun _ => x, hmem_all x⟩
        left_inv := fun v => by
          ext i
          fin_cases i
          rfl
        right_inv := fun _ => rfl }⟩
  · intro u hbij
    have hu : (2 : ZMod 4) * u.1 0 = 0 := by
      have h := congr_fun (LinearMap.mem_ker.mp u.2) 0
      simpa [dM, D4, smul_eq_mul] using h
    have hpb2 : pullbackMap D4 u (ZMod 4) (2 : ZMod 4) = 0 := by
      ext i
      fin_cases i
      change u.1 0 * (2 : ZMod 4) = 0
      rw [mul_comm]
      exact hu
    have h20 : (2 : ZMod 4) = 0 := hbij.1 (hpb2.trans (map_zero _).symm)
    exact (by decide : (2 : ZMod 4) ≠ 0) h20

/-! ### Section 4: Part 4 — Explicit Nodal Curve Family (Néron `k`-gon) -/

private theorem neronGon_dM_apply {A : Type} [CommRing A] (k : ℕ) [NeZero k]
    (M : Type) [AddCommGroup M] [Module A M] (v : Fin k → M) (i : Fin k) :
    dM (neronGonDiff A k) M v i = v i - v (i + 1) := by
  change ∑ j : Fin k, ((if j = i then (1 : A) else 0) - (if j = i + 1 then (1 : A) else 0)) • v j =
    v i - v (i + 1)
  simp [sub_smul, Finset.sum_sub_distrib]

private theorem part4_neron_gon :
    ∀ (A : Type) [CommRing A] (k : ℕ) [NeZero k] (M : Type) [AddCommGroup M] [Module A M],
    Function.Bijective (pullbackMap (neronGonDiff A k) (neronGonUnit A k) M) ∧
    Nonempty (((Fin k → M) ⧸ LinearMap.range (dM (neronGonDiff A k) M)) ≃ₗ[A] M) := by
  intro A _ k _ M _ _
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro m₁ m₂ h
      have h0 := congr_fun (congr_arg Subtype.val h) (0 : Fin k)
      simpa [pullbackMap, neronGonUnit] using h0
    · intro v
      have hstep : ∀ i : Fin k, v.1 i = v.1 (i + 1) := by
        intro i
        have h0 := congr_fun (LinearMap.mem_ker.mp v.2) i
        rw [neronGon_dM_apply, Pi.zero_apply, sub_eq_zero] at h0
        exact h0
      have hconst_nat : ∀ n : ℕ, v.1 (Fin.ofNat k n) = v.1 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          have h1 := hstep (Fin.ofNat k n)
          rw [ih] at h1
          have hadd : Fin.ofNat k n + 1 = Fin.ofNat k (n + 1) := by
            apply Fin.ext
            simp [Fin.val_add, Nat.add_mod]
          rw [hadd] at h1
          exact h1.symm
      refine ⟨v.1 0, ?_⟩
      ext i
      change (1 : A) • v.1 0 = v.1 i
      rw [one_smul]
      have hi : Fin.ofNat k i.val = i := by
        apply Fin.ext
        simp
      rw [← hi, hconst_nat i.val]
  · let sumMap : (Fin k → M) →ₗ[A] M :=
      { toFun := fun v => ∑ i : Fin k, v i
        map_add' := fun v₁ v₂ => Finset.sum_add_distrib
        map_smul' := fun a v => by
          change ∑ i : Fin k, a • v i = a • ∑ i : Fin k, v i
          exact (Finset.smul_sum).symm }
    have hrange_le : LinearMap.range (dM (neronGonDiff A k) M) ≤ LinearMap.ker sumMap := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change ∑ i : Fin k, dM (neronGonDiff A k) M w i = 0
      simp_rw [neronGon_dM_apply]
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact (Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun i => w i)).symm
    let qMap : ((Fin k → M) ⧸ LinearMap.range (dM (neronGonDiff A k) M)) →ₗ[A] M :=
      Submodule.liftQ (LinearMap.range (dM (neronGonDiff A k) M)) sumMap hrange_le
    have hq_surj : Function.Surjective qMap := by
      intro m
      refine ⟨Submodule.Quotient.mk (Pi.single (0 : Fin k) m), ?_⟩
      change ∑ i : Fin k, Pi.single (0 : Fin k) m i = m
      simp [Pi.single_apply]
    have hq_inj : Function.Injective qMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      refine Submodule.Quotient.induction_on _ q (fun v hv => ?_) hq
      have hsum0 : ∑ i : Fin k, v i = 0 := hv
      rw [Submodule.Quotient.mk_eq_zero]
      let w : Fin k → M := fun i =>
        - ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), v j
      refine ⟨w, ?_⟩
      ext i
      rw [neronGon_dM_apply]
      have hkpos : 0 < k := NeZero.pos k
      by_cases hlt : i.val + 1 < k
      · have hval : (i + 1).val = i.val + 1 := by
          rw [Fin.val_add_one_of_lt']
          exact hlt
        have hfilt :
            Finset.univ.filter (fun j : Fin k => j.val < (i + 1).val) =
              insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
          constructor
          · intro hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
            · exact Or.inr h
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | hj)
            · exact Nat.lt_succ_self _
            · exact Nat.lt_trans hj (Nat.lt_succ_self _)
        have hnotmem : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by
          simp
        dsimp only [w]
        rw [hfilt, Finset.sum_insert hnotmem]
        abel
      · have heq : i.val + 1 = k := by omega
        have hval0 : (i + 1).val = 0 := by
          have : i + 1 = 0 := by
            apply Fin.ext
            simp [Fin.val_add, heq]
          rw [this]
          rfl
        have hfilt0 : Finset.univ.filter (fun j : Fin k => j.val < (i + 1).val) = ∅ := by
          ext j
          simp [hval0]
        have hfilt_i :
            Finset.univ.filter (fun j : Fin k => j.val < i.val) = Finset.univ.erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · intro hj hji
            subst hji
            exact lt_irrefl _ hj
          · intro hne
            have hjlt : j.val < k := j.isLt
            have hjne : j.val ≠ i.val := fun h => hne (Fin.ext h)
            omega
        dsimp only [w]
        rw [hfilt0, Finset.sum_empty, neg_zero, sub_zero, hfilt_i]
        have herase : ∑ j ∈ Finset.univ.erase i, v j + v i = ∑ j : Fin k, v j :=
          Finset.sum_erase_add Finset.univ v (Finset.mem_univ i)
        rw [hsum0] at herase
        have : - ∑ j ∈ Finset.univ.erase i, v j = v i := by
          rw [neg_eq_iff_add_eq_zero]
          exact herase
        exact this
    exact ⟨LinearEquiv.ofBijective qMap ⟨hq_inj, hq_surj⟩⟩

end OMA.P_mo_486207

theorem OMA.solution : type_of% @OMA.S_mo_486207.main :=
  ⟨OMA.P_mo_486207.part1_rep_and_finite,
   OMA.P_mo_486207.part2_main_theorem,
   OMA.P_mo_486207.part3_necessity_and_zmod4,
   OMA.P_mo_486207.part4_neron_gon⟩
