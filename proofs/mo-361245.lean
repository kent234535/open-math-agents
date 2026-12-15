import OMAStatements.S_mo_361245
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Basic

namespace OMA.P_mo_361245

open CategoryTheory OMA.S_mo_361245

universe u

section Helpers

variable {k : Type u} [Field k]

private lemma d_comp_d_apply (F : CochainComplex (ModuleCat.{u} k) ℕ)
    (i j l : ℕ) (x : F.X i) : (F.d j l) ((F.d i j) x) = 0 :=
  congrArg (fun f => f x) (F.d_comp_d i j l)

private def quotientComplex (F : CochainComplex (ModuleCat.{u} k) ℕ)
    (I : ∀ n : ℕ, Submodule k (F.X n))
    (hI : ∀ i j : ℕ, I i ≤ (I j).comap (F.d i j).hom) :
    CochainComplex (ModuleCat.{u} k) ℕ where
  X n := ModuleCat.of k (F.X n ⧸ I n)
  d i j := ModuleCat.ofHom (Submodule.mapQ (I i) (I j) (F.d i j).hom (hI i j))
  shape i j hij := by
    ext x
    change Submodule.Quotient.mk ((F.d i j) x) = 0
    rw [F.shape i j hij]
    simp
  d_comp_d' i j l _ _ := by
    ext x
    change Submodule.Quotient.mk ((F.d j l) ((F.d i j) x)) = 0
    rw [d_comp_d_apply F i j l x]
    simp

private def quotientMap (F : CochainComplex (ModuleCat.{u} k) ℕ)
    (I : ∀ n : ℕ, Submodule k (F.X n))
    (hI : ∀ i j : ℕ, I i ≤ (I j).comap (F.d i j).hom) :
    F ⟶ quotientComplex F I hI where
  f n := ModuleCat.ofHom (I n).mkQ
  comm' i j _ := by
    ext x
    rfl

private lemma isIso_of_bijective_moduleCat {M N : ModuleCat.{u} k} (f : M ⟶ N)
    (hf : Function.Bijective f.hom) : IsIso f := by
  let e : M ≃ₗ[k] N := LinearEquiv.ofBijective f.hom hf
  have h : f = e.toModuleIso.hom := by
    ext x
    rfl
  rw [h]
  infer_instance

private lemma shortComplex_homologyMap_eval {S₁ S₂ : ShortComplex (ModuleCat.{u} k)}
    (φ : S₁ ⟶ S₂) (x : S₁.X₂) (hx : S₁.g x = 0) :
    (S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom)
      (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨φ.τ₂ x, by
        show S₂.g (φ.τ₂ x) = 0
        have h := congrArg (fun f => f x) φ.comm₂₃
        change S₂.g (φ.τ₂ x) = φ.τ₃ (S₁.g x) at h
        rw [h, hx, map_zero]⟩ := by
  have h1 : S₁.moduleCatLeftHomologyData.π ≫ S₁.moduleCatHomologyIso.inv ≫
      ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom =
      S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ S₂.moduleCatCyclesIso.hom ≫
      S₂.moduleCatLeftHomologyData.π := by
    rw [← Category.assoc, ← ShortComplex.moduleCatCyclesIso_inv_π, Category.assoc,
      ← Category.assoc S₁.homologyπ, ShortComplex.homologyπ_naturality,
      Category.assoc, ShortComplex.π_moduleCatCyclesIso_hom]
  have h2 : S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
      S₂.moduleCatCyclesIso.hom ≫ S₂.moduleCatLeftHomologyData.i =
      S₁.moduleCatLeftHomologyData.i ≫ φ.τ₂ := by
    calc S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
          S₂.moduleCatCyclesIso.hom ≫ S₂.moduleCatLeftHomologyData.i
        = S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
          (S₂.moduleCatCyclesIso.hom ≫ S₂.moduleCatLeftHomologyData.i) := by simp
      _ = S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ S₂.iCycles := by
          rw [ShortComplex.moduleCatCyclesIso_hom_i]
      _ = S₁.moduleCatCyclesIso.inv ≫ (ShortComplex.cyclesMap φ ≫ S₂.iCycles) := by simp
      _ = S₁.moduleCatCyclesIso.inv ≫ (S₁.iCycles ≫ φ.τ₂) := by
          rw [ShortComplex.cyclesMap_i]
      _ = (S₁.moduleCatCyclesIso.inv ≫ S₁.iCycles) ≫ φ.τ₂ := by simp
      _ = S₁.moduleCatLeftHomologyData.i ≫ φ.τ₂ := by
          rw [ShortComplex.moduleCatCyclesIso_inv_iCycles]
  have hval : ((S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
      S₂.moduleCatCyclesIso.hom) ⟨x, hx⟩ : S₂.moduleCatLeftHomologyData.K).1 = φ.τ₂ x :=
    congrArg (fun f => f (⟨x, hx⟩ : S₁.moduleCatLeftHomologyData.K)) h2
  have h1' := congrArg (fun f => f (⟨x, hx⟩ : S₁.moduleCatLeftHomologyData.K)) h1
  change (S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫
      S₂.moduleCatHomologyIso.hom) (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk
        ((S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
          S₂.moduleCatCyclesIso.hom) ⟨x, hx⟩) at h1'
  rw [h1']
  congr 1
  exact Subtype.ext hval

end Helpers

section Truncation

variable {k : Type u} [Field k]

/-- The acyclic truncation DG-ideal `I`: `0` below `N`, a complement `C` of `ker d^N` in
degree `N`, and all of `A^n` above degree `N`. -/
private def truncIdeal (A : CDGA k) (N : ℕ) (C : Submodule k (A.toComplex.X N)) :
    ∀ n : ℕ, Submodule k (A.toComplex.X n) :=
  fun n =>
    if h : n = N then h ▸ C
    else if n < N then ⊥
    else ⊤

private lemma truncIdeal_eq_N (A : CDGA k) (N : ℕ) (C : Submodule k (A.toComplex.X N)) :
    truncIdeal A N C N = C := by
  simp [truncIdeal]

private lemma truncIdeal_of_lt (A : CDGA k) (N : ℕ) (C : Submodule k (A.toComplex.X N))
    {n : ℕ} (hn : n < N) : truncIdeal A N C n = ⊥ := by
  have hne : n ≠ N := Nat.ne_of_lt hn
  simp [truncIdeal, hne, hn]

private lemma truncIdeal_of_gt (A : CDGA k) (N : ℕ) (C : Submodule k (A.toComplex.X N))
    {n : ℕ} (hn : N < n) : truncIdeal A N C n = ⊤ := by
  have hne : n ≠ N := Nat.ne_of_gt hn
  have hlt : ¬ n < N := Nat.not_lt.2 (Nat.le_of_lt hn)
  simp [truncIdeal, hne, hlt]

private lemma truncIdeal_d_stable (A : CDGA k) (N : ℕ) (C : Submodule k (A.toComplex.X N)) :
    ∀ i j : ℕ, truncIdeal A N C i ≤ (truncIdeal A N C j).comap (A.toComplex.d i j).hom := by
  intro i j x hx
  change (A.toComplex.d i j) x ∈ truncIdeal A N C j
  by_cases hij : i + 1 = j
  · subst hij
    by_cases hi : i < N
    · rw [truncIdeal_of_lt A N C hi, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
    · have hj : N < i + 1 := by omega
      rw [truncIdeal_of_gt A N C hj]
      trivial
  · rw [A.toComplex.shape i j (by simpa [ComplexShape.up_Rel] using hij)]
    exact Submodule.zero_mem _

private lemma truncIdeal_mul_left (A : CDGA k) (hconn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
    (N : ℕ) (C : Submodule k (A.toComplex.X N)) :
    ∀ (i j : ℕ) (x : A.toComplex.X i) (y : A.toComplex.X j),
      x ∈ truncIdeal A N C i → A.mul i j x y ∈ truncIdeal A N C (i + j) := by
  intro i j x y hx
  by_cases hi : i < N
  · rw [truncIdeal_of_lt A N C hi, Submodule.mem_bot] at hx
    rw [hx, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · by_cases hj : j = 0
    · subst hj
      obtain ⟨c, rfl⟩ := hconn y
      rw [map_smul, A.mul_one]
      exact (truncIdeal A N C i).smul_mem c hx
    · have hgt : N < i + j := by omega
      rw [truncIdeal_of_gt A N C hgt]
      trivial

private lemma truncIdeal_mul_right (A : CDGA k) (hconn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
    (N : ℕ) (C : Submodule k (A.toComplex.X N)) :
    ∀ (i j : ℕ) (x : A.toComplex.X i) (y : A.toComplex.X j),
      y ∈ truncIdeal A N C j → A.mul i j x y ∈ truncIdeal A N C (i + j) := by
  intro i j x y hy
  by_cases hj : j < N
  · rw [truncIdeal_of_lt A N C hj, Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact Submodule.zero_mem _
  · by_cases hi : i = 0
    · subst hi
      obtain ⟨c, rfl⟩ := hconn x
      rw [map_smul, LinearMap.smul_apply]
      refine (truncIdeal A N C (0 + j)).smul_mem c ?_
      have hmem : ∀ (m : ℕ) (hm : m = j) (z : A.toComplex.X m),
          DirectSum.of (fun n => (A.toComplex.X n : Type u)) m z =
            DirectSum.of (fun n => (A.toComplex.X n : Type u)) j y →
          z ∈ truncIdeal A N C m := by
        intro m hm z hz
        subst hm
        have hzy : z = y := DirectSum.of_injective (β := fun n => (A.toComplex.X n : Type u)) m hz
        rwa [hzy]
      exact hmem (0 + j) (Nat.zero_add j) (A.mul 0 j A.one y) (A.one_mul j y)
    · have hgt : N < i + j := by omega
      rw [truncIdeal_of_gt A N C hgt]
      trivial

private def quotientMul (A : CDGA k)
    (I : ∀ n : ℕ, Submodule k (A.toComplex.X n))
    (hL : ∀ i j x y, x ∈ I i → A.mul i j x y ∈ I (i + j))
    (hR : ∀ i j x y, y ∈ I j → A.mul i j x y ∈ I (i + j))
    (i j : ℕ) :
    (A.toComplex.X i ⧸ I i) →ₗ[k] (A.toComplex.X j ⧸ I j) →ₗ[k]
      (A.toComplex.X (i + j) ⧸ I (i + j)) :=
  (I i).liftQ
    { toFun := fun x =>
        (I j).liftQ ((I (i + j)).mkQ.comp (A.mul i j x)) (by
          intro y hy
          change (I (i + j)).mkQ (A.mul i j x y) = 0
          exact (Submodule.Quotient.mk_eq_zero (I (i + j))).2 (hR i j x y hy))
      map_add' := fun x₁ x₂ => by
        ext y
        change Submodule.Quotient.mk (A.mul i j (x₁ + x₂) y) =
          Submodule.Quotient.mk (A.mul i j x₁ y) + Submodule.Quotient.mk (A.mul i j x₂ y)
        rw [map_add, LinearMap.add_apply, Submodule.Quotient.mk_add]
      map_smul' := fun c x => by
        ext y
        change (I (i + j)).mkQ (A.mul i j (c • x) y) =
          c • (I (i + j)).mkQ (A.mul i j x y)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
    (by
      intro x hx
      ext y
      change Submodule.Quotient.mk (A.mul i j x y) = 0
      exact (Submodule.Quotient.mk_eq_zero (I (i + j))).2 (hL i j x y hx))

private def quotientDirectSumMap (A : CDGA k)
    (I : ∀ n : ℕ, Submodule k (A.toComplex.X n))
    (hI : ∀ i j : ℕ, I i ≤ (I j).comap (A.toComplex.d i j).hom) :
    DirectSum ℕ (fun m => (A.toComplex.X m : Type u)) →ₗ[k]
      DirectSum ℕ (fun m => ((quotientComplex A.toComplex I hI).X m : Type u)) :=
  DirectSum.lmap (fun m =>
    ((I m).mkQ : (A.toComplex.X m : Type u) →ₗ[k] ((quotientComplex A.toComplex I hI).X m : Type u)))

private lemma quotientDirectSumMap_of (A : CDGA k)
    (I : ∀ n : ℕ, Submodule k (A.toComplex.X n))
    (hI : ∀ i j : ℕ, I i ≤ (I j).comap (A.toComplex.d i j).hom)
    (m : ℕ) (x : A.toComplex.X m) :
    quotientDirectSumMap A I hI (DirectSum.of (fun n => (A.toComplex.X n : Type u)) m x) =
      DirectSum.of (fun n => ((quotientComplex A.toComplex I hI).X n : Type u)) m
        (Submodule.Quotient.mk x) := by
  change DirectSum.lmap _ (DirectSum.lof k ℕ (fun n => (A.toComplex.X n : Type u)) m x) =
    DirectSum.lof k ℕ (fun n => ((quotientComplex A.toComplex I hI).X n : Type u)) m
      (Submodule.Quotient.mk x)
  exact DirectSum.lmap_lof (fun n => ((I n).mkQ : (A.toComplex.X n : Type u) →ₗ[k] ((quotientComplex A.toComplex I hI).X n : Type u))) m x

private def quotientCDGA (A : CDGA k)
    (I : ∀ n : ℕ, Submodule k (A.toComplex.X n))
    (hI : ∀ i j : ℕ, I i ≤ (I j).comap (A.toComplex.d i j).hom)
    (hL : ∀ i j x y, x ∈ I i → A.mul i j x y ∈ I (i + j))
    (hR : ∀ i j x y, y ∈ I j → A.mul i j x y ∈ I (i + j)) : CDGA k where
  toComplex := quotientComplex A.toComplex I hI
  mul := quotientMul A I hL hR
  one := Submodule.Quotient.mk A.one
  one_mul := by
    intro n q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h := congrArg (quotientDirectSumMap A I hI) (A.one_mul n x)
    simp only [quotientDirectSumMap_of] at h
    exact h
  mul_one := by
    intro n q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact congrArg Submodule.Quotient.mk (A.mul_one n x)
  mul_assoc := by
    intro i j l q₁ q₂ q₃
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q₃
    have h := congrArg (quotientDirectSumMap A I hI) (A.mul_assoc i j l x y z)
    simp only [quotientDirectSumMap_of] at h
    exact h
  mul_comm := by
    intro i j q₁ q₂
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    have h := congrArg (quotientDirectSumMap A I hI) (A.mul_comm i j x y)
    simp only [map_smul, quotientDirectSumMap_of] at h
    exact h
  d_mul := by
    intro i j q₁ q₂
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    have h := congrArg (quotientDirectSumMap A I hI) (A.d_mul i j x y)
    simp only [map_add, map_smul, quotientDirectSumMap_of] at h
    exact h

private def quotientCDGAHom (A : CDGA k)
    (I : ∀ n : ℕ, Submodule k (A.toComplex.X n))
    (hI : ∀ i j : ℕ, I i ≤ (I j).comap (A.toComplex.d i j).hom)
    (hL : ∀ i j x y, x ∈ I i → A.mul i j x y ∈ I (i + j))
    (hR : ∀ i j x y, y ∈ I j → A.mul i j x y ∈ I (i + j)) :
    CDGAHom A (quotientCDGA A I hI hL hR) where
  toHom := quotientMap A.toComplex I hI
  map_one := rfl
  map_mul := fun _ _ _ _ => rfl

private lemma subsingleton_homology_of_subsingleton_obj
    (F : CochainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) [Subsingleton (F.X n)] :
    Subsingleton (F.homology n) := by
  let S := F.sc n
  have : Subsingleton S.X₂ := ‹Subsingleton (F.X n)›
  have : Subsingleton (LinearMap.ker S.g.hom) := ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have : Subsingleton S.moduleCatLeftHomologyData.H :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  exact (S.moduleCatHomologyIso.symm.toLinearEquiv.surjective).subsingleton

private lemma quasiIso_truncation (A : CDGA k) (N : ℕ)
    (C : Submodule k (A.toComplex.X N))
    (hC : IsCompl (LinearMap.ker (A.toComplex.d N (N + 1)).hom) C)
    (hbdd : ∀ n : ℕ, N < n → Subsingleton (A.toComplex.homology n)) :
    QuasiIso (quotientMap A.toComplex (truncIdeal A N C) (truncIdeal_d_stable A N C)) := by
  let F := A.toComplex
  let I := truncIdeal A N C
  let hI := truncIdeal_d_stable A N C
  let π := quotientMap F I hI
  change QuasiIso π
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hgt : N < n
  · have : Subsingleton (F.homology n) := hbdd n hgt
    have : Subsingleton ((quotientComplex F I hI).X n) := by
      change Subsingleton (F.X n ⧸ I n)
      have htop : I n = ⊤ := truncIdeal_of_gt A N C hgt
      rw [htop]
      exact ⟨fun q₁ q₂ => by
        obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        exact (Submodule.Quotient.eq _).2 trivial⟩
    have : Subsingleton ((quotientComplex F I hI).homology n) :=
      subsingleton_homology_of_subsingleton_obj (quotientComplex F I hI) n
    exact isIso_of_bijective_moduleCat (HomologicalComplex.homologyMap π n)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · let S₁ : ShortComplex (ModuleCat.{u} k) := F.sc n
    let S₂ : ShortComplex (ModuleCat.{u} k) := (quotientComplex F I hI).sc n
    let φ : S₁ ⟶ S₂ :=
      (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n).map π
    change IsIso (ShortComplex.homologyMap φ)
    let ψ : S₁.moduleCatLeftHomologyData.H ⟶ S₂.moduleCatLeftHomologyData.H :=
      S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom
    have hψ_eq : ShortComplex.homologyMap φ =
        S₁.moduleCatHomologyIso.hom ≫ ψ ≫ S₂.moduleCatHomologyIso.inv := by
      simp [ψ]
    rw [hψ_eq]
    have hnext : (ComplexShape.up ℕ).next n = n + 1 := by simp
    have hIN : I N = C := truncIdeal_eq_N A N C
    have hψ_bij : Function.Bijective ψ.hom := by
      constructor
      · -- Injectivity of ψ for n ≤ N
        intro q₁ q₂ hq
        obtain ⟨c₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨c₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        have hc_ker : S₁.g (c₁.1 - c₂.1) = 0 := sub_mem c₁.2 c₂.2
        have hsub : ψ (Submodule.Quotient.mk ⟨c₁.1 - c₂.1, hc_ker⟩) = 0 := by
          have h1 : ψ (Submodule.Quotient.mk ⟨c₁.1 - c₂.1, hc_ker⟩) =
              ψ (Submodule.Quotient.mk c₁) - ψ (Submodule.Quotient.mk c₂) :=
            map_sub ψ.hom (Submodule.Quotient.mk c₁) (Submodule.Quotient.mk c₂)
          rw [h1, sub_eq_zero]
          exact hq
        rw [shortComplex_homologyMap_eval φ (c₁.1 - c₂.1) hc_ker] at hsub
        have hsub' : (Submodule.Quotient.mk ⟨φ.τ₂ (c₁.1 - c₂.1), by
            show S₂.g (φ.τ₂ (c₁.1 - c₂.1)) = 0
            have h := congrArg (fun f => f (c₁.1 - c₂.1)) φ.comm₂₃
            change S₂.g (φ.τ₂ (c₁.1 - c₂.1)) = φ.τ₃ (S₁.g (c₁.1 - c₂.1)) at h
            rw [h, hc_ker, map_zero]⟩ :
            LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) = 0 := hsub
        rw [Submodule.Quotient.mk_eq_zero] at hsub'
        obtain ⟨wbar, hwbar⟩ := hsub'
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ wbar
        let x : F.X n := c₁.1 - c₂.1
        have hrel : (Submodule.Quotient.mk (F.d ((ComplexShape.up ℕ).prev n) n w) :
            F.X n ⧸ I n) = Submodule.Quotient.mk x :=
          congrArg Subtype.val hwbar
        rw [Submodule.Quotient.eq] at hrel
        have hmem : x - F.d ((ComplexShape.up ℕ).prev n) n w ∈ I n := by
          simpa [neg_sub] using (I n).neg_mem hrel
        have hx_ker : F.d n ((ComplexShape.up ℕ).next n) x = 0 := hc_ker
        have hdiff_ker : F.d n ((ComplexShape.up ℕ).next n)
            (x - F.d ((ComplexShape.up ℕ).prev n) n w) = 0 := by
          rw [map_sub, hx_ker, d_comp_d_apply, sub_self]
        have hrange : x ∈ LinearMap.range S₁.f.hom := by
          by_cases hnN : n = N
          · subst n
            rw [hIN] at hmem
            have hker : x - F.d ((ComplexShape.up ℕ).prev N) N w ∈
                LinearMap.ker (F.d N (N + 1)).hom := by
              change F.d N (N + 1) (x - F.d ((ComplexShape.up ℕ).prev N) N w) = 0
              rw [← hnext]
              exact hdiff_ker
            have hbot : x - F.d ((ComplexShape.up ℕ).prev N) N w = 0 := by
              have := Submodule.mem_inf.2 ⟨hker, hmem⟩
              rw [hC.inf_eq_bot, Submodule.mem_bot] at this
              exact this
            exact ⟨w, (sub_eq_zero.1 hbot).symm⟩
          · have hlt : n < N := by omega
            have hbot_n : I n = ⊥ := truncIdeal_of_lt A N C hlt
            rw [hbot_n, Submodule.mem_bot] at hmem
            exact ⟨w, (sub_eq_zero.1 hmem).symm⟩
        obtain ⟨u, hu⟩ := hrange
        change (Submodule.Quotient.mk c₁ :
          LinearMap.ker S₁.g.hom ⧸ LinearMap.range S₁.moduleCatToCycles) =
          Submodule.Quotient.mk c₂
        rw [Submodule.Quotient.eq]
        refine ⟨u, Subtype.ext hu⟩
      · -- Surjectivity of ψ for n ≤ N
        intro q
        obtain ⟨⟨ybar, hybar⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
        have hdy : F.d n ((ComplexShape.up ℕ).next n) y ∈ I ((ComplexShape.up ℕ).next n) := by
          have hy' : (Submodule.Quotient.mk (F.d n ((ComplexShape.up ℕ).next n) y) :
              F.X ((ComplexShape.up ℕ).next n) ⧸ I ((ComplexShape.up ℕ).next n)) = 0 := hybar
          rwa [Submodule.Quotient.mk_eq_zero] at hy'
        by_cases hnN : n = N
        · subst n
          have hy_top : y ∈ LinearMap.ker (F.d N (N + 1)).hom ⊔ C := by
            rw [hC.sup_eq_top]
            trivial
          obtain ⟨z, hz, c, hc, hzc⟩ := Submodule.mem_sup.1 hy_top
          have hz_ker : S₁.g z = 0 := by
            change F.d N ((ComplexShape.up ℕ).next N) z = 0
            rw [hnext]
            exact hz
          refine ⟨Submodule.Quotient.mk ⟨z, hz_ker⟩, ?_⟩
          rw [shortComplex_homologyMap_eval φ z hz_ker]
          congr 1
          apply Subtype.ext
          change (Submodule.Quotient.mk z : F.X N ⧸ I N) = Submodule.Quotient.mk y
          rw [Submodule.Quotient.eq, ← hzc, sub_add_cancel_left]
          exact (I N).neg_mem (by rw [hIN]; exact hc)
        · by_cases hnN1 : n + 1 = N
          · have hnext_N : (ComplexShape.up ℕ).next n = N := by rw [hnext, hnN1]
            rw [hnext_N, hIN] at hdy
            have hdy_ker : F.d n N y ∈ LinearMap.ker (F.d N (N + 1)).hom := by
              change F.d N (N + 1) (F.d n N y) = 0
              exact d_comp_d_apply F n N (N + 1) y
            have hdy_zero : F.d n N y = 0 := by
              have := Submodule.mem_inf.2 ⟨hdy_ker, hdy⟩
              rw [hC.inf_eq_bot, Submodule.mem_bot] at this
              exact this
            have hy_ker : S₁.g y = 0 := by
              change F.d n ((ComplexShape.up ℕ).next n) y = 0
              rw [hnext_N]
              exact hdy_zero
            refine ⟨Submodule.Quotient.mk ⟨y, hy_ker⟩, ?_⟩
            rw [shortComplex_homologyMap_eval φ y hy_ker]
            rfl
          · have hlt_next : (ComplexShape.up ℕ).next n < N := by omega
            have hbot_next : I ((ComplexShape.up ℕ).next n) = ⊥ :=
              truncIdeal_of_lt A N C hlt_next
            rw [hbot_next, Submodule.mem_bot] at hdy
            refine ⟨Submodule.Quotient.mk ⟨y, hdy⟩, ?_⟩
            rw [shortComplex_homologyMap_eval φ y hdy]
            rfl
    have : IsIso ψ := isIso_of_bijective_moduleCat ψ hψ_bij
    infer_instance

private lemma finite_directSum_of_bounded (B : CochainComplex (ModuleCat.{u} k) ℕ) (N : ℕ)
    (hfin : ∀ n : ℕ, Module.Finite k (B.X n))
    (hbdd : ∀ n : ℕ, N < n → Subsingleton (B.X n)) :
    Module.Finite k (DirectSum ℕ (fun n => (B.X n : Type u))) := by
  let Ψ : (∀ i : Fin (N + 1), (B.X i.1 : Type u)) →ₗ[k]
      DirectSum ℕ (fun n => (B.X n : Type u)) :=
    { toFun := fun v => ∑ i : Fin (N + 1), DirectSum.lof k ℕ (fun n => (B.X n : Type u)) i.1 (v i)
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  have hsurj : Function.Surjective Ψ := by
    intro x
    refine ⟨fun i => x i.1, ?_⟩
    ext n
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.sum_apply, DirectSum.lof_eq_of]
    by_cases hn : n < N + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro b _ hb
        have hne : b.1 ≠ n := fun h => hb (Fin.ext h)
        exact DirectSum.of_eq_of_ne _ _ _ hne.symm
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · have hgt : N < n := by omega
      have : Subsingleton (B.X n) := hbdd n hgt
      exact Subsingleton.elim _ _
  have : ∀ i : Fin (N + 1), Module.Finite k (B.X i.1) := fun i => hfin i.1
  exact Module.Finite.of_surjective Ψ hsurj

end Truncation

end OMA.P_mo_361245

open CategoryTheory OMA.S_mo_361245 in
theorem OMA.solution : type_of% @OMA.S_mo_361245.main := by
  intro k _ N A hconn hfin hbdd
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (A.toComplex.d N (N + 1)).hom)
  set I := OMA.P_mo_361245.truncIdeal A N C
  set hI := OMA.P_mo_361245.truncIdeal_d_stable A N C
  set hL := OMA.P_mo_361245.truncIdeal_mul_left A hconn N C
  set hR := OMA.P_mo_361245.truncIdeal_mul_right A hconn N C
  let B : CDGA k := OMA.P_mo_361245.quotientCDGA A I hI hL hR
  let φ : CDGAHom A B := OMA.P_mo_361245.quotientCDGAHom A I hI hL hR
  have hBbdd : ∀ n : ℕ, N < n → Subsingleton (B.toComplex.X n) := by
    intro n hn
    change Subsingleton (A.toComplex.X n ⧸ I n)
    have htop : I n = ⊤ := OMA.P_mo_361245.truncIdeal_of_gt A N C hn
    rw [htop]
    exact ⟨fun q₁ q₂ => by
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      exact (Submodule.Quotient.eq _).2 trivial⟩
  have hBfin : ∀ n : ℕ, Module.Finite k (B.toComplex.X n) := by
    intro n
    have : Module.Finite k (A.toComplex.X n) := hfin n
    exact Module.Finite.of_surjective (I n).mkQ (Submodule.Quotient.mk_surjective (I n))
  refine ⟨B, φ, hBbdd,
    OMA.P_mo_361245.finite_directSum_of_bounded B.toComplex N hBfin hBbdd,
    fun n => Submodule.Quotient.mk_surjective (I n),
    OMA.P_mo_361245.quasiIso_truncation A N C hC hbdd⟩
