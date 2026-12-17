import OMAStatements.S_mo_415633
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Proof of MathOverflow 415633: Complexes of Coherent Sheaves as Countable Homotopy Colimits of Perfect Complexes

We prove `OMA.S_mo_415633.main` in three parts:
1. `milnor_hocolim`: In any pretriangulated category with countable coproducts, we construct the
   Bökstedt–Neeman Milnor triangle via `distinguished_cocone_triangle` and prove the compact
   Hom-colimit characterization using the injectivity of `id - shift` on `DirectSum` and the
   exactness of `coyoneda` on distinguished triangles.
2. `bounded_above_milnor_triangle` and `noetherian_fg_module_milnor_triangle`:
   - For any bounded-above complex `F` of finitely generated free `R`-modules, its stupid
     truncations `P n = σ_{≥ -n} F` are strictly bounded (perfect) complexes whose Milnor
     sequence `0 → ∐ P → ∐ P → F → 0` is degreewise short exact (proved via `coprodIsoDirectSum`
     and telescoping partial sums), yielding a distinguished triangle in `DerivedCategory (ModuleCat R)`.
   - Over a left Noetherian ring `R`, every finitely generated `R`-module `M` admits a recursive
     finitely generated free resolution `F ⟶ single 0 M` that is a quasi-isomorphism, so
     transporting the Milnor triangle of `F` along `Q.map q` gives the desired triangle for `M`.
3. `orthogonality_obstruction`: Using `yoneda_exact₃` and `PreservesCoproduct.iso`, any object
   right-orthogonal to all `Q j` and `P i [1]` admits only the zero morphism from `C`.
-/

namespace OMA.P_mo_415633

open CategoryTheory Limits Pretriangulated DirectSum

universe u

/-! ### Part 1: Bökstedt–Neeman Milnor Homotopy Colimits -/

/-- The shift-difference endomorphism `of n x ↦ of n x - of (n + 1) (x ≫ f n)` on
`⨁ n, (K ⟶ Q n)`. -/
private noncomputable def directSumIdSubShift
    {𝒯 : Type (u + 1)} [Category.{u} 𝒯] [Preadditive 𝒯]
    (K : 𝒯) (Q : ℕ → 𝒯) (f : ∀ n : ℕ, Q n ⟶ Q (n + 1)) :
    (⨁ n : ℕ, (K ⟶ Q n)) →+ (⨁ n : ℕ, (K ⟶ Q n)) :=
  DirectSum.toAddMonoid fun n =>
    AddMonoidHom.mk'
      (fun α : K ⟶ Q n => DirectSum.of (fun m => K ⟶ Q m) n α -
        DirectSum.of (fun m => K ⟶ Q m) (n + 1) (α ≫ f n))
      (fun α β => by
        simp only [Preadditive.add_comp, map_add]
        abel)

private lemma directSumIdSubShift_apply_zero
    {𝒯 : Type (u + 1)} [Category.{u} 𝒯] [Preadditive 𝒯]
    (K : 𝒯) (Q : ℕ → 𝒯) (f : ∀ n : ℕ, Q n ⟶ Q (n + 1))
    (α : ⨁ n : ℕ, (K ⟶ Q n)) :
    directSumIdSubShift K Q f α 0 = α 0 := by
  refine DirectSum.induction_on α (by simp) (fun n x => ?_) (fun _ _ hx hy => ?_)
  · simp only [directSumIdSubShift, DirectSum.toAddMonoid_of, AddMonoidHom.mk'_apply,
      DirectSum.sub_apply]
    have hne : (0 : ℕ) ≠ n + 1 := (Nat.succ_ne_zero n).symm
    rw [DirectSum.of_eq_of_ne _ _ _ hne, sub_zero]
  · simp [map_add, hx, hy]

private lemma directSumIdSubShift_apply_succ
    {𝒯 : Type (u + 1)} [Category.{u} 𝒯] [Preadditive 𝒯]
    (K : 𝒯) (Q : ℕ → 𝒯) (f : ∀ n : ℕ, Q n ⟶ Q (n + 1))
    (α : ⨁ n : ℕ, (K ⟶ Q n)) (k : ℕ) :
    directSumIdSubShift K Q f α (k + 1) = α (k + 1) - α k ≫ f k := by
  refine DirectSum.induction_on α (by simp) (fun n x => ?_) (fun _ _ hx hy => ?_)
  · simp only [directSumIdSubShift, DirectSum.toAddMonoid_of, AddMonoidHom.mk'_apply,
      DirectSum.sub_apply]
    by_cases h : n = k
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · have hne : k + 1 ≠ n + 1 := fun h1 => h (Nat.succ.inj h1).symm
      rw [DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        Limits.zero_comp]
  · simp only [map_add, DirectSum.add_apply, Preadditive.add_comp, hx, hy]
    abel

private lemma directSumIdSubShift_injective
    {𝒯 : Type (u + 1)} [Category.{u} 𝒯] [Preadditive 𝒯]
    (K : 𝒯) (Q : ℕ → 𝒯) (f : ∀ n : ℕ, Q n ⟶ Q (n + 1)) :
    Function.Injective (directSumIdSubShift K Q f) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  ext n
  induction n with
  | zero =>
    have h0 := congrArg (fun x => x 0) hα
    simpa [directSumIdSubShift_apply_zero] using h0
  | succ k ih =>
    have hk := congrArg (fun x => x (k + 1)) hα
    rw [directSumIdSubShift_apply_succ, ih, DirectSum.zero_apply, Limits.zero_comp, sub_zero] at hk
    simpa using hk

private lemma directSum_eventually_zero
    {β : ℕ → Type u} [∀ n, AddCommMonoid (β n)] (α : ⨁ n : ℕ, β n) :
    ∃ B : ℕ, ∀ m : ℕ, B ≤ m → α m = 0 := by
  refine DirectSum.induction_on α ⟨0, fun _ _ => rfl⟩ (fun n _ => ?_) (fun _ _ hx hy => ?_)
  · refine ⟨n + 1, fun m hm => ?_⟩
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  · obtain ⟨B₁, hB₁⟩ := hx
    obtain ⟨B₂, hB₂⟩ := hy
    refine ⟨max B₁ B₂, fun m hm => ?_⟩
    rw [DirectSum.add_apply, hB₁ m (le_trans (le_max_left _ _) hm),
      hB₂ m (le_trans (le_max_right _ _) hm), add_zero]

private lemma directSum_range_sum_apply
    {R : Type u} [Ring R] {Pi : ℕ → Type u} [∀ n, AddCommGroup (Pi n)] [∀ n, Module R (Pi n)]
    (v : ∀ n : ℕ, Pi n) (M m : ℕ) :
    (∑ k ∈ Finset.range M, DirectSum.lof R ℕ Pi k (v k)) m = if m < M then v m else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, DirectSum.add_apply, ih]
    change (if m < M then v m else 0) + (DirectSum.of Pi M (v M)) m = _
    by_cases hm : m = M
    · subst hm
      rw [if_neg (Nat.lt_irrefl m), zero_add, DirectSum.of_eq_same, if_pos (Nat.lt_succ_self m)]
    · rw [DirectSum.of_eq_of_ne _ _ _ hm, add_zero]
      by_cases hlt : m < M
      · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
      · have hnot : ¬ (m < M + 1) := by omega
        rw [if_neg hlt, if_neg hnot]

private lemma milnor_hocolim
    {𝒯 : Type (u + 1)} [Category.{u} 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
    [Preadditive 𝒯] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]
    [HasCoproductsOfShape ℕ 𝒯]
    (P : ℕ → 𝒯) (f : ∀ n : ℕ, P n ⟶ P (n + 1)) :
    let shiftMap : ∐ P ⟶ ∐ P := Sigma.desc fun n => f n ≫ Sigma.ι P (n + 1)
    (∃ (C : 𝒯) (g : ∐ P ⟶ C) (h : C ⟶ (∐ P)⟦(1 : ℤ)⟧),
      Triangle.mk (𝟙 (∐ P) - shiftMap) g h ∈ distTriang 𝒯) ∧
    (∀ (C : 𝒯) (g : ∐ P ⟶ C) (h : C ⟶ (∐ P)⟦(1 : ℤ)⟧),
      Triangle.mk (𝟙 (∐ P) - shiftMap) g h ∈ distTriang 𝒯 →
      ∀ (K : 𝒯),
        (∀ (Q : ℕ → 𝒯), Function.Bijective
          (DirectSum.toAddMonoid (β := fun n : ℕ => K ⟶ Q n) fun n =>
            AddMonoidHom.mk' (fun α : K ⟶ Q n => α ≫ Sigma.ι Q n)
              (fun _ _ => Preadditive.add_comp _ _ _ _ _ _))) →
        (∀ φ : K ⟶ C, ∃ (N : ℕ) (ψ : K ⟶ P N), ψ ≫ Sigma.ι P N ≫ g = φ) ∧
        (∀ (n : ℕ) (ψ : K ⟶ P n),
          ψ ≫ Sigma.ι P n ≫ g = 0 ↔
          ∃ (k : ℕ), ψ ≫ (Nat.rec (motive := fun k => P n ⟶ P (n + k))
            (𝟙 (P n)) (fun m prev => prev ≫ f (n + m)) k) = 0)) := by
  intro shiftMap
  refine ⟨?_, ?_⟩
  · obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle (𝟙 (∐ P) - shiftMap)
    exact ⟨C, g, h, hT⟩
  · intro C g h hT K hK
    let Φ (Q : ℕ → 𝒯) : (⨁ n : ℕ, (K ⟶ Q n)) →+ (K ⟶ ∐ Q) :=
      DirectSum.toAddMonoid (β := fun n : ℕ => K ⟶ Q n) fun n =>
        AddMonoidHom.mk' (fun α : K ⟶ Q n => α ≫ Sigma.ι Q n)
          (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)
    let trans (n : ℕ) : ∀ k : ℕ, P n ⟶ P (n + k) :=
      Nat.rec (motive := fun k => P n ⟶ P (n + k)) (𝟙 (P n)) (fun m prev => prev ≫ f (n + m))
    have hcomp_zero : (𝟙 (∐ P) - shiftMap) ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hiota_g : ∀ n : ℕ, Sigma.ι P n ≫ g = f n ≫ Sigma.ι P (n + 1) ≫ g := by
      intro n
      have h1 := congrArg (fun t => Sigma.ι P n ≫ t) hcomp_zero
      simp only [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
        Category.assoc, colimit.ι_desc_assoc, Cofan.mk_pt, Cofan.mk_ι_app,
        Limits.comp_zero, shiftMap] at h1
      exact sub_eq_zero.mp h1
    have hiota_trans : ∀ (n k : ℕ), Sigma.ι P n ≫ g = trans n k ≫ Sigma.ι P (n + k) ≫ g := by
      intro n k
      induction k with
      | zero => simp [trans]
      | succ m ih =>
        calc Sigma.ι P n ≫ g = trans n m ≫ Sigma.ι P (n + m) ≫ g := ih
          _ = trans n m ≫ f (n + m) ≫ Sigma.ι P (n + m + 1) ≫ g := by rw [hiota_g (n + m)]
          _ = trans n (m + 1) ≫ Sigma.ι P (n + (m + 1)) ≫ g := by
            simp only [trans, Category.assoc]
            rfl
    have hΦ_shift : ∀ α : ⨁ n : ℕ, (K ⟶ P n),
        Φ P (directSumIdSubShift K P f α) = Φ P α ≫ (𝟙 (∐ P) - shiftMap) := by
      intro α
      refine DirectSum.induction_on α (by simp) (fun n x => ?_) (fun _ _ hx hy => ?_)
      · simp only [directSumIdSubShift, Φ, DirectSum.toAddMonoid_of, AddMonoidHom.mk'_apply,
          map_sub, Preadditive.comp_sub, Category.comp_id, Category.assoc,
          colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, shiftMap]
      · simp only [map_add, Preadditive.add_comp, hx, hy]
    refine ⟨?_, ?_⟩
    · intro φ
      let Q1 : ℕ → 𝒯 := fun n => (P n)⟦(1 : ℤ)⟧
      let f1 : ∀ n : ℕ, Q1 n ⟶ Q1 (n + 1) := fun n => (f n)⟦(1 : ℤ)⟧'
      let e : (∐ P)⟦(1 : ℤ)⟧ ≅ ∐ Q1 :=
        PreservesCoproduct.iso (shiftFunctor 𝒯 (1 : ℤ)) P
      have he_ι : ∀ n : ℕ, Sigma.ι Q1 n ≫ e.inv = (Sigma.ι P n)⟦(1 : ℤ)⟧' := by
        intro n
        simp [e, Q1, PreservesCoproduct.inv_hom, sigmaComparison]
      have he_ι_hom : ∀ n : ℕ, (Sigma.ι P n)⟦(1 : ℤ)⟧' ≫ e.hom = Sigma.ι Q1 n := by
        intro n
        rw [← he_ι n, Category.assoc, e.inv_hom_id, Category.comp_id]
      let shiftMap1 : ∐ Q1 ⟶ ∐ Q1 := Sigma.desc fun n => f1 n ≫ Sigma.ι Q1 (n + 1)
      have he_shift : (𝟙 (∐ P) - shiftMap)⟦(1 : ℤ)⟧' ≫ e.hom = e.hom ≫ (𝟙 (∐ Q1) - shiftMap1) := by
        rw [← cancel_epi e.inv, ← Category.assoc, e.inv_hom_id_assoc]
        apply Sigma.hom_ext
        intro n
        rw [← Category.assoc, ← Category.assoc, he_ι n,
          CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id,
          Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp,
          Preadditive.comp_sub, Category.comp_id, he_ι_hom n]
        congr 1
        rw [← CategoryTheory.Functor.map_comp]
        simp only [shiftMap, shiftMap1, f1, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app,
          CategoryTheory.Functor.map_comp, Category.assoc, he_ι_hom]
      have hΦ1_shift : ∀ β : ⨁ n : ℕ, (K ⟶ Q1 n),
          Φ Q1 (directSumIdSubShift K Q1 f1 β) = Φ Q1 β ≫ (𝟙 (∐ Q1) - shiftMap1) := by
        intro β
        refine DirectSum.induction_on β (by simp) (fun n x => ?_) (fun _ _ hx hy => ?_)
        · simp only [directSumIdSubShift, Φ, DirectSum.toAddMonoid_of, AddMonoidHom.mk'_apply,
            map_sub, Preadditive.comp_sub, Category.comp_id, Category.assoc,
            colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, shiftMap1]
        · simp only [map_add, Preadditive.add_comp, hx, hy]
      have hφh_zero : φ ≫ h = 0 := by
        obtain ⟨β, hβ⟩ := (hK Q1).2 (φ ≫ h ≫ e.hom)
        have hzero1 : (φ ≫ h) ≫ (𝟙 (∐ P) - shiftMap)⟦(1 : ℤ)⟧' = 0 := by
          have hz : h ≫ (𝟙 (∐ P) - shiftMap)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
          rw [Category.assoc, hz, Limits.comp_zero]
        have hzero2 : Φ Q1 (directSumIdSubShift K Q1 f1 β) = 0 := by
          rw [hΦ1_shift, hβ, Category.assoc, Category.assoc, ← he_shift,
            ← Category.assoc, ← Category.assoc, hzero1, Limits.zero_comp]
        have hβ0 : β = 0 := by
          apply directSumIdSubShift_injective K Q1 f1
          apply (hK Q1).1
          rw [hzero2, map_zero, map_zero]
        have h3 : φ ≫ h ≫ e.hom = 0 := by
          rw [← hβ, hβ0, map_zero]
        calc φ ≫ h = (φ ≫ h ≫ e.hom) ≫ e.inv := by simp [Category.assoc]
          _ = 0 := by rw [h3, Limits.zero_comp]
      obtain ⟨τ, hτ⟩ := Triangle.coyoneda_exact₃ _ hT φ hφh_zero
      let τ0 : K ⟶ ∐ P := τ
      have hτ' : τ0 ≫ g = φ := hτ.symm
      obtain ⟨α, hα⟩ := (hK P).2 τ0
      have hpush : ∀ (a d b : ℕ) (h : a + d = b) (ψ : K ⟶ P a),
          (ψ ≫ trans a d ≫ eqToHom (congrArg P h)) ≫
            Sigma.ι P b ≫ g = ψ ≫ Sigma.ι P a ≫ g := by
        intro a d b h ψ
        subst h
        rw [eqToHom_refl, Category.comp_id, hiota_trans a d, Category.assoc]
      have hstage : ∀ γ : ⨁ n : ℕ, (K ⟶ P n),
          ∃ (N : ℕ) (ψ : K ⟶ P N), ψ ≫ Sigma.ι P N ≫ g = Φ P γ ≫ g := by
        intro γ
        refine DirectSum.induction_on γ ?_ ?_ ?_
        · exact ⟨0, 0, by simp⟩
        · intro n x
          exact ⟨n, x, by simp [Φ, Category.assoc]⟩
        · intro _ _ hx hy
          obtain ⟨N₁, ψ₁, h₁⟩ := hx
          obtain ⟨N₂, ψ₂, h₂⟩ := hy
          let N := max N₁ N₂
          refine ⟨N, ψ₁ ≫ trans N₁ (N - N₁) ≫ eqToHom (congrArg P (Nat.add_sub_of_le (le_max_left _ _))) +
            ψ₂ ≫ trans N₂ (N - N₂) ≫ eqToHom (congrArg P (Nat.add_sub_of_le (le_max_right _ _))), ?_⟩
          rw [Preadditive.add_comp, map_add, Preadditive.add_comp,
            hpush N₁ (N - N₁) N (Nat.add_sub_of_le (le_max_left _ _)) ψ₁,
            hpush N₂ (N - N₂) N (Nat.add_sub_of_le (le_max_right _ _)) ψ₂, h₁, h₂]
      obtain ⟨N, ψ, hψ⟩ := hstage α
      exact ⟨N, ψ, by rw [hψ, hα, hτ']⟩
    · intro n ψ
      constructor
      · intro hzero
        have hzero' : (ψ ≫ Sigma.ι P n) ≫ g = 0 := by simpa [Category.assoc] using hzero
        obtain ⟨τ, hτ⟩ := Triangle.coyoneda_exact₂ _ hT (ψ ≫ Sigma.ι P n) hzero'
        let τ0 : K ⟶ ∐ P := τ
        have hτ' : τ0 ≫ (𝟙 (∐ P) - shiftMap) = ψ ≫ Sigma.ι P n := hτ.symm
        obtain ⟨α, hα⟩ := (hK P).2 τ0
        have heq : directSumIdSubShift K P f α = DirectSum.of (fun m => K ⟶ P m) n ψ := by
          apply (hK P).1
          rw [hΦ_shift, hα, hτ']
          simp
        have hlt : ∀ m : ℕ, m < n → α m = 0 := by
          intro m
          induction m with
          | zero =>
            intro h0
            have hz := congrArg (fun x => x 0) heq
            rw [directSumIdSubShift_apply_zero,
              DirectSum.of_eq_of_ne _ _ _ (Nat.ne_of_lt h0)] at hz
            exact hz
          | succ k ih =>
            intro hk
            have hs := congrArg (fun x => x (k + 1)) heq
            rw [directSumIdSubShift_apply_succ, ih (Nat.lt_of_succ_lt hk),
              Limits.zero_comp, sub_zero,
              DirectSum.of_eq_of_ne _ _ _ (Nat.ne_of_lt hk)] at hs
            exact hs
        have hge : ∀ k : ℕ, α (n + k) = ψ ≫ trans n k := by
          intro k
          induction k with
          | zero =>
            cases n with
            | zero =>
              have hz := congrArg (fun x => x 0) heq
              rw [directSumIdSubShift_apply_zero, DirectSum.of_eq_same] at hz
              simpa [trans] using hz
            | succ m =>
              have hs := congrArg (fun x => x (m + 1)) heq
              rw [directSumIdSubShift_apply_succ, hlt m (Nat.lt_succ_self m),
                Limits.zero_comp, sub_zero, DirectSum.of_eq_same] at hs
              simpa [trans] using hs
          | succ k ih =>
            have hs := congrArg (fun x => x (n + k + 1)) heq
            rw [directSumIdSubShift_apply_succ, ih,
              DirectSum.of_eq_of_ne _ _ _ (by omega)] at hs
            exact (sub_eq_zero.mp hs).trans (Category.assoc _ _ _)
        obtain ⟨B, hB⟩ := directSum_eventually_zero α
        refine ⟨B, ?_⟩
        rw [← hge B]
        exact hB (n + B) (Nat.le_add_left B n)
      · rintro ⟨k, hk⟩
        rw [hiota_trans n k, ← Category.assoc, hk, Limits.zero_comp]

/-! ### Part 2: Stupid Truncations & Noetherian Free Resolutions in `D(R)` -/

/-- Helper object function for `stupidTruncGE`. -/
private noncomputable def stupidTruncGEObj {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) (i : ℤ) : ModuleCat.{u} R :=
  if -(n : ℤ) ≤ i then F.X i else ModuleCat.of R PUnit

private lemma stupidTruncGEObj_eq_of_le {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) {i : ℤ} (hi : -(n : ℤ) ≤ i) :
    stupidTruncGEObj F n i = F.X i :=
  if_pos hi

/-- The stupid truncation `σ_{≥ -n} F` of a cochain complex of `R`-modules. -/
private noncomputable def stupidTruncGE {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X := stupidTruncGEObj F n
  d i j :=
    if h : -(n : ℤ) ≤ i ∧ -(n : ℤ) ≤ j then
      eqToHom (stupidTruncGEObj_eq_of_le F n h.1) ≫ F.d i j ≫
        eqToHom (stupidTruncGEObj_eq_of_le F n h.2).symm
    else 0
  shape i j hij := by
    by_cases h : -(n : ℤ) ≤ i ∧ -(n : ℤ) ≤ j
    · rw [dif_pos h, F.shape i j hij, Limits.zero_comp, Limits.comp_zero]
    · rw [dif_neg h]
  d_comp_d' i j k _ _ := by
    by_cases h1 : -(n : ℤ) ≤ i ∧ -(n : ℤ) ≤ j
    · by_cases h2 : -(n : ℤ) ≤ j ∧ -(n : ℤ) ≤ k
      · rw [dif_pos h1, dif_pos h2]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (F.d i j), F.d_comp_d i j k, Limits.zero_comp, Limits.comp_zero]
      · rw [dif_neg h2, Limits.comp_zero]
    · rw [dif_neg h1, Limits.zero_comp]

private lemma stupidTruncGE_X_eq_of_le {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) {i : ℤ} (hi : -(n : ℤ) ≤ i) :
    (stupidTruncGE F n).X i = F.X i :=
  if_pos hi

private lemma stupidTruncGE_d_eq_of_le {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) {i j : ℤ}
    (hi : -(n : ℤ) ≤ i) (hj : -(n : ℤ) ≤ j) :
    (stupidTruncGE F n).d i j =
      eqToHom (stupidTruncGE_X_eq_of_le F n hi) ≫ F.d i j ≫
        eqToHom (stupidTruncGE_X_eq_of_le F n hj).symm := by
  dsimp only [stupidTruncGE]
  rw [dif_pos ⟨hi, hj⟩]

/-- Inclusion `σ_{≥ -n} F ⟶ σ_{≥ -(n+1)} F`. -/
private noncomputable def stupidTruncGEIncl {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    stupidTruncGE F n ⟶ stupidTruncGE F (n + 1) where
  f i :=
    if h : -(n : ℤ) ≤ i then
      eqToHom ((stupidTruncGE_X_eq_of_le F n h).trans
        (stupidTruncGE_X_eq_of_le F (n + 1) (by omega)).symm)
    else 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hi : -(n : ℤ) ≤ i
    · have hj : -(n : ℤ) ≤ j := by omega
      have hi' : -((n + 1 : ℕ) : ℤ) ≤ i := by omega
      have hj' : -((n + 1 : ℕ) : ℤ) ≤ j := by omega
      rw [dif_pos hi, dif_pos hj, stupidTruncGE_d_eq_of_le F n hi hj,
        stupidTruncGE_d_eq_of_le F (n + 1) hi' hj']
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    · have hzero : IsZero ((stupidTruncGE F n).X i) := by
        dsimp only [stupidTruncGE, stupidTruncGEObj]
        rw [if_neg hi]
        exact ModuleCat.isZero_of_subsingleton _
      exact hzero.eq_of_src _ _

/-- Inclusion `σ_{≥ -n} F ⟶ F`. -/
private noncomputable def stupidTruncGETo {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    stupidTruncGE F n ⟶ F where
  f i :=
    if h : -(n : ℤ) ≤ i then
      eqToHom (stupidTruncGE_X_eq_of_le F n h)
    else 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hi : -(n : ℤ) ≤ i
    · have hj : -(n : ℤ) ≤ j := by omega
      rw [dif_pos hi, dif_pos hj, stupidTruncGE_d_eq_of_le F n hi hj]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · have hzero : IsZero ((stupidTruncGE F n).X i) := by
        dsimp only [stupidTruncGE, stupidTruncGEObj]
        rw [if_neg hi]
        exact ModuleCat.isZero_of_subsingleton _
      exact hzero.eq_of_src _ _

private lemma stupidTruncGE_incl_comp_to {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    stupidTruncGEIncl F n ≫ stupidTruncGETo F (n + 1) = stupidTruncGETo F n := by
  apply HomologicalComplex.hom_ext
  intro i
  dsimp only [HomologicalComplex.comp_f, stupidTruncGEIncl, stupidTruncGETo]
  by_cases hi : -(n : ℤ) ≤ i
  · have hi' : -((n + 1 : ℕ) : ℤ) ≤ i := by omega
    rw [dif_pos hi, dif_pos hi', dif_pos hi, eqToHom_trans]
  · rw [dif_neg hi, dif_neg hi, Limits.zero_comp]

private lemma stupidTruncGE_isStrictlyGE {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    (stupidTruncGE F n).IsStrictlyGE (-(n : ℤ)) :=
  (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi => by
    have hnot : ¬ (-(n : ℤ) ≤ i) := by omega
    dsimp only [stupidTruncGE, stupidTruncGEObj]
    rw [if_neg hnot]
    exact ModuleCat.isZero_of_subsingleton _

private lemma stupidTruncGE_isStrictlyLE {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (N : ℤ) [F.IsStrictlyLE N] (n : ℕ) :
    (stupidTruncGE F n).IsStrictlyLE N :=
  (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi => by
    dsimp only [stupidTruncGE, stupidTruncGEObj]
    by_cases h : -(n : ℤ) ≤ i
    · rw [if_pos h]
      exact F.isZero_of_isStrictlyLE N i hi
    · rw [if_neg h]
      exact ModuleCat.isZero_of_subsingleton _

private lemma stupidTruncGE_free_finite {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ)
    (hF : ∀ i : ℤ, Module.Free R (F.X i) ∧ Module.Finite R (F.X i)) (n : ℕ) (i : ℤ) :
    Module.Free R ((stupidTruncGE F n).X i) ∧ Module.Finite R ((stupidTruncGE F n).X i) := by
  have haux : ∀ X : ModuleCat.{u} R, X = (stupidTruncGE F n).X i →
      Module.Free R X ∧ Module.Finite R X := by
    intro X hX
    by_cases h : -(n : ℤ) ≤ i
    · have hX' : X = F.X i := hX.trans (stupidTruncGE_X_eq_of_le F n h)
      subst hX'
      exact hF i
    · have hX' : X = ModuleCat.of R PUnit := hX.trans (if_neg h)
      subst hX'
      exact ⟨Module.Free.of_subsingleton R PUnit, inferInstance⟩
  exact haux _ rfl

/-- Helper: when `-(m : ℤ) ≤ i`, `stupidTruncGETo F m` in degree `i` is injective. -/
private lemma stupidTruncGETo_injective {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℕ) (i : ℤ) (hm : -(m : ℤ) ≤ i) :
    Function.Injective ((stupidTruncGETo F m).f i) := by
  intro a b hab
  dsimp [stupidTruncGETo] at hab
  rw [dif_pos hm] at hab
  have hc : (eqToHom (stupidTruncGE_X_eq_of_le F m hm) :
      (stupidTruncGE F m).X i ⟶ F.X i) ≫
      eqToHom (stupidTruncGE_X_eq_of_le F m hm).symm = 𝟙 _ := by simp
  have ha := congrArg (fun t => t a) hc
  have hb := congrArg (fun t => t b) hc
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at ha hb
  rw [← ha, ← hb]
  exact congrArg _ hab

/-- Degreewise short exactness of the Milnor sequence for `stupidTruncGE F` at degree `i`. -/
private lemma stupidTruncGE_milnor_shortExact_at
    {R : Type u} [Ring R]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    let Pi : ℕ → ModuleCat.{u} R := fun n => (stupidTruncGE F n).X i
    let f_ds : ModuleCat.of R (⨁ n : ℕ, Pi n) ⟶ ModuleCat.of R (⨁ n : ℕ, Pi n) :=
      ModuleCat.ofHom (DirectSum.toModule R ℕ (⨁ n : ℕ, Pi n) fun n =>
        DirectSum.lof R ℕ (fun m => Pi m) n -
          (DirectSum.lof R ℕ (fun m => Pi m) (n + 1)).comp ((stupidTruncGEIncl F n).f i).hom)
    let g_ds : ModuleCat.of R (⨁ n : ℕ, Pi n) ⟶ F.X i :=
      ModuleCat.ofHom (DirectSum.toModule R ℕ (F.X i) fun n => ((stupidTruncGETo F n).f i).hom)
    (f_ds ≫ g_ds = 0) ∧ Function.Injective f_ds ∧ Function.Surjective g_ds ∧
      Function.Exact f_ds g_ds := by
  intro Pi f_ds g_ds
  have hzero_ds : f_ds ≫ g_ds = 0 := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro n
    ext x
    have hc := congrArg (fun t => (t.f i) x) (stupidTruncGE_incl_comp_to F n)
    simp only [f_ds, g_ds, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      DirectSum.toModule_lof, LinearMap.sub_apply, map_sub, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    exact sub_eq_zero.mpr hc.symm
  have hf_lof : ∀ (n : ℕ) (x : Pi n),
      f_ds (DirectSum.of (fun m => Pi m) n x) =
        DirectSum.of (fun m => Pi m) n x -
          DirectSum.of (fun m => Pi m) (n + 1) (((stupidTruncGEIncl F n).f i) x) := by
    intro n x
    change DirectSum.toModule R ℕ (⨁ m : ℕ, Pi m) _ (DirectSum.lof R ℕ (fun m => Pi m) n x) = _
    rw [DirectSum.toModule_lof]
    rfl
  have hf_zero : ∀ α : ⨁ n : ℕ, Pi n, (f_ds α) 0 = α 0 := by
    intro α
    refine DirectSum.induction_on α (by simp) (fun n x => ?_) (fun _ _ hx hy => ?_)
    · rw [hf_lof, DirectSum.sub_apply,
        DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero n).symm, sub_zero]
    · simp [map_add, hx, hy]
  have hf_succ : ∀ (α : ⨁ n : ℕ, Pi n) (k : ℕ),
      (f_ds α) (k + 1) = α (k + 1) - ((stupidTruncGEIncl F k).f i) (α k) := by
    intro α k
    refine DirectSum.induction_on α (by simp) (fun n x => ?_) (fun _ _ hx hy => ?_)
    · rw [hf_lof, DirectSum.sub_apply]
      by_cases h : n = k
      · subst h
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · have hne : k + 1 ≠ n + 1 := fun h1 => h (Nat.succ.inj h1).symm
        rw [DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
    · simp only [map_add, DirectSum.add_apply, hx, hy]
      abel
  have hinj : Function.Injective f_ds := by
    change Function.Injective f_ds.hom
    rw [injective_iff_map_eq_zero]
    intro α hα
    ext n
    induction n with
    | zero =>
      have h0 := congrArg (fun x : ⨁ m, Pi m => x 0) hα
      simpa [hf_zero] using h0
    | succ k ih =>
      have hk := congrArg (fun x : ⨁ m, Pi m => x (k + 1)) hα
      rw [hf_succ, ih, DirectSum.zero_apply, map_zero, sub_zero] at hk
      simpa using hk
  let n₀ : ℕ := (-i).toNat
  have hn₀ : -(n₀ : ℤ) ≤ i := by dsimp [n₀]; omega
  have hsurj : Function.Surjective g_ds := by
    intro y
    let eTo : F.X i ⟶ Pi n₀ := eqToHom (stupidTruncGE_X_eq_of_le F n₀ hn₀).symm
    let x : Pi n₀ := eTo y
    refine ⟨DirectSum.lof R ℕ (fun m => Pi m) n₀ x, ?_⟩
    have h1 : g_ds (DirectSum.lof R ℕ (fun m => Pi m) n₀ x) =
        ((stupidTruncGETo F n₀).f i) x := by simp [g_ds]
    rw [h1]
    dsimp [x, stupidTruncGETo]
    rw [dif_pos hn₀]
    have hcomp : eTo ≫ (eqToHom (stupidTruncGE_X_eq_of_le F n₀ hn₀) :
        (stupidTruncGE F n₀).X i ⟶ F.X i) = 𝟙 (F.X i) := by
      change eqToHom (stupidTruncGE_X_eq_of_le F n₀ hn₀).symm ≫
        eqToHom (stupidTruncGE_X_eq_of_le F n₀ hn₀) = 𝟙 (F.X i)
      simp
    exact congrArg (fun t => t y) hcomp
  have hexac : Function.Exact f_ds g_ds := by
    intro α
    constructor
    · intro hα
      obtain ⟨B, hB⟩ := directSum_eventually_zero α
      let M : ℕ := max B n₀
      have hα_eq : α = ∑ k ∈ Finset.range (M + 1), DirectSum.lof R ℕ (fun m => Pi m) k (α k) := by
        ext m
        rw [directSum_range_sum_apply]
        by_cases hm : m < M + 1
        · rw [if_pos hm]
        · rw [if_neg hm]
          exact hB m (by have : B ≤ M := le_max_left B n₀; omega)
      have hg_sum : g_ds α = ∑ k ∈ Finset.range (M + 1), ((stupidTruncGETo F k).f i) (α k) := by
        conv_lhs => rw [hα_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [g_ds]
      have hpartial : ∀ m : ℕ, ∃ y : Pi m,
          ((stupidTruncGETo F m).f i) y =
            ∑ k ∈ Finset.range (m + 1), ((stupidTruncGETo F k).f i) (α k) := by
        intro m
        by_cases hm : -(m : ℤ) ≤ i
        · let s : F.X i := ∑ k ∈ Finset.range (m + 1), ((stupidTruncGETo F k).f i) (α k)
          let eM : F.X i ⟶ Pi m := eqToHom (stupidTruncGE_X_eq_of_le F m hm).symm
          refine ⟨eM s, ?_⟩
          dsimp [stupidTruncGETo]
          rw [dif_pos hm]
          have hcomp : eM ≫ (eqToHom (stupidTruncGE_X_eq_of_le F m hm) :
              (stupidTruncGE F m).X i ⟶ F.X i) = 𝟙 (F.X i) := by
            change eqToHom (stupidTruncGE_X_eq_of_le F m hm).symm ≫
              eqToHom (stupidTruncGE_X_eq_of_le F m hm) = 𝟙 (F.X i)
            simp
          exact congrArg (fun t => t s) hcomp
        · refine ⟨0, ?_⟩
          rw [map_zero, eq_comm]
          apply Finset.sum_eq_zero
          intro k hk
          have hk' : ¬ (-(k : ℤ) ≤ i) := by rw [Finset.mem_range] at hk; omega
          simp [stupidTruncGETo, hk']
      choose β hβ_sum using hpartial
      let β_ds : ⨁ n : ℕ, Pi n :=
        ∑ k ∈ Finset.range M, DirectSum.lof R ℕ (fun m => Pi m) k (β k)
      have hβ_ds_apply : ∀ m : ℕ, β_ds m = if m < M then β m else 0 :=
        directSum_range_sum_apply β M
      refine ⟨β_ds, ?_⟩
      ext m
      cases m with
      | zero =>
        rw [hf_zero, hβ_ds_apply]
        split_ifs with h0
        · by_cases hi0 : (0 : ℤ) ≤ i
          · apply stupidTruncGETo_injective F 0 i (by simpa using hi0)
            have h0s := hβ_sum 0
            rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one] at h0s
            exact h0s
          · have hsub : Subsingleton (Pi 0) := by
              dsimp only [Pi, stupidTruncGE, stupidTruncGEObj]
              rw [Nat.cast_zero, neg_zero, if_neg hi0]
              infer_instance
            exact Subsingleton.elim _ _
        · have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
          have hB0 : B = 0 := Nat.eq_zero_of_le_zero (hM0 ▸ le_max_left B n₀)
          exact (hB 0 (by omega)).symm
      | succ k =>
        rw [hf_succ, hβ_ds_apply, hβ_ds_apply]
        by_cases hkm : k + 1 < M
        · have hkM : k < M := Nat.lt_of_succ_lt hkm
          rw [if_pos hkm, if_pos hkM]
          by_cases hki : -((k + 1 : ℕ) : ℤ) ≤ i
          · apply stupidTruncGETo_injective F (k + 1) i hki
            rw [map_sub, hβ_sum (k + 1), Finset.sum_range_succ]
            have hinc := congrArg (fun t => (t.f i) (β k)) (stupidTruncGE_incl_comp_to F k)
            dsimp at hinc
            rw [hinc, hβ_sum k, add_sub_cancel_left]
          · have hsub : Subsingleton (Pi (k + 1)) := by
              dsimp only [Pi, stupidTruncGE, stupidTruncGEObj]
              rw [if_neg hki]
              infer_instance
            exact Subsingleton.elim _ _
        · rw [if_neg hkm]
          by_cases hkM : k < M
          · rw [if_pos hkM]
            have hkeq : k + 1 = M := by omega
            have hMge : -((k + 1 : ℕ) : ℤ) ≤ i := by
              have : n₀ ≤ M := le_max_right B n₀
              omega
            apply stupidTruncGETo_injective F (k + 1) i hMge
            rw [zero_sub, map_neg]
            have hinc := congrArg (fun t => (t.f i) (β k)) (stupidTruncGE_incl_comp_to F k)
            dsimp at hinc
            rw [hinc, hβ_sum k]
            have hMsum : ∑ j ∈ Finset.range (k + 1), ((stupidTruncGETo F j).f i) (α j) +
                ((stupidTruncGETo F (k + 1)).f i) (α (k + 1)) = 0 := by
              rw [← Finset.sum_range_succ, hkeq, ← hg_sum]
              exact hα
            exact eq_of_sub_eq_zero (by rw [neg_sub_left, neg_eq_zero, add_comm]; exact hMsum)
          · rw [if_neg hkM, map_zero, sub_zero]
            exact (hB (k + 1) (by
              have : B ≤ M := le_max_left B n₀
              omega)).symm
    · rintro ⟨β, rfl⟩
      exact congrArg (fun t => t β) hzero_ds
  exact ⟨hzero_ds, hinj, hsurj, hexac⟩

/-- Part 2a: Every bounded-above complex `F` of finitely generated free `R`-modules sits in
a distinguished Milnor triangle of strictly bounded (perfect) stupid truncations in `D(R)`. -/
private lemma bounded_above_milnor_triangle
    {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{u} R)]
    (F : CochainComplex (ModuleCat.{u} R) ℤ) (N : ℤ) [F.IsStrictlyLE N]
    (hF : ∀ i : ℤ, Module.Free R (F.X i) ∧ Module.Finite R (F.X i)) :
    ∃ (P : ℕ → CochainComplex (ModuleCat.{u} R) ℤ)
      (incl : ∀ n : ℕ, P n ⟶ P (n + 1))
      (toF : ∐ P ⟶ F)
      (δ : DerivedCategory.Q.obj F ⟶ (DerivedCategory.Q.obj (∐ P))⟦(1 : ℤ)⟧),
      (∀ n : ℕ, (P n).IsStrictlyGE (-(n : ℤ)) ∧ (P n).IsStrictlyLE N ∧
        ∀ i : ℤ, Module.Free R ((P n).X i) ∧ Module.Finite R ((P n).X i)) ∧
      Triangle.mk
        (DerivedCategory.Q.map (𝟙 (∐ P) - Sigma.desc fun n => incl n ≫ Sigma.ι P (n + 1)))
        (DerivedCategory.Q.map toF) δ ∈ distTriang (DerivedCategory (ModuleCat.{u} R)) := by
  let P : ℕ → CochainComplex (ModuleCat.{u} R) ℤ := stupidTruncGE F
  let incl : ∀ n : ℕ, P n ⟶ P (n + 1) := stupidTruncGEIncl F
  let toF : ∐ P ⟶ F := Sigma.desc (stupidTruncGETo F)
  let shiftMap : ∐ P ⟶ ∐ P := Sigma.desc fun n => incl n ≫ Sigma.ι P (n + 1)
  have hzero : (𝟙 (∐ P) - shiftMap) ≫ toF = 0 := by
    apply Sigma.hom_ext
    intro n
    simp only [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      Category.assoc, colimit.ι_desc_assoc, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app,
      Limits.comp_zero, shiftMap, toF, incl, stupidTruncGE_incl_comp_to, sub_self]
  let S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
    ShortComplex.mk (𝟙 (∐ P) - shiftMap) toF hzero
  have hS : S.ShortExact := by
    rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
    intro i
    let ev := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i
    let Pi : ℕ → ModuleCat.{u} R := fun n => (P n).X i
    let ePi : (∐ fun j => ev.obj (P j)) ≅ ∐ Pi :=
      Limits.Sigma.mapIso fun n => eqToIso (rfl : ev.obj (P n) = Pi n)
    let eCoprod : ev.obj (∐ P) ≅ ModuleCat.of R (⨁ n : ℕ, Pi n) :=
      PreservesCoproduct.iso ev P ≪≫ ePi ≪≫ ModuleCat.coprodIsoDirectSum Pi
    have heCoprod_ι_apply : ∀ (n : ℕ) (x : Pi n),
        eCoprod.inv (DirectSum.lof R ℕ (fun m => Pi m) n x) = (ev.map (Sigma.ι P n)) x := by
      intro n x
      have hmor : ModuleCat.ofHom (DirectSum.lof R ℕ (fun m => Pi m) n) ≫ eCoprod.inv =
          (eqToIso (rfl : ev.obj (P n) = Pi n)).inv ≫ ev.map (Sigma.ι P n) := by
        dsimp only [eCoprod, ePi, Iso.trans_inv]
        rw [← Category.assoc, ← Category.assoc, ModuleCat.lof_coprodIsoDirectSum_inv]
        simp [PreservesCoproduct.inv_hom, sigmaComparison, colimit.ι_desc]
        change eqToHom (rfl : Pi n = ev.obj (P n)) ≫ ev.map (Sigma.ι P n) = ev.map (Sigma.ι P n)
        rw [eqToHom_refl]
        exact Category.id_comp (ev.map (Sigma.ι P n))
      have h1 := congrArg (fun t => t x) hmor
      change eCoprod.inv (DirectSum.lof R ℕ (fun m => Pi m) n x) =
        (ev.map (Sigma.ι P n)) ((eqToHom (rfl : Pi n = ev.obj (P n))) x) at h1
      simpa only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply] using h1
    have heCoprod_hom_apply : ∀ (n : ℕ) (x : Pi n),
        eCoprod.hom ((ev.map (Sigma.ι P n)) x) = DirectSum.lof R ℕ (fun m => Pi m) n x := by
      intro n x
      rw [← heCoprod_ι_apply n x]
      exact congrArg (fun t => t (DirectSum.lof R ℕ (fun m => Pi m) n x)) eCoprod.inv_hom_id
    let f_ds : ModuleCat.of R (⨁ n : ℕ, Pi n) ⟶ ModuleCat.of R (⨁ n : ℕ, Pi n) :=
      ModuleCat.ofHom (DirectSum.toModule R ℕ (⨁ n : ℕ, Pi n) fun n =>
        DirectSum.lof R ℕ (fun m => Pi m) n -
          (DirectSum.lof R ℕ (fun m => Pi m) (n + 1)).comp ((incl n).f i).hom)
    let g_ds : ModuleCat.of R (⨁ n : ℕ, Pi n) ⟶ F.X i :=
      ModuleCat.ofHom (DirectSum.toModule R ℕ (F.X i) fun n => ((stupidTruncGETo F n).f i).hom)
    have hf_comm : eCoprod.hom ≫ f_ds = (S.map ev).f ≫ eCoprod.hom := by
      change eCoprod.hom ≫ f_ds = ev.map S.f ≫ eCoprod.hom
      rw [← cancel_epi eCoprod.inv, eCoprod.inv_hom_id_assoc]
      apply ModuleCat.hom_ext
      apply DirectSum.linearMap_ext
      intro n
      apply LinearMap.ext
      intro x
      change f_ds (DirectSum.lof R ℕ (fun m => Pi m) n x) =
        eCoprod.hom ((ev.map S.f) (eCoprod.inv (DirectSum.lof R ℕ (fun m => Pi m) n x)))
      rw [heCoprod_ι_apply n x]
      have hS_f : ev.map (Sigma.ι P n) ≫ ev.map S.f =
          ev.map (Sigma.ι P n) - ev.map (incl n) ≫ ev.map (Sigma.ι P (n + 1)) := by
        rw [← ev.map_comp]
        have h1 : Sigma.ι P n ≫ S.f = Sigma.ι P n - incl n ≫ Sigma.ι P (n + 1) := by
          simp [S, shiftMap]
        rw [h1, ev.map_sub, ev.map_comp]
      have h2 := congrArg (fun t => t x) hS_f
      change (ev.map S.f) ((ev.map (Sigma.ι P n)) x) =
        (ev.map (Sigma.ι P n)) x - (ev.map (Sigma.ι P (n + 1))) (((incl n).f i) x) at h2
      rw [h2, map_sub, heCoprod_hom_apply n x, heCoprod_hom_apply (n + 1) (((incl n).f i) x)]
      change (DirectSum.toModule R ℕ (⨁ m : ℕ, Pi m) fun m =>
        DirectSum.lof R ℕ (fun k => Pi k) m -
          (DirectSum.lof R ℕ (fun k => Pi k) (m + 1)).comp ((incl m).f i).hom)
          (DirectSum.lof R ℕ (fun m => Pi m) n x) = _
      rw [DirectSum.toModule_lof]
      rfl
    have hg_comm : eCoprod.hom ≫ g_ds = (S.map ev).g ≫ 𝟙 (F.X i) := by
      have hgoal : eCoprod.inv ≫ ev.map toF = g_ds := by
        apply ModuleCat.hom_ext
        apply DirectSum.linearMap_ext
        intro n
        apply LinearMap.ext
        intro x
        change (ev.map toF) (eCoprod.inv (DirectSum.lof R ℕ (fun m => Pi m) n x)) =
          g_ds (DirectSum.lof R ℕ (fun m => Pi m) n x)
        rw [heCoprod_ι_apply n x]
        have hS_g : ev.map (Sigma.ι P n) ≫ ev.map toF = ev.map (stupidTruncGETo F n) := by
          rw [← ev.map_comp]
          have h1 : Sigma.ι P n ≫ toF = stupidTruncGETo F n := by simp [toF]
          rw [h1]
        have h2 := congrArg (fun t => t x) hS_g
        change (ev.map toF) ((ev.map (Sigma.ι P n)) x) = ((stupidTruncGETo F n).f i) x at h2
        rw [h2]
        change ((stupidTruncGETo F n).f i) x =
          (DirectSum.toModule R ℕ (F.X i) fun m => ((stupidTruncGETo F m).f i).hom)
            (DirectSum.lof R ℕ (fun m => Pi m) n x)
        rw [DirectSum.toModule_lof]
      have hgoal2 : eCoprod.hom ≫ (eCoprod.inv ≫ ev.map toF) = ev.map toF ≫ 𝟙 (ev.obj F) := by
        rw [← Category.assoc, eCoprod.hom_inv_id, Category.id_comp, Category.comp_id]
      exact (congrArg (fun t => eCoprod.hom ≫ t) hgoal.symm).trans hgoal2
    obtain ⟨hzero_ds, hinj, hsurj, hexac⟩ := stupidTruncGE_milnor_shortExact_at F i
    let S_ds : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk f_ds g_ds hzero_ds
    let eS : S.map ev ≅ S_ds := ShortComplex.isoMk eCoprod eCoprod (Iso.refl (F.X i))
      hf_comm hg_comm
    rw [ShortComplex.shortExact_iff_of_iso eS]
    exact ModuleCat.shortComplex_shortExact S_ds hexac hinj hsurj
  exact ⟨P, incl, toF, DerivedCategory.triangleOfSESδ hS,
    fun n => ⟨stupidTruncGE_isStrictlyGE F n, stupidTruncGE_isStrictlyLE F N n,
      stupidTruncGE_free_finite F hF n⟩,
    DerivedCategory.triangleOfSES_distinguished hS⟩

/-- Every finitely generated module over a ring admits a surjection from a finite free module
`Fin n → R`. -/
private lemma exists_fin_free_surj {R : Type u} [Ring R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ (n : ℕ) (p : ModuleCat.of R (Fin n → R) ⟶ M), Function.Surjective p := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let e := s.equivFin
  let v : Fin s.card → M := fun i => (e.symm i).1
  let p_lin : (Fin s.card → R) →ₗ[R] M :=
    Fintype.linearCombination R v
  refine ⟨s.card, ModuleCat.ofHom p_lin, ?_⟩
  intro m
  have hm : m ∈ Submodule.span R (Set.range v) := by
    have hrange : Set.range v = (s : Set M) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (e.symm i).2
      · intro hx
        exact ⟨e ⟨x, hx⟩, by simp [v]⟩
    rw [hrange, hs]
    trivial
  rw [← Fintype.range_linearCombination R v] at hm
  exact hm

/-- Recursive syzygy construction for a finitely generated module over a left Noetherian ring. -/
private noncomputable def noetherianSyzygy {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ℕ → Σ' (K : ModuleCat.{u} R) (_ : Module.Finite R K)
      (n : ℕ) (p : ModuleCat.of R (Fin n → R) ⟶ K), Function.Surjective p
  | 0 =>
    let h := exists_fin_free_surj M
    ⟨M, inferInstance, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩
  | k + 1 =>
    let prev := noetherianSyzygy M k
    let Knext : ModuleCat.{u} R := ModuleCat.of R (LinearMap.ker prev.2.2.2.1.hom)
    have hfin : Module.Finite R Knext := by
      have : Module.Finite R (Fin prev.2.2.1 → R) := inferInstance
      exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker prev.2.2.2.1.hom))
    let h := exists_fin_free_surj Knext
    ⟨Knext, hfin, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

/-- The differential `d_{k+1} : F_{k+1} ⟶ F_k` of the Noetherian free resolution. -/
private noncomputable def noetherianResDiff {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (k : ℕ) :
    ModuleCat.of R (Fin (noetherianSyzygy M (k + 1)).2.2.1 → R) ⟶
      ModuleCat.of R (Fin (noetherianSyzygy M k).2.2.1 → R) :=
  (noetherianSyzygy M (k + 1)).2.2.2.1 ≫
    ModuleCat.ofHom (Submodule.subtype (LinearMap.ker (noetherianSyzygy M k).2.2.2.1.hom))

private lemma noetherianResDiff_comp_p {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (k : ℕ) :
    noetherianResDiff M k ≫ (noetherianSyzygy M k).2.2.2.1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ((noetherianSyzygy M (k + 1)).2.2.2.1 x).2

private lemma noetherianResDiff_comp_diff {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (k : ℕ) :
    noetherianResDiff M (k + 1) ≫ noetherianResDiff M k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h0 := congrArg (fun t => t x) (noetherianResDiff_comp_p M (k + 1))
  exact congrArg Subtype.val h0

private lemma noetherianResDiff_exact {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (k : ℕ) :
    Function.Exact (noetherianResDiff M (k + 1)) (noetherianResDiff M k) := by
  intro y
  constructor
  · intro hy
    have hpy : (noetherianSyzygy M (k + 1)).2.2.2.1 y = 0 := by
      apply Subtype.ext
      exact hy
    obtain ⟨x, hx⟩ := (noetherianSyzygy M (k + 2)).2.2.2.2 ⟨y, hpy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, rfl⟩
    exact congrArg (fun t => t x) (noetherianResDiff_comp_diff M k)

private lemma noetherianResDiff_range_eq_ker {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (k : ℕ) :
    LinearMap.range (noetherianResDiff M k).hom =
      LinearMap.ker (noetherianSyzygy M k).2.2.2.1.hom := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ((noetherianSyzygy M (k + 1)).2.2.2.1 x).2
  · intro hy
    obtain ⟨x, hx⟩ := (noetherianSyzygy M (k + 1)).2.2.2.2 ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- Helper object function for `noetherianFreeRes`. -/
private noncomputable def noetherianFreeObj {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (i : ℤ) : ModuleCat.{u} R :=
  if i ≤ 0 then
    ModuleCat.of R (Fin (noetherianSyzygy M (-i).toNat).2.2.1 → R)
  else
    ModuleCat.of R PUnit

private lemma noetherianFreeObj_eq_of_le {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] {i : ℤ} {k : ℕ}
    (hi : i ≤ 0) (hk : (-i).toNat = k) :
    noetherianFreeObj M i = ModuleCat.of R (Fin (noetherianSyzygy M k).2.2.1 → R) := by
  dsimp only [noetherianFreeObj]
  rw [if_pos hi, hk]

/-- Helper differential for `noetherianFreeRes`. -/
private noncomputable def noetherianFreeDiff {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (i j : ℤ) :
    noetherianFreeObj M i ⟶ noetherianFreeObj M j :=
  if h : i + 1 = j ∧ j ≤ 0 then
    eqToHom (noetherianFreeObj_eq_of_le M (i := i) (k := (-j).toNat + 1) (by omega) (by omega)) ≫
    noetherianResDiff M (-j).toNat ≫
    eqToHom (noetherianFreeObj_eq_of_le M (i := j) (k := (-j).toNat) h.2 rfl).symm
  else 0

private lemma noetherianFreeDiff_eq {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] {i j : ℤ} {k : ℕ}
    (h1 : i + 1 = j) (h2 : j ≤ 0) (hk : (-j).toNat = k) :
    noetherianFreeDiff M i j =
      eqToHom (noetherianFreeObj_eq_of_le M (i := i) (k := k + 1) (by omega) (by omega)) ≫
      noetherianResDiff M k ≫
      eqToHom (noetherianFreeObj_eq_of_le M (i := j) (k := k) h2 hk).symm := by
  dsimp only [noetherianFreeDiff]
  rw [dif_pos ⟨h1, h2⟩]
  subst hk
  rfl

/-- The finitely generated free resolution of `M` as a bounded-above cochain complex
supported in degrees `≤ 0`. -/
private noncomputable def noetherianFreeRes {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X := noetherianFreeObj M
  d := noetherianFreeDiff M
  shape i j hij := by
    change ¬ (i + 1 = j) at hij
    dsimp only [noetherianFreeDiff]
    by_cases h : i + 1 = j ∧ j ≤ 0
    · exact absurd h.1 hij
    · rw [dif_neg h]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    by_cases hk0 : k ≤ 0
    · have hj0 : j ≤ 0 := by omega
      let q : ℕ := (-k).toNat
      have hq : (-k).toNat = q := rfl
      have hjq : (-j).toNat = q + 1 := by omega
      rw [noetherianFreeDiff_eq M hij hj0 hjq, noetherianFreeDiff_eq M hjk hk0 hq]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (noetherianResDiff M (q + 1)), noetherianResDiff_comp_diff M q,
        Limits.zero_comp, Limits.comp_zero]
    · dsimp only [noetherianFreeDiff]
      have h2 : ¬ (j + 1 = k ∧ k ≤ 0) := fun h => hk0 h.2
      rw [dif_neg h2, Limits.comp_zero]

/-- Part 2b: Over a left Noetherian ring `R`, every finitely generated `R`-module `M`
sits in a distinguished Milnor triangle of perfect complexes in `D(R)`. -/
private lemma noetherian_fg_module_milnor_triangle
    {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{u} R)]
    [IsNoetherianRing R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ (P : ℕ → CochainComplex (ModuleCat.{u} R) ℤ)
      (incl : ∀ n : ℕ, P n ⟶ P (n + 1))
      (g : DerivedCategory.Q.obj (∐ P) ⟶
        DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M))
      (δ : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) ⟶
        (DerivedCategory.Q.obj (∐ P))⟦(1 : ℤ)⟧),
      (∀ n : ℕ, (P n).IsStrictlyGE (-(n : ℤ)) ∧ (P n).IsStrictlyLE 0 ∧
        ∀ i : ℤ, Module.Free R ((P n).X i) ∧ Module.Finite R ((P n).X i)) ∧
      Triangle.mk
        (DerivedCategory.Q.map (𝟙 (∐ P) - Sigma.desc fun n => incl n ≫ Sigma.ι P (n + 1)))
        g δ ∈ distTriang (DerivedCategory (ModuleCat.{u} R)) := by
  let F := noetherianFreeRes M
  have hFle : F.IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi => by
      have hnot : ¬ (i ≤ 0) := by omega
      dsimp only [F, noetherianFreeRes, noetherianFreeObj]
      rw [if_neg hnot]
      exact ModuleCat.isZero_of_subsingleton _
  have hFff : ∀ i : ℤ, Module.Free R (F.X i) ∧ Module.Finite R (F.X i) := by
    intro i
    have haux : ∀ X : ModuleCat.{u} R, X = F.X i →
        Module.Free R X ∧ Module.Finite R X := by
      intro X hX
      by_cases hi : i ≤ 0
      · have hX' : X = ModuleCat.of R (Fin (noetherianSyzygy M (-i).toNat).2.2.1 → R) :=
          hX.trans (if_pos hi)
        subst hX'
        exact ⟨inferInstance, inferInstance⟩
      · have hX' : X = ModuleCat.of R PUnit := hX.trans (if_neg hi)
        subst hX'
        exact ⟨Module.Free.of_subsingleton R PUnit, inferInstance⟩
    exact haux _ rfl
  obtain ⟨P, incl, toF, δ, hP, hT⟩ := bounded_above_milnor_triangle F 0 hFff
  let e0 : F.X 0 ≅ ModuleCat.of R (Fin (noetherianSyzygy M 0).2.2.1 → R) :=
    eqToIso (noetherianFreeObj_eq_of_le M (i := 0) (k := 0) (by omega) (by decide))
  let eS0 : ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M).X 0 ≅ M :=
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
  let p0 : ModuleCat.of R (Fin (noetherianSyzygy M 0).2.2.1 → R) ⟶ M :=
    (noetherianSyzygy M 0).2.2.2.1
  let q : F ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M :=
    { f := fun i =>
        if h : i = 0 then
          eqToHom (by subst h; rfl) ≫ e0.hom ≫ p0 ≫ eS0.inv ≫ eqToHom (by subst h; rfl)
        else 0
      comm' := fun i j hij => by
        change i + 1 = j at hij
        by_cases hj : j = 0
        · subst hj
          have hi : i = -1 := by omega
          subst hi
          rw [dif_neg (by decide), Limits.zero_comp, dif_pos rfl]
          have hd : F.d (-1) 0 ≫ e0.hom =
              eqToHom (noetherianFreeObj_eq_of_le M (i := -1) (k := 1) (by omega) (by decide)) ≫
                noetherianResDiff M 0 := by
            change noetherianFreeDiff M (-1) 0 ≫
              eqToHom (noetherianFreeObj_eq_of_le M (i := 0) (k := 0) (by omega) (by decide)) = _
            rw [noetherianFreeDiff_eq M (i := -1) (j := 0) (k := 0) rfl (le_refl 0) (by decide)]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, ← Category.assoc, hd]
          change 0 = (eqToHom (noetherianFreeObj_eq_of_le M (i := -1) (k := 1) (by omega) (by decide)) ≫
            noetherianResDiff M 0) ≫ p0 ≫ eS0.inv
          rw [Category.assoc, ← Category.assoc (noetherianResDiff M 0),
            show noetherianResDiff M 0 ≫ p0 = 0 from noetherianResDiff_comp_p M 0,
            Limits.zero_comp, Limits.comp_zero]
        · rw [dif_neg hj, Limits.comp_zero]
          have hzero : IsZero (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M).X j) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M j hj
          exact hzero.eq_of_tgt _ _ }
  have hq : QuasiIso q := by
    rw [quasiIso_iff]
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [quasiIsoAt_iff_isIso_homologyMap]
      let S1 := F.sc 0
      let S2 := ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M).sc 0
      let φsc : S1 ⟶ S2 := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) _ 0).map q
      have hX3_1 : IsZero S1.X₃ := by
        change IsZero (F.X ((ComplexShape.up ℤ).next 0))
        have h1 : (ComplexShape.up ℤ).next 0 = 1 := by simp
        rw [h1]
        exact F.isZero_of_isStrictlyLE 0 1 (by decide)
      have hX3_2 : IsZero S2.X₃ := by
        change IsZero (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M).X
          ((ComplexShape.up ℤ).next 0))
        have h1 : (ComplexShape.up ℤ).next 0 = 1 := by simp
        rw [h1]
        exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M 1 (by decide)
      have : IsIso S1.homologyι := ShortComplex.isIso_homologyι S1 (hX3_1.eq_of_tgt _ _)
      have : IsIso S2.homologyι := ShortComplex.isIso_homologyι S2 (hX3_2.eq_of_tgt _ _)
      have hcomm : ShortComplex.homologyMap φsc ≫ S2.homologyι =
          S1.homologyι ≫ ShortComplex.opcyclesMap φsc := by simp
      suffices IsIso (ShortComplex.opcyclesMap φsc) by
        change IsIso (ShortComplex.homologyMap φsc)
        rw [show ShortComplex.homologyMap φsc =
          S1.homologyι ≫ ShortComplex.opcyclesMap φsc ≫ inv S2.homologyι by
          rw [← Category.assoc, ← hcomm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]]
        infer_instance
      have hτ2 : φsc.τ₂ = e0.hom ≫ p0 ≫ eS0.inv := by
        change q.f 0 = _
        simp [q]
      have hτ2_surj : Function.Surjective φsc.τ₂ := by
        rw [hτ2]
        intro y
        obtain ⟨x, hx⟩ := (noetherianSyzygy M 0).2.2.2.2 (eS0.hom y)
        refine ⟨e0.inv x, ?_⟩
        change eS0.inv (p0 (e0.hom (e0.inv x))) = y
        have he0 : e0.hom (e0.inv x) = x := congrArg (fun t => t x) e0.inv_hom_id
        rw [he0]
        change eS0.inv ((noetherianSyzygy M 0).2.2.2.1 x) = y
        rw [hx]
        exact congrArg (fun t => t y) eS0.hom_inv_id
      have hp1_surj : Function.Surjective S1.pOpcycles :=
        (ModuleCat.epi_iff_surjective S1.pOpcycles).mp inferInstance
      have hp2_surj : Function.Surjective S2.pOpcycles :=
        (ModuleCat.epi_iff_surjective S2.pOpcycles).mp inferInstance
      have hnat : ∀ x : S1.X₂, (ShortComplex.opcyclesMap φsc) (S1.pOpcycles x) =
          S2.pOpcycles (φsc.τ₂ x) := fun x =>
        congrArg (fun t => t x) (ShortComplex.p_opcyclesMap φsc)
      have hop_inj : Function.Injective (ShortComplex.opcyclesMap φsc) := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        obtain ⟨x, rfl⟩ := hp1_surj u
        rw [hnat x, ShortComplex.moduleCat_pOpcycles_eq_zero_iff] at hu
        have hS2_f : S2.f = 0 := by
          have hX1_2 : IsZero S2.X₁ := by
            change IsZero (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M).X
              ((ComplexShape.up ℤ).prev 0))
            have h1 : (ComplexShape.up ℤ).prev 0 = -1 := by simp
            rw [h1]
            exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M (-1) (by decide)
          exact hX1_2.eq_of_src _ _
        rw [hS2_f, ModuleCat.hom_zero, LinearMap.range_zero, Submodule.mem_bot] at hu
        rw [hτ2] at hu
        have hp0 : (noetherianSyzygy M 0).2.2.2.1 (e0.hom x) = 0 := by
          let x0 : F.X 0 := x
          have hu0 : (e0.hom ≫ p0 ≫ eS0.inv) x0 = 0 := hu
          have hcomp : (e0.hom ≫ p0 ≫ eS0.inv) ≫ eS0.hom = e0.hom ≫ p0 := by
            simp [Category.assoc]
          have h1 : (e0.hom ≫ p0) x0 = eS0.hom ((e0.hom ≫ p0 ≫ eS0.inv) x0) :=
            (congrArg (fun t => t x0) hcomp).symm
          change (e0.hom ≫ p0) x0 = 0
          rw [h1, hu0]
          exact map_zero eS0.hom.hom
        have hmem : e0.hom x ∈ LinearMap.range (noetherianResDiff M 0).hom := by
          rw [noetherianResDiff_range_eq_ker M 0]
          exact hp0
        obtain ⟨z, hz⟩ := hmem
        rw [ShortComplex.moduleCat_pOpcycles_eq_zero_iff]
        have hprev0 : (ComplexShape.up ℤ).prev 0 = -1 := by simp
        have hS1X1 : S1.X₁ = ModuleCat.of R (Fin (noetherianSyzygy M 1).2.2.1 → R) := by
          change noetherianFreeObj M ((ComplexShape.up ℤ).prev 0) = _
          exact noetherianFreeObj_eq_of_le M (i := (ComplexShape.up ℤ).prev 0) (k := 1)
            (by omega) (by rw [hprev0]; decide)
        let e1 : ModuleCat.of R (Fin (noetherianSyzygy M 1).2.2.1 → R) ⟶ S1.X₁ :=
          eqToHom hS1X1.symm
        refine ⟨e1 z, ?_⟩
        have hd : e1 ≫ S1.f ≫ e0.hom = noetherianResDiff M 0 := by
          have hS1X1' : noetherianFreeObj M ((ComplexShape.up ℤ).prev 0) =
              ModuleCat.of R (Fin (noetherianSyzygy M 1).2.2.1 → R) := hS1X1
          change eqToHom hS1X1'.symm ≫ noetherianFreeDiff M ((ComplexShape.up ℤ).prev 0) 0 ≫
            eqToHom (noetherianFreeObj_eq_of_le M (i := 0) (k := 0) (by omega) (by decide)) = _
          rw [noetherianFreeDiff_eq M (i := (ComplexShape.up ℤ).prev 0) (j := 0) (k := 0)
            (by rw [hprev0]; rfl) (le_refl 0) (by decide)]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp, Category.comp_id]
        apply (ModuleCat.mono_iff_injective e0.hom).mp inferInstance
        have h2 := congrArg (fun t => t z) hd
        exact h2.trans hz
      have hop_surj : Function.Surjective (ShortComplex.opcyclesMap φsc) := by
        intro v
        obtain ⟨y, rfl⟩ := hp2_surj v
        obtain ⟨x, rfl⟩ := hτ2_surj y
        exact ⟨S1.pOpcycles x, hnat x⟩
      have : Mono (ShortComplex.opcyclesMap φsc) := (ModuleCat.mono_iff_injective _).mpr hop_inj
      have : Epi (ShortComplex.opcyclesMap φsc) := (ModuleCat.epi_iff_surjective _).mpr hop_surj
      exact isIso_of_mono_of_epi _
    · have hS_ex : ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M).ExactAt i := by
        rw [HomologicalComplex.exactAt_iff]
        have hzero : IsZero ((((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M).sc i).X₂) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi
        have : Subsingleton ((((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M).sc i).X₂) :=
          ModuleCat.isZero_iff_subsingleton.mp hzero
        apply ModuleCat.shortComplex_exact
        intro y
        exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,
          fun _ => by rw [Subsingleton.elim y 0]; exact map_zero _⟩
      rw [quasiIsoAt_iff_exactAt' q i hS_ex]
      by_cases hpos : 0 < i
      · rw [HomologicalComplex.exactAt_iff]
        have hzero : IsZero ((F.sc i).X₂) := F.isZero_of_isStrictlyLE 0 i hpos
        have : Subsingleton ((F.sc i).X₂) := ModuleCat.isZero_iff_subsingleton.mp hzero
        apply ModuleCat.shortComplex_exact
        intro y
        exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,
          fun _ => by rw [Subsingleton.elim y 0]; exact map_zero _⟩
      · have hneg : i < 0 := by omega
        rw [HomologicalComplex.exactAt_iff]
        apply ModuleCat.shortComplex_exact
        intro y
        constructor
        · intro hy
          let k : ℕ := (-(i + 1)).toNat
          have hprev : (ComplexShape.up ℤ).prev i = i - 1 := by simp
          have hnext : (ComplexShape.up ℤ).next i = i + 1 := by simp
          have hX2 : (F.sc i).X₂ = ModuleCat.of R (Fin (noetherianSyzygy M (k + 1)).2.2.1 → R) :=
            noetherianFreeObj_eq_of_le M (i := i) (k := k + 1) (by omega) (by omega)
          have hX1 : (F.sc i).X₁ = ModuleCat.of R (Fin (noetherianSyzygy M (k + 2)).2.2.1 → R) := by
            change noetherianFreeObj M ((ComplexShape.up ℤ).prev i) = _
            exact noetherianFreeObj_eq_of_le M (i := (ComplexShape.up ℤ).prev i) (k := k + 2)
              (by omega) (by rw [hprev]; omega)
          have hX3 : (F.sc i).X₃ = ModuleCat.of R (Fin (noetherianSyzygy M k).2.2.1 → R) := by
            change noetherianFreeObj M ((ComplexShape.up ℤ).next i) = _
            exact noetherianFreeObj_eq_of_le M (i := (ComplexShape.up ℤ).next i) (k := k)
              (by omega) (by rw [hnext])
          let e_i : (F.sc i).X₂ ⟶ ModuleCat.of R (Fin (noetherianSyzygy M (k + 1)).2.2.1 → R) :=
            eqToHom hX2
          let e_i_inv : ModuleCat.of R (Fin (noetherianSyzygy M (k + 1)).2.2.1 → R) ⟶ (F.sc i).X₂ :=
            eqToHom hX2.symm
          let e_im1_inv : ModuleCat.of R (Fin (noetherianSyzygy M (k + 2)).2.2.1 → R) ⟶ (F.sc i).X₁ :=
            eqToHom hX1.symm
          let e_ip1 : (F.sc i).X₃ ⟶ ModuleCat.of R (Fin (noetherianSyzygy M k).2.2.1 → R) :=
            eqToHom hX3
          have hd_out : (F.sc i).g ≫ e_ip1 = e_i ≫ noetherianResDiff M k := by
            have hX2' : noetherianFreeObj M i = _ := hX2
            have hX3' : noetherianFreeObj M ((ComplexShape.up ℤ).next i) = _ := hX3
            change noetherianFreeDiff M i ((ComplexShape.up ℤ).next i) ≫ eqToHom hX3' =
              eqToHom hX2' ≫ noetherianResDiff M k
            rw [noetherianFreeDiff_eq M (i := i) (j := (ComplexShape.up ℤ).next i) (k := k)
              (by rw [hnext]) (by omega) (by rw [hnext])]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          have hd_in : e_im1_inv ≫ (F.sc i).f = noetherianResDiff M (k + 1) ≫ e_i_inv := by
            have hX1' : noetherianFreeObj M ((ComplexShape.up ℤ).prev i) = _ := hX1
            have hX2' : noetherianFreeObj M i = _ := hX2
            change eqToHom hX1'.symm ≫ noetherianFreeDiff M ((ComplexShape.up ℤ).prev i) i =
              noetherianResDiff M (k + 1) ≫ eqToHom hX2'.symm
            rw [noetherianFreeDiff_eq M (i := (ComplexShape.up ℤ).prev i) (j := i) (k := k + 1)
              (by rw [hprev]; omega) (by omega) (by omega)]
            simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          have hy' : noetherianResDiff M k (e_i y) = 0 := by
            have h1 := congrArg (fun t => t y) hd_out
            dsimp at h1
            rw [hy, map_zero] at h1
            exact h1.symm
          obtain ⟨x', hx'⟩ := (noetherianResDiff_exact M k (e_i y)).mp hy'
          refine ⟨e_im1_inv x', ?_⟩
          have h1 := congrArg (fun t => t x') hd_in
          dsimp at h1
          rw [h1, hx']
          have h2 : e_i ≫ e_i_inv = 𝟙 _ := by simp [e_i, e_i_inv]
          exact congrArg (fun t => t y) h2
        · rintro ⟨x, rfl⟩
          exact congrArg (fun t => t x) (F.sc i).zero
  have : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} R) q).mpr hq
  let e : DerivedCategory.Q.obj F ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) :=
    asIso (DerivedCategory.Q.map q)
  refine ⟨P, incl, DerivedCategory.Q.map toF ≫ e.hom, e.inv ≫ δ, hP, ?_⟩
  refine isomorphic_distinguished _ hT _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_
  · change DerivedCategory.Q.map (𝟙 (∐ P) - Sigma.desc fun n => incl n ≫ Sigma.ι P (n + 1)) ≫
      𝟙 (DerivedCategory.Q.obj (∐ P)) =
      𝟙 (DerivedCategory.Q.obj (∐ P)) ≫
      DerivedCategory.Q.map (𝟙 (∐ P) - Sigma.desc fun n => incl n ≫ Sigma.ι P (n + 1))
    rw [Category.comp_id, Category.id_comp]
  · change (DerivedCategory.Q.map toF ≫ e.hom) ≫ e.inv =
      𝟙 (DerivedCategory.Q.obj (∐ P)) ≫ DerivedCategory.Q.map toF
    rw [Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
  · change (e.inv ≫ δ) ≫
      (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) 1).map (𝟙 (DerivedCategory.Q.obj (∐ P))) =
      e.inv ≫ δ
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-! ### Part 3: Orthogonality Obstruction -/

private lemma orthogonality_obstruction
    {𝒯 : Type (u + 1)} [Category.{u} 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
    [Preadditive 𝒯] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]
    {I J : Type u} (P : I → 𝒯) (Q : J → 𝒯) [HasCoproduct P] [HasCoproduct Q]
    (C : 𝒯) (u : ∐ P ⟶ ∐ Q) (v : ∐ Q ⟶ C) (w : C ⟶ (∐ P)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk u v w ∈ distTriang 𝒯) :
    (∀ Y : 𝒯,
      (∀ i : I, ∀ φ : (P i)⟦(1 : ℤ)⟧ ⟶ Y, φ = 0) →
      (∀ j : J, ∀ ψ : Q j ⟶ Y, ψ = 0) →
      ∀ f : C ⟶ Y, f = 0) ∧
    ((∀ i : I, ∀ φ : (P i)⟦(1 : ℤ)⟧ ⟶ C, φ = 0) →
     (∀ j : J, ∀ ψ : Q j ⟶ C, ψ = 0) →
     IsZero C) := by
  have hmain : ∀ Y : 𝒯,
      (∀ i : I, ∀ φ : (P i)⟦(1 : ℤ)⟧ ⟶ Y, φ = 0) →
      (∀ j : J, ∀ ψ : Q j ⟶ Y, ψ = 0) →
      ∀ f : C ⟶ Y, f = 0 := by
    intro Y hP hQ f
    have hvf : v ≫ f = 0 := by
      apply Sigma.hom_ext
      intro j
      rw [Limits.comp_zero]
      exact hQ j (Sigma.ι Q j ≫ v ≫ f)
    obtain ⟨a, ha_eq⟩ := Triangle.yoneda_exact₃ _ hT f hvf
    let a0 : (∐ P)⟦(1 : ℤ)⟧ ⟶ Y := a
    have hf_eq : f = w ≫ a0 := ha_eq
    let E := shiftEquiv 𝒯 (1 : ℤ)
    let a1 : E.functor.obj (∐ P) ⟶ Y := a0
    let a' : ∐ P ⟶ E.inverse.obj Y := E.unitIso.hom.app (∐ P) ≫ E.inverse.map a1
    have ha' : a' = 0 := by
      apply Sigma.hom_ext
      intro i
      rw [Limits.comp_zero]
      have h1 : E.functor.map (Sigma.ι P i) ≫ a1 = 0 := hP i _
      have h2 : E.inverse.map (E.functor.map (Sigma.ι P i) ≫ a1) = 0 := by
        rw [h1, Functor.map_zero]
      have hnat := E.unitIso.hom.naturality (Sigma.ι P i)
      dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hnat
      calc Sigma.ι P i ≫ a'
          = (Sigma.ι P i ≫ E.unitIso.hom.app (∐ P)) ≫ E.inverse.map a1 := by
              dsimp only [a']
              rw [Category.assoc]
        _ = (E.unitIso.hom.app (P i) ≫ E.inverse.map (E.functor.map (Sigma.ι P i))) ≫
              E.inverse.map a1 := by rw [hnat]
        _ = E.unitIso.hom.app (P i) ≫ E.inverse.map (E.functor.map (Sigma.ι P i) ≫ a1) := by
              rw [Category.assoc, ← E.inverse.map_comp]
        _ = 0 := by rw [h2, Limits.comp_zero]
    have ha_shift : E.inverse.map a1 = 0 := by
      rw [← cancel_epi (E.unitIso.hom.app (∐ P)), Limits.comp_zero]
      exact ha'
    have ha : a1 = 0 := by
      apply E.inverse.map_injective
      rw [ha_shift, Functor.map_zero]
    rw [hf_eq]
    exact (congrArg (fun t => w ≫ t) ha).trans (Limits.comp_zero)
  refine ⟨hmain, fun hP hQ => ?_⟩
  have hid : 𝟙 C = 0 := hmain C hP hQ (𝟙 C)
  exact ⟨fun Y => ⟨⟨⟨0⟩, fun f => by rw [← Category.id_comp f, hid, Limits.zero_comp]; rfl⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun f => by rw [← Category.comp_id f, hid, Limits.comp_zero]; rfl⟩⟩⟩

end OMA.P_mo_415633

/-- Complete proof of `OMA.S_mo_415633.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_415633.main :=
  ⟨fun P f => OMA.P_mo_415633.milnor_hocolim P f,
   ⟨fun F N _ hF => OMA.P_mo_415633.bounded_above_milnor_triangle F N hF,
    fun M _ => OMA.P_mo_415633.noetherian_fg_module_milnor_triangle M⟩,
   fun P Q _ _ C u v w hT => OMA.P_mo_415633.orthogonality_obstruction P Q C u v w hT⟩
