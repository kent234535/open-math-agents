import OMAStatements.S_mo_296437
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Proof of MathOverflow 296437

We prove all four parts of `OMA.S_mo_296437.main`:
1. Over any left-Noetherian ring `R` (such as `𝒟_X(U)` on an affine chart of a smooth
   complex variety), `Module.Finite R` is a Serre subcategory and satisfies
   Kashiwara–Schapira's condition (C⁻).
2. Downward induction constructs, for every bounded-above cochain complex of left `R`-modules
   with finitely generated cohomology, a quasi-isomorphic bounded-above subcomplex of
   finitely generated `R`-modules, yielding essential surjectivity, fullness on right roofs,
   and faithfulness on chain-homotopy equalization for `D^-(Mod_coh(R)) ≃ D^-_coh(Mod(R))`.
3. Canonical truncation `τ_{≥ m + 1}` turns the coherent subcomplex into a strictly bounded
   coherent quotient complex quasi-isomorphic to it, yielding essential surjectivity,
   fullness on right roofs, and faithfulness for `D^b(Mod_coh(R)) ≃ D^b_coh(Mod(R))`.
4. Dually, for any Serre class `P` satisfying Kashiwara–Schapira's condition (C⁺), upward
   induction constructs a quasi-isomorphic bounded-below `P`-valued quotient complex,
   yielding essential surjectivity, fullness on left roofs, and faithfulness for
   `D^+(P) ≃ D^+_P(Mod(R))`.
-/

namespace OMA.P_mo_296437

open OMA.S_mo_296437

section GeneralCochain

variable {R : Type} [Ring R]

private lemma isCochainMap_comp
    {A B C : ℤ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {dA : ∀ n, A n →ₗ[R] A (n + 1)}
    {dB : ∀ n, B n →ₗ[R] B (n + 1)}
    {dC : ∀ n, C n →ₗ[R] C (n + 1)}
    {f : ∀ n, A n →ₗ[R] B n} {g : ∀ n, B n →ₗ[R] C n}
    (hf : IsCochainMap dA dB f) (hg : IsCochainMap dB dC g) :
    IsCochainMap dA dC (fun n => (g n).comp (f n)) := by
  intro n
  ext x
  have h1 := LinearMap.congr_fun (hf n) x
  have h2 := LinearMap.congr_fun (hg n) (f n x)
  simp only [LinearMap.comp_apply] at h1 h2 ⊢
  rw [h2, h1]

private lemma inducedCoh_comp
    {A B C : ℤ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {dA : ∀ n, A n →ₗ[R] A (n + 1)}
    {dB : ∀ n, B n →ₗ[R] B (n + 1)}
    {dC : ∀ n, C n →ₗ[R] C (n + 1)}
    {f : ∀ n, A n →ₗ[R] B n} {g : ∀ n, B n →ₗ[R] C n}
    (hf : IsCochainMap dA dB f) (hg : IsCochainMap dB dC g) (n : ℤ) :
    inducedCoh (fun k => (g k).comp (f k)) (isCochainMap_comp hf hg) n =
      (inducedCoh g hg n).comp (inducedCoh f hf n) := by
  apply Submodule.linearMap_qext
  ext ⟨x, hx⟩
  rfl

private lemma inducedCoh_congr
    {A B : ℤ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    {dA : ∀ n, A n →ₗ[R] A (n + 1)}
    {dB : ∀ n, B n →ₗ[R] B (n + 1)}
    {f g : ∀ n, A n →ₗ[R] B n}
    (hf : IsCochainMap dA dB f) (hg : IsCochainMap dA dB g)
    (hfg : ∀ n, f n = g n) (n : ℤ) :
    inducedCoh f hf n = inducedCoh g hg n := by
  apply Submodule.linearMap_qext
  ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, inducedCoh]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  ext
  simp [hfg (n + 1)]

private lemma isQuasiIso_comp
    {A B C : ℤ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {dA : ∀ n, A n →ₗ[R] A (n + 1)}
    {dB : ∀ n, B n →ₗ[R] B (n + 1)}
    {dC : ∀ n, C n →ₗ[R] C (n + 1)}
    {f : ∀ n, A n →ₗ[R] B n} {g : ∀ n, B n →ₗ[R] C n}
    (hf : IsCochainMap dA dB f) (hg : IsCochainMap dB dC g)
    (hqf : IsQuasiIso dA dB f hf) (hqg : IsQuasiIso dB dC g hg) :
    IsQuasiIso dA dC (fun n => (g n).comp (f n)) (isCochainMap_comp hf hg) := by
  intro n
  rw [inducedCoh_comp hf hg n]
  exact (hqg n).comp (hqf n)

private lemma subDiff_comp_eq_zero
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (hd : ∀ n, (d (n + 1)).comp (d n) = 0)
    (L : ∀ n, Submodule R (C n)) (hL : ∀ n, Submodule.map (d n) (L n) ≤ L (n + 1)) :
    ∀ n, (subDiff d L hL (n + 1)).comp (subDiff d L hL n) = 0 := by
  intro n
  ext ⟨x, hx⟩
  have h := LinearMap.congr_fun (hd n) x
  simpa [subDiff] using h

private lemma quotDiff_comp_eq_zero
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (hd : ∀ n, (d (n + 1)).comp (d n) = 0)
    (K : ∀ n, Submodule R (C n)) (hK : ∀ n, Submodule.map (d n) (K n) ≤ K (n + 1)) :
    ∀ n, (quotDiff d K hK (n + 1)).comp (quotDiff d K hK n) = 0 := by
  intro n
  apply Submodule.linearMap_qext
  ext x
  have h := LinearMap.congr_fun (hd n) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h ⊢
  change (K (n + 1 + 1)).mkQ (d (n + 1) (d n x)) = 0
  rw [h, map_zero]

private lemma isCochainMap_subIncl
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1))
    (L : ∀ n, Submodule R (C n)) (hL : ∀ n, Submodule.map (d n) (L n) ≤ L (n + 1)) :
    IsCochainMap (subDiff d L hL) d (fun n => (L n).subtype) := by
  intro n
  ext ⟨x, hx⟩
  rfl

private lemma isCochainMap_quotMk
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1))
    (K : ∀ n, Submodule R (C n)) (hK : ∀ n, Submodule.map (d n) (K n) ≤ K (n + 1)) :
    IsCochainMap d (quotDiff d K hK) (fun n => (K n).mkQ) := by
  intro n
  ext x
  rfl

private lemma chainHomotopic_comp_right
    {A B C : ℤ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {dA : ∀ n, A n →ₗ[R] A (n + 1)}
    {dB : ∀ n, B n →ₗ[R] B (n + 1)}
    {dC : ∀ n, C n →ₗ[R] C (n + 1)}
    {u : ∀ n, A n →ₗ[R] B n} (hu : IsCochainMap dA dB u)
    {f g : ∀ n, B n →ₗ[R] C n} (hfg : ChainHomotopic dB dC f g) :
    ChainHomotopic dA dC (fun n => (f n).comp (u n)) (fun n => (g n).comp (u n)) := by
  rcases hfg with ⟨h, hh⟩
  refine ⟨fun n => (h n).comp (u (n + 1)), fun n => ?_⟩
  ext x
  have h1 := LinearMap.congr_fun (hh n) (u (n + 1) x)
  have h2 := LinearMap.congr_fun (hu (n + 1)) x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply] at h1 h2 ⊢
  rw [h1, h2]

private lemma chainHomotopic_comp_left
    {A B C : ℤ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    {dA : ∀ n, A n →ₗ[R] A (n + 1)}
    {dB : ∀ n, B n →ₗ[R] B (n + 1)}
    {dC : ∀ n, C n →ₗ[R] C (n + 1)}
    {v : ∀ n, B n →ₗ[R] C n} (hv : IsCochainMap dB dC v)
    {f g : ∀ n, A n →ₗ[R] B n} (hfg : ChainHomotopic dA dB f g) :
    ChainHomotopic dA dC (fun n => (v n).comp (f n)) (fun n => (v n).comp (g n)) := by
  rcases hfg with ⟨h, hh⟩
  refine ⟨fun n => (v n).comp (h n), fun n => ?_⟩
  ext x
  have h1 := congrArg (v (n + 1)) (LinearMap.congr_fun (hh n) x)
  have h2 := LinearMap.congr_fun (hv n) (h n x)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub,
    map_add] at h1 h2 ⊢
  rw [h1, h2]

end GeneralCochain

section Part1

private lemma part1_serre_and_cminus (R : Type) [Ring R] [IsNoetherianRing R] :
    (∀ (M : Type) [AddCommGroup M] [Module R M] (N : Submodule R M),
      Module.Finite R M → Module.Finite R N ∧ Module.Finite R (M ⧸ N)) ∧
    (∀ (M : Type) [AddCommGroup M] [Module R M] (N : Submodule R M),
      Module.Finite R N → Module.Finite R (M ⧸ N) → Module.Finite R M) ∧
    (∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (f : M →ₗ[R] N), Function.Surjective f → Module.Finite R N →
      ∃ M' : Submodule R M, Module.Finite R M' ∧
        Function.Surjective (f.comp M'.subtype)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ _ N hM
    have : Module.Finite R M := hM
    have : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
    refine ⟨Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N),
      Module.Finite.of_surjective N.mkQ N.mkQ_surjective⟩
  · intro M _ _ N hN hQ
    have : Module.Finite R N := hN
    have : Module.Finite R (M ⧸ N) := hQ
    exact Module.Finite.of_submodule_quotient N
  · intro M N _ _ _ _ f hf hN
    classical
    have : Module.Finite R N := hN
    rcases Module.Finite.fg_top (R := R) (M := N) with ⟨S, hS⟩
    choose g hg using hf
    let M' : Submodule R M := Submodule.span R (S.image g : Set M)
    have hM'fg : M'.FG := ⟨S.image g, rfl⟩
    refine ⟨M', Module.Finite.iff_fg.mpr hM'fg, ?_⟩
    intro y
    have hy : y ∈ Submodule.span R (S : Set N) := by rw [hS]; trivial
    have hmap : Submodule.map f M' = Submodule.span R (S : Set N) := by
      dsimp only [M']
      rw [Submodule.map_span]
      congr 1
      ext z
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        rw [hg s]
        exact hs
      · intro hz
        exact ⟨g z, ⟨z, hz, rfl⟩, hg z⟩
    rw [← hmap] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

end Part1

section Part2

variable {R : Type} [Ring R] [IsNoetherianRing R]

private lemma exists_fg_cycles
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (k : ℤ) (hfin : Module.Finite R (Coh d k)) :
    ∃ Z : Submodule R (C (k + 1)), Z.FG ∧ Z ≤ LinearMap.ker (d (k + 1)) ∧
      ∀ x : LinearMap.ker (d (k + 1)), ∃ z ∈ Z, x.1 - z ∈ LinearMap.range (d k) := by
  have : Module.Finite R (Coh d k) := hfin
  let q := ((LinearMap.range (d k)).comap (LinearMap.ker (d (k + 1))).subtype).mkQ
  have hsurj : Function.Surjective q := Submodule.mkQ_surjective _
  rcases (part1_serre_and_cminus R).2.2 _ _ q hsurj hfin with ⟨Z₀, hZ₀fin, hZ₀surj⟩
  have hZ₀fg : Z₀.FG := Module.Finite.iff_fg.mp hZ₀fin
  let Z : Submodule R (C (k + 1)) := Z₀.map (LinearMap.ker (d (k + 1))).subtype
  refine ⟨Z, hZ₀fg.map _, ?_, ?_⟩
  · rintro _ ⟨⟨z, hz⟩, _, rfl⟩
    exact hz
  · intro x
    rcases hZ₀surj (q x) with ⟨⟨z, hz⟩, hqz⟩
    have hdiff : x - z ∈ (LinearMap.range (d k)).comap (LinearMap.ker (d (k + 1))).subtype := by
      exact (Submodule.Quotient.eq _).mp hqz.symm
    exact ⟨z.1, ⟨z, hz, rfl⟩, hdiff⟩

private lemma exists_fg_cycles_at
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (m : ℤ) (hfin : ∀ n, Module.Finite R (Coh d n)) :
    ∃ Z : Submodule R (C m), Z.FG ∧ Z ≤ LinearMap.ker (d m) ∧
      ∀ x : LinearMap.ker (d m), ∃ z ∈ Z,
        ∃ (k : ℤ) (hk : k + 1 = m), hk ▸ (x.1 - z) ∈ LinearMap.range (d k) := by
  generalize hkdef : m - 1 = k0
  have hm : k0 + 1 = m := by omega
  subst hm
  rcases exists_fg_cycles d k0 (hfin k0) with ⟨Z, hZfg, hZker, hZsurj⟩
  refine ⟨Z, hZfg, hZker, fun x => ?_⟩
  rcases hZsurj x with ⟨z, hz, hdiff⟩
  exact ⟨z, hz, k0, rfl, hdiff⟩

private lemma exists_fg_step
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (hfin : ∀ n, Module.Finite R (Coh d n))
    (m : ℤ) (Lnext : Submodule R (C (m + 1))) (hLnext : Lnext.FG) :
    ∃ L : Submodule R (C m), L.FG ∧
      Submodule.map (d m) L = Lnext ⊓ LinearMap.range (d m) ∧
      ∀ x : LinearMap.ker (d m), ∃ z ∈ L, z ∈ LinearMap.ker (d m) ∧
        ∃ (k : ℤ) (hk : k + 1 = m), hk ▸ (x.1 - z) ∈ LinearMap.range (d k) := by
  classical
  have : Module.Finite R Lnext := Module.Finite.iff_fg.mpr hLnext
  have : IsNoetherian R Lnext := isNoetherian_of_isNoetherianRing_of_finite R Lnext
  let Bint : Submodule R Lnext := (LinearMap.range (d m)).comap Lnext.subtype
  have hBintFG : Bint.FG := IsNoetherian.noetherian Bint
  rcases hBintFG with ⟨S, hS⟩
  have hpre : ∀ s : Bint, ∃ a : C m, d m a = (s.1 : C (m + 1)) := fun s => s.2
  choose a ha using hpre
  let S' : Finset (C m) := S.attach.image (fun s => a ⟨s.1, by
    rw [← hS]; exact Submodule.subset_span s.2⟩)
  let A : Submodule R (C m) := Submodule.span R (S' : Set (C m))
  have hAfg : A.FG := ⟨S', rfl⟩
  have hAmap : Submodule.map (d m) A = Lnext ⊓ LinearMap.range (d m) := by
    apply le_antisymm
    · rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, hmem, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨⟨s, hs⟩, _, rfl⟩
      rw [ha]
      have hsB : s ∈ Bint := by rw [← hS]; exact Submodule.subset_span hs
      exact ⟨s.2, hsB⟩
    · rintro y ⟨hyL, hyR⟩
      have hyB : (⟨y, hyL⟩ : Lnext) ∈ Bint := hyR
      rw [← hS] at hyB
      have hspan : Submodule.map Lnext.subtype (Submodule.span R (S : Set Lnext)) ≤
          Submodule.map (d m) A := by
        rw [Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨a ⟨s, by rw [← hS]; exact Submodule.subset_span hs⟩, ?_, ?_⟩
        · apply Submodule.subset_span
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
        · exact ha ⟨s, by rw [← hS]; exact Submodule.subset_span hs⟩
      exact hspan ⟨⟨y, hyL⟩, hyB, rfl⟩
  rcases exists_fg_cycles_at d m hfin with ⟨Z, hZfg, hZker, hZsurj⟩
  refine ⟨A ⊔ Z, hAfg.sup hZfg, ?_, ?_⟩
  · rw [Submodule.map_sup, hAmap]
    have hZmap : Submodule.map (d m) Z = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨z, hz, rfl⟩
      exact LinearMap.mem_ker.mp (hZker hz)
    rw [hZmap, sup_bot_eq]
  · intro x
    rcases hZsurj x with ⟨z, hz, k, hk, hdiff⟩
    exact ⟨z, Submodule.mem_sup_right hz, hZker hz, k, hk, hdiff⟩

omit [IsNoetherianRing R] in
private lemma subIncl_isQuasiIso
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1))
    (L : ∀ n, Submodule R (C n))
    (hL_map : ∀ n, Submodule.map (d n) (L n) = L (n + 1) ⊓ LinearMap.range (d n))
    (hL_sub : ∀ n, Submodule.map (d n) (L n) ≤ L (n + 1))
    (hL_surj : ∀ n, ∀ x : LinearMap.ker (d (n + 1)),
      ∃ z ∈ L (n + 1), z ∈ LinearMap.ker (d (n + 1)) ∧ x.1 - z ∈ LinearMap.range (d n)) :
    IsQuasiIso (subDiff d L hL_sub) d (fun n => (L n).subtype)
      (isCochainMap_subIncl d L hL_sub) := by
  intro n
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨⟨x, hxL⟩, hxker⟩, rfl⟩
    rw [LinearMap.mem_ker] at hq
    have hq' : (⟨x, by
      simpa [subDiff] using hxker⟩ : LinearMap.ker (d (n + 1))) ∈
        (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp hq
    have hxR : x ∈ LinearMap.range (d n) := hq'
    have hxMap : x ∈ Submodule.map (d n) (L n) := by
      rw [hL_map n]
      exact ⟨hxL, hxR⟩
    rcases hxMap with ⟨y, hyL, hyx⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨y, hyL⟩, by ext; exact hyx⟩
  · intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    rcases hL_surj n x with ⟨z, hzL, hzker, hdiff⟩
    refine ⟨Submodule.Quotient.mk ⟨⟨z, hzL⟩, by
      simp only [LinearMap.mem_ker, subDiff]
      ext
      exact hzker⟩, ?_⟩
    change Submodule.Quotient.mk ⟨z, hzker⟩ = Submodule.Quotient.mk x
    symm
    exact (Submodule.Quotient.eq _).mpr hdiff

private lemma part2_ess_surj
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (hd : ∀ n, (d (n + 1)).comp (d n) = 0)
    (n₀ : ℤ) (hbdd : ∀ n, n₀ < n → Subsingleton (C n))
    (hfin : ∀ n, Module.Finite R (Coh d n)) :
    ∃ (L : ∀ n, Submodule R (C n))
      (hL : ∀ n, Submodule.map (d n) (L n) ≤ L (n + 1)),
      (∀ n, (subDiff d L hL (n + 1)).comp (subDiff d L hL n) = 0) ∧
      (∀ n, Module.Finite R (L n)) ∧
      (∀ n, n₀ < n → Subsingleton (L n)) ∧
      ∃ (hι : IsCochainMap (subDiff d L hL) d (fun n => (L n).subtype)),
        IsQuasiIso (subDiff d L hL) d (fun n => (L n).subtype) hι := by
  classical
  let Z0 : Submodule R (C n₀) := Classical.choose (exists_fg_cycles_at d n₀ hfin)
  have hZ0 := Classical.choose_spec (exists_fg_cycles_at d n₀ hfin)
  let stepFn : ∀ (m : ℤ), Submodule R (C (m + 1)) → Submodule R (C m) := fun m Lnext =>
    if h : Lnext.FG then Classical.choose (exists_fg_step d hfin m Lnext h) else ⊥
  let Lall : ℕ → ∀ n : ℤ, Submodule R (C n) := Nat.rec
    (fun n => if h : n = n₀ then h ▸ Z0 else ⊥)
    (fun k prev n =>
      if n = n₀ - ((k + 1 : ℕ) : ℤ) then stepFn n (prev (n + 1)) else prev n)
  have hLall_stable : ∀ (k : ℕ) (n : ℤ), n₀ - (k : ℤ) ≤ n → Lall (k + 1) n = Lall k n := by
    intro k n hkn
    change (if n = n₀ - ((k + 1 : ℕ) : ℤ) then stepFn n (Lall k (n + 1)) else Lall k n) = Lall k n
    rw [if_neg]
    omega
  have hLall_mono : ∀ (k₁ k₂ : ℕ) (n : ℤ), k₁ ≤ k₂ → n₀ - (k₁ : ℤ) ≤ n → Lall k₂ n = Lall k₁ n := by
    intro k₁ k₂ n hle hkn
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      have hm' : (k₁ : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
      rw [hLall_stable m n (by omega), ih]
  have hLall_fg : ∀ (k : ℕ) (n : ℤ), (Lall k n).FG := by
    intro k
    induction k with
    | zero =>
      intro n
      change (if h : n = n₀ then h ▸ Z0 else ⊥).FG
      split_ifs with h
      · subst h; exact hZ0.1
      · exact Submodule.fg_bot
    | succ k ih =>
      intro n
      change (if n = n₀ - ((k + 1 : ℕ) : ℤ) then stepFn n (Lall k (n + 1)) else Lall k n).FG
      split_ifs with h
      · dsimp only [stepFn]
        rw [dif_pos (ih (n + 1))]
        exact (Classical.choose_spec (exists_fg_step d hfin n (Lall k (n + 1)) (ih (n + 1)))).1
      · exact ih n
  let L : ∀ n : ℤ, Submodule R (C n) := fun n => Lall (n₀ - n).toNat n
  have hL_eq : ∀ (k : ℕ) (n : ℤ), n₀ - (k : ℤ) ≤ n → L n = Lall k n := by
    intro k n hkn
    dsimp only [L]
    have hle : (n₀ - n).toNat ≤ k := by omega
    exact (hLall_mono (n₀ - n).toNat k n hle (by omega)).symm
  have hL_gt : ∀ n, n₀ < n → L n = ⊥ := by
    intro n hn
    rw [hL_eq 0 n (by omega)]
    change (if h : n = n₀ then h ▸ Z0 else ⊥) = ⊥
    rw [dif_neg (by omega)]
  have hL_n0 : L n₀ = Z0 := by
    rw [hL_eq 0 n₀ (by omega)]
    change (if h : n₀ = n₀ then _ else ⊥) = Z0
    rw [dif_pos rfl]
  have hL_lt : ∀ n, n < n₀ → L n = stepFn n (L (n + 1)) := by
    intro n hn
    have hpos : 0 < (n₀ - n).toNat := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hneq : n = n₀ - ((k + 1 : ℕ) : ℤ) := by omega
    have h1 : L n = Lall (k + 1) n := by dsimp only [L]; rw [hk]
    have h2 : L (n + 1) = Lall k (n + 1) := hL_eq k (n + 1) (by omega)
    rw [h1, h2]
    change (if n = n₀ - ((k + 1 : ℕ) : ℤ) then stepFn n (Lall k (n + 1)) else Lall k n) = _
    rw [if_pos hneq]
  have hL_fg : ∀ n, (L n).FG := fun n => hLall_fg (n₀ - n).toNat n
  have hL_map : ∀ n, Submodule.map (d n) (L n) = L (n + 1) ⊓ LinearMap.range (d n) := by
    intro n
    by_cases hn : n < n₀
    · rw [hL_lt n hn]
      dsimp only [stepFn]
      rw [dif_pos (hL_fg (n + 1))]
      exact (Classical.choose_spec (exists_fg_step d hfin n (L (n + 1)) (hL_fg (n + 1)))).2.1
    · have : Subsingleton (C (n + 1)) := hbdd (n + 1) (by omega)
      have htop : L (n + 1) = ⊥ := hL_gt (n + 1) (by omega)
      rw [htop, bot_inf_eq]
      rw [Submodule.eq_bot_iff]
      intro y _
      exact Subsingleton.elim y 0
  have hL_sub : ∀ n, Submodule.map (d n) (L n) ≤ L (n + 1) := fun n => by
    rw [hL_map n]; exact inf_le_left
  have hL_surj : ∀ n, ∀ x : LinearMap.ker (d (n + 1)),
      ∃ z ∈ L (n + 1), z ∈ LinearMap.ker (d (n + 1)) ∧ x.1 - z ∈ LinearMap.range (d n) := by
    intro n x
    by_cases hn : n + 1 < n₀
    · have hspec := Classical.choose_spec
        (exists_fg_step d hfin (n + 1) (L (n + 1 + 1)) (hL_fg (n + 1 + 1)))
      rcases hspec.2.2 x with ⟨z, hz, hzker, k, hk, hdiff⟩
      have hkn : k = n := by omega
      subst k
      refine ⟨z, ?_, hzker, hdiff⟩
      rw [hL_lt (n + 1) hn]
      dsimp only [stepFn]
      rw [dif_pos (hL_fg (n + 1 + 1))]
      exact hz
    · by_cases heq : n + 1 = n₀
      · have hL_eq_Z0 : L (n + 1) = heq.symm ▸ Z0 := by
          cases heq
          exact hL_n0
        have hZ0' : ∃ Z : Submodule R (C (n + 1)),
            Z = L (n + 1) ∧ Z ≤ LinearMap.ker (d (n + 1)) ∧
            ∀ y : LinearMap.ker (d (n + 1)), ∃ z ∈ Z, y.1 - z ∈ LinearMap.range (d n) := by
          revert hL_eq_Z0
          cases heq
          intro hL_eq_Z0
          refine ⟨Z0, hL_eq_Z0.symm, hZ0.2.1, fun y => ?_⟩
          rcases hZ0.2.2 y with ⟨z, hz, k, hk, hdiff⟩
          have hkn : k = n := by omega
          subst k
          exact ⟨z, hz, hdiff⟩
        rcases hZ0' with ⟨Z, hZL, hZker, hZsurj⟩
        rcases hZsurj x with ⟨z, hz, hdiff⟩
        exact ⟨z, hZL ▸ hz, hZker hz, hdiff⟩
      · have : Subsingleton (C (n + 1)) := hbdd (n + 1) (by omega)
        refine ⟨0, (L (n + 1)).zero_mem, (LinearMap.ker (d (n + 1))).zero_mem, ?_⟩
        rw [Subsingleton.elim x.1 0, sub_zero]
        exact (LinearMap.range (d n)).zero_mem
  refine ⟨L, hL_sub, subDiff_comp_eq_zero d hd L hL_sub,
    fun n => Module.Finite.iff_fg.mpr (hL_fg n), ?_,
    isCochainMap_subIncl d L hL_sub, subIncl_isQuasiIso d L hL_map hL_sub hL_surj⟩
  intro n hn
  have : Subsingleton (C n) := hbdd n hn
  infer_instance

private lemma coh_finite_of_terms_finite
    {X : ℤ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (dX : ∀ n, X n →ₗ[R] X (n + 1)) (hX : ∀ n, Module.Finite R (X n)) (n : ℤ) :
    Module.Finite R (Coh dX n) := by
  have hker : Module.Finite R (LinearMap.ker (dX (n + 1))) :=
    ((part1_serre_and_cminus R).1 (X (n + 1)) (LinearMap.ker (dX (n + 1))) (hX (n + 1))).1
  exact ((part1_serre_and_cminus R).1 _ _ hker).2

private lemma coh_finite_of_qis
    {W X : ℤ → Type}
    [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
    [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    {dW : ∀ n, W n →ₗ[R] W (n + 1)} {dX : ∀ n, X n →ₗ[R] X (n + 1)}
    {s : ∀ n, W n →ₗ[R] X n} {hs : IsCochainMap dW dX s}
    (hqs : IsQuasiIso dW dX s hs) (hX : ∀ n, Module.Finite R (X n)) (n : ℤ) :
    Module.Finite R (Coh dW n) := by
  have : Module.Finite R (Coh dX n) := coh_finite_of_terms_finite dX hX n
  let e : Coh dW n ≃ₗ[R] Coh dX n := LinearEquiv.ofBijective (inducedCoh s hs n) (hqs n)
  exact Module.Finite.equiv e.symm

end Part2

section Part3

variable {R : Type} [Ring R]

private def truncSub
    {L : ℤ → Type} [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (dL : ∀ n, L n →ₗ[R] L (n + 1)) (m n : ℤ) : Submodule R (L n) :=
  if n ≤ m then ⊤
  else if h : n = m + 1 then h ▸ LinearMap.range (dL m)
  else ⊥

private lemma truncSub_le {L : ℤ → Type} [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (dL : ∀ n, L n →ₗ[R] L (n + 1)) (m n : ℤ) (hn : n ≤ m) :
    truncSub dL m n = ⊤ := by
  simp [truncSub, hn]

private lemma truncSub_succ {L : ℤ → Type} [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (dL : ∀ n, L n →ₗ[R] L (n + 1)) (m : ℤ) :
    truncSub dL m (m + 1) = LinearMap.range (dL m) := by
  have hnot : ¬ (m + 1 ≤ m) := by omega
  simp [truncSub, hnot]

private lemma truncSub_gt {L : ℤ → Type} [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (dL : ∀ n, L n →ₗ[R] L (n + 1)) (m n : ℤ) (hn : m + 1 < n) :
    truncSub dL m n = ⊥ := by
  have h1 : ¬ (n ≤ m) := by omega
  have h2 : n ≠ m + 1 := by omega
  simp [truncSub, h1, h2]

private lemma truncSub_map_le
    {L : ℤ → Type} [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (dL : ∀ n, L n →ₗ[R] L (n + 1)) (hdL : ∀ n, (dL (n + 1)).comp (dL n) = 0) (m : ℤ) :
    ∀ n, Submodule.map (dL n) (truncSub dL m n) ≤ truncSub dL m (n + 1) := by
  intro n
  by_cases h1 : n < m
  · rw [truncSub_le dL m (n + 1) (by omega)]
    exact le_top
  · by_cases h2 : n = m
    · subst h2
      rw [truncSub_le dL n n (le_refl n), truncSub_succ dL n]
      rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    · by_cases h3 : n = m + 1
      · subst h3
        rw [truncSub_succ dL m, truncSub_gt dL m (m + 1 + 1) (by omega)]
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        have h0 := LinearMap.congr_fun (hdL m) x
        simpa using h0
      · rw [truncSub_gt dL m n (by omega), Submodule.map_bot]
        exact bot_le

private lemma truncSub_qis
    {L : ℤ → Type} [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    (dL : ∀ n, L n →ₗ[R] L (n + 1)) (hdL : ∀ n, (dL (n + 1)).comp (dL n) = 0) (m : ℤ)
    (hvan : ∀ n, n + 1 ≤ m → Subsingleton (Coh dL n)) :
    IsQuasiIso dL (quotDiff dL (truncSub dL m) (truncSub_map_le dL hdL m))
      (fun n => (truncSub dL m n).mkQ)
      (isCochainMap_quotMk dL (truncSub dL m) (truncSub_map_le dL hdL m)) := by
  let K := truncSub dL m
  let hK := truncSub_map_le dL hdL m
  intro n
  by_cases h1 : n + 1 ≤ m
  · have : Subsingleton (Coh dL n) := hvan n h1
    have hKtop : K (n + 1) = ⊤ := truncSub_le dL m (n + 1) h1
    have : Subsingleton (L (n + 1) ⧸ K (n + 1)) := by
      rw [hKtop]; infer_instance
    have : Subsingleton (Coh (quotDiff dL K hK) n) := inferInstance
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · have hK2 : K (n + 1 + 1) = ⊥ := truncSub_gt dL m (n + 1 + 1) (by omega)
    have hker_iff : ∀ x : L (n + 1),
        quotDiff dL K hK (n + 1) ((K (n + 1)).mkQ x) = 0 ↔ dL (n + 1) x = 0 := by
      intro x
      change Submodule.Quotient.mk (dL (n + 1) x) = (0 : L (n + 1 + 1) ⧸ K (n + 1 + 1)) ↔
        dL (n + 1) x = 0
      rw [Submodule.Quotient.mk_eq_zero, hK2, Submodule.mem_bot]
    by_cases h2 : n = m
    · subst h2
      have hK0 : K n = ⊤ := truncSub_le dL n n (le_refl n)
      have hK1 : K (n + 1) = LinearMap.range (dL n) := truncSub_succ dL n
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hxker⟩, rfl⟩
        rw [LinearMap.mem_ker] at hq
        have hq' : (⟨(K (n + 1)).mkQ x, by
          rw [LinearMap.mem_ker, hker_iff]; exact hxker⟩ :
            LinearMap.ker (quotDiff dL K hK (n + 1))) ∈
            (LinearMap.range (quotDiff dL K hK n)).comap
              (LinearMap.ker (quotDiff dL K hK (n + 1))).subtype :=
          (Submodule.Quotient.mk_eq_zero _).mp hq
        rcases hq' with ⟨y, hy⟩
        rcases Submodule.Quotient.mk_surjective _ y with ⟨u, rfl⟩
        have hu : (Submodule.Quotient.mk u : L n ⧸ K n) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero, hK0]; trivial
        rw [hu, map_zero] at hy
        have hxK : x ∈ K (n + 1) :=
          (Submodule.Quotient.mk_eq_zero (K (n + 1))).mp (by simpa using hy.symm)
        rw [hK1] at hxK
        exact (Submodule.Quotient.mk_eq_zero _).mpr hxK
      · intro q
        rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨y, hyker⟩, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
        have hxker : x ∈ LinearMap.ker (dL (n + 1)) := by
          rw [LinearMap.mem_ker, ← hker_iff]
          exact LinearMap.mem_ker.mp hyker
        refine ⟨Submodule.Quotient.mk ⟨x, hxker⟩, ?_⟩
        rfl
    · have hK1 : K (n + 1) = ⊥ := truncSub_gt dL m (n + 1) (by omega)
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hxker⟩, rfl⟩
        rw [LinearMap.mem_ker] at hq
        have hq' : (⟨(K (n + 1)).mkQ x, by
          rw [LinearMap.mem_ker, hker_iff]; exact hxker⟩ :
            LinearMap.ker (quotDiff dL K hK (n + 1))) ∈
            (LinearMap.range (quotDiff dL K hK n)).comap
              (LinearMap.ker (quotDiff dL K hK (n + 1))).subtype :=
          (Submodule.Quotient.mk_eq_zero _).mp hq
        rcases hq' with ⟨y, hy⟩
        rcases Submodule.Quotient.mk_surjective _ y with ⟨u, rfl⟩
        have hdiff : dL n u - x ∈ K (n + 1) := (Submodule.Quotient.eq _).mp hy
        rw [hK1, Submodule.mem_bot, sub_eq_zero] at hdiff
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, hdiff⟩
      · intro q
        rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨y, hyker⟩, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
        have hxker : x ∈ LinearMap.ker (dL (n + 1)) := by
          rw [LinearMap.mem_ker, ← hker_iff]
          exact LinearMap.mem_ker.mp hyker
        refine ⟨Submodule.Quotient.mk ⟨x, hxker⟩, ?_⟩
        rfl

private lemma lift_along_truncSub
    {L X : ℤ → Type}
    [∀ n, AddCommGroup (L n)] [∀ n, Module R (L n)]
    [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    {dL : ∀ n, L n →ₗ[R] L (n + 1)} {dX : ∀ n, X n →ₗ[R] X (n + 1)}
    (hdL : ∀ n, (dL (n + 1)).comp (dL n) = 0)
    (m : ℤ) (hX : ∀ n, n ≤ m → Subsingleton (X n))
    (u : ∀ n, L n →ₗ[R] X n) (hu : IsCochainMap dL dX u) :
    ∃ (u' : ∀ n, (L n ⧸ truncSub dL m n) →ₗ[R] X n),
      (∀ n, (u' n).comp (truncSub dL m n).mkQ = u n) ∧
      IsCochainMap (quotDiff dL (truncSub dL m) (truncSub_map_le dL hdL m)) dX u' := by
  have hkill : ∀ n, truncSub dL m n ≤ LinearMap.ker (u n) := by
    intro n x hx
    rw [LinearMap.mem_ker]
    by_cases h1 : n ≤ m
    · have : Subsingleton (X n) := hX n h1
      exact Subsingleton.elim _ _
    · by_cases h2 : n = m + 1
      · subst h2
        rw [truncSub_succ dL m] at hx
        rcases hx with ⟨y, rfl⟩
        have hc := LinearMap.congr_fun (hu m) y
        simp only [LinearMap.comp_apply] at hc
        rw [← hc]
        have : Subsingleton (X m) := hX m (le_refl m)
        rw [Subsingleton.elim (u m y) 0, map_zero]
      · rw [truncSub_gt dL m n (by omega), Submodule.mem_bot] at hx
        rw [hx, map_zero]
  refine ⟨fun n => (truncSub dL m n).liftQ (u n) (hkill n),
    fun n => Submodule.liftQ_mkQ _ _ _, ?_⟩
  intro n
  apply Submodule.linearMap_qext
  ext x
  have hc := LinearMap.congr_fun (hu n) x
  simpa [quotDiff] using hc

end Part3

section Part4

variable {R : Type} [Ring R]

private lemma part4_step
    (P : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop)
    (hP : IsSerreAndCPlus R P)
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (hd : ∀ n, (d (n + 1)).comp (d n) = 0)
    (hcoh : ∀ n, P (Coh d n))
    (n : ℤ) (Kn : Submodule R (C n)) (hPKn : P (C n ⧸ Kn)) :
    ∃ Knext : Submodule R (C (n + 1)),
      Submodule.map (d n) Kn ≤ Knext ∧
      Knext ⊓ LinearMap.ker (d (n + 1)) = Submodule.map (d n) Kn ∧
      P (C (n + 1) ⧸ Knext) := by
  rcases hP with ⟨_, hEquiv, _, hQuot, hExt, hCPlus⟩
  let Z : Submodule R (C (n + 1)) := LinearMap.ker (d (n + 1))
  let B : Submodule R (C (n + 1)) := Submodule.map (d n) Kn
  have hBZ : B ≤ Z := by
    rintro _ ⟨x, _, rfl⟩
    have h0 := LinearMap.congr_fun (hd n) x
    simpa [Z] using h0
  have hRZ : LinearMap.range (d n) ≤ Z := by
    rintro _ ⟨x, rfl⟩
    have h0 := LinearMap.congr_fun (hd n) x
    simpa [Z] using h0
  let Bz : Submodule R Z := B.comap Z.subtype
  let Rz : Submodule R Z := (LinearMap.range (d n)).comap Z.subtype
  have hBzRz : Bz ≤ Rz := by
    intro ⟨y, hyZ⟩ hyB
    rcases hyB with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  let Nsub : Submodule R (Z ⧸ Bz) := Rz.map Bz.mkQ
  have hPNsub : P Nsub := by
    let φ : (C n ⧸ Kn) →ₗ[R] Nsub :=
      Submodule.liftQ Kn
        (LinearMap.codRestrict Nsub
          (Bz.mkQ.comp ((d n).codRestrict Z (fun x => hRZ ⟨x, rfl⟩)))
          (fun x => ⟨⟨d n x, hRZ ⟨x, rfl⟩⟩, ⟨x, rfl⟩, rfl⟩))
        (by
          intro x hx
          rw [LinearMap.mem_ker]
          ext
          change Submodule.Quotient.mk ⟨d n x, hRZ ⟨x, rfl⟩⟩ = (0 : Z ⧸ Bz)
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨x, hx, rfl⟩)
    have hφsurj : Function.Surjective φ := by
      rintro ⟨q, ⟨⟨y, hyZ⟩, ⟨x, hxy⟩, rfl⟩⟩
      refine ⟨Kn.mkQ x, ?_⟩
      ext
      change Bz.mkQ ⟨d n x, hRZ ⟨x, rfl⟩⟩ = Bz.mkQ ⟨y, hyZ⟩
      congr 1
      ext
      exact hxy
    let e : ((C n ⧸ Kn) ⧸ LinearMap.ker φ) ≃ₗ[R] Nsub :=
      LinearMap.quotKerEquivOfSurjective φ hφsurj
    exact hEquiv _ _ e (hQuot _ (LinearMap.ker φ) hPKn)
  have hPQ : P ((Z ⧸ Bz) ⧸ Nsub) := by
    let e : ((Z ⧸ Bz) ⧸ Nsub) ≃ₗ[R] Coh d n :=
      Submodule.quotientQuotientEquivQuotient Bz Rz hBzRz
    exact hEquiv _ _ e.symm (hcoh n)
  have hPZB : P (Z ⧸ Bz) := hExt (Z ⧸ Bz) Nsub hPNsub hPQ
  exact hCPlus (C (n + 1)) Z B hBZ hPZB

private lemma part4_step_at
    (P : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop)
    (hP : IsSerreAndCPlus R P)
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (hd : ∀ n, (d (n + 1)).comp (d n) = 0)
    (hcoh : ∀ n, P (Coh d n))
    (m : ℤ) (Kprev : Submodule R (C (m - 1))) (hPK : P (C (m - 1) ⧸ Kprev)) :
    ∃ Km : Submodule R (C m),
      P (C m ⧸ Km) ∧
      ∀ (k : ℤ) (hk1 : k + 1 = m) (hk2 : m - 1 = k),
        Submodule.map (d k) (hk2 ▸ Kprev) ≤ (hk1.symm ▸ Km) ∧
        (hk1.symm ▸ Km) ⊓ LinearMap.ker (d (k + 1)) = Submodule.map (d k) (hk2 ▸ Kprev) := by
  have h : (m - 1) + 1 = m := sub_add_cancel m 1
  revert Kprev hPK
  generalize m - 1 = k0 at h ⊢
  subst h
  intro Kprev hPK
  rcases part4_step P hP d hd hcoh k0 Kprev hPK with ⟨Km, hmap, hinter, hPKm⟩
  refine ⟨Km, hPKm, fun k hk1 hk2 => ?_⟩
  cases hk2
  exact ⟨hmap, hinter⟩

private lemma quotMk_isQuasiIso
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (hd : ∀ n, (d (n + 1)).comp (d n) = 0)
    (K : ∀ n, Submodule R (C n))
    (hKmap : ∀ n, Submodule.map (d n) (K n) ≤ K (n + 1))
    (hKinter : ∀ n, K (n + 1) ⊓ LinearMap.ker (d (n + 1)) = Submodule.map (d n) (K n)) :
    IsQuasiIso d (quotDiff d K hKmap) (fun n => (K n).mkQ)
      (isCochainMap_quotMk d K hKmap) := by
  intro n
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hxker⟩, rfl⟩
    rw [LinearMap.mem_ker] at hq
    have hq' : (⟨(K (n + 1)).mkQ x, by
      change (K (n + 1 + 1)).mkQ (d (n + 1) x) = 0
      rw [LinearMap.mem_ker.mp hxker, map_zero]⟩ :
        LinearMap.ker (quotDiff d K hKmap (n + 1))) ∈
        (LinearMap.range (quotDiff d K hKmap n)).comap
          (LinearMap.ker (quotDiff d K hKmap (n + 1))).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp hq
    rcases hq' with ⟨y, hy⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨u, rfl⟩
    have hdiff : d n u - x ∈ K (n + 1) := (Submodule.Quotient.eq _).mp hy
    have hdiff_ker : d n u - x ∈ LinearMap.ker (d (n + 1)) := by
      rw [LinearMap.mem_ker, map_sub, LinearMap.mem_ker.mp hxker, sub_zero]
      have h0 := LinearMap.congr_fun (hd n) u
      simpa using h0
    have hdiff_map : d n u - x ∈ Submodule.map (d n) (K n) := by
      rw [← hKinter n]
      exact ⟨hdiff, hdiff_ker⟩
    rcases hdiff_map with ⟨v, _, hv⟩
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨u - v, ?_⟩
    rw [map_sub, hv, sub_sub_cancel]
    rfl
  · intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨y, hyker⟩, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
    have hdxK : d (n + 1) x ∈ K (n + 1 + 1) :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hyker)
    have hdxKer : d (n + 1) x ∈ LinearMap.ker (d (n + 1 + 1)) := by
      have h0 := LinearMap.congr_fun (hd (n + 1)) x
      simpa using h0
    have hdxMap : d (n + 1) x ∈ Submodule.map (d (n + 1)) (K (n + 1)) := by
      rw [← hKinter (n + 1)]
      exact ⟨hdxK, hdxKer⟩
    rcases hdxMap with ⟨k, hk, hdk⟩
    have hxk_ker : x - k ∈ LinearMap.ker (d (n + 1)) := by
      rw [LinearMap.mem_ker, map_sub, hdk, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨x - k, hxk_ker⟩, ?_⟩
    change Submodule.Quotient.mk
        (⟨(K (n + 1)).mkQ (x - k), by
          change (K (n + 1 + 1)).mkQ (d (n + 1) (x - k)) = 0
          rw [LinearMap.mem_ker.mp hxk_ker, map_zero]⟩ :
            LinearMap.ker (quotDiff d K hKmap (n + 1))) =
      Submodule.Quotient.mk
        (⟨(K (n + 1)).mkQ x, hyker⟩ : LinearMap.ker (quotDiff d K hKmap (n + 1)))
    congr 1
    ext
    symm
    exact (Submodule.Quotient.eq _).mpr (by simpa using hk)

private lemma part4_ess_surj
    (P : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop)
    (hP : IsSerreAndCPlus R P)
    {C : ℤ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)) (hd : ∀ n, (d (n + 1)).comp (d n) = 0)
    (n₀ : ℤ) (hbdd : ∀ n, n < n₀ → Subsingleton (C n))
    (hcoh : ∀ n, P (Coh d n)) :
    ∃ (K : ∀ n, Submodule R (C n))
      (hK : ∀ n, Submodule.map (d n) (K n) ≤ K (n + 1)),
      (∀ n, (quotDiff d K hK (n + 1)).comp (quotDiff d K hK n) = 0) ∧
      (∀ n, P (C n ⧸ K n)) ∧
      (∀ n, n < n₀ → Subsingleton (C n ⧸ K n)) ∧
      ∃ (hπ : IsCochainMap d (quotDiff d K hK) (fun n => (K n).mkQ)),
        IsQuasiIso d (quotDiff d K hK) (fun n => (K n).mkQ) hπ := by
  classical
  have hZero := hP.1
  let stepFnAt : ∀ (m : ℤ), Submodule R (C (m - 1)) → Submodule R (C m) := fun m Kprev =>
    if h : P (C (m - 1) ⧸ Kprev) then
      Classical.choose (part4_step_at P hP d hd hcoh m Kprev h)
    else ⊥
  let Kall : ℕ → ∀ n : ℤ, Submodule R (C n) := Nat.rec
    (fun _ => ⊥)
    (fun k prev n =>
      if n = n₀ + (k : ℤ) then stepFnAt n (prev (n - 1)) else prev n)
  have hKall_stable : ∀ (k : ℕ) (n : ℤ), n < n₀ + (k : ℤ) → Kall (k + 1) n = Kall k n := by
    intro k n hkn
    change (if n = n₀ + (k : ℤ) then stepFnAt n (Kall k (n - 1)) else Kall k n) = Kall k n
    rw [if_neg (by omega)]
  have hKall_mono : ∀ (k₁ k₂ : ℕ) (n : ℤ), k₁ ≤ k₂ → n < n₀ + (k₁ : ℤ) → Kall k₂ n = Kall k₁ n := by
    intro k₁ k₂ n hle hkn
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      have hm' : (k₁ : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
      rw [hKall_stable m n (by omega), ih]
  have hKall_P : ∀ (k : ℕ) (n : ℤ), n < n₀ + (k : ℤ) →
      @P (C n ⧸ Kall k n) (Submodule.Quotient.addCommGroup _) (Submodule.Quotient.module _) := by
    intro k
    induction k with
    | zero =>
      intro n hn
      have hsub : Subsingleton (C n) := hbdd n (by omega)
      exact @hZero (C n ⧸ Kall 0 n) (Submodule.Quotient.addCommGroup _)
        (Submodule.Quotient.module _) (Subsingleton.intro fun a b => by
        rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
        rw [hsub.elim x y])
    | succ k ih =>
      intro n hn
      by_cases h : n = n₀ + (k : ℤ)
      · have hPk : @P (C (n - 1) ⧸ Kall k (n - 1))
            (Submodule.Quotient.addCommGroup _) (Submodule.Quotient.module _) := ih (n - 1) (by omega)
        have hstep : @P (C n ⧸ stepFnAt n (Kall k (n - 1)))
            (Submodule.Quotient.addCommGroup _) (Submodule.Quotient.module _) := by
          have hdef : stepFnAt n (Kall k (n - 1)) =
              Classical.choose (part4_step_at P hP d hd hcoh n (Kall k (n - 1)) hPk) := by
            dsimp only [stepFnAt]
            exact dif_pos hPk
          exact hP.2.1 _ _ (Submodule.quotEquivOfEq (stepFnAt n (Kall k (n - 1)))
            (Classical.choose (part4_step_at P hP d hd hcoh n (Kall k (n - 1)) hPk)) hdef).symm
            (Classical.choose_spec (part4_step_at P hP d hd hcoh n (Kall k (n - 1)) hPk)).1
        have hEq : Kall (k + 1) n = stepFnAt n (Kall k (n - 1)) := by
          change (if n = n₀ + (k : ℤ) then stepFnAt n (Kall k (n - 1)) else Kall k n) = _
          rw [if_pos h]
        exact hP.2.1 _ _
          (Submodule.quotEquivOfEq (Kall (k + 1) n) (stepFnAt n (Kall k (n - 1))) hEq).symm hstep
      · have hEq : Kall (k + 1) n = Kall k n := by
          change (if n = n₀ + (k : ℤ) then stepFnAt n (Kall k (n - 1)) else Kall k n) = _
          rw [if_neg h]
        have htr : ∀ {K₁ K₂ : Submodule R (C n)}, K₁ = K₂ →
            @P (C n ⧸ K₁) (Submodule.Quotient.addCommGroup _) (Submodule.Quotient.module _) →
            @P (C n ⧸ K₂) (Submodule.Quotient.addCommGroup _) (Submodule.Quotient.module _) := by
          rintro K₁ K₂ rfl h1; exact h1
        exact htr hEq.symm (ih n (by omega))
  let K : ∀ n : ℤ, Submodule R (C n) := fun n => Kall (n - n₀ + 1).toNat n
  have hK_eq : ∀ (k : ℕ) (n : ℤ), n < n₀ + (k : ℤ) → K n = Kall k n := by
    intro k n hkn
    dsimp only [K]
    have hle : (n - n₀ + 1).toNat ≤ k := by omega
    exact (hKall_mono (n - n₀ + 1).toNat k n hle (by omega)).symm
  have hKP : ∀ n, @P (C n ⧸ K n) (Submodule.Quotient.addCommGroup _)
      (Submodule.Quotient.module _) := fun n =>
    hKall_P (n - n₀ + 1).toNat n (by omega)
  have hK_ge : ∀ m, n₀ ≤ m → K m = stepFnAt m (K (m - 1)) := by
    intro m hm
    set k : ℕ := (m - n₀).toNat
    have h1 : K m = Kall (k + 1) m := hK_eq (k + 1) m (by omega)
    have h2 : K (m - 1) = Kall k (m - 1) := hK_eq k (m - 1) (by omega)
    rw [h1, h2]
    change (if m = n₀ + (k : ℤ) then stepFnAt m (Kall k (m - 1)) else Kall k m) = _
    rw [if_pos (by omega)]
  have hK_step_spec : ∀ n,
      Submodule.map (d n) (K n) ≤ K (n + 1) ∧
      K (n + 1) ⊓ LinearMap.ker (d (n + 1)) = Submodule.map (d n) (K n) := by
    intro n
    by_cases h1 : n + 1 < n₀
    · have : Subsingleton (C (n + 1)) := hbdd (n + 1) h1
      refine ⟨?_, ?_⟩
      · intro y _; exact Subsingleton.elim y 0 ▸ (K (n + 1)).zero_mem
      · apply le_antisymm
        · intro y _; exact Subsingleton.elim y 0 ▸ (Submodule.map (d n) (K n)).zero_mem
        · intro y _; exact Subsingleton.elim y 0 ▸ (K (n + 1) ⊓ LinearMap.ker (d (n + 1))).zero_mem
    · have hge : n₀ ≤ n + 1 := by omega
      have hKn1 : K (n + 1) = stepFnAt (n + 1) (K ((n + 1) - 1)) := hK_ge (n + 1) hge
      have hPprev : @P (C ((n + 1) - 1) ⧸ K ((n + 1) - 1))
          (Submodule.Quotient.addCommGroup _) (Submodule.Quotient.module _) := hKP ((n + 1) - 1)
      have hsub : (n + 1) - 1 = n := by omega
      have hspec := (Classical.choose_spec
        (part4_step_at P hP d hd hcoh (n + 1) (K ((n + 1) - 1)) hPprev)).2 n rfl hsub
      have hchoose : Classical.choose
          (part4_step_at P hP d hd hcoh (n + 1) (K ((n + 1) - 1)) hPprev) = K (n + 1) := by
        rw [hKn1]
        dsimp only [stepFnAt]
        rw [dif_pos hPprev]
      rw [hchoose] at hspec
      have hKsub : hsub ▸ K ((n + 1) - 1) = K n := by
        generalize (n + 1) - 1 = m at hsub ⊢
        subst hsub
        rfl
      simpa [hKsub] using hspec
  have hKmap : ∀ n, Submodule.map (d n) (K n) ≤ K (n + 1) := fun n => (hK_step_spec n).1
  have hKinter : ∀ n, K (n + 1) ⊓ LinearMap.ker (d (n + 1)) = Submodule.map (d n) (K n) :=
    fun n => (hK_step_spec n).2
  refine ⟨K, hKmap, quotDiff_comp_eq_zero d hd K hKmap, hKP, ?_,
    isCochainMap_quotMk d K hKmap, quotMk_isQuasiIso d hd K hKmap hKinter⟩
  intro n hn
  have hsub : Subsingleton (C n) := hbdd n hn
  exact Subsingleton.intro fun a b => by
    rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
    rw [hsub.elim x y]

end Part4

end OMA.P_mo_296437

open OMA.S_mo_296437 OMA.P_mo_296437 in
theorem OMA.solution : type_of% @OMA.S_mo_296437.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro R _ _
    exact part1_serre_and_cminus R
  · -- Part 2
    intro R _ _
    refine ⟨?_, ?_, ?_⟩
    · intro C _ _ d hd n₀ hbdd hfin
      exact part2_ess_surj d hd n₀ hbdd hfin
    · intro X Y W _ _ _ _ _ _ dX dY dW hdW n₀ hX hW s hs f hf hqs
      have hWcoh : ∀ n, Module.Finite R (Coh dW n) := coh_finite_of_qis hqs hX
      rcases part2_ess_surj dW hdW n₀ hW hWcoh with ⟨L, hL, hdL, hLfin, hLbdd, hι, hqι⟩
      refine ⟨L, hL, hdL, hLfin, hLbdd, hι, isCochainMap_comp hι hs, isCochainMap_comp hι hf,
        hqι, isQuasiIso_comp hι hs hqι hqs⟩
    · intro X Y W _ _ _ _ _ _ dX dY dW hdW n₀ hX hW f₁ f₂ s hs hqs hhtpy
      have hWcoh : ∀ n, Module.Finite R (Coh dW n) := coh_finite_of_qis hqs hX
      rcases part2_ess_surj dW hdW n₀ hW hWcoh with ⟨L, hL, hdL, hLfin, hLbdd, hι, hqι⟩
      refine ⟨L, hL, hdL, hLfin, hLbdd, isCochainMap_comp hι hs,
        isQuasiIso_comp hι hs hqι hqs, ?_⟩
      have hcomp := chainHomotopic_comp_right hι hhtpy
      simpa [LinearMap.comp_assoc] using hcomp
  · -- Part 3
    intro R _ _
    refine ⟨?_, ?_⟩
    · intro C _ _ d hd m n₀ hbdd hvan hfin
      rcases part2_ess_surj d hd n₀ hbdd hfin with ⟨L, hL, hdL, hLfin, hLbdd, hι, hqι⟩
      let dL := subDiff d L hL
      let K := truncSub dL m
      have hK := truncSub_map_le dL hdL m
      have hLvan : ∀ n, n + 1 ≤ m → Subsingleton (Coh dL n) := by
        intro n hn
        have : Subsingleton (Coh d n) := hvan n hn
        exact Function.Injective.subsingleton (hqι n).1
      refine ⟨L, hL, K, hK, quotDiff_comp_eq_zero dL hdL K hK, hLfin, ?_, ?_, hι,
        isCochainMap_quotMk dL K hK, hqι, truncSub_qis dL hdL m hLvan⟩
      · intro n
        have : Module.Finite R (L n) := hLfin n
        exact Module.Finite.of_surjective (K n).mkQ (K n).mkQ_surjective
      · intro n hn
        rcases hn with hle | hgt
        · have htop : K n = ⊤ := truncSub_le dL m n hle
          rw [htop]
          infer_instance
        · have : Subsingleton (L n) := hLbdd n hgt
          infer_instance
    · intro X Y W _ _ _ _ _ _ dX dY dW hdW m n₀ hX hXbdd hYbdd hWbdd s hs f₁ f₂ g hg hqs
      have hWcoh : ∀ n, Module.Finite R (Coh dW n) := coh_finite_of_qis hqs hX
      rcases part2_ess_surj dW hdW n₀ hWbdd hWcoh with ⟨L, hL, hdL, hLfin, hLbdd, hι, hqι⟩
      let dL := subDiff dW L hL
      let K := truncSub dL m
      have hK := truncSub_map_le dL hdL m
      have hLvan : ∀ n, n + 1 ≤ m → Subsingleton (Coh dL n) := by
        intro n hn
        have : Subsingleton (X (n + 1)) := hXbdd (n + 1) hn
        have : Subsingleton (Coh dX n) := inferInstance
        have : Subsingleton (Coh dW n) := Function.Injective.subsingleton (hqs n).1
        exact Function.Injective.subsingleton (hqι n).1
      have hπ : IsCochainMap dL (quotDiff dL K hK) (fun n => (K n).mkQ) :=
        isCochainMap_quotMk dL K hK
      have hqπ : IsQuasiIso dL (quotDiff dL K hK) (fun n => (K n).mkQ) hπ :=
        truncSub_qis dL hdL m hLvan
      rcases lift_along_truncSub hdL m hXbdd (fun n => (s n).comp (L n).subtype)
        (isCochainMap_comp hι hs) with ⟨s', hs'_eq, hs'_cm⟩
      rcases lift_along_truncSub hdL m hYbdd (fun n => (g n).comp (L n).subtype)
        (isCochainMap_comp hι hg) with ⟨g', hg'_eq, hg'_cm⟩
      refine ⟨L, hL, K, hK, quotDiff_comp_eq_zero dL hdL K hK, ?_, ?_,
        s', g', hs'_cm, hg'_cm, ?_, hs'_eq, hg'_eq, ?_⟩
      · intro n
        have : Module.Finite R (L n) := hLfin n
        exact Module.Finite.of_surjective (K n).mkQ (K n).mkQ_surjective
      · intro n hn
        rcases hn with hle | hgt
        · have htop : K n = ⊤ := truncSub_le dL m n hle
          rw [htop]
          infer_instance
        · have : Subsingleton (L n) := hLbdd n hgt
          infer_instance
      · intro n
        have hcomp_qis : IsQuasiIso dL dX (fun k => (s k).comp (L k).subtype)
            (isCochainMap_comp hι hs) := isQuasiIso_comp hι hs hqι hqs
        have heq_ind : inducedCoh (fun k => (s' k).comp (K k).mkQ)
            (isCochainMap_comp hπ hs'_cm) n =
            inducedCoh (fun k => (s k).comp (L k).subtype) (isCochainMap_comp hι hs) n :=
          inducedCoh_congr _ _ hs'_eq n
        rw [inducedCoh_comp hπ hs'_cm n] at heq_ind
        have hbij_comp : Function.Bijective ((inducedCoh s' hs'_cm n).comp (inducedCoh _ hπ n)) := by
          rw [heq_ind]
          exact hcomp_qis n
        have hbij_π := hqπ n
        constructor
        · intro a b hab
          rcases hbij_π.2 a with ⟨a', rfl⟩
          rcases hbij_π.2 b with ⟨b', rfl⟩
          exact congrArg (inducedCoh _ hπ n) (hbij_comp.1 hab)
        · intro y
          rcases hbij_comp.2 y with ⟨a', ha'⟩
          exact ⟨inducedCoh _ hπ n a', ha'⟩
      · intro hhtpy
        rcases chainHomotopic_comp_right hι hhtpy with ⟨h, hh⟩
        have hkill_h : ∀ n, K (n + 1) ≤ LinearMap.ker (h n) := by
          intro n x hx
          rw [LinearMap.mem_ker]
          by_cases h1 : n ≤ m
          · have : Subsingleton (Y n) := hYbdd n h1
            exact Subsingleton.elim _ _
          · change x ∈ truncSub dL m (n + 1) at hx
            rw [truncSub_gt dL m (n + 1) (by omega), Submodule.mem_bot] at hx
            rw [hx, map_zero]
        refine ⟨fun n => (K (n + 1)).liftQ (h n) (hkill_h n), fun n => ?_⟩
        apply Submodule.linearMap_qext
        ext x
        have h1 := LinearMap.congr_fun (hh n) x
        have hs1 := LinearMap.congr_fun (hs'_eq (n + 1)) x
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply] at h1 hs1 ⊢
        dsimp only [K, dL]
        rw [hs1]
        simpa [quotDiff] using h1
  · -- Part 4
    intro R _ P hP
    refine ⟨?_, ?_⟩
    · intro C _ _ d hd n₀ hbdd hcoh
      exact part4_ess_surj P hP d hd n₀ hbdd hcoh
    · intro X Y W _ _ _ _ _ _ dX dY dW hdW n₀ hY hW s hs f₁ f₂ g hg hqs
      have hWcoh : ∀ n, P (Coh dW n) := by
        intro n
        have hPker : P (LinearMap.ker (dY (n + 1))) := hP.2.2.1 _ _ (hY (n + 1))
        have hPYcoh : P (Coh dY n) := hP.2.2.2.1 _ _ hPker
        let e : Coh dY n ≃ₗ[R] Coh dW n := LinearEquiv.ofBijective (inducedCoh s hs n) (hqs n)
        exact hP.2.1 _ _ e hPYcoh
      rcases part4_ess_surj P hP dW hdW n₀ hW hWcoh with ⟨K, hK, hdK, hKP, hKbdd, hπ, hqπ⟩
      refine ⟨K, hK, hdK, hKP, hKbdd, hπ, isCochainMap_comp hs hπ, isCochainMap_comp hg hπ,
        hqπ, isQuasiIso_comp hs hπ hqs hqπ, ?_⟩
      intro hhtpy
      have hcomp := chainHomotopic_comp_left hπ hhtpy
      simpa [LinearMap.comp_assoc] using hcomp
