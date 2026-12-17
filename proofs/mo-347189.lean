import OMAStatements.S_mo_347189
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Complete Proof for MO 347189

We prove all three parts of `OMA.S_mo_347189.main`:
1. Descent of the dgla bracket to homology `Homology d` and invariance of `HomologyAbelian`
   under arbitrary finite zig-zags of dgla quasi-isomorphisms.
2. Exact characterization of zero-differential `H`-space dglas (`ZigZagAbelian 0 br ↔ br = 0`),
   application to `posLoopDGLA 𝔤 = 𝔤[-1] ⊕ 𝔤[-2] ⊕ ⋯`, and explicit obstruction for `𝔰𝔩₂(ℚ)`.
3. Contractible non-abelian cone dgla `C(𝔤)` (acyclic, hence zig-zag quasi-isomorphic to `0`,
   yet `coneBracket (𝔰𝔩₂(ℚ)) ≠ 0`) and the Chevalley–Eilenberg dual differential criterion.
-/

namespace OMA.P_mo_347189

open OMA.S_mo_347189

/-! ### Section 1: Part 1 — Homology Bracket & Zig-Zag Quasi-Isomorphism Invariance -/

private theorem br_mem_ker {L : Type} [AddCommGroup L] [Module ℚ L]
    {d σ : L →ₗ[ℚ] L} {br : L →ₗ[ℚ] L →ₗ[ℚ] L} (hdgla : IsDGLA d σ br)
    {x y : L} (hx : d x = 0) (hy : d y = 0) : d (br x y) = 0 := by
  have h := hdgla.2.2.2 x y
  rw [hx, hy, map_zero, LinearMap.zero_apply, map_zero, add_zero] at h
  exact h

private theorem br_mem_range_left {L : Type} [AddCommGroup L] [Module ℚ L]
    {d σ : L →ₗ[ℚ] L} {br : L →ₗ[ℚ] L →ₗ[ℚ] L} (hdgla : IsDGLA d σ br)
    {x y : L} (hx : x ∈ LinearMap.range d) (hy : d y = 0) : br x y ∈ LinearMap.range d := by
  rcases hx with ⟨u, rfl⟩
  refine ⟨br u y, ?_⟩
  have h := hdgla.2.2.2 u y
  rw [hy, map_zero, add_zero] at h
  exact h

private theorem br_mem_range_right {L : Type} [AddCommGroup L] [Module ℚ L]
    {d σ : L →ₗ[ℚ] L} {br : L →ₗ[ℚ] L →ₗ[ℚ] L} (hdgla : IsDGLA d σ br)
    {x y : L} (hx : d x = 0) (hy : y ∈ LinearMap.range d) : br x y ∈ LinearMap.range d := by
  rcases hy with ⟨v, rfl⟩
  refine ⟨br (σ x) v, ?_⟩
  have hds : d (σ x) = 0 := by
    have h1 := hdgla.2.2.1 x
    rw [hx, map_zero] at h1
    exact neg_eq_zero.mp h1.symm
  have h := hdgla.2.2.2 (σ x) v
  rw [hds, map_zero, LinearMap.zero_apply, zero_add, hdgla.2.1 x] at h
  exact h

private theorem part1a_homology_bracket :
    ∀ (L : Type) [AddCommGroup L] [Module ℚ L] (d σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L)
      (hdgla : IsDGLA d σ br),
    ∃ hbr : Homology d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d,
      ∀ (x y : LinearMap.ker d),
        hbr (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
          Submodule.Quotient.mk ⟨br x.1 y.1, by
            rw [LinearMap.mem_ker]
            have hleib := hdgla.2.2.2 x.1 y.1
            rw [LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, map_zero, LinearMap.zero_apply,
              map_zero, add_zero] at hleib
            exact hleib⟩ := by
  intro L _ _ d σ br hdgla
  let B : Submodule ℚ (LinearMap.ker d) := (LinearMap.range d).comap (LinearMap.ker d).subtype
  let inner (x : LinearMap.ker d) : Homology d →ₗ[ℚ] Homology d :=
    Submodule.liftQ B
      ((Submodule.mkQ B).comp
        ({ toFun := fun y => ⟨br x.1 y.1, LinearMap.mem_ker.mpr (br_mem_ker hdgla (LinearMap.mem_ker.mp x.2) (LinearMap.mem_ker.mp y.2))⟩
           map_add' := fun y₁ y₂ => by ext; exact map_add (br x.1) y₁.1 y₂.1
           map_smul' := fun c y => by ext; exact map_smul (br x.1) c y.1 } : LinearMap.ker d →ₗ[ℚ] LinearMap.ker d))
      (by
        rintro y hy
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk (p := B)
          (⟨br x.1 y.1, LinearMap.mem_ker.mpr (br_mem_ker hdgla (LinearMap.mem_ker.mp x.2) (LinearMap.mem_ker.mp y.2))⟩ : LinearMap.ker d) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact br_mem_range_right hdgla (LinearMap.mem_ker.mp x.2) hy)
  let outer : LinearMap.ker d →ₗ[ℚ] (Homology d →ₗ[ℚ] Homology d) :=
    { toFun := inner
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on _ q fun y => ?_
        change Submodule.Quotient.mk (p := B) (⟨br (x₁.1 + x₂.1) y.1, _⟩ : LinearMap.ker d) =
          Submodule.Quotient.mk (p := B) (⟨br x₁.1 y.1, _⟩ : LinearMap.ker d) +
          Submodule.Quotient.mk (p := B) (⟨br x₂.1 y.1, _⟩ : LinearMap.ker d)
        rw [← Submodule.Quotient.mk_add]
        congr 1
        ext
        change br (x₁.1 + x₂.1) y.1 = br x₁.1 y.1 + br x₂.1 y.1
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun c x => by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on _ q fun y => ?_
        change Submodule.Quotient.mk (p := B) (⟨br (c • x.1) y.1, _⟩ : LinearMap.ker d) =
          c • Submodule.Quotient.mk (p := B) (⟨br x.1 y.1, _⟩ : LinearMap.ker d)
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        ext
        exact congr_fun (congr_arg DFunLike.coe (map_smul br c x.1)) y.1 }
  let hbr : Homology d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d :=
    Submodule.liftQ B outer (by
      intro x hx
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro q
      refine Submodule.Quotient.induction_on _ q fun y => ?_
      change Submodule.Quotient.mk (p := B) (⟨br x.1 y.1, _⟩ : LinearMap.ker d) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact br_mem_range_left hdgla hx (LinearMap.mem_ker.mp y.2))
  exact ⟨hbr, fun x y => rfl⟩

private theorem homologyAbelian_iff_of_quasiIso
    {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁] [AddCommGroup L₂] [Module ℚ L₂]
    {d₁ σ₁ : L₁ →ₗ[ℚ] L₁} {br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁}
    {d₂ σ₂ : L₂ →ₗ[ℚ] L₂} {br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂}
    (hdgla₁ : IsDGLA d₁ σ₁ br₁) (hdgla₂ : IsDGLA d₂ σ₂ br₂)
    {f : L₁ →ₗ[ℚ] L₂} (hq : IsQuasiIso d₁ br₁ d₂ br₂ f) :
    HomologyAbelian d₁ br₁ ↔ HomologyAbelian d₂ br₂ := by
  rcases hq with ⟨hmor, hbij⟩
  constructor
  · intro hab₁ y₁ y₂ hy₁ hy₂
    obtain ⟨q₁, hq₁⟩ := hbij.2 (Submodule.Quotient.mk ⟨y₁, LinearMap.mem_ker.mpr hy₁⟩)
    obtain ⟨q₂, hq₂⟩ := hbij.2 (Submodule.Quotient.mk ⟨y₂, LinearMap.mem_ker.mpr hy₂⟩)
    refine Submodule.Quotient.induction_on _ q₁ (fun x₁ hx₁ => ?_) hq₁
    refine Submodule.Quotient.induction_on _ q₂ (fun x₂ hx₂ => ?_) hq₂
    have hdiff₁ : f x₁.1 - y₁ ∈ LinearMap.range d₂ := by
      have h0 : Submodule.Quotient.mk (p := (LinearMap.range d₂).comap (LinearMap.ker d₂).subtype)
          (⟨f x₁.1, by rw [LinearMap.mem_ker, hmor.1, LinearMap.mem_ker.mp x₁.2, map_zero]⟩ -
           ⟨y₁, LinearMap.mem_ker.mpr hy₁⟩) = 0 := by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hx₁
      exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range d₂).comap (LinearMap.ker d₂).subtype)).mp h0
    have hdiff₂ : f x₂.1 - y₂ ∈ LinearMap.range d₂ := by
      have h0 : Submodule.Quotient.mk (p := (LinearMap.range d₂).comap (LinearMap.ker d₂).subtype)
          (⟨f x₂.1, by rw [LinearMap.mem_ker, hmor.1, LinearMap.mem_ker.mp x₂.2, map_zero]⟩ -
           ⟨y₂, LinearMap.mem_ker.mpr hy₂⟩) = 0 := by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hx₂
      exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range d₂).comap (LinearMap.ker d₂).subtype)).mp h0
    have hfx₁ : d₂ (f x₁.1) = 0 := by rw [hmor.1, LinearMap.mem_ker.mp x₁.2, map_zero]
    have hbr_fx : br₂ (f x₁.1) (f x₂.1) ∈ LinearMap.range d₂ := by
      rw [← hmor.2]
      rcases hab₁ x₁.1 x₂.1 (LinearMap.mem_ker.mp x₁.2) (LinearMap.mem_ker.mp x₂.2) with ⟨w, hw⟩
      refine ⟨f w, ?_⟩
      rw [hmor.1, hw]
    have h1 : br₂ (f x₁.1) (f x₂.1 - y₂) ∈ LinearMap.range d₂ :=
      br_mem_range_right hdgla₂ hfx₁ hdiff₂
    have h2 : br₂ (f x₁.1 - y₁) y₂ ∈ LinearMap.range d₂ :=
      br_mem_range_left hdgla₂ hdiff₁ hy₂
    have hcomb : br₂ y₁ y₂ = br₂ (f x₁.1) (f x₂.1) - br₂ (f x₁.1) (f x₂.1 - y₂) - br₂ (f x₁.1 - y₁) y₂ := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [hcomb]
    exact (LinearMap.range d₂).sub_mem ((LinearMap.range d₂).sub_mem hbr_fx h1) h2
  · intro hab₂ x₁ x₂ hx₁ hx₂
    have hker : d₁ (br₁ x₁ x₂) = 0 := br_mem_ker hdgla₁ hx₁ hx₂
    have hfx₁ : d₂ (f x₁) = 0 := by rw [hmor.1, hx₁, map_zero]
    have hfx₂ : d₂ (f x₂) = 0 := by rw [hmor.1, hx₂, map_zero]
    have hmem₂ : f (br₁ x₁ x₂) ∈ LinearMap.range d₂ := by
      rw [hmor.2]
      exact hab₂ (f x₁) (f x₂) hfx₁ hfx₂
    have himg0 : inducedHomology f hmor.1
        (Submodule.Quotient.mk ⟨br₁ x₁ x₂, LinearMap.mem_ker.mpr hker⟩) = 0 := by
      change Submodule.Quotient.mk (p := (LinearMap.range d₂).comap (LinearMap.ker d₂).subtype) (⟨f (br₁ x₁ x₂), _⟩ : LinearMap.ker d₂) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact hmem₂
    have hmk0 : Submodule.Quotient.mk (p := (LinearMap.range d₁).comap (LinearMap.ker d₁).subtype)
        ⟨br₁ x₁ x₂, LinearMap.mem_ker.mpr hker⟩ = 0 :=
      hbij.1 (himg0.trans (map_zero _).symm)
    exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range d₁).comap (LinearMap.ker d₁).subtype)).mp hmk0

private theorem homologyAbelian_iff_of_step
    {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁] [AddCommGroup L₂] [Module ℚ L₂]
    {d₁ σ₁ : L₁ →ₗ[ℚ] L₁} {br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁}
    {d₂ σ₂ : L₂ →ₗ[ℚ] L₂} {br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂}
    (hdgla₁ : IsDGLA d₁ σ₁ br₁) (hdgla₂ : IsDGLA d₂ σ₂ br₂)
    (hstep : QuasiIsoStep d₁ br₁ d₂ br₂) :
    HomologyAbelian d₁ br₁ ↔ HomologyAbelian d₂ br₂ := by
  rcases hstep with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact homologyAbelian_iff_of_quasiIso hdgla₁ hdgla₂ hf
  · exact (homologyAbelian_iff_of_quasiIso hdgla₂ hdgla₁ hf).symm

private theorem part1b_zigzag_abelian :
    ∀ (L : Type) [AddCommGroup L] [Module ℚ L] (d σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L),
    IsDGLA d σ br → ZigZagAbelian d br → HomologyAbelian d br := by
  intro L _ _ d σ br hdgla hzz
  rcases hzz with ⟨k, V, hAG, hMod, ds, σs, brs, hdglaV, hstep0, hsteps, hlastd, hlastbr⟩
  have hchain : ∀ m : ℕ, (hm : m ≤ k) →
      @HomologyAbelian (V ⟨k - m, by omega⟩) (hAG _) (hMod _) (ds _) (brs _) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by
        apply Fin.ext
        simp
      rw [heq]
      intro x y _ _
      rw [hlastbr]
      exact (LinearMap.range (ds (Fin.last k))).zero_mem
    | succ m ih =>
      intro hm
      let idx : Fin k := ⟨k - (m + 1), by omega⟩
      have hcast : idx.castSucc = ⟨k - (m + 1), by omega⟩ := by
        apply Fin.ext
        rfl
      have hsucc : idx.succ = ⟨k - m, by omega⟩ := by
        apply Fin.ext
        change k - (m + 1) + 1 = k - m
        omega
      have hprev := ih (by omega)
      have hiff := @homologyAbelian_iff_of_step
        (V idx.castSucc) (V idx.succ) (hAG _) (hMod _) (hAG _) (hMod _)
        (ds _) (σs _) (brs _) (ds _) (σs _) (brs _)
        (hdglaV idx.castSucc) (hdglaV idx.succ) (hsteps idx)
      rw [hcast, hsucc] at hiff
      exact hiff.mpr hprev
  have h0 : @HomologyAbelian (V 0) (hAG 0) (hMod 0) (ds 0) (brs 0) := by
    have hk := hchain k le_rfl
    have heq : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := by
      apply Fin.ext
      simp
    rwa [heq] at hk
  exact (@homologyAbelian_iff_of_step L (V 0) _ _ (hAG 0) (hMod 0)
    d σ br (ds 0) (σs 0) (brs 0) hdgla (hdglaV 0) hstep0).mpr h0

/-! ### Section 2: Part 2 — Zero-Differential DGLAs & `posLoopDGLA 𝔤` -/

private theorem id_isQuasiIso {L : Type} [AddCommGroup L] [Module ℚ L]
    (d : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L) :
    IsQuasiIso d br d br LinearMap.id := by
  have hmor : IsDGLAMor d br d br LinearMap.id := ⟨fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨hmor, ?_⟩
  have hid : inducedHomology (LinearMap.id : L →ₗ[ℚ] L) hmor.1 = LinearMap.id := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on _ q fun z => rfl
  rw [hid]
  exact Function.bijective_id

private theorem part2a_zero_diff_iff :
    ∀ (L : Type) [AddCommGroup L] [Module ℚ L] (σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L),
    IsDGLA (0 : L →ₗ[ℚ] L) σ br →
    (ZigZagAbelian (0 : L →ₗ[ℚ] L) br ↔ br = 0) := by
  intro L _ _ σ br hdgla
  constructor
  · intro hzz
    have hab := part1b_zigzag_abelian L 0 σ br hdgla hzz
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rcases hab x y rfl rfl with ⟨u, hu⟩
    exact hu.symm
  · rintro rfl
    refine ⟨0, fun _ => L, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => 0, fun _ => σ, fun _ => 0,
      fun _ => hdgla,
      Or.inl ⟨LinearMap.id, id_isQuasiIso 0 0⟩,
      fun t => Fin.elim0 t,
      rfl, rfl⟩

private theorem posLoop_isDGLA (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    IsDGLA (0 : (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤)) (posLoopParity 𝔤) (posLoopBracket 𝔤) := by
  refine ⟨fun _ => rfl, ?_, fun _ => by simp, fun _ _ => by simp⟩
  intro x
  refine Finsupp.induction_linear x (by simp) (fun f g hf hg => by simp [hf, hg]) (fun a v => ?_)
  simp only [posLoopParity, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.lsingle_apply, map_smul, smul_smul]
  have hsq : (-1 : ℚ) ^ (a + 1) * (-1 : ℚ) ^ (a + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hsq, one_smul]

private theorem part2b_posLoop_iff :
    ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤],
    IsDGLA (0 : (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤)) (posLoopParity 𝔤) (posLoopBracket 𝔤) ∧
    (ZigZagAbelian (0 : (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤)) (posLoopBracket 𝔤) ↔
      ∀ x y : 𝔤, ⁅x, y⁆ = 0) := by
  intro 𝔤 _ _
  have hd := posLoop_isDGLA 𝔤
  refine ⟨hd, ?_⟩
  rw [part2a_zero_diff_iff (ℕ →₀ 𝔤) (posLoopParity 𝔤) (posLoopBracket 𝔤) hd]
  constructor
  · intro hbr x y
    have h0 : posLoopBracket 𝔤 (Finsupp.single 0 x) (Finsupp.single 0 y) = 0 := by
      rw [hbr]
      rfl
    have h1 := congr_arg (fun f : ℕ →₀ 𝔤 => f 1) h0
    simpa [posLoopBracket, Finsupp.lsum_single] using h1
  · intro hab
    apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext
    intro x
    apply Finsupp.lhom_ext'
    intro b
    apply LinearMap.ext
    intro y
    simp [posLoopBracket, hab x y]

private theorem sl2_not_abelian :
    ∃ x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ, ⁅x, y⁆ ≠ 0 := by
  let E12 : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    ⟨Matrix.of ![![(0 : ℚ), 1], ![0, 0]], by
      change Matrix.trace (Matrix.of ![![(0 : ℚ), 1], ![0, 0]]) = 0
      simp [Matrix.trace, Matrix.diag]⟩
  let E21 : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    ⟨Matrix.of ![![(0 : ℚ), 0], ![1, 0]], by
      change Matrix.trace (Matrix.of ![![(0 : ℚ), 0], ![1, 0]]) = 0
      simp [Matrix.trace, Matrix.diag]⟩
  refine ⟨E12, E21, ?_⟩
  intro h0
  have hval := congr_arg (fun M : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ => M.1 0 0) h0
  have hcalc : (⁅E12, E21⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).1 0 0 = 1 := by
    change (E12.1 * E21.1 - E21.1 * E12.1) 0 0 = 1
    simp [E12, E21]
  rw [hcalc] at hval
  exact one_ne_zero hval

private theorem part2c_sl2_not_zigzag :
    ¬ ZigZagAbelian
        (0 : (ℕ →₀ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) →ₗ[ℚ]
          (ℕ →₀ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))
        (posLoopBracket (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)) := by
  intro hzz
  have hab := (part2b_posLoop_iff (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)).2.mp hzz
  rcases sl2_not_abelian with ⟨x, y, hxy⟩
  exact hxy (hab x y)

/-! ### Section 3: Part 3 — Contractible Non-Abelian Cone DGLA & Chevalley–Eilenberg Dual -/

private theorem part3a_cone_dgla :
    ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤],
    IsDGLA (coneDiff 𝔤) (coneParity 𝔤) (coneBracket 𝔤) ∧
    Subsingleton (Homology (coneDiff 𝔤)) ∧
    ZigZagAbelian (coneDiff 𝔤) (coneBracket 𝔤) := by
  intro 𝔤 _ _
  have hdgla : IsDGLA (coneDiff 𝔤) (coneParity 𝔤) (coneBracket 𝔤) := by
    refine ⟨fun p => rfl, fun p => by apply Prod.ext <;> simp [coneParity],
      fun p => by apply Prod.ext <;> simp [coneDiff, coneParity], fun p₁ p₂ => ?_⟩
    apply Prod.ext
    · change ⁅p₁.1, p₂.2⁆ + ⁅p₁.2, p₂.1⁆ = ⁅p₁.2, p₂.1⁆ + ⁅p₁.1, p₂.2⁆
      exact add_comm _ _
    · change (0 : 𝔤) = (⁅p₁.2, p₂.2⁆ + ⁅(0 : 𝔤), p₂.1⁆) + (⁅p₁.1, (0 : 𝔤)⁆ + ⁅-p₁.2, p₂.2⁆)
      simp only [zero_lie, lie_zero, add_zero, zero_add, neg_lie, add_neg_cancel]
  have hsub : Subsingleton (Homology (coneDiff 𝔤)) := by
    refine ⟨fun q₁ q₂ => ?_⟩
    have hall0 : ∀ q : Homology (coneDiff 𝔤), q = 0 := by
      intro q
      refine Submodule.Quotient.induction_on _ q fun z => ?_
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨(0, z.1.1), ?_⟩
      have hz2 : z.1.2 = 0 := congr_arg Prod.fst (LinearMap.mem_ker.mp z.2)
      apply Prod.ext
      · rfl
      · exact hz2.symm
    rw [hall0 q₁, hall0 q₂]
  have hzz : ZigZagAbelian (coneDiff 𝔤) (coneBracket 𝔤) := by
    have hPUnitDGLA : IsDGLA (0 : PUnit →ₗ[ℚ] PUnit) (0 : PUnit →ₗ[ℚ] PUnit)
        (0 : PUnit →ₗ[ℚ] PUnit →ₗ[ℚ] PUnit) :=
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    have hsubP : Subsingleton (Homology (0 : PUnit →ₗ[ℚ] PUnit)) := by
      refine ⟨fun q₁ q₂ => ?_⟩
      refine Submodule.Quotient.induction_on _ q₁ fun z₁ => ?_
      refine Submodule.Quotient.induction_on _ q₂ fun z₂ => ?_
      congr 1
      ext
    have hq0 : IsQuasiIso (coneDiff 𝔤) (coneBracket 𝔤)
        (0 : PUnit →ₗ[ℚ] PUnit) (0 : PUnit →ₗ[ℚ] PUnit →ₗ[ℚ] PUnit)
        (0 : (𝔤 × 𝔤) →ₗ[ℚ] PUnit) := by
      refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
      refine ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ b⟩⟩
    refine ⟨0, fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => hPUnitDGLA,
      Or.inl ⟨0, hq0⟩,
      fun t => Fin.elim0 t,
      rfl, rfl⟩
  exact ⟨hdgla, hsub, hzz⟩

private theorem part3b_cone_nonabelian :
    coneBracket (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) ≠ 0 := by
  intro h0
  rcases sl2_not_abelian with ⟨x, y, hxy⟩
  have h1 := congr_arg (fun f => (f (x, 0) (y, 0)).1) h0
  exact hxy h1

private theorem part3c_chevalley_eilenberg_dual :
    ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤],
    (∀ (α : 𝔤 →ₗ[ℚ] ℚ) (x y : 𝔤), - α ⁅x, y⁆ = 0) ↔ ∀ x y : 𝔤, ⁅x, y⁆ = 0 := by
  intro 𝔤 _ _
  constructor
  · intro h x y
    by_contra hne
    let b := Module.Basis.ofVectorSpace ℚ 𝔤
    have hrepr : b.repr ⁅x, y⁆ ≠ 0 := by
      intro h0
      exact hne (b.repr.injective (by simp [h0]))
    obtain ⟨idx, hidx⟩ : ∃ idx, b.repr ⁅x, y⁆ idx ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hrepr (Finsupp.ext hall)
    have h0 := h (b.coord idx) x y
    rw [neg_eq_zero] at h0
    exact hidx h0
  · intro hab α x y
    rw [hab x y, map_zero, neg_zero]

end OMA.P_mo_347189

theorem OMA.solution : type_of% @OMA.S_mo_347189.main :=
  ⟨⟨OMA.P_mo_347189.part1a_homology_bracket,
    OMA.P_mo_347189.part1b_zigzag_abelian⟩,
   ⟨OMA.P_mo_347189.part2a_zero_diff_iff,
    OMA.P_mo_347189.part2b_posLoop_iff,
    OMA.P_mo_347189.part2c_sl2_not_zigzag⟩,
   ⟨OMA.P_mo_347189.part3a_cone_dgla,
    OMA.P_mo_347189.part3b_cone_nonabelian,
    OMA.P_mo_347189.part3c_chevalley_eilenberg_dual⟩⟩
