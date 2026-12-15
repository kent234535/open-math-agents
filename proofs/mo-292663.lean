import OMAStatements.S_mo_292663
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Coset.Basic

namespace OMA.P_mo_292663

open OMA.S_mo_292663

/-! ### Part 0: Finiteness of Compact-Open Coset Spaces and Smooth Averaging Projection -/

private lemma finite_quotient_of_compact_open
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {K L : Subgroup H} (hKc : IsCompact (K : Set H)) (hLo : IsOpen (L : Set H)) :
    Finite (K ⧸ L.subgroupOf K) := by
  have hcov : (K : Set H) ⊆ ⋃ x : K, (fun y => x.1 * y) '' (L : Set H) := by
    intro g hg
    refine Set.mem_iUnion.mpr ⟨⟨g, hg⟩, 1, L.one_mem, mul_one g⟩
  have hopen : ∀ x : K, IsOpen ((fun y => x.1 * y) '' (L : Set H)) :=
    fun x => (Homeomorph.mulLeft x.1).isOpenMap _ hLo
  rcases hKc.elim_finite_subcover (fun x : K => (fun y => x.1 * y) '' (L : Set H)) hopen hcov
    with ⟨s, hs⟩
  have hsurj : Set.SurjOn (QuotientGroup.mk : K → K ⧸ L.subgroupOf K) (s : Set K) Set.univ := by
    intro q _
    induction q using QuotientGroup.induction_on with
    | H x =>
      rcases Set.mem_iUnion₂.mp (hs x.2) with ⟨y, hys, z, hzL, hyz⟩
      refine ⟨y, hys, ?_⟩
      rw [QuotientGroup.eq]
      change (y⁻¹ * x).1 ∈ L
      have hcalc : (y⁻¹ * x).1 = z := by
        change y.1⁻¹ * x.1 = z
        rw [← hyz, inv_mul_cancel_left]
      rw [hcalc]
      exact hzL
  have hfin : (Set.univ : Set (K ⧸ L.subgroupOf K)).Finite :=
    s.finite_toSet.image (QuotientGroup.mk : K → K ⧸ L.subgroupOf K) |>.subset
      (fun q hq => hsurj hq)
  exact Set.finite_univ_iff.mp hfin

private lemma subgroup_isOpen_conj
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (L : Subgroup H) (hLo : IsOpen (L : Set H)) (g : H) :
    IsOpen ((Subgroup.map (MulAut.conj g).toMonoidHom L : Subgroup H) : Set H) := by
  let hhomeo : Homeomorph H H := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  have heq : ((Subgroup.map (MulAut.conj g).toMonoidHom L : Subgroup H) : Set H) =
      hhomeo '' (L : Set H) := by
    ext y
    simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe]
    rfl
  rw [heq]
  exact hhomeo.isOpenMap _ hLo

private def leftMulCoset {G : Type} [Group G] (S : Subgroup G) (x : G) :
    (G ⧸ S) ≃ (G ⧸ S) where
  toFun q := Quotient.liftOn' q (fun y : G => ((x * y : G) : G ⧸ S)) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    rw [QuotientGroup.eq]
    simpa [mul_inv_rev, mul_assoc] using hab)
  invFun q := Quotient.liftOn' q (fun y : G => ((x⁻¹ * y : G) : G ⧸ S)) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    rw [QuotientGroup.eq]
    simpa [mul_inv_rev, inv_inv, mul_assoc] using hab)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H y =>
      change ((x⁻¹ * (x * y) : G) : G ⧸ S) = (y : G ⧸ S)
      rw [inv_mul_cancel_left]
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | H y =>
      change ((x * (x⁻¹ * y) : G) : G ⧸ S) = (y : G ⧸ S)
      rw [mul_inv_cancel_left]

private noncomputable def cosetAvg
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K L : Subgroup H)
    (hKc : IsCompact (K : Set H)) (hLo : IsOpen (L : Set H))
    (v : V) (hv : ∀ g ∈ L, π.toFun g v = v) : V :=
  letI : Fintype (K ⧸ L.subgroupOf K) :=
    @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hLo)
  let f : (K ⧸ L.subgroupOf K) → V :=
    fun q => Quotient.liftOn' q (fun x : K => π.toFun x.1 v) (by
      intro x y hxy
      rw [QuotientGroup.leftRel_apply] at hxy
      change (x⁻¹ * y).1 ∈ L at hxy
      have h1 : y.1 = x.1 * (x⁻¹ * y).1 := by
        change y.1 = x.1 * (x.1⁻¹ * y.1)
        rw [mul_inv_cancel_left]
      rw [h1, map_mul, Module.End.mul_apply, hv _ hxy])
  ((Fintype.card (K ⧸ L.subgroupOf K) : k)⁻¹) • ∑ q : K ⧸ L.subgroupOf K, f q

private lemma cosetAvg_eq_of_le
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K L₁ L₂ : Subgroup H)
    (hKc : IsCompact (K : Set H)) (hL₁o : IsOpen (L₁ : Set H)) (hL₂o : IsOpen (L₂ : Set H))
    (hle : L₁ ≤ L₂) (v : V)
    (hv₁ : ∀ g ∈ L₁, π.toFun g v = v) (hv₂ : ∀ g ∈ L₂, π.toFun g v = v) :
    cosetAvg π K L₁ hKc hL₁o v hv₁ = cosetAvg π K L₂ hKc hL₂o v hv₂ := by
  classical
  dsimp only [cosetAvg]
  let : Fintype (K ⧸ L₁.subgroupOf K) :=
    @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hL₁o)
  let : Fintype (K ⧸ L₂.subgroupOf K) :=
    @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hL₂o)
  let p : (K ⧸ L₁.subgroupOf K) → (K ⧸ L₂.subgroupOf K) :=
    fun q => Quotient.liftOn' q (fun x : K => (x : K ⧸ L₂.subgroupOf K)) (by
      intro x y hxy
      rw [QuotientGroup.leftRel_apply] at hxy
      rw [QuotientGroup.eq]
      exact hle hxy)
  let f₁ : (K ⧸ L₁.subgroupOf K) → V :=
    fun q => Quotient.liftOn' q (fun x : K => π.toFun x.1 v) (by
      intro x y hxy
      rw [QuotientGroup.leftRel_apply] at hxy
      change (x⁻¹ * y).1 ∈ L₁ at hxy
      have h1 : y.1 = x.1 * (x⁻¹ * y).1 := by
        change y.1 = x.1 * (x.1⁻¹ * y.1)
        rw [mul_inv_cancel_left]
      rw [h1, map_mul, Module.End.mul_apply, hv₁ _ hxy])
  let f₂ : (K ⧸ L₂.subgroupOf K) → V :=
    fun q => Quotient.liftOn' q (fun x : K => π.toFun x.1 v) (by
      intro x y hxy
      rw [QuotientGroup.leftRel_apply] at hxy
      change (x⁻¹ * y).1 ∈ L₂ at hxy
      have h1 : y.1 = x.1 * (x⁻¹ * y).1 := by
        change y.1 = x.1 * (x.1⁻¹ * y.1)
        rw [mul_inv_cancel_left]
      rw [h1, map_mul, Module.End.mul_apply, hv₂ _ hxy])
  have hf : ∀ q₁ : K ⧸ L₁.subgroupOf K, f₁ q₁ = f₂ (p q₁) := fun q₁ => by
    induction q₁ using QuotientGroup.induction_on with
    | H x => rfl
  let fib (q₂ : K ⧸ L₂.subgroupOf K) : Finset (K ⧸ L₁.subgroupOf K) :=
    Finset.univ.filter (fun q₁ => p q₁ = q₂)
  let d : ℕ := (fib ((1 : K) : K ⧸ L₂.subgroupOf K)).card
  have hfib_card : ∀ q₂ : K ⧸ L₂.subgroupOf K, (fib q₂).card = d := by
    intro q₂
    induction q₂ using QuotientGroup.induction_on with
    | H x =>
      symm
      refine Finset.card_bij (fun q₁ _ => leftMulCoset (L₁.subgroupOf K) x q₁) ?_ ?_ ?_
      · intro q₁ hq₁
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ ⊢
        induction q₁ using QuotientGroup.induction_on with
        | H y =>
          change ((x * y : K) : K ⧸ L₂.subgroupOf K) = (x : K ⧸ L₂.subgroupOf K)
          have hy : (y : K ⧸ L₂.subgroupOf K) = ((1 : K) : K ⧸ L₂.subgroupOf K) := hq₁
          rw [QuotientGroup.eq] at hy
          rw [QuotientGroup.eq]
          have hy' : y⁻¹ ∈ L₂.subgroupOf K := by simpa using hy
          have hy'' : y ∈ L₂.subgroupOf K := by simpa using (L₂.subgroupOf K).inv_mem hy'
          simpa [mul_inv_rev, mul_assoc] using (L₂.subgroupOf K).inv_mem hy''
      · intro a _ b _ hab
        exact (leftMulCoset (L₁.subgroupOf K) x).injective hab
      · intro q₁ hq₁
        refine ⟨(leftMulCoset (L₁.subgroupOf K) x).symm q₁, ?_, (leftMulCoset (L₁.subgroupOf K) x).apply_symm_apply q₁⟩
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ ⊢
        induction q₁ using QuotientGroup.induction_on with
        | H y =>
          change ((x⁻¹ * y : K) : K ⧸ L₂.subgroupOf K) = ((1 : K) : K ⧸ L₂.subgroupOf K)
          rw [QuotientGroup.eq]
          have hxy : x⁻¹ * y ∈ L₂.subgroupOf K := QuotientGroup.eq.mp hq₁.symm
          simpa using (L₂.subgroupOf K).inv_mem hxy
  have hd_pos : 0 < d := by
    refine Finset.card_pos.mpr ⟨((1 : K) : K ⧸ L₁.subgroupOf K), ?_⟩
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hsum : ∑ q₁ : K ⧸ L₁.subgroupOf K, f₁ q₁ =
      (d : k) • ∑ q₂ : K ⧸ L₂.subgroupOf K, f₂ q₂ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    have hconst : ∀ q₁ ∈ fib q₂, f₁ q₁ = f₂ q₂ := fun q₁ hq₁ => by
      rw [hf q₁, (Finset.mem_filter.mp hq₁).2]
    change ∑ q₁ ∈ fib q₂, f₁ q₁ = (d : k) • f₂ q₂
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_card q₂, ← Nat.cast_smul_eq_nsmul k]
  have hcard : Fintype.card (K ⧸ L₁.subgroupOf K) =
      d * Fintype.card (K ⧸ L₂.subgroupOf K) := by
    have h1 : ∑ _q₁ : K ⧸ L₁.subgroupOf K, (1 : ℕ) =
        ∑ q₂ : K ⧸ L₂.subgroupOf K, ∑ _q₁ ∈ fib q₂, (1 : ℕ) :=
      (Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))).symm
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hfib_card] at h1
    rw [h1, mul_comm]
  have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  rw [hsum, hcard, Nat.cast_mul, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]

private lemma cosetAvg_indep
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K L₁ L₂ : Subgroup H)
    (hKc : IsCompact (K : Set H)) (hL₁o : IsOpen (L₁ : Set H)) (hL₂o : IsOpen (L₂ : Set H))
    (v : V) (hv₁ : ∀ g ∈ L₁, π.toFun g v = v) (hv₂ : ∀ g ∈ L₂, π.toFun g v = v) :
    cosetAvg π K L₁ hKc hL₁o v hv₁ = cosetAvg π K L₂ hKc hL₂o v hv₂ := by
  have h12o : IsOpen ((L₁ ⊓ L₂ : Subgroup H) : Set H) := hL₁o.inter hL₂o
  have hv12 : ∀ g ∈ L₁ ⊓ L₂, π.toFun g v = v := fun g hg => hv₁ g hg.1
  rw [← cosetAvg_eq_of_le π K (L₁ ⊓ L₂) L₁ hKc h12o hL₁o inf_le_left v hv12 hv₁,
      cosetAvg_eq_of_le π K (L₁ ⊓ L₂) L₂ hKc h12o hL₂o inf_le_right v hv12 hv₂]

private noncomputable def avgProjFun
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H) (hKc : IsCompact (K : Set H)) (v : V) : V :=
  let L := Classical.choose (π.smooth v)
  let hL := Classical.choose_spec (π.smooth v)
  cosetAvg π K L hKc hL.2.1 v hL.2.2

private lemma avgProjFun_eq_cosetAvg
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K L : Subgroup H)
    (hKc : IsCompact (K : Set H)) (hLo : IsOpen (L : Set H))
    (v : V) (hv : ∀ g ∈ L, π.toFun g v = v) :
    avgProjFun π K hKc v = cosetAvg π K L hKc hLo v hv :=
  cosetAvg_indep π K (Classical.choose (π.smooth v)) L hKc
    (Classical.choose_spec (π.smooth v)).2.1 hLo v (Classical.choose_spec (π.smooth v)).2.2 hv

private noncomputable def avgProj
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H) (hKc : IsCompact (K : Set H)) : V →ₗ[k] V where
  toFun := avgProjFun π K hKc
  map_add' u v := by
    rcases π.smooth u with ⟨L₁, _, hL₁o, hu⟩
    rcases π.smooth v with ⟨L₂, _, hL₂o, hv⟩
    let L := L₁ ⊓ L₂
    have hLo : IsOpen (L : Set H) := hL₁o.inter hL₂o
    have huL : ∀ g ∈ L, π.toFun g u = u := fun g hg => hu g hg.1
    have hvL : ∀ g ∈ L, π.toFun g v = v := fun g hg => hv g hg.2
    have huvL : ∀ g ∈ L, π.toFun g (u + v) = u + v := fun g hg => by
      rw [map_add, huL g hg, hvL g hg]
    rw [avgProjFun_eq_cosetAvg π K L hKc hLo (u + v) huvL,
        avgProjFun_eq_cosetAvg π K L hKc hLo u huL,
        avgProjFun_eq_cosetAvg π K L hKc hLo v hvL]
    dsimp only [cosetAvg]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H x => exact map_add (π.toFun x.1) u v
  map_smul' a v := by
    rcases π.smooth v with ⟨L, _, hLo, hv⟩
    have hav : ∀ g ∈ L, π.toFun g (a • v) = a • v := fun g hg => by
      rw [map_smul, hv g hg]
    rw [avgProjFun_eq_cosetAvg π K L hKc hLo (a • v) hav,
        avgProjFun_eq_cosetAvg π K L hKc hLo v hv]
    dsimp only [cosetAvg, RingHom.id_apply]
    let : Fintype (K ⧸ L.subgroupOf K) :=
      @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hLo)
    rw [smul_comm a]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H x => exact map_smul (π.toFun x.1) a v

private lemma avgProj_mem_fixed
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H) (hKc : IsCompact (K : Set H)) (v : V) :
    avgProj π K hKc v ∈ fixedSubspace π K := by
  intro g hg
  rcases π.smooth v with ⟨L, _, hLo, hv⟩
  change π.toFun g (avgProjFun π K hKc v) = avgProjFun π K hKc v
  rw [avgProjFun_eq_cosetAvg π K L hKc hLo v hv]
  dsimp only [cosetAvg]
  let : Fintype (K ⧸ L.subgroupOf K) :=
    @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hLo)
  rw [map_smul, map_sum]
  congr 1
  let e : (K ⧸ L.subgroupOf K) ≃ (K ⧸ L.subgroupOf K) := leftMulCoset (L.subgroupOf K) ⟨g, hg⟩
  refine Fintype.sum_equiv e _ _ fun q => ?_
  induction q using QuotientGroup.induction_on with
  | H x =>
    change π.toFun g (π.toFun x.1 v) = π.toFun (g * x.1) v
    rw [map_mul, Module.End.mul_apply]

private lemma avgProj_comp_act
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H) (hKc : IsCompact (K : Set H))
    {g : H} (hg : g ∈ K) (v : V) :
    avgProj π K hKc (π.toFun g v) = avgProj π K hKc v := by
  rcases π.smooth v with ⟨L, _, hLo, hv⟩
  let L' : Subgroup H := Subgroup.map (MulAut.conj g).toMonoidHom L
  have hL'o : IsOpen (L' : Set H) := subgroup_isOpen_conj L hLo g
  have hv' : ∀ x ∈ L', π.toFun x (π.toFun g v) = π.toFun g v := by
    rintro _ ⟨y, hy, rfl⟩
    change π.toFun (g * y * g⁻¹) (π.toFun g v) = π.toFun g v
    rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one,
        map_mul, Module.End.mul_apply, hv y hy]
  change avgProjFun π K hKc (π.toFun g v) = avgProjFun π K hKc v
  rw [avgProjFun_eq_cosetAvg π K L' hKc hL'o (π.toFun g v) hv',
      avgProjFun_eq_cosetAvg π K L hKc hLo v hv]
  dsimp only [cosetAvg]
  let : Fintype (K ⧸ L'.subgroupOf K) :=
    @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hL'o)
  let : Fintype (K ⧸ L.subgroupOf K) :=
    @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hLo)
  let gK : K := ⟨g, hg⟩
  let e : (K ⧸ L'.subgroupOf K) ≃ (K ⧸ L.subgroupOf K) :=
    { toFun := fun q => Quotient.liftOn' q (fun x : K => ((x * gK : K) : K ⧸ L.subgroupOf K)) (by
        intro x y hxy
        rw [QuotientGroup.leftRel_apply] at hxy
        rw [QuotientGroup.eq]
        rcases hxy with ⟨z, hz, hz_eq⟩
        change ((x * gK)⁻¹ * (y * gK)).1 ∈ L
        have hcalc : ((x * gK)⁻¹ * (y * gK)).1 = z := by
          change (x.1 * g)⁻¹ * (y.1 * g) = z
          have h1 : g * z * g⁻¹ = x.1⁻¹ * y.1 := hz_eq
          calc
            (x.1 * g)⁻¹ * (y.1 * g) = g⁻¹ * (x.1⁻¹ * y.1) * g := by
              simp only [mul_inv_rev, mul_assoc]
            _ = g⁻¹ * (g * z * g⁻¹) * g := by rw [h1]
            _ = z := by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
        rw [hcalc]
        exact hz)
      invFun := fun q => Quotient.liftOn' q (fun x : K => ((x * gK⁻¹ : K) : K ⧸ L'.subgroupOf K)) (by
        intro x y hxy
        rw [QuotientGroup.leftRel_apply] at hxy
        rw [QuotientGroup.eq]
        change ((x * gK⁻¹)⁻¹ * (y * gK⁻¹)).1 ∈ L'
        refine ⟨(x⁻¹ * y).1, hxy, ?_⟩
        change g * (x.1⁻¹ * y.1) * g⁻¹ = (x.1 * g⁻¹)⁻¹ * (y.1 * g⁻¹)
        simp only [mul_inv_rev, inv_inv, mul_assoc])
      left_inv := fun q => by
        induction q using QuotientGroup.induction_on with
        | H x =>
          change ((x * gK * gK⁻¹ : K) : K ⧸ L'.subgroupOf K) = (x : K ⧸ L'.subgroupOf K)
          rw [mul_inv_cancel_right]
      right_inv := fun q => by
        induction q using QuotientGroup.induction_on with
        | H x =>
          change ((x * gK⁻¹ * gK : K) : K ⧸ L.subgroupOf K) = (x : K ⧸ L.subgroupOf K)
          rw [inv_mul_cancel_right] }
  have hcard : Fintype.card (K ⧸ L'.subgroupOf K) = Fintype.card (K ⧸ L.subgroupOf K) :=
    Fintype.card_congr e
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv e _ _ fun q => ?_
  induction q using QuotientGroup.induction_on with
  | H x =>
    change π.toFun x.1 (π.toFun g v) = π.toFun (x.1 * g) v
    rw [map_mul, Module.End.mul_apply]

private lemma avgProj_eq_self
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H)
    (hKc : IsCompact (K : Set H)) (hKo : IsOpen (K : Set H))
    {v : V} (hv : v ∈ fixedSubspace π K) :
    avgProj π K hKc v = v := by
  change avgProjFun π K hKc v = v
  rw [avgProjFun_eq_cosetAvg π K K hKc hKo v hv]
  dsimp only [cosetAvg]
  let : Fintype (K ⧸ K.subgroupOf K) :=
    @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hKo)
  have hsub : Subsingleton (K ⧸ K.subgroupOf K) := ⟨fun a b => by
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y =>
        rw [QuotientGroup.eq]
        exact (x⁻¹ * y).2⟩
  have huniq : Unique (K ⧸ K.subgroupOf K) := uniqueOfSubsingleton ((1 : K) : K ⧸ K.subgroupOf K)
  rw [Fintype.card_unique, Nat.cast_one, inv_one, one_smul]
  rw [Finset.sum_eq_single ((1 : K) : K ⧸ K.subgroupOf K)
    (fun q _ hq => (hq (Subsingleton.elim q _)).elim)
    (fun h => (h (Finset.mem_univ _)).elim)]
  change π.toFun (1 : H) v = v
  rw [map_one, Module.End.one_apply]

private lemma dual_apply_avgProj
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsTDGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H) (hKc : IsCompact (K : Set H))
    {ℓ : SmoothDual π} (hℓ : ℓ ∈ fixedSubspace (smoothDualRep π) K) (v : V) :
    ℓ.1 (avgProj π K hKc v) = ℓ.1 v := by
  rcases π.smooth v with ⟨L, _, hLo, hv⟩
  change ℓ.1 (avgProjFun π K hKc v) = ℓ.1 v
  rw [avgProjFun_eq_cosetAvg π K L hKc hLo v hv]
  dsimp only [cosetAvg]
  let : Fintype (K ⧸ L.subgroupOf K) :=
    @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hLo)
  rw [map_smul, map_sum]
  have hsum_eq : ∑ q : K ⧸ L.subgroupOf K, ℓ.1 (Quotient.liftOn' q (fun x : K => π.toFun x.1 v) (by
      intro x y hxy
      rw [QuotientGroup.leftRel_apply] at hxy
      change (x⁻¹ * y).1 ∈ L at hxy
      have h1 : y.1 = x.1 * (x⁻¹ * y).1 := by
        change y.1 = x.1 * (x.1⁻¹ * y.1)
        rw [mul_inv_cancel_left]
      rw [h1, map_mul, Module.End.mul_apply, hv _ hxy])) =
      ∑ _q : K ⧸ L.subgroupOf K, ℓ.1 v := by
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H x =>
      change ℓ.1 (π.toFun x.1 v) = ℓ.1 v
      have hx := hℓ x.1⁻¹ (K.inv_mem x.2)
      have hx' := LinearMap.congr_fun (congrArg Subtype.val hx) v
      change ℓ.1 (π.toFun (x.1⁻¹)⁻¹ v) = ℓ.1 v at hx'
      rwa [inv_inv] at hx'
  rw [hsum_eq, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, smul_smul]
  have hpos : 0 < Fintype.card (K ⧸ L.subgroupOf K) :=
    Fintype.card_pos_iff.mpr ⟨((1 : K) : K ⧸ L.subgroupOf K)⟩
  have hne : (Fintype.card (K ⧸ L.subgroupOf K) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [inv_mul_cancel₀ hne, one_smul]

/-! ### Part 1: Level-`K` Smooth Duality `Ṽ^K ≃ₗ[k] (V^K)*` -/

private noncomputable def levelKDualEquiv
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsTDGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H)
    (hKc : IsCompact (K : Set H)) (hKo : IsOpen (K : Set H)) :
    fixedSubspace (smoothDualRep π) K ≃ₗ[k] Module.Dual k (fixedSubspace π K) where
  toFun ℓ := ℓ.1.1.comp (fixedSubspace π K).subtype
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl
  invFun φ :=
    let pK : V →ₗ[k] fixedSubspace π K :=
      LinearMap.codRestrict (fixedSubspace π K) (avgProj π K hKc) (avgProj_mem_fixed π K hKc)
    let ψ : Module.Dual k V := φ.comp pK
    have hψ_fix : ∀ g ∈ K, contragredientAction π g ψ = ψ := fun g hg => by
      apply LinearMap.ext; intro v
      change φ ⟨avgProj π K hKc (π.toFun g⁻¹ v), _⟩ = φ ⟨avgProj π K hKc v, _⟩
      congr 1
      apply Subtype.ext
      exact avgProj_comp_act π K hKc (K.inv_mem hg) v
    ⟨⟨ψ, ⟨K, hKc, hKo, hψ_fix⟩⟩, fun g hg => Subtype.ext (hψ_fix g hg)⟩
  left_inv ℓ := by
    apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro v
    change ℓ.1.1 (avgProj π K hKc v) = ℓ.1.1 v
    exact dual_apply_avgProj π K hKc ℓ.2 v
  right_inv φ := by
    apply LinearMap.ext; intro v
    change φ ⟨avgProj π K hKc v.1, _⟩ = φ v
    congr 1
    apply Subtype.ext
    exact avgProj_eq_self π K hKc hKo v.2

/-! ### Part 2: Irreducibility of the Smooth Contragredient `π̃` -/

private lemma exists_dual_eq_one_on_linearIndependent
    {k : Type} [Field k] {W : Type} [AddCommGroup W] [Module k W]
    {ι : Type} {u : ι → W} (hu : LinearIndependent k u) :
    ∃ φ : Module.Dual k W, ∀ i : ι, φ (u i) = 1 := by
  let S : Submodule k W := Submodule.span k (Set.range u)
  let b : Module.Basis ι k S := Module.Basis.span hu
  let φ₀ : S →ₗ[k] k := b.constr k (fun _ => (1 : k))
  rcases Submodule.exists_isCompl S with ⟨T, hST⟩
  let proj : W →ₗ[k] S := S.projectionOnto T hST
  refine ⟨φ₀.comp proj, fun i => ?_⟩
  have hmem : u i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hproj : proj (u i) = ⟨u i, hmem⟩ :=
    Submodule.projectionOnto_apply_left hST ⟨u i, hmem⟩
  change φ₀ (proj (u i)) = 1
  rw [hproj]
  have hbi : (⟨u i, hmem⟩ : S) = b i := (Module.Basis.span_apply hu i).symm
  rw [hbi, Module.Basis.constr_basis]

private lemma exists_dual_ne_zero
    {k : Type} [Field k] {W : Type} [AddCommGroup W] [Module k W]
    {w : W} (hw : w ≠ 0) :
    ∃ φ : Module.Dual k W, φ w ≠ 0 := by
  have hlin : LinearIndependent k (fun _ : Unit => w) := by
    refine linearIndependent_iff'.mpr fun s c hsum u hu => ?_
    have h1 : ∑ x ∈ s, c x • w = c () • w :=
      Finset.sum_eq_single () (fun x _ hx => (hx (Subsingleton.elim x ())).elim)
        (fun h => (h (by rwa [Subsingleton.elim () u])).elim)
    rw [h1, smul_eq_zero] at hsum
    have hcu : c () = 0 := hsum.resolve_right hw
    rwa [Subsingleton.elim u ()]
  rcases exists_dual_eq_one_on_linearIndependent hlin with ⟨φ, hφ⟩
  exact ⟨φ, by rw [hφ ()]; exact one_ne_zero⟩

private lemma exists_smoothDual_ne_zero
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsTDGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) {v : V} (hv : v ≠ 0) :
    ∃ ℓ : SmoothDual π, ℓ.1 v ≠ 0 := by
  rcases π.smooth v with ⟨K, hKc, hKo, hKv⟩
  let vK : fixedSubspace π K := ⟨v, hKv⟩
  have hvK : vK ≠ 0 := fun h => hv (congrArg Subtype.val h)
  rcases exists_dual_ne_zero (k := k) hvK with ⟨φ, hφ⟩
  let ℓ := (levelKDualEquiv π K hKc hKo).symm φ
  refine ⟨ℓ.1, ?_⟩
  have h1 : (levelKDualEquiv π K hKc hKo ℓ) vK = φ vK := by
    rw [LinearEquiv.apply_symm_apply]
  change ℓ.1.1 v ≠ 0
  rwa [← h1] at hφ

private lemma avgProj_mem_invariant_submodule
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H) (hKc : IsCompact (K : Set H))
    (W : Submodule k V) (hW : ∀ g : H, ∀ v ∈ W, π.toFun g v ∈ W)
    {v : V} (hv : v ∈ W) :
    avgProj π K hKc v ∈ W := by
  rcases π.smooth v with ⟨L, _, hLo, hvL⟩
  change avgProjFun π K hKc v ∈ W
  rw [avgProjFun_eq_cosetAvg π K L hKc hLo v hvL]
  dsimp only [cosetAvg]
  refine W.smul_mem _ (W.sum_mem fun q _ => ?_)
  induction q using QuotientGroup.induction_on with
  | H x => exact hW x.1 v hv

private lemma dual_avgProj_apply_fixed
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsTDGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (K : Subgroup H) (hKc : IsCompact (K : Set H))
    (η : SmoothDual π) {v : V} (hv : v ∈ fixedSubspace π K) :
    (avgProj (smoothDualRep π) K hKc η).1 v = η.1 v := by
  rcases (smoothDualRep π).smooth η with ⟨L, _, hLo, hηL⟩
  let ev : SmoothDual π →ₗ[k] k :=
    { toFun := fun ξ => ξ.1 v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (avgProjFun (smoothDualRep π) K hKc η) = η.1 v
  rw [avgProjFun_eq_cosetAvg (smoothDualRep π) K L hKc hLo η hηL]
  dsimp only [cosetAvg]
  let : Fintype (K ⧸ L.subgroupOf K) :=
    @Fintype.ofFinite _ (finite_quotient_of_compact_open hKc hLo)
  rw [map_smul, map_sum]
  have hsum_eq : ∑ q : K ⧸ L.subgroupOf K,
      ev (Quotient.liftOn' q (fun x : K => (smoothDualRep π).toFun x.1 η) (by
        intro x y hxy
        rw [QuotientGroup.leftRel_apply] at hxy
        change (x⁻¹ * y).1 ∈ L at hxy
        have h1 : y.1 = x.1 * (x⁻¹ * y).1 := by
          change y.1 = x.1 * (x.1⁻¹ * y.1)
          rw [mul_inv_cancel_left]
        rw [h1, map_mul, Module.End.mul_apply, hηL _ hxy])) =
      ∑ _q : K ⧸ L.subgroupOf K, η.1 v := by
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H x =>
      change η.1 (π.toFun x.1⁻¹ v) = η.1 v
      rw [hv x.1⁻¹ (K.inv_mem x.2)]
  rw [hsum_eq, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, smul_smul]
  have hpos : 0 < Fintype.card (K ⧸ L.subgroupOf K) :=
    Fintype.card_pos_iff.mpr ⟨((1 : K) : K ⧸ L.subgroupOf K)⟩
  have hne : (Fintype.card (K ⧸ L.subgroupOf K) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [inv_mul_cancel₀ hne, one_smul]

private lemma isIrreducible_smoothDualRep
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsTDGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (hirr : IsIrreducible π) (hadm : IsAdmissible π) :
    IsIrreducible (smoothDualRep π) := by
  constructor
  · have := hirr.1
    rcases exists_ne (0 : V) with ⟨v, hv⟩
    rcases exists_smoothDual_ne_zero π hv with ⟨ℓ, hℓ⟩
    exact ⟨⟨ℓ, 0, fun h => hℓ (by rw [h]; rfl)⟩⟩
  · intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      let annW : Submodule k V :=
        { carrier := {v : V | ∀ ℓ ∈ W, ℓ.1 v = 0}
          add_mem' := fun hu hv ℓ hℓ => by rw [map_add, hu ℓ hℓ, hv ℓ hℓ, add_zero]
          zero_mem' := fun ℓ _ => map_zero ℓ.1
          smul_mem' := fun a _ hv ℓ hℓ => by rw [map_smul, hv ℓ hℓ, smul_zero] }
      have hann_inv : ∀ g : H, ∀ v ∈ annW, π.toFun g v ∈ annW := fun g v hv ℓ hℓ => by
        have hmem := hW g⁻¹ ℓ hℓ
        have h0 := hv ((smoothDualRep π).toFun g⁻¹ ℓ) hmem
        change ℓ.1 (π.toFun (g⁻¹)⁻¹ v) = 0 at h0
        rwa [inv_inv] at h0
      have hann_ne_top : annW ≠ ⊤ := by
        intro htop
        apply hbot
        rw [Submodule.eq_bot_iff]
        intro ℓ hℓ
        apply Subtype.ext; apply LinearMap.ext; intro v
        have hv : v ∈ annW := by rw [htop]; trivial
        exact hv ℓ hℓ
      have hann_bot : annW = ⊥ :=
        (hirr.2 annW hann_inv).resolve_right hann_ne_top
      rw [Submodule.eq_top_iff']
      intro ℓ
      rcases (smoothDualRep π).smooth ℓ with ⟨K, hKc, hKo, hKℓ⟩
      have : Module.Finite k (fixedSubspace π K) := hadm K hKc hKo
      let eK := levelKDualEquiv π K hKc hKo
      let WK_sub : Submodule k (fixedSubspace (smoothDualRep π) K) :=
        W.comap (fixedSubspace (smoothDualRep π) K).subtype
      let WK : Submodule k (Module.Dual k (fixedSubspace π K)) :=
        WK_sub.map eK.toLinearMap
      have hWK_top : WK = ⊤ := by
        by_contra hne_top
        have hnt : Nontrivial (Module.Dual k (fixedSubspace π K) ⧸ WK) :=
          Submodule.Quotient.nontrivial_iff.mpr hne_top
        rcases exists_ne (0 : Module.Dual k (fixedSubspace π K) ⧸ WK) with ⟨q, hq⟩
        rcases exists_dual_ne_zero (k := k) hq with ⟨ψ, hψ⟩
        let Φ : Module.Dual k (Module.Dual k (fixedSubspace π K)) := ψ.comp WK.mkQ
        let v : fixedSubspace π K := (Module.evalEquiv k (fixedSubspace π K)).symm Φ
        have hv_zero : v = 0 := by
          apply Subtype.ext
          have hv_ann : v.1 ∈ annW := by
            intro η hη
            let ηK : fixedSubspace (smoothDualRep π) K :=
              ⟨avgProj (smoothDualRep π) K hKc η, avgProj_mem_fixed (smoothDualRep π) K hKc η⟩
            have hηK_W : ηK ∈ WK_sub :=
              avgProj_mem_invariant_submodule (smoothDualRep π) K hKc W hW hη
            have heK_mem : eK ηK ∈ WK := ⟨ηK, hηK_W, rfl⟩
            have hΦ0 : Φ (eK ηK) = 0 := by
              change ψ (WK.mkQ (eK ηK)) = 0
              rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero WK).mpr heK_mem, map_zero]
            have h0 : (eK ηK) v = 0 := by
              have hev : Module.evalEquiv k (fixedSubspace π K) v = Φ :=
                LinearEquiv.apply_symm_apply _ Φ
              have hval := LinearMap.congr_fun hev (eK ηK)
              exact hval.trans hΦ0
            change (avgProj (smoothDualRep π) K hKc η).1 v.1 = 0 at h0
            rwa [dual_avgProj_apply_fixed π K hKc η v.2] at h0
          rw [hann_bot] at hv_ann
          exact hv_ann
        have hΦ_zero : Φ = 0 := by
          have hev : Module.evalEquiv k (fixedSubspace π K) v = Φ :=
            LinearEquiv.apply_symm_apply _ Φ
          rw [hv_zero, map_zero] at hev
          exact hev.symm
        rcases Quotient.exists_rep q with ⟨φ, rfl⟩
        have h0 : ψ (WK.mkQ φ) = 0 := LinearMap.congr_fun hΦ_zero φ
        exact hψ h0
      have hℓK_mem : eK ⟨ℓ, hKℓ⟩ ∈ WK := by rw [hWK_top]; trivial
      rcases hℓK_mem with ⟨u, hu, hu_eq⟩
      have heq : u = ⟨ℓ, hKℓ⟩ := eK.injective hu_eq
      change ⟨ℓ, hKℓ⟩ ∈ WK_sub
      rw [← heq]
      exact hu

/-! ### Part 3: Propagation of Compact-Modulo-Center Matrix Coefficients -/

private lemma span_orbit_eq_top
    {H : Type} [Group H] [TopologicalSpace H]
    {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (hirr : IsIrreducible π) {v₀ : V} (hv₀ : v₀ ≠ 0) :
    Submodule.span k (Set.range (fun g : H => π.toFun g v₀)) = ⊤ := by
  let W := Submodule.span k (Set.range (fun g : H => π.toFun g v₀))
  have hW_inv : ∀ g : H, ∀ v ∈ W, π.toFun g v ∈ W := by
    intro g v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨h, rfl⟩
      refine Submodule.subset_span ⟨g * h, ?_⟩
      dsimp only
      rw [map_mul, Module.End.mul_apply]
    · rw [map_zero]; exact W.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro a x _ hx; rw [map_smul]; exact W.smul_mem a hx
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    apply hv₀
    have hv₀_mem : v₀ ∈ W := Submodule.subset_span ⟨1, by dsimp only; rw [map_one, Module.End.one_apply]⟩
    rw [hbot] at hv₀_mem
    exact hv₀_mem
  exact (hirr.2 W hW_inv).resolve_left hW_ne_bot

private lemma hasCompactSupportModCenter_zero
    {H : Type} [Group H] [TopologicalSpace H] {k : Type} [Zero k] :
    HasCompactSupportModCenter (fun _ : H => (0 : k)) :=
  ⟨∅, isCompact_empty, fun _ h => (h rfl).elim⟩

private lemma hasCompactSupportModCenter_add
    {H : Type} [Group H] [TopologicalSpace H] {k : Type} [AddZeroClass k]
    {f₁ f₂ : H → k} (h₁ : HasCompactSupportModCenter f₁) (h₂ : HasCompactSupportModCenter f₂) :
    HasCompactSupportModCenter (fun g => f₁ g + f₂ g) := by
  rcases h₁ with ⟨C₁, hC₁, hf₁⟩
  rcases h₂ with ⟨C₂, hC₂, hf₂⟩
  refine ⟨C₁ ∪ C₂, hC₁.union hC₂, fun g hg => ?_⟩
  by_cases h1 : f₁ g = 0
  · have h2 : f₂ g ≠ 0 := fun h2 => hg (by dsimp only; rw [h1, h2, add_zero])
    rcases hf₂ g h2 with ⟨z, hz, c, hc, rfl⟩
    exact ⟨z, hz, c, Or.inr hc, rfl⟩
  · rcases hf₁ g h1 with ⟨z, hz, c, hc, rfl⟩
    exact ⟨z, hz, c, Or.inl hc, rfl⟩

private lemma hasCompactSupportModCenter_smul
    {H : Type} [Group H] [TopologicalSpace H] {k : Type} [Field k]
    (a : k) {f : H → k} (hf : HasCompactSupportModCenter f) :
    HasCompactSupportModCenter (fun g => a * f g) := by
  rcases hf with ⟨C, hC, h⟩
  refine ⟨C, hC, fun g hg => h g (fun h0 => hg (by dsimp only; rw [h0, mul_zero]))⟩

private lemma hasCompactSupportModCenter_translate
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {k : Type} [Zero k] {f : H → k} (hf : HasCompactSupportModCenter f) (a b : H) :
    HasCompactSupportModCenter (fun g => f (a * g * b)) := by
  rcases hf with ⟨C, hC, h⟩
  let hhomeo : Homeomorph H H := (Homeomorph.mulLeft a⁻¹).trans (Homeomorph.mulRight b⁻¹)
  refine ⟨hhomeo '' C, hC.image hhomeo.continuous, fun g hg => ?_⟩
  rcases h (a * g * b) hg with ⟨z, hz, c, hc, hzc⟩
  refine ⟨z, hz, a⁻¹ * c * b⁻¹, ⟨c, hc, rfl⟩, ?_⟩
  have hcomm : z * a⁻¹ = a⁻¹ * z := (Subgroup.mem_center_iff.mp hz a⁻¹).symm
  calc
    g = a⁻¹ * (a * g * b) * b⁻¹ := by
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    _ = a⁻¹ * (z * c) * b⁻¹ := by rw [hzc]
    _ = (a⁻¹ * z) * c * b⁻¹ := by simp only [mul_assoc]
    _ = (z * a⁻¹) * c * b⁻¹ := by rw [hcomm]
    _ = z * (a⁻¹ * c * b⁻¹) := by simp only [mul_assoc]

private lemma propagate_compactSupportModCenter
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsTDGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (hirr : IsIrreducible π) (hadm : IsAdmissible π)
    {v₀ : V} {ℓ₀ : SmoothDual π}
    (hne : ∃ g : H, matrixCoeff π v₀ ℓ₀ g ≠ 0)
    (hc₀ : HasCompactSupportModCenter (matrixCoeff π v₀ ℓ₀)) :
    ∀ (v : V) (ℓ : SmoothDual π), HasCompactSupportModCenter (matrixCoeff π v ℓ) := by
  rcases hne with ⟨g₀, hg₀⟩
  have hv₀ : v₀ ≠ 0 := fun h => hg₀ (by simp [matrixCoeff, h])
  have hℓ₀ : ℓ₀ ≠ 0 := fun h => hg₀ (by simp [matrixCoeff, h])
  have hstep1 : ∀ v : V, HasCompactSupportModCenter (matrixCoeff π v ℓ₀) := by
    intro v
    have hv_mem : v ∈ Submodule.span k (Set.range (fun g : H => π.toFun g v₀)) := by
      rw [span_orbit_eq_top π hirr hv₀]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_mem
    · rintro _ ⟨h, rfl⟩
      have heq : matrixCoeff π (π.toFun h v₀) ℓ₀ = fun g => matrixCoeff π v₀ ℓ₀ (1 * g * h) := by
        ext g
        simp only [matrixCoeff, one_mul, map_mul, Module.End.mul_apply]
      rw [heq]
      exact hasCompactSupportModCenter_translate hc₀ 1 h
    · have heq : matrixCoeff π (0 : V) ℓ₀ = fun _ => 0 := by
        ext g; simp [matrixCoeff]
      rw [heq]
      exact hasCompactSupportModCenter_zero
    · intro x y _ _ hx hy
      have heq : matrixCoeff π (x + y) ℓ₀ = fun g => matrixCoeff π x ℓ₀ g + matrixCoeff π y ℓ₀ g := by
        ext g; simp [matrixCoeff]
      rw [heq]
      exact hasCompactSupportModCenter_add hx hy
    · intro a x _ hx
      have heq : matrixCoeff π (a • x) ℓ₀ = fun g => a * matrixCoeff π x ℓ₀ g := by
        ext g; simp [matrixCoeff, smul_eq_mul]
      rw [heq]
      exact hasCompactSupportModCenter_smul a hx
  intro v ℓ
  have hirr_dual : IsIrreducible (smoothDualRep π) :=
    isIrreducible_smoothDualRep π hirr hadm
  have hℓ_mem : ℓ ∈ Submodule.span k (Set.range (fun g : H => (smoothDualRep π).toFun g ℓ₀)) := by
    rw [span_orbit_eq_top (smoothDualRep π) hirr_dual hℓ₀]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hℓ_mem
  · rintro _ ⟨h, rfl⟩
    have heq : matrixCoeff π v ((smoothDualRep π).toFun h ℓ₀) =
        fun g => matrixCoeff π v ℓ₀ (h⁻¹ * g * 1) := by
      ext g
      simp only [matrixCoeff, mul_one, map_mul, Module.End.mul_apply]
      rfl
    rw [heq]
    exact hasCompactSupportModCenter_translate (hstep1 v) h⁻¹ 1
  · have heq : matrixCoeff π v (0 : SmoothDual π) = fun _ => 0 := by
      ext g; rfl
    rw [heq]
    exact hasCompactSupportModCenter_zero
  · intro ξ η _ _ hξ hη
    have heq : matrixCoeff π v (ξ + η) = fun g => matrixCoeff π v ξ g + matrixCoeff π v η g := by
      ext g; rfl
    rw [heq]
    exact hasCompactSupportModCenter_add hξ hη
  · intro a ξ _ hξ
    have heq : matrixCoeff π v (a • ξ) = fun g => a * matrixCoeff π v ξ g := by
      ext g; rfl
    rw [heq]
    exact hasCompactSupportModCenter_smul a hξ

/-! ### Part 4: Admissibility from Compact-Modulo-Center Matrix Coefficients -/

private lemma exists_linearIndependent_seq_of_not_finite
    {k : Type} [Field k] {W : Type} [AddCommGroup W] [Module k W]
    {ι : Type} (u : ι → W) (hspan : Submodule.span k (Set.range u) = ⊤)
    (hinf : ¬ Module.Finite k W) :
    ∃ seq : ℕ → ι, LinearIndependent k (fun n : ℕ => u (seq n)) := by
  classical
  have hstep : ∀ (n : ℕ) (f : Fin n → ι),
      ∃ i : ι, u i ∉ Submodule.span k (Set.range (fun j : Fin n => u (f j))) := by
    intro n f
    by_contra hall
    have hall' : ∀ i : ι, u i ∈ Submodule.span k (Set.range (fun j : Fin n => u (f j))) := by
      intro i
      by_contra hi
      exact hall ⟨i, hi⟩
    have htop : Submodule.span k (Set.range (fun j : Fin n => u (f j))) = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall' i
    have hfin_span : Module.Finite k (Submodule.span k (Set.range (fun j : Fin n => u (f j)))) :=
      Module.Finite.span_of_finite k (Set.finite_range _)
    have hfinW : Module.Finite k W := by
      rw [htop] at hfin_span
      exact Module.Finite.equiv Submodule.topEquiv
    exact hinf hfinW
  let P (n : ℕ) : Type :=
    { f : Fin n → ι //
      ∀ j : Fin n, u (f j) ∉ Submodule.span k
        (Set.range (fun i : Fin j.1 => u (f ⟨i.1, lt_trans i.2 j.2⟩))) }
  let build : (n : ℕ) → P n := fun n =>
    Nat.rec ⟨Fin.elim0, fun j => j.elim0⟩
      (fun m prev =>
        let next := Classical.choose (hstep m prev.1)
        let hnext := Classical.choose_spec (hstep m prev.1)
        let f' : Fin (m + 1) → ι := fun j =>
          if hj : j.1 < m then prev.1 ⟨j.1, hj⟩ else next
        ⟨f', fun j => by
          by_cases hj : j.1 < m
          · have hfj : f' j = prev.1 ⟨j.1, hj⟩ := dif_pos hj
            rw [hfj]
            have hsub : Set.range (fun i : Fin j.1 => u (f' ⟨i.1, lt_trans i.2 j.2⟩)) =
                Set.range (fun i : Fin j.1 => u (prev.1 ⟨i.1, lt_trans i.2 hj⟩)) := by
              ext w; simp only [Set.mem_range]
              constructor
              · rintro ⟨i, rfl⟩
                exact ⟨i, by dsimp only [f']; rw [dif_pos (lt_trans i.2 hj)]⟩
              · rintro ⟨i, rfl⟩
                exact ⟨i, by dsimp only [f']; rw [dif_pos (lt_trans i.2 hj)]⟩
            rw [hsub]
            exact prev.2 ⟨j.1, hj⟩
          · have hfj : f' j = next := dif_neg hj
            have hjeq : j.1 = m := Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.not_lt.mp hj)
            rw [hfj]
            have hsub : Set.range (fun i : Fin j.1 => u (f' ⟨i.1, lt_trans i.2 j.2⟩)) =
                Set.range (fun i : Fin m => u (prev.1 i)) := by
              ext w; simp only [Set.mem_range]
              constructor
              · rintro ⟨i, rfl⟩
                have him : i.1 < m := by omega
                refine ⟨⟨i.1, him⟩, ?_⟩
                dsimp only [f']; rw [dif_pos him]
              · rintro ⟨i, rfl⟩
                have hij : i.1 < j.1 := by omega
                refine ⟨⟨i.1, hij⟩, ?_⟩
                dsimp only [f']; rw [dif_pos i.2]
            rw [hsub]
            exact hnext⟩) n
  have hbuild_ext : ∀ (m n : ℕ) (h : m < n),
      (build n).1 ⟨m, h⟩ = (build (m + 1)).1 (Fin.last m) := by
    intro m n
    induction n with
    | zero => intro h; exact (Nat.not_lt_zero m h).elim
    | succ n ih =>
      intro h
      by_cases hmn : m < n
      · change (if hm : m < n then (build n).1 ⟨m, hm⟩ else _) = _
        rw [dif_pos hmn]
        exact ih hmn
      · have hmeq : m = n := Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hmn)
        subst hmeq
        rfl
  let seq : ℕ → ι := fun n => (build (n + 1)).1 (Fin.last n)
  refine ⟨seq, linearIndependent_iff'.mpr fun s c hsum i hi => ?_⟩
  by_contra hci
  let s_nz := s.filter (fun j => c j ≠ 0)
  have hs_ne : s_nz.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  let m := s_nz.max' hs_ne
  have hm_mem : m ∈ s_nz := Finset.max'_mem s_nz hs_ne
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hsum_nz : ∑ j ∈ s_nz, c j • u (seq j) = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    have h0 : c j = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
    rw [h0, zero_smul]
  have hsplit : c m • u (seq m) + ∑ j ∈ s_nz.erase m, c j • u (seq j) = 0 := by
    rw [Finset.add_sum_erase s_nz (fun j => c j • u (seq j)) hm_mem, hsum_nz]
  have hu_eq : u (seq m) = -(c m)⁻¹ • ∑ j ∈ s_nz.erase m, c j • u (seq j) := by
    have h1 : c m • u (seq m) = -(∑ j ∈ s_nz.erase m, c j • u (seq j)) :=
      eq_neg_of_add_eq_zero_left hsplit
    calc
      u (seq m) = (c m)⁻¹ • (c m • u (seq m)) := by rw [inv_smul_smul₀ hcm]
      _ = (c m)⁻¹ • (-(∑ j ∈ s_nz.erase m, c j • u (seq j))) := by rw [h1]
      _ = -(c m)⁻¹ • ∑ j ∈ s_nz.erase m, c j • u (seq j) := by rw [smul_neg, neg_smul]
  have hmem_span : u (seq m) ∈ Submodule.span k
      (Set.range (fun j : Fin m => u ((build (m + 1)).1 ⟨j.1, lt_trans j.2 (Nat.lt_succ_self m)⟩))) := by
    rw [hu_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => ?_)
    have hj_ne : j ≠ m := (Finset.mem_erase.mp hj).1
    have hj_le : j ≤ m := Finset.le_max' s_nz j (Finset.mem_erase.mp hj).2
    have hj_lt : j < m := lt_of_le_of_ne hj_le hj_ne
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj_lt⟩, ?_⟩)
    dsimp only
    congr 1
    exact hbuild_ext j (m + 1) (lt_trans hj_lt (Nat.lt_succ_self m))
  exact (build (m + 1)).2 (Fin.last m) hmem_span

private lemma isAdmissible_of_compactSupportModCenter
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsTDGroup H]
    {k : Type} [Field k] [CharZero k]
    {V : Type} [AddCommGroup V] [Module k V]
    (π : SmoothRep H k V) (hirr : IsIrreducible π)
    {ω : Subgroup.center H →* kˣ} (hω : HasCentralCharacter π ω)
    {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hcomp : ∀ ℓ : SmoothDual π, HasCompactSupportModCenter (matrixCoeff π v₀ ℓ)) :
    IsAdmissible π := by
  classical
  intro K hKc hKo
  by_contra hinf
  let orbitProj : H → fixedSubspace π K :=
    fun g => ⟨avgProj π K hKc (π.toFun g v₀), avgProj_mem_fixed π K hKc _⟩
  have hspan_top : Submodule.span k (Set.range orbitProj) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    have hw_mem : w.1 ∈ Submodule.span k (Set.range (fun g : H => π.toFun g v₀)) := by
      rw [span_orbit_eq_top π hirr hv₀]; trivial
    let pK : V →ₗ[k] fixedSubspace π K :=
      LinearMap.codRestrict (fixedSubspace π K) (avgProj π K hKc) (avgProj_mem_fixed π K hKc)
    have hpw : pK w.1 = w := Subtype.ext (avgProj_eq_self π K hKc hKo w.2)
    rw [← hpw]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_mem
    · rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨g, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx
  rcases exists_linearIndependent_seq_of_not_finite orbitProj hspan_top hinf with ⟨seq, hlin⟩
  rcases exists_dual_eq_one_on_linearIndependent hlin with ⟨φ, hφ⟩
  let ℓ := (levelKDualEquiv π K hKc hKo).symm φ
  have hmc_one : ∀ n : ℕ, matrixCoeff π v₀ ℓ.1 (seq n) = 1 := fun n => by
    change ℓ.1.1 (π.toFun (seq n) v₀) = 1
    rw [← dual_apply_avgProj π K hKc ℓ.2 (π.toFun (seq n) v₀)]
    have h1 : (levelKDualEquiv π K hKc hKo ℓ) (orbitProj (seq n)) = φ (orbitProj (seq n)) := by
      rw [LinearEquiv.apply_symm_apply]
    change (levelKDualEquiv π K hKc hKo ℓ) (orbitProj (seq n)) = 1
    rw [h1, hφ n]
  rcases hcomp ℓ.1 with ⟨C, hCc, hC⟩
  rcases π.smooth v₀ with ⟨K₀, _, hK₀o, hK₀⟩
  have hcov : C ⊆ ⋃ x : H, (fun y => x * y) '' (K₀ : Set H) := fun c _ =>
    Set.mem_iUnion.mpr ⟨c, 1, K₀.one_mem, mul_one c⟩
  have hopen : ∀ x : H, IsOpen ((fun y => x * y) '' (K₀ : Set H)) :=
    fun x => (Homeomorph.mulLeft x).isOpenMap _ hK₀o
  rcases hCc.elim_finite_subcover (fun x : H => (fun y => x * y) '' (K₀ : Set H)) hopen hcov
    with ⟨s, hs⟩
  let imgS : Finset (fixedSubspace π K) := s.image orbitProj
  let M : Submodule k (fixedSubspace π K) := Submodule.span k (imgS : Set (fixedSubspace π K))
  have hseq_mem : ∀ n : ℕ, orbitProj (seq n) ∈ M := fun n => by
    have hne : matrixCoeff π v₀ ℓ.1 (seq n) ≠ 0 := by rw [hmc_one n]; exact one_ne_zero
    rcases hC (seq n) hne with ⟨z, hz, c, hcC, hseq_eq⟩
    rcases Set.mem_iUnion₂.mp (hs hcC) with ⟨x, hxs, y, hyK₀, hxy⟩
    have hact : π.toFun (seq n) v₀ = (ω ⟨z, hz⟩ : k) • π.toFun x v₀ := by
      rw [hseq_eq, ← hxy, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
          hK₀ y hyK₀, hω ⟨z, hz⟩]
    have hproj_eq : orbitProj (seq n) = (ω ⟨z, hz⟩ : k) • orbitProj x := by
      apply Subtype.ext
      change avgProj π K hKc (π.toFun (seq n) v₀) = (ω ⟨z, hz⟩ : k) • avgProj π K hKc (π.toFun x v₀)
      rw [hact, map_smul]
    rw [hproj_eq]
    exact M.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem orbitProj hxs)))
  have : Module.Finite k M := Module.Finite.span_of_finite k imgS.finite_toSet
  have hfinrank_le : Module.finrank k M ≤ s.card := by
    have hle : Module.finrank k M ≤ imgS.card := by
      simpa using finrank_span_le_card (R := k) (imgS : Set (fixedSubspace π K))
    exact le_trans hle Finset.card_image_le
  let m := s.card + 1
  let fM : Fin m → M := fun i => ⟨orbitProj (seq i.1), hseq_mem i.1⟩
  have hfM_lin : LinearIndependent k fM := by
    have hcomp_lin : LinearIndependent k (fun i : Fin m => orbitProj (seq i.1)) :=
      hlin.comp (fun i : Fin m => i.1) (fun _ _ h => Fin.ext h)
    exact hcomp_lin.of_comp M.subtype
  have hle_m : m ≤ Module.finrank k M := by
    simpa [Fintype.card_fin] using hfM_lin.fintype_card_le_finrank
  omega

end OMA.P_mo_292663

theorem OMA.solution : type_of% @OMA.S_mo_292663.main := by
  intro H _ _ _ _ k _ _ V _ _ π
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K hKc hKo
    exact ⟨OMA.P_mo_292663.levelKDualEquiv π K hKc hKo⟩
  · exact OMA.P_mo_292663.isIrreducible_smoothDualRep π
  · rintro hirr hadm ⟨v₀, ℓ₀, hne, hc₀⟩
    exact OMA.P_mo_292663.propagate_compactSupportModCenter π hirr hadm hne hc₀
  · rintro hirr ⟨ω, hω⟩ ⟨v₀, hv₀, hcomp⟩
    have hadm : OMA.S_mo_292663.IsAdmissible π :=
      OMA.P_mo_292663.isAdmissible_of_compactSupportModCenter π hirr hω hv₀ hcomp
    refine ⟨hadm, ?_⟩
    rcases OMA.P_mo_292663.exists_smoothDual_ne_zero π hv₀ with ⟨ℓ₀, hℓ₀⟩
    have hne : ∃ g : H, OMA.S_mo_292663.matrixCoeff π v₀ ℓ₀ g ≠ 0 :=
      ⟨1, by simpa [OMA.S_mo_292663.matrixCoeff] using hℓ₀⟩
    exact OMA.P_mo_292663.propagate_compactSupportModCenter π hirr hadm hne (hcomp ℓ₀)
