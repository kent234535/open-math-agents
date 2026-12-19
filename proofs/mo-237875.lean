import OMAStatements.S_mo_237875
import Mathlib.Init

/-!
# Proof for MO-237875: Is this Grothendieck trace map an isomorphism?

All auxiliary lemmas are `private`. We prove:
1. Universal sufficiency via chain homotopy equivalence over any commutative ring `R`.
2. Universal equivalence `IsQuasiIso (grothendieckTraceMap ...) ↔ IsQuasiIso pullback`
   under `IsInjectiveDualizing` and `IsFaithfulDualizing`.
3. Arithmetic base `Z/1Z` triviality, Baer self-injectivity of `Z/mZ` on cyclic modules
   `Z/dZ` (`d ∣ m`), and Matlis faithfulness on `Z/dZ`.
4. Explicit chain homotopy equivalence for `Bl_0(A^2_R) → A^2_R` over any ring `R`.
5. Explicit non-isomorphism of `Tr_g` for the `H^2(P^2_R, O(-3))` obstruction over any
   nontrivial ring `R` (instantiated at `Z` and `Z/mZ` for `m ≥ 2`).
-/

open OMA.S_mo_237875

namespace OMA.P_mo_237875

/-! ## Elementary Ring and Module Identities -/

private theorem ring_add_zero (R : CommRingData) (a : R.carrier) :
    R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : CommRingData) (a : R.carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_neg_zero (R : CommRingData) :
    R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [ring_add_zero] at h
  exact h

private theorem ring_neg_add (R : CommRingData) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
    rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
        ring_add_right_neg, ring_add_zero, ring_add_right_neg]
  have h2 := congrArg (R.add (R.neg (R.add a b))) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, ring_add_zero] at h2
  exact h2.symm

private theorem ring_mul_zero (R : CommRingData) (r : R.carrier) :
    R.mul r R.zero = R.zero := by
  have h1 : R.add (R.mul r R.zero) (R.mul r R.zero) = R.mul r R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul r R.zero))) h1
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

private theorem ring_neg_mul (R : CommRingData) (r a : R.carrier) :
    R.neg (R.mul r a) = R.mul r (R.neg a) := by
  have h : R.add (R.mul r a) (R.mul r (R.neg a)) = R.zero := by
    rw [← R.left_distrib, ring_add_right_neg, ring_mul_zero]
  have h2 := congrArg (R.add (R.neg (R.mul r a))) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, ring_add_zero] at h2
  exact h2.symm

private theorem mod_add_zero {R : CommRingData} (M : ModuleData R) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {R : CommRingData} (M : ModuleData R) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_neg_zero {R : CommRingData} (M : ModuleData R) :
    M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [mod_add_zero] at h
  exact h

private theorem mod_neg_neg {R : CommRingData} (M : ModuleData R) (x : M.carrier) :
    M.neg (M.neg x) = x := by
  have h := congrArg (M.add (M.neg (M.neg x))) (M.add_left_neg x)
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, mod_add_zero] at h
  exact h.symm

private theorem mod_neg_add {R : CommRingData} (M : ModuleData R) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h : M.add (M.add x y) (M.add (M.neg x) (M.neg y)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
        mod_add_right_neg, mod_add_zero, mod_add_right_neg]
  have h2 := congrArg (M.add (M.neg (M.add x y))) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, mod_add_zero] at h2
  exact h2.symm

private theorem mod_zero_smul {R : CommRingData} (M : ModuleData R) (x : M.carrier) :
    M.smul R.zero x = M.zero := by
  have h1 : M.add (M.smul R.zero x) (M.smul R.zero x) = M.smul R.zero x := by
    rw [← M.add_smul, R.zero_add]
  have h2 := congrArg (M.add (M.neg (M.smul R.zero x))) h1
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2

private theorem mod_sub_eq_zero {R : CommRingData} (M : ModuleData R) {x y : M.carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h2 := congrArg (fun t => M.add t y) h
  rw [M.add_assoc, M.add_left_neg, mod_add_zero, M.zero_add] at h2
  exact h2

private theorem linMap_map_zero {R : CommRingData} {M N : ModuleData R} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  have h1 : N.add (f.toFun M.zero) (f.toFun M.zero) = f.toFun M.zero := by
    rw [← f.map_add, M.zero_add]
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2

private theorem linMap_map_neg {R : CommRingData} {M N : ModuleData R} (f : LinMap M N)
    (x : M.carrier) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h : N.add (f.toFun x) (f.toFun (M.neg x)) = N.zero := by
    rw [← f.map_add, mod_add_right_neg, linMap_map_zero]
  have h2 := congrArg (N.add (N.neg (f.toFun x))) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add, mod_add_zero] at h2
  exact h2

private theorem linMap_ext {R : CommRingData} {M N : ModuleData R} {f g : LinMap M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [LinMap.mk.injEq]; exact funext h

/-! ## Part 1: Universal Sufficiency via Chain Homotopy Equivalence -/

private theorem part1_homotopy_sufficiency
    (R : CommRingData) (C : CochainComplex R) (ω : ModuleData R) (d : Int)
    (pullback : CochainMap (concentratedZero R (regModule R)) C)
    (heqv : Nonempty (ChainHomotopyEquiv (concentratedZero R (regModule R)) C pullback)) :
    IsQuasiIso (grothendieckTraceMap R C ω d pullback) := by
  rcases heqv with ⟨eqv⟩
  let A := concentratedZero R (regModule R)
  constructor
  · -- Injective on H^{n+1}(Tr_g)
    intro n ψ hcoc hcob
    rcases hcob with ⟨η, hη⟩
    have step : ∀ (k m p : Int) (h1 : k + 1 = m) (h2 : m + 1 = p)
        (ψ' : LinMap (C.obj m) ω) (η' : LinMap (A.obj p) ω),
        (dualDiffAux C ω h1).toFun ψ' = (homModule R (C.obj k) ω).zero →
        (dualDiffAux A ω h2).toFun η' = compLinMap ψ' (pullback.f m) →
        ∃ ξ : LinMap (C.obj p) ω, (dualDiffAux C ω h2).toFun ξ = ψ' := by
      intro k m p h1 h2 ψ' η' hcoc' hη'
      subst h1; subst h2
      have hcoc_pt : ∀ z : (C.obj k).carrier, ψ'.toFun ((C.d k).toFun z) = ω.zero := by
        intro z
        have h0 := congrArg (fun f => f.toFun z) hcoc'
        exact h0
      have hη_pt : ∀ a : (A.obj (k + 1)).carrier,
          η'.toFun ((A.d (k + 1)).toFun a) = ψ'.toFun ((pullback.f (k + 1)).toFun a) := by
        intro a
        have h0 := congrArg (fun f => f.toFun a) hη'
        exact h0
      let ξ1 : LinMap (C.obj (k + 1 + 1)) ω := compLinMap η' (eqv.inv.f (k + 1 + 1))
      let ξ2 : LinMap (C.obj (k + 1 + 1)) ω := compLinMap ψ' (eqv.hD (k + 1))
      let ξ : LinMap (C.obj (k + 1 + 1)) ω :=
        (homModule R (C.obj (k + 1 + 1)) ω).add ξ1
          ((homModule R (C.obj (k + 1 + 1)) ω).neg ξ2)
      refine ⟨ξ, ?_⟩
      apply linMap_ext
      intro y
      have hri := congrArg ψ'.toFun (eqv.right_inv k y)
      rw [ψ'.map_add, linMap_map_neg, ψ'.map_add, hcoc_pt ((eqv.hD k).toFun y), ω.zero_add] at hri
      have hcomm : (A.d (k + 1)).toFun ((eqv.inv.f (k + 1)).toFun y) =
          (eqv.inv.f (k + 1 + 1)).toFun ((C.d (k + 1)).toFun y) :=
        eqv.inv.comm (k + 1) y
      have hlhs : η'.toFun ((eqv.inv.f (k + 1 + 1)).toFun ((C.d (k + 1)).toFun y)) =
          ψ'.toFun ((pullback.f (k + 1)).toFun ((eqv.inv.f (k + 1)).toFun y)) := by
        rw [← hcomm, hη_pt]
      change ω.add (η'.toFun ((eqv.inv.f (k + 1 + 1)).toFun ((C.d (k + 1)).toFun y)))
          (ω.neg (ψ'.toFun ((eqv.hD (k + 1)).toFun ((C.d (k + 1)).toFun y)))) = ψ'.toFun y
      rw [hlhs]
      have hsolve := congrArg (fun t => ω.add (ω.add t (ψ'.toFun y))
          (ω.neg (ψ'.toFun ((eqv.hD (k + 1)).toFun ((C.d (k + 1)).toFun y))))) hri
      rw [ω.add_assoc (ψ'.toFun ((pullback.f (k + 1)).toFun ((eqv.inv.f (k + 1)).toFun y))),
          ω.add_left_neg, mod_add_zero] at hsolve
      rw [ω.add_comm (ψ'.toFun ((eqv.hD (k + 1)).toFun ((C.d (k + 1)).toFun y))) (ψ'.toFun y),
          ω.add_assoc, mod_add_right_neg, mod_add_zero] at hsolve
      exact hsolve
    exact step (d - (n + 1 + 1)) (d - (n + 1)) (d - n) (by omega) (by omega) ψ η hcoc hη
  · -- Surjective on H^{n+1}(Tr_g)
    intro n β hcoc
    have step : ∀ (k m p : Int) (h1 : k + 1 = m) (h2 : m + 1 = p)
        (β' : LinMap (A.obj m) ω),
        (dualDiffAux A ω h1).toFun β' = (homModule R (A.obj k) ω).zero →
        ∃ ψ' : LinMap (C.obj m) ω,
          (dualDiffAux C ω h1).toFun ψ' = (homModule R (C.obj k) ω).zero ∧
          ∃ η' : LinMap (A.obj p) ω,
            (dualDiffAux A ω h2).toFun η' =
              (homModule R (A.obj m) ω).add (compLinMap ψ' (pullback.f m))
                ((homModule R (A.obj m) ω).neg β') := by
      intro k m p h1 h2 β' hcoc'
      subst h1; subst h2
      have hcoc_pt : ∀ a : (A.obj k).carrier, β'.toFun ((A.d k).toFun a) = ω.zero := by
        intro a
        exact congrArg (fun f => f.toFun a) hcoc'
      let ψ' : LinMap (C.obj (k + 1)) ω := compLinMap β' (eqv.inv.f (k + 1))
      refine ⟨ψ', ?_, compLinMap β' (eqv.hC (k + 1)), ?_⟩
      · apply linMap_ext
        intro z
        change β'.toFun ((eqv.inv.f (k + 1)).toFun ((C.d k).toFun z)) = ω.zero
        rw [← eqv.inv.comm k z, hcoc_pt]
      · apply linMap_ext
        intro a
        change β'.toFun ((eqv.hC (k + 1)).toFun ((A.d (k + 1)).toFun a)) =
          ω.add (β'.toFun ((eqv.inv.f (k + 1)).toFun ((pullback.f (k + 1)).toFun a)))
            (ω.neg (β'.toFun a))
        have hli := congrArg β'.toFun (eqv.left_inv k a)
        rw [β'.map_add, linMap_map_neg, β'.map_add, hcoc_pt ((eqv.hC k).toFun a),
            ω.zero_add] at hli
        exact hli.symm
    exact step (d - (n + 1 + 1)) (d - (n + 1)) (d - n) (by omega) (by omega) β hcoc

/-! ## Part 2: Universal Equivalence for Injective Faithful Dualizing Modules -/

private def kerSubmodule {R : CommRingData} {M N : ModuleData R} (f : LinMap M N) :
    ModuleData R where
  carrier := { x : M.carrier // f.toFun x = N.zero }
  zero := ⟨M.zero, linMap_map_zero f⟩
  add := fun x y => ⟨M.add x.val y.val, by rw [f.map_add, x.property, y.property, N.zero_add]⟩
  neg := fun x => ⟨M.neg x.val, by rw [linMap_map_neg, x.property, mod_neg_zero]⟩
  smul := fun r x => ⟨M.smul r x.val, by
    rw [f.map_smul, x.property]
    have h1 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.smul r N.zero := by
      rw [← N.smul_add, N.zero_add]
    have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
    rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2⟩
  add_assoc := fun _ _ _ => Subtype.ext (M.add_assoc _ _ _)
  zero_add := fun _ => Subtype.ext (M.zero_add _)
  add_comm := fun _ _ => Subtype.ext (M.add_comm _ _)
  add_left_neg := fun _ => Subtype.ext (M.add_left_neg _)
  one_smul := fun _ => Subtype.ext (M.one_smul _)
  mul_smul := fun r s _ => Subtype.ext (M.mul_smul r s _)
  smul_add := fun r _ _ => Subtype.ext (M.smul_add r _ _)
  add_smul := fun r s _ => Subtype.ext (M.add_smul r s _)

private def sumLinMap {R : CommRingData} {M1 M2 N : ModuleData R}
    (f : LinMap M1 N) (g : LinMap M2 N) : LinMap (prodModule M1 M2) N where
  toFun := fun p => N.add (f.toFun p.1) (g.toFun p.2)
  map_add := fun p q => by
    dsimp only [prodModule]
    rw [f.map_add, g.map_add, N.add_assoc, ← N.add_assoc (f.toFun q.1),
        N.add_comm (f.toFun q.1) (g.toFun p.2), N.add_assoc (g.toFun p.2), ← N.add_assoc]
  map_smul := fun r p => by
    dsimp only [prodModule]
    rw [f.map_smul, g.map_smul, N.smul_add]

private theorem concZero_d_eq_zero (R : CommRingData) (M : ModuleData R) (n : Int)
    (x : ((concentratedZero R M).obj n).carrier) :
    ((concentratedZero R M).d n).toFun x = ((concentratedZero R M).obj (n + 1)).zero := rfl

private theorem part2_dualizing_equiv
    (R : CommRingData) (C : CochainComplex R) (ω : ModuleData R) (d : Int)
    (pullback : CochainMap (concentratedZero R (regModule R)) C)
    (hInj : IsInjectiveDualizing R ω) (hFaith : IsFaithfulDualizing R ω) :
    IsQuasiIso (grothendieckTraceMap R C ω d pullback) ↔ IsQuasiIso pullback := by
  let A := concentratedZero R (regModule R)
  constructor
  · -- (→): Tr_g is a quasi-isomorphism implies pullback is a quasi-isomorphism
    intro hTr
    constructor
    · -- Injective on H^{n+1}(pullback)
      intro n a _ hcob
      rcases hcob with ⟨z, hz⟩
      refine ⟨(A.obj n).zero, ?_⟩
      rw [concZero_d_eq_zero]
      apply Classical.byContradiction
      intro hne
      have hne' : a ≠ (A.obj (n + 1)).zero := fun h => hne h.symm
      have hnot : ¬ ∃ u : (zeroModule R).carrier,
          (zeroLinMap (zeroModule R) (A.obj (n + 1))).toFun u = a := by
        rintro ⟨_, hu⟩
        exact hne' hu.symm
      rcases hFaith (zeroModule R) (A.obj (n + 1)) (zeroLinMap _ _) a hnot with ⟨β, _, hβa⟩
      have step : ∀ (q : Int) (hq : d - (q + 1) = n + 1),
          ∃ ψ : LinMap (C.obj (n + 1)) ω,
            (∀ w : (C.obj n).carrier, ψ.toFun ((C.d n).toFun w) = ω.zero) ∧
            ∀ x : (A.obj (n + 1)).carrier, ψ.toFun ((pullback.f (n + 1)).toFun x) = β.toFun x := by
        intro q hq
        let βq : LinMap (A.obj (d - (q + 1))) ω := hq.symm ▸ β
        have hβcoc : IsCocycle (dualComplex R A ω d) (q + 1) βq := by
          have step0 : ∀ (k m : Int) (heq : k + 1 = m) (φ : LinMap (A.obj m) ω),
              (dualDiffAux A ω heq).toFun φ = (homModule R (A.obj k) ω).zero := by
            intro k m heq φ; subst heq
            apply linMap_ext; intro u
            change φ.toFun ((A.d k).toFun u) = ω.zero
            rw [concZero_d_eq_zero, linMap_map_zero]
          exact step0 (d - (q + 1 + 1)) (d - (q + 1)) (by omega) βq
        rcases hTr.2 q βq hβcoc with ⟨ψ0, hψ0coc, ⟨η0, hη0⟩⟩
        have hη0_zero : (dualDiffAux A ω (show d - (q + 1) + 1 = d - q by omega)).toFun η0 =
            (homModule R (A.obj (d - (q + 1))) ω).zero := by
          have step0 : ∀ (k m : Int) (heq : k + 1 = m) (φ : LinMap (A.obj m) ω),
              (dualDiffAux A ω heq).toFun φ = (homModule R (A.obj k) ω).zero := by
            intro k m heq φ; subst heq
            apply linMap_ext; intro u
            change φ.toFun ((A.d k).toFun u) = ω.zero
            rw [concZero_d_eq_zero, linMap_map_zero]
          exact step0 (d - (q + 1)) (d - q) (by omega) η0
        have hη0' : (homModule R (A.obj (d - (q + 1))) ω).zero =
            (homModule R (A.obj (d - (q + 1))) ω).add (compLinMap ψ0 (pullback.f (d - (q + 1))))
              ((homModule R (A.obj (d - (q + 1))) ω).neg βq) :=
          hη0_zero.symm.trans hη0
        have heq_map : compLinMap ψ0 (pullback.f (d - (q + 1))) = βq :=
          mod_sub_eq_zero (homModule R (A.obj (d - (q + 1))) ω) hη0'.symm
        have hcoc_eq : ∀ (k m : Int) (heq : k + 1 = m) (φ : LinMap (C.obj m) ω),
            (dualDiffAux C ω heq).toFun φ = (homModule R (C.obj k) ω).zero →
            ∀ w : (C.obj k).carrier, φ.toFun (heq ▸ (C.d k).toFun w) = ω.zero := by
          intro k m heq φ hφ w; subst heq
          exact congrArg (fun f => f.toFun w) hφ
        have hψ_coc_raw := hcoc_eq (d - (q + 1 + 1)) (d - (q + 1)) (by omega) ψ0 hψ0coc
        have hq2 : d - (q + 1 + 1) = n := by omega
        refine ⟨hq ▸ ψ0, ?_, ?_⟩
        · intro w
          have hstep : ∀ (k m : Int) (hk : k = n) (hm : m = n + 1) (hkm : k + 1 = m)
              (φ : LinMap (C.obj m) ω),
              (∀ u : (C.obj k).carrier, φ.toFun (hkm ▸ (C.d k).toFun u) = ω.zero) →
              (hm ▸ φ).toFun ((C.d n).toFun w) = ω.zero := by
            intro k m hk hm hkm φ hφ; subst hk; subst hm
            exact hφ w
          exact hstep (d - (q + 1 + 1)) (d - (q + 1)) hq2 hq (by omega) ψ0 hψ_coc_raw
        · intro x
          have hstep : ∀ (m : Int) (hm : m = n + 1) (φ : LinMap (C.obj m) ω),
              compLinMap φ (pullback.f m) = (hm.symm ▸ β) →
              (hm ▸ φ).toFun ((pullback.f (n + 1)).toFun x) = β.toFun x := by
            intro m hm φ hφ; subst hm
            exact congrArg (fun f => f.toFun x) hφ
          exact hstep (d - (q + 1)) hq ψ0 heq_map
      rcases step (d - (n + 1) - 1) (by omega) with ⟨ψ, hψd, hψp⟩
      have h0 : β.toFun a = ω.zero := by
        rw [← hψp a, ← hz, hψd z]
      exact hβa h0
    · -- Surjective on H^{n+1}(pullback)
      intro n y hycoc
      let F : LinMap (prodModule (A.obj (n + 1)) (C.obj n)) (C.obj (n + 1)) :=
        sumLinMap (pullback.f (n + 1)) (C.d n)
      have hex : ∃ p : (prodModule (A.obj (n + 1)) (C.obj n)).carrier, F.toFun p = y := by
        apply Classical.byContradiction
        intro hnot
        rcases hFaith _ _ F y hnot with ⟨ψ, hψ0, hψy⟩
        have hψp : ∀ a : (A.obj (n + 1)).carrier, ψ.toFun ((pullback.f (n + 1)).toFun a) = ω.zero := by
          intro a
          have h := hψ0 (a, (C.obj n).zero)
          change ψ.toFun ((C.obj (n + 1)).add ((pullback.f (n + 1)).toFun a)
              ((C.d n).toFun (C.obj n).zero)) = ω.zero at h
          rw [linMap_map_zero, mod_add_zero] at h
          exact h
        have hψd : ∀ z : (C.obj n).carrier, ψ.toFun ((C.d n).toFun z) = ω.zero := by
          intro z
          have h := hψ0 ((A.obj (n + 1)).zero, z)
          change ψ.toFun ((C.obj (n + 1)).add ((pullback.f (n + 1)).toFun (A.obj (n + 1)).zero)
              ((C.d n).toFun z)) = ω.zero at h
          rw [linMap_map_zero, (C.obj (n + 1)).zero_add] at h
          exact h
        have step : ∀ (q : Int) (hq : d - (q + 1) = n + 1),
            ∃ η : LinMap (C.obj (n + 1 + 1)) ω,
              ∀ u : (C.obj (n + 1)).carrier, η.toFun ((C.d (n + 1)).toFun u) = ψ.toFun u := by
          intro q hq
          let ψq : LinMap (C.obj (d - (q + 1))) ω := hq.symm ▸ ψ
          have hq1 : d - (q + 1 + 1) = n := by omega
          have hq2 : d - q = n + 1 + 1 := by omega
          have hcoc : IsCocycle (dualComplex R C ω d) (q + 1) ψq := by
            have hstep : ∀ (k m : Int) (hk : k = n) (hm : m = n + 1) (hkm : k + 1 = m),
                (dualDiffAux C ω hkm).toFun (hm.symm ▸ ψ) = (homModule R (C.obj k) ω).zero := by
              intro k m hk hm hkm; subst hk; subst hm
              apply linMap_ext; intro z; exact hψd z
            exact hstep (d - (q + 1 + 1)) (d - (q + 1)) hq1 hq (by omega)
          have hcob : IsCoboundaryAtSucc (dualComplex R A ω d) q
              (((grothendieckTraceMap R C ω d pullback).f (q + 1)).toFun ψq) := by
            refine ⟨(homModule R (A.obj (d - q)) ω).zero, ?_⟩
            have hstep : ∀ (m p : Int) (hm : m = n + 1) (hmp : m + 1 = p),
                (dualDiffAux A ω hmp).toFun (homModule R (A.obj p) ω).zero =
                  compLinMap (hm.symm ▸ ψ) (pullback.f m) := by
              intro m p hm hmp; subst hm; subst hmp
              apply linMap_ext; intro a
              exact (hψp a).symm
            exact hstep (d - (q + 1)) (d - q) hq (by omega)
          rcases hTr.1 q ψq hcoc hcob with ⟨η0, hη0⟩
          refine ⟨hq2 ▸ η0, ?_⟩
          intro u
          have hstep : ∀ (m p : Int) (hm : m = n + 1) (hp : p = n + 1 + 1) (hmp : m + 1 = p)
              (η' : LinMap (C.obj p) ω),
              (dualDiffAux C ω hmp).toFun η' = (hm.symm ▸ ψ) →
              (hp ▸ η').toFun ((C.d (n + 1)).toFun u) = ψ.toFun u := by
            intro m p hm hp hmp η' hη'; subst hm; subst hp
            exact congrArg (fun f => f.toFun u) hη'
          exact hstep (d - (q + 1)) (d - q) hq hq2 (by omega) η0 hη0
        rcases step (d - (n + 1) - 1) (by omega) with ⟨η, hη⟩
        have h0 : ψ.toFun y = ω.zero := by
          rw [← hη y, hycoc, linMap_map_zero]
        exact hψy h0
      rcases hex with ⟨⟨a, z⟩, haz⟩
      refine ⟨a, concZero_d_eq_zero R (regModule R) (n + 1) a, ⟨(C.obj n).neg z, ?_⟩⟩
      change (C.obj (n + 1)).add ((pullback.f (n + 1)).toFun a) ((C.d n).toFun z) = y at haz
      rw [linMap_map_neg]
      have h := congrArg (fun t => (C.obj (n + 1)).add t ((C.obj (n + 1)).neg y)) haz
      rw [mod_add_right_neg] at h
      have h2 := congrArg (fun t => (C.obj (n + 1)).add ((C.obj (n + 1)).neg ((C.d n).toFun z)) t) h
      rw [mod_add_zero] at h2
      rw [(C.obj (n + 1)).add_assoc, (C.obj (n + 1)).add_comm ((C.d n).toFun z),
          ← (C.obj (n + 1)).add_assoc ((pullback.f (n + 1)).toFun a),
          ← (C.obj (n + 1)).add_assoc ((C.obj (n + 1)).neg ((C.d n).toFun z)),
          (C.obj (n + 1)).add_comm ((C.obj (n + 1)).neg ((C.d n).toFun z)),
          (C.obj (n + 1)).add_assoc, (C.obj (n + 1)).add_comm ((C.obj (n + 1)).neg ((C.d n).toFun z)),
          mod_add_right_neg, mod_add_zero] at h2
      exact h2.symm
  · -- (←): pullback is a quasi-isomorphism implies Tr_g is a quasi-isomorphism
    intro hPb
    constructor
    · -- Injective on H^{n+1}(Tr_g)
      intro n ψ hcoc hcob
      rcases hcob with ⟨η0, hη0⟩
      have step : ∀ (k m p : Int) (h1 : k + 1 = m) (h2 : m + 1 = p)
          (ψ' : LinMap (C.obj m) ω) (η' : LinMap (A.obj p) ω),
          (dualDiffAux C ω h1).toFun ψ' = (homModule R (C.obj k) ω).zero →
          (dualDiffAux A ω h2).toFun η' = compLinMap ψ' (pullback.f m) →
          ∃ ξ : LinMap (C.obj p) ω, (dualDiffAux C ω h2).toFun ξ = ψ' := by
        intro k m p h1 h2 ψ' η' hcoc' hη'
        subst h1; subst h2
        have hψd : ∀ z : (C.obj k).carrier, ψ'.toFun ((C.d k).toFun z) = ω.zero :=
          fun z => congrArg (fun f => f.toFun z) hcoc'
        have hψp : ∀ a : (A.obj (k + 1)).carrier,
            ψ'.toFun ((pullback.f (k + 1)).toFun a) = ω.zero := by
          intro a
          have h0 := congrArg (fun f => f.toFun a) hη'
          change η'.toFun ((A.d (k + 1)).toFun a) = ψ'.toFun ((pullback.f (k + 1)).toFun a) at h0
          rw [concZero_d_eq_zero, linMap_map_zero] at h0
          exact h0.symm
        let F : LinMap (prodModule (A.obj (k + 1)) (C.obj k)) (C.obj (k + 1)) :=
          sumLinMap (pullback.f (k + 1)) (C.d k)
        have hcomp : ∀ u, (C.d (k + 1)).toFun (F.toFun u) = (C.obj (k + 1 + 1)).zero := by
          rintro ⟨a, z⟩
          change (C.d (k + 1)).toFun ((C.obj (k + 1)).add ((pullback.f (k + 1)).toFun a)
              ((C.d k).toFun z)) = (C.obj (k + 1 + 1)).zero
          rw [(C.d (k + 1)).map_add, pullback.comm (k + 1) a, concZero_d_eq_zero,
              linMap_map_zero, C.d_sq k z, (C.obj (k + 1 + 1)).zero_add]
        have hexact : ∀ y, (C.d (k + 1)).toFun y = (C.obj (k + 1 + 1)).zero →
            ∃ u, F.toFun u = y := by
          intro y hy
          rcases hPb.2 k y hy with ⟨a, _, ⟨z, hz⟩⟩
          refine ⟨(a, (C.obj k).neg z), ?_⟩
          change (C.obj (k + 1)).add ((pullback.f (k + 1)).toFun a)
              ((C.d k).toFun ((C.obj k).neg z)) = y
          rw [linMap_map_neg, hz, mod_neg_add, mod_neg_neg,
              (C.obj (k + 1)).add_comm ((C.obj (k + 1)).neg _),
              ← (C.obj (k + 1)).add_assoc, (C.obj (k + 1)).add_comm _ y,
              (C.obj (k + 1)).add_assoc, mod_add_right_neg, mod_add_zero]
        have hvanish : ∀ u, ψ'.toFun (F.toFun u) = ω.zero := by
          rintro ⟨a, z⟩
          change ψ'.toFun ((C.obj (k + 1)).add ((pullback.f (k + 1)).toFun a)
              ((C.d k).toFun z)) = ω.zero
          rw [ψ'.map_add, hψp a, hψd z, ω.zero_add]
        rcases hInj _ _ _ F (C.d (k + 1)) hcomp hexact ψ' hvanish with ⟨ξ, hξ⟩
        refine ⟨ξ, ?_⟩
        apply linMap_ext
        intro y
        exact hξ y
      exact step (d - (n + 1 + 1)) (d - (n + 1)) (d - n) (by omega) (by omega) ψ η0 hcoc hη0
    · -- Surjective on H^{n+1}(Tr_g)
      intro n β _
      have step : ∀ (k m p : Int) (h1 : k + 1 = m) (h2 : m + 1 = p)
          (β' : LinMap (A.obj m) ω),
          ∃ ψ' : LinMap (C.obj m) ω,
            (dualDiffAux C ω h1).toFun ψ' = (homModule R (C.obj k) ω).zero ∧
            ∃ η' : LinMap (A.obj p) ω,
              (dualDiffAux A ω h2).toFun η' =
                (homModule R (A.obj m) ω).add (compLinMap ψ' (pullback.f m))
                  ((homModule R (A.obj m) ω).neg β') := by
        intro k m p h1 h2 β'
        subst h1; subst h2
        let K := kerSubmodule (C.d k)
        let M := prodModule (A.obj (k + 1)) (C.obj k)
        let f : LinMap K M :=
          { toFun := fun z => ((A.obj (k + 1)).zero, z.val)
            map_add := fun _ _ => Prod.ext ((A.obj (k + 1)).zero_add _).symm rfl
            map_smul := fun r _ => Prod.ext (by
              have h1 : (A.obj (k + 1)).add ((A.obj (k + 1)).smul r (A.obj (k + 1)).zero)
                  ((A.obj (k + 1)).smul r (A.obj (k + 1)).zero) =
                  (A.obj (k + 1)).smul r (A.obj (k + 1)).zero := by
                rw [← (A.obj (k + 1)).smul_add, (A.obj (k + 1)).zero_add]
              have h2 := congrArg ((A.obj (k + 1)).add
                ((A.obj (k + 1)).neg ((A.obj (k + 1)).smul r (A.obj (k + 1)).zero))) h1
              rw [← (A.obj (k + 1)).add_assoc, (A.obj (k + 1)).add_left_neg,
                  (A.obj (k + 1)).zero_add] at h2
              exact h2.symm) rfl }
        let g : LinMap M (C.obj (k + 1)) := sumLinMap (pullback.f (k + 1)) (C.d k)
        let ψM : LinMap M ω :=
          { toFun := fun u => β'.toFun u.1
            map_add := fun u v => β'.map_add u.1 v.1
            map_smul := fun r u => β'.map_smul r u.1 }
        have hcomp : ∀ z : K.carrier, g.toFun (f.toFun z) = (C.obj (k + 1)).zero := by
          intro z
          change (C.obj (k + 1)).add ((pullback.f (k + 1)).toFun (A.obj (k + 1)).zero)
              ((C.d k).toFun z.val) = (C.obj (k + 1)).zero
          rw [linMap_map_zero, z.property, (C.obj (k + 1)).zero_add]
        have hexact : ∀ u : M.carrier, g.toFun u = (C.obj (k + 1)).zero →
            ∃ z : K.carrier, f.toFun z = u := by
          rintro ⟨a, z⟩ huz
          change (C.obj (k + 1)).add ((pullback.f (k + 1)).toFun a) ((C.d k).toFun z) =
              (C.obj (k + 1)).zero at huz
          have hpa : (C.d k).toFun ((C.obj k).neg z) = (pullback.f (k + 1)).toFun a := by
            rw [linMap_map_neg]
            have h := congrArg (fun t => (C.obj (k + 1)).add t ((C.obj (k + 1)).neg ((C.d k).toFun z))) huz
            rw [(C.obj (k + 1)).add_assoc, mod_add_right_neg, mod_add_zero,
                (C.obj (k + 1)).zero_add] at h
            exact h.symm
          have ha0 : a = (A.obj (k + 1)).zero := by
            rcases hPb.1 k a (concZero_d_eq_zero R (regModule R) (k + 1) a)
                ⟨(C.obj k).neg z, hpa⟩ with ⟨u0, hu0⟩
            rw [concZero_d_eq_zero] at hu0
            exact hu0.symm
          have hdz : (C.d k).toFun z = (C.obj (k + 1)).zero := by
            rw [ha0, linMap_map_zero, (C.obj (k + 1)).zero_add] at huz
            exact huz
          refine ⟨⟨z, hdz⟩, ?_⟩
          exact Prod.ext ha0.symm rfl
        have hvanish : ∀ z : K.carrier, ψM.toFun (f.toFun z) = ω.zero := by
          intro _; exact linMap_map_zero β'
        rcases hInj K M (C.obj (k + 1)) f g hcomp hexact ψM hvanish with ⟨ψ', hψ'⟩
        refine ⟨ψ', ?_, (homModule R (A.obj (k + 1 + 1)) ω).zero, ?_⟩
        · apply linMap_ext; intro z
          have hz := hψ' ((A.obj (k + 1)).zero, z)
          change ψ'.toFun ((C.obj (k + 1)).add ((pullback.f (k + 1)).toFun (A.obj (k + 1)).zero)
              ((C.d k).toFun z)) = β'.toFun (A.obj (k + 1)).zero at hz
          rw [linMap_map_zero, (C.obj (k + 1)).zero_add, linMap_map_zero] at hz
          exact hz
        · apply linMap_ext; intro a
          have ha := hψ' (a, (C.obj k).zero)
          change ψ'.toFun ((C.obj (k + 1)).add ((pullback.f (k + 1)).toFun a)
              ((C.d k).toFun (C.obj k).zero)) = β'.toFun a at ha
          rw [linMap_map_zero, mod_add_zero] at ha
          change ω.zero = ω.add (ψ'.toFun ((pullback.f (k + 1)).toFun a)) (ω.neg (β'.toFun a))
          rw [ha, mod_add_right_neg]
      exact step (d - (n + 1 + 1)) (d - (n + 1)) (d - n) (by omega) (by omega) β

/-! ## Part 3: Arithmetic Base Z / m Z (Triviality for m=1, Baer Self-Injectivity, Matlis Faithfulness) -/

private theorem zmod1_module_eq_zero (M : ModuleData (zmodRing 1 (Nat.le_refl 1)))
    (x : M.carrier) : x = M.zero := by
  have h10 : (zmodRing 1 (Nat.le_refl 1)).one = (zmodRing 1 (Nat.le_refl 1)).zero := by
    apply Fin.ext; rfl
  rw [← M.one_smul x, h10, mod_zero_smul]

private theorem part3a_zmod1_trivial
    (C : CochainComplex (zmodRing 1 (Nat.le_refl 1)))
    (ω : ModuleData (zmodRing 1 (Nat.le_refl 1))) (d : Int)
    (pullback : CochainMap (concentratedZero (zmodRing 1 (Nat.le_refl 1))
      (regModule (zmodRing 1 (Nat.le_refl 1)))) C) :
    IsQuasiIso (grothendieckTraceMap (zmodRing 1 (Nat.le_refl 1)) C ω d pullback) := by
  let T := grothendieckTraceMap (zmodRing 1 (Nat.le_refl 1)) C ω d pullback
  constructor
  · intro n x _ _
    refine ⟨((dualComplex (zmodRing 1 (Nat.le_refl 1)) C ω d).obj n).zero, ?_⟩
    rw [zmod1_module_eq_zero _ x, linMap_map_zero]
  · intro n y _
    refine ⟨((dualComplex (zmodRing 1 (Nat.le_refl 1)) C ω d).obj (n + 1)).zero, ?_,
            ⟨((dualComplex (zmodRing 1 (Nat.le_refl 1)) _ ω d).obj n).zero, ?_⟩⟩
    · exact linMap_map_zero _
    · rw [linMap_map_zero]
      exact (zmod1_module_eq_zero _ _).symm

private theorem part3b_zmod_baer_self_injective
    (m d : Nat) (hm : m ≥ 1) (hd : d ≥ 1) (hdvd : d ∣ m)
    (φ : LinMap (zmodCyclicModule m d hm hd hdvd) (regModule (zmodRing m hm))) :
    ∃ c : (zmodRing m hm).carrier,
      ∀ x : (zmodCyclicModule m d hm hd hdvd).carrier,
        φ.toFun x = ⟨(c.val * ((m / d) * x.val)) % m, Nat.mod_lt _ hm⟩ := by
  let M := zmodCyclicModule m d hm hd hdvd
  let R := zmodRing m hm
  let q : Nat := m / d
  have hqm : d * q = m := Nat.mul_div_cancel' hdvd
  let g : M.carrier := ⟨1 % d, Nat.mod_lt 1 hd⟩
  let y : R.carrier := φ.toFun g
  have hdy : (d * y.val) % m = 0 := by
    have hsmul : M.smul ⟨d % m, Nat.mod_lt d hm⟩ g = M.zero := by
      apply Fin.ext; dsimp only [M, zmodCyclicModule, g]
      have h1 : (d % m) % d = 0 := by
        rw [Nat.mod_mod_of_dvd d hdvd, Nat.mod_self]
      rw [Nat.mul_mod, h1, Nat.zero_mul, Nat.zero_mod]
    have hφ := φ.map_smul ⟨d % m, Nat.mod_lt d hm⟩ g
    rw [hsmul, linMap_map_zero] at hφ
    have hval := congrArg Fin.val hφ
    dsimp only [R, regModule, zmodRing, y] at hval
    rw [Nat.mod_mul_mod] at hval
    exact hval.symm
  have hqdvd : q ∣ y.val := by
    have hmdvd : m ∣ d * y.val := Nat.dvd_of_mod_eq_zero hdy
    rcases hmdvd with ⟨t, ht⟩
    have ht' : d * y.val = d * (q * t) := by rw [← Nat.mul_assoc, hqm]; exact ht
    have hy : y.val = q * t := Nat.eq_of_mul_eq_mul_left hd ht'
    exact ⟨t, hy⟩
  let c : R.carrier := ⟨(y.val / q) % m, Nat.mod_lt _ hm⟩
  have hcq : c.val * q = y.val := by
    have hq_pos : q ≥ 1 := by
      rcases hdvd with ⟨k, rfl⟩
      have hk : k ≥ 1 := by
        cases k with
        | zero => simp only [Nat.mul_zero] at hm; omega
        | succ k' => omega
      have hqk : d * (d * k / d) = d * k := hqm
      have : d * k / d = k := Nat.eq_of_mul_eq_mul_left hd hqk
      omega
    have hlt : y.val / q < m := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) y.isLt
    dsimp only [c]
    rw [Nat.mod_eq_of_lt hlt, Nat.div_mul_cancel hqdvd]
  refine ⟨c, ?_⟩
  intro x
  have hx_eq : x = M.smul ⟨x.val % m, Nat.mod_lt x.val hm⟩ g := by
    apply Fin.ext; dsimp only [M, zmodCyclicModule, g]
    have h1 : (x.val % m) % d = x.val % d := Nat.mod_mod_of_dvd x.val hdvd
    rw [Nat.mul_mod, h1, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one, Nat.mod_eq_of_lt x.isLt]
  have hφx : φ.toFun x =
      (regModule (zmodRing m hm)).smul ⟨x.val % m, Nat.mod_lt x.val hm⟩ (φ.toFun g) :=
    (congrArg φ.toFun hx_eq).trans (φ.map_smul ⟨x.val % m, Nat.mod_lt x.val hm⟩ g)
  rw [hφx]
  apply Fin.ext; dsimp only [R, regModule, zmodRing, y, q]
  rw [Nat.mod_mul_mod, ← hcq]
  have hcomm : x.val * (c.val * (m / d)) = c.val * ((m / d) * x.val) := by
    rw [Nat.mul_comm x.val, Nat.mul_assoc]
  rw [hcomm]

private theorem part3c_zmod_matlis_faithful
    (m d : Nat) (hm : m ≥ 1) (hd : d ≥ 1) (hdvd : d ∣ m)
    (x : (zmodCyclicModule m d hm hd hdvd).carrier)
    (hx : x ≠ (zmodCyclicModule m d hm hd hdvd).zero) :
    ∃ ψ : LinMap (zmodCyclicModule m d hm hd hdvd) (regModule (zmodRing m hm)),
      ψ.toFun x ≠ (zmodRing m hm).zero := by
  let q : Nat := m / d
  have hqm : d * q = m := Nat.mul_div_cancel' hdvd
  let ψ : LinMap (zmodCyclicModule m d hm hd hdvd) (regModule (zmodRing m hm)) :=
    { toFun := fun t => ⟨(q * t.val) % m, Nat.mod_lt _ hm⟩
      map_add := fun a b => by
        apply Fin.ext; dsimp only [zmodCyclicModule, regModule, zmodRing]
        have hmod : q * ((a.val + b.val) % d) % m = (q * (a.val + b.val)) % m := by
          have hdiv := Nat.div_add_mod (a.val + b.val) d
          have hmul : q * (a.val + b.val) = q * ((a.val + b.val) % d) + m * ((a.val + b.val) / d) := by
            calc q * (a.val + b.val)
                = q * (d * ((a.val + b.val) / d) + (a.val + b.val) % d) := by rw [hdiv]
              _ = q * (d * ((a.val + b.val) / d)) + q * ((a.val + b.val) % d) := Nat.mul_add _ _ _
              _ = (d * q) * ((a.val + b.val) / d) + q * ((a.val + b.val) % d) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm q d]
              _ = m * ((a.val + b.val) / d) + q * ((a.val + b.val) % d) := by rw [hqm]
              _ = q * ((a.val + b.val) % d) + m * ((a.val + b.val) / d) := Nat.add_comm _ _
          rw [hmul, Nat.add_mul_mod_self_left]
        rw [hmod, Nat.mul_add, Nat.add_mod]
      map_smul := fun r a => by
        apply Fin.ext; dsimp only [zmodCyclicModule, regModule, zmodRing]
        have hmod : q * ((r.val * a.val) % d) % m = (q * (r.val * a.val)) % m := by
          have hdiv := Nat.div_add_mod (r.val * a.val) d
          have hmul : q * (r.val * a.val) = q * ((r.val * a.val) % d) + m * ((r.val * a.val) / d) := by
            calc q * (r.val * a.val)
                = q * (d * ((r.val * a.val) / d) + (r.val * a.val) % d) := by rw [hdiv]
              _ = q * (d * ((r.val * a.val) / d)) + q * ((r.val * a.val) % d) := Nat.mul_add _ _ _
              _ = (d * q) * ((r.val * a.val) / d) + q * ((r.val * a.val) % d) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm q d]
              _ = m * ((r.val * a.val) / d) + q * ((r.val * a.val) % d) := by rw [hqm]
              _ = q * ((r.val * a.val) % d) + m * ((r.val * a.val) / d) := Nat.add_comm _ _
          rw [hmul, Nat.add_mul_mod_self_left]
        rw [hmod, Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm q r.val, Nat.mul_assoc] }
  refine ⟨ψ, ?_⟩
  intro h0
  have hval := congrArg Fin.val h0
  dsimp only [ψ, zmodRing] at hval
  have hxpos : 0 < x.val := by
    cases hxv : x.val with
    | zero => exact (hx (Fin.ext hxv)).elim
    | succ _ => exact Nat.succ_pos _
  have hqpos : 0 < q := by
    cases hqv : q with
    | zero => rw [hqv, Nat.mul_zero] at hqm; omega
    | succ _ => exact Nat.succ_pos _
  have hprod_pos : 0 < q * x.val := Nat.mul_pos hqpos hxpos
  have hprod_lt : q * x.val < m := by
    rw [← hqm, Nat.mul_comm d q]
    exact Nat.mul_lt_mul_of_pos_left x.isLt hqpos
  rw [Nat.mod_eq_of_lt hprod_lt] at hval
  omega

/-! ## Part 4: Positive Geometric Witness (Blowup of A^2_R) -/

private def blowupInv0 (R : CommRingData) :
    LinMap (prodModule (blowupU0 R) (blowupU1 R)) (affinePlaneModule R) where
  toFun := fun p =>
    ⟨fun a b => if 0 ≤ b ∧ b ≤ (a : Int) then p.1.val a b else R.zero,
     fun a b h => if_neg h⟩
  map_add := fun p q => Subtype.ext (funext fun a => funext fun b => by
    dsimp only [prodModule, affinePlaneModule, chartModule]
    by_cases h : 0 ≤ b ∧ b ≤ (a : Int)
    · rw [if_pos h, if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, if_neg h, R.zero_add])
  map_smul := fun r p => Subtype.ext (funext fun a => funext fun b => by
    dsimp only [prodModule, affinePlaneModule, chartModule]
    by_cases h : 0 ≤ b ∧ b ≤ (a : Int)
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, ring_mul_zero])

private def blowupInv (R : CommRingData) :
    CochainMap (blowupA2Cech R) (concentratedZero R (affinePlaneModule R)) where
  f := fun n => match n with
    | Int.ofNat 0 => blowupInv0 R
    | _ => zeroLinMap _ _
  comm := fun n _ => by
    match n with
    | Int.ofNat 0 => rfl
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc 0 =>
      apply Subtype.ext; funext a; funext b
      change R.zero = (if 0 ≤ b ∧ b ≤ (a : Int) then R.zero else R.zero)
      by_cases h : 0 ≤ b ∧ b ≤ (a : Int)
      · rw [if_pos h]
      · rw [if_neg h]
    | Int.negSucc (_ + 1) => rfl

private def blowupHomotopy0 (R : CommRingData) :
    LinMap (blowupU01 R) (prodModule (blowupU0 R) (blowupU1 R)) where
  toFun := fun h =>
    (⟨fun a b => if (a : Int) < b then R.neg (h.val a b) else R.zero,
      fun a b hb => by
        have hnot : ¬ ((a : Int) < b) := by omega
        exact if_neg hnot⟩,
     ⟨fun a b => if b ≤ (a : Int) then h.val a b else R.zero,
      fun a b hb => if_neg hb⟩)
  map_add := fun h1 h2 => Prod.ext
    (Subtype.ext (funext fun a => funext fun b => by
      dsimp only [prodModule, blowupU0, blowupU01, chartModule]
      by_cases h : (a : Int) < b
      · simp only [h, ↓reduceIte, ring_neg_add]
      · simp only [h, ↓reduceIte, R.zero_add]))
    (Subtype.ext (funext fun a => funext fun b => by
      dsimp only [prodModule, blowupU1, blowupU01, chartModule]
      by_cases h : b ≤ (a : Int)
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, R.zero_add]))
  map_smul := fun r h1 => Prod.ext
    (Subtype.ext (funext fun a => funext fun b => by
      dsimp only [prodModule, blowupU0, blowupU01, chartModule]
      by_cases h : (a : Int) < b
      · simp only [h, ↓reduceIte, ring_neg_mul]
      · simp only [h, ↓reduceIte, ring_mul_zero]))
    (Subtype.ext (funext fun a => funext fun b => by
      dsimp only [prodModule, blowupU1, blowupU01, chartModule]
      by_cases h : b ≤ (a : Int)
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, ring_mul_zero]))

private theorem part4_blowup_a2 (R : CommRingData) :
    Nonempty (ChainHomotopyEquiv (concentratedZero R (affinePlaneModule R))
      (blowupA2Cech R) (blowupA2Pullback R)) := by
  refine ⟨{
    inv := blowupInv R
    hC := fun _ => zeroLinMap _ _
    hD := fun n => match n with
      | Int.ofNat 0 => blowupHomotopy0 R
      | _ => zeroLinMap _ _
    left_inv := fun n x => by
      match n with
      | Int.negSucc 0 =>
        apply Subtype.ext; funext a; funext b
        change R.add (if 0 ≤ b ∧ b ≤ (a : Int) then x.val a b else R.zero) (R.neg (x.val a b)) =
            R.add R.zero R.zero
        rw [R.zero_add]
        by_cases h : 0 ≤ b ∧ b ≤ (a : Int)
        · rw [if_pos h, ring_add_right_neg]
        · rw [if_neg h, x.property a b h, ring_neg_zero, R.zero_add]
      | Int.ofNat 0 => rfl
      | Int.ofNat (_ + 1) => rfl
      | Int.negSucc (_ + 1) => rfl
    right_inv := fun n y => by
      match n with
      | Int.negSucc 0 =>
        apply Prod.ext
        · apply Subtype.ext; funext a; funext b
          change R.add (if 0 ≤ b ∧ b ≤ (a : Int) then y.1.val a b else R.zero)
              (R.neg (y.1.val a b)) =
            R.add R.zero (if (a : Int) < b then R.neg (R.add (y.1.val a b) (R.neg (y.2.val a b)))
              else R.zero)
          rw [R.zero_add]
          by_cases hlt : (a : Int) < b
          · have hnot : ¬ (0 ≤ b ∧ b ≤ (a : Int)) := by omega
            have hy2 : y.2.val a b = R.zero := y.2.property a b (by omega)
            simp only [hlt, hnot, ↓reduceIte, hy2, ring_neg_zero, ring_add_zero, R.zero_add]
          · by_cases h0 : 0 ≤ b
            · have hle : b ≤ (a : Int) := by omega
              simp only [hlt, h0, hle, and_self, ↓reduceIte, ring_add_right_neg]
            · have hnot : ¬ (0 ≤ b ∧ b ≤ (a : Int)) := fun h => h0 h.1
              have hy1 : y.1.val a b = R.zero := y.1.property a b h0
              simp only [hlt, hnot, ↓reduceIte, hy1, ring_neg_zero, R.zero_add]
        · apply Subtype.ext; funext a; funext b
          change R.add (if 0 ≤ b ∧ b ≤ (a : Int) then y.1.val a b else R.zero)
              (R.neg (y.2.val a b)) =
            R.add R.zero (if b ≤ (a : Int) then R.add (y.1.val a b) (R.neg (y.2.val a b))
              else R.zero)
          rw [R.zero_add]
          by_cases hle : b ≤ (a : Int)
          · by_cases h0 : 0 ≤ b
            · simp only [hle, h0, and_self, ↓reduceIte]
            · have hnot : ¬ (0 ≤ b ∧ b ≤ (a : Int)) := fun h => h0 h.1
              have hy1 : y.1.val a b = R.zero := y.1.property a b h0
              rw [if_neg hnot, if_pos hle, hy1]
          · have hnot : ¬ (0 ≤ b ∧ b ≤ (a : Int)) := fun h => hle h.2
            have hy2 : y.2.val a b = R.zero := y.2.property a b hle
            rw [if_neg hnot, if_neg hle, hy2, ring_neg_zero, R.zero_add]
      | Int.ofNat 0 =>
        apply Subtype.ext; funext a; funext b
        change R.add R.zero (R.neg (y.val a b)) =
          R.add (R.add (if (a : Int) < b then R.neg (y.val a b) else R.zero)
            (R.neg (if b ≤ (a : Int) then y.val a b else R.zero))) R.zero
        rw [R.zero_add, ring_add_zero]
        by_cases hle : b ≤ (a : Int)
        · have hnot : ¬ ((a : Int) < b) := by omega
          simp only [hle, hnot, ↓reduceIte, R.zero_add]
        · have hlt : (a : Int) < b := by omega
          simp only [hle, hlt, ↓reduceIte, ring_neg_zero, ring_add_zero]
      | Int.ofNat (_ + 1) => rfl
      | Int.negSucc (_ + 1) => rfl
  }⟩

/-! ## Part 5: Negative Witness (P^2_R(-3) Gorenstein Obstruction) -/

private def evalNegOne (R : CommRingData) :
    LinMap (p2C2 R) (regModule R) where
  toFun := fun f => f.val (-1) (-1)
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private theorem evalNegOne_vanishes_on_p2Diff1 (R : CommRingData) (p : (p2C1 R).carrier) :
    (evalNegOne R).toFun ((p2Diff1 R).toFun p) = R.zero := by
  change R.add (p.1.val (-1) (-1))
      (R.add (R.neg (p.2.1.val (-1) (-1))) (p.2.2.val (-1) (-1))) = R.zero
  have h1 : p.1.val (-1) (-1) = R.zero := p.1.property (-1) (-1) (by omega)
  have h2 : p.2.1.val (-1) (-1) = R.zero := p.2.1.property (-1) (-1) (by omega)
  have h3 : p.2.2.val (-1) (-1) = R.zero := p.2.2.property (-1) (-1) (by omega)
  rw [h1, h2, h3, ring_neg_zero, R.zero_add, R.zero_add]

private def indicatorNegOne (R : CommRingData) : (p2C2 R).carrier :=
  ⟨fun a b => if a = -1 ∧ b = -1 then R.one else R.zero, fun _ _ h => (h trivial).elim⟩

private theorem part5_gorenstein_obstruction (R : CommRingData) (d : Int)
    (h10 : R.one ≠ R.zero) :
    ¬ IsQuasiIso (grothendieckTraceMap R (gorensteinObstructionComplex R)
      (regModule R) d (gorensteinObstructionPullback R)) := by
  intro hqi
  let C := gorensteinObstructionComplex R
  let A := concentratedZero R (regModule R)
  let pb := gorensteinObstructionPullback R
  let ω := regModule R
  let n : Int := d - 3
  have hdn1 : d - (n + 1) = 2 := by omega
  have hdn2 : d - (n + 1 + 1) = 1 := by omega
  have hdn0 : d - n = 3 := by omega
  have hstep : ∀ (k m p : Int) (hk : k = 1) (hm : m = 2) (hp : p = 3)
      (hkm : k + 1 = m) (hmp : m + 1 = p)
      (h1 : ∀ (ψ : LinMap (C.obj m) ω),
        (dualDiffAux C ω hkm).toFun ψ = (homModule R (C.obj k) ω).zero →
        (∃ η : LinMap (A.obj p) ω, (dualDiffAux A ω hmp).toFun η = compLinMap ψ (pb.f m)) →
        ∃ ξ : LinMap (C.obj p) ω, (dualDiffAux C ω hmp).toFun ξ = ψ),
      False := by
    intro k m p hk hm hp hkm hmp h1
    subst hk; subst hm; subst hp
    let ψ : LinMap (C.obj 2) ω := evalNegOne R
    have hcoc : (dualDiffAux C ω hkm).toFun ψ = (homModule R (C.obj 1) ω).zero := by
      apply linMap_ext
      intro q
      exact evalNegOne_vanishes_on_p2Diff1 R q
    have hcob : ∃ η : LinMap (A.obj 3) ω,
        (dualDiffAux A ω hmp).toFun η = compLinMap ψ (pb.f 2) := by
      refine ⟨zeroLinMap _ _, ?_⟩
      apply linMap_ext
      intro u
      exact (linMap_map_zero ψ).symm
    rcases h1 ψ hcoc hcob with ⟨ξ, hξ⟩
    have hev := congrArg (fun f => f.toFun (indicatorNegOne R)) hξ
    change ξ.toFun ((C.d 2).toFun (indicatorNegOne R)) = (evalNegOne R).toFun (indicatorNegOne R) at hev
    have hlhs : ξ.toFun ((C.d 2).toFun (indicatorNegOne R)) = R.zero := by
      exact linMap_map_zero ξ
    have hrhs : (evalNegOne R).toFun (indicatorNegOne R) = R.one := by
      dsimp only [evalNegOne, indicatorNegOne]
      simp only [and_self, ↓reduceIte]
      rfl
    rw [hlhs, hrhs] at hev
    exact h10 hev.symm
  exact hstep (d - (n + 1 + 1)) (d - (n + 1)) (d - n) hdn2 hdn1 hdn0
    (by omega) (by omega) (hqi.1 n)

private theorem part5b_nontrivial_instances :
    intRing.one ≠ intRing.zero ∧
    ∀ (m : Nat) (hm : m ≥ 2),
      (zmodRing m (Nat.le_trans (by decide : 1 ≤ 2) hm)).one ≠
      (zmodRing m (Nat.le_trans (by decide : 1 ≤ 2) hm)).zero := by
  constructor
  · change (1 : Int) ≠ 0; decide
  · intro m hm h
    have hv := congrArg Fin.val h
    dsimp only [zmodRing] at hv
    have hlt : 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt] at hv
    omega

end OMA.P_mo_237875

theorem OMA.solution : type_of% @OMA.S_mo_237875.main :=
  ⟨OMA.P_mo_237875.part1_homotopy_sufficiency,
   OMA.P_mo_237875.part2_dualizing_equiv,
   OMA.P_mo_237875.part3a_zmod1_trivial,
   OMA.P_mo_237875.part3b_zmod_baer_self_injective,
   OMA.P_mo_237875.part3c_zmod_matlis_faithful,
   OMA.P_mo_237875.part4_blowup_a2,
   OMA.P_mo_237875.part5_gorenstein_obstruction,
   OMA.P_mo_237875.part5b_nontrivial_instances⟩
