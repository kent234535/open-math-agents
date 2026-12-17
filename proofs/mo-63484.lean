import OMAStatements.S_mo_63484

open OMA.S_mo_63484

namespace OMA.P_mo_63484

-- ============================================================================
-- 1. Abelian Group and Symplectic Form Helpers
-- ============================================================================

private theorem add_zero (V : SymplecticModule) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem neg_add (V : SymplecticModule) (x : V.Carrier) :
    V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg]

private theorem add_left_cancel (V : SymplecticModule) {x y z : V.Carrier}
    (h : V.add x y = V.add x z) : y = z := by
  have h1 : V.add (V.neg x) (V.add x y) = V.add (V.neg x) (V.add x z) := congrArg (V.add (V.neg x)) h
  rw [← V.add_assoc, ← V.add_assoc, neg_add, V.zero_add, V.zero_add] at h1
  exact h1

private theorem neg_unique (V : SymplecticModule) {x y : V.Carrier}
    (h : V.add x y = V.zero) : y = V.neg x := by
  apply add_left_cancel V (x := x)
  rw [h, V.add_neg]

private theorem neg_neg (V : SymplecticModule) (x : V.Carrier) :
    V.neg (V.neg x) = x := by
  exact (neg_unique V (neg_add V x)).symm

private theorem neg_add_distrib (V : SymplecticModule) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  symm
  apply neg_unique V
  calc
    V.add (V.add x y) (V.add (V.neg x) (V.neg y))
        = V.add x (V.add y (V.add (V.neg x) (V.neg y))) := V.add_assoc _ _ _
    _ = V.add x (V.add (V.add (V.neg x) (V.neg y)) y) := by rw [V.add_comm y]
    _ = V.add x (V.add (V.neg x) (V.add (V.neg y) y)) := by rw [V.add_assoc]
    _ = V.add x (V.add (V.neg x) V.zero) := by rw [neg_add]
    _ = V.add x (V.neg x) := by rw [add_zero]
    _ = V.zero := V.add_neg x

private theorem neg_sub (V : SymplecticModule) (x y : V.Carrier) :
    V.neg (smSub V x y) = smSub V y x := by
  dsimp only [smSub]
  rw [neg_add_distrib, neg_neg, V.add_comm]

private theorem sub_self (V : SymplecticModule) (x : V.Carrier) :
    smSub V x x = V.zero :=
  V.add_neg x

private theorem add_sub_eq (V : SymplecticModule) (x y : V.Carrier) :
    V.add x (smSub V y x) = y := by
  dsimp only [smSub]
  rw [V.add_comm y (V.neg x), ← V.add_assoc, V.add_neg, V.zero_add]

private theorem sub_sub_eq (V : SymplecticModule) (x y : V.Carrier) :
    smSub V y (smSub V y x) = x := by
  dsimp only [smSub]
  rw [neg_add_distrib, neg_neg, ← V.add_assoc, V.add_neg, V.zero_add]

private theorem map_zero {V : SymplecticModule} (A : SymplecticAuto V) :
    A.toFun V.zero = V.zero := by
  apply add_left_cancel V (x := A.toFun V.zero)
  rw [← A.map_add, V.zero_add, add_zero]

private theorem map_neg {V : SymplecticModule} (A : SymplecticAuto V) (x : V.Carrier) :
    A.toFun (V.neg x) = V.neg (A.toFun x) := by
  apply neg_unique V
  rw [← A.map_add, V.add_neg, map_zero]

private theorem map_sub {V : SymplecticModule} (A : SymplecticAuto V) (x y : V.Carrier) :
    A.toFun (smSub V x y) = smSub V (A.toFun x) (A.toFun y) := by
  dsimp only [smSub]
  rw [A.map_add, map_neg]

private theorem inv_map_omega {V : SymplecticModule} (A : SymplecticAuto V) (x y : V.Carrier) :
    V.omega (A.invFun x) (A.invFun y) = V.omega x y :=
  (autoInv A).map_omega x y

private theorem omega_zero_right (V : SymplecticModule) (x : V.Carrier) :
    V.omega x V.zero = 0 := by
  have h := V.omega_add_right x V.zero V.zero
  rw [V.zero_add] at h
  omega

private theorem omega_sub_left (V : SymplecticModule) (x y z : V.Carrier) :
    V.omega (smSub V x y) z = V.omega x z - V.omega y z := by
  dsimp only [smSub]
  rw [V.omega_add_left, V.omega_neg_left]
  omega

private theorem omega_sub_right (V : SymplecticModule) (x y z : V.Carrier) :
    V.omega x (smSub V y z) = V.omega x y - V.omega x z := by
  dsimp only [smSub]
  rw [V.omega_add_right, V.omega_neg_right]
  omega

private theorem kernel_eq {V : SymplecticModule} {A B : SymplecticAuto V}
    {u : V.Carrier × V.Carrier} (hu : InMeyerKernel A B u) :
    smSub V (A.invFun u.1) u.1 = smSub V u.2 (B.toFun u.2) := by
  have h1 : V.add (smSub V (B.toFun u.2) u.2) (smSub V (A.invFun u.1) u.1) = V.zero := by
    rw [V.add_comm]
    exact hu
  have h2 := neg_unique V h1
  rw [neg_sub] at h2
  exact h2

-- ============================================================================
-- 2. Main Algebraic Properties of the Meyer Signature Form
-- ============================================================================

private theorem meyer_symm_core (V : SymplecticModule)
    (x₁ y₁ x₂ y₂ z₁ z₂ : V.Carrier)
    (hA : V.omega (V.add x₁ z₁) (V.add x₂ z₂) = V.omega x₁ x₂)
    (hB : V.omega (smSub V y₁ z₁) (smSub V y₂ z₂) = V.omega y₁ y₂) :
    V.omega (V.add x₁ y₁) z₂ = V.omega (V.add x₂ y₂) z₁ := by
  rw [V.omega_add_left, V.omega_add_right, V.omega_add_right] at hA
  rw [omega_sub_left, omega_sub_right, omega_sub_right] at hB
  have hskew₁ : V.omega z₁ x₂ = - V.omega x₂ z₁ := V.omega_skew z₁ x₂
  have hskew₂ : V.omega z₁ y₂ = - V.omega y₂ z₁ := V.omega_skew z₁ y₂
  rw [V.omega_add_left, V.omega_add_left]
  omega

private theorem meyer_symm (V : SymplecticModule) (A B : SymplecticAuto V)
    (u v : V.Carrier × V.Carrier)
    (hu : InMeyerKernel A B u) (hv : InMeyerKernel A B v) :
    meyerForm B u v = meyerForm B v u := by
  apply meyer_symm_core V u.1 u.2 v.1 v.2
    (smSub V u.2 (B.toFun u.2)) (smSub V v.2 (B.toFun v.2))
  · have hAx₁ : V.add u.1 (smSub V u.2 (B.toFun u.2)) = A.invFun u.1 := by
      rw [← kernel_eq hu, add_sub_eq]
    have hAx₂ : V.add v.1 (smSub V v.2 (B.toFun v.2)) = A.invFun v.1 := by
      rw [← kernel_eq hv, add_sub_eq]
    rw [hAx₁, hAx₂, inv_map_omega]
  · rw [sub_sub_eq, sub_sub_eq, B.map_omega]

private theorem meyer_biadd (V : SymplecticModule) (B : SymplecticAuto V)
    (u₁ u₂ v₁ v₂ : V.Carrier × V.Carrier) :
    meyerForm B (V.add u₁.1 u₂.1, V.add u₁.2 u₂.2) v₁ = meyerForm B u₁ v₁ + meyerForm B u₂ v₁ ∧
    meyerForm B u₁ (V.add v₁.1 v₂.1, V.add v₁.2 v₂.2) = meyerForm B u₁ v₁ + meyerForm B u₁ v₂ := by
  constructor
  · dsimp only [meyerForm]
    have hadd : V.add (V.add u₁.1 u₂.1) (V.add u₁.2 u₂.2) =
        V.add (V.add u₁.1 u₁.2) (V.add u₂.1 u₂.2) := by
      rw [V.add_assoc, ← V.add_assoc u₂.1 u₁.2 u₂.2, V.add_comm u₂.1 u₁.2,
          V.add_assoc u₁.2 u₂.1 u₂.2, ← V.add_assoc]
    rw [hadd, V.omega_add_left]
  · dsimp only [meyerForm]
    have hsub : smSub V (V.add v₁.2 v₂.2) (B.toFun (V.add v₁.2 v₂.2)) =
        V.add (smSub V v₁.2 (B.toFun v₁.2)) (smSub V v₂.2 (B.toFun v₂.2)) := by
      dsimp only [smSub]
      rw [B.map_add, neg_add_distrib]
      rw [V.add_assoc, ← V.add_assoc v₂.2 (V.neg (B.toFun v₁.2)) (V.neg (B.toFun v₂.2)),
          V.add_comm v₂.2 (V.neg (B.toFun v₁.2)),
          V.add_assoc (V.neg (B.toFun v₁.2)) v₂.2 (V.neg (B.toFun v₂.2)), ← V.add_assoc]
    rw [hsub, V.omega_add_right]

private theorem meyer_conj (V : SymplecticModule) (P A B : SymplecticAuto V)
    (u v : V.Carrier × V.Carrier) (hu : InMeyerKernel A B u) :
    InMeyerKernel (autoConj P A) (autoConj P B) (P.toFun u.1, P.toFun u.2) ∧
    meyerForm (autoConj P B) (P.toFun u.1, P.toFun u.2) (P.toFun v.1, P.toFun v.2) =
      meyerForm B u v := by
  constructor
  · dsimp only [InMeyerKernel, autoConj, autoComp, autoInv]
    rw [P.left_inv, P.left_inv, ← map_sub P, ← map_sub P, ← P.map_add]
    have h0 : V.add (smSub V (A.invFun u.1) u.1) (smSub V (B.toFun u.2) u.2) = V.zero := hu
    rw [h0, map_zero]
  · dsimp only [meyerForm, autoConj, autoComp, autoInv]
    rw [P.left_inv, ← P.map_add, ← map_sub P, P.map_omega]

private theorem meyer_inv_skew (V : SymplecticModule) (A B : SymplecticAuto V)
    (u v : V.Carrier × V.Carrier)
    (hu : InMeyerKernel A B u) (hv : InMeyerKernel A B v) :
    InMeyerKernel (autoInv B) (autoInv A) (u.2, u.1) ∧
    meyerForm (autoInv A) (u.2, u.1) (v.2, v.1) = - meyerForm B u v := by
  constructor
  · dsimp only [InMeyerKernel, autoInv]
    rw [V.add_comm]
    exact hu
  · dsimp only [meyerForm, autoInv]
    rw [V.add_comm u.2 u.1]
    have hker : smSub V v.1 (A.invFun v.1) = V.neg (smSub V v.2 (B.toFun v.2)) := by
      rw [← kernel_eq hv, neg_sub]
    rw [hker, V.omega_neg_right]

private theorem meyer_vanish (V : SymplecticModule) (A B : SymplecticAuto V)
    (u v : V.Carrier × V.Carrier) :
    (InMeyerKernel (autoId V) B v → meyerForm B u v = 0) ∧
    meyerForm (autoId V) u v = 0 ∧
    (InMeyerKernel A (autoInv A) u → meyerForm (autoInv A) u v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    dsimp only [meyerForm]
    have hker := kernel_eq hv
    dsimp only [autoId] at hker
    rw [sub_self] at hker
    rw [← hker, omega_zero_right]
  · dsimp only [meyerForm, autoId]
    rw [sub_self, omega_zero_right]
  · intro hu
    dsimp only [InMeyerKernel, autoInv] at hu
    have hsum : smSub V (A.invFun (V.add u.1 u.2)) (V.add u.1 u.2) = V.zero := by
      dsimp only [smSub] at hu ⊢
      rw [A.inv_map_add, neg_add_distrib]
      rw [V.add_assoc, ← V.add_assoc (A.invFun u.2) (V.neg u.1) (V.neg u.2),
          V.add_comm (A.invFun u.2) (V.neg u.1),
          V.add_assoc (V.neg u.1) (A.invFun u.2) (V.neg u.2), ← V.add_assoc]
      exact hu
    have hfix : A.invFun (V.add u.1 u.2) = V.add u.1 u.2 := by
      calc
        A.invFun (V.add u.1 u.2)
            = V.add (V.add u.1 u.2) (smSub V (A.invFun (V.add u.1 u.2)) (V.add u.1 u.2)) :=
              (add_sub_eq V (V.add u.1 u.2) (A.invFun (V.add u.1 u.2))).symm
        _ = V.add (V.add u.1 u.2) V.zero := by rw [hsum]
        _ = V.add u.1 u.2 := add_zero V _
    dsimp only [meyerForm, autoInv]
    rw [omega_sub_right]
    have h1 : V.omega (V.add u.1 u.2) (A.invFun v.2) = V.omega (V.add u.1 u.2) v.2 := by
      calc
        V.omega (V.add u.1 u.2) (A.invFun v.2)
            = V.omega (A.invFun (V.add u.1 u.2)) (A.invFun v.2) :=
              congrArg (fun t => V.omega t (A.invFun v.2)) hfix.symm
        _ = V.omega (V.add u.1 u.2) v.2 := inv_map_omega A (V.add u.1 u.2) v.2
    rw [h1]
    omega

private theorem meyer_direct_sum (V₁ V₂ : SymplecticModule)
    (B₁ : SymplecticAuto V₁) (B₂ : SymplecticAuto V₂)
    (x₁ y₁ x₂ y₂ : V₁.Carrier) (x₁' y₁' x₂' y₂' : V₂.Carrier) :
    meyerForm (autoDirectSum B₁ B₂) ((x₁, x₁'), (y₁, y₁')) ((x₂, x₂'), (y₂, y₂')) =
      meyerForm B₁ (x₁, y₁) (x₂, y₂) + meyerForm B₂ (x₁', y₁') (x₂', y₂') :=
  rfl

end OMA.P_mo_63484

theorem OMA.solution : type_of% @OMA.S_mo_63484.main :=
  ⟨OMA.P_mo_63484.meyer_symm,
   OMA.P_mo_63484.meyer_biadd,
   OMA.P_mo_63484.meyer_conj,
   OMA.P_mo_63484.meyer_inv_skew,
   OMA.P_mo_63484.meyer_vanish,
   OMA.P_mo_63484.meyer_direct_sum⟩
