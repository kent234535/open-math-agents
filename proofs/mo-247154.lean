import OMAStatements.S_mo_247154

open scoped TensorProduct

namespace OMA.P_mo_247154

open OMA.S_mo_247154

section Helpers

private noncomputable def unitInv {A : Type} [CommRing A] {a : A} (hu : IsUnit a) : A :=
  ((hu.unit⁻¹ : Aˣ) : A)

private lemma unitInv_mul {A : Type} [CommRing A] {a : A} (hu : IsUnit a) :
    unitInv hu * a = 1 := by
  change ((hu.unit⁻¹ : Aˣ) : A) * ((hu.unit : Aˣ) : A) = 1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma mul_unitInv {A : Type} [CommRing A] {a : A} (hu : IsUnit a) :
    a * unitInv hu = 1 := by
  rw [mul_comm, unitInv_mul]

private lemma descentMap_tmul {G A M : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M) (a : A) (m : invSubmodule G A M hEq) :
    descentMap G A M hEq (a ⊗ₜ[invSubring G A] m) = a • (m : M) :=
  rfl

private lemma descentMap_equivariant {G A M : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M) (g : G) (a : A) (m : invSubmodule G A M hEq) :
    descentMap G A M hEq ((g • a) ⊗ₜ[invSubring G A] m) =
      g • descentMap G A M hEq (a ⊗ₜ[invSubring G A] m) := by
  rw [descentMap_tmul, descentMap_tmul, hEq g a (m : M), m.2 g]

private lemma descends_of_bijective {G A M : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M) (hBij : Function.Bijective (descentMap G A M hEq)) :
    Descends G A M :=
  ⟨invSubmodule G A M hEq, inferInstance, inferInstance,
    LinearEquiv.ofBijective (descentMap G A M hEq) hBij,
    fun g a m => descentMap_equivariant hEq g a m⟩

private lemma smul_natCast_eq {G A : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    (g : G) (n : ℕ) : g • (n : A) = (n : A) := by
  induction n with
  | zero => rw [Nat.cast_zero, smul_zero]
  | succ k ih =>
    push_cast
    rw [smul_add, ih, smul_one]

private lemma smul_inv_natCast {G A : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    {n : ℕ} (hu : IsUnit (n : A)) (g : G) :
    g • unitInv hu = unitInv hu := by
  have h1 : g • (unitInv hu * (n : A)) = g • (1 : A) := by
    rw [unitInv_mul]
  rw [smul_mul', smul_natCast_eq, smul_one] at h1
  calc
    g • unitInv hu = (g • unitInv hu) * 1 := (mul_one _).symm
    _ = (g • unitInv hu) * ((n : A) * unitInv hu) := by rw [mul_unitInv]
    _ = ((g • unitInv hu) * (n : A)) * unitInv hu := (mul_assoc _ _ _).symm
    _ = 1 * unitInv hu := by rw [h1]
    _ = unitInv hu := one_mul _

private lemma sum_smul_mem_invSubring {G A : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] (a : A) :
    (∑ g : G, g • a) ∈ invSubring G A := by
  intro h
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro g
  change h • (g • a) = (h * g) • a
  exact (mul_smul h g a).symm

private lemma sum_smul_mem_invSubmodule {G A M : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M) (m : M) :
    (∑ g : G, g • m) ∈ invSubmodule G A M hEq := by
  intro h
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro g
  change h • (g • m) = (h * g) • m
  exact (mul_smul h g m).symm

private noncomputable def reynoldsMap {G A : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] (hu : IsUnit (Fintype.card G : A)) :
    A →ₗ[invSubring G A] invSubring G A where
  toFun a :=
    ⟨unitInv hu * ∑ g : G, g • a, by
      intro h
      rw [smul_mul', smul_inv_natCast hu h, sum_smul_mem_invSubring a h]⟩
  map_add' a b := by
    apply Subtype.ext
    change unitInv hu * ∑ g : G, g • (a + b) =
      unitInv hu * ∑ g : G, g • a + unitInv hu * ∑ g : G, g • b
    simp_rw [smul_add]
    rw [Finset.sum_add_distrib, mul_add]
  map_smul' r a := by
    apply Subtype.ext
    change unitInv hu * ∑ g : G, g • ((r : A) * a) =
      (r : A) * (unitInv hu * ∑ g : G, g • a)
    have hsum : ∑ g : G, g • ((r : A) * a) = (r : A) * ∑ g : G, g • a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_mul', r.2 g]
    rw [hsum, mul_left_comm]

private lemma reynoldsMap_coe {G A : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] (hu : IsUnit (Fintype.card G : A)) (r : invSubring G A) :
    reynoldsMap hu (r : A) = r := by
  apply Subtype.ext
  change unitInv hu * ∑ g : G, g • (r : A) = (r : A)
  have hsum : ∑ g : G, g • (r : A) = (Fintype.card G : A) * (r : A) := by
    have : ∀ g : G, g • (r : A) = (r : A) := fun g => r.2 g
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, unitInv_mul, one_mul]

private noncomputable def tensorAct {G A N : Type} [Group G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup N] [Module (invSubring G A) N] (g : G) :
    (A ⊗[invSubring G A] N) →ₗ[invSubring G A] (A ⊗[invSubring G A] N) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun n => (g • a) ⊗ₜ[invSubring G A] n
          map_add' := fun n₁ n₂ => TensorProduct.tmul_add (g • a) n₁ n₂
          map_smul' := fun r n => by
            change (g • a) ⊗ₜ[invSubring G A] (r • n) = r • ((g • a) ⊗ₜ[invSubring G A] n)
            rw [← TensorProduct.smul_tmul]
            exact (TensorProduct.smul_tmul' r (g • a) n).symm }
      map_add' := fun a₁ a₂ => by
        ext n
        change (g • (a₁ + a₂)) ⊗ₜ[invSubring G A] n =
          (g • a₁) ⊗ₜ[invSubring G A] n + (g • a₂) ⊗ₜ[invSubring G A] n
        rw [smul_add, TensorProduct.add_tmul]
      map_smul' := fun r a => by
        ext n
        change (g • ((r : A) * a)) ⊗ₜ[invSubring G A] n =
          r • ((g • a) ⊗ₜ[invSubring G A] n)
        rw [smul_mul', r.2 g]
        exact (TensorProduct.smul_tmul' r (g • a) n).symm }

private lemma tensorAct_tmul {G A N : Type} [Group G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup N] [Module (invSubring G A) N]
    (g : G) (a : A) (n : N) :
    tensorAct g (a ⊗ₜ[invSubring G A] n) = (g • a) ⊗ₜ[invSubring G A] n :=
  rfl

private lemma tensorAct_mul {G A N : Type} [Group G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup N] [Module (invSubring G A) N]
    (g h : G) (t : A ⊗[invSubring G A] N) :
    tensorAct (g * h) t = tensorAct g (tensorAct h t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a n =>
    rw [tensorAct_tmul, tensorAct_tmul, tensorAct_tmul, mul_smul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]

private lemma tensorAct_smul {G A N : Type} [Group G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup N] [Module (invSubring G A) N]
    (g : G) (a : A) (t : A ⊗[invSubring G A] N) :
    tensorAct g (a • t) = (g • a) • tensorAct g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b n =>
    change tensorAct g ((a * b) ⊗ₜ[invSubring G A] n) =
      (g • a) • ((g • b) ⊗ₜ[invSubring G A] n)
    rw [tensorAct_tmul, smul_mul']
    rfl
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, map_add, smul_add]

private noncomputable def reynoldsTensor {G A N : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup N] [Module (invSubring G A) N]
    (hu : IsUnit (Fintype.card G : A)) :
    (A ⊗[invSubring G A] N) →ₗ[invSubring G A] N :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun n => reynoldsMap hu a • n
          map_add' := fun n₁ n₂ => smul_add _ n₁ n₂
          map_smul' := fun r n => by
            change reynoldsMap hu a • (r • n) = r • (reynoldsMap hu a • n)
            rw [smul_smul, smul_smul, mul_comm] }
      map_add' := fun a₁ a₂ => by
        ext n
        change reynoldsMap hu (a₁ + a₂) • n = reynoldsMap hu a₁ • n + reynoldsMap hu a₂ • n
        rw [map_add, add_smul]
      map_smul' := fun r a => by
        ext n
        change reynoldsMap hu (r • a) • n = r • (reynoldsMap hu a • n)
        rw [map_smul, smul_eq_mul, mul_smul] }

private lemma reynoldsTensor_one_tmul {G A N : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup N] [Module (invSubring G A) N]
    (hu : IsUnit (Fintype.card G : A)) (n : N) :
    reynoldsTensor hu ((1 : A) ⊗ₜ[invSubring G A] n) = n := by
  change reynoldsMap hu (1 : invSubring G A) • n = n
  rw [reynoldsMap_coe hu 1, one_smul]

private lemma one_tmul_reynoldsTensor_eq_avg {G A N : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup N] [Module (invSubring G A) N]
    (hu : IsUnit (Fintype.card G : A)) (t : A ⊗[invSubring G A] N) :
    (1 : A) ⊗ₜ[invSubring G A] reynoldsTensor hu t =
      unitInv hu • ∑ g : G, tensorAct g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a n =>
    change (1 : A) ⊗ₜ[invSubring G A] (reynoldsMap hu a • n) =
      unitInv hu • ∑ g : G, (g • a) ⊗ₜ[invSubring G A] n
    rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    change (((reynoldsMap hu a : invSubring G A) : A) * (1 : A)) ⊗ₜ[invSubring G A] n =
      (unitInv hu * ∑ g : G, g • a) ⊗ₜ[invSubring G A] n
    rw [mul_one]
    rfl
  | add x y hx hy =>
    rw [map_add, TensorProduct.tmul_add, hx, hy]
    simp_rw [map_add]
    rw [Finset.sum_add_distrib, smul_add]

private lemma one_tmul_reynoldsTensor_of_inv {G A N : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup N] [Module (invSubring G A) N]
    (hu : IsUnit (Fintype.card G : A)) {t : A ⊗[invSubring G A] N}
    (ht : ∀ g : G, tensorAct g t = t) :
    (1 : A) ⊗ₜ[invSubring G A] reynoldsTensor hu t = t := by
  rw [one_tmul_reynoldsTensor_eq_avg hu t]
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul A, smul_smul,
    unitInv_mul, one_smul]

end Helpers

section Part1

private lemma bijective_of_descends {G A M : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M) (hu : IsUnit (Fintype.card G : A))
    (hDesc : Descends G A M) : Function.Bijective (descentMap G A M hEq) := by
  rcases hDesc with ⟨N, _, _, e, he⟩
  have he_act : ∀ (g : G) (t : A ⊗[invSubring G A] N), e (tensorAct g t) = g • e t := by
    intro g t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => exact he g a n
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  have hInv : ∀ n : N, e ((1 : A) ⊗ₜ[invSubring G A] n) ∈ invSubmodule G A M hEq := by
    intro n g
    rw [← he g 1 n, smul_one]
  let φ : N →ₗ[invSubring G A] invSubmodule G A M hEq :=
    { toFun := fun n => ⟨e ((1 : A) ⊗ₜ[invSubring G A] n), hInv n⟩
      map_add' := fun n₁ n₂ => by
        apply Subtype.ext
        change e ((1 : A) ⊗ₜ[invSubring G A] (n₁ + n₂)) =
          e ((1 : A) ⊗ₜ[invSubring G A] n₁) + e ((1 : A) ⊗ₜ[invSubring G A] n₂)
        rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r n => by
        apply Subtype.ext
        change e ((1 : A) ⊗ₜ[invSubring G A] (r • n)) =
          (r : A) • e ((1 : A) ⊗ₜ[invSubring G A] n)
        rw [← TensorProduct.smul_tmul, ← map_smul]
        change e (((r : A) * 1) ⊗ₜ[invSubring G A] n) =
          e (((r : A) * 1) ⊗ₜ[invSubring G A] n)
        rfl }
  let ψ : invSubmodule G A M hEq →ₗ[invSubring G A] N :=
    { toFun := fun m => reynoldsTensor hu (e.symm (m : M))
      map_add' := fun m₁ m₂ => by
        change reynoldsTensor hu (e.symm ((m₁ : M) + (m₂ : M))) =
          reynoldsTensor hu (e.symm (m₁ : M)) + reynoldsTensor hu (e.symm (m₂ : M))
        rw [map_add, map_add]
      map_smul' := fun r m => by
        change reynoldsTensor hu (e.symm ((r : A) • (m : M))) =
          r • reynoldsTensor hu (e.symm (m : M))
        rw [map_smul]
        exact (reynoldsTensor hu).map_smul r (e.symm (m : M)) }
  have hψφ : ∀ n : N, ψ (φ n) = n := by
    intro n
    change reynoldsTensor hu (e.symm (e ((1 : A) ⊗ₜ[invSubring G A] n))) = n
    rw [e.symm_apply_apply, reynoldsTensor_one_tmul]
  have hφψ : ∀ m : invSubmodule G A M hEq, φ (ψ m) = m := by
    intro m
    apply Subtype.ext
    change e ((1 : A) ⊗ₜ[invSubring G A] reynoldsTensor hu (e.symm (m : M))) = (m : M)
    have htin : ∀ g : G, tensorAct g (e.symm (m : M)) = e.symm (m : M) := by
      intro g
      apply e.injective
      rw [he_act g, e.apply_symm_apply, m.2 g]
    rw [one_tmul_reynoldsTensor_of_inv hu htin, e.apply_symm_apply]
  let eqN : N ≃ₗ[invSubring G A] invSubmodule G A M hEq :=
    LinearEquiv.ofLinearMap φ ψ (by ext m; exact congrArg Subtype.val (hφψ m)) (by ext n; exact hψφ n)
  let eL : (A ⊗[invSubring G A] N) ≃ₗ[invSubring G A] (A ⊗[invSubring G A] invSubmodule G A M hEq) :=
    LinearEquiv.lTensor A eqN
  have hcomp : ∀ t : A ⊗[invSubring G A] N, descentMap G A M hEq (eL t) = e t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a n =>
      change descentMap G A M hEq (a ⊗ₜ[invSubring G A] φ n) = e (a ⊗ₜ[invSubring G A] n)
      rw [descentMap_tmul]
      change a • e ((1 : A) ⊗ₜ[invSubring G A] n) = e (a ⊗ₜ[invSubring G A] n)
      rw [← e.map_smul]
      change e ((a * 1) ⊗ₜ[invSubring G A] n) = e (a ⊗ₜ[invSubring G A] n)
      rw [mul_one]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hfn : (descentMap G A M hEq : _ → _) ∘ (eL : _ → _) = (e : _ → _) := funext hcomp
  have hbij : Function.Bijective ((descentMap G A M hEq : _ → _) ∘ (eL : _ → _)) := by
    rw [hfn]; exact e.bijective
  exact (Function.Bijective.of_comp_iff (descentMap G A M hEq) eL.bijective).mp hbij

private lemma part1 (G A M : Type) [Group G] [Fintype G] [CommRing A] [MulSemiringAction G A]
    [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M) (hu : IsUnit (Fintype.card G : A)) :
    Descends G A M ↔ Function.Bijective (descentMap G A M hEq) :=
  ⟨bijective_of_descends hEq hu, descends_of_bijective hEq⟩

end Part1

section Part2

private def evalPairs {G A : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    (L : List (A × A)) (h : G) : A :=
  (L.map fun p => p.1 * (h • p.2)).sum

private lemma evalPairs_append {G A : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    (L₁ L₂ : List (A × A)) (h : G) :
    evalPairs (L₁ ++ L₂) h = evalPairs L₁ h + evalPairs L₂ h := by
  simp [evalPairs, List.map_append, List.sum_append]

private def mulPairs {A : Type} [CommRing A] (L₁ L₂ : List (A × A)) : List (A × A) :=
  L₁.flatMap fun p => L₂.map fun q => (p.1 * q.1, p.2 * q.2)

private lemma evalPairs_mulPairs {G A : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    (L₁ L₂ : List (A × A)) (h : G) :
    evalPairs (mulPairs L₁ L₂) h = evalPairs L₁ h * evalPairs L₂ h := by
  induction L₁ with
  | nil => simp [mulPairs, evalPairs]
  | cons p L₁ ih =>
    change evalPairs ((L₂.map fun q => (p.1 * q.1, p.2 * q.2)) ++ mulPairs L₁ L₂) h =
      (p.1 * (h • p.2) + evalPairs L₁ h) * evalPairs L₂ h
    rw [evalPairs_append, ih, add_mul]
    congr 1
    clear ih
    induction L₂ with
    | nil => simp [evalPairs]
    | cons q L₂ ih2 =>
      change p.1 * q.1 * (h • (p.2 * q.2)) +
          evalPairs (L₂.map fun r => (p.1 * r.1, p.2 * r.2)) h =
        p.1 * (h • p.2) * (q.1 * (h • q.2) + evalPairs L₂ h)
      rw [ih2, mul_add, smul_mul']
      congr 1
      calc
        p.1 * q.1 * ((h • p.2) * (h • q.2)) = p.1 * (q.1 * (h • p.2)) * (h • q.2) := by
          simp only [mul_assoc]
        _ = p.1 * ((h • p.2) * q.1) * (h • q.2) := by rw [mul_comm q.1 (h • p.2)]
        _ = p.1 * (h • p.2) * (q.1 * (h • q.2)) := by simp only [mul_assoc]

private lemma exists_single_pair_list {G A : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    {g : G} (hg : Ideal.span {a : A | ∃ b : A, a = g • b - b} = ⊤) :
    ∃ L : List (A × A), evalPairs L (1 : G) = 1 ∧ evalPairs L g = 0 := by
  have h1 : (1 : A) ∈ Ideal.span {a : A | ∃ b : A, a = g • b - b} := by
    rw [hg]; trivial
  have hgen : ∃ K : List (A × A), (K.map fun p => p.1 * (g • p.2 - p.2)).sum = 1 := by
    refine Submodule.span_induction
      (p := fun x _ => ∃ K : List (A × A), (K.map fun p => p.1 * (g • p.2 - p.2)).sum = x)
      ?_ ?_ ?_ ?_ h1
    · rintro x ⟨b, rfl⟩
      exact ⟨[(1, b)], by simp⟩
    · exact ⟨[], by simp⟩
    · rintro x y _ _ ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
      exact ⟨K₁ ++ K₂, by simp [List.map_append, List.sum_append, hK₁, hK₂]⟩
    · rintro c x _ ⟨K, hK⟩
      refine ⟨K.map fun p => (c * p.1, p.2), ?_⟩
      have hmul : ∀ L : List (A × A),
          ((L.map fun p => (c * p.1, p.2)).map fun p => p.1 * (g • p.2 - p.2)).sum =
            c * (L.map fun p => p.1 * (g • p.2 - p.2)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons p L ih => rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, mul_add, mul_assoc]
      rw [hmul, hK]
      rfl
  rcases hgen with ⟨K, hK⟩
  let L : List (A × A) := (1, 1) :: K.flatMap fun p => [(-p.1, p.2), (p.1 * p.2, 1)]
  have heval : ∀ h : G, evalPairs L h = 1 - (K.map fun p => p.1 * (h • p.2 - p.2)).sum := by
    intro h
    have hflat : ∀ M : List (A × A),
        evalPairs (M.flatMap fun p => [(-p.1, p.2), (p.1 * p.2, 1)]) h =
          -(M.map fun p => p.1 * (h • p.2 - p.2)).sum := by
      intro M
      induction M with
      | nil => simp [evalPairs]
      | cons p M ih =>
        change evalPairs ([(-p.1, p.2), (p.1 * p.2, 1)] ++
            M.flatMap fun q => [(-q.1, q.2), (q.1 * q.2, 1)]) h =
          -(p.1 * (h • p.2 - p.2) + (M.map fun q => q.1 * (h • q.2 - q.2)).sum)
        rw [evalPairs_append, ih, neg_add]
        congr 1
        change (-p.1) * (h • p.2) + (p.1 * p.2 * (h • (1 : A)) + 0) = -(p.1 * (h • p.2 - p.2))
        rw [smul_one, mul_one, add_zero, neg_mul, mul_sub, neg_sub]
        abel
    change 1 * (h • (1 : A)) + evalPairs (K.flatMap fun p => [(-p.1, p.2), (p.1 * p.2, 1)]) h =
      1 - (K.map fun p => p.1 * (h • p.2 - p.2)).sum
    rw [smul_one, mul_one, hflat K, sub_eq_add_neg]
  refine ⟨L, ?_, ?_⟩
  · rw [heval (1 : G)]
    have h0 : (K.map fun p => p.1 * ((1 : G) • p.2 - p.2)).sum = 0 := by
      induction K with
      | nil => simp
      | cons p K ih => simp [one_smul]
    rw [h0, sub_zero]
  · rw [heval g, hK, sub_self]

private lemma exists_galois_coords {G A : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A]
    (hFree : ∀ g : G, g ≠ 1 → Ideal.span {a : A | ∃ b : A, a = g • b - b} = ⊤) :
    ∃ L : List (A × A), evalPairs L (1 : G) = 1 ∧ ∀ g : G, g ≠ 1 → evalPairs L g = 0 := by
  classical
  have hfold : ∀ (l : List G), (∀ g ∈ l, g ≠ 1) →
      ∃ L : List (A × A), evalPairs L (1 : G) = 1 ∧ ∀ g ∈ l, evalPairs L g = 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[(1, 1)], by simp [evalPairs, one_smul], fun _ h => nomatch h⟩
    | cons g l ih =>
      intro hne
      rcases exists_single_pair_list (hFree g (hne g List.mem_cons_self)) with ⟨Lg, hLg1, hLgg⟩
      rcases ih (fun x hx => hne x (List.mem_cons_of_mem g hx)) with ⟨Ll, hLl1, hLll⟩
      refine ⟨mulPairs Lg Ll, ?_, ?_⟩
      · rw [evalPairs_mulPairs, hLg1, hLl1, mul_one]
      · intro x hx
        rw [evalPairs_mulPairs]
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hLgg, zero_mul]
        · rw [hLll x hx', mul_zero]
  rcases hfold (Finset.univ.erase (1 : G)).toList (fun g hg => by
    rw [Finset.mem_toList, Finset.mem_erase] at hg
    exact hg.1) with ⟨L, hL1, hL0⟩
  refine ⟨L, hL1, fun g hg => hL0 g ?_⟩
  rw [Finset.mem_toList, Finset.mem_erase]
  exact ⟨hg, Finset.mem_univ g⟩

private lemma part2 (G A M : Type) [Group G] [Fintype G] [CommRing A] [MulSemiringAction G A]
    [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M)
    (hFree : ∀ g : G, g ≠ 1 → Ideal.span {a : A | ∃ b : A, a = g • b - b} = ⊤) :
    Function.Bijective (descentMap G A M hEq) ∧ Descends G A M := by
  classical
  rcases exists_galois_coords hFree with ⟨L, hL1, hL0⟩
  let invFun : M → (A ⊗[invSubring G A] invSubmodule G A M hEq) := fun m =>
    (L.map fun p => p.1 ⊗ₜ[invSubring G A]
      (⟨∑ g : G, g • (p.2 • m), sum_smul_mem_invSubmodule hEq (p.2 • m)⟩ :
        invSubmodule G A M hEq)).sum
  have hRight : ∀ m : M, descentMap G A M hEq (invFun m) = m := by
    intro m
    have hmap : ∀ K : List (A × A),
        descentMap G A M hEq (K.map fun p => p.1 ⊗ₜ[invSubring G A]
          (⟨∑ g : G, g • (p.2 • m), sum_smul_mem_invSubmodule hEq (p.2 • m)⟩ :
            invSubmodule G A M hEq)).sum =
          ∑ g : G, evalPairs K g • (g • m) := by
      intro K
      induction K with
      | nil => simp [evalPairs]
      | cons p K ih =>
        rw [List.map_cons, List.sum_cons, map_add, ih, descentMap_tmul]
        change p.1 • (∑ g : G, g • (p.2 • m)) + ∑ g : G, evalPairs K g • (g • m) =
          ∑ g : G, (p.1 * (g • p.2) + evalPairs K g) • (g • m)
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hEq g p.2 m, ← mul_smul, add_smul]
    rw [hmap L]
    rw [Finset.sum_eq_single (1 : G)]
    · rw [hL1, one_smul, one_smul]
    · intro g _ hg
      rw [hL0 g hg, zero_smul]
    · intro h; exact absurd (Finset.mem_univ (1 : G)) h
  have hLeft : ∀ t : A ⊗[invSubring G A] invSubmodule G A M hEq,
      invFun (descentMap G A M hEq t) = t := by
    intro t
    have hadd : ∀ x y : M, invFun (x + y) = invFun x + invFun y := by
      intro x y
      have haux : ∀ K : List (A × A),
          (K.map fun p => p.1 ⊗ₜ[invSubring G A]
            (⟨∑ g : G, g • (p.2 • (x + y)), sum_smul_mem_invSubmodule hEq _⟩ :
              invSubmodule G A M hEq)).sum =
          (K.map fun p => p.1 ⊗ₜ[invSubring G A]
            (⟨∑ g : G, g • (p.2 • x), sum_smul_mem_invSubmodule hEq _⟩ :
              invSubmodule G A M hEq)).sum +
          (K.map fun p => p.1 ⊗ₜ[invSubring G A]
            (⟨∑ g : G, g • (p.2 • y), sum_smul_mem_invSubmodule hEq _⟩ :
              invSubmodule G A M hEq)).sum := by
        intro K
        induction K with
        | nil => simp
        | cons p K ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          have hsub : (⟨∑ g : G, g • (p.2 • (x + y)), sum_smul_mem_invSubmodule hEq _⟩ :
              invSubmodule G A M hEq) =
            ⟨∑ g : G, g • (p.2 • x), sum_smul_mem_invSubmodule hEq _⟩ +
            ⟨∑ g : G, g • (p.2 • y), sum_smul_mem_invSubmodule hEq _⟩ := by
            apply Subtype.ext
            change ∑ g : G, g • (p.2 • (x + y)) =
              (∑ g : G, g • (p.2 • x)) + ∑ g : G, g • (p.2 • y)
            simp_rw [smul_add, Finset.sum_add_distrib]
          rw [hsub, TensorProduct.tmul_add]
          abel
      exact haux L
    have hzero : invFun 0 = 0 := by
      have haux : ∀ K : List (A × A),
          (K.map fun p => p.1 ⊗ₜ[invSubring G A]
            (⟨∑ g : G, g • (p.2 • (0 : M)), sum_smul_mem_invSubmodule hEq _⟩ :
              invSubmodule G A M hEq)).sum = 0 := by
        intro K
        induction K with
        | nil => simp
        | cons p K ih =>
          rw [List.map_cons, List.sum_cons, ih, add_zero]
          have h0 : (⟨∑ g : G, g • (p.2 • (0 : M)), sum_smul_mem_invSubmodule hEq _⟩ :
              invSubmodule G A M hEq) = 0 := by
            apply Subtype.ext; simp
          rw [h0, TensorProduct.tmul_zero]
      exact haux L
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, hzero]
    | add x y hx hy => rw [map_add, hadd, hx, hy]
    | tmul a m =>
      rw [descentMap_tmul]
      have haux : ∀ K : List (A × A),
          (K.map fun p => p.1 ⊗ₜ[invSubring G A]
            (⟨∑ g : G, g • (p.2 • (a • (m : M))), sum_smul_mem_invSubmodule hEq _⟩ :
              invSubmodule G A M hEq)).sum =
          (∑ g : G, evalPairs K g * (g • a)) ⊗ₜ[invSubring G A] m := by
        intro K
        induction K with
        | nil => simp [evalPairs]
        | cons p K ih =>
          rw [List.map_cons, List.sum_cons, ih]
          let c : invSubring G A := ⟨∑ g : G, g • (p.2 * a), sum_smul_mem_invSubring (p.2 * a)⟩
          have hcm : (⟨∑ g : G, g • (p.2 • (a • (m : M))), sum_smul_mem_invSubmodule hEq _⟩ :
              invSubmodule G A M hEq) = c • m := by
            apply Subtype.ext
            change ∑ g : G, g • (p.2 • (a • (m : M))) = (∑ g : G, g • (p.2 * a)) • (m : M)
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← mul_smul, hEq g (p.2 * a) (m : M), m.2 g]
          rw [hcm, ← TensorProduct.smul_tmul]
          change ((∑ g : G, g • (p.2 * a)) * p.1) ⊗ₜ[invSubring G A] m +
            (∑ g : G, evalPairs K g * (g • a)) ⊗ₜ[invSubring G A] m =
            (∑ g : G, (p.1 * (g • p.2) + evalPairs K g) * (g • a)) ⊗ₜ[invSubring G A] m
          rw [← TensorProduct.add_tmul]
          congr 1
          rw [mul_comm _ p.1, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [smul_mul', add_mul, mul_assoc]
      dsimp only [invFun]
      rw [haux L]
      rw [Finset.sum_eq_single (1 : G)]
      · rw [hL1, one_mul, one_smul]
      · intro g _ hg
        rw [hL0 g hg, zero_mul]
      · intro h; exact absurd (Finset.mem_univ (1 : G)) h
  have hBij : Function.Bijective (descentMap G A M hEq) :=
    ⟨Function.LeftInverse.injective hLeft, Function.RightInverse.surjective hRight⟩
  exact ⟨hBij, descends_of_bijective hEq hBij⟩

end Part2

section Part3

private lemma idealSmul_mem {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {I : Ideal A} {a : A} (ha : a ∈ I) (m : M) : a • m ∈ idealSmul I :=
  Submodule.subset_span ⟨a, ha, m, rfl⟩

private lemma kempf_necessity {G A M : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hDesc : Descends G A M) (I : Ideal A) (g : G) (hI : ∀ a : A, g • a - a ∈ I) (x : M) :
    g • x - x ∈ idealSmul I := by
  rcases hDesc with ⟨N, _, _, e, he⟩
  have hgen : ∀ t : A ⊗[invSubring G A] N, g • e t - e t ∈ idealSmul I := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a n =>
      rw [← he g a n, ← map_sub, ← TensorProduct.sub_tmul]
      have hsm : (g • a - a) ⊗ₜ[invSubring G A] n =
          (g • a - a) • ((1 : A) ⊗ₜ[invSubring G A] n) := by
        change (g • a - a) ⊗ₜ[invSubring G A] n = ((g • a - a) * 1) ⊗ₜ[invSubring G A] n
        rw [mul_one]
      rw [hsm, map_smul]
      exact idealSmul_mem (hI a) (e ((1 : A) ⊗ₜ[invSubring G A] n))
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, smul_add]
      have hrew : g • e t₁ + g • e t₂ - (e t₁ + e t₂) = (g • e t₁ - e t₁) + (g • e t₂ - e t₂) := by
        abel
      rw [hrew]
      exact Submodule.add_mem _ h₁ h₂
  have hx := hgen (e.symm x)
  rwa [e.apply_symm_apply] at hx

private def idealAct {G A : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    (g : G) (I : Ideal A) : Ideal A where
  carrier := {a : A | g⁻¹ • a ∈ I}
  add_mem' {a b} ha hb := by
    change g⁻¹ • (a + b) ∈ I
    rw [smul_add]
    exact I.add_mem ha hb
  zero_mem' := by
    change g⁻¹ • (0 : A) ∈ I
    rw [smul_zero]
    exact I.zero_mem
  smul_mem' c {a} ha := by
    change g⁻¹ • (c * a) ∈ I
    rw [smul_mul']
    exact Ideal.mul_mem_left I (g⁻¹ • c) ha

private lemma idealAct_isMaximal {G A : Type} [Group G] [CommRing A] [MulSemiringAction G A]
    (g : G) {m : Ideal A} (hm : m.IsMaximal) : (idealAct g m).IsMaximal := by
  refine ⟨⟨?_, ?_⟩⟩
  · intro htop
    have h1 : (1 : A) ∈ idealAct g m := htop.symm ▸ Submodule.mem_top
    change g⁻¹ • (1 : A) ∈ m at h1
    rw [smul_one] at h1
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  · intro J hlt
    have hlt' : m < idealAct g⁻¹ J := by
      refine lt_of_le_of_ne ?_ ?_
      · intro a ha
        change (g⁻¹)⁻¹ • a ∈ J
        rw [inv_inv]
        apply hlt.le
        change g⁻¹ • (g • a) ∈ m
        rwa [inv_smul_smul]
      · intro heq
        apply hlt.ne
        ext a
        constructor
        · intro ha; exact hlt.le ha
        · intro ha
          change g⁻¹ • a ∈ m
          rw [heq]
          change (g⁻¹)⁻¹ • (g⁻¹ • a) ∈ J
          rwa [inv_inv, smul_inv_smul]
    have h1 : (1 : A) ∈ idealAct g⁻¹ J := by
      have : idealAct g⁻¹ J = ⊤ := by
        by_contra hne
        exact hlt'.ne (hm.eq_of_le hne hlt'.le)
      rw [this]; trivial
    change (g⁻¹)⁻¹ • (1 : A) ∈ J at h1
    rw [inv_inv, smul_one] at h1
    exact Ideal.eq_top_of_isUnit_mem J h1 isUnit_one

private lemma exists_crt_elem {A : Type} [CommRing A] {m : Ideal A} (hm : m.IsMaximal)
    (S : Finset (Ideal A)) (hS : ∀ n ∈ S, n.IsMaximal ∧ n ≠ m) :
    ∃ e : A, e - 1 ∈ m ∧ ∀ n ∈ S, e ∈ n := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨1, by simp, fun _ h => nomatch h⟩
  | @insert n S hn ih =>
    rcases ih (fun k hk => hS k (Finset.mem_insert_of_mem hk)) with ⟨e₁, he₁m, he₁S⟩
    rcases hS n (Finset.mem_insert_self n S) with ⟨hnmax, hne⟩
    have hsup : m ⊔ n = ⊤ := by
      by_contra htop
      have hle : m = m ⊔ n := hm.eq_of_le htop le_sup_left
      have hnle : n ≤ m := le_sup_right.trans hle.symm.le
      exact hne (hnmax.eq_of_le hm.ne_top hnle)
    have h1 : (1 : A) ∈ m ⊔ n := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨a, ha, b, hb, hab⟩
    refine ⟨e₁ * b, ?_, ?_⟩
    · have hbm : b - 1 ∈ m := by
        have : b - 1 = -a := by
          calc
            b - 1 = (a + b) - a - 1 := by abel
            _ = 1 - a - 1 := by rw [hab]
            _ = -a := by abel
        rw [this]
        exact m.neg_mem ha
      have hprod : e₁ * b - 1 = (e₁ - 1) * b + (b - 1) := by
        rw [sub_mul, one_mul, sub_add_sub_cancel]
      rw [hprod]
      exact m.add_mem (m.mul_mem_right b he₁m) hbm
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Ideal.mul_mem_left k e₁ hb
      · exact k.mul_mem_right b (he₁S k hk')

private lemma subgroup_card_dvd {G : Type} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] :
    Fintype.card H ∣ Fintype.card G := by
  classical
  let coset : G → Finset G := fun g => Finset.univ.image (fun h : H => g * (h : G))
  have hcard : ∀ g : G, (coset g).card = Fintype.card H := by
    intro g
    rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro h₁ h₂ heq
      exact Subtype.ext (mul_left_cancel heq)
  have hmem : ∀ g x : G, x ∈ coset g ↔ g⁻¹ * x ∈ H := by
    intro g x
    simp only [coset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩
      rw [inv_mul_cancel_left]
      exact h.2
    · intro hx
      exact ⟨⟨g⁻¹ * x, hx⟩, mul_inv_cancel_left g x⟩
  let C : Finset (Finset G) := Finset.univ.image coset
  have hdisj : Set.PairwiseDisjoint (C : Set (Finset G)) id := by
    intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp hc₁ with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨g₂, _, rfl⟩
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext y
    rw [hmem] at hx₁ hx₂
    rw [hmem, hmem]
    have h12 : g₁⁻¹ * g₂ ∈ H := by
      have hprod : (g₁⁻¹ * x) * (g₂⁻¹ * x)⁻¹ ∈ H := H.mul_mem hx₁ (H.inv_mem hx₂)
      simpa [mul_assoc] using hprod
    have h21 : g₂⁻¹ * g₁ ∈ H := by
      have hinv := H.inv_mem h12
      simpa [mul_assoc] using hinv
    constructor
    · intro hy
      have hprod := H.mul_mem h21 hy
      simpa [mul_assoc] using hprod
    · intro hy
      have hprod := H.mul_mem h12 hy
      simpa [mul_assoc] using hprod
  have hunion : C.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
    refine ⟨coset x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩
    rw [hmem, inv_mul_cancel]
    exact H.one_mem
  refine ⟨C.card, ?_⟩
  calc
    Fintype.card G = (Finset.univ : Finset G).card := rfl
    _ = (C.biUnion id).card := by rw [hunion]
    _ = ∑ c ∈ C, c.card := Finset.card_biUnion hdisj
    _ = ∑ _c ∈ C, Fintype.card H := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨g, _, rfl⟩
      exact hcard g
    _ = C.card * Fintype.card H := by rw [Finset.sum_const, smul_eq_mul]
    _ = Fintype.card H * C.card := mul_comm _ _

private lemma range_descentMap_local_surj {G A M : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M) (hu : IsUnit (Fintype.card G : A))
    {m : Ideal A} (hm : m.IsMaximal)
    (hStab : ∀ g : G, (∀ a : A, a ∈ m ↔ g • a ∈ m) → ∀ x : M, g • x - x ∈ idealSmul m) :
    LinearMap.range (descentMap G A M hEq) ⊔ idealSmul m = ⊤ := by
  classical
  let H : Subgroup G :=
    { carrier := {g : G | ∀ a : A, a ∈ m ↔ g • a ∈ m}
      mul_mem' := fun {g₁ g₂} h₁ h₂ a => by
        rw [mul_smul]
        exact (h₂ a).trans (h₁ (g₂ • a))
      one_mem' := fun a => by rw [one_smul]
      inv_mem' := fun {g} hg a => by
        have h := hg (g⁻¹ • a)
        rw [smul_inv_smul] at h
        exact h.symm }
  have hdvd : Fintype.card H ∣ Fintype.card G := subgroup_card_dvd H
  rcases hdvd with ⟨q, hq⟩
  have huH : IsUnit (Fintype.card H : A) := by
    have hcast : (Fintype.card G : A) = (Fintype.card H : A) * (q : A) := by
      rw [hq, Nat.cast_mul]
    rw [hcast] at hu
    exact isUnit_of_mul_isUnit_left hu
  let O : Finset (Ideal A) := (Finset.univ.image fun g : G => idealAct g m).erase m
  have hO : ∀ n ∈ O, n.IsMaximal ∧ n ≠ m := by
    intro n hn
    rw [Finset.mem_erase, Finset.mem_image] at hn
    rcases hn with ⟨hne, g, _, rfl⟩
    exact ⟨idealAct_isMaximal g hm, hne⟩
  rcases exists_crt_elem hm O hO with ⟨e, hem, heO⟩
  rw [eq_top_iff]
  intro v _
  let w : invSubmodule G A M hEq :=
    ⟨∑ g : G, g • (e • v), sum_smul_mem_invSubmodule hEq (e • v)⟩
  have hwmem : unitInv huH • (w : M) ∈ LinearMap.range (descentMap G A M hEq) :=
    ⟨unitInv huH ⊗ₜ[invSubring G A] w, rfl⟩
  have hdiff : (∑ g : G, g • (e • v)) - (Fintype.card H : A) • v ∈ idealSmul m := by
    have hsplit : (∑ g : G, g • (e • v)) =
        (∑ g ∈ Finset.univ.filter (fun g : G => g ∈ H), g • (e • v)) +
        (∑ g ∈ Finset.univ.filter (fun g : G => g ∉ H), g • (e • v)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G => g ∈ H) _).symm
    rw [hsplit]
    have hcard : (Finset.univ.filter (fun g : G => g ∈ H)).card = Fintype.card H := by
      rw [← Fintype.card_subtype]
    have h1 : (∑ g ∈ Finset.univ.filter (fun g : G => g ∈ H), g • (e • v)) -
        (Fintype.card H : A) • v ∈ idealSmul m := by
      rw [← hcard, Nat.cast_smul_eq_nsmul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun g hg => ?_
      rw [Finset.mem_filter] at hg
      have hgH : ∀ a : A, a ∈ m ↔ g • a ∈ m := hg.2
      rw [hEq g e v]
      have hdecomp : (g • e) • (g • v) - v = (g • e - 1) • (g • v) + (g • v - v) := by
        rw [sub_smul, one_smul, sub_add_sub_cancel]
      rw [hdecomp]
      have hge : g • e - 1 ∈ m := by
        have : g • e - 1 = g • (e - 1) := by rw [smul_sub, smul_one]
        rw [this]
        exact (hgH (e - 1)).mp hem
      exact Submodule.add_mem _ (idealSmul_mem hge (g • v)) (hStab g hgH v)
    have h2 : (∑ g ∈ Finset.univ.filter (fun g : G => g ∉ H), g • (e • v)) ∈ idealSmul m := by
      refine Submodule.sum_mem _ fun g hg => ?_
      rw [Finset.mem_filter] at hg
      rw [hEq g e v]
      have hne : idealAct g⁻¹ m ≠ m := by
        intro heq
        apply hg.2
        intro a
        have hmem : a ∈ idealAct g⁻¹ m ↔ a ∈ m := by rw [heq]
        change (g⁻¹)⁻¹ • a ∈ m ↔ a ∈ m at hmem
        rw [inv_inv] at hmem
        exact hmem.symm
      have hinO : idealAct g⁻¹ m ∈ O := by
        rw [Finset.mem_erase, Finset.mem_image]
        exact ⟨hne, g⁻¹, Finset.mem_univ g⁻¹, rfl⟩
      have he_in : e ∈ idealAct g⁻¹ m := heO (idealAct g⁻¹ m) hinO
      change (g⁻¹)⁻¹ • e ∈ m at he_in
      rw [inv_inv] at he_in
      exact idealSmul_mem he_in (g • v)
    have hrew : (∑ g ∈ Finset.univ.filter (fun g : G => g ∈ H), g • (e • v)) +
        (∑ g ∈ Finset.univ.filter (fun g : G => g ∉ H), g • (e • v)) -
        (Fintype.card H : A) • v =
      ((∑ g ∈ Finset.univ.filter (fun g : G => g ∈ H), g • (e • v)) -
        (Fintype.card H : A) • v) +
      (∑ g ∈ Finset.univ.filter (fun g : G => g ∉ H), g • (e • v)) := by abel
    rw [hrew]
    exact Submodule.add_mem _ h1 h2
  have hdiff2 : v - unitInv huH • (w : M) ∈ idealSmul m := by
    have hneg : unitInv huH • ((w : M) - (Fintype.card H : A) • v) ∈ idealSmul m :=
      Submodule.smul_mem _ _ hdiff
    rw [smul_sub, smul_smul, unitInv_mul, one_smul] at hneg
    have := Submodule.neg_mem _ hneg
    rwa [neg_sub] at this
  have hv : v = unitInv huH • (w : M) + (v - unitInv huH • (w : M)) := by abel
  rw [hv]
  exact Submodule.add_mem_sup hwmem hdiff2

private lemma nakayama_global {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (N : Submodule A M) (hFG : ∃ s : Finset M, Submodule.span A (s : Set M) = ⊤)
    (hLoc : ∀ m : Ideal A, m.IsMaximal → N ⊔ idealSmul m = ⊤) : N = ⊤ := by
  classical
  have haux : ∀ (n : ℕ) (s : Finset M), s.card = n →
      N ⊔ Submodule.span A (s : Set M) = ⊤ → N = ⊤ := by
    intro n
    induction n with
    | zero =>
      intro s hs htop
      rw [Finset.card_eq_zero.mp hs, Finset.coe_empty, Submodule.span_empty, sup_bot_eq] at htop
      exact htop
    | succ k ih =>
      intro s hs htop
      have hne : s.Nonempty := Finset.card_pos.mp (hs ▸ Nat.succ_pos k)
      rcases hne with ⟨x, hx⟩
      let s' : Finset M := s.erase x
      have hcard' : s'.card = k := by
        have h1 := Finset.card_erase_of_mem hx
        rw [hs] at h1
        exact h1
      let N' : Submodule A M := N ⊔ Submodule.span A (s' : Set M)
      have hxN' : x ∈ N' := by
        by_contra hxnot
        let I : Ideal A :=
          { carrier := {a : A | a • x ∈ N'}
            add_mem' := fun {a b} ha hb => by
              change (a + b) • x ∈ N'
              rw [add_smul]; exact N'.add_mem ha hb
            zero_mem' := by change (0 : A) • x ∈ N'; rw [zero_smul]; exact N'.zero_mem
            smul_mem' := fun c {a} ha => by
              change (c * a) • x ∈ N'
              rw [mul_smul]; exact N'.smul_mem c ha }
        have hItop : I ≠ ⊤ := by
          intro h1
          have : (1 : A) ∈ I := h1.symm ▸ Submodule.mem_top
          change (1 : A) • x ∈ N' at this
          rw [one_smul] at this
          exact hxnot this
        rcases Ideal.exists_le_maximal I hItop with ⟨m, hm, hIm⟩
        have htop_x : N' ⊔ Submodule.span A ({x} : Set M) = ⊤ := by
          have hs_eq : (insert x s' : Set M) = (s : Set M) := by
            rw [← Finset.coe_insert, Finset.insert_erase hx]
          rw [← htop, ← hs_eq, Submodule.span_insert, sup_comm (Submodule.span A ({x} : Set M)),
            ← sup_assoc]
        have hloc_x : x ∈ N ⊔ idealSmul m := by rw [hLoc m hm]; trivial
        rcases Submodule.mem_sup.mp hloc_x with ⟨n0, hn0, y, hy, hxy⟩
        have hy_decomp : ∃ w ∈ N', ∃ a ∈ m, y = w + a • x := by
          refine Submodule.span_induction
            (p := fun z _ => ∃ w ∈ N', ∃ a ∈ m, z = w + a • x)
            ?_ ?_ ?_ ?_ hy
          · rintro z ⟨a, ha, u, rfl⟩
            have hu : u ∈ N' ⊔ Submodule.span A ({x} : Set M) := by rw [htop_x]; trivial
            rcases Submodule.mem_sup.mp hu with ⟨w, hw, t, ht, htu⟩
            rcases Submodule.mem_span_singleton.mp ht with ⟨c, rfl⟩
            refine ⟨a • w, N'.smul_mem a hw, a * c, m.mul_mem_right c ha, ?_⟩
            rw [← htu, smul_add, mul_smul]
          · exact ⟨0, N'.zero_mem, 0, m.zero_mem, by simp⟩
          · rintro z₁ z₂ _ _ ⟨w₁, hw₁, a₁, ha₁, rfl⟩ ⟨w₂, hw₂, a₂, ha₂, rfl⟩
            refine ⟨w₁ + w₂, N'.add_mem hw₁ hw₂, a₁ + a₂, m.add_mem ha₁ ha₂, ?_⟩
            rw [add_smul]; abel
          · rintro c z _ ⟨w, hw, a, ha, rfl⟩
            refine ⟨c • w, N'.smul_mem c hw, c * a, Ideal.mul_mem_left m c ha, ?_⟩
            rw [smul_add, mul_smul]
        rcases hy_decomp with ⟨w, hw, a, ha, rfl⟩
        have h1a : (1 - a) • x ∈ N' := by
          have : (1 - a) • x = n0 + w := by
            rw [sub_smul, one_smul]
            have hadd : x = n0 + w + a • x := by
              calc
                x = n0 + (w + a • x) := hxy.symm
                _ = n0 + w + a • x := (add_assoc _ _ _).symm
            exact sub_eq_of_eq_add hadd
          rw [this]
          exact N'.add_mem ((le_sup_left : N ≤ N') hn0) hw
        have h1am : 1 - a ∈ m := hIm h1a
        have h1m : (1 : A) ∈ m := by
          have := m.add_mem h1am ha
          rwa [sub_add_cancel] at this
        exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
      have hN'top : N' = ⊤ := by
        rw [← htop]
        refine le_antisymm ?_ ?_
        · exact sup_le le_sup_left ((Submodule.span_mono (Finset.erase_subset x s)).trans le_sup_right)
        · refine sup_le le_sup_left ?_
          rw [Submodule.span_le]
          intro z hz
          by_cases hzx : z = x
          · exact hzx ▸ hxN'
          · exact (le_sup_right : Submodule.span A (s' : Set M) ≤ N')
              (Submodule.subset_span (Finset.mem_erase.mpr ⟨hzx, hz⟩))
      exact ih s' hcard' hN'top
  rcases hFG with ⟨s, hs⟩
  exact haux s.card s rfl (by rw [hs, sup_top_eq])

private lemma bijective_of_surjective_projective {G A M : Type} [Group G] [Fintype G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M) (hu : IsUnit (Fintype.card G : A))
    (hProj : Module.Projective A M) (hSurj : Function.Surjective (descentMap G A M hEq)) :
    Function.Bijective (descentMap G A M hEq) := by
  rcases Module.projective_lifting_property (descentMap G A M hEq) LinearMap.id hSurj with
    ⟨s, hs⟩
  have hs_app : ∀ x : M, descentMap G A M hEq (s x) = x := fun x =>
    LinearMap.congr_fun hs x
  let sAvg : M → (A ⊗[invSubring G A] invSubmodule G A M hEq) := fun x =>
    unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • x))
  have hsAvg_smul : ∀ (a : A) (x : M), sAvg (a • x) = a • sAvg x := by
    intro a x
    change unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • (a • x))) =
      a • (unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • x)))
    have hterm : ∀ g : G, tensorAct g (s (g⁻¹ • (a • x))) = a • tensorAct g (s (g⁻¹ • x)) := by
      intro g
      rw [hEq g⁻¹ a x, s.map_smul, tensorAct_smul, smul_inv_smul]
    simp_rw [hterm]
    rw [← Finset.smul_sum, smul_smul, smul_smul, mul_comm]
  have hsAvg_act : ∀ (h : G) (x : M), tensorAct h (sAvg x) = sAvg (h • x) := by
    intro h x
    change tensorAct h (unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • x))) =
      unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • (h • x)))
    rw [tensorAct_smul, smul_inv_natCast hu h, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
    intro g
    change tensorAct h (tensorAct g (s (g⁻¹ • x))) =
      tensorAct (h * g) (s ((h * g)⁻¹ • (h • x)))
    rw [← tensorAct_mul, mul_inv_rev, mul_smul, inv_smul_smul]
  have hdesc_act : ∀ (g : G) (t : A ⊗[invSubring G A] invSubmodule G A M hEq),
      descentMap G A M hEq (tensorAct g t) = g • descentMap G A M hEq t := by
    intro g t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => exact descentMap_equivariant hEq g a m
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  have hsAvg_right : ∀ x : M, descentMap G A M hEq (sAvg x) = x := by
    intro x
    change descentMap G A M hEq (unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • x))) = x
    rw [map_smul, map_sum]
    have hterm : ∀ g : G, descentMap G A M hEq (tensorAct g (s (g⁻¹ • x))) = x := by
      intro g
      rw [hdesc_act, hs_app, smul_inv_smul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul A, smul_smul,
      unitInv_mul, one_smul]
  have hsAvg_inv : ∀ m : invSubmodule G A M hEq,
      sAvg (m : M) = (1 : A) ⊗ₜ[invSubring G A] m := by
    intro m
    let t : A ⊗[invSubring G A] invSubmodule G A M hEq :=
      (1 : A) ⊗ₜ[invSubring G A] m - sAvg (m : M)
    have ht_inv : ∀ g : G, tensorAct g t = t := by
      intro g
      rw [map_sub, tensorAct_tmul, smul_one, hsAvg_act, m.2 g]
    have ht_eq : (1 : A) ⊗ₜ[invSubring G A] reynoldsTensor hu t = t :=
      one_tmul_reynoldsTensor_of_inv hu ht_inv
    have ht_zero : descentMap G A M hEq t = 0 := by
      rw [map_sub, descentMap_tmul, one_smul, hsAvg_right, sub_self]
    have hrey_zero : reynoldsTensor hu t = 0 := by
      apply Subtype.ext
      have h := congrArg (descentMap G A M hEq) ht_eq
      rw [ht_zero, descentMap_tmul, one_smul] at h
      exact h
    rw [hrey_zero, TensorProduct.tmul_zero] at ht_eq
    exact (sub_eq_zero.mp ht_eq.symm).symm
  have hsAvg_left : ∀ t : A ⊗[invSubring G A] invSubmodule G A M hEq,
      sAvg (descentMap G A M hEq t) = t := by
    intro t
    have hsAvg_add : ∀ x y : M, sAvg (x + y) = sAvg x + sAvg y := by
      intro x y
      change unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • (x + y))) =
        unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • x)) +
        unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • y))
      simp_rw [smul_add, map_add, Finset.sum_add_distrib, smul_add]
    have hsAvg_zero : sAvg 0 = 0 := by
      change unitInv hu • ∑ g : G, tensorAct g (s (g⁻¹ • (0 : M))) = 0
      simp
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, hsAvg_zero]
    | add x y hx hy => rw [map_add, hsAvg_add, hx, hy]
    | tmul a m =>
      rw [descentMap_tmul, hsAvg_smul, hsAvg_inv]
      change (a * 1) ⊗ₜ[invSubring G A] m = a ⊗ₜ[invSubring G A] m
      rw [mul_one]
  exact ⟨Function.LeftInverse.injective hsAvg_left, hSurj⟩

private lemma part3 (G A M : Type) [Group G] [Fintype G] [CommRing A] [MulSemiringAction G A]
    [AddCommGroup M] [Module A M] [DistribMulAction G M]
    (hEq : IsEquivariant G A M) (hu : IsUnit (Fintype.card G : A))
    (hFG : ∃ s : Finset M, Submodule.span A (s : Set M) = ⊤)
    (hProj : Module.Projective A M) :
    (Descends G A M →
      ∀ (I : Ideal A) (g : G),
        (∀ a : A, g • a - a ∈ I) →
        ∀ x : M, g • x - x ∈ idealSmul I) ∧
    ((∀ (m : Ideal A), m.IsMaximal →
        ∀ g : G, (∀ a : A, a ∈ m ↔ g • a ∈ m) →
        ∀ x : M, g • x - x ∈ idealSmul m) →
      Function.Bijective (descentMap G A M hEq) ∧ Descends G A M) ∧
    ((∀ (m : Ideal A), m.IsMaximal →
        ∀ g : G, (∀ a : A, a ∈ m ↔ g • a ∈ m) → ∀ a : A, g • a - a ∈ m) →
      (Descends G A M ↔
        ∀ (m : Ideal A), m.IsMaximal →
          ∀ g : G, (∀ a : A, a ∈ m ↔ g • a ∈ m) →
          ∀ x : M, g • x - x ∈ idealSmul m)) := by
  have hSuff : (∀ (m : Ideal A), m.IsMaximal →
        ∀ g : G, (∀ a : A, a ∈ m ↔ g • a ∈ m) →
        ∀ x : M, g • x - x ∈ idealSmul m) →
      Function.Bijective (descentMap G A M hEq) ∧ Descends G A M := by
    intro hStab
    have hRange : LinearMap.range (descentMap G A M hEq) = ⊤ :=
      nakayama_global (LinearMap.range (descentMap G A M hEq)) hFG
        (fun m hm => range_descentMap_local_surj hEq hu hm (hStab m hm))
    have hSurj : Function.Surjective (descentMap G A M hEq) :=
      LinearMap.range_eq_top.mp hRange
    have hBij := bijective_of_surjective_projective hEq hu hProj hSurj
    exact ⟨hBij, descends_of_bijective hEq hBij⟩
  refine ⟨kempf_necessity, hSuff, fun hRes => ⟨?_, fun h => (hSuff h).2⟩⟩
  intro hDesc m hm g hg x
  exact kempf_necessity hDesc m g (hRes m hm g hg) x

end Part3

section Part4

private inductive C2 : Type
  | one
  | neg
  deriving DecidableEq

private instance : Group C2 where
  mul
    | .one, x => x
    | .neg, .one => .neg
    | .neg, .neg => .one
  one := .one
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

private instance : Fintype C2 where
  elems := {.one, .neg}
  complete x := by cases x <;> simp

private lemma card_C2 : Fintype.card C2 = 2 := rfl

private lemma poly_coeff_add {k : Type} [Field k] (f g : Polynomial k) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by
  change (f + g).toFinsupp.coeff n = f.toFinsupp.coeff n + g.toFinsupp.coeff n
  rw [Polynomial.toFinsupp_add]
  rfl

private lemma poly_coeff_neg {k : Type} [Field k] (f : Polynomial k) (n : ℕ) :
    (-f).coeff n = -f.coeff n := by
  change (-f).toFinsupp.coeff n = -f.toFinsupp.coeff n
  rw [Polynomial.toFinsupp_neg]
  rfl

private lemma poly_coeff_sub {k : Type} [Field k] (f g : Polynomial k) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by
  rw [sub_eq_add_neg, poly_coeff_add, poly_coeff_neg, sub_eq_add_neg]

private lemma poly_coeff_zero {k : Type} [Field k] (n : ℕ) :
    (0 : Polynomial k).coeff n = 0 :=
  rfl

private lemma poly_coeff_one {k : Type} [Field k] (n : ℕ) :
    (1 : Polynomial k).coeff n = if n = 0 then 1 else 0 := by
  have h1 : (1 : Polynomial k) = Polynomial.C 1 := (map_one Polynomial.C).symm
  rw [h1, Polynomial.coeff_C]

private lemma poly_coeff_mul_antidiag {k : Type} [Field k] (f g : Polynomial k) (n : ℕ)
    (s : Finset (ℕ × ℕ)) (hs : ∀ {p : ℕ × ℕ}, p ∈ s ↔ p.1 + p.2 = n) :
    (f * g).coeff n = ∑ p ∈ s, f.coeff p.1 * g.coeff p.2 := by
  change (f * g).toFinsupp.coeff n = ∑ p ∈ s, f.toFinsupp.coeff p.1 * g.toFinsupp.coeff p.2
  rw [Polynomial.toFinsupp_mul]
  exact AddMonoidAlgebra.coeff_mul_antidiag f.toFinsupp g.toFinsupp n s hs

private lemma poly_coeff_mul_zero {k : Type} [Field k] (f g : Polynomial k) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [poly_coeff_mul_antidiag f g 0 {(0, 0)} (by
    intro p
    simp [Prod.ext_iff])]
  simp

private lemma poly_coeff_mul_one {k : Type} [Field k] (f g : Polynomial k) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [poly_coeff_mul_antidiag f g 1 {(0, 1), (1, 0)} (by
    intro p
    rcases p with ⟨a, b⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega)]
  rw [Finset.sum_pair (by decide)]

private def natAntidiag (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1)).image fun i => (i, n - i)

private lemma mem_natAntidiag {n : ℕ} {p : ℕ × ℕ} :
    p ∈ natAntidiag n ↔ p.1 + p.2 = n := by
  simp only [natAntidiag, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    dsimp
    omega
  · intro h
    rcases p with ⟨a, b⟩
    refine ⟨a, by omega, ?_⟩
    exact Prod.ext rfl (by dsimp at h; omega)

private lemma poly_coeff_sum {k ι : Type} [Field k] (s : Finset ι) (f : ι → Polynomial k) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, poly_coeff_add, ih]

private noncomputable def negPoly {k : Type} [Field k] (f : Polynomial k) : Polynomial k :=
  ∑ n ∈ f.support, Polynomial.monomial n ((-1 : k) ^ n * f.coeff n)

private lemma negPoly_coeff {k : Type} [Field k] (f : Polynomial k) (n : ℕ) :
    (negPoly f).coeff n = (-1 : k) ^ n * f.coeff n := by
  rw [negPoly, poly_coeff_sum]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial, if_pos rfl]
    · intro m _ hmn
      rw [Polynomial.coeff_monomial, if_neg hmn]
    · intro hnot; exact absurd hn hnot
  · have h0 : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmn : m ≠ n := fun heq => hn (heq ▸ hm)
    rw [Polynomial.coeff_monomial, if_neg hmn]

private lemma negPoly_invol {k : Type} [Field k] (f : Polynomial k) :
    negPoly (negPoly f) = f := by
  apply Polynomial.ext
  intro n
  rw [negPoly_coeff, negPoly_coeff, ← mul_assoc, ← mul_pow]
  have h1 : (-1 : k) * (-1 : k) = 1 := by simp
  rw [h1, one_pow, one_mul]

private lemma negPoly_zero {k : Type} [Field k] : negPoly (0 : Polynomial k) = 0 := by
  apply Polynomial.ext
  intro n
  rw [negPoly_coeff, poly_coeff_zero, mul_zero]

private lemma negPoly_one {k : Type} [Field k] : negPoly (1 : Polynomial k) = 1 := by
  apply Polynomial.ext
  intro n
  rw [negPoly_coeff, poly_coeff_one]
  split_ifs with h
  · subst h; simp
  · rw [mul_zero]

private lemma negPoly_add {k : Type} [Field k] (f g : Polynomial k) :
    negPoly (f + g) = negPoly f + negPoly g := by
  apply Polynomial.ext
  intro n
  rw [negPoly_coeff, poly_coeff_add, poly_coeff_add, negPoly_coeff, negPoly_coeff, mul_add]

private lemma negPoly_mul {k : Type} [Field k] (f g : Polynomial k) :
    negPoly (f * g) = negPoly f * negPoly g := by
  apply Polynomial.ext
  intro n
  rw [negPoly_coeff]
  rw [poly_coeff_mul_antidiag f g n (natAntidiag n) (fun {p} => mem_natAntidiag)]
  rw [poly_coeff_mul_antidiag (negPoly f) (negPoly g) n (natAntidiag n) (fun {p} => mem_natAntidiag)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_natAntidiag] at hp
  rw [negPoly_coeff, negPoly_coeff, ← hp, pow_add]
  calc
    (-1 : k) ^ p.1 * (-1 : k) ^ p.2 * (f.coeff p.1 * g.coeff p.2) =
      (-1 : k) ^ p.1 * ((-1 : k) ^ p.2 * f.coeff p.1) * g.coeff p.2 := by
        simp only [mul_assoc]
    _ = (-1 : k) ^ p.1 * (f.coeff p.1 * (-1 : k) ^ p.2) * g.coeff p.2 := by
        rw [mul_comm ((-1 : k) ^ p.2) (f.coeff p.1)]
    _ = (-1 : k) ^ p.1 * f.coeff p.1 * ((-1 : k) ^ p.2 * g.coeff p.2) := by
        simp only [mul_assoc]

private lemma negPoly_C {k : Type} [Field k] (c : k) :
    negPoly (Polynomial.C c) = Polynomial.C c := by
  apply Polynomial.ext
  intro n
  rw [negPoly_coeff, Polynomial.coeff_C]
  split_ifs with h
  · subst h; simp
  · rw [mul_zero]

private lemma negPoly_X {k : Type} [Field k] :
    negPoly (Polynomial.X : Polynomial k) = -Polynomial.X := by
  apply Polynomial.ext
  intro n
  rw [negPoly_coeff, poly_coeff_neg, Polynomial.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

private lemma negPoly_neg {k : Type} [Field k] (f : Polynomial k) :
    negPoly (-f) = -negPoly f := by
  apply Polynomial.ext
  intro n
  rw [negPoly_coeff, poly_coeff_neg, poly_coeff_neg, negPoly_coeff, mul_neg]

private lemma mem_span_X_iff {k : Type} [Field k] (f : Polynomial k) :
    f ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k)) ↔ f.coeff 0 = 0 := by
  constructor
  · intro hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨q, rfl⟩
    rw [poly_coeff_mul_zero, Polynomial.coeff_X]
    simp
  · intro h0
    let q : Polynomial k :=
      ∑ n ∈ f.support.image Nat.pred, Polynomial.monomial n (f.coeff (n + 1))
    have hq_coeff : ∀ m : ℕ, q.coeff m = f.coeff (m + 1) := by
      intro m
      rw [poly_coeff_sum]
      by_cases hm : m ∈ f.support.image Nat.pred
      · rw [Finset.sum_eq_single m]
        · rw [Polynomial.coeff_monomial, if_pos rfl]
        · intro j _ hjm
          rw [Polynomial.coeff_monomial, if_neg hjm]
        · intro hnot; exact absurd hm hnot
      · have h0 : f.coeff (m + 1) = 0 := by
          by_contra hne
          apply hm
          exact Finset.mem_image.mpr ⟨m + 1, Polynomial.mem_support_iff.mpr hne, rfl⟩
        rw [h0]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j ≠ m := fun heq => hm (heq ▸ hj)
        rw [Polynomial.coeff_monomial, if_neg hjm]
    have hdiv : f = Polynomial.X * q := by
      apply Polynomial.ext
      intro n
      cases n with
      | zero =>
        rw [h0, poly_coeff_mul_zero, Polynomial.coeff_X]
        simp
      | succ m =>
        rw [poly_coeff_mul_antidiag Polynomial.X q (m + 1) (natAntidiag (m + 1))
          (fun {p} => mem_natAntidiag)]
        rw [Finset.sum_eq_single (1, m)]
        · rw [Polynomial.coeff_X, hq_coeff m]
          simp
        · intro p hp hne
          rw [mem_natAntidiag] at hp
          rw [Polynomial.coeff_X]
          have hp1 : 1 ≠ p.1 := by
            intro h1
            apply hne
            rcases p with ⟨a, b⟩
            simp only [Prod.mk.injEq]
            exact ⟨h1.symm, by omega⟩
          simp [hp1]
        · intro hnot
          exact absurd (mem_natAntidiag.mpr (by omega)) hnot
    rw [hdiv]
    exact Ideal.mem_span_singleton.mpr ⟨q, rfl⟩

private noncomputable instance c2PolyMulSemiringAction (k : Type) [Field k] :
    MulSemiringAction C2 (Polynomial k) where
  smul
    | .one, f => f
    | .neg, f => negPoly f
  one_smul _ := rfl
  mul_smul g h f := by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · exact (negPoly_invol f).symm
  smul_zero g := by cases g; exact rfl; exact negPoly_zero
  smul_add g f₁ f₂ := by cases g; exact rfl; exact negPoly_add f₁ f₂
  smul_one g := by cases g; exact rfl; exact negPoly_one
  smul_mul g f₁ f₂ := by cases g; exact rfl; exact negPoly_mul f₁ f₂

private structure SignBundle (k : Type) [Field k] where
  val : Polynomial k

private noncomputable instance {k : Type} [Field k] : AddCommGroup (SignBundle k) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg SignBundle.mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg SignBundle.mk (zero_add _)
  add_zero a := by cases a; exact congrArg SignBundle.mk (add_zero _)
  add_comm a b := by cases a; cases b; exact congrArg SignBundle.mk (add_comm _ _)
  neg_add_cancel a := by cases a; exact congrArg SignBundle.mk (neg_add_cancel _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg SignBundle.mk (sub_eq_add_neg _ _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by cases x; exact congrArg SignBundle.mk (zero_nsmul _)
  nsmul_succ n x := by cases x; exact congrArg SignBundle.mk (succ_nsmul _ _)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := by cases x; exact congrArg SignBundle.mk (zero_zsmul _)
  zsmul_succ' n x := by cases x; exact congrArg SignBundle.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n x := by cases x; exact congrArg SignBundle.mk (SubNegMonoid.zsmul_neg' n _)

private noncomputable instance {k : Type} [Field k] : Module (Polynomial k) (SignBundle k) where
  smul f x := ⟨f * x.val⟩
  one_smul x := by
    cases x
    change SignBundle.mk (1 * _) = SignBundle.mk _
    rw [one_mul]
  mul_smul f g x := by
    cases x
    change SignBundle.mk ((f * g) * _) = SignBundle.mk (f * (g * _))
    rw [mul_assoc]
  smul_zero f := by
    change SignBundle.mk (f * 0) = SignBundle.mk 0
    rw [mul_zero]
  smul_add f x y := by
    cases x; cases y
    change SignBundle.mk (f * (_ + _)) = SignBundle.mk (f * _ + f * _)
    rw [mul_add]
  add_smul f g x := by
    cases x
    change SignBundle.mk ((f + g) * _) = SignBundle.mk (f * _ + g * _)
    rw [add_mul]
  zero_smul x := by
    cases x
    change SignBundle.mk (0 * _) = SignBundle.mk 0
    rw [zero_mul]

private noncomputable instance {k : Type} [Field k] : DistribMulAction C2 (SignBundle k) where
  smul
    | .one, x => x
    | .neg, x => ⟨-negPoly x.val⟩
  one_smul _ := rfl
  mul_smul g h x := by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · cases x
      change SignBundle.mk _ = SignBundle.mk (-negPoly (-negPoly _))
      rw [negPoly_neg, neg_neg, negPoly_invol]
  smul_zero g := by
    cases g
    · rfl
    · change SignBundle.mk (-negPoly (0 : Polynomial k)) = SignBundle.mk 0
      rw [negPoly_zero, neg_zero]
  smul_add g x y := by
    cases g
    · rfl
    · cases x; cases y
      change SignBundle.mk (-negPoly (_ + _)) = SignBundle.mk (-negPoly _ + -negPoly _)
      rw [negPoly_add, neg_add]

private lemma idealSmul_span_X_signBundle {k : Type} [Field k] (x : SignBundle k)
    (hx : x ∈ idealSmul (Ideal.span ({Polynomial.X} : Set (Polynomial k)))) :
    x.val.coeff 0 = 0 := by
  refine Submodule.span_induction (p := fun y _ => y.val.coeff 0 = 0) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨a, ha, b, rfl⟩
    change (a * b.val).coeff 0 = 0
    rw [poly_coeff_mul_zero, (mem_span_X_iff a).mp ha, zero_mul]
  · rfl
  · intro u v _ _ hu hv
    change (u.val + v.val).coeff 0 = 0
    rw [poly_coeff_add, hu, hv, add_zero]
  · intro c u _ hu
    change (c * u.val).coeff 0 = 0
    rw [poly_coeff_mul_zero, hu, mul_zero]

private structure Skyscraper (k : Type) where
  val : k

private instance {k : Type} [Field k] : AddCommGroup (Skyscraper k) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg Skyscraper.mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg Skyscraper.mk (zero_add _)
  add_zero a := by cases a; exact congrArg Skyscraper.mk (add_zero _)
  add_comm a b := by cases a; cases b; exact congrArg Skyscraper.mk (add_comm _ _)
  neg_add_cancel a := by cases a; exact congrArg Skyscraper.mk (neg_add_cancel _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg Skyscraper.mk (sub_eq_add_neg _ _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by cases x; exact congrArg Skyscraper.mk (zero_nsmul _)
  nsmul_succ n x := by cases x; exact congrArg Skyscraper.mk (succ_nsmul _ _)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := by cases x; exact congrArg Skyscraper.mk (zero_zsmul _)
  zsmul_succ' n x := by cases x; exact congrArg Skyscraper.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n x := by cases x; exact congrArg Skyscraper.mk (SubNegMonoid.zsmul_neg' n _)

private instance {k : Type} [Field k] : Module (Polynomial k) (Skyscraper k) where
  smul f x := ⟨f.coeff 0 * x.val⟩
  one_smul x := by
    cases x
    change Skyscraper.mk ((1 : Polynomial k).coeff 0 * _) = Skyscraper.mk _
    rw [poly_coeff_one]
    simp
  mul_smul f g x := by
    cases x
    change Skyscraper.mk ((f * g).coeff 0 * _) = Skyscraper.mk (f.coeff 0 * (g.coeff 0 * _))
    rw [poly_coeff_mul_zero, mul_assoc]
  smul_zero f := by
    change Skyscraper.mk (f.coeff 0 * 0) = Skyscraper.mk 0
    rw [mul_zero]
  smul_add f x y := by
    cases x; cases y
    change Skyscraper.mk (f.coeff 0 * (_ + _)) = Skyscraper.mk (f.coeff 0 * _ + f.coeff 0 * _)
    rw [mul_add]
  add_smul f g x := by
    cases x
    change Skyscraper.mk ((f + g).coeff 0 * _) = Skyscraper.mk (f.coeff 0 * _ + g.coeff 0 * _)
    rw [poly_coeff_add, add_mul]
  zero_smul x := by
    cases x
    change Skyscraper.mk ((0 : Polynomial k).coeff 0 * _) = Skyscraper.mk 0
    rw [poly_coeff_zero, zero_mul]

private instance {k : Type} [Field k] : DistribMulAction C2 (Skyscraper k) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

private lemma part4a (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsEquivariant C2 (Polynomial k) (SignBundle k) ∧
    (∃ s : Finset (SignBundle k), Submodule.span (Polynomial k) (s : Set (SignBundle k)) = ⊤) ∧
    Module.Projective (Polynomial k) (SignBundle k) ∧
    ¬ Descends C2 (Polynomial k) (SignBundle k) ∧
    ∃ (g : C2) (x : SignBundle k),
      (∀ a : Polynomial k,
        a ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k)) ↔
        g • a ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k))) ∧
      g • x - x ∉ idealSmul (Ideal.span ({Polynomial.X} : Set (Polynomial k))) := by
  have hInert : ∀ a : Polynomial k,
      C2.neg • a - a ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k)) := by
    intro a
    rw [mem_span_X_iff, poly_coeff_sub]
    change (negPoly a).coeff 0 - a.coeff 0 = 0
    rw [negPoly_coeff, pow_zero, one_mul, sub_self]
  have hStabX : ∀ a : Polynomial k,
      a ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k)) ↔
      C2.neg • a ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k)) := by
    intro a
    rw [mem_span_X_iff, mem_span_X_iff]
    change a.coeff 0 = 0 ↔ (negPoly a).coeff 0 = 0
    rw [negPoly_coeff, pow_zero, one_mul]
  have hEqSign : IsEquivariant C2 (Polynomial k) (SignBundle k) := by
    intro g a x
    cases g
    · rfl
    · cases x
      change SignBundle.mk (-negPoly (a * _)) = SignBundle.mk (negPoly a * -negPoly _)
      rw [negPoly_mul, mul_neg]
  have hFGSign : ∃ s : Finset (SignBundle k),
      Submodule.span (Polynomial k) (s : Set (SignBundle k)) = ⊤ := by
    refine ⟨{⟨1⟩}, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x = x.val • (⟨1⟩ : SignBundle k) := by
      cases x
      change SignBundle.mk _ = SignBundle.mk (_ * 1)
      rw [mul_one]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self _))
  have hProjSign : Module.Projective (Polynomial k) (SignBundle k) := by
    let e : Polynomial k ≃ₗ[Polynomial k] SignBundle k :=
      { toFun := SignBundle.mk
        invFun := SignBundle.val
        left_inv := fun _ => rfl
        right_inv := fun x => by cases x; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Projective.of_equiv e
  have hNotMem : C2.neg • (⟨1⟩ : SignBundle k) - ⟨1⟩ ∉
      idealSmul (Ideal.span ({Polynomial.X} : Set (Polynomial k))) := by
    intro hmem
    have hc := idealSmul_span_X_signBundle _ hmem
    have hval : (C2.neg • (⟨1⟩ : SignBundle k) - ⟨1⟩).val.coeff 0 = -(2 : k) := by
      change (-negPoly (1 : Polynomial k) - 1).coeff 0 = -(2 : k)
      rw [negPoly_one, poly_coeff_sub, poly_coeff_neg, poly_coeff_one]
      simp only [ite_true]
      rw [sub_eq_add_neg, ← neg_add, one_add_one_eq_two]
    rw [hval] at hc
    exact h2 (neg_eq_zero.mp hc)
  have hNotDesc : ¬ Descends C2 (Polynomial k) (SignBundle k) := by
    intro hDesc
    exact hNotMem (kempf_necessity hDesc (Ideal.span ({Polynomial.X} : Set (Polynomial k)))
      C2.neg hInert ⟨1⟩)
  exact ⟨hEqSign, hFGSign, hProjSign, hNotDesc, C2.neg, ⟨1⟩, hStabX, hNotMem⟩

private lemma part4b (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsEquivariant C2 (Polynomial k) (Skyscraper k) ∧
    (∃ s : Finset (Skyscraper k), Submodule.span (Polynomial k) (s : Set (Skyscraper k)) = ⊤) ∧
    (∀ (m : Ideal (Polynomial k)), m.IsMaximal →
      ∀ g : C2, (∀ a : Polynomial k, a ∈ m ↔ g • a ∈ m) →
      ∀ x : Skyscraper k, g • x - x ∈ idealSmul m) ∧
    ¬ Descends C2 (Polynomial k) (Skyscraper k) := by
  have hEqSky : IsEquivariant C2 (Polynomial k) (Skyscraper k) := by
    intro g f x
    cases g
    · rfl
    · apply congrArg Skyscraper.mk
      change f.coeff 0 * x.val = (negPoly f).coeff 0 * x.val
      rw [negPoly_coeff, pow_zero, one_mul]
  have hFGSky : ∃ s : Finset (Skyscraper k),
      Submodule.span (Polynomial k) (s : Set (Skyscraper k)) = ⊤ := by
    refine ⟨{⟨1⟩}, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x = Polynomial.C x.val • (⟨1⟩ : Skyscraper k) := by
      cases x
      apply congrArg Skyscraper.mk
      change _ = (Polynomial.C _).coeff 0 * 1
      rw [Polynomial.coeff_C]
      simp
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self _))
  have hStabSky : ∀ (m : Ideal (Polynomial k)), m.IsMaximal →
      ∀ g : C2, (∀ a : Polynomial k, a ∈ m ↔ g • a ∈ m) →
      ∀ x : Skyscraper k, g • x - x ∈ idealSmul m := by
    intro m _ g _ x
    change x - x ∈ idealSmul m
    rw [sub_self]
    exact Submodule.zero_mem _
  have hNotDescSky : ¬ Descends C2 (Polynomial k) (Skyscraper k) := by
    intro hDesc
    have hu2 : IsUnit (Fintype.card C2 : Polynomial k) := by
      rw [card_C2]
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C (2 : k)⁻¹, ?_⟩
      change (2 : Polynomial k) * Polynomial.C (2 : k)⁻¹ = 1
      have h2C : (2 : Polynomial k) = Polynomial.C (2 : k) := by
        calc
          (2 : Polynomial k) = 1 + 1 := (one_add_one_eq_two).symm
          _ = Polynomial.C (1 : k) + Polynomial.C (1 : k) := by rw [map_one]
          _ = Polynomial.C ((1 : k) + 1) := (map_add Polynomial.C 1 1).symm
          _ = Polynomial.C (2 : k) := by rw [one_add_one_eq_two]
      rw [h2C, ← map_mul, mul_inv_cancel₀ h2, map_one]
    have hBij := bijective_of_descends hEqSky hu2 hDesc
    have hInvCoeff1 : ∀ r : invSubring C2 (Polynomial k), (r : Polynomial k).coeff 1 = 0 := by
      intro r
      have hneg : (negPoly (r : Polynomial k)).coeff 1 = (r : Polynomial k).coeff 1 := by
        have hr := r.2 C2.neg
        change negPoly (r : Polynomial k) = (r : Polynomial k) at hr
        rw [hr]
      rw [negPoly_coeff, pow_one, neg_one_mul] at hneg
      have h2r : (2 : k) * (r : Polynomial k).coeff 1 = 0 := by
        have : (r : Polynomial k).coeff 1 + (r : Polynomial k).coeff 1 = 0 := by
          have := congrArg (fun z => z + (r : Polynomial k).coeff 1) hneg
          simp only [neg_add_cancel] at this
          exact this.symm
        rwa [two_mul]
      exact (mul_eq_zero.mp h2r).resolve_left h2
    let β : (Polynomial k ⊗[invSubring C2 (Polynomial k)]
        invSubmodule C2 (Polynomial k) (Skyscraper k) hEqSky) →ₗ[
        invSubring C2 (Polynomial k)] Skyscraper k :=
      TensorProduct.lift
        { toFun := fun f =>
            { toFun := fun m => ⟨f.coeff 1 * (m : Skyscraper k).val⟩
              map_add' := fun m₁ m₂ => congrArg Skyscraper.mk (mul_add _ _ _)
              map_smul' := fun r m => by
                apply congrArg Skyscraper.mk
                change f.coeff 1 * ((r : Polynomial k).coeff 0 * (m : Skyscraper k).val) =
                  (r : Polynomial k).coeff 0 * (f.coeff 1 * (m : Skyscraper k).val)
                rw [mul_left_comm] }
          map_add' := fun f₁ f₂ => by
            ext m
            apply congrArg Skyscraper.mk
            change (f₁ + f₂).coeff 1 * (m : Skyscraper k).val =
              f₁.coeff 1 * (m : Skyscraper k).val + f₂.coeff 1 * (m : Skyscraper k).val
            rw [poly_coeff_add, add_mul]
          map_smul' := fun r f => by
            ext m
            apply congrArg Skyscraper.mk
            change ((r : Polynomial k) * f).coeff 1 * (m : Skyscraper k).val =
              (r : Polynomial k).coeff 0 * (f.coeff 1 * (m : Skyscraper k).val)
            rw [poly_coeff_mul_one, hInvCoeff1 r, zero_mul, add_zero, mul_assoc] }
    let oneInv : invSubmodule C2 (Polynomial k) (Skyscraper k) hEqSky := ⟨⟨1⟩, fun _ => rfl⟩
    have hdesc0 : descentMap C2 (Polynomial k) (Skyscraper k) hEqSky
        (Polynomial.X ⊗ₜ[invSubring C2 (Polynomial k)] oneInv) = 0 := by
      rw [descentMap_tmul]
      apply congrArg Skyscraper.mk
      change (Polynomial.X : Polynomial k).coeff 0 * (1 : k) = 0
      rw [Polynomial.coeff_X]
      simp
    have hzero : (Polynomial.X ⊗ₜ[invSubring C2 (Polynomial k)] oneInv) = 0 :=
      hBij.1 (by rw [hdesc0, map_zero])
    have hβ := congrArg (fun t => (β t).val) hzero
    rw [map_zero] at hβ
    change (Polynomial.X : Polynomial k).coeff 1 * (1 : k) = 0 at hβ
    rw [Polynomial.coeff_X] at hβ
    simp at hβ
  exact ⟨hEqSky, hFGSky, hStabSky, hNotDescSky⟩

private lemma part4 (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (Polynomial k)),
      Fintype.card G = 2 ∧
      (∀ (g : G) (c : k), g • Polynomial.C c = Polynomial.C c) ∧
      (∀ g : G, g ≠ 1 → g • (Polynomial.X : Polynomial k) = -Polynomial.X) ∧
      (∃ (L : Type) (_ : AddCommGroup L) (_ : Module (Polynomial k) L)
          (_ : DistribMulAction G L),
        IsEquivariant G (Polynomial k) L ∧
        (∃ s : Finset L, Submodule.span (Polynomial k) (s : Set L) = ⊤) ∧
        Module.Projective (Polynomial k) L ∧
        ¬ Descends G (Polynomial k) L ∧
        ∃ (g : G) (x : L),
          (∀ a : Polynomial k,
            a ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k)) ↔
            g • a ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k))) ∧
          g • x - x ∉ idealSmul (Ideal.span ({Polynomial.X} : Set (Polynomial k)))) ∧
      (∃ (M : Type) (_ : AddCommGroup M) (_ : Module (Polynomial k) M)
          (_ : DistribMulAction G M),
        IsEquivariant G (Polynomial k) M ∧
        (∃ s : Finset M, Submodule.span (Polynomial k) (s : Set M) = ⊤) ∧
        (∀ (m : Ideal (Polynomial k)), m.IsMaximal →
          ∀ g : G, (∀ a : Polynomial k, a ∈ m ↔ g • a ∈ m) →
          ∀ x : M, g • x - x ∈ idealSmul m) ∧
        ¬ Descends G (Polynomial k) M) := by
  refine ⟨C2, inferInstance, inferInstance, c2PolyMulSemiringAction k, card_C2, ?_, ?_,
    ⟨SignBundle k, inferInstance, inferInstance, inferInstance, part4a k h2⟩,
    ⟨Skyscraper k, inferInstance, inferInstance, inferInstance, part4b k h2⟩⟩
  · intro g c
    cases g
    · rfl
    · exact negPoly_C c
  · intro g hg
    cases g
    · exact absurd rfl hg
    · exact negPoly_X

end Part4

end OMA.P_mo_247154

theorem OMA.solution : type_of% @OMA.S_mo_247154.main :=
  ⟨OMA.P_mo_247154.part1, OMA.P_mo_247154.part2, OMA.P_mo_247154.part3, OMA.P_mo_247154.part4⟩
